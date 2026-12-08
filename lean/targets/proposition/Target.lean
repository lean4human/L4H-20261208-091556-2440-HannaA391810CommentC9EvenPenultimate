import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Tactic

open HahnSeries

-- The formal summability argument follows HannaLaurentRowSums.lean (Apache-2.0).
-- TrureTuring revision 319003fd4fb142c40fd66dcc33ac1295944461b1.

/-- The Laurent monomial with coefficient one. -/
noncomputable def A391810C9.monomial (k : ℤ) : LaurentSeries ℚ := single k 1

open A391810C9

/-- The literal summand, with integer powers interpreted in the Laurent field. -/
noncomputable def A391810C9.summand (n : ℕ) (k : ℤ) : LaurentSeries ℚ :=
  monomial k * (1 - monomial k) ^ ((n : ℤ) + k)

private theorem monomial_ne_zero (k : ℤ) : monomial k ≠ 0 := single_ne_zero (by norm_num)

private theorem order_inv (f : LaurentSeries ℚ) (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have h := order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one] at h
  omega

private theorem order_zpow (f : LaurentSeries ℚ) (hf : f ≠ 0) (a : ℤ) :
    (f ^ a).order = a * f.order := by
  cases a with
  | ofNat a => simp [zpow_natCast, order_pow]
  | negSucc a =>
    rw [zpow_negSucc, order_inv _ (pow_ne_zero _ hf), order_pow]
    simp [Int.negSucc_eq]
    ring

private theorem binomial_order (k : ℤ) (hk : k ≠ 0) :
    (1 - monomial k).order = min 0 k := by
  have htop : (1 - monomial k).orderTop = (min 0 k : ℤ) := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [sub_eq_add_neg, orderTop_add_eq_right]
      · simp [monomial, orderTop_neg, orderTop_single, min_eq_right h.le]
      · simp only [orderTop_one, orderTop_neg, monomial, orderTop_single (by norm_num : (1 : ℚ) ≠ 0)]
        exact_mod_cast h
    · rw [orderTop_sub]
      · simp [min_eq_left h.le]
      · simp only [orderTop_one, monomial, orderTop_single (by norm_num : (1 : ℚ) ≠ 0)]
        exact_mod_cast h
  have hne : 1 - monomial k ≠ 0 := by
    intro he
    rw [he, orderTop_zero] at htop
    exact WithTop.top_ne_coe htop
  exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero hne).trans htop)

private theorem binomial_ne_zero (k : ℤ) (hk : k ≠ 0) : 1 - monomial k ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LaurentSeries ℚ => f.coeff k) h
  simp [monomial, hk, coeff_one] at hc

/-- The exact order of every nonzero-index rational summand. -/
theorem A391810C9.summand_order (n : ℕ) (k : ℤ) (hk : k ≠ 0) :
    (summand n k).order = k + ((n : ℤ) + k) * min 0 k := by
  rw [summand, order_mul (monomial_ne_zero k) (zpow_ne_zero _ (binomial_ne_zero k hk)),
    order_zpow _ (binomial_ne_zero k hk), binomial_order k hk]
  simp [monomial, order_single]

private theorem summand_zero (n : ℕ) (hn : 0 < n) : summand n 0 = 0 := by
  simp [summand, monomial, zpow_natCast, hn.ne']

/-- The bilateral support has a uniform lower bound. -/
private theorem summand_lower_bound (n : ℕ) (hn : 0 < n) (k d : ℤ)
    (hd : (summand n k).coeff d ≠ 0) : -((n : ℤ) + 1)^2 ≤ d := by
  have hk : k ≠ 0 := by intro h; subst k; simp [summand_zero n hn] at hd
  have ho := order_le_of_coeff_ne_zero hd
  rw [summand_order n k hk] at ho
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [min_eq_right hk.le] at ho
    nlinarith [sq_nonneg (k + (n : ℤ) + 1), sq_nonneg k]
  · rw [min_eq_left hk.le] at ho
    nlinarith [sq_nonneg ((n : ℤ) + 1)]

/-- Only finitely many outer indices contribute to any fixed coefficient. -/
private theorem coefficient_finite (n : ℕ) (hn : 0 < n) (d : ℤ) :
    {k : ℤ | (summand n k).coeff d ≠ 0}.Finite := by
  apply (Set.finite_Icc (-((n : ℤ) + d.natAbs + 2)) (d.natAbs + 1)).subset
  intro k hd
  have hk : k ≠ 0 := by intro h; subst k; simp [summand_zero n hn] at hd
  have ho := order_le_of_coeff_ne_zero hd
  rw [summand_order n k hk] at ho
  have habs : d ≤ (d.natAbs : ℤ) := Int.le_natAbs
  have habs0 : (0 : ℤ) ≤ d.natAbs := by positivity
  constructor
  · by_contra hh
    have hb : k < -((n : ℤ) + d.natAbs + 2) := by omega
    rw [min_eq_right (by omega)] at ho
    nlinarith
  · rcases le_or_gt k 0 with h | h
    · omega
    · rw [min_eq_left h.le] at ho
      omega

/-- The original doubly infinite family is formally summable at zero. -/
noncomputable def A391810C9.family (n : ℕ) (hn : 0 < n) : SummableFamily ℤ ℚ ℤ where
  toFun := summand n
  isPWO_iUnion_support' := by
    apply Set.IsWF.isPWO
    apply BddBelow.wellFoundedOn_lt
    refine ⟨-((n : ℤ) + 1)^2, ?_⟩
    intro d hd
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hd
    exact summand_lower_bound n hn k d hk
  finite_co_support' := coefficient_finite n hn

/-- The formal Laurent series in the published definition. -/
noncomputable def A391810C9.series (n : ℕ) (hn : 0 < n) : LaurentSeries ℚ := (family n hn).hsum

/-- Entry T(n,k) of A391810, the coefficient of x^(-k) at zero. -/
noncomputable def A391810C9.T (n k : ℕ) (hn : 0 < n) : ℚ :=
  (series n hn).coeff (-(k : ℤ))

/-- Hanna's OEIS A391810 COMMENT (C.9). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    A391810C9.T (2 * n) (n ^ 2 - 1) (by omega) = 2 * (n : ℚ) * (-1 : ℚ) ^ n
