import Target
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.NumberTheory.Divisors

-- Adapted from the TrureTuring contributors' HannaLaurentRowSums,
-- HannaLaurentDivisorFormula and HannaLaurentEndpoints under Apache-2.0.
-- https://github.com/the-omega-institute/trureturing/tree/319003fd4fb142c40fd66dcc33ac1295944461b1/D5/S3/ArithSums
-- Written proof by Haobo Ma and Wenlin Zhang, Corollary 3, version 4.
-- https://doi.org/10.5281/zenodo.23885969

open scoped BigOperators
open HahnSeries A391810C9

private theorem summand_zero (n : ℕ) (hn : 0 < n) : summand n 0 = 0 := by
  simp [summand, monomial, zpow_natCast, hn.ne']

private theorem negative_finite_term (n j : ℕ) (hj : j < n) :
    A391810C9.summand n (-((j + 1 : ℕ) : ℤ)) =
      (Polynomial.X ^ (j + 1) * (1 - Polynomial.X ^ (j + 1)) ^ (n - (j + 1)) :
        Polynomial ℤ).eval₂ (Int.castRingHom (LaurentSeries ℚ)) (monomial (-1)) := by
  have hz : monomial (-1) ^ (j + 1) = monomial (-((j + 1 : ℕ) : ℤ)) := by
    simp [monomial, single_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_sub, Polynomial.eval₂_one, hz]
  change monomial (-((j + 1 : ℕ) : ℤ)) * (1 - monomial (-((j + 1 : ℕ) : ℤ))) ^ _ = _
  rw [show (n : ℤ) + (-((j + 1 : ℕ) : ℤ)) = ((n - (j + 1) : ℕ) : ℤ) by omega,
    zpow_natCast]

private theorem coeff_polynomial (p : Polynomial ℤ) (m : ℕ) :
    (p.eval₂ (Int.castRingHom (LaurentSeries ℚ)) (monomial (-1))).coeff (-(m : ℤ)) =
      (p.coeff m : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, coeff_add, hp, hq]
  | monomial j a =>
    simp [Polynomial.eval₂_monomial, A391810C9.monomial, single_pow,
      ← single_zero_intCast, single_mul_single, coeff_single, Polynomial.coeff_monomial,
      eq_comm]


open Polynomial

/-- Only the indices -1 through -n can contribute to a strictly negative coefficient. -/
private theorem negative_coefficient_sum (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    A391810C9.T n k hn =
      ∑ j ∈ Finset.range n,
        ((X ^ (j + 1) * (1 - X ^ (j + 1)) ^ (n - (j + 1)) : ℤ[X]).coeff k : ℚ) := by
  classical
  let indices := (Finset.range n).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ))
  have hs : Function.support (fun j : ℤ => (A391810C9.summand n j).coeff (-(k : ℤ))) ⊆
      indices := by
    intro j hj
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact hj (by simp [summand_zero n hn])
    have ho := order_le_of_coeff_ne_zero hj
    rw [summand_order n j hj0] at ho
    have hjneg : j < 0 := by
      by_contra! h
      rw [min_eq_left h] at ho
      omega
    have hjbound : -((n : ℤ)) ≤ j := by
      by_contra! h
      rw [min_eq_right hjneg.le] at ho
      have hp : 0 ≤ j * ((n : ℤ) + j + 1) :=
        mul_nonneg_of_nonpos_of_nonpos hjneg.le (by omega)
      have horder : 0 ≤ j + ((n : ℤ) + j) * j := by linarith only [hp]
      omega
    refine Finset.mem_image.mpr ⟨(-j - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  rw [A391810C9.T, A391810C9.series, SummableFamily.coeff_hsum_eq_sum_of_subset hs,
    Finset.sum_image]
  · exact Finset.sum_congr rfl (fun j hj => by
      change (summand n _).coeff _ = _
      rw [negative_finite_term n j (Finset.mem_range.mp hj), coeff_polynomial])
  · intro a _ b _ hab
    simpa only [neg_inj, Int.natCast_inj, Nat.add_right_cancel_iff] using hab

/-- The summand of the divisor formula. -/
private def term (n k h : ℕ) : ℚ := (-1 : ℚ) ^ (k / h - 1) * ((n - h).choose (k / h - 1) : ℚ)

private lemma term_zero {n k h : ℕ} (hn : h ≤ n)
    (hlt : n + 1 < h + k / h) : term n k h = 0 := by
  unfold term
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

private lemma coeff_one_sub_X_pow (m r : ℕ) :
    ((1 - X : ℤ[X]) ^ m).coeff r = (-1) ^ r * (m.choose r : ℤ) := by
  induction m generalizing r with
  | zero => rcases r with _ | r <;> simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub]
    rcases r with _ | r
    · simp [ih]
    · rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ']
      push_cast
      ring

private lemma coeff_term (h m k : ℕ) (hh : 0 < h) :
    (X ^ h * (1 - X ^ h : ℤ[X]) ^ m).coeff k =
      if h ∣ k ∧ 0 < k then (-1) ^ (k / h - 1) * (m.choose (k / h - 1) : ℤ) else 0 := by
  have hexp : (1 - X ^ h : ℤ[X]) ^ m = expand ℤ h ((1 - X) ^ m) := by
    simp [map_pow, map_sub, expand_X]
  rw [coeff_X_pow_mul', hexp]
  by_cases hk : h ≤ k
  · simp only [hk, ↓reduceIte]
    rw [coeff_expand hh]
    by_cases hd : h ∣ k ∧ 0 < k
    · obtain ⟨⟨q, rfl⟩, hpos⟩ := hd
      have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
      have hsub : h * q - h = h * (q - 1) := by rw [Nat.mul_sub_one]
      have hdvd : h ∣ h * q - h := by rw [hsub]; exact dvd_mul_right h _
      simp only [hdvd, dvd_mul_right, hpos, and_self, ↓reduceIte]
      rw [hsub, Nat.mul_div_cancel_left _ hh, Nat.mul_div_cancel_left _ hh,
        coeff_one_sub_X_pow]
    · have hnd : ¬ h ∣ k - h := by
        intro hd'
        apply hd
        refine ⟨?_, by omega⟩
        have := Nat.dvd_add hd' (dvd_refl h)
        rwa [Nat.sub_add_cancel hk] at this
      simp only [hnd, hd, ↓reduceIte]
  · have hd : ¬ (h ∣ k ∧ 0 < k) := fun hd => hk (Nat.le_of_dvd hd.2 hd.1)
    simp only [hk, hd, ↓reduceIte]


private theorem divisor_sum (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    A391810C9.T n k hn = ∑ h ∈ (Nat.divisors k).filter (· ≤ n), term n k h := by
  rw [negative_coefficient_sum n k hn hk]
  simp_rw [coeff_term (_ + 1) _ k (Nat.succ_pos _)]
  push_cast
  change (∑ j ∈ Finset.range n, if j + 1 ∣ k ∧ 0 < k then term n k (j + 1) else 0) = _
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun h =>
    if h ∣ k ∧ 0 < k then term n k h else 0), ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext h
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, _⟩
    exact ⟨⟨hd, by omega⟩, by omega⟩
  · rintro ⟨⟨hd, _⟩, hh⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk, by omega⟩, hd, hk⟩

private lemma mem_S {n k h : ℕ} :
    h ∈ (Nat.divisors k).filter (· ≤ n) ↔ (h ∣ k ∧ k ≠ 0) ∧ h ≤ n := by
  simp [Nat.mem_divisors]

private lemma pred_case {h q m : ℕ} (hm : 2 ≤ m) (e : h * q = m ^ 2 - 1)
    (hs : h + q ≤ 2 * m) : (h = m - 1 ∧ q = m + 1) ∨ (h = m + 1 ∧ q = m - 1) := by
  have e' : (h : ℤ) * q = (m : ℤ) ^ 2 - 1 := by
    have : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
    have := congrArg (fun x : ℕ => (x : ℤ)) e
    push_cast [Nat.cast_sub ‹1 ≤ m ^ 2›] at this
    exact this
  have hs' : (h : ℤ) + q ≤ 2 * m := by exact_mod_cast hs
  have hsum : (h : ℤ) + q = 2 * m := by
    by_contra hne
    have hlt : (h : ℤ) + q ≤ 2 * m - 1 := by omega
    have h0 : (0 : ℤ) ≤ h + q := by positivity
    nlinarith [sq_nonneg ((h : ℤ) - q)]
  have hdiff : ((h : ℤ) - q) ^ 2 = 4 := by nlinarith
  have : (h : ℤ) - q = 2 ∨ (h : ℤ) - q = -2 := by
    have hp : ((h : ℤ) - q - 2) * ((h : ℤ) - q + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases this with h1 | h1
  · right; constructor <;> omega
  · left; constructor <;> omega

private lemma pair_cancel (n k : ℕ) (T : Finset ℕ) (hk : 0 < k) (hodd : Odd (n + 1))
    (hT : ∀ h ∈ T, h ∣ k ∧ h + k / h = n + 1 ∧ k / h ≠ h ∧ k / h ∈ T) :
    ∑ h ∈ T, term n k h = 0 := by
  have hval : ∀ h ∈ T, term n k h = (-1 : ℚ) ^ (k / h - 1) := by
    intro h hh
    obtain ⟨_, hs, _, _⟩ := hT h hh
    unfold term
    rw [show n - h = k / h - 1 by omega, Nat.choose_self]
    simp
  refine Finset.sum_involution (fun h _ => k / h) (fun h hh => ?_) (fun h hh _ => (hT h hh).2.2.1)
    (fun h hh => (hT h hh).2.2.2) (fun h hh => Nat.div_div_self (hT h hh).1 hk.ne')
  obtain ⟨hd, hs, _, hmem⟩ := hT h hh
  rw [hval h hh, hval _ hmem, Nat.div_div_self hd hk.ne']
  have h0 : 0 < h := Nat.pos_of_dvd_of_pos hd hk
  have hq1 : 0 < k / h := Nat.div_pos (Nat.le_of_dvd hk hd) h0
  obtain ⟨q, hqdef⟩ : ∃ q, k / h = q := ⟨_, rfl⟩
  rw [hqdef] at hs hq1 ⊢
  clear hqdef hmem hval hT hd
  obtain ⟨t, ht⟩ := hodd
  rcases Nat.even_or_odd (h - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have ho' : Odd (q - 1) := ⟨t - r - 1, by omega⟩
    rw [Even.neg_one_pow ⟨r, hr⟩, ho'.neg_one_pow]
    ring
  · have he' : Even (q - 1) := ⟨t - r - 1, by omega⟩
    rw [Odd.neg_one_pow ⟨r, hr⟩, he'.neg_one_pow]
    ring

private lemma restrict (n k : ℕ) :
    ∑ h ∈ (Nat.divisors k).filter (· ≤ n), term n k h =
      ∑ h ∈ ((Nat.divisors k).filter (· ≤ n)).filter (fun h => h + k / h ≤ n + 1),
        term n k h := by
  refine (Finset.sum_filter_of_ne fun h hh hne => ?_).symm
  by_contra hc
  exact hne (term_zero (mem_S.mp hh).2 (by omega))

private lemma pred_mul (m : ℕ) (hm : 1 ≤ m) : (m - 1) * (m + 1) = m ^ 2 - 1 := by
  apply Nat.eq_sub_of_add_eq
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro m h2
  have hm : 1 ≤ m := by omega
  have hk1 : 0 < m ^ 2 - 1 := by
    have : 4 ≤ m ^ 2 := by nlinarith
    omega
  have e1 := pred_mul m hm
  have hq1 : (m ^ 2 - 1) / (m - 1) = m + 1 := Nat.div_eq_of_eq_mul_right (by omega) e1.symm
  have hq2 : (m ^ 2 - 1) / (m + 1) = m - 1 :=
    Nat.div_eq_of_eq_mul_right (by omega) (by rw [Nat.mul_comm]; exact e1.symm)
  rw [divisor_sum _ _ (by omega) hk1, restrict _ _]
  set S0 := ((Nat.divisors (m ^ 2 - 1)).filter (· ≤ 2 * m)).filter
    (fun h => h + (m ^ 2 - 1) / h ≤ 2 * m + 1) with hS0
  have ha : m - 1 ∈ S0 := by
    rw [hS0, Finset.mem_filter, mem_S, hq1]
    exact ⟨⟨⟨Dvd.intro _ e1, hk1.ne'⟩, by omega⟩, by omega⟩
  have hb : m + 1 ∈ S0.erase (m - 1) := by
    rw [Finset.mem_erase, hS0, Finset.mem_filter, mem_S, hq2]
    exact ⟨by omega, ⟨⟨Dvd.intro_left _ e1, hk1.ne'⟩, by omega⟩, by omega⟩
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb]
  have hzero : ∑ h ∈ (S0.erase (m - 1)).erase (m + 1), term (2 * m) (m ^ 2 - 1) h = 0 := by
    apply pair_cancel _ _ _ hk1 ⟨m, by ring⟩
    intro h hh
    rw [Finset.mem_erase, Finset.mem_erase, hS0, Finset.mem_filter, mem_S] at hh
    obtain ⟨hne1, hne2, ⟨⟨hd, _⟩, hhn⟩, hsum⟩ := hh
    have h0 : 0 < h := Nat.pos_of_dvd_of_pos hd hk1
    have e : h * ((m ^ 2 - 1) / h) = m ^ 2 - 1 := Nat.mul_div_cancel' hd
    have hnot : ¬ h + (m ^ 2 - 1) / h ≤ 2 * m := by
      intro hle
      rcases pred_case h2 e hle with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne2 h1
      · exact hne1 h1
    have hdq : (m ^ 2 - 1) / ((m ^ 2 - 1) / h) = h := Nat.div_div_self hd hk1.ne'
    have e' : ((m ^ 2 - 1) / h) * h = m ^ 2 - 1 := by rw [Nat.mul_comm]; exact e
    have hqne : (m ^ 2 - 1) / h ≠ h := by
      intro hqh
      have : h * h = m ^ 2 - 1 := by rw [hqh] at e; exact e
      have hlo : (m - 1) * (m - 1) < h * h := by
        rw [this, ← e1]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hhi : h * h < m * m := by rw [this, ← pow_two]; omega
      have h1 : m - 1 < h := Nat.mul_self_lt_mul_self_iff.mp hlo
      have h2' : h < m := Nat.mul_self_lt_mul_self_iff.mp hhi
      omega
    have hdvq : (m ^ 2 - 1) / h ∣ m ^ 2 - 1 := Nat.div_dvd_of_dvd hd
    set q := (m ^ 2 - 1) / h with hqdef
    refine ⟨hd, by omega, hqne, ?_⟩
    rw [Finset.mem_erase, Finset.mem_erase, hS0, Finset.mem_filter, mem_S, hdq]
    have key : h * q = (m - 1) * (m + 1) := e.trans e1.symm
    refine ⟨fun hq => ?_, fun hq => ?_, ⟨⟨hdvq, hk1.ne'⟩, by omega⟩, by omega⟩
    · rw [hq] at key
      exact hne2 (Nat.eq_of_mul_eq_mul_right (by omega) key)
    · rw [hq, Nat.mul_comm (m - 1)] at key
      exact hne1 (Nat.eq_of_mul_eq_mul_right (by omega) key)
  rw [hzero, add_zero]
  unfold term
  rw [hq1, hq2, show 2 * m - (m - 1) = m + 1 by omega, show m + 1 - 1 = m by omega,
    show 2 * m - (m + 1) = m - 1 by omega, show m - 1 - 1 = m - 2 by omega,
    Nat.choose_succ_self_right]
  have hc : (m - 1).choose (m - 2) = m - 1 := by
    rw [show m - 1 = (m - 2) + 1 by omega, Nat.choose_succ_self_right]
  rw [hc]
  have : (-1 : ℚ) ^ (m - 2) = (-1) ^ m := by
    rw [show m = m - 2 + 2 by omega, pow_add]
    simp
  rw [this]
  push_cast [show 1 ≤ m by omega]
  ring
