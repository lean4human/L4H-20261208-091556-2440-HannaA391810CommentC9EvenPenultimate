# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s OEIS A391810 (C.9) on the penultimate coefficient of even rows

## Original statement

    For each integer $r\ge 1$, define row $r$ of Hanna’s triangle by the coefficients of its formal bilateral Laurent series at $x=0$.
    
    $$
    T(r,k)=[x^{-k}]\sum_{j\in\mathbb{Z}}x^j(1-x^j)^{r+j}.
    $$
    
    Hanna conjectured that for every integer $n\ge 2$ the penultimate entry in row $2n$ satisfies
    
    $$
    T(2n,n^2-1)=2n(-1)^n.
    $$

## Source or original work

    Paul D. Hanna’s OEIS A391810, attributed December 21, 2025. The conjecture is listed as (C.9) in revision 39 of the entry.

## Definitions and assumptions

    The column index is an integer with $0\le k\le \left\lfloor\frac{r+1}{2}\right\rfloor^2$, including the constant coefficient at `k = 0`. The sum ranges over all integer indices $j$. Negative powers are evaluated using inversion in $\mathbb{Q}((x))$. For row $2n$ the last column is $n^2$. The conjecture concerns every integer $n\ge 2$.
