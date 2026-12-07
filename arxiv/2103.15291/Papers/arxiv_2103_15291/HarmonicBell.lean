module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.LinearAlgebra.Lagrange

/-!
# Symmetric-Group Cycle-Index Bell Polynomials and Wang–Jia's Harmonic Identity

This module formalizes the modified complete Bell (symmetric-group cycle-index) polynomials
$\Omega_i(t_1, \dots, t_i)$, their exponential generating series, their explicit partition-tuple
expansion, and Wang–Jia's higher-order harmonic number identity from Section 6 of Takao Komatsu,
*Recurrence relations of poly-Cauchy numbers by the $r$-Stirling transform* (`arXiv:2103.15291v2`,
`main.tex`, lines 636–651):

* `cycleBellPoly`: division-free recursive definition over any semiring $R$,
  $$\Omega_0(t) = 1, \qquad
    \Omega_{m+1}(t) = \sum_{j=1}^{m+1} m^{\underline{j-1}} \, t_j \, \Omega_{m+1-j}(t),$$
  together with low-degree evaluations, support congruence, ring-homomorphism functoriality,
  weight homogeneity, and evaluation $\Omega_i(1, 1, \dots) = i!$ on the constant-$1$ sequence;
* `cycleBellSeries` and `exp_subst_sum_div_eq_cycleBellSeries`: formal
  exponential generating series identity
  $$\exp\!\left(\sum_{k=1}^\infty t_k \frac{X^k}{k}\right)
    = \sum_{i=0}^\infty \Omega_i(t) \frac{X^i}{i!}$$
  over any commutative $\mathbb{Q}$-algebra, together with additive-sequence convolution
  `cycleBellSeries_add`;
* `cycleBellPoly_eq_sum_partitions`: explicit partition-tuple sum formula
  $$\Omega_i(t) = \sum_{\substack{a_1 + 2 a_2 + \cdots + i a_i = i \\ a_1, \dots, a_i \ge 0}}
    \frac{i!}{a_1! \cdots a_i!} \prod_{r=1}^i \left(\frac{t_r}{r}\right)^{a_r};$$
* `factorial_mul_choose_mul_alternating_sum_eq_cycleBellPoly` and
  `alternating_sum_div_pow_eq_cycleBellPoly_div`: Wang–Jia's harmonic-Bell identity
  $$i! \, m \binom{m+n}{n} \sum_{k=0}^n (-1)^k \binom{n}{k} \frac{1}{(m+k)^{i+1}}
    = \Omega_i\!\left(H_{m+n} - H_{m-1}, H_{m+n}^{(2)} - H_{m-1}^{(2)}, \dots,
      H_{m+n}^{(i)} - H_{m-1}^{(i)}\right)$$
  for $m \ge 1$ and its $m = 1$ specialization used in Section 6;
* `cycleBellPoly_three_const_one_ne_bell`: concrete degree-$3$ witness contrasting
  $\Omega_3(1, 1, 1) = 6$ against the classical complete Bell number $B_3 = 5$.

## Main declarations

- `cycleBellPoly`, `cycleBellPoly_def`, `cycleBellPoly_zero`, `cycleBellPoly_succ`,
  `cycleBellPoly_succ_eq_sum_range`, `cycleBellPoly_one`, `cycleBellPoly_two`,
  `cycleBellPoly_three`, `cycleBellPoly_congr`, `map_cycleBellPoly`, `cycleBellPoly_const_one`,
  `cycleBellPoly_pow_mul`, `cycleBellPoly_eq_completeBellPoly`
- `cycleBellSeries`, `cycleBellSeries_def`,
  `coeff_cycleBellSeries`, `constantCoeff_cycleBellSeries`,
  `derivative_cycleBellSeries`, `exp_subst_sum_div_eq_cycleBellSeries`,
  `cycleBellSeries_add`
- `cycleBellPoly_eq_sum_partitions`, `cycleBellPoly_three_const_one_ne_bell`
- `genHarmonic_add_sub_genHarmonic_pred`,
  `factorial_mul_choose_mul_alternating_sum_eq_cycleBellPoly`,
  `alternating_sum_div_pow_eq_cycleBellPoly_div`

## Source correspondence

- `main.tex` (`arXiv:2103.15291v2`), Section 6, lines 637–644:
  `cycleBellPoly`, `cycleBellSeries`,
  `exp_subst_sum_div_eq_cycleBellSeries`, `cycleBellPoly_eq_sum_partitions`.
- `main.tex` (`arXiv:2103.15291v2`), Section 6, Equation
  (``, lines 647–650):
  `factorial_mul_choose_mul_alternating_sum_eq_cycleBellPoly`,
  `alternating_sum_div_pow_eq_cycleBellPoly_div`.

## Formalization Notes

In `main.tex` (`arXiv:2103.15291v2`), Section 6 contains two minor
typographical slips in the introductory display equations for $\Omega_i(t)$ preceding
``:
1. Line 639 prints $\exp\!\left(\sum_{k=1}^\infty t_k \frac{x^k}{k!}\right)$ with denominator $k!$
   rather than the cycle-index denominator $k$ of Wang and Jia (`\cite[(3.56)]{WJ}`), whereas both
   line 643 and identity `` (lines 647–649) use $\exp\!\left(\sum_{k=1}^\infty t_k
   \frac{x^k}{k}\right)$. At $(i, m, n) = (3, 1, 0)$, `` evaluates to $3! = 6 =
   \Omega_3(1, 1, 1)$, whereas the $k!$ convention yields the third Bell number $B_3 = 5 \ne 6$
   (`cycleBellPoly_three_const_one_ne_bell`).
2. Line 643 prints the second factor's exponent as $\left(\frac{t_2}{2}\right)^{a_1}$ instead of
   $\left(\frac{t_2}{2}\right)^{a_2}$ in $\prod_{r=1}^i \left(\frac{t_r}{r}\right)^{a_r}$
   (`cycleBellPoly_eq_sum_partitions`).
-/

@[expose] public section

namespace Papers.arxiv_2103_15291

/-! ### Cycle-index Bell polynomials over arbitrary semirings -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The modified complete Bell (symmetric-group cycle-index) polynomial
$\Omega_i(t_1, \dots, t_i)$ evaluated on a $1$-indexed sequence `t : ℕ → R` (with `t 0` unused),
defined recursively by $\Omega_0(t) = 1$ and
$\Omega_{m+1}(t) = \sum_{j=1}^{m+1} m^{\underline{j-1}} \, t_j \, \Omega_{m+1-j}(t)$. -/
def cycleBellPoly : ℕ → (ℕ → R) → R
  | 0, _ => 1
  | m + 1, t =>
      ∑ j ∈ (Finset.Icc 1 (m + 1)).attach,
        (m.descFactorial (j.1 - 1) : R) * t j.1 * cycleBellPoly (m + 1 - j.1) t
termination_by i _ => i
decreasing_by have hj := Finset.mem_Icc.mp j.2; omega

/-- Base value $\Omega_0(t) = 1$. -/
@[simp, grind =]
theorem cycleBellPoly_zero (t : ℕ → R) : cycleBellPoly 0 t = 1 := by rw [cycleBellPoly]

/-- Recursive formula
$\Omega_{m+1}(t) = \sum_{j=1}^{m+1} m^{\underline{j-1}} \, t_j \, \Omega_{m+1-j}(t)$. -/
theorem cycleBellPoly_succ (m : ℕ) (t : ℕ → R) :
    cycleBellPoly (m + 1) t =
      ∑ j ∈ Finset.Icc 1 (m + 1),
        (m.descFactorial (j - 1) : R) * t j * cycleBellPoly (m + 1 - j) t := by
  rw [cycleBellPoly]
  exact Finset.sum_attach (Finset.Icc 1 (m + 1))
    (fun j ↦ (m.descFactorial (j - 1) : R) * t j * cycleBellPoly (m + 1 - j) t)

/-- Pattern-matching unfolding of `cycleBellPoly`. -/
theorem cycleBellPoly_def (i : ℕ) (t : ℕ → R) :
    cycleBellPoly i t =
      match i with
      | 0 => 1
      | m + 1 =>
          ∑ j ∈ Finset.Icc 1 (m + 1),
            (m.descFactorial (j - 1) : R) * t j * cycleBellPoly (m + 1 - j) t := by
  cases i with
  | zero => exact cycleBellPoly_zero t
  | succ m => exact cycleBellPoly_succ m t

/-- Zero-indexed `Finset.range` form of the recurrence:
$\Omega_{m+1}(t) = \sum_{r=0}^m m^{\underline{r}} \, t_{r+1} \, \Omega_{m-r}(t)$. -/
theorem cycleBellPoly_succ_eq_sum_range (m : ℕ) (t : ℕ → R) :
    cycleBellPoly (m + 1) t =
      ∑ r ∈ Finset.range (m + 1),
        (m.descFactorial r : R) * t (r + 1) * cycleBellPoly (m - r) t := by
  rw [cycleBellPoly_succ]
  refine (Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_).symm
  · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos r, by omega⟩
  · intro r₁ _ r₂ _ h; exact Nat.succ.inj h
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _; simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

/-- First cycle-index Bell polynomial: $\Omega_1(t) = t_1$. -/
@[simp, grind =]
theorem cycleBellPoly_one (t : ℕ → R) : cycleBellPoly 1 t = t 1 := by
  rw [cycleBellPoly_succ_eq_sum_range, Finset.sum_range_one]; simp

/-- Second cycle-index Bell polynomial: $\Omega_2(t) = t_1^2 + t_2$. -/
theorem cycleBellPoly_two (t : ℕ → R) : cycleBellPoly 2 t = t 1 ^ 2 + t 2 := by
  rw [cycleBellPoly_succ_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]; simp [sq]

/-- Support congruence: $\Omega_i(t)$ depends only on $t_1, \dots, t_i$. -/
theorem cycleBellPoly_congr {i : ℕ} {s t : ℕ → R}
    (h : ∀ k, 1 ≤ k → k ≤ i → s k = t k) :
    cycleBellPoly i s = cycleBellPoly i t := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ m =>
      rw [cycleBellPoly_succ, cycleBellPoly_succ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [h j hj.1 hj.2, ih (m + 1 - j) (by omega) fun k hk1 hk2 ↦ h k hk1 (by omega)]

/-- Ring homomorphism compatibility of `cycleBellPoly`. -/
theorem map_cycleBellPoly {S : Type*} [Semiring S] (f : R →+* S) (i : ℕ) (t : ℕ → R) :
    f (cycleBellPoly i t) = cycleBellPoly i (fun k ↦ f (t k)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ m =>
      rw [cycleBellPoly_succ, cycleBellPoly_succ, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [map_mul, map_mul, map_natCast, ih (m + 1 - j) (by omega)]

/-- Evaluation on the constant-$1$ sequence: $\Omega_i(1, 1, \dots) = i!$ for every
$i \in \mathbb{N}$. -/
theorem cycleBellPoly_const_one (i : ℕ) :
    cycleBellPoly i (fun _ ↦ (1 : R)) = (i.factorial : R) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ m =>
      rw [cycleBellPoly_succ_eq_sum_range]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          (m.descFactorial r : R) * 1 * cycleBellPoly (m - r) (fun _ ↦ (1 : R)) =
            (m.factorial : R) := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [mul_one, ih (m - r) (by omega), ← Nat.cast_mul, mul_comm,
          Nat.factorial_mul_descFactorial (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Nat.cast_mul, Nat.factorial_succ]

end Semiring

/-! ### Commutative-semiring properties -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Third cycle-index Bell polynomial over a commutative semiring:
$\Omega_3(t) = t_1^3 + 3 t_1 t_2 + 2 t_3$. -/
theorem cycleBellPoly_three (t : ℕ → R) :
    cycleBellPoly 3 t = t 1 ^ 3 + 3 * t 1 * t 2 + 2 * t 3 := by
  rw [cycleBellPoly_succ_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, cycleBellPoly_two,
    Nat.descFactorial_one, Nat.cast_ofNat, Nat.reduceSub, cycleBellPoly_one,
    Nat.descFactorial_self, Nat.factorial_two, Nat.sub_self, cycleBellPoly_zero, mul_one]
  ring

/-- Weight homogeneity: $\Omega_i(r^k t_k) = r^i \Omega_i(t)$ for every $r \in R$ and
$i \in \mathbb{N}$. -/
theorem cycleBellPoly_pow_mul (i : ℕ) (r : R) (t : ℕ → R) :
    cycleBellPoly i (fun k ↦ r ^ k * t k) = r ^ i * cycleBellPoly i t := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ m =>
      rw [cycleBellPoly_succ, cycleBellPoly_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hpow : r ^ j * r ^ (m + 1 - j) = r ^ (m + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hj.2]
      rw [ih (m + 1 - j) (by omega)]
      calc
        (m.descFactorial (j - 1) : R) * (r ^ j * t j) *
            (r ^ (m + 1 - j) * cycleBellPoly (m + 1 - j) t) =
          (r ^ j * r ^ (m + 1 - j)) *
            ((m.descFactorial (j - 1) : R) * t j * cycleBellPoly (m + 1 - j) t) := by ring
        _ = r ^ (m + 1) *
            ((m.descFactorial (j - 1) : R) * t j * cycleBellPoly (m + 1 - j) t) := by rw [hpow]

end CommSemiring

/-- Relation to complete exponential Bell polynomials:
$\Omega_i(t_1, \dots, t_i) = B_i(0! \, t_1, 1! \, t_2, \dots, (i - 1)! \, t_i)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem cycleBellPoly_eq_completeBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (i : ℕ) (t : ℕ → R) :
    cycleBellPoly i t =
      Combinatorics.completeBellPoly i (fun k ↦ ((k - 1).factorial : R) * t k) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ m =>
      rw [cycleBellPoly_succ_eq_sum_range, Combinatorics.completeBellPoly_succ_eq_sum_choose]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hdesc : (m.descFactorial j : R) = (j.factorial : R) * (m.choose j : R) := by
        rw [← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]
      rw [ih (m - j) (by omega), hdesc, Nat.add_sub_cancel]
      ring

/-! ### Exponential generating series over commutative `ℚ`-algebras -/

section AlgebraRat

open PowerSeries

/-- The exponential generating formal power series
$\sum_{i=0}^\infty \Omega_i(t) \frac{X^i}{i!} \in R\llbracket X\rrbracket$ of the cycle-index Bell
polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
def cycleBellSeries (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun i ↦ cycleBellPoly i t * algebraMap ℚ R (1 / (i.factorial : ℚ))

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Unfolding equation for `cycleBellSeries`. -/
theorem cycleBellSeries_def (t : ℕ → R) :
    cycleBellSeries R t =
      PowerSeries.mk fun i ↦ cycleBellPoly i t * algebraMap ℚ R (1 / (i.factorial : ℚ)) := rfl

/-- Coefficient of $X^i$ in `cycleBellSeries`:
$[X^i]\, \mathrm{cycleBellSeries}\, R\, t = \Omega_i(t) / i!$. -/
@[simp, grind =]
theorem coeff_cycleBellSeries (t : ℕ → R) (i : ℕ) :
    coeff i (cycleBellSeries R t) =
      cycleBellPoly i t * algebraMap ℚ R (1 / (i.factorial : ℚ)) :=
  coeff_mk i _

/-- Constant term of `cycleBellSeries` equals $1$. -/
@[simp, grind =]
theorem constantCoeff_cycleBellSeries (t : ℕ → R) :
    constantCoeff (cycleBellSeries R t) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cycleBellSeries]; simp

private lemma eq_of_mul_succ_natCast_eq {a b : R} {n : ℕ}
    (h : a * (n + 1 : R) = b * (n + 1 : R)) : a = b := by
  have hn : (n + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hcast : (n + 1 : R) * algebraMap ℚ R (1 / (n + 1 : ℚ)) = 1 := by
    have hq : ((n + 1 : ℚ) * (1 / (n + 1 : ℚ))) = 1 := mul_one_div_cancel hn
    calc
      (n + 1 : R) * algebraMap ℚ R (1 / (n + 1 : ℚ)) =
          algebraMap ℚ R (n + 1 : ℚ) * algebraMap ℚ R (1 / (n + 1 : ℚ)) := by simp
      _ = algebraMap ℚ R ((n + 1 : ℚ) * (1 / (n + 1 : ℚ))) := (map_mul _ _ _).symm
      _ = 1 := by rw [hq, map_one]
  calc
    a = a * ((n + 1 : R) * algebraMap ℚ R (1 / (n + 1 : ℚ))) := by rw [hcast, mul_one]
    _ = (a * (n + 1 : R)) * algebraMap ℚ R (1 / (n + 1 : ℚ)) := by ring
    _ = (b * (n + 1 : R)) * algebraMap ℚ R (1 / (n + 1 : ℚ)) := by rw [h]
    _ = b * ((n + 1 : R) * algebraMap ℚ R (1 / (n + 1 : ℚ))) := by ring
    _ = b := by rw [hcast, mul_one]

/-- Uniqueness of solutions to linear first-order formal differential equations `d⁄dX f = f * a`
with prescribed constant coefficient in `R⟦X⟧` over a commutative `ℚ`-algebra `R`. -/
private lemma eq_of_constantCoeff_eq_of_derivative_eq_mul {f g a : R⟦X⟧}
    (h0 : constantCoeff f = constantCoeff g)
    (hf : d⁄dX f = f * a) (hg : d⁄dX g = g * a) : f = g := by
  have hcoeff : ∀ n, coeff n f = coeff n g := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa using h0
      | succ m =>
        have hmul : coeff m (f * a) = coeff m (g * a) := by
          rw [coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp
          rw [ih p.1 (by omega)]
        have hdf : coeff m (d⁄dX f) = coeff m (d⁄dX g) := by rw [hf, hg, hmul]
        rw [coeff_derivative, coeff_derivative] at hdf
        exact eq_of_mul_succ_natCast_eq hdf
  ext n
  exact hcoeff n

/-- Formal differential equation satisfied by `cycleBellSeries`:
$\frac{d}{dX} \sum_{i=0}^\infty \Omega_i(t) \frac{X^i}{i!}
  = \left(\sum_{i=0}^\infty \Omega_i(t) \frac{X^i}{i!}\right) \sum_{r=0}^\infty t_{r+1} X^r$. -/
theorem derivative_cycleBellSeries (t : ℕ → R) :
    d⁄dX (cycleBellSeries R t) =
      cycleBellSeries R t * PowerSeries.mk fun r ↦ t (r + 1) := by
  ext m
  rw [coeff_derivative, coeff_cycleBellSeries, cycleBellPoly_succ_eq_sum_range, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hm1_rat : (m + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hfac_step :
      algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * (m + 1 : R) =
        algebraMap ℚ R (1 / (m.factorial : ℚ)) := by
    have h1 : (m + 1 : R) = algebraMap ℚ R (m + 1 : ℚ) := by simp
    rw [h1, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hm1_rat]
  rw [mul_assoc, hfac_step, Finset.sum_mul]
  -- Reindex `p ∈ range (m + 1)` by `r = m - p` on the RHS product expansion.
  have hrhs :
      (∑ p ∈ Finset.range (m + 1),
          coeff p (cycleBellSeries R t) * coeff (m - p) (PowerSeries.mk fun r ↦ t (r + 1))) =
        ∑ r ∈ Finset.range (m + 1),
          coeff (m - r) (cycleBellSeries R t) * t (r + 1) := by
    refine Finset.sum_bij (fun p _ ↦ m - p) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_range] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_range] at hp₁ hp₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro p hp; rw [Finset.mem_range] at hp; rw [coeff_mk, show m - (m - p) = p by omega]
  rw [hrhs]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr; rw [coeff_cycleBellSeries]
  have hdesc_rat :
      (m.descFactorial r : R) * algebraMap ℚ R (1 / (m.factorial : ℚ)) =
        algebraMap ℚ R (1 / ((m - r).factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R) (m.descFactorial r), ← map_mul]
    congr 1
    have hnat : (m - r).factorial * m.descFactorial r = m.factorial :=
      Nat.factorial_mul_descFactorial (by omega)
    have hq : ((m - r).factorial : ℚ) * (m.descFactorial r : ℚ) = (m.factorial : ℚ) := by
      exact_mod_cast hnat
    have hmr_ne : ((m - r).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : (m.factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_one_div, div_eq_div_iff hm_ne hmr_ne, one_mul, mul_comm, hq]
  calc
    (m.descFactorial r : R) * t (r + 1) * cycleBellPoly (m - r) t *
        algebraMap ℚ R (1 / (m.factorial : ℚ)) =
      cycleBellPoly (m - r) t *
        ((m.descFactorial r : R) * algebraMap ℚ R (1 / (m.factorial : ℚ))) * t (r + 1) := by ring
    _ = cycleBellPoly (m - r) t * algebraMap ℚ R (1 / ((m - r).factorial : ℚ)) * t (r + 1) := by
      rw [hdesc_rat]

/-- Formal exponential generating function of the cycle-index Bell polynomials:
$$\exp\!\left(\sum_{k=1}^\infty t_k \frac{X^k}{k}\right)
  = \sum_{i=0}^\infty \Omega_i(t) \frac{X^i}{i!}$$
in $R\llbracket X\rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem exp_subst_sum_div_eq_cycleBellSeries (t : ℕ → R) :
    (PowerSeries.exp R).subst
        (PowerSeries.mk fun k ↦ if k = 0 then 0 else t k * algebraMap ℚ R (1 / (k : ℚ))) =
      cycleBellSeries R t := by
  let g : R⟦X⟧ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else t k * algebraMap ℚ R (1 / (k : ℚ))
  have hg0 : g.constantCoeff = 0 := by simp [g]
  have hg_subst : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have hdg : d⁄dX g = PowerSeries.mk fun r ↦ t (r + 1) := by
    ext r
    rw [coeff_derivative, coeff_mk, coeff_mk]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hr_ne : (r + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero r
    have hcancel : algebraMap ℚ R (1 / ((r + 1 : ℕ) : ℚ)) * (r + 1 : R) = 1 := by
      have h1 : (r + 1 : R) = algebraMap ℚ R ((r + 1 : ℕ) : ℚ) := by simp
      rw [h1, ← map_mul]
      have hq : (1 / ((r + 1 : ℕ) : ℚ)) * ((r + 1 : ℕ) : ℚ) = 1 := by
        push_cast
        exact one_div_mul_cancel hr_ne
      rw [hq, map_one]
    rw [mul_assoc, hcancel, mul_one]
  refine eq_of_constantCoeff_eq_of_derivative_eq_mul ?_ ?_ (derivative_cycleBellSeries t)
  · rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hg0, constantCoeff_exp,
      map_one, constantCoeff_cycleBellSeries]
  · rw [derivative_subst hg_subst, derivative_exp, hdg]

private lemma constantCoeff_exp_subst {u : R⟦X⟧} (hu : u.constantCoeff = 0) :
    PowerSeries.constantCoeff ((exp R).subst u) = 1 := by
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hu, constantCoeff_exp, map_one]

/-- Addition law for exponential composition of formal power series with zero constant term:
$\exp(u + v) = \exp(u) \exp(v)$ in $R\llbracket X\rrbracket$. -/
private lemma exp_subst_add {u v : R⟦X⟧} (hu : u.constantCoeff = 0) (hv : v.constantCoeff = 0) :
    (exp R).subst (u + v) = (exp R).subst u * (exp R).subst v := by
  have hu_s : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have hv_s : HasSubst v := HasSubst.of_constantCoeff_zero' hv
  have huv_0 : (u + v).constantCoeff = 0 := by rw [map_add, hu, hv, add_zero]
  have huv_s : HasSubst (u + v) := HasSubst.of_constantCoeff_zero' huv_0
  refine eq_of_constantCoeff_eq_of_derivative_eq_mul (a := d⁄dX u + d⁄dX v) ?_ ?_ ?_
  · rw [constantCoeff_exp_subst huv_0, map_mul, constantCoeff_exp_subst hu,
      constantCoeff_exp_subst hv, mul_one]
  · rw [derivative_subst huv_s, derivative_exp, map_add]
  · rw [Derivation.leibniz, derivative_subst hu_s, derivative_subst hv_s, derivative_exp,
      smul_eq_mul, smul_eq_mul]
    ring

/-- Finite-sum exponential law $\exp\!\left(\sum_{r \in s} u_r\right) = \prod_{r \in s} \exp(u_r)$
for formal power series with zero constant term. -/
private lemma exp_subst_sum {ι : Type*} (s : Finset ι) (u : ι → R⟦X⟧)
    (hu : ∀ r ∈ s, (u r).constantCoeff = 0) :
    (exp R).subst (∑ r ∈ s, u r) = ∏ r ∈ s, (exp R).subst (u r) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [subst_zero_eq_C_constantCoeff]
  | insert a s ha ih =>
    have ha0 : (u a).constantCoeff = 0 := hu a (Finset.mem_insert_self a s)
    have hs0 : (∑ r ∈ s, u r).constantCoeff = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun r hr ↦ hu r (Finset.mem_insert_of_mem hr)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, exp_subst_add ha0 hs0,
      ih fun r hr ↦ hu r (Finset.mem_insert_of_mem hr)]

/-- Additive-sequence factorization of `cycleBellSeries`:
$\sum_{i=0}^\infty \Omega_i(s + t) \frac{X^i}{i!}
  = \left(\sum_{i=0}^\infty \Omega_i(s) \frac{X^i}{i!}\right)
    \left(\sum_{i=0}^\infty \Omega_i(t) \frac{X^i}{i!}\right)$. -/
theorem cycleBellSeries_add (s t : ℕ → R) :
    cycleBellSeries R (fun k ↦ s k + t k) = cycleBellSeries R s * cycleBellSeries R t := by
  let gs : R⟦X⟧ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else s k * algebraMap ℚ R (1 / (k : ℚ))
  let gt : R⟦X⟧ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else t k * algebraMap ℚ R (1 / (k : ℚ))
  have hsum : (PowerSeries.mk fun k ↦
      if k = 0 then 0 else (s k + t k) * algebraMap ℚ R (1 / (k : ℚ))) = gs + gt := by
    ext k
    simp only [coeff_mk, map_add, gs, gt]
    split_ifs <;> ring
  rw [← exp_subst_sum_div_eq_cycleBellSeries, ← exp_subst_sum_div_eq_cycleBellSeries s,
    ← exp_subst_sum_div_eq_cycleBellSeries t, hsum]
  exact exp_subst_add (by simp [gs]) (by simp [gt])

/-- Coefficient extraction for $\exp(c X^w)$ ($w \ge 1$). -/
private lemma coeff_exp_subst_C_mul_X_pow (c : R) {w : ℕ} (hw : 1 ≤ w) (n : ℕ) :
    coeff n ((exp R).subst (C c * X ^ w)) =
      if w ∣ n then c ^ (n / w) * algebraMap ℚ R (1 / ((n / w).factorial : ℚ)) else 0 := by
  have hw0 : w ≠ 0 := by omega
  have hcomp : (exp R).subst (C c * X ^ w) = (rescale c (exp R)).subst (X ^ w) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' c) (HasSubst.X_pow hw0)]
    congr 1
    have hpoly : C c * (X : R⟦X⟧) = ((Polynomial.C c * Polynomial.X : Polynomial R) : R⟦X⟧) := by
      simp
    rw [smul_eq_C_mul, hpoly, subst_coe (HasSubst.X_pow hw0)]
    simp
  rw [hcomp, coeff_subst_X_pow hw0, Algebra.algebraMap_self, RingHom.id_apply, coeff_rescale,
    coeff_exp]

/-- Coefficient of $\prod_{r : \mathrm{Fin}\,m} \exp(c_r X^{w_r})$ at degree $d \le B$ as a sum over
bounded exponent tuples. -/
private lemma coeff_prod_exp_subst_C_mul_X_pow (B : ℕ) :
    ∀ (m : ℕ) {d : ℕ} (_hd : d ≤ B) (w : Fin m → ℕ) (_hw : ∀ r, 1 ≤ w r) (c : Fin m → R),
      coeff d (∏ r : Fin m, (exp R).subst (C (c r) * X ^ w r)) =
        ∑ a ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (B + 1)).filter
            (fun a ↦ ∑ r : Fin m, w r * a r = d),
          ∏ r : Fin m, (c r ^ a r * algebraMap ℚ R (1 / ((a r).factorial : ℚ)))
  | 0, d, _, w, _, c => by
    rw [Fin.prod_univ_zero]
    cases d with
    | zero =>
      rw [coeff_one, ite_eq_left rfl, Finset.sum_eq_single Fin.elim0]
      · simp
      · intro a _ ha
        exact absurd (Subsingleton.elim a Fin.elim0) ha
      · intro hmem
        exact absurd (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun r ↦ Fin.elim0 r, by simp⟩) hmem
    | succ d =>
      rw [coeff_one, ite_eq_right (Nat.succ_ne_zero d), Finset.sum_eq_zero]
      intro a ha
      simp at ha
  | m + 1, d, hd, w, hw, c => by
    rw [Fin.prod_univ_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hw0 : 1 ≤ w 0 := hw 0
    have hstep :
        (∑ p ∈ Finset.range (d + 1),
            coeff p ((exp R).subst (C (c 0) * X ^ w 0)) *
              coeff (d - p)
                (∏ r : Fin m, (exp R).subst (C (c r.succ) * X ^ w r.succ))) =
          ∑ a₀ ∈ (Finset.range (B + 1)).filter (fun a₀ ↦ w 0 * a₀ ≤ d),
            (c 0 ^ a₀ * algebraMap ℚ R (1 / (a₀.factorial : ℚ))) *
              coeff (d - w 0 * a₀)
                (∏ r : Fin m, (exp R).subst (C (c r.succ) * X ^ w r.succ)) := by
      symm
      refine Finset.sum_bij_ne_zero (fun a₀ _ _ ↦ w 0 * a₀) ?_ ?_ ?_ ?_
      · intro a₀ ha₀ _; rw [Finset.mem_filter] at ha₀; exact Finset.mem_range.mpr (by omega)
      · intro a₁ _ _ a₂ _ _ heq; exact Nat.eq_of_mul_eq_mul_left hw0 heq
      · intro p hp hne
        rw [Finset.mem_range] at hp; rw [coeff_exp_subst_C_mul_X_pow (c 0) hw0 p] at hne
        have hdvd : w 0 ∣ p := by by_contra hndvd; simp [hndvd] at hne
        have hmul : w 0 * (p / w 0) = p := Nat.mul_div_cancel' hdvd
        have hne' : (c 0 ^ (p / w 0) * algebraMap ℚ R (1 / ((p / w 0).factorial : ℚ))) *
            coeff (d - w 0 * (p / w 0))
              (∏ r : Fin m, (exp R).subst (C (c r.succ) * X ^ w r.succ)) ≠ 0 := by
          rw [ite_eq_left hdvd] at hne; rwa [hmul]
        refine ⟨p / w 0, ?_, hne', hmul⟩
        rw [Finset.mem_filter, Finset.mem_range]
        have hle : p / w 0 ≤ p := Nat.div_le_self p (w 0); omega
      · intro a₀ _ _
        rw [coeff_exp_subst_C_mul_X_pow (c 0) hw0 (w 0 * a₀),
          ite_eq_left (dvd_mul_right (w 0) a₀), Nat.mul_div_cancel_left a₀ hw0]
    rw [hstep]
    have hexpand : ∀ a₀ ∈ (Finset.range (B + 1)).filter (fun a₀ ↦ w 0 * a₀ ≤ d),
        (c 0 ^ a₀ * algebraMap ℚ R (1 / (a₀.factorial : ℚ))) *
          coeff (d - w 0 * a₀) (∏ r : Fin m, (exp R).subst (C (c r.succ) * X ^ w r.succ)) =
        ∑ a' ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (B + 1)).filter
            (fun a' ↦ ∑ r : Fin m, w r.succ * a' r = d - w 0 * a₀),
          (c 0 ^ a₀ * algebraMap ℚ R (1 / (a₀.factorial : ℚ))) *
            ∏ r : Fin m, (c r.succ ^ a' r * algebraMap ℚ R (1 / ((a' r).factorial : ℚ))) :=
      fun a₀ _ ↦ by
        rw [coeff_prod_exp_subst_C_mul_X_pow B m (by omega) (fun r ↦ w r.succ)
          (fun r ↦ hw r.succ) (fun r ↦ c r.succ), Finset.mul_sum]
    rw [Finset.sum_congr rfl hexpand, ← Finset.sum_sigma
      (s := (Finset.range (B + 1)).filter (fun a₀ ↦ w 0 * a₀ ≤ d))
      (t := fun a₀ ↦ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (B + 1)).filter
        (fun a' ↦ ∑ r : Fin m, w r.succ * a' r = d - w 0 * a₀))
      (f := fun p ↦ (c 0 ^ p.1 * algebraMap ℚ R (1 / (p.1.factorial : ℚ))) *
        ∏ r : Fin m, (c r.succ ^ p.2 r * algebraMap ℚ R (1 / ((p.2 r).factorial : ℚ))))]
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range] at hp ⊢
      refine ⟨fun i ↦ Fin.cases hp.1.1 (fun r ↦ hp.2.1 r) i, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      have h1 := hp.1.2; have h2 := hp.2.2; omega
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := by simpa using congr_fun heq 0
      have h2 : p₁.2 = p₂.2 := funext fun r ↦ by simpa using congr_fun heq r.succ
      cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
    · intro a ha
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ha
      refine ⟨⟨a 0, fun r ↦ a r.succ⟩, ?_, funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      have hsum : w 0 * a 0 + ∑ r : Fin m, w r.succ * a r.succ = d := by
        simpa [Fin.sum_univ_succ] using ha.2
      exact ⟨⟨ha.1 0, by omega⟩, ⟨fun r ↦ ha.1 r.succ, by omega⟩⟩
    · intro p _; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]

end AlgebraRat

/-! ### Explicit partition-tuple formula and Bell-number benchmark -/

section PartitionFormula

/-- Explicit partition-tuple expansion of the cycle-index Bell polynomial over any commutative
$\mathbb{Q}$-algebra $R$:
$$\Omega_i(t) = \sum_{\substack{a \in \{0, \dots, i\}^i \\ \sum_{r=1}^i r a_r = i}}
  \frac{i!}{\prod_{r=1}^i a_r!} \prod_{r=1}^i \left(\frac{t_r}{r}\right)^{a_r}.$$ -/
theorem cycleBellPoly_eq_sum_partitions {R : Type*} [CommRing R] [Algebra ℚ R]
    (i : ℕ) (t : ℕ → R) :
    cycleBellPoly i t =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.range (i + 1)).filter
          (fun a ↦ ∑ r : Fin i, (r.1 + 1) * a r = i),
        algebraMap ℚ R ((i.factorial : ℚ) / ∏ r : Fin i, ((a r).factorial : ℚ)) *
          ∏ r : Fin i, (t (r.1 + 1) * algebraMap ℚ R (1 / (r.1 + 1 : ℚ))) ^ a r := by
  let tT : ℕ → R := fun k ↦ if k ≤ i then t k else 0
  let c : Fin i → R := fun r ↦ t (r.1 + 1) * algebraMap ℚ R (1 / (r.1 + 1 : ℚ))
  let gT : PowerSeries R :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else tT k * algebraMap ℚ R (1 / (k : ℚ))
  have hgT_eq : gT = ∑ r : Fin i, PowerSeries.C (c r) * PowerSeries.X ^ (r.1 + 1) := by
    ext k; rw [PowerSeries.coeff_mk, map_sum]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hki : k ≤ i
      · have hlt : k - 1 < i := by omega
        rw [ite_eq_right hk0, Finset.sum_eq_single (⟨k - 1, hlt⟩ : Fin i)]
        · have hk1 : k - 1 + 1 = k := by omega
          have hk1_rat : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left hk1.symm]
          simp only [tT, hki, ↓reduceIte, c, hk1, hk1_rat]
        · intro r _ hr
          have hne : r.1 + 1 ≠ k := fun h ↦ hr (Fin.ext (by dsimp; omega))
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hne.symm]
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right hk0, Finset.sum_eq_zero]
        · simp [tT, hki]
        · intro r _; rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega : k ≠ r.1 + 1)]
  have hprod : (PowerSeries.exp R).subst gT =
      ∏ r : Fin i, (PowerSeries.exp R).subst (PowerSeries.C (c r) * PowerSeries.X ^ (r.1 + 1)) := by
    rw [hgT_eq]; exact exp_subst_sum Finset.univ _ fun r _ ↦ by simp
  have hcoeff := congrArg (PowerSeries.coeff i)
    ((exp_subst_sum_div_eq_cycleBellSeries tT).symm.trans hprod)
  rw [coeff_cycleBellSeries,
    coeff_prod_exp_subst_C_mul_X_pow i i le_rfl (fun r ↦ r.1 + 1)
      (fun r ↦ Nat.succ_pos r.1) c] at hcoeff
  rw [show cycleBellPoly i tT = cycleBellPoly i t from
    cycleBellPoly_congr fun k _ hki ↦ by simp [tT, hki]] at hcoeff
  have hfac_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hcancel :
      algebraMap ℚ R (1 / (i.factorial : ℚ)) * algebraMap ℚ R (i.factorial : ℚ) = 1 := by
    rw [← map_mul, one_div_mul_cancel hfac_ne, map_one]
  calc cycleBellPoly i t
      = (cycleBellPoly i t * algebraMap ℚ R (1 / (i.factorial : ℚ))) *
          algebraMap ℚ R (i.factorial : ℚ) := by rw [mul_assoc, hcancel, mul_one]
    _ = (∑ a ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.range (i + 1)).filter
            (fun a ↦ ∑ r : Fin i, (r.1 + 1) * a r = i),
          ∏ r : Fin i, (c r ^ a r * algebraMap ℚ R (1 / ((a r).factorial : ℚ)))) *
          algebraMap ℚ R (i.factorial : ℚ) := by rw [hcoeff]
    _ = ∑ a ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.range (i + 1)).filter
            (fun a ↦ ∑ r : Fin i, (r.1 + 1) * a r = i),
          algebraMap ℚ R ((i.factorial : ℚ) / ∏ r : Fin i, ((a r).factorial : ℚ)) *
            ∏ r : Fin i, (c r) ^ a r := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.prod_mul_distrib]
      have hrat : (∏ r : Fin i, algebraMap ℚ R (1 / ((a r).factorial : ℚ))) *
            algebraMap ℚ R (i.factorial : ℚ) =
          algebraMap ℚ R ((i.factorial : ℚ) / ∏ r : Fin i, ((a r).factorial : ℚ)) := by
        rw [← map_prod, ← map_mul]; congr 1; simp_rw [one_div]
        rw [Finset.prod_inv_distrib, inv_mul_eq_div]
      calc ((∏ r : Fin i, c r ^ a r) *
              ∏ r : Fin i, algebraMap ℚ R (1 / ((a r).factorial : ℚ))) *
            algebraMap ℚ R (i.factorial : ℚ)
          = ((∏ r : Fin i, algebraMap ℚ R (1 / ((a r).factorial : ℚ))) *
              algebraMap ℚ R (i.factorial : ℚ)) * ∏ r : Fin i, c r ^ a r := by ring
        _ = algebraMap ℚ R ((i.factorial : ℚ) / ∏ r : Fin i, ((a r).factorial : ℚ)) *
              ∏ r : Fin i, c r ^ a r := by rw [hrat]

/-- Concrete degree-$3$ witness contrasting the cycle-index Bell polynomial
$\Omega_3(1, 1, 1) = 6$ (exponential generating function $\exp(\sum_{k \ge 1} t_k X^k / k)$) with
the classical complete Bell number $B_3 = 5$ (exponential generating function
$\exp(\sum_{k \ge 1} t_k X^k / k!)$). -/
theorem cycleBellPoly_three_const_one_ne_bell :
    cycleBellPoly 3 (fun _ ↦ (1 : ℚ)) = 6 ∧
      (Nat.bell 3 : ℚ) = 5 ∧
      cycleBellPoly 3 (fun _ ↦ (1 : ℚ)) ≠ (Nat.bell 3 : ℚ) := by
  have hc : cycleBellPoly 3 (fun _ ↦ (1 : ℚ)) = 6 := by
    rw [cycleBellPoly_const_one]; norm_num [Nat.factorial]
  have hbNat : Nat.bell 3 = 5 := by
    have hIic : Finset.Iic 2 = {0, 1, 2} := Finset.eq_of_veq rfl
    simp [Nat.bell_succ 2, hIic]
  have hb : (Nat.bell 3 : ℚ) = 5 := by exact_mod_cast hbNat
  exact ⟨hc, hb, by rw [hc, hb]; norm_num⟩

end PartitionFormula

/-! ### Wang–Jia's harmonic-Bell identity and specializations -/

section WangJia

open Harmonic

section WangJiaHelpers

open Polynomial

private lemma mul_choose_mul_factorial_eq_prod_range (m n : ℕ) :
    (m : ℝ) * ((m + n).choose n : ℝ) * (n.factorial : ℝ) =
      ∏ j ∈ Finset.range (n + 1), ((m : ℝ) + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : (m + (n + 1)).choose (n + 1) * (n + 1) = (m + n + 1) * (m + n).choose n := by
      have h := Nat.add_one_mul_choose_eq (m + n) n
      simpa [Nat.add_assoc, mul_comm] using h.symm
    have hch_r :
        (((m + (n + 1)).choose (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
          ((m + n + 1 : ℕ) : ℝ) * ((m + n).choose n : ℝ) := by
      exact_mod_cast hch
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    calc
      (m : ℝ) * ((m + (n + 1)).choose (n + 1) : ℝ) *
          (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) =
        (m : ℝ) * (((m + (n + 1)).choose (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
          (n.factorial : ℝ) := by ring
      _ = ((m : ℝ) * ((m + n).choose n : ℝ) * (n.factorial : ℝ)) *
          ((m + n + 1 : ℕ) : ℝ) := by rw [hch_r]; ring
      _ = (∏ j ∈ Finset.range (n + 1), ((m : ℝ) + (j : ℝ))) *
          ((m : ℝ) + ((n + 1 : ℕ) : ℝ)) := by rw [ih]; congr 1; push_cast; ring

private lemma prod_range_sub_eq (m : ℕ) :
    ∏ j ∈ Finset.range m, ((j : ℝ) - (m : ℝ)) = (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))) =
        ∏ k ∈ Finset.range m, ((k : ℝ) - (m : ℝ)) :=
      Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
    rw [hshift, ih, Nat.factorial_succ, pow_succ]; push_cast; ring

private lemma prod_range_erase_sub_eq {n k : ℕ} (hk : k ≤ n) :
    ∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℝ) - (k : ℝ)) =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | succ n ih =>
    rcases Nat.of_le_succ hk with hkn | rfl
    · have hne : k ≠ n + 1 := by omega
      have herase :
          (Finset.range (n + 2)).erase k = insert (n + 1) ((Finset.range (n + 1)).erase k) := by
        rw [Finset.range_add_one, Finset.erase_insert_of_ne hne.symm]
      have hcast : ((n + 1 : ℕ) : ℝ) - (k : ℝ) = ((n - k + 1 : ℕ) : ℝ) := by
        rw [show n + 1 = (n - k + 1) + k by omega]; push_cast; ring
      rw [herase, Finset.prod_insert (by simp), ih hkn, show n + 1 - k = n - k + 1 by omega,
        Nat.factorial_succ, hcast]
      push_cast; ring
    · have herase : (Finset.range (n + 2)).erase (n + 1) = Finset.range (n + 1) := by
        rw [Finset.range_add_one, Finset.erase_insert (by simp)]
      rw [herase, prod_range_sub_eq, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]

/-- Polynomial partial-fraction numerator identity over `ℝ[X]` obtained from Lagrange
interpolation at the nodes $m, m + 1, \dots, m + n$:
$$m \binom{m+n}{n} \sum_{k=0}^n \frac{(-1)^k \binom{n}{k}}{m+k}
    \prod_{\substack{0 \le j \le n \\ j \ne k}} \left(1 - \frac{X}{m+j}\right) = 1.$$ -/
private lemma partial_fraction_poly_eq_one {m n : ℕ} (hm : 1 ≤ m) :
    C ((m : ℝ) * ((m + n).choose n : ℝ)) *
      (∑ k ∈ Finset.range (n + 1),
        C ((-1 : ℝ) ^ k * (n.choose k : ℝ) * ((m : ℝ) + (k : ℝ))⁻¹) *
          ∏ j ∈ (Finset.range (n + 1)).erase k,
            (1 - C (((m : ℝ) + (j : ℝ))⁻¹) * X)) = (1 : ℝ[X]) := by
  let v : ℕ → ℝ := fun j ↦ (m : ℝ) + (j : ℝ)
  have hv_pos : ∀ j, 0 < v j := fun j ↦ by dsimp [v]; positivity
  have hv_inj : Set.InjOn v (Finset.range (n + 1)) := by
    intro a _ b _ hab
    dsimp [v] at hab
    exact Nat.cast_injective (add_left_cancel hab)
  have hlag := Lagrange.sum_basis hv_inj ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  conv_rhs => rw [← hlag]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  -- Express each factor `1 - v_j⁻¹ X` as `v_j⁻¹ (v_j - X)`.
  have hlin : ∀ j : ℕ,
      (1 : ℝ[X]) - C (((m : ℝ) + (j : ℝ))⁻¹) * X = C ((v j)⁻¹) * (C (v j) - X) := by
    intro j
    have hvj : (v j)⁻¹ * v j = 1 := inv_mul_cancel₀ (hv_pos j).ne'
    dsimp [v] at hvj ⊢
    rw [mul_sub, ← map_mul, hvj, map_one]
  have hprod_lin :
      (∏ j ∈ (Finset.range (n + 1)).erase k,
          ((1 : ℝ[X]) - C (((m : ℝ) + (j : ℝ))⁻¹) * X)) =
        C (∏ j ∈ (Finset.range (n + 1)).erase k, (v j)⁻¹) *
          ∏ j ∈ (Finset.range (n + 1)).erase k, (C (v j) - X) := by
    rw [Finset.prod_congr rfl fun j _ ↦ hlin j, Finset.prod_mul_distrib, ← map_prod C]
  rw [hprod_lin]
  -- Compare with `Lagrange.basis (Finset.range (n + 1)) v k`.
  have hbasis :
      Lagrange.basis (Finset.range (n + 1)) v k =
        C ((∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℝ) - (k : ℝ)))⁻¹) *
          ∏ j ∈ (Finset.range (n + 1)).erase k, (C (v j) - X) := by
    rw [Lagrange.basis]
    have hdiv : ∀ j,
        Lagrange.basisDivisor (v k) (v j) = C (((j : ℝ) - (k : ℝ))⁻¹) * (C (v j) - X) := by
      intro j
      rw [Lagrange.basisDivisor]
      have hdiff : v k - v j = -((j : ℝ) - (k : ℝ)) := by dsimp [v]; ring
      rw [hdiff, inv_neg, map_neg]
      ring
    simp_rw [hdiv, Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib]
  rw [hbasis]
  -- Now reduce to scalar equality inside `C`.
  have hscalar :
      ((m : ℝ) * ((m + n).choose n : ℝ)) *
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * ((v k)⁻¹ *
            ∏ j ∈ (Finset.range (n + 1)).erase k, (v j)⁻¹)) =
        (∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℝ) - (k : ℝ)))⁻¹ := by
    have hprod_v :
        ∏ j ∈ Finset.range (n + 1), v j =
          (m : ℝ) * ((m + n).choose n : ℝ) * (n.factorial : ℝ) :=
      (mul_choose_mul_factorial_eq_prod_range m n).symm
    have hprod_inv :
        (v k)⁻¹ * (∏ j ∈ (Finset.range (n + 1)).erase k, (v j)⁻¹) =
          ((m : ℝ) * ((m + n).choose n : ℝ) * (n.factorial : ℝ))⁻¹ := by
      rw [← hprod_v, Finset.prod_inv_distrib, ← mul_inv, Finset.mul_prod_erase _ _ hk]
    rw [hprod_inv, prod_range_erase_sub_eq hkn]
    have hch_fac :
        (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    let M : ℝ := (m : ℝ) * ((m + n).choose n : ℝ)
    let lhs : ℝ := M * ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (M * (n.factorial : ℝ))⁻¹)
    let den : ℝ := (-1 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ)
    have hM_ne : M ≠ 0 := mul_ne_zero (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n m)).ne')
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hden_ne : den ≠ 0 := mul_ne_zero
      (mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
    have hsign_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hmul_one : lhs * den = 1 := by
      calc lhs * den
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (M * (((n.choose k : ℝ) * (k.factorial : ℝ) *
              ((n - k).factorial : ℝ)) * (M * (n.factorial : ℝ))⁻¹)) := by dsimp [lhs, den]; ring
        _ = (M * (n.factorial : ℝ)) * (M * (n.factorial : ℝ))⁻¹ := by rw [hsign_sq, hch_fac]; ring
        _ = 1 := mul_inv_cancel₀ (mul_ne_zero hM_ne hn_ne)
    change lhs = den⁻¹
    calc lhs = lhs * (den * den⁻¹) := by rw [mul_inv_cancel₀ hden_ne, mul_one]
      _ = (lhs * den) * den⁻¹ := by ring
      _ = den⁻¹ := by rw [hmul_one, one_mul]
  calc
    C ((m : ℝ) * ((m + n).choose n : ℝ)) *
        (C ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (v k)⁻¹) *
          (C (∏ j ∈ (Finset.range (n + 1)).erase k, (v j)⁻¹) *
            ∏ j ∈ (Finset.range (n + 1)).erase k, (C (v j) - X))) =
      (C ((m : ℝ) * ((m + n).choose n : ℝ)) *
        C ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (v k)⁻¹) *
        C (∏ j ∈ (Finset.range (n + 1)).erase k, (v j)⁻¹)) *
        ∏ j ∈ (Finset.range (n + 1)).erase k, (C (v j) - X) := by ring
    _ = C (((m : ℝ) * ((m + n).choose n : ℝ)) *
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * ((v k)⁻¹ *
            ∏ j ∈ (Finset.range (n + 1)).erase k, (v j)⁻¹))) *
        ∏ j ∈ (Finset.range (n + 1)).erase k, (C (v j) - X) := by
      rw [← map_mul, ← map_mul]
      congr 2
      ring
    _ = C ((∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℝ) - (k : ℝ)))⁻¹) *
        ∏ j ∈ (Finset.range (n + 1)).erase k, (C (v j) - X) := by rw [hscalar]

/-- Geometric formal power series $(1 - u X)^{-1} = \sum_{s=0}^\infty u^s X^s$ in `ℝ⟦X⟧`. -/
private noncomputable def geomSeries (u : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun s ↦ u ^ s

private lemma geomSeries_mul_one_sub (u : ℝ) :
    geomSeries u * (1 - PowerSeries.C u * PowerSeries.X) = 1 := by
  ext s
  cases s with
  | zero => simp [geomSeries]
  | succ s =>
    rw [mul_sub, map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero s), mul_one,
      ← mul_assoc, mul_comm (geomSeries u) (PowerSeries.C u), mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]
    simp [geomSeries, pow_succ']

private lemma derivative_geomSeries (u : ℝ) :
    PowerSeries.derivative (geomSeries u) = PowerSeries.C u * (geomSeries u) ^ 2 := by
  have h1 := congrArg PowerSeries.derivative (geomSeries_mul_one_sub u)
  rw [PowerSeries.derivative_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub,
    PowerSeries.derivative_one, Derivation.leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul] at h1
  simp only [mul_one, mul_zero, add_zero, zero_sub, mul_neg] at h1
  have h2 : (1 - PowerSeries.C u * PowerSeries.X) * PowerSeries.derivative (geomSeries u) =
      geomSeries u * PowerSeries.C u := by linear_combination h1
  calc PowerSeries.derivative (geomSeries u)
      = geomSeries u *
          ((1 - PowerSeries.C u * PowerSeries.X) * PowerSeries.derivative (geomSeries u)) := by
        rw [← mul_assoc, geomSeries_mul_one_sub u, one_mul]
    _ = geomSeries u * (geomSeries u * PowerSeries.C u) := by rw [h2]
    _ = PowerSeries.C u * (geomSeries u) ^ 2 := by ring

private lemma derivative_prod_geomSeries {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    PowerSeries.derivative (∏ j ∈ s, geomSeries (u j)) =
      (∏ j ∈ s, geomSeries (u j)) * ∑ j ∈ s, PowerSeries.C (u j) * geomSeries (u j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, ih, derivative_geomSeries]
    ring

end WangJiaHelpers

/-- Difference of generalized harmonic numbers at integer exponent: for $m \ge 1$ and
$n, r \in \mathbb{N}$,
$$H_{m+n, r} - H_{m-1, r} = \sum_{k=0}^n \frac{1}{(m + k)^r}.$$ -/
theorem genHarmonic_add_sub_genHarmonic_pred {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) :
    Harmonic.genHarmonic (m + n) (r : ℝ) - Harmonic.genHarmonic (m - 1) (r : ℝ) =
      ∑ k ∈ Finset.range (n + 1), 1 / ((m : ℝ) + (k : ℝ)) ^ r := by
  induction n with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_one, Nat.cast_zero, add_zero, genHarmonic_natCast,
      genHarmonic_natCast]
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hm_eq]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m - 1)), ← hm_eq]; ring
  | succ n ih =>
    rw [Nat.add_succ, Finset.sum_range_succ, ← ih, genHarmonic_natCast (m + n + 1) r,
      genHarmonic_natCast (m + n) r, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + n + 1)]
    push_cast; ring

/-- **Wang–Jia's Harmonic-Bell Identity**: for natural numbers $i, m, n$ with $m \ge 1$,
$$i! \, m \binom{m+n}{n} \sum_{k=0}^n (-1)^k \binom{n}{k} \frac{1}{(m+k)^{i+1}}
  = \Omega_i\!\left(H_{m+n} - H_{m-1}, H_{m+n}^{(2)} - H_{m-1}^{(2)}, \dots,
    H_{m+n}^{(i)} - H_{m-1}^{(i)}\right).$$ -/
theorem factorial_mul_choose_mul_alternating_sum_eq_cycleBellPoly {i m n : ℕ} (hm : 1 ≤ m) :
    (i.factorial : ℝ) * (m : ℝ) * ((m + n).choose n : ℝ) *
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((m + k : ℝ) ^ (i + 1))) =
      cycleBellPoly i
        (fun r ↦ Harmonic.genHarmonic (m + n) (r : ℝ) - Harmonic.genHarmonic (m - 1) (r : ℝ)) := by
  let u : ℕ → ℝ := fun j ↦ ((m : ℝ) + (j : ℝ))⁻¹
  let hseq : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.range (n + 1), (u j) ^ r
  let P : PowerSeries ℝ := ∏ j ∈ Finset.range (n + 1), geomSeries (u j)
  let Q : PowerSeries ℝ :=
    ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (u j) * PowerSeries.X)
  -- Step 1: Identify `P` with `cycleBellSeries ℝ hseq` via its formal ODE.
  have hP_bell : P = cycleBellSeries ℝ hseq := by
    have hP0 : P.constantCoeff = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one fun j _ ↦ by simp [geomSeries]
    have hdP : PowerSeries.derivative P = P * PowerSeries.mk fun r ↦ hseq (r + 1) := by
      rw [derivative_prod_geomSeries]; congr 1; ext r; rw [map_sum, PowerSeries.coeff_mk]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [PowerSeries.coeff_C_mul, geomSeries, PowerSeries.coeff_mk, pow_succ']
    exact eq_of_constantCoeff_eq_of_derivative_eq_mul
      (by rw [hP0, constantCoeff_cycleBellSeries])
      hdP (derivative_cycleBellSeries hseq)
  -- Step 2: Identify `P` with its partial-fraction expansion `S` using `P * Q = 1` and `S * Q = 1`.
  let S : PowerSeries ℝ :=
    PowerSeries.C ((m : ℝ) * ((m + n).choose n : ℝ)) *
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.C ((-1 : ℝ) ^ k * (n.choose k : ℝ) * u k) * geomSeries (u k)
  have hPQ : P * Q = 1 := by
    dsimp [P, Q]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ geomSeries_mul_one_sub (u j)
  have hSQ : S * Q = 1 := by
    let φ : Polynomial ℝ →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom (R := ℝ)
    have hpoly := congrArg φ (partial_fraction_poly_eq_one (m := m) (n := n) hm)
    simp only [φ.map_one, φ.map_mul, map_sum φ, map_prod φ, φ.map_sub] at hpoly
    simp only [φ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_X] at hpoly
    rw [← hpoly]; dsimp [S]; rw [mul_assoc, Finset.sum_mul]
    refine congrArg (PowerSeries.C ((m : ℝ) * ((m + n).choose n : ℝ)) * ·)
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hQ_split : Q = (1 - PowerSeries.C (u k) * PowerSeries.X) *
        ∏ j ∈ (Finset.range (n + 1)).erase k, (1 - PowerSeries.C (u j) * PowerSeries.X) :=
      (Finset.mul_prod_erase (Finset.range (n + 1))
        (fun j ↦ (1 : PowerSeries ℝ) - PowerSeries.C (u j) * PowerSeries.X) hk).symm
    rw [hQ_split, mul_assoc, ← mul_assoc (geomSeries (u k)), geomSeries_mul_one_sub (u k), one_mul]
  have hPS : P = S := by
    calc P = P * (S * Q) := by rw [hSQ, mul_one]
      _ = S * (P * Q) := by ring
      _ = S := by rw [hPQ, mul_one]
  -- Step 3: Extract `[X^i]` from `cycleBellSeries ℝ hseq = S` and match harmonic differences.
  have hcoeff := congrArg (PowerSeries.coeff i) (hP_bell.symm.trans hPS)
  rw [coeff_cycleBellSeries] at hcoeff
  have hS_coeff : PowerSeries.coeff i S = (m : ℝ) * ((m + n).choose n : ℝ) *
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((m + k : ℝ) ^ (i + 1)) := by
    dsimp [S]; rw [PowerSeries.coeff_C_mul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, geomSeries, PowerSeries.coeff_mk]
    dsimp [u]; rw [mul_assoc, ← pow_succ', inv_pow, div_eq_mul_inv]
  rw [hS_coeff] at hcoeff
  have hbell_eq : cycleBellPoly i hseq = cycleBellPoly i (fun r ↦
      Harmonic.genHarmonic (m + n) (r : ℝ) - Harmonic.genHarmonic (m - 1) (r : ℝ)) := by
    refine cycleBellPoly_congr fun r _ _ ↦ ?_
    rw [genHarmonic_add_sub_genHarmonic_pred hm n r]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [u]; rw [inv_pow, one_div]
  have hfac_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have halg : algebraMap ℚ ℝ (1 / (i.factorial : ℚ)) = (i.factorial : ℝ)⁻¹ := by simp
  rw [hbell_eq, halg] at hcoeff
  let rhs := cycleBellPoly i
    (fun r ↦ Harmonic.genHarmonic (m + n) (r : ℝ) - Harmonic.genHarmonic (m - 1) (r : ℝ))
  change _ = rhs
  change rhs * (i.factorial : ℝ)⁻¹ = _ at hcoeff
  calc (i.factorial : ℝ) * (m : ℝ) * ((m + n).choose n : ℝ) *
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((m + k : ℝ) ^ (i + 1)))
      = (i.factorial : ℝ) * ((m : ℝ) * ((m + n).choose n : ℝ) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((m + k : ℝ) ^ (i + 1))) := by ring
    _ = (i.factorial : ℝ) * (rhs * (i.factorial : ℝ)⁻¹) := by rw [← hcoeff]
    _ = rhs := by rw [mul_comm rhs _, ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul]

/-- Specialization of Wang–Jia's harmonic-Bell identity at $m = 1$: for all $i, M \in \mathbb{N}$,
$$\sum_{k=0}^M (-1)^k \binom{M}{k} \frac{1}{(k + 1)^{i+1}}
  = \frac{\Omega_i\!\left(H_{M+1}, H_{M+1}^{(2)}, \dots, H_{M+1}^{(i)}\right)}{(M + 1) \, i!}.$$ -/
theorem alternating_sum_div_pow_eq_cycleBellPoly_div (i M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * (M.choose k : ℝ) / ((k + 1 : ℝ) ^ (i + 1)) =
      cycleBellPoly i (fun r ↦ Harmonic.genHarmonic (M + 1) (r : ℝ)) /
        (((M + 1 : ℕ) : ℝ) * (i.factorial : ℝ)) := by
  have hwj := factorial_mul_choose_mul_alternating_sum_eq_cycleBellPoly
    (i := i) (m := 1) (n := M) le_rfl
  have h1M : 1 + M = M + 1 := Nat.add_comm 1 M
  have hchoose : (1 + M).choose M = M + 1 := by rw [h1M, Nat.choose_succ_self_right]
  rw [hchoose, Nat.cast_one, mul_one, h1M] at hwj
  simp only [Nat.sub_self, genHarmonic_zero_left, sub_zero] at hwj
  have hsum_comm :
      (∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * (M.choose k : ℝ) / ((1 + k : ℝ) ^ (i + 1))) =
        ∑ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ k * (M.choose k : ℝ) / ((k + 1 : ℝ) ^ (i + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [add_comm (1 : ℝ) (k : ℝ)]
  rw [hsum_comm] at hwj
  rw [eq_div_iff (by positivity : (((M + 1 : ℕ) : ℝ) * (i.factorial : ℝ)) ≠ 0), ← hwj]
  ring

end WangJia

end Papers.arxiv_2103_15291
