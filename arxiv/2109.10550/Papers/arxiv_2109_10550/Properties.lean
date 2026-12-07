module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Bell based
   Apostol type polynomials and its properties", arXiv:2109.10550v1,
   https://arxiv.org/abs/2109.10550. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2109_10550.Definition

/-!
# Elementary Properties and Implicit Summation Formulas for Bell-Based Apostol-Type Polynomials

This module formalizes the elementary correlation identities, implicit summation formulas,
difference relations, bivariate Bell recovery identity, and falling-factorial / Stirling expansions
of the Bell-based Apostol-type polynomials
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$ of order $\alpha$,
following Sections 2.1 and 3 of Khan and Husain's *Bell based Apostol type polynomials and its
properties* (`arXiv:2109.10550`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_10550.bellApostolPoly_eq_sum_luLuoApostol_touchard`: correlation formula
  expressing ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$ as a
  binomial convolution of Lu--Luo generalized Apostol-type polynomials and Touchard polynomials.
- `Papers.arxiv_2109_10550.bellApostolPoly_eq_sum_luLuoApostolNum_bivariateBell`: correlation
  formula expressing ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$
  as a binomial convolution of Lu--Luo generalized Apostol-type numbers and bivariate Bell
  polynomials.
- `Papers.arxiv_2109_10550.bellApostolPoly_eq_sum_bellApostol_pow`: binomial expansion in $x_1$.
- `Papers.arxiv_2109_10550.bellApostolPoly_add_left_eq_sum_luLuoApostol_bivariateBell`: shifted
  correlation formula for
  ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1 + x_2, x_3; \lambda; \eta, \delta)$.
- `Papers.arxiv_2109_10550.bellApostolPoly_add_order_add`: implicit addition formula in order
  $\alpha_1 + \alpha_2$ and both polynomial variables.
- `Papers.arxiv_2109_10550.bellApostolPoly_add_one_left`: unit forward shift
  ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x + 1, y; \lambda; \eta, \delta)$.
- `Papers.arxiv_2109_10550.bellApostolPoly_succ_add_one_sub`: forward difference identity
  ${}_{\mathfrak{B}}\mathcal{F}_{n+1}^{(\alpha)}(x_1 + 1, x_2; \lambda; \eta, \delta) -
  {}_{\mathfrak{B}}\mathcal{F}_{n+1}^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$.
- `Papers.arxiv_2109_10550.bivariateBellPoly_eq_bellApostolPoly_order_one`: recovery of
  $\mathfrak{B}_n(x_1, x_2)$ from order-$1$ Bell-based Apostol-type polynomials for
  $\lambda \neq -1$ or $\delta > 0$.
- `Papers.arxiv_2109_10550.bellApostolPoly_eq_sum_descPochhammer_stirlingSecond` and
  `Papers.arxiv_2109_10550.bellApostolPoly_eq_sum_tsum_descPochhammer_stirlingSecond`: finite
  and infinite-series expansions in falling factorials $(x_1)_k$ and Stirling numbers of the second
  kind $\genfrac{\{}{\}}{0pt}{}{j}{k}$.

## Source correspondence

Source file: `main.tex` (Sections 2.1 and 3):

- Section 2.1, Theorem 2.1 (Eq. (2.3)): `bellApostolPoly_eq_sum_luLuoApostol_touchard`.
- Section 2.1, Theorem 2.2 (Eq. (2.4)): `bellApostolPoly_eq_sum_luLuoApostolNum_bivariateBell`.
- Section 2.1, Theorem 2.3 (Eq. (2.5)): `bellApostolPoly_eq_sum_bellApostol_pow`.
- Section 2.1, Theorem 2.4 (Eq. (2.6)):
  `bellApostolPoly_add_left_eq_sum_luLuoApostol_bivariateBell`.
- Section 3, Theorem 3.1 (Eq. (3.1)): `bellApostolPoly_add_order_add`.
- Section 3, Remark 3.1 (Eq. (3.2)): `bellApostolPoly_add_one_left`.
- Section 3, Theorem 3.2 (Eq. (3.3)): `bellApostolPoly_succ_add_one_sub`.
- Section 3, Theorem 3.3 (Eq. (3.4)): `bivariateBellPoly_eq_bellApostolPoly_order_one`.
- Section 3, Theorem 3.4 (Eq. (3.5)):
  `bellApostolPoly_eq_sum_descPochhammer_stirlingSecond`,
  `bellApostolPoly_eq_sum_tsum_descPochhammer_stirlingSecond`.

## Formalization Notes

- In Theorem 2.1 (Eq. (2.3)), the displayed formula prints a subscript $\mathfrak{B}$ on the
  single-variable factor ${_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}}(x_1; \lambda; \eta, \delta)$,
  whereas the proof correctly uses the Lu--Luo generalized Apostol-type polynomial
  $\mathcal{F}_k^{(\alpha)}(x_1; \lambda; \eta, \delta)$.
- In Theorem 3.3 (Eq. (3.4)), the statement omits the domain conditions
  $\delta \in \mathbb{N}_0$ and $\lambda \neq -1 \lor \delta > 0$ required for the series at
  $\alpha = 1$ to have no pole at $t = 0$.
- In Theorem 3.4 (Eq. (3.5)), the right-hand side prints the index $n$ instead of $n - j$ on the
  single-variable factor ${_{\mathfrak{B}}\mathcal{F}_{n-j}^{(\alpha)}}(x_2; \lambda; \eta, \delta)
  = {_{\mathfrak{B}}\mathcal{F}_{n-j}^{(\alpha)}}(0, x_2; \lambda; \eta, \delta)$.
- Throughout Sections 2.1 and 3, the statements write $n \in \mathbb{N}$ while the identities hold
  for all $n \in \mathbb{N}_0$.
- In Remark 2.1, $\eta = \delta = \lambda = 1$ yields the Bell-based Genocchi polynomials
  `bellApostolEulerPoly`, whereas Bell-based Euler polynomials correspond to $\eta = \lambda = 1,
  \delta = 0$; Theorem 3.3 specializations for both parameter choices are provided.
-/

public section

open Finset

namespace Papers.arxiv_2109_10550

/-! ### Formal exponential generating series helpers -/

section Helpers

private lemma factorial_mul_coeff_mul {F G : PowerSeries ℂ} {a b : ℕ → ℂ}
    (ha : ∀ k, PowerSeries.coeff k F = (k.factorial : ℂ)⁻¹ * a k)
    (hb : ∀ k, PowerSeries.coeff k G = (k.factorial : ℂ)⁻¹ * b k) (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (F * G) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k * b (n - k) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i F * PowerSeries.coeff j G),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [ha k, hb (n - k), ← hch]
  have hch0 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hch0, hk0, hnk0]

private lemma coeff_luLuoApostolSeries (k alpha : ℕ) (x₁ lam eta : ℂ) (delta : ℕ) :
    PowerSeries.coeff k (bellApostolSeries alpha x₁ 0 lam eta delta) =
      (k.factorial : ℂ)⁻¹ * luLuoApostolPoly k alpha x₁ lam eta delta := by
  rw [coeff_bellApostolSeries, luLuoApostolPoly_def]

private lemma coeff_luLuoApostolNumSeries (k alpha : ℕ) (lam eta : ℂ) (delta : ℕ) :
    PowerSeries.coeff k (bellApostolSeries alpha 0 0 lam eta delta) =
      (k.factorial : ℂ)⁻¹ * luLuoApostolNum k alpha lam eta delta := by
  rw [coeff_bellApostolSeries, luLuoApostolNum_def, luLuoApostolPoly_def]

private lemma touchardSeries_zero_eq_one : touchardSeries 0 = 1 := by
  ext n
  rw [coeff_touchardSeries, touchardPoly_zero_right, PowerSeries.coeff_one]
  split_ifs with h
  · subst h
    simp
  · simp

private lemma bivariateBellSeries_zero_right_eq (x₁ : ℂ) :
    bivariateBellSeries x₁ 0 = PowerSeries.rescale x₁ (PowerSeries.exp ℂ) := by
  rw [bivariateBellSeries_def, touchardSeries_zero_eq_one, mul_one]

private lemma bivariateBellSeries_zero_zero_eq : bivariateBellSeries 0 0 = 1 := by
  rw [bivariateBellSeries_zero_right_eq, PowerSeries.rescale_zero, RingHom.comp_apply,
    PowerSeries.constantCoeff_exp, map_one]

end Helpers

/-! ### Section 2.1: Correlation and expansion formulas -/

section ElementaryProperties

/-- Correlation formula expressing the Bell-based Apostol-type polynomials as a binomial
convolution of Lu--Luo generalized Apostol-type polynomials and Touchard polynomials:
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
\sum_{k=0}^{n} \binom{n}{k}\, \mathcal{F}_k^{(\alpha)}(x_1; \lambda; \eta, \delta)\,
T_{n-k}(x_2)$. -/
theorem bellApostolPoly_eq_sum_luLuoApostol_touchard
    (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha x₁ x₂ lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * luLuoApostolPoly k alpha x₁ lam eta delta * touchardPoly (n - k) x₂ := by
  have hser : bellApostolSeries alpha x₁ x₂ lam eta delta =
      bellApostolSeries alpha x₁ 0 lam eta delta * touchardSeries x₂ := by
    rw [bellApostolSeries_def, bellApostolSeries_def, bivariateBellSeries_def,
      bivariateBellSeries_zero_right_eq]
    ring
  rw [bellApostolPoly_def, hser]
  exact factorial_mul_coeff_mul
    (fun k ↦ coeff_luLuoApostolSeries k alpha x₁ lam eta delta)
    (fun k ↦ coeff_touchardSeries k x₂) n

/-- Correlation formula expressing the Bell-based Apostol-type polynomials as a binomial
convolution of Lu--Luo generalized Apostol-type numbers and bivariate Bell polynomials:
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
\sum_{k=0}^{n} \binom{n}{k}\, \mathcal{F}_k^{(\alpha)}(0; \lambda; \eta, \delta)\,
\mathfrak{B}_{n-k}(x_1, x_2)$. -/
theorem bellApostolPoly_eq_sum_luLuoApostolNum_bivariateBell
    (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha x₁ x₂ lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * luLuoApostolNum k alpha lam eta delta *
          bivariateBellPoly (n - k) x₁ x₂ := by
  have hser : bellApostolSeries alpha x₁ x₂ lam eta delta =
      bellApostolSeries alpha 0 0 lam eta delta * bivariateBellSeries x₁ x₂ := by
    rw [bellApostolSeries_def, bellApostolSeries_def, bivariateBellSeries_zero_zero_eq, mul_one]
  rw [bellApostolPoly_def, hser]
  exact factorial_mul_coeff_mul
    (fun k ↦ coeff_luLuoApostolNumSeries k alpha lam eta delta)
    (fun k ↦ coeff_bivariateBellSeries k x₁ x₂) n

/-- Binomial expansion of the Bell-based Apostol-type polynomials in $x_1$:
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
\sum_{k=0}^{n} \binom{n}{k}\,
{}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(0, x_2; \lambda; \eta, \delta)\, x_1^{n-k}$. -/
theorem bellApostolPoly_eq_sum_bellApostol_pow
    (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha x₁ x₂ lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta * x₁ ^ (n - k) :=
  bellApostolPoly_eq_sum_zero_left n alpha x₁ x₂ lam eta delta

/-- Shifted correlation formula for the Bell-based Apostol-type polynomials:
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1 + x_2, x_3; \lambda; \eta, \delta) =
\sum_{k=0}^{n} \binom{n}{k}\, \mathcal{F}_k^{(\alpha)}(x_1; \lambda; \eta, \delta)\,
\mathfrak{B}_{n-k}(x_2, x_3)$. -/
theorem bellApostolPoly_add_left_eq_sum_luLuoApostol_bivariateBell
    (n alpha : ℕ) (x₁ x₂ x₃ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha (x₁ + x₂) x₃ lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * luLuoApostolPoly k alpha x₁ lam eta delta *
          bivariateBellPoly (n - k) x₂ x₃ := by
  have hbell : bivariateBellSeries (x₁ + x₂) x₃ =
      bivariateBellSeries x₁ 0 * bivariateBellSeries x₂ x₃ := by
    simpa only [zero_add] using bivariateBellSeries_add x₁ 0 x₂ x₃
  have hser : bellApostolSeries alpha (x₁ + x₂) x₃ lam eta delta =
      bellApostolSeries alpha x₁ 0 lam eta delta * bivariateBellSeries x₂ x₃ := by
    rw [bellApostolSeries_def, hbell, bellApostolSeries_def]
    ring
  rw [bellApostolPoly_def, hser]
  exact factorial_mul_coeff_mul
    (fun k ↦ coeff_luLuoApostolSeries k alpha x₁ lam eta delta)
    (fun k ↦ coeff_bivariateBellSeries k x₂ x₃) n

end ElementaryProperties

/-! ### Section 3: Implicit summation formulas and Stirling expansions -/

section ImplicitSummationFormulas

/-- Implicit addition formula in both order and polynomial variables:
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha_1 + \alpha_2)}
(x_1 + x_2, y_1 + y_2; \lambda; \eta, \delta) =
\sum_{k=0}^{n} \binom{n}{k}\,
{}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha_1)}(x_1, y_1; \lambda; \eta, \delta)\,
{}_{\mathfrak{B}}\mathcal{F}_{n-k}^{(\alpha_2)}(x_2, y_2; \lambda; \eta, \delta)$. -/
theorem bellApostolPoly_add_order_add
    (n alpha₁ alpha₂ : ℕ) (x₁ x₂ y₁ y₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n (alpha₁ + alpha₂) (x₁ + x₂) (y₁ + y₂) lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * bellApostolPoly k alpha₁ x₁ y₁ lam eta delta *
          bellApostolPoly (n - k) alpha₂ x₂ y₂ lam eta delta := by
  have hser : bellApostolSeries (alpha₁ + alpha₂) (x₁ + x₂) (y₁ + y₂) lam eta delta =
      bellApostolSeries alpha₁ x₁ y₁ lam eta delta *
        bellApostolSeries alpha₂ x₂ y₂ lam eta delta := by
    rw [bellApostolSeries_def, pow_add, bivariateBellSeries_add, bellApostolSeries_def,
      bellApostolSeries_def]
    ring
  rw [bellApostolPoly_def, hser]
  exact factorial_mul_coeff_mul
    (fun k ↦ coeff_bellApostolSeries k alpha₁ x₁ y₁ lam eta delta)
    (fun k ↦ coeff_bellApostolSeries k alpha₂ x₂ y₂ lam eta delta) n

/-- Unit forward shift in the first variable:
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x + 1, y; \lambda; \eta, \delta) =
\sum_{k=0}^{n} \binom{n}{k}\,
{}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(x, y; \lambda; \eta, \delta)$. -/
theorem bellApostolPoly_add_one_left
    (n alpha : ℕ) (x y lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha (x + 1) y lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * bellApostolPoly k alpha x y lam eta delta := by
  have h := bellApostolPoly_add_order_add n alpha 0 x 1 y 0 lam eta delta
  simpa only [add_zero, bellApostolPoly_zero_order, bivariateBellPoly_zero_right, one_pow,
    mul_one] using h

/-- Forward difference identity in the first variable:
${}_{\mathfrak{B}}\mathcal{F}_{n+1}^{(\alpha)}(x_1 + 1, x_2; \lambda; \eta, \delta) -
{}_{\mathfrak{B}}\mathcal{F}_{n+1}^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
\sum_{k=0}^{n} \binom{n+1}{k}\,
{}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$. -/
theorem bellApostolPoly_succ_add_one_sub
    (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly (n + 1) alpha (x₁ + 1) x₂ lam eta delta -
        bellApostolPoly (n + 1) alpha x₁ x₂ lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose k : ℂ) * bellApostolPoly k alpha x₁ x₂ lam eta delta := by
  rw [bellApostolPoly_add_one_left (n + 1) alpha x₁ x₂ lam eta delta,
    Finset.sum_range_succ
      (fun k ↦ ((n + 1).choose k : ℂ) * bellApostolPoly k alpha x₁ x₂ lam eta delta) (n + 1)]
  simp

/-- Recovery of the bivariate Bell polynomials from order-$1$ Bell-based Apostol-type polynomials
whenever $\lambda \neq -1$ or $\delta > 0$:
$\mathfrak{B}_n(x_1, x_2) =
\frac{n!\bigl(\lambda\,
{}_{\mathfrak{B}}\mathcal{F}_{n+\delta}^{(1)}(x_1 + 1, x_2; \lambda; \eta, \delta) +
{}_{\mathfrak{B}}\mathcal{F}_{n+\delta}^{(1)}(x_1, x_2; \lambda; \eta, \delta)\bigr)}
{2^\eta (n + \delta)!}$. -/
theorem bivariateBellPoly_eq_bellApostolPoly_order_one
    (n : ℕ) (x₁ x₂ lam eta : ℂ) {delta : ℕ} (hlam : lam ≠ -1 ∨ 0 < delta) :
    bivariateBellPoly n x₁ x₂ =
      (n.factorial : ℂ) *
        (lam * bellApostolPoly (n + delta) 1 (x₁ + 1) x₂ lam eta delta +
          bellApostolPoly (n + delta) 1 x₁ x₂ lam eta delta) /
        ((2 : ℂ) ^ eta * ((n + delta).factorial : ℂ)) := by
  have hbell1 : bivariateBellSeries (x₁ + 1) x₂ =
      PowerSeries.exp ℂ * bivariateBellSeries x₁ x₂ := by
    have h := bivariateBellSeries_add 1 0 x₁ x₂
    rw [bivariateBellSeries_zero_right_eq, PowerSeries.rescale_one, RingHom.id_apply,
      add_comm 1 x₁, zero_add] at h
    exact h
  have hser :
      PowerSeries.C lam * bellApostolSeries 1 (x₁ + 1) x₂ lam eta delta +
          bellApostolSeries 1 x₁ x₂ lam eta delta =
        PowerSeries.C ((2 : ℂ) ^ eta) * (PowerSeries.X ^ delta * bivariateBellSeries x₁ x₂) := by
    calc
      PowerSeries.C lam * bellApostolSeries 1 (x₁ + 1) x₂ lam eta delta +
          bellApostolSeries 1 x₁ x₂ lam eta delta
          = PowerSeries.C lam * (apostolBaseSeries lam eta delta ^ 1 *
              (PowerSeries.exp ℂ * bivariateBellSeries x₁ x₂)) +
            apostolBaseSeries lam eta delta ^ 1 * bivariateBellSeries x₁ x₂ := by
              rw [bellApostolSeries_def, bellApostolSeries_def, hbell1]
      _ = ((PowerSeries.C lam * PowerSeries.exp ℂ + 1) * apostolBaseSeries lam eta delta) *
            bivariateBellSeries x₁ x₂ := by
              rw [pow_one]
              ring
      _ = (PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta) *
            bivariateBellSeries x₁ x₂ := by
              rw [mul_apostolBaseSeries eta hlam]
      _ = PowerSeries.C ((2 : ℂ) ^ eta) * (PowerSeries.X ^ delta * bivariateBellSeries x₁ x₂) := by
              ring
  have hcoeff := congrArg (PowerSeries.coeff (n + delta)) hser
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_bellApostolSeries, coeff_bellApostolSeries,
    PowerSeries.coeff_X_pow_mul, coeff_bivariateBellSeries] at hcoeff
  have h2 : (2 : ℂ) ^ eta ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num) eta]
    exact Complex.exp_ne_zero _
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnd0 : ((n + delta).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + delta))
  rw [eq_div_iff (mul_ne_zero h2 hnd0)]
  calc
    bivariateBellPoly n x₁ x₂ * ((2 : ℂ) ^ eta * ((n + delta).factorial : ℂ))
        = (n.factorial : ℂ) * ((n + delta).factorial : ℂ) *
            ((2 : ℂ) ^ eta * ((n.factorial : ℂ)⁻¹ * bivariateBellPoly n x₁ x₂)) := by
              field_simp [hn0]
    _ = (n.factorial : ℂ) * ((n + delta).factorial : ℂ) *
          (lam * (((n + delta).factorial : ℂ)⁻¹ *
              bellApostolPoly (n + delta) 1 (x₁ + 1) x₂ lam eta delta) +
            ((n + delta).factorial : ℂ)⁻¹ *
              bellApostolPoly (n + delta) 1 x₁ x₂ lam eta delta) := by
              rw [← hcoeff]
    _ = (n.factorial : ℂ) *
          (lam * bellApostolPoly (n + delta) 1 (x₁ + 1) x₂ lam eta delta +
            bellApostolPoly (n + delta) 1 x₁ x₂ lam eta delta) := by
              field_simp [hnd0]

/-- Specialization of `bivariateBellPoly_eq_bellApostolPoly_order_one` at Remark 2.1's literal
parameters $\lambda = \eta = \delta = 1$ (Bell-based Genocchi polynomials, labeled Bell-based
Euler polynomials in Remark 2.1):
$\mathfrak{B}_n(x_1, x_2) =
\frac{1}{2(n + 1)}\bigl({}_{\mathfrak{B}}\mathcal{F}_{n+1}^{(1)}(x_1 + 1, x_2; 1; 1, 1) +
{}_{\mathfrak{B}}\mathcal{F}_{n+1}^{(1)}(x_1, x_2; 1; 1, 1)\bigr)$. -/
theorem bivariateBellPoly_eq_bellApostolEulerPoly_order_one (n : ℕ) (x₁ x₂ : ℂ) :
    bivariateBellPoly n x₁ x₂ =
      (bellApostolEulerPoly (n + 1) 1 (x₁ + 1) x₂ +
        bellApostolEulerPoly (n + 1) 1 x₁ x₂) / (2 * ((n : ℂ) + 1)) := by
  have h := bivariateBellPoly_eq_bellApostolPoly_order_one
    n x₁ x₂ (lam := 1) (eta := 1) (delta := 1) (Or.inr zero_lt_one)
  rw [bellApostolEulerPoly_def, bellApostolEulerPoly_def]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [h]
  simp only [one_mul, Complex.cpow_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hn0, hn1]

/-- Specialization of `bivariateBellPoly_eq_bellApostolPoly_order_one` to the true Bell-based
Euler parameters ($\lambda = \eta = 1, \delta = 0$):
$\mathfrak{B}_n(x_1, x_2) =
\frac{1}{2}\bigl({}_{\mathfrak{B}}\mathcal{F}_n^{(1)}(x_1 + 1, x_2; 1; 1, 0) +
{}_{\mathfrak{B}}\mathcal{F}_n^{(1)}(x_1, x_2; 1; 1, 0)\bigr)$. -/
theorem bivariateBellPoly_eq_bellApostolPoly_eulerParams_order_one (n : ℕ) (x₁ x₂ : ℂ) :
    bivariateBellPoly n x₁ x₂ =
      (bellApostolPoly n 1 (x₁ + 1) x₂ 1 1 0 +
        bellApostolPoly n 1 x₁ x₂ 1 1 0) / 2 := by
  have h := bivariateBellPoly_eq_bellApostolPoly_order_one
    n x₁ x₂ (lam := 1) (eta := 1) (delta := 0) (Or.inl (by norm_num))
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [h]
  simp only [add_zero, one_mul, Complex.cpow_one]
  field_simp [hn0]

/-- Finite-sum expansion of the Bell-based Apostol-type polynomials in falling factorials and
Stirling numbers of the second kind:
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
\sum_{j=0}^{n} \sum_{k=0}^{j} \binom{n}{j} (x_1)_k\, \genfrac{\{}{\}}{0pt}{}{j}{k}\,
{}_{\mathfrak{B}}\mathcal{F}_{n-j}^{(\alpha)}(0, x_2; \lambda; \eta, \delta)$. -/
theorem bellApostolPoly_eq_sum_descPochhammer_stirlingSecond
    (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha x₁ x₂ lam eta delta =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
        (n.choose j : ℂ) * (descPochhammer ℂ k).eval x₁ *
          (Nat.stirlingSecond j k : ℂ) * bellApostolPoly (n - j) alpha 0 x₂ lam eta delta := by
  have href :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta * x₁ ^ (n - k)) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * x₁ ^ j * bellApostolPoly (n - j) alpha 0 x₂ lam eta delta := by
    rw [← Finset.sum_range_reflect
      (fun j ↦ (n.choose j : ℂ) * x₁ ^ j * bellApostolPoly (n - j) alpha 0 x₂ lam eta delta)
      (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.succ_sub_one, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
    ring
  rw [bellApostolPoly_eq_sum_bellApostol_pow, href]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_eq_sum_stirlingSecond_descPochhammer, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Infinite-series expansion of the Bell-based Apostol-type polynomials in falling factorials and
Stirling numbers of the second kind (since $\genfrac{\{}{\}}{0pt}{}{j}{k} = 0$ for $k > j$):
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
\sum_{j=0}^{n} \sum_{k \ge 0} \binom{n}{j} (x_1)_k\, \genfrac{\{}{\}}{0pt}{}{j}{k}\,
{}_{\mathfrak{B}}\mathcal{F}_{n-j}^{(\alpha)}(0, x_2; \lambda; \eta, \delta)$. -/
theorem bellApostolPoly_eq_sum_tsum_descPochhammer_stirlingSecond
    (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha x₁ x₂ lam eta delta =
      ∑ j ∈ Finset.range (n + 1), ∑' k : ℕ,
        (n.choose j : ℂ) * (descPochhammer ℂ k).eval x₁ *
          (Nat.stirlingSecond j k : ℂ) * bellApostolPoly (n - j) alpha 0 x₂ lam eta delta := by
  rw [bellApostolPoly_eq_sum_descPochhammer_stirlingSecond]
  refine Finset.sum_congr rfl fun j _ ↦ (tsum_eq_sum ?_).symm
  intro k hk
  have hjk : j < k := Nat.not_le.mp (Nat.lt_succ_iff.not.mp (Finset.mem_range.not.mp hk))
  rw [Nat.stirlingSecond_eq_zero_of_lt hjk, Nat.cast_zero, mul_zero, zero_mul]

end ImplicitSummationFormulas

end Papers.arxiv_2109_10550
