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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2109_10550.Definition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Derivative Formulas, Joint Domain Witness, and Source Discrepancies

This module formalizes the partial derivative identities for the Bell-based Apostol-type
polynomials ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$ with
respect to $x_1$ and $x_2$, together with explicit counterexamples documenting source
discrepancies and a
non-degenerate joint intended-domain witness, following Khan and Husain's *Bell based Apostol type
polynomials and its properties* (`arXiv:2109.10550`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_10550.derivative_bellApostolUnivariatePoly`,
  `Papers.arxiv_2109_10550.hasDerivAt_bellApostolPoly_left`,
  `Papers.arxiv_2109_10550.deriv_bellApostolPoly_left`: derivative with respect to the first
  variable $x_1$, both algebraically in $\mathbb{C}[X]$ and analytically on $\mathbb{C}$.
- `Papers.arxiv_2109_10550.hasDerivAt_bellApostolPoly_right`,
  `Papers.arxiv_2109_10550.deriv_bellApostolPoly_right`: analytic derivative with respect to the
  second variable $x_2$.
- `Papers.arxiv_2109_10550.not_exists_hasSum_genFun_half`,
  `Papers.arxiv_2109_10550.not_exists_hasSum_genFun_neg_one`,
  `Papers.arxiv_2109_10550.norm_log_neg_neg_one`,
  `Papers.arxiv_2109_10550.not_exists_hasSum_genFun_lam_neg_one_delta_zero`: analytic
  counterexamples showing that the generating-function expansion fails for non-integer complex
  exponents $\delta \in \{1/2, -1\}$ and at the pole $(\lambda, \delta) = (-1, 0)$.
- `Papers.arxiv_2109_10550.theorem_2_1_printed_counterexample`: counterexample to the printed
  left subscript $\mathfrak{B}$ on the first summand factor in Eq. (2.3).
- `Papers.arxiv_2109_10550.theorem_3_4_printed_counterexample`: counterexample to the printed
  subscript $n$ instead of $n - j$ in Eq. (3.5).
- `Papers.arxiv_2109_10550.not_exists_hasSum_apostolBernoulli_half`,
  `Papers.arxiv_2109_10550.not_exists_hasSum_apostolGenocchi_half`: analytic counterexamples
  showing that the generating-function expansions Eqs. (1.16) and (1.18) fail for
  fractional order $\alpha = 1/2$ at generic $\lambda$.
- `Papers.arxiv_2109_10550.intended_domain_joint_witness`: explicit non-degenerate parameter
  witness $(\alpha, n, x_1, x_2, \lambda, \eta, \delta) = (2, 3, 3, 5, 2, 1, 1)$ satisfying all
  generating-function hypotheses and non-vanishing polynomial evaluation $160 / 9 \neq 0$.

## Source correspondence

Source file: `main.tex`:

- Partial derivative with respect to $x_1$ (Eq. (4.1)):
  `derivative_bellApostolUnivariatePoly`, `hasDerivAt_bellApostolPoly_left`,
  `deriv_bellApostolPoly_left`.
- Partial derivative with respect to $x_2$ (Eq. (4.3)):
  `hasDerivAt_bellApostolPoly_right`, `deriv_bellApostolPoly_right`.

## Formalization Notes

1. **Generating-function domain for $\delta$ and $(\lambda, \delta) = (-1, 0)$ (Eqs. (1.21),
   (2.1), and (3.4))**: The source states $\delta \in \mathbb{C}$ alongside an
   exponential power-series expansion on $\lvert t \rvert < \lvert \log(-\lambda) \rvert$. For
   $\delta = 1/2$ and $\delta = -1$ (at $\alpha = 1, \lambda = 1, \eta = 0, x_1 = x_2 = 0$), no
   power series converges to the right-hand side on any interval $(0, r)$ with $r > 0$. Likewise,
   at $\lambda = -1$ and $\delta = 0$, $\lvert \log(-\lambda) \rvert = 0$ and the right-hand side
   has a simple pole at $t = 0$.
2. **Printed subscript in Eq. (2.3)**: Equation (2.3) prints
   ${}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(x_1; \lambda; \eta, \delta)$ instead of
   $\mathcal{F}_k^{(\alpha)}(x_1; \lambda; \eta, \delta)$, which fails at
   $(n, \alpha, x_1, x_2) = (2, 0, 1, 0)$ ($1 \neq 2$).
3. **Printed subscript in Eq. (3.5)**: Equation (3.5) prints
   ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_2; \lambda; \eta, \delta)$ instead of
   ${}_{\mathfrak{B}}\mathcal{F}_{n-j}^{(\alpha)}(x_2; \lambda; \eta, \delta)$, which fails at
   $(n, \alpha, x_1, x_2) = (1, 0, 2, 0)$ ($2 \neq 0$).
4. **Fractional complex order $\alpha$ in Eqs. (1.16) and (1.18)**: At
   $\alpha = 1/2$, $\lambda = 2$ in Eq. (1.16) and $\alpha = 1/2$, $\lambda = 1$ in
   Eq. (1.18) (with $x_1 = 0$), the generating functions behave like $t^{1/2}$ as $t \to 0^+$
   and admit no power series on any $(0, r)$ with $r > 0$.
-/

public section

open Finset Filter Metric Topology
open scoped Polynomial

namespace Papers.arxiv_2109_10550

/-! ### Partial derivative formulas (Section 4) -/

section Derivatives

/-- Derivative of the univariate Bell-based Apostol-type polynomial in $\mathbb{C}[X]$:
$\frac{d}{dx_1} {}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
n\, {}_{\mathfrak{B}}\mathcal{F}_{n-1}^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$. -/
theorem derivative_bellApostolUnivariatePoly (n alpha : ℕ) (x₂ lam eta : ℂ) (delta : ℕ) :
    Polynomial.derivative (bellApostolUnivariatePoly n alpha x₂ lam eta delta) =
      (n : ℂ[X]) * bellApostolUnivariatePoly (n - 1) alpha x₂ lam eta delta := by
  cases n with
  | zero =>
    simp [bellApostolUnivariatePoly_def]
  | succ m =>
    rw [bellApostolUnivariatePoly_def, bellApostolUnivariatePoly_def, Nat.succ_sub_one,
      map_sum, Finset.sum_range_succ, Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m + 1 - k - 1 = m - k := by omega
    rw [Polynomial.derivative_C_mul_X_pow, hsub]
    have hch : ((m + 1).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (m.choose k : ℂ) := by
      rw [mul_comm ((m + 1 : ℕ) : ℂ)]
      exact_mod_cast (Nat.choose_mul_succ_eq m k).symm
    have hcoeff :
        ((m + 1).choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta *
            ((m + 1 - k : ℕ) : ℂ) =
          ((m + 1 : ℕ) : ℂ) *
            ((m.choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta) := by
      calc
        ((m + 1).choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta *
            ((m + 1 - k : ℕ) : ℂ)
            = ((m + 1).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ) *
                bellApostolPoly k alpha 0 x₂ lam eta delta := by ring
        _ = ((m + 1 : ℕ) : ℂ) * (m.choose k : ℂ) *
                bellApostolPoly k alpha 0 x₂ lam eta delta := by rw [hch]
        _ = ((m + 1 : ℕ) : ℂ) *
              ((m.choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta) := by ring
    rw [hcoeff, map_mul, map_natCast, mul_assoc]

/-- Analytic partial derivative of `bellApostolPoly` with respect to the first variable $x_1$:
$\frac{\partial}{\partial x_1}
{}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
n\, {}_{\mathfrak{B}}\mathcal{F}_{n-1}^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$. -/
theorem hasDerivAt_bellApostolPoly_left (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    HasDerivAt (fun x : ℂ ↦ bellApostolPoly n alpha x x₂ lam eta delta)
      ((n : ℂ) * bellApostolPoly (n - 1) alpha x₁ x₂ lam eta delta) x₁ := by
  have hp := (bellApostolUnivariatePoly n alpha x₂ lam eta delta).hasDerivAt x₁
  rw [derivative_bellApostolUnivariatePoly, Polynomial.eval_mul, Polynomial.eval_natCast,
    eval_bellApostolUnivariatePoly] at hp
  refine hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (eval_bellApostolUnivariatePoly n alpha x x₂ lam eta delta).symm

/-- Partial derivative `deriv` of `bellApostolPoly` with respect to the first variable $x_1$. -/
theorem deriv_bellApostolPoly_left (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    deriv (fun x : ℂ ↦ bellApostolPoly n alpha x x₂ lam eta delta) x₁ =
      (n : ℂ) * bellApostolPoly (n - 1) alpha x₁ x₂ lam eta delta :=
  (hasDerivAt_bellApostolPoly_left n alpha x₁ x₂ lam eta delta).deriv

private lemma bellApostolPoly_eq_sum_bivariateBellPoly (n alpha : ℕ) (x₁ x₂ lam eta : ℂ)
    (delta : ℕ) :
    bellApostolPoly n alpha x₁ x₂ lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((n - k).factorial : ℂ) *
          PowerSeries.coeff (n - k) (apostolBaseSeries lam eta delta ^ alpha) *
          bivariateBellPoly k x₁ x₂ := by
  have href :
      (∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (apostolBaseSeries lam eta delta ^ alpha) *
          PowerSeries.coeff (n - k) (bivariateBellSeries x₁ x₂)) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - k) (apostolBaseSeries lam eta delta ^ alpha) *
          PowerSeries.coeff k (bivariateBellSeries x₁ x₂) := by
    rw [← Finset.sum_range_reflect
      (fun k ↦ PowerSeries.coeff (n - k) (apostolBaseSeries lam eta delta ^ alpha) *
        PowerSeries.coeff k (bivariateBellSeries x₁ x₂)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.succ_sub_one, Nat.sub_sub_self hkn]
  rw [bellApostolPoly_def, bellApostolSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (apostolBaseSeries lam eta delta ^ alpha) *
        PowerSeries.coeff j (bivariateBellSeries x₁ x₂)),
    href, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [coeff_bivariateBellSeries, ← hch]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk0]

/-- Analytic partial derivative of `bellApostolPoly` with respect to the second variable $x_2$:
$\frac{\partial}{\partial x_2}
{}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
{}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1 + 1, x_2; \lambda; \eta, \delta) -
{}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$. -/
theorem hasDerivAt_bellApostolPoly_right (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    HasDerivAt (fun y : ℂ ↦ bellApostolPoly n alpha x₁ y lam eta delta)
      (bellApostolPoly n alpha (x₁ + 1) x₂ lam eta delta -
        bellApostolPoly n alpha x₁ x₂ lam eta delta) x₂ := by
  let c : ℕ → ℂ := fun k ↦
    (n.choose k : ℂ) * ((n - k).factorial : ℂ) *
      PowerSeries.coeff (n - k) (apostolBaseSeries lam eta delta ^ alpha)
  have hsum :
      HasDerivAt (fun y : ℂ ↦ ∑ k ∈ Finset.range (n + 1), c k * bivariateBellPoly k x₁ y)
        (∑ k ∈ Finset.range (n + 1),
          c k * (bivariateBellPoly k (x₁ + 1) x₂ - bivariateBellPoly k x₁ x₂)) x₂ :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_bivariateBellPoly_right k x₁ x₂).const_mul (c k)
  have hval :
      (∑ k ∈ Finset.range (n + 1),
        c k * (bivariateBellPoly k (x₁ + 1) x₂ - bivariateBellPoly k x₁ x₂)) =
        bellApostolPoly n alpha (x₁ + 1) x₂ lam eta delta -
          bellApostolPoly n alpha x₁ x₂ lam eta delta := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← bellApostolPoly_eq_sum_bivariateBellPoly n alpha (x₁ + 1) x₂ lam eta delta,
      ← bellApostolPoly_eq_sum_bivariateBellPoly n alpha x₁ x₂ lam eta delta]
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  exact bellApostolPoly_eq_sum_bivariateBellPoly n alpha x₁ y lam eta delta

/-- Partial derivative `deriv` of `bellApostolPoly` with respect to the second variable $x_2$. -/
theorem deriv_bellApostolPoly_right (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    deriv (fun y : ℂ ↦ bellApostolPoly n alpha x₁ y lam eta delta) x₂ =
      bellApostolPoly n alpha (x₁ + 1) x₂ lam eta delta -
        bellApostolPoly n alpha x₁ x₂ lam eta delta :=
  (hasDerivAt_bellApostolPoly_right n alpha x₁ x₂ lam eta delta).deriv

end Derivatives

/-! ### Source discrepancy counterexamples -/

section Errata

private lemma exists_bound_of_hasSum_powerSeries {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    {g : ℝ → ℂ}
    (hg : ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ a n * (t : ℂ) ^ n / (n.factorial : ℂ)) (g t)) :
    ∃ R M : ℝ, 0 < R ∧ R ≤ r ∧ 0 ≤ M ∧
      (∀ t : ℝ, 0 < t → t ≤ R → ‖g t‖ ≤ 2 * M) ∧
      (∀ t : ℝ, 0 < t → t ≤ R → ‖g t - a 0‖ ≤ (M / R) * t) := by
  let c : ℕ → ℂ := fun n ↦ a n / (n.factorial : ℂ)
  have hc0 : c 0 = a 0 := by simp [c]
  have hterm : ∀ (n : ℕ) (t : ℝ), a n * (t : ℂ) ^ n / (n.factorial : ℂ) = c n * (t : ℂ) ^ n := by
    intro n t
    dsimp [c]
    ring
  let R₀ : ℝ := r / 2
  let R : ℝ := R₀ / 2
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_lt : R₀ < r := half_lt_self hr
  have hR_pos : 0 < R := by positivity
  have hR_lt : R < R₀ := half_lt_self hR₀_pos
  have hR_le : R ≤ r := hR_lt.le.trans hR₀_lt.le
  have hsum₀ : Summable (fun n : ℕ ↦ c n * (R₀ : ℂ) ^ n) := by
    have h := hg R₀ hR₀_pos hR₀_lt
    simp_rw [hterm] at h
    exact h.summable
  have htend : Tendsto (fun n : ℕ ↦ ‖c n * (R₀ : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using hsum₀.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let M : ℝ := 1 + ∑ n ∈ Finset.range N, ‖c n * (R₀ : ℂ) ^ n‖
  have hM_nonneg : 0 ≤ M := by
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N, ‖c n * (R₀ : ℂ) ^ n‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hcoeff_bound : ∀ n : ℕ, ‖c n‖ * R₀ ^ n ≤ M := by
    intro n
    have hnorm_eq : ‖c n * (R₀ : ℂ) ^ n‖ = ‖c n‖ * R₀ ^ n := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]
    rw [← hnorm_eq]
    rcases lt_or_ge n N with hn | hn
    · have hle : ‖c n * (R₀ : ℂ) ^ n‖ ≤ ∑ m ∈ Finset.range N, ‖c m * (R₀ : ℂ) ^ m‖ :=
        Finset.single_le_sum (fun m _ ↦ norm_nonneg (c m * (R₀ : ℂ) ^ m))
          (Finset.mem_range.mpr hn)
      linarith
    · have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range N, ‖c m * (R₀ : ℂ) ^ m‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  refine ⟨R, M, hR_pos, hR_le, hM_nonneg, ?_, ?_⟩
  · intro t ht_pos ht_le
    have ht_lt : t < r := ht_le.trans_lt (hR_lt.trans hR₀_lt)
    have hhas : HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ n) (g t) := by
      simpa [hterm] using hg t ht_pos ht_lt
    have hratio_nonneg : 0 ≤ t / R₀ := div_nonneg ht_pos.le hR₀_pos.le
    have hratio_le : t / R₀ ≤ 1 / 2 := by
      rw [div_le_iff₀ hR₀_pos]
      dsimp [R] at ht_le
      linarith
    have hbound : ∀ n : ℕ, ‖c n * (t : ℂ) ^ n‖ ≤ M * ((1 : ℝ) / 2) ^ n := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have ht_eq : t ^ n = R₀ ^ n * (t / R₀) ^ n := by
        rw [← mul_pow, mul_div_cancel₀ _ hR₀_pos.ne']
      rw [ht_eq, ← mul_assoc]
      exact mul_le_mul (hcoeff_bound n)
        (pow_le_pow_left₀ hratio_nonneg hratio_le n) (by positivity) hM_nonneg
    have hgeom : HasSum (fun n : ℕ ↦ M * ((1 : ℝ) / 2) ^ n) (2 * M) := by
      simpa [mul_comm] using hasSum_geometric_two.mul_left M
    rw [← hhas.tsum_eq]
    exact tsum_of_norm_bounded hgeom hbound
  · intro t ht_pos ht_le
    have ht_lt : t < r := ht_le.trans_lt (hR_lt.trans hR₀_lt)
    have hhas : HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ n) (g t) := by
      simpa [hterm] using hg t ht_pos ht_lt
    have hhas_tail : HasSum (fun m : ℕ ↦ c (m + 1) * (t : ℂ) ^ (m + 1)) (g t - a 0) := by
      have hshift := (hasSum_nat_add_iff' 1).mpr hhas
      simpa [hc0] using hshift
    have hratio_nonneg : 0 ≤ t / R₀ := div_nonneg ht_pos.le hR₀_pos.le
    have hratio_le : t / R₀ ≤ 1 / 2 := by
      rw [div_le_iff₀ hR₀_pos]
      dsimp [R] at ht_le
      linarith
    have hbound : ∀ m : ℕ, ‖c (m + 1) * (t : ℂ) ^ (m + 1)‖ ≤
        (M * (t / R₀)) * ((1 : ℝ) / 2) ^ m := by
      intro m
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have ht_eq : t ^ (m + 1) = R₀ ^ (m + 1) * (t / R₀) * (t / R₀) ^ m := by
        calc
          t ^ (m + 1) = R₀ ^ (m + 1) * (t / R₀) ^ (m + 1) := by
            rw [← mul_pow, mul_div_cancel₀ _ hR₀_pos.ne']
          _ = R₀ ^ (m + 1) * (t / R₀) * (t / R₀) ^ m := by
            rw [pow_succ']
            ring
      rw [ht_eq]
      have h1 : ‖c (m + 1)‖ * (R₀ ^ (m + 1) * (t / R₀) * (t / R₀) ^ m) =
          (‖c (m + 1)‖ * R₀ ^ (m + 1)) * (t / R₀) * (t / R₀) ^ m := by ring
      rw [h1]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (hcoeff_bound (m + 1)) hratio_nonneg)
        (pow_le_pow_left₀ hratio_nonneg hratio_le m) (by positivity)
        (mul_nonneg hM_nonneg hratio_nonneg)
    have hgeom : HasSum (fun m : ℕ ↦ (M * (t / R₀)) * ((1 : ℝ) / 2) ^ m) ((M / R) * t) := by
      have hsum_eq : (M * (t / R₀)) * 2 = (M / R) * t := by
        dsimp [R]
        field_simp [hR₀_pos.ne']
      simpa [hsum_eq] using hasSum_geometric_two.mul_left (M * (t / R₀))
    rw [← hhas_tail.tsum_eq]
    exact tsum_of_norm_bounded hgeom hbound

/-- Counterexample to Eqs. (1.21), (2.1), and (3.4) for fractional complex
$\delta = 1/2$: when $\alpha = 1, \lambda = 1, \eta = 0, x_1 = 0, x_2 = 0, \delta = 1/2$, no
power series $\sum_{n=0}^{\infty} a_n \frac{t^n}{n!}$ represents the generating-function
right-hand side on any interval $(0, r)$ with $r > 0$. -/
theorem not_exists_hasSum_genFun_half :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ a : ℕ → ℂ, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ a n * (t : ℂ) ^ n / (n.factorial : ℂ))
        ((((2 : ℂ) ^ (0 : ℂ) * (t : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ 1 *
          Complex.exp (0 * (t : ℂ) + 0 * (Complex.exp (t : ℂ) - 1))) := by
  rintro ⟨r, hr, a, ha⟩
  let g : ℝ → ℂ := fun t ↦
    (((2 : ℂ) ^ (0 : ℂ) * (t : ℂ) ^ (1 / 2 : ℂ)) /
      ((1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ 1 *
      Complex.exp (0 * (t : ℂ) + 0 * (Complex.exp (t : ℂ) - 1))
  have hg_norm : ∀ t : ℝ, 0 < t → ‖g t‖ = Real.sqrt t / (Real.exp t + 1) := by
    intro t ht
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hcpow : (t : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt t : ℂ) := by
      rw [hhalf, ← Complex.ofReal_cpow ht.le, ← Real.sqrt_eq_rpow]
    have hg_eq : g t = ((Real.sqrt t / (Real.exp t + 1) : ℝ) : ℂ) := by
      dsimp [g]
      rw [Complex.cpow_zero, one_mul, hcpow, one_mul, ← Complex.ofReal_exp]
      simp [Complex.ofReal_div, Complex.ofReal_add]
    rw [hg_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨R, M, hR_pos, _, hM_nonneg, _, hdiff⟩ := exists_bound_of_hasSum_powerSeries hr ha
  have ha0 : a 0 = 0 := by
    by_contra ha0_ne
    have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr ha0_ne
    let K : ℝ := M / R + 1
    have hK_pos : 0 < K := by positivity
    let t : ℝ := min R (min (‖a 0‖ / (4 * K)) ((‖a 0‖ / 4) ^ 2))
    have ht_pos : 0 < t := by positivity
    have ht_le_R : t ≤ R := min_le_left _ _
    have ht_le_lin : t ≤ ‖a 0‖ / (4 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have ht_le_sq : t ≤ (‖a 0‖ / 4) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsqrt_le : Real.sqrt t ≤ ‖a 0‖ / 4 := by
      calc
        Real.sqrt t ≤ Real.sqrt ((‖a 0‖ / 4) ^ 2) := Real.sqrt_le_sqrt ht_le_sq
        _ = ‖a 0‖ / 4 := Real.sqrt_sq (by positivity)
    have hden_ge : (1 : ℝ) ≤ Real.exp t + 1 := by
      linarith [Real.exp_pos t]
    have hgt_le : ‖g t‖ ≤ ‖a 0‖ / 4 := by
      rw [hg_norm t ht_pos]
      calc
        Real.sqrt t / (Real.exp t + 1) ≤ Real.sqrt t / 1 :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg t) zero_lt_one hden_ge
        _ = Real.sqrt t := div_one _
        _ ≤ ‖a 0‖ / 4 := hsqrt_le
    have hdiff_le : ‖g t - a 0‖ ≤ ‖a 0‖ / 4 := by
      have h1 := hdiff t ht_pos ht_le_R
      have hMR_le : M / R ≤ K := le_add_of_nonneg_right zero_le_one
      calc
        ‖g t - a 0‖ ≤ (M / R) * t := h1
        _ ≤ K * (‖a 0‖ / (4 * K)) :=
          mul_le_mul hMR_le ht_le_lin ht_pos.le hK_pos.le
        _ = ‖a 0‖ / 4 := by field_simp [hK_pos.ne']
    have htri : ‖a 0‖ ≤ ‖g t‖ + ‖g t - a 0‖ := by
      calc
        ‖a 0‖ = ‖g t - (g t - a 0)‖ := by ring_nf
        _ ≤ ‖g t‖ + ‖g t - a 0‖ := norm_sub_le _ _
    linarith
  have hgt_bound : ∀ t : ℝ, 0 < t → t ≤ R → ‖g t‖ ≤ (M / R) * t := by
    intro t ht_pos ht_le
    have h := hdiff t ht_pos ht_le
    simpa [g, ha0] using h
  let C : ℝ := Real.exp 1 + 1
  have hC_pos : 0 < C := by positivity
  let t : ℝ := min R (min 1 ((R / (2 * (M + 1) * C)) ^ 2))
  have ht_pos : 0 < t := by positivity
  have ht_le_R : t ≤ R := min_le_left _ _
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_sq : t ≤ (R / (2 * (M + 1) * C)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_le : Real.sqrt t ≤ R / (2 * (M + 1) * C) := by
    calc
      Real.sqrt t ≤ Real.sqrt ((R / (2 * (M + 1) * C)) ^ 2) := Real.sqrt_le_sqrt ht_le_sq
      _ = R / (2 * (M + 1) * C) := Real.sqrt_sq (by positivity)
  have h1 : Real.sqrt t / (Real.exp t + 1) ≤ (M / R) * (Real.sqrt t * Real.sqrt t) := by
    have hb := hgt_bound t ht_pos ht_le_R
    rw [hg_norm t ht_pos] at hb
    conv_rhs at hb => rw [← Real.mul_self_sqrt ht_pos.le]
    exact hb
  have h2 : (Real.exp t + 1)⁻¹ ≤ (M / R) * Real.sqrt t := by
    have hmul : Real.sqrt t * (Real.exp t + 1)⁻¹ ≤ Real.sqrt t * ((M / R) * Real.sqrt t) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
    exact le_of_mul_le_mul_left hmul hsqrt_pos
  have hexp_le : Real.exp t + 1 ≤ C := by
    dsimp [C]
    linarith [Real.exp_le_exp.mpr ht_le_one]
  have hC_inv_le : C⁻¹ ≤ (Real.exp t + 1)⁻¹ :=
    inv_anti₀ (by positivity) hexp_le
  have h3 : C⁻¹ ≤ (M / (2 * (M + 1))) * C⁻¹ := by
    calc
      C⁻¹ ≤ (Real.exp t + 1)⁻¹ := hC_inv_le
      _ ≤ (M / R) * Real.sqrt t := h2
      _ ≤ (M / R) * (R / (2 * (M + 1) * C)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (M / (2 * (M + 1))) * C⁻¹ := by
        field_simp [hR_pos.ne', hC_pos.ne']
  have hM_lt : M / (2 * (M + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h4 : (M / (2 * (M + 1))) * C⁻¹ < 1 * C⁻¹ :=
    mul_lt_mul_of_pos_right hM_lt (inv_pos.mpr hC_pos)
  linarith

/-- Counterexample to Eqs. (1.21), (2.1), and (3.4) for negative integer
$\delta = -1$: when $\alpha = 1, \lambda = 1, \eta = 0, x_1 = 0, x_2 = 0, \delta = -1$, the
generating-function right-hand side blows up like $t^{-1}/2$ as $t \to 0^+$ and admits no power
series representation on any $(0, r)$ with $r > 0$. -/
theorem not_exists_hasSum_genFun_neg_one :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ a : ℕ → ℂ, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ a n * (t : ℂ) ^ n / (n.factorial : ℂ))
        ((((2 : ℂ) ^ (0 : ℂ) * (t : ℂ) ^ (-1 : ℂ)) /
          ((1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ 1 *
          Complex.exp (0 * (t : ℂ) + 0 * (Complex.exp (t : ℂ) - 1))) := by
  rintro ⟨r, hr, a, ha⟩
  let g : ℝ → ℂ := fun t ↦
    (((2 : ℂ) ^ (0 : ℂ) * (t : ℂ) ^ (-1 : ℂ)) /
      ((1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ 1 *
      Complex.exp (0 * (t : ℂ) + 0 * (Complex.exp (t : ℂ) - 1))
  have hg_norm : ∀ t : ℝ, 0 < t → ‖g t‖ = (t * (Real.exp t + 1))⁻¹ := by
    intro t ht
    have hg_eq : g t = (((t * (Real.exp t + 1))⁻¹ : ℝ) : ℂ) := by
      dsimp [g]
      rw [Complex.cpow_zero, one_mul, Complex.cpow_neg_one, one_mul, ← Complex.ofReal_exp]
      simp only [zero_mul, add_zero, Complex.exp_zero, mul_one, pow_one,
        Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
        div_eq_mul_inv, ← mul_inv]
    rw [hg_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨R, M, hR_pos, _, hM_nonneg, hbound, _⟩ := exists_bound_of_hasSum_powerSeries hr ha
  let C : ℝ := Real.exp 1 + 1
  have hC_pos : 0 < C := by positivity
  let t : ℝ := min R (min 1 ((2 * (M + 1) * C)⁻¹))
  have ht_pos : 0 < t := by positivity
  have ht_le_R : t ≤ R := min_le_left _ _
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_inv : t ≤ (2 * (M + 1) * C)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hexp_le : Real.exp t + 1 ≤ C := by
    dsimp [C]
    linarith [Real.exp_le_exp.mpr ht_le_one]
  have hprod_le : t * (Real.exp t + 1) ≤ (2 * (M + 1))⁻¹ := by
    calc
      t * (Real.exp t + 1) ≤ (2 * (M + 1) * C)⁻¹ * C :=
        mul_le_mul ht_le_inv hexp_le (by positivity) (by positivity)
      _ = (2 * (M + 1))⁻¹ := by field_simp [hC_pos.ne']
  have hgt_ge : 2 * (M + 1) ≤ ‖g t‖ := by
    rw [hg_norm t ht_pos]
    have hinv := inv_anti₀ (by positivity) hprod_le
    simpa [inv_inv] using hinv
  have hgt_le : ‖g t‖ ≤ 2 * M := hbound t ht_pos ht_le_R
  linarith

/-- At $\lambda = -1$, the radius $\lVert \log(-\lambda) \rVert$ in Eq. (2.1) vanishes. -/
theorem norm_log_neg_neg_one : ‖Complex.log (-(-1 : ℂ))‖ = 0 := by
  simp

/-- Counterexample to Eqs. (1.21), (2.1), and (3.4) at the pole
$(\lambda, \delta) = (-1, 0)$: when $\alpha = 1, \lambda = -1, \eta = 0, x_1 = 0, x_2 = 0,
\delta = 0$, the generating-function right-hand side blows up like $t^{-1}$ as $t \to 0^+$ and
admits no power series representation on any $(0, r)$ with $r > 0$. -/
theorem not_exists_hasSum_genFun_lam_neg_one_delta_zero :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ a : ℕ → ℂ, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ a n * (t : ℂ) ^ n / (n.factorial : ℂ))
        ((((2 : ℂ) ^ (0 : ℂ) * (t : ℂ) ^ (0 : ℂ)) /
          ((-1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ 1 *
          Complex.exp (0 * (t : ℂ) + 0 * (Complex.exp (t : ℂ) - 1))) := by
  rintro ⟨r, hr, a, ha⟩
  let g : ℝ → ℂ := fun t ↦
    (((2 : ℂ) ^ (0 : ℂ) * (t : ℂ) ^ (0 : ℂ)) /
      ((-1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ 1 *
      Complex.exp (0 * (t : ℂ) + 0 * (Complex.exp (t : ℂ) - 1))
  have hg_norm : ∀ t : ℝ, 0 < t → ‖g t‖ = (Real.exp t - 1)⁻¹ := by
    intro t ht
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hg_eq : g t = (((1 - Real.exp t)⁻¹ : ℝ) : ℂ) := by
      dsimp [g]
      rw [Complex.cpow_zero, Complex.cpow_zero, one_mul, ← Complex.ofReal_exp]
      simp only [zero_mul, add_zero, Complex.exp_zero, mul_one, pow_one,
        Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hg_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (inv_nonpos.mpr (by linarith)),
      ← inv_neg, neg_sub]
  obtain ⟨R, M, hR_pos, _, hM_nonneg, hbound, _⟩ := exists_bound_of_hasSum_powerSeries hr ha
  let t : ℝ := min R (min (1 / 2) ((4 * (M + 1))⁻¹))
  have ht_pos : 0 < t := by positivity
  have ht_le_R : t ≤ R := min_le_left _ _
  have ht_le_half : t ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_inv : t ≤ (4 * (M + 1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht_pos
  have hexp_sub_le : Real.exp t - 1 ≤ 2 * t := by
    have h1 : 1 - t ≤ (Real.exp t)⁻¹ := by
      have h := Real.add_one_le_exp (-t)
      rw [Real.exp_neg] at h
      linarith
    have h1t_pos : 0 < 1 - t := by linarith
    have hexp_le_inv : Real.exp t ≤ (1 - t)⁻¹ := by
      have hinv := inv_anti₀ h1t_pos h1
      simpa [inv_inv] using hinv
    have hdiv_le : t / (1 - t) ≤ 2 * t := by
      rw [div_le_iff₀ h1t_pos]
      nlinarith
    have hsub_eq : (1 - t)⁻¹ - 1 = t / (1 - t) := by
      field_simp [h1t_pos.ne']
      ring
    linarith
  have hsub_le_inv : Real.exp t - 1 ≤ (2 * (M + 1))⁻¹ := by
    calc
      Real.exp t - 1 ≤ 2 * t := hexp_sub_le
      _ ≤ 2 * (4 * (M + 1))⁻¹ := by linarith
      _ = (2 * (M + 1))⁻¹ := by
        field_simp
        norm_num
  have hgt_ge : 2 * (M + 1) ≤ ‖g t‖ := by
    rw [hg_norm t ht_pos]
    have hinv := inv_anti₀ (by linarith) hsub_le_inv
    simpa [inv_inv] using hinv
  have hgt_le : ‖g t‖ ≤ 2 * M := hbound t ht_pos ht_le_R
  linarith

/-- Counterexample to the printed left subscript $\mathfrak{B}$ on the first summand factor in
Eq. (2.3): at $n = 2, \alpha = 0, x_1 = 1, x_2 = 0$, the left-hand side evaluates to $1$ while
the printed right-hand side evaluates to $2$. -/
theorem theorem_2_1_printed_counterexample (lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly 2 0 1 0 lam eta delta ≠
      ∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℂ) * bellApostolPoly k 0 0 1 lam eta delta * touchardPoly (2 - k) 0 := by
  have hlhs : bellApostolPoly 2 0 1 0 lam eta delta = 1 := by
    simp
  have hrhs :
      (∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℂ) * bellApostolPoly k 0 0 1 lam eta delta *
          touchardPoly (2 - k) 0) = 2 := by
    simp [Finset.sum_range_succ]
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample to the printed subscript $n$ instead of $n - j$ in Eq. (3.5): at
$n = 1, \alpha = 0, x_1 = 2, x_2 = 0$, the left-hand side evaluates to $2$ while the printed
right-hand side vanishes. -/
theorem theorem_3_4_printed_counterexample (lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly 1 0 2 0 lam eta delta ≠
      ∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range (j + 1),
        (Nat.choose 1 j : ℂ) * (descPochhammer ℂ k).eval 2 *
          (Nat.stirlingSecond j k : ℂ) * bellApostolPoly 1 0 0 0 lam eta delta := by
  simp

private lemma not_exists_hasSum_sqrt_div {g : ℝ → ℂ} {den : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂)
    (hden_ge : ∀ t : ℝ, 0 < t → c₁ ≤ den t)
    (hden_le : ∀ t : ℝ, 0 < t → t ≤ 1 → den t ≤ c₂)
    (hg_norm : ∀ t : ℝ, 0 < t → ‖g t‖ = Real.sqrt t / den t) :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ a : ℕ → ℂ, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ a n * (t : ℂ) ^ n / (n.factorial : ℂ)) (g t) := by
  rintro ⟨r, hr, a, ha⟩
  obtain ⟨R, M, hR_pos, _, hM_nonneg, _, hdiff⟩ := exists_bound_of_hasSum_powerSeries hr ha
  have ha0 : a 0 = 0 := by
    by_contra ha0_ne
    have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr ha0_ne
    let K : ℝ := M / R + 1
    have hK_pos : 0 < K := by positivity
    let t : ℝ := min R (min (‖a 0‖ / (4 * K)) ((‖a 0‖ / 4) ^ 2))
    have ht_pos : 0 < t := by positivity
    have ht_le_R : t ≤ R := min_le_left _ _
    have ht_le_lin : t ≤ ‖a 0‖ / (4 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have ht_le_sq : t ≤ (‖a 0‖ / 4) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsqrt_le : Real.sqrt t ≤ ‖a 0‖ / 4 := by
      calc
        Real.sqrt t ≤ Real.sqrt ((‖a 0‖ / 4) ^ 2) := Real.sqrt_le_sqrt ht_le_sq
        _ = ‖a 0‖ / 4 := Real.sqrt_sq (by positivity)
    have hgt_le : ‖g t‖ ≤ ‖a 0‖ / 4 := by
      rw [hg_norm t ht_pos]
      calc
        Real.sqrt t / den t ≤ Real.sqrt t / 1 :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg t) zero_lt_one (hc₁.trans (hden_ge t ht_pos))
        _ = Real.sqrt t := div_one _
        _ ≤ ‖a 0‖ / 4 := hsqrt_le
    have hdiff_le : ‖g t - a 0‖ ≤ ‖a 0‖ / 4 := by
      have h1 := hdiff t ht_pos ht_le_R
      have hMR_le : M / R ≤ K := le_add_of_nonneg_right zero_le_one
      calc
        ‖g t - a 0‖ ≤ (M / R) * t := h1
        _ ≤ K * (‖a 0‖ / (4 * K)) :=
          mul_le_mul hMR_le ht_le_lin ht_pos.le hK_pos.le
        _ = ‖a 0‖ / 4 := by field_simp [hK_pos.ne']
    have htri : ‖a 0‖ ≤ ‖g t‖ + ‖g t - a 0‖ := by
      calc
        ‖a 0‖ = ‖g t - (g t - a 0)‖ := by ring_nf
        _ ≤ ‖g t‖ + ‖g t - a 0‖ := norm_sub_le _ _
    linarith
  have hgt_bound : ∀ t : ℝ, 0 < t → t ≤ R → ‖g t‖ ≤ (M / R) * t := by
    intro t ht_pos ht_le
    simpa [ha0] using hdiff t ht_pos ht_le
  let t : ℝ := min R (min 1 ((R / (2 * (M + 1) * c₂)) ^ 2))
  have ht_pos : 0 < t := by positivity
  have ht_le_R : t ≤ R := min_le_left _ _
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_sq : t ≤ (R / (2 * (M + 1) * c₂)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_le : Real.sqrt t ≤ R / (2 * (M + 1) * c₂) := by
    calc
      Real.sqrt t ≤ Real.sqrt ((R / (2 * (M + 1) * c₂)) ^ 2) := Real.sqrt_le_sqrt ht_le_sq
      _ = R / (2 * (M + 1) * c₂) := Real.sqrt_sq (by positivity)
  have h1 : Real.sqrt t / den t ≤ (M / R) * (Real.sqrt t * Real.sqrt t) := by
    have hb := hgt_bound t ht_pos ht_le_R
    rw [hg_norm t ht_pos] at hb
    conv_rhs at hb => rw [← Real.mul_self_sqrt ht_pos.le]
    exact hb
  have h2 : (den t)⁻¹ ≤ (M / R) * Real.sqrt t := by
    have hmul : Real.sqrt t * (den t)⁻¹ ≤ Real.sqrt t * ((M / R) * Real.sqrt t) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
    exact le_of_mul_le_mul_left hmul hsqrt_pos
  have hc₂_inv_le : c₂⁻¹ ≤ (den t)⁻¹ :=
    inv_anti₀ (by linarith [hc₁, hden_ge t ht_pos]) (hden_le t ht_pos ht_le_one)
  have h3 : c₂⁻¹ ≤ (M / (2 * (M + 1))) * c₂⁻¹ := by
    calc
      c₂⁻¹ ≤ (den t)⁻¹ := hc₂_inv_le
      _ ≤ (M / R) * Real.sqrt t := h2
      _ ≤ (M / R) * (R / (2 * (M + 1) * c₂)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (M / (2 * (M + 1))) * c₂⁻¹ := by field_simp [hR_pos.ne', hc₂.ne']
  have hM_lt : M / (2 * (M + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h4 : (M / (2 * (M + 1))) * c₂⁻¹ < 1 * c₂⁻¹ :=
    mul_lt_mul_of_pos_right hM_lt (inv_pos.mpr hc₂)
  linarith

/-- Counterexample to Eq. (1.16) for fractional order $\alpha = 1/2$: when $\lambda = 2$
and $x_1 = 0$, the generating-function left-hand side $\bigl(\frac{t}{2 e^t - 1}\bigr)^{1/2}$
behaves like $t^{1/2}$ as $t \to 0^+$ and admits no power series representation on any $(0, r)$
with $r > 0$. -/
theorem not_exists_hasSum_apostolBernoulli_half :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ a : ℕ → ℂ, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ a n * (t : ℂ) ^ n / (n.factorial : ℂ))
        (Complex.exp (0 * (t : ℂ)) *
          ((t : ℂ) / ((2 : ℂ) * Complex.exp (t : ℂ) - 1)) ^ (1 / 2 : ℂ)) := by
  let den : ℝ → ℝ := fun t ↦ Real.sqrt (2 * Real.exp t - 1)
  refine not_exists_hasSum_sqrt_div (den := den) (c₁ := 1) (c₂ := Real.sqrt (2 * Real.exp 1 - 1))
    le_rfl (Real.sqrt_pos.mpr (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])) ?_ ?_ ?_
  · intro t ht
    have hexp : 1 ≤ Real.exp t := (Real.one_lt_exp_iff.mpr ht).le
    simpa [den] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 2 * Real.exp t - 1)
  · intro t _ ht1
    exact Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.mpr ht1])
  · intro t ht
    have hden_pos : 0 < 2 * Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have harg : (t : ℂ) / ((2 : ℂ) * Complex.exp (t : ℂ) - 1) =
        ((t / (2 * Real.exp t - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]
      simp [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
    have hcpow :
        Complex.exp (0 * (t : ℂ)) *
            ((t : ℂ) / ((2 : ℂ) * Complex.exp (t : ℂ) - 1)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt t / den t : ℝ) : ℂ) := by
      rw [zero_mul, Complex.exp_zero, one_mul, harg, hhalf,
        ← Complex.ofReal_cpow (div_nonneg ht.le hden_pos.le), ← Real.sqrt_eq_rpow,
        Real.sqrt_div ht.le]
    rw [hcpow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Counterexample to Eq. (1.18) for fractional order $\alpha = 1/2$: when $\lambda = 1$
and $x_1 = 0$, the generating-function left-hand side $\bigl(\frac{2t}{e^t + 1}\bigr)^{1/2}$
behaves like $\sqrt{2}\,t^{1/2}$ as $t \to 0^+$ and admits no power series representation on any
$(0, r)$ with $r > 0$. -/
theorem not_exists_hasSum_apostolGenocchi_half :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ a : ℕ → ℂ, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ a n * (t : ℂ) ^ n / (n.factorial : ℂ))
        (Complex.exp (0 * (t : ℂ)) *
          ((2 * (t : ℂ)) / ((1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ (1 / 2 : ℂ)) := by
  let den : ℝ → ℝ := fun t ↦ Real.sqrt ((Real.exp t + 1) / 2)
  refine not_exists_hasSum_sqrt_div (den := den) (c₁ := 1) (c₂ := Real.sqrt ((Real.exp 1 + 1) / 2))
    le_rfl (Real.sqrt_pos.mpr (by positivity)) ?_ ?_ ?_
  · intro t ht
    have hexp : 1 ≤ Real.exp t := (Real.one_lt_exp_iff.mpr ht).le
    simpa [den] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ (Real.exp t + 1) / 2)
  · intro t _ ht1
    exact Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.mpr ht1])
  · intro t ht
    have hden_pos : 0 < (Real.exp t + 1) / 2 := by positivity
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have harg : (2 * (t : ℂ)) / ((1 : ℂ) * Complex.exp (t : ℂ) + 1) =
        ((t / ((Real.exp t + 1) / 2) : ℝ) : ℂ) := by
      have hne : (Real.exp t : ℂ) + 1 ≠ 0 := by
        exact_mod_cast (by positivity : Real.exp t + 1 ≠ 0)
      rw [← Complex.ofReal_exp]
      push_cast
      field_simp [hne]
    have hcpow :
        Complex.exp (0 * (t : ℂ)) *
            ((2 * (t : ℂ)) / ((1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt t / den t : ℝ) : ℂ) := by
      rw [zero_mul, Complex.exp_zero, one_mul, harg, hhalf,
        ← Complex.ofReal_cpow (div_nonneg ht.le hden_pos.le), ← Real.sqrt_eq_rpow,
        Real.sqrt_div ht.le]
    rw [hcpow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end Errata

/-! ### Joint intended-domain non-vacuity witness -/

section Witness

private lemma bellApostolPoly_witness_val : bellApostolPoly 3 2 3 5 2 1 1 = 160 / 9 := by
  have hc : PowerSeries.constantCoeff (PowerSeries.C (2 : ℂ) * PowerSeries.exp ℂ + 1) ≠ 0 := by
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      map_one, mul_one]
    norm_num
  have hU_eq :
      (PowerSeries.C (2 : ℂ) * PowerSeries.exp ℂ + 1) *
        (PowerSeries.C (2 : ℂ) * (PowerSeries.C (2 : ℂ) * PowerSeries.exp ℂ + 1)⁻¹) =
      PowerSeries.C (2 : ℂ) := by
    rw [← mul_assoc,
      mul_comm (PowerSeries.C (2 : ℂ) * PowerSeries.exp ℂ + 1) (PowerSeries.C 2),
      mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]
  have hU0_raw :
      PowerSeries.coeff 0
        (PowerSeries.C (2 : ℂ) * (PowerSeries.C (2 : ℂ) * PowerSeries.exp ℂ + 1)⁻¹) = 2 / 3 := by
    have h0 := congrArg (PowerSeries.coeff 0) hU_eq
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, map_one, mul_one] at h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff] at h0
    rw [PowerSeries.coeff_C_mul]
    linear_combination h0 / 3
  obtain ⟨U, hbase, hU0, hU1⟩ :
      ∃ U : PowerSeries ℂ,
        apostolBaseSeries 2 1 1 = PowerSeries.X * U ∧
          PowerSeries.coeff 0 U = 2 / 3 ∧ PowerSeries.coeff 1 U = -4 / 9 := by
    refine ⟨PowerSeries.C (2 : ℂ) * (PowerSeries.C (2 : ℂ) * PowerSeries.exp ℂ + 1)⁻¹,
      ?_, hU0_raw, ?_⟩
    · have h2_ne : (2 : ℂ) ≠ -1 := by norm_num
      rw [apostolBaseSeries_of_ne_neg_one h2_ne 1 1, Complex.cpow_one, pow_one]
      ring
    · have h1 := congrArg (PowerSeries.coeff 1) hU_eq
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (PowerSeries.C (2 : ℂ) * PowerSeries.exp ℂ + 1) *
            PowerSeries.coeff j
              (PowerSeries.C (2 : ℂ) * (PowerSeries.C (2 : ℂ) * PowerSeries.exp ℂ + 1)⁻¹)),
        Finset.sum_range_succ, Finset.sum_range_one] at h1
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp, PowerSeries.coeff_one,
        PowerSeries.coeff_C, one_ne_zero, ↓reduceIte, Nat.sub_zero, Nat.sub_self,
        Nat.factorial_zero, Nat.factorial_one, eq_ratCast, hU0_raw] at h1
      norm_num at h1
      rw [PowerSeries.coeff_C_mul]
      linear_combination h1 / 3
  have hU2_0 : PowerSeries.coeff 0 (U ^ 2) = 4 / 9 := by
    rw [sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i U * PowerSeries.coeff j U),
      Finset.sum_range_one]
    simp only [Nat.sub_self, hU0]
    norm_num
  have hU2_1 : PowerSeries.coeff 1 (U ^ 2) = -16 / 27 := by
    rw [sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i U * PowerSeries.coeff j U),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hU0, hU1]
    norm_num
  have hB0 : PowerSeries.coeff 0 (bivariateBellSeries 3 5) = 1 := by
    simp
  have hB1 : PowerSeries.coeff 1 (bivariateBellSeries 3 5) = 8 := by
    rw [coeff_bivariateBellSeries, bivariateBellPoly_def, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [touchardPoly_def, Finset.sum_range_succ, Nat.stirlingSecond_self]
    norm_num
  have hser : bellApostolSeries 2 3 5 2 1 1 =
      PowerSeries.X ^ 2 * (U ^ 2 * bivariateBellSeries 3 5) := by
    rw [bellApostolSeries_def, hbase]
    ring
  rw [bellApostolPoly_def, hser, PowerSeries.coeff_X_pow_mul']
  simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (U ^ 2) * PowerSeries.coeff j (bivariateBellSeries 3 5)),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, hU2_0, hU2_1, hB0, hB1]
  norm_num

/-- Explicit joint intended-domain witness at $(\alpha, n, x_1, x_2, \lambda, \eta, \delta) =
(2, 3, 3, 5, 2, 1, 1)$: $\lambda \neq 0$, $\lambda \neq -1$, $\delta > 0$,
$\lVert \log(-\lambda) \rVert > 0$, ${}_{\mathfrak{B}}\mathcal{F}_3^{(2)}(3, 5; 2; 1, 1) =
160 / 9 \neq 0$, and the analytic generating series converges on
$\lVert t \rVert < \lVert \log(-2) \rVert$. -/
theorem intended_domain_joint_witness :
    (2 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ -1 ∧ (0 : ℕ) < 1 ∧
      0 < ‖Complex.log (-(2 : ℂ))‖ ∧
      bellApostolPoly 3 2 3 5 2 1 1 = 160 / 9 ∧
      bellApostolPoly 3 2 3 5 2 1 1 ≠ 0 ∧
      ∀ t : ℂ, ‖t‖ < ‖Complex.log (-(2 : ℂ))‖ →
        HasSum
          (fun m : ℕ ↦ bellApostolPoly m 2 3 5 2 1 1 * t ^ m / (m.factorial : ℂ))
          (((2 : ℂ) ^ (1 : ℂ) * t ^ (1 : ℕ) / ((2 : ℂ) * Complex.exp t + 1)) ^ 2 *
            Complex.exp (3 * t + 5 * (Complex.exp t - 1))) := by
  have h0 : (2 : ℂ) ≠ 0 := by norm_num
  have h1 : (2 : ℂ) ≠ -1 := by norm_num
  have hval : bellApostolPoly 3 2 3 5 2 1 1 = 160 / 9 := bellApostolPoly_witness_val
  refine ⟨h0, h1, Nat.zero_lt_one, norm_log_neg_pos h0 h1, hval, ?_, ?_⟩
  · rw [hval]
    norm_num
  · intro t ht
    exact hasSum_bellApostolPoly 2 3 5 h0 h1 1 1 ht

end Witness

end Papers.arxiv_2109_10550
