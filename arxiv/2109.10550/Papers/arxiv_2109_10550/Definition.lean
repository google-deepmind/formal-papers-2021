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

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2109_10550.Preliminaries

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Definition and Generating Functions of Bell-Based Apostol-Type Polynomials

This module formalizes the definition, explicit polynomial representations, complex-analytic
generating functions on the exact pole-free disk, and classical specializations of the Bell-based
Apostol-type polynomials and numbers of order $\alpha$, following Section 1 and Section 2 of Khan
and Husain's *Bell based Apostol type polynomials and its properties* (`arXiv:2109.10550`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_10550.apostolBaseSeries`: the Apostol-type base formal power series
  representing $\frac{2^\eta X^\delta}{\lambda e^X + 1}$ in $\mathbb{C}\llbracket X \rrbracket$,
  including the removable-singularity branch at $\lambda = -1$ for $\delta \ge 1$, with its
  multiplicative fundamental equation `mul_apostolBaseSeries`.
- `Papers.arxiv_2109_10550.bellApostolSeries`, `Papers.arxiv_2109_10550.bellApostolPoly`,
  `Papers.arxiv_2109_10550.bellApostolNum`, `Papers.arxiv_2109_10550.luLuoApostolPoly`,
  `Papers.arxiv_2109_10550.luLuoApostolNum`: the Bell-based Apostol-type polynomials
  ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$ and numbers of
  order $\alpha$, together with the Lu--Luo generalized Apostol-type polynomials and numbers.
- `Papers.arxiv_2109_10550.bellApostolUnivariatePoly`,
  `Papers.arxiv_2109_10550.bellApostolMvPoly`: explicit polynomial carriers in $\mathbb{C}[X]$
  and $\mathbb{C}[X_1, X_2]$ with evaluation bridges `eval_bellApostolUnivariatePoly` and
  `eval_bellApostolMvPoly`.
- `Papers.arxiv_2109_10550.hasSum_bellApostolPoly_of_ball`,
  `Papers.arxiv_2109_10550.hasSum_bellApostolPoly`,
  `Papers.arxiv_2109_10550.hasSum_bellApostolPoly_zero_lam`,
  `Papers.arxiv_2109_10550.hasSum_bellApostolGenFun_neg_one`: convergent complex exponential
  generating series on pole-free disks, including the exact disk
  $\lVert t \rVert < \lVert \log(-\lambda) \rVert$ and the removable-singularity disk
  $\lVert t \rVert < 2\pi$ at $\lambda = -1$ ($\delta \ge 1$).
- `Papers.arxiv_2109_10550.bellApostolEulerPoly`,
  `Papers.arxiv_2109_10550.apostolBernoulliOrderPoly`,
  `Papers.arxiv_2109_10550.apostolEulerOrderPoly`,
  `Papers.arxiv_2109_10550.apostolGenocchiOrderPoly`: specializations to Bell-based Euler
  polynomials, higher-order Apostol--Bernoulli, Apostol--Euler, and Apostol--Genocchi
  polynomials, and classical `Polynomial.bernoulli` and `Polynomial.genocchi` bridges.

## Source correspondence

Source file: `main.tex` (Sections 1 and 2):

- Higher-order Apostol--Bernoulli, Apostol--Euler, and Apostol--Genocchi polynomials
  (Eqs. (1.16)–(1.18)): `apostolBernoulliOrderPoly`,
  `apostolEulerOrderPoly`, `apostolGenocchiOrderPoly`.
- Lu--Luo generalized Apostol-type polynomials and numbers (Eqs. (1.21)–(1.22)):
  `luLuoApostolPoly`, `luLuoApostolNum`, `hasSum_luLuoApostolPoly`.
- Reductions from generalized Apostol-type polynomials (Eqs. (1.23)–(1.25)):
  `apostolBernoulliOrderPoly_eq_luLuo`, `apostolEulerOrderPoly_eq_luLuo`,
  `apostolGenocchiOrderPoly_eq_luLuo`.
- Bell-based Apostol-type polynomials and numbers (Definition 2.1, Eqs. (2.1)–(2.2)):
  `apostolBaseSeries`, `bellApostolSeries`, `bellApostolPoly`, `bellApostolNum`,
  `hasSum_bellApostolPoly`, `hasSum_bellApostolNum`.
- Specializations (Remarks 2.1, 2.2, and 2.3): `bellApostolEulerPoly`,
  `bellApostolPoly_zero_order`, `bellApostolPoly_zero_right`.

## Formalization Notes

- **Parameter domain of $\delta$ (Eqs. (1.21) and (2.1))**: `delta` is typed as
  `delta : ℕ` (non-negative integers $\mathbb{N}_0$) rather than $\mathbb{C}$, since non-integer
  exponents yield non-analytic functions at $t = 0$ (counterexamples in
  `DerivativesAndErrata.lean`), and the pole at $(\lambda, \delta) = (-1, 0)$ is excluded in
  `hasSum_bellApostolPoly` (while the removable singularity at $\lambda = -1, \delta > 0$ is
  covered by `hasSum_bellApostolGenFun_neg_one`).
- **Remark 2.1 ($\eta = \delta = \lambda = 1$)**: `bellApostolEulerPoly` uses the literal
  parameters $\eta = \delta = \lambda = 1$ stated in Remark 2.1, whose generating function is
  $\left(\frac{2t}{e^t + 1}\right)^\alpha e^{x_1 t + x_2(e^t - 1)}$ (Bell-based Genocchi
  polynomials), whereas Bell-based Euler polynomials correspond to $\eta = \lambda = 1, \delta = 0$
  (matching Eq. (1.24); both specializations are bridged below).
- **Order $\alpha$ in Section 1 (Eqs. (1.16)–(1.18))**:
  `apostolBernoulliOrderPoly`, `apostolEulerOrderPoly`, and `apostolGenocchiOrderPoly` are typed
  with `alpha : ℕ` to match Eq. (1.21) and the reductions Eqs. (1.23)–(1.25)
  (note also that Eqs. (1.23), (1.24), and (1.25) omit the subscript $n$
  and superscript $(\alpha)$ on $\mathcal{F}$).
-/

public section

open Finset Filter Metric Topology
open scoped Polynomial

namespace Papers.arxiv_2109_10550

/-! ### Apostol-type base series and Bell-based Apostol-type polynomials -/

section Definitions

/-- The Apostol-type base formal power series representing
$\frac{2^\eta X^\delta}{\lambda e^X + 1} \in \mathbb{C}\llbracket X \rrbracket$, using the
removable-singularity expansion $-2^\eta X^{\delta - 1} \frac{X}{e^X - 1}$ when $\lambda = -1$
and $\delta > 0$. -/
noncomputable def apostolBaseSeries (lam eta : ℂ) (delta : ℕ) : PowerSeries ℂ :=
  if lam = -1 ∧ 0 < delta then
    -(PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ (delta - 1) * bernoulliPowerSeries ℂ)
  else
    PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta *
      (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹

/-- Definitional unfolding of `apostolBaseSeries`. -/
theorem apostolBaseSeries_def (lam eta : ℂ) (delta : ℕ) :
    apostolBaseSeries lam eta delta =
      if lam = -1 ∧ 0 < delta then
        -(PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ (delta - 1) * bernoulliPowerSeries ℂ)
      else
        PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta *
          (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹ := by
  unfold apostolBaseSeries
  rfl

/-- Explicit inverse-series formula for `apostolBaseSeries` when $\lambda \neq -1$. -/
theorem apostolBaseSeries_of_ne_neg_one {lam : ℂ} (h : lam ≠ -1) (eta : ℂ) (delta : ℕ) :
    apostolBaseSeries lam eta delta =
      PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta *
        (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹ := by
  rw [apostolBaseSeries_def, ite_eq_right fun h' ↦ h h'.1]

/-- Removable-singularity formula for `apostolBaseSeries` at $\lambda = -1$ when $\delta > 0$. -/
theorem apostolBaseSeries_neg_one_of_pos (eta : ℂ) {delta : ℕ} (hdelta : 0 < delta) :
    apostolBaseSeries (-1) eta delta =
      -(PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ (delta - 1) * bernoulliPowerSeries ℂ) := by
  rw [apostolBaseSeries_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, hdelta⟩ h

/-- Specialization of `apostolBaseSeries` at $\lambda = 0$. -/
@[simp]
theorem apostolBaseSeries_zero_lam (eta : ℂ) (delta : ℕ) :
    apostolBaseSeries 0 eta delta = PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta := by
  rw [apostolBaseSeries_of_ne_neg_one (by norm_num) eta delta]
  simp

/-- Unified fundamental equation $(\lambda e^X + 1)\,F_{\lambda,\eta,\delta}(X) =
2^\eta X^\delta$ whenever $\lambda \neq -1$ or $\delta > 0$. -/
theorem mul_apostolBaseSeries {lam : ℂ} (eta : ℂ) {delta : ℕ} (h : lam ≠ -1 ∨ 0 < delta) :
    (PowerSeries.C lam * PowerSeries.exp ℂ + 1) * apostolBaseSeries lam eta delta =
      PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta := by
  by_cases hlam : lam = -1
  · subst hlam
    have hdelta : 0 < delta := h.resolve_left (not_not.mpr rfl)
    rw [apostolBaseSeries_neg_one_of_pos eta hdelta, map_neg, map_one]
    have hbern := bernoulliPowerSeries_mul_exp_sub_one ℂ
    calc
      (-1 * PowerSeries.exp ℂ + 1) *
          -(PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ (delta - 1) *
            bernoulliPowerSeries ℂ)
          = PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ (delta - 1) *
              (bernoulliPowerSeries ℂ * (PowerSeries.exp ℂ - 1)) := by ring
      _ = PowerSeries.C ((2 : ℂ) ^ eta) * (PowerSeries.X ^ (delta - 1) * PowerSeries.X) := by
            rw [hbern, mul_assoc]
      _ = PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta := by
            rw [← pow_succ, Nat.sub_add_cancel hdelta]
  · rw [apostolBaseSeries_of_ne_neg_one hlam eta delta]
    have hc : PowerSeries.constantCoeff (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ≠ 0 := by
      simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
        map_one, mul_one]
      exact add_eq_zero_iff_eq_neg.not.mpr hlam
    calc
      (PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
          (PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta *
            (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹)
          = PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta *
              ((PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
                (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹) := by ring
      _ = PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta := by
            rw [PowerSeries.mul_inv_cancel _ hc, mul_one]

/-- The formal exponential generating series
$\left(\frac{2^\eta X^\delta}{\lambda e^X + 1}\right)^\alpha \exp(x_1 X + x_2(e^X - 1))$
of the Bell-based Apostol-type polynomials of order $\alpha$. -/
noncomputable def bellApostolSeries (alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    PowerSeries ℂ :=
  apostolBaseSeries lam eta delta ^ alpha * bivariateBellSeries x₁ x₂

/-- Definitional unfolding of `bellApostolSeries`. -/
theorem bellApostolSeries_def (alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolSeries alpha x₁ x₂ lam eta delta =
      apostolBaseSeries lam eta delta ^ alpha * bivariateBellSeries x₁ x₂ := by
  unfold bellApostolSeries
  rfl

/-- The $n$-th Bell-based Apostol-type polynomial
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$ of order
$\alpha$. -/
noncomputable def bellApostolPoly (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n (bellApostolSeries alpha x₁ x₂ lam eta delta)

/-- Definitional unfolding of `bellApostolPoly`. -/
theorem bellApostolPoly_def (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha x₁ x₂ lam eta delta =
      (n.factorial : ℂ) * PowerSeries.coeff n (bellApostolSeries alpha x₁ x₂ lam eta delta) := by
  unfold bellApostolPoly
  rfl

/-- Coefficient of $X^n$ in `bellApostolSeries` in terms of `bellApostolPoly`. -/
@[simp, grind =]
theorem coeff_bellApostolSeries (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    PowerSeries.coeff n (bellApostolSeries alpha x₁ x₂ lam eta delta) =
      (n.factorial : ℂ)⁻¹ * bellApostolPoly n alpha x₁ x₂ lam eta delta := by
  rw [bellApostolPoly_def, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The $n$-th Bell-based Apostol-type number
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(0, 1; \lambda; \eta, \delta)$ of order $\alpha$. -/
noncomputable def bellApostolNum (n alpha : ℕ) (lam eta : ℂ) (delta : ℕ) : ℂ :=
  bellApostolPoly n alpha 0 1 lam eta delta

/-- Definitional unfolding of `bellApostolNum`. -/
theorem bellApostolNum_def (n alpha : ℕ) (lam eta : ℂ) (delta : ℕ) :
    bellApostolNum n alpha lam eta delta = bellApostolPoly n alpha 0 1 lam eta delta := by
  unfold bellApostolNum
  rfl

/-- The $n$-th Lu--Luo generalized Apostol-type polynomial
$\mathcal{F}_n^{(\alpha)}(x_1; \lambda; \eta, \delta)$ of order $\alpha$. -/
noncomputable def luLuoApostolPoly (n alpha : ℕ) (x₁ lam eta : ℂ) (delta : ℕ) : ℂ :=
  bellApostolPoly n alpha x₁ 0 lam eta delta

/-- Definitional unfolding of `luLuoApostolPoly`. -/
theorem luLuoApostolPoly_def (n alpha : ℕ) (x₁ lam eta : ℂ) (delta : ℕ) :
    luLuoApostolPoly n alpha x₁ lam eta delta = bellApostolPoly n alpha x₁ 0 lam eta delta := by
  unfold luLuoApostolPoly
  rfl

/-- The $n$-th Lu--Luo generalized Apostol-type number
$\mathcal{F}_n^{(\alpha)}(\lambda; \eta, \delta)$ of order $\alpha$. -/
noncomputable def luLuoApostolNum (n alpha : ℕ) (lam eta : ℂ) (delta : ℕ) : ℂ :=
  luLuoApostolPoly n alpha 0 lam eta delta

/-- Definitional unfolding of `luLuoApostolNum`. -/
theorem luLuoApostolNum_def (n alpha : ℕ) (lam eta : ℂ) (delta : ℕ) :
    luLuoApostolNum n alpha lam eta delta = luLuoApostolPoly n alpha 0 lam eta delta := by
  unfold luLuoApostolNum
  rfl

end Definitions

/-! ### Explicit polynomial carriers in `ℂ[X]` and `MvPolynomial (Fin 2) ℂ` -/

section PolynomialCarriers

@[simp]
private lemma touchardSeries_zero : touchardSeries 0 = 1 := by
  ext n
  rw [coeff_touchardSeries, touchardPoly_zero_right, PowerSeries.coeff_one]
  split_ifs with h
  · subst h
    simp
  · simp

@[simp]
private lemma bivariateBellSeries_zero_left (x₂ : ℂ) :
    bivariateBellSeries 0 x₂ = touchardSeries x₂ := by
  rw [bivariateBellSeries_def, PowerSeries.rescale_zero, RingHom.comp_apply,
    PowerSeries.constantCoeff_exp, map_one, one_mul]

@[simp]
private lemma bivariateBellSeries_zero_right (x₁ : ℂ) :
    bivariateBellSeries x₁ 0 = PowerSeries.rescale x₁ (PowerSeries.exp ℂ) := by
  rw [bivariateBellSeries_def, touchardSeries_zero, mul_one]

private lemma bellApostolSeries_eq_zero_left_mul_rescale (alpha : ℕ) (x₁ x₂ lam eta : ℂ)
    (delta : ℕ) :
    bellApostolSeries alpha x₁ x₂ lam eta delta =
      bellApostolSeries alpha 0 x₂ lam eta delta * PowerSeries.rescale x₁ (PowerSeries.exp ℂ) := by
  rw [bellApostolSeries_def, bellApostolSeries_def, bivariateBellSeries_def,
    bivariateBellSeries_zero_left]
  ring

/-- Binomial expansion in $x_1$:
${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) =
\sum_{k=0}^n \binom{n}{k}\,
{}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(0, x_2; \lambda; \eta, \delta)\, x_1^{n-k}$. -/
theorem bellApostolPoly_eq_sum_zero_left (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha x₁ x₂ lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta * x₁ ^ (n - k) := by
  rw [bellApostolPoly_def, bellApostolSeries_eq_zero_left_mul_rescale, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (bellApostolSeries alpha 0 x₂ lam eta delta) *
        PowerSeries.coeff j (PowerSeries.rescale x₁ (PowerSeries.exp ℂ))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [coeff_bellApostolSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast,
    Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div, ← hch]
  have hch0 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hch0, hk0, hnk0]

/-- Univariate polynomial in $\mathbb{C}[X]$ representing
$x_1 \mapsto {}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$. -/
noncomputable def bellApostolUnivariatePoly (n alpha : ℕ) (x₂ lam eta : ℂ) (delta : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta) *
      Polynomial.X ^ (n - k)

/-- Definitional unfolding of `bellApostolUnivariatePoly`. -/
theorem bellApostolUnivariatePoly_def (n alpha : ℕ) (x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolUnivariatePoly n alpha x₂ lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℂ) * bellApostolPoly k alpha 0 x₂ lam eta delta) *
          Polynomial.X ^ (n - k) := by
  unfold bellApostolUnivariatePoly
  rfl

/-- Evaluating `bellApostolUnivariatePoly` at $x_1$ recovers `bellApostolPoly`. -/
@[simp]
theorem eval_bellApostolUnivariatePoly (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    (bellApostolUnivariatePoly n alpha x₂ lam eta delta).eval x₁ =
      bellApostolPoly n alpha x₁ x₂ lam eta delta := by
  rw [bellApostolUnivariatePoly_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact (bellApostolPoly_eq_sum_zero_left n alpha x₁ x₂ lam eta delta).symm

/-- Bivariate polynomial in $\mathbb{C}[X_0, X_1]$ representing
$(x_1, x_2) \mapsto {}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$. -/
noncomputable def bellApostolMvPoly (n alpha : ℕ) (lam eta : ℂ) (delta : ℕ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    MvPolynomial.C ((n.choose k : ℂ) * ((n - k).factorial : ℂ) *
      PowerSeries.coeff (n - k) (apostolBaseSeries lam eta delta ^ alpha)) *
      ∑ j ∈ Finset.range (k + 1),
        MvPolynomial.C (k.choose j : ℂ) * MvPolynomial.X 0 ^ (k - j) *
          ∑ m ∈ Finset.range (j + 1),
            MvPolynomial.C (Nat.stirlingSecond j m : ℂ) * MvPolynomial.X 1 ^ m

/-- Definitional unfolding of `bellApostolMvPoly`. -/
theorem bellApostolMvPoly_def (n alpha : ℕ) (lam eta : ℂ) (delta : ℕ) :
    bellApostolMvPoly n alpha lam eta delta =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.C ((n.choose k : ℂ) * ((n - k).factorial : ℂ) *
          PowerSeries.coeff (n - k) (apostolBaseSeries lam eta delta ^ alpha)) *
          ∑ j ∈ Finset.range (k + 1),
            MvPolynomial.C (k.choose j : ℂ) * MvPolynomial.X 0 ^ (k - j) *
              ∑ m ∈ Finset.range (j + 1),
                MvPolynomial.C (Nat.stirlingSecond j m : ℂ) * MvPolynomial.X 1 ^ m := by
  unfold bellApostolMvPoly
  rfl

/-- Evaluating `bellApostolMvPoly` at `![x₁, x₂]` recovers `bellApostolPoly`. -/
@[simp]
theorem eval_bellApostolMvPoly (n alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    MvPolynomial.eval ![x₁, x₂] (bellApostolMvPoly n alpha lam eta delta) =
      bellApostolPoly n alpha x₁ x₂ lam eta delta := by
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
    href, Finset.mul_sum, bellApostolMvPoly_def, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have heval_bell :
      MvPolynomial.eval ![x₁, x₂]
        (∑ j ∈ Finset.range (k + 1),
          MvPolynomial.C (k.choose j : ℂ) * MvPolynomial.X 0 ^ (k - j) *
            ∑ m ∈ Finset.range (j + 1),
              MvPolynomial.C (Nat.stirlingSecond j m : ℂ) * MvPolynomial.X 1 ^ m) =
        bivariateBellPoly k x₁ x₂ := by
    simp [bivariateBellPoly_def, touchardPoly_def, MvPolynomial.eval_mul, MvPolynomial.eval_pow]
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, heval_bell, coeff_bivariateBellSeries, ← hch]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk0]

end PolynomialCarriers

/-! ### Complex-analytic generating functions and exact pole-free disk -/

section GeneratingFunctions

/-- Positivity of $\lVert \log(-\lambda) \rVert$ for $\lambda \in \mathbb{C} \setminus \{0, -1\}$.
-/
theorem norm_log_neg_pos {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ -1) :
    0 < ‖Complex.log (-lam)‖ := by
  rw [norm_pos_iff]
  intro hlog
  have hexp : -lam = 1 := by
    have h := congrArg Complex.exp hlog
    rwa [Complex.exp_log (neg_ne_zero.mpr h0), Complex.exp_zero] at h
  exact h1 (neg_eq_iff_eq_neg.mp hexp)

/-- Pole-free property on the open disk $\lVert w \rVert < \lVert \log(-\lambda) \rVert$:
$\lambda e^w + 1 \neq 0$ for all $\lambda \neq 0, -1$. -/
theorem mul_exp_add_one_ne_zero_of_norm_lt {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    {w : ℂ} (hw : ‖w‖ < ‖Complex.log (-lam)‖) :
    lam * Complex.exp w + 1 ≠ 0 := by
  have hz_pos : 0 < ‖Complex.log (-lam)‖ := norm_log_neg_pos h0 h1
  intro h
  have hexp_neg : Complex.exp (-w) = -lam := by
    have hmul : lam * Complex.exp w = -1 := eq_neg_of_add_eq_zero_left h
    calc
      Complex.exp (-w) = -(-1 * Complex.exp (-w)) := by ring
      _ = -((lam * Complex.exp w) * Complex.exp (-w)) := by rw [hmul]
      _ = -(lam * (Complex.exp w * Complex.exp (-w))) := by ring
      _ = -(lam * 1) := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      _ = -lam := by ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (hexp_neg.trans (Complex.exp_log (neg_ne_zero.mpr h0)).symm)
  set z : ℂ := Complex.log (-lam)
  have hz_gt : -Real.pi < z.im := Complex.neg_pi_lt_log_im (-lam)
  have hz_le : z.im ≤ Real.pi := Complex.log_im_le_pi (-lam)
  have him_sq : z.im ^ 2 ≤ (z.im + (n : ℝ) * (2 * Real.pi)) ^ 2 := by
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have hn_le : (n : ℝ) + 1 ≤ 0 := by
        exact_mod_cast Int.lt_iff_add_one_le.mp hn_neg
      have hm1 : (1 : ℝ) ≤ -(n : ℝ) := by linarith
      have hm_pi : Real.pi ≤ -(n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      have hsub_nonneg : 0 ≤ -(n : ℝ) * Real.pi - z.im := by linarith
      have hm_nonneg : 0 ≤ -(n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      have hprod : 0 ≤ 4 * (-(n : ℝ) * Real.pi) * (-(n : ℝ) * Real.pi - z.im) :=
        mul_nonneg (mul_nonneg (by norm_num) hm_nonneg) hsub_nonneg
      linarith
    · simp
    · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hm_pi : Real.pi ≤ (n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      have hadd_nonneg : 0 ≤ z.im + (n : ℝ) * Real.pi := by linarith
      have hm_nonneg : 0 ≤ (n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      have hprod : 0 ≤ 4 * ((n : ℝ) * Real.pi) * (z.im + (n : ℝ) * Real.pi) :=
        mul_nonneg (mul_nonneg (by norm_num) hm_nonneg) hadd_nonneg
      linarith
  have hre_eq : (z + (n : ℂ) * (2 * Real.pi * Complex.I)).re = z.re := by simp
  have him_eq : (z + (n : ℂ) * (2 * Real.pi * Complex.I)).im =
      z.im + (n : ℝ) * (2 * Real.pi) := by simp
  have hnorm_sq : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    calc
      ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
      _ = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply, sq, sq]
      _ ≤ (z + (n : ℂ) * (2 * Real.pi * Complex.I)).re ^ 2 +
            (z + (n : ℂ) * (2 * Real.pi * Complex.I)).im ^ 2 := by
            rw [hre_eq, him_eq]
            linarith
      _ = Complex.normSq (z + (n : ℂ) * (2 * Real.pi * Complex.I)) := by
            rw [Complex.normSq_apply, sq, sq]
      _ = ‖z + (n : ℂ) * (2 * Real.pi * Complex.I)‖ ^ 2 :=
            Complex.normSq_eq_norm_sq _
      _ = ‖-w‖ ^ 2 := by rw [← hn]
      _ = ‖w‖ ^ 2 := by rw [norm_neg]
  have hlt_sq : ‖w‖ ^ 2 < ‖z‖ ^ 2 :=
    sq_lt_sq' (lt_of_lt_of_le (neg_lt_zero.mpr hz_pos) (norm_nonneg w)) hw
  exact not_lt_of_ge hnorm_sq hlt_sq

/-- General disk convergence of the exponential generating series of `bellApostolPoly`: on any
open disk $B(0, R)$ where $\lambda e^w + 1$ has no zeros, the series converges to
$\left(\frac{2^\eta t^\delta}{\lambda e^t + 1}\right)^\alpha
\exp(x_1 t + x_2(e^t - 1))$. -/
theorem hasSum_bellApostolPoly_of_ball (alpha : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ)
    {R : ℝ} (hR : 0 < R) (hne : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w + 1 ≠ 0)
    {t : ℂ} (ht : ‖t‖ < R) :
    HasSum
      (fun n : ℕ ↦ bellApostolPoly n alpha x₁ x₂ lam eta delta * t ^ n / (n.factorial : ℂ))
      (((2 : ℂ) ^ eta * t ^ delta / (lam * Complex.exp t + 1)) ^ alpha *
        Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) := by
  have h0_ne : lam * Complex.exp 0 + 1 ≠ 0 := hne 0 (by simpa using hR)
  have hlam : lam ≠ -1 := fun h ↦ by
    rw [h, Complex.exp_zero] at h0_ne
    exact h0_ne (by ring)
  let g : ℂ → ℂ := fun w ↦ (2 : ℂ) ^ eta * w ^ delta / (lam * Complex.exp w + 1)
  let f : ℂ → ℂ := fun w ↦ g w ^ alpha * Complex.exp (x₁ * w + x₂ * (Complex.exp w - 1))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    intro w hw
    have hw' : ‖w‖ < R := mem_ball_zero_iff.mp hw
    have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ eta * z ^ delta) w := by fun_prop
    have hden : DifferentiableAt ℂ (fun z : ℂ ↦ lam * Complex.exp z + 1) w := by fun_prop
    exact (hnum.div hden (hne w hw')).differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) := by
    intro w hw
    have hexp_all : Differentiable ℂ
        (fun z : ℂ ↦ Complex.exp (x₁ * z + x₂ * (Complex.exp z - 1))) := by fun_prop
    exact ((hg_diff w hw).pow alpha).mul hexp_all.differentiableAt.differentiableWithinAt
  have hg_an : AnalyticAt ℂ g 0 := hg_diff.analyticAt (Metric.ball_mem_nhds 0 hR)
  have hg_egf : formalEGF g = apostolBaseSeries lam eta delta := by
    let d : ℂ → ℂ := fun w ↦ lam * Complex.exp w + 1
    have hd_an : AnalyticAt ℂ d 0 := (by fun_prop : Differentiable ℂ d).analyticAt 0
    have hd_egf : formalEGF d = PowerSeries.C lam * PowerSeries.exp ℂ + 1 := by
      rw [formalEGF_fun_add (by fun_prop) (by fun_prop), formalEGF_const_mul, formalEGF_exp,
        formalEGF_const, map_one]
    have hmul_ev : (fun w ↦ d w * g w) =ᶠ[𝓝 0] (fun w ↦ (2 : ℂ) ^ eta * w ^ delta) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR) fun w hw ↦ ?_
      exact mul_div_cancel₀ _ (hne w (mem_ball_zero_iff.mp hw))
    have hmul_egf : (PowerSeries.C lam * PowerSeries.exp ℂ + 1) * formalEGF g =
        PowerSeries.C ((2 : ℂ) ^ eta) * PowerSeries.X ^ delta := by
      rw [← hd_egf, ← formalEGF_fun_mul hd_an hg_an, formalEGF_congr hmul_ev,
        formalEGF_const_mul, formalEGF_X_pow]
    have hne_ps : (PowerSeries.C lam * PowerSeries.exp ℂ + 1 : PowerSeries ℂ) ≠ 0 := by
      intro h
      have hc := congrArg PowerSeries.constantCoeff h
      simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
        map_one, mul_one, map_zero] at hc
      rw [Complex.exp_zero, mul_one] at h0_ne
      exact h0_ne hc
    exact mul_left_cancel₀ hne_ps (hmul_egf.trans (mul_apostolBaseSeries eta (Or.inl hlam)).symm)
  have hf_egf : formalEGF f = bellApostolSeries alpha x₁ x₂ lam eta delta := by
    have hexp_an : AnalyticAt ℂ
        (fun z : ℂ ↦ Complex.exp (x₁ * z + x₂ * (Complex.exp z - 1))) 0 :=
      (by fun_prop : Differentiable ℂ
        (fun z : ℂ ↦ Complex.exp (x₁ * z + x₂ * (Complex.exp z - 1)))).analyticAt 0
    have hg_pow_an : AnalyticAt ℂ (fun z : ℂ ↦ g z ^ alpha) 0 := hg_an.pow alpha
    rw [formalEGF_fun_mul hg_pow_an hexp_an, formalEGF_fun_pow hg_an alpha, hg_egf,
      formalEGF_bivariateBell_exp_add, bellApostolSeries_def]
  refine (hasSum_of_differentiableOn_ball hf_diff hf_egf ht).congr_fun fun n ↦ ?_
  rw [bellApostolPoly_def]

/-- Complex-analytic generating function for `bellApostolPoly` on the exact pole-free disk
$\lVert t \rVert < \lVert \log(-\lambda) \rVert$ when $\lambda \in \mathbb{C} \setminus \{0, -1\}$.
-/
theorem hasSum_bellApostolPoly (alpha : ℕ) (x₁ x₂ : ℂ) {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    (eta : ℂ) (delta : ℕ) {t : ℂ} (ht : ‖t‖ < ‖Complex.log (-lam)‖) :
    HasSum
      (fun n : ℕ ↦ bellApostolPoly n alpha x₁ x₂ lam eta delta * t ^ n / (n.factorial : ℂ))
      (((2 : ℂ) ^ eta * t ^ delta / (lam * Complex.exp t + 1)) ^ alpha *
        Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) :=
  hasSum_bellApostolPoly_of_ball alpha x₁ x₂ lam eta delta (norm_log_neg_pos h0 h1)
    (fun _ hw ↦ mul_exp_add_one_ne_zero_of_norm_lt h0 h1 hw) ht

/-- Entire generating function for `bellApostolPoly` when $\lambda = 0$. -/
theorem hasSum_bellApostolPoly_zero_lam (alpha : ℕ) (x₁ x₂ eta : ℂ) (delta : ℕ) (t : ℂ) :
    HasSum
      (fun n : ℕ ↦ bellApostolPoly n alpha x₁ x₂ 0 eta delta * t ^ n / (n.factorial : ℂ))
      (((2 : ℂ) ^ eta * t ^ delta) ^ alpha *
        Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) := by
  have h := hasSum_bellApostolPoly_of_ball alpha x₁ x₂ 0 eta delta
    (R := ‖t‖ + 1) (by positivity) (fun w _ ↦ by norm_num) (lt_add_one ‖t‖)
  simpa using h

/-- Removable-singularity generating function for `bellApostolPoly` at $\lambda = -1$ and
$\delta > 0$ on the open disk $\lVert t \rVert < 2\pi$. -/
theorem hasSum_bellApostolGenFun_neg_one (alpha : ℕ) (x₁ x₂ eta : ℂ) {delta : ℕ}
    (hdelta : 0 < delta) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ bellApostolPoly n alpha x₁ x₂ (-1) eta delta * t ^ n / (n.factorial : ℂ))
      ((if t = 0 then (if delta = 1 then -((2 : ℂ) ^ eta) else 0)
        else (2 : ℂ) ^ eta * t ^ delta / ((-1 : ℂ) * Complex.exp t + 1)) ^ alpha *
        Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) := by
  let q : ℂ → ℂ := fun w ↦ (dslope Complex.exp 0 w)⁻¹
  have hdslope_ne : ∀ w ∈ Metric.ball (0 : ℂ) (2 * Real.pi), dslope Complex.exp 0 w ≠ 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp
    · rw [dslope_of_ne _ hw0, slope, vsub_eq_sub, sub_zero, smul_eq_mul, ← div_eq_inv_mul,
        Complex.exp_zero, div_ne_zero_iff]
      refine ⟨sub_ne_zero.mpr ?_, hw0⟩
      intro hexp
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
      have hn0 : n ≠ 0 := by
        rintro rfl
        rw [Int.cast_zero, zero_mul] at hn
        exact hw0 hn
      have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hw_norm : 2 * Real.pi ≤ ‖w‖ := by
        calc
          2 * Real.pi = 1 * (2 * Real.pi) := by ring
          _ ≤ |(n : ℝ)| * (2 * Real.pi) := by nlinarith [Real.pi_pos]
          _ = ‖w‖ := by
                rw [hn]
                simp
      exact not_lt_of_ge hw_norm (mem_ball_zero_iff.mp hw)
  have hds_diff : DifferentiableOn ℂ (dslope Complex.exp 0) (Metric.ball 0 (2 * Real.pi)) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 Real.two_pi_pos)).mpr
      Complex.differentiable_exp.differentiableOn
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 (2 * Real.pi)) :=
    hds_diff.inv hdslope_ne
  have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (Metric.ball_mem_nhds 0 Real.two_pi_pos)
  have hq_egf : formalEGF q = bernoulliPowerSeries ℂ := by
    have hmul_ev : (fun w ↦ (Complex.exp w - 1) * q w) =ᶠ[𝓝 0] (fun w : ℂ ↦ w) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 Real.two_pi_pos) fun w hw ↦ ?_
      have hne0 := hdslope_ne w hw
      have hsub : Complex.exp w - 1 = w * dslope Complex.exp 0 w := by
        by_cases hw0 : w = 0
        · subst hw0
          simp
        · rw [dslope_of_ne _ hw0, slope, vsub_eq_sub, sub_zero, smul_eq_mul, ← div_eq_inv_mul,
            Complex.exp_zero, mul_div_cancel₀ _ hw0]
      dsimp [q]
      rw [hsub, mul_assoc, mul_inv_cancel₀ hne0, mul_one]
    have hmul_egf : (PowerSeries.exp ℂ - 1) * formalEGF q = PowerSeries.X := by
      have hsub_egf : formalEGF (fun w : ℂ ↦ Complex.exp w - 1) = PowerSeries.exp ℂ - 1 := by
        rw [formalEGF_fun_sub (by fun_prop) (by fun_prop), formalEGF_exp, formalEGF_const, map_one]
      rw [← hsub_egf, ← formalEGF_fun_mul (by fun_prop) hq_an, formalEGF_congr hmul_ev,
        formalEGF_id]
    have hexp_sub_ne : (PowerSeries.exp ℂ - 1 : PowerSeries ℂ) ≠ 0 := by
      intro h
      have hc := congrArg (PowerSeries.coeff 1) h
      simp at hc
    have hbern : (PowerSeries.exp ℂ - 1) * bernoulliPowerSeries ℂ = PowerSeries.X := by
      rw [mul_comm, bernoulliPowerSeries_mul_exp_sub_one ℂ]
    exact mul_left_cancel₀ hexp_sub_ne (hmul_egf.trans hbern.symm)
  let g : ℂ → ℂ := fun w ↦ -((2 : ℂ) ^ eta * w ^ (delta - 1) * q w)
  have hg_eq : ∀ w : ℂ,
      g w = if w = 0 then (if delta = 1 then -((2 : ℂ) ^ eta) else 0)
        else (2 : ℂ) ^ eta * w ^ delta / ((-1 : ℂ) * Complex.exp w + 1) := by
    intro w
    by_cases hw0 : w = 0
    · subst hw0
      have hq0 : q 0 = 1 := by simp [q]
      dsimp [g]
      split_ifs with h0 hd1
      · subst hd1
        simp [hq0]
      · have hd_ne : delta - 1 ≠ 0 := by omega
        rw [hq0, mul_one, zero_pow hd_ne, mul_zero, neg_zero]
      · exact absurd rfl h0
    · have hqw : q w = w / (Complex.exp w - 1) := by
        simp [q, dslope_of_ne _ hw0, slope, ← div_eq_inv_mul]
      dsimp [g]
      rw [ite_eq_right hw0, hqw]
      have hpow : w ^ (delta - 1) * w = w ^ delta := by
        rw [← pow_succ, Nat.sub_add_cancel hdelta]
      calc
        -((2 : ℂ) ^ eta * w ^ (delta - 1) * (w / (Complex.exp w - 1)))
            = -((2 : ℂ) ^ eta * (w ^ (delta - 1) * w) / (Complex.exp w - 1)) := by ring
        _ = (2 : ℂ) ^ eta * w ^ delta / -(Complex.exp w - 1) := by rw [hpow, div_neg]
        _ = (2 : ℂ) ^ eta * w ^ delta / ((-1 : ℂ) * Complex.exp w + 1) := by
              congr 1
              ring
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * Real.pi)) := by
    intro w hw
    have hpre : DifferentiableWithinAt ℂ
        (fun z : ℂ ↦ (2 : ℂ) ^ eta * z ^ (delta - 1)) (Metric.ball 0 (2 * Real.pi)) w :=
      (by fun_prop : Differentiable ℂ
        (fun z : ℂ ↦ (2 : ℂ) ^ eta * z ^ (delta - 1))).differentiableAt.differentiableWithinAt
    exact (hpre.mul (hq_diff w hw)).neg
  have hg_an : AnalyticAt ℂ g 0 := hg_diff.analyticAt (Metric.ball_mem_nhds 0 Real.two_pi_pos)
  have hg_egf : formalEGF g = apostolBaseSeries (-1) eta delta := by
    have hg_fn : g = fun z : ℂ ↦ -((2 : ℂ) ^ eta * (z ^ (delta - 1) * q z)) := by
      ext z
      dsimp [g]
      ring
    rw [hg_fn, formalEGF_fun_neg, formalEGF_const_mul,
      formalEGF_fun_mul (by fun_prop) hq_an, formalEGF_X_pow, hq_egf, ← mul_assoc,
      apostolBaseSeries_neg_one_of_pos eta hdelta]
  let f : ℂ → ℂ := fun w ↦ g w ^ alpha * Complex.exp (x₁ * w + x₂ * (Complex.exp w - 1))
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (2 * Real.pi)) := by
    intro w hw
    have hexp_all : Differentiable ℂ
        (fun z : ℂ ↦ Complex.exp (x₁ * z + x₂ * (Complex.exp z - 1))) := by fun_prop
    exact ((hg_diff w hw).pow alpha).mul hexp_all.differentiableAt.differentiableWithinAt
  have hf_egf : formalEGF f = bellApostolSeries alpha x₁ x₂ (-1) eta delta := by
    have hexp_an : AnalyticAt ℂ
        (fun z : ℂ ↦ Complex.exp (x₁ * z + x₂ * (Complex.exp z - 1))) 0 :=
      (by fun_prop : Differentiable ℂ
        (fun z : ℂ ↦ Complex.exp (x₁ * z + x₂ * (Complex.exp z - 1)))).analyticAt 0
    have hg_pow_an : AnalyticAt ℂ (fun z : ℂ ↦ g z ^ alpha) 0 := hg_an.pow alpha
    rw [formalEGF_fun_mul hg_pow_an hexp_an, formalEGF_fun_pow hg_an alpha, hg_egf,
      formalEGF_bivariateBell_exp_add, bellApostolSeries_def]
  have hsum := hasSum_of_differentiableOn_ball hf_diff hf_egf ht
  rw [← hg_eq t]
  refine hsum.congr_fun fun n ↦ ?_
  rw [bellApostolPoly_def]

/-- Punctured-disk generating function for `bellApostolPoly` at $\lambda = -1$ and
$\delta > 0$ on $0 < \lVert t \rVert < 2\pi$. -/
theorem hasSum_bellApostolPoly_neg_one (alpha : ℕ) (x₁ x₂ eta : ℂ) {delta : ℕ}
    (hdelta : 0 < delta) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ bellApostolPoly n alpha x₁ x₂ (-1) eta delta * t ^ n / (n.factorial : ℂ))
      (((2 : ℂ) ^ eta * t ^ delta / ((-1 : ℂ) * Complex.exp t + 1)) ^ alpha *
        Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) := by
  have h := hasSum_bellApostolGenFun_neg_one alpha x₁ x₂ eta hdelta ht
  rwa [ite_eq_right ht0] at h

/-- Complex-analytic generating function for the Lu--Luo generalized Apostol-type polynomials
`luLuoApostolPoly` on $\lVert t \rVert < \lVert \log(-\lambda) \rVert$. -/
theorem hasSum_luLuoApostolPoly (alpha : ℕ) (x₁ : ℂ) {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    (eta : ℂ) (delta : ℕ) {t : ℂ} (ht : ‖t‖ < ‖Complex.log (-lam)‖) :
    HasSum
      (fun n : ℕ ↦ luLuoApostolPoly n alpha x₁ lam eta delta * t ^ n / (n.factorial : ℂ))
      (((2 : ℂ) ^ eta * t ^ delta / (lam * Complex.exp t + 1)) ^ alpha * Complex.exp (x₁ * t)) := by
  simpa [luLuoApostolPoly_def] using hasSum_bellApostolPoly alpha x₁ 0 h0 h1 eta delta ht

/-- Complex-analytic generating function for the Bell-based Apostol-type numbers
`bellApostolNum` on $\lVert t \rVert < \lVert \log(-\lambda) \rVert$. -/
theorem hasSum_bellApostolNum (alpha : ℕ) {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    (eta : ℂ) (delta : ℕ) {t : ℂ} (ht : ‖t‖ < ‖Complex.log (-lam)‖) :
    HasSum
      (fun n : ℕ ↦ bellApostolNum n alpha lam eta delta * t ^ n / (n.factorial : ℂ))
      (((2 : ℂ) ^ eta * t ^ delta / (lam * Complex.exp t + 1)) ^ alpha *
        Complex.exp (Complex.exp t - 1)) := by
  simpa [bellApostolNum_def] using hasSum_bellApostolPoly alpha 0 1 h0 h1 eta delta ht

end GeneratingFunctions

/-! ### Specializations, remarks, and classical Apostol-type families -/

section Specializations

/-- Order-zero reduction: at $\alpha = 0$, the Bell-based Apostol-type polynomials reduce to
the bivariate Bell polynomials $\mathfrak{B}_n(x_1, x_2)$. -/
@[simp]
theorem bellApostolPoly_zero_order (n : ℕ) (x₁ x₂ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n 0 x₁ x₂ lam eta delta = bivariateBellPoly n x₁ x₂ := by
  rw [bellApostolPoly_def, bellApostolSeries_def, pow_zero, one_mul, coeff_bivariateBellSeries,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Right-zero reduction: at $x_2 = 0$, the Bell-based Apostol-type polynomials reduce to
the Lu--Luo generalized Apostol-type polynomials. -/
theorem bellApostolPoly_zero_right (n alpha : ℕ) (x₁ lam eta : ℂ) (delta : ℕ) :
    bellApostolPoly n alpha x₁ 0 lam eta delta = luLuoApostolPoly n alpha x₁ lam eta delta := by
  rw [luLuoApostolPoly_def]

/-- Specialization at $\eta = \delta = \lambda = 1$ from Remark 2.1 of the source paper.
The paper labels this specialization "Bell-based Euler polynomials of order $\alpha$";
mathematically, $\eta = \delta = \lambda = 1$ gives the generating factor
$\left(\frac{2t}{e^t + 1}\right)^\alpha$ (Bell-based Genocchi polynomials), whereas Bell-based
Euler polynomials correspond to $\eta = \lambda = 1, \delta = 0$. -/
noncomputable def bellApostolEulerPoly (n alpha : ℕ) (x₁ x₂ : ℂ) : ℂ :=
  bellApostolPoly n alpha x₁ x₂ 1 1 1

/-- Definitional unfolding of `bellApostolEulerPoly`. -/
theorem bellApostolEulerPoly_def (n alpha : ℕ) (x₁ x₂ : ℂ) :
    bellApostolEulerPoly n alpha x₁ x₂ = bellApostolPoly n alpha x₁ x₂ 1 1 1 := by
  unfold bellApostolEulerPoly
  rfl

/-- Order-zero reduction of `bellApostolEulerPoly` to `bivariateBellPoly`. -/
@[simp]
theorem bellApostolEulerPoly_zero_order (n : ℕ) (x₁ x₂ : ℂ) :
    bellApostolEulerPoly n 0 x₁ x₂ = bivariateBellPoly n x₁ x₂ := by
  rw [bellApostolEulerPoly_def, bellApostolPoly_zero_order]

/-- Complex-analytic generating function for `bellApostolEulerPoly` ($\eta = \delta = \lambda = 1$)
on $\lVert t \rVert < \pi$. -/
theorem hasSum_bellApostolEulerPoly (alpha : ℕ) (x₁ x₂ : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum
      (fun n : ℕ ↦ bellApostolEulerPoly n alpha x₁ x₂ * t ^ n / (n.factorial : ℂ))
      ((2 * t / (Complex.exp t + 1)) ^ alpha *
        Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) := by
  have hnorm : ‖Complex.log (-(1 : ℂ))‖ = Real.pi := by
    rw [Complex.log_neg_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  have ht' : ‖t‖ < ‖Complex.log (-(1 : ℂ))‖ := hnorm.symm ▸ ht
  simpa [bellApostolEulerPoly_def] using
    hasSum_bellApostolPoly alpha x₁ x₂ (lam := 1) one_ne_zero (by norm_num) 1 1 ht'

/-- Base formal power series $\frac{X}{\lambda e^X - 1}$ for the generalized Apostol--Bernoulli
polynomials, using `bernoulliPowerSeries ℂ` at $\lambda = 1$. -/
noncomputable def apostolBernoulliBaseSeries (lam : ℂ) : PowerSeries ℂ :=
  if lam = 1 then bernoulliPowerSeries ℂ
  else PowerSeries.X * (PowerSeries.C lam * PowerSeries.exp ℂ - 1)⁻¹

/-- Definitional unfolding of `apostolBernoulliBaseSeries`. -/
theorem apostolBernoulliBaseSeries_def (lam : ℂ) :
    apostolBernoulliBaseSeries lam =
      if lam = 1 then bernoulliPowerSeries ℂ
      else PowerSeries.X * (PowerSeries.C lam * PowerSeries.exp ℂ - 1)⁻¹ := by
  unfold apostolBernoulliBaseSeries
  rfl

/-- The generalized Apostol--Bernoulli polynomials $\mathsf{B}_n^{(\alpha)}(x_1; \lambda)$ of
order $\alpha$, defined via $\left(\frac{t}{\lambda e^t - 1}\right)^\alpha e^{x_1 t}$. -/
noncomputable def apostolBernoulliOrderPoly (n alpha : ℕ) (x₁ lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (apostolBernoulliBaseSeries lam ^ alpha * PowerSeries.rescale x₁ (PowerSeries.exp ℂ))

/-- Definitional unfolding of `apostolBernoulliOrderPoly`. -/
theorem apostolBernoulliOrderPoly_def (n alpha : ℕ) (x₁ lam : ℂ) :
    apostolBernoulliOrderPoly n alpha x₁ lam =
      (n.factorial : ℂ) * PowerSeries.coeff n
        (apostolBernoulliBaseSeries lam ^ alpha * PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) := by
  unfold apostolBernoulliOrderPoly
  rfl

/-- The generalized Apostol--Euler polynomials $\mathsf{E}_n^{(\alpha)}(x_1; \lambda)$ of order
$\alpha$, defined via $\left(\frac{2}{\lambda e^t + 1}\right)^\alpha e^{x_1 t}$. -/
noncomputable def apostolEulerOrderPoly (n alpha : ℕ) (x₁ lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    ((PowerSeries.C (2 : ℂ) * (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹) ^ alpha *
      PowerSeries.rescale x₁ (PowerSeries.exp ℂ))

/-- Definitional unfolding of `apostolEulerOrderPoly`. -/
theorem apostolEulerOrderPoly_def (n alpha : ℕ) (x₁ lam : ℂ) :
    apostolEulerOrderPoly n alpha x₁ lam =
      (n.factorial : ℂ) * PowerSeries.coeff n
        ((PowerSeries.C (2 : ℂ) * (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹) ^ alpha *
          PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) := by
  unfold apostolEulerOrderPoly
  rfl

/-- Base formal power series $\frac{2X}{\lambda e^X + 1}$ for the generalized Apostol--Genocchi
polynomials, using $-2 B(X)$ at $\lambda = -1$. -/
noncomputable def apostolGenocchiBaseSeries (lam : ℂ) : PowerSeries ℂ :=
  if lam = -1 then -(PowerSeries.C (2 : ℂ) * bernoulliPowerSeries ℂ)
  else PowerSeries.C (2 : ℂ) * PowerSeries.X * (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹

/-- Definitional unfolding of `apostolGenocchiBaseSeries`. -/
theorem apostolGenocchiBaseSeries_def (lam : ℂ) :
    apostolGenocchiBaseSeries lam =
      if lam = -1 then -(PowerSeries.C (2 : ℂ) * bernoulliPowerSeries ℂ)
      else PowerSeries.C (2 : ℂ) * PowerSeries.X *
        (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹ := by
  unfold apostolGenocchiBaseSeries
  rfl

/-- The generalized Apostol--Genocchi polynomials $\mathsf{G}_n^{(\alpha)}(x_1; \lambda)$ of
order $\alpha$, defined via $\left(\frac{2t}{\lambda e^t + 1}\right)^\alpha e^{x_1 t}$. -/
noncomputable def apostolGenocchiOrderPoly (n alpha : ℕ) (x₁ lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (apostolGenocchiBaseSeries lam ^ alpha * PowerSeries.rescale x₁ (PowerSeries.exp ℂ))

/-- Definitional unfolding of `apostolGenocchiOrderPoly`. -/
theorem apostolGenocchiOrderPoly_def (n alpha : ℕ) (x₁ lam : ℂ) :
    apostolGenocchiOrderPoly n alpha x₁ lam =
      (n.factorial : ℂ) * PowerSeries.coeff n
        (apostolGenocchiBaseSeries lam ^ alpha * PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) := by
  unfold apostolGenocchiOrderPoly
  rfl

private lemma apostolBernoulliBaseSeries_eq_neg_apostolBaseSeries (lam : ℂ) :
    apostolBernoulliBaseSeries lam = -apostolBaseSeries (-lam) 0 1 := by
  by_cases hlam : lam = 1
  · subst hlam
    rw [apostolBernoulliBaseSeries_def]
    split_ifs with h
    · rw [apostolBaseSeries_neg_one_of_pos 0 zero_lt_one]
      simp
    · exact absurd rfl h
  · have hnlam : -lam ≠ -1 := fun h ↦ hlam (neg_inj.mp h)
    rw [apostolBernoulliBaseSeries_def, ite_eq_right hlam,
      apostolBaseSeries_of_ne_neg_one hnlam 0 1, Complex.cpow_zero, map_one, one_mul, pow_one]
    have hc1 : PowerSeries.constantCoeff (PowerSeries.C lam * PowerSeries.exp ℂ - 1) ≠ 0 := by
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
        map_one, mul_one]
      exact sub_ne_zero.mpr hlam
    have hinv : (PowerSeries.C (-lam) * PowerSeries.exp ℂ + 1)⁻¹ =
        -(PowerSeries.C lam * PowerSeries.exp ℂ - 1)⁻¹ := by
      have hne : (PowerSeries.C (-lam) * PowerSeries.exp ℂ + 1 : PowerSeries ℂ) ≠ 0 := by
        intro h
        have hc := congrArg PowerSeries.constantCoeff h
        simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
          map_one, mul_one, map_zero] at hc
        exact hnlam (add_eq_zero_iff_eq_neg.mp hc)
      apply mul_left_cancel₀ hne
      have hc2 : PowerSeries.constantCoeff (PowerSeries.C (-lam) * PowerSeries.exp ℂ + 1) ≠ 0 := by
        simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
          map_one, mul_one]
        exact add_eq_zero_iff_eq_neg.not.mpr hnlam
      rw [PowerSeries.mul_inv_cancel _ hc2]
      have hneg : PowerSeries.C (-lam) * PowerSeries.exp ℂ + 1 =
          -(PowerSeries.C lam * PowerSeries.exp ℂ - 1) := by
        rw [map_neg]
        ring
      rw [hneg, neg_mul_neg, PowerSeries.mul_inv_cancel _ hc1]
    rw [hinv]
    ring

/-- Reduction of the generalized Apostol--Bernoulli polynomials to the Lu--Luo generalized
Apostol-type polynomials:
$\mathsf{B}_n^{(\alpha)}(x_1; \lambda) = (-1)^\alpha \mathcal{F}_n^{(\alpha)}(x_1; -\lambda; 0, 1)$.
-/
theorem apostolBernoulliOrderPoly_eq_luLuo (n alpha : ℕ) (x₁ lam : ℂ) :
    apostolBernoulliOrderPoly n alpha x₁ lam =
      (-1 : ℂ) ^ alpha * luLuoApostolPoly n alpha x₁ (-lam) 0 1 := by
  have hneg1 : (-1 : PowerSeries ℂ) ^ alpha = PowerSeries.C ((-1 : ℂ) ^ alpha) := by
    rw [map_pow, map_neg, map_one]
  rw [apostolBernoulliOrderPoly_def, luLuoApostolPoly_def, bellApostolPoly_def,
    bellApostolSeries_def, bivariateBellSeries_zero_right,
    apostolBernoulliBaseSeries_eq_neg_apostolBaseSeries, neg_eq_neg_one_mul, mul_pow,
    hneg1, mul_assoc, PowerSeries.coeff_C_mul]
  ring

/-- Reduction of the generalized Apostol--Euler polynomials to the Lu--Luo generalized
Apostol-type polynomials:
$\mathsf{E}_n^{(\alpha)}(x_1; \lambda) = \mathcal{F}_n^{(\alpha)}(x_1; \lambda; 1, 0)$. -/
theorem apostolEulerOrderPoly_eq_luLuo (n alpha : ℕ) (x₁ lam : ℂ) :
    apostolEulerOrderPoly n alpha x₁ lam = luLuoApostolPoly n alpha x₁ lam 1 0 := by
  rw [apostolEulerOrderPoly_def, luLuoApostolPoly_def, bellApostolPoly_def,
    bellApostolSeries_def, apostolBaseSeries_def, ite_eq_right (fun h ↦ (lt_irrefl 0) h.2),
    bivariateBellSeries_zero_right]
  simp

/-- Reduction of the generalized Apostol--Genocchi polynomials to the Lu--Luo generalized
Apostol-type polynomials:
$\mathsf{G}_n^{(\alpha)}(x_1; \lambda) = \mathcal{F}_n^{(\alpha)}(x_1; \lambda; 1, 1)$. -/
theorem apostolGenocchiOrderPoly_eq_luLuo (n alpha : ℕ) (x₁ lam : ℂ) :
    apostolGenocchiOrderPoly n alpha x₁ lam = luLuoApostolPoly n alpha x₁ lam 1 1 := by
  have hbase : apostolGenocchiBaseSeries lam = apostolBaseSeries lam 1 1 := by
    by_cases hlam : lam = -1
    · subst hlam
      rw [apostolGenocchiBaseSeries_def]
      split_ifs with h
      · rw [apostolBaseSeries_neg_one_of_pos 1 zero_lt_one]
        simp
      · exact absurd rfl h
    · rw [apostolGenocchiBaseSeries_def, ite_eq_right hlam,
        apostolBaseSeries_of_ne_neg_one hlam 1 1]
      simp
  rw [apostolGenocchiOrderPoly_def, luLuoApostolPoly_def, bellApostolPoly_def,
    bellApostolSeries_def, hbase, bivariateBellSeries_zero_right]

/-- Classical specialization of `apostolBernoulliOrderPoly` at $\alpha = 1$ and $\lambda = 1$ to
Mathlib's `Polynomial.bernoulli`. -/
theorem apostolBernoulliOrderPoly_one_one (n : ℕ) (x₁ : ℂ) :
    apostolBernoulliOrderPoly n 1 x₁ 1 = Polynomial.aeval x₁ (Polynomial.bernoulli n) := by
  have hbase : apostolBernoulliBaseSeries 1 = bernoulliPowerSeries ℂ := by
    rw [apostolBernoulliBaseSeries_def]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hmul :
      (bernoulliPowerSeries ℂ * PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) *
          (PowerSeries.exp ℂ - 1) =
        (PowerSeries.mk fun k : ℕ ↦
            Polynomial.aeval x₁ ((1 / (k.factorial : ℚ)) • Polynomial.bernoulli k)) *
          (PowerSeries.exp ℂ - 1) := by
    calc
      (bernoulliPowerSeries ℂ * PowerSeries.rescale x₁ (PowerSeries.exp ℂ)) *
          (PowerSeries.exp ℂ - 1)
          = (bernoulliPowerSeries ℂ * (PowerSeries.exp ℂ - 1)) *
              PowerSeries.rescale x₁ (PowerSeries.exp ℂ) := by ring
      _ = PowerSeries.X * PowerSeries.rescale x₁ (PowerSeries.exp ℂ) := by
            rw [bernoulliPowerSeries_mul_exp_sub_one ℂ]
      _ = (PowerSeries.mk fun k : ℕ ↦
              Polynomial.aeval x₁ ((1 / (k.factorial : ℚ)) • Polynomial.bernoulli k)) *
            (PowerSeries.exp ℂ - 1) := by
            simpa using (Polynomial.bernoulli_generating_function (A := ℂ) x₁).symm
  have hexp_sub_ne : (PowerSeries.exp ℂ - 1 : PowerSeries ℂ) ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff 1) h
    simp at hc
  have hser :
      bernoulliPowerSeries ℂ * PowerSeries.rescale x₁ (PowerSeries.exp ℂ) =
        PowerSeries.mk fun k : ℕ ↦
          Polynomial.aeval x₁ ((1 / (k.factorial : ℚ)) • Polynomial.bernoulli k) :=
    mul_right_cancel₀ hexp_sub_ne hmul
  rw [apostolBernoulliOrderPoly_def, hbase, pow_one, hser, PowerSeries.coeff_mk,
    map_smul, Algebra.smul_def, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Classical specialization of `apostolGenocchiOrderPoly` at $\alpha = 1$ and $\lambda = 1$ to
`Polynomial.genocchi`. -/
theorem apostolGenocchiOrderPoly_one_one (n : ℕ) (x₁ : ℂ) :
    apostolGenocchiOrderPoly n 1 x₁ 1 = Polynomial.aeval x₁ (Polynomial.genocchi n) := by
  have hbase : apostolGenocchiBaseSeries 1 = PowerSeries.genocchi ℂ := by
    have h1 : (1 : ℂ) ≠ -1 := by norm_num
    rw [apostolGenocchiBaseSeries_def, ite_eq_right h1, map_one, one_mul]
    have hne : (PowerSeries.exp ℂ + 1 : PowerSeries ℂ) ≠ 0 := by
      intro h
      have hc := congrArg PowerSeries.constantCoeff h
      simp at hc
    apply mul_left_cancel₀ hne
    rw [PowerSeries.exp_add_one_mul_genocchi ℂ]
    have hc : PowerSeries.constantCoeff (PowerSeries.exp ℂ + 1) ≠ 0 := by simp
    calc
      (PowerSeries.exp ℂ + 1) *
          (PowerSeries.C (2 : ℂ) * PowerSeries.X * (PowerSeries.exp ℂ + 1)⁻¹)
          = (PowerSeries.C (2 : ℂ) * PowerSeries.X) *
              ((PowerSeries.exp ℂ + 1) * (PowerSeries.exp ℂ + 1)⁻¹) := by ring
      _ = PowerSeries.C (2 : ℂ) * PowerSeries.X := by
            rw [PowerSeries.mul_inv_cancel _ hc, mul_one]
      _ = 2 • PowerSeries.X := by
            rw [← one_add_one_eq_two, map_add, map_one, add_mul, one_mul, two_smul]
  rw [apostolGenocchiOrderPoly_def, hbase, pow_one,
    ← PowerSeries.genocchiPoly_eq_genocchi_mul_rescale_exp, PowerSeries.coeff_genocchiPoly,
    Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Bridge from `apostolBernoulliOrderPoly` at $\alpha = 1$ to `Polynomial.apostolBernoulli`. -/
theorem apostolBernoulliOrderPoly_one (n : ℕ) (x₁ lam : ℂ) :
    apostolBernoulliOrderPoly n 1 x₁ lam = (Polynomial.apostolBernoulli lam n).eval x₁ := by
  have hbase : apostolBernoulliBaseSeries lam = PowerSeries.apostolBernoulliNumberSeries lam := by
    by_cases hlam : lam = 1
    · subst hlam
      rw [apostolBernoulliBaseSeries_def, PowerSeries.apostolBernoulliNumberSeries_one]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    · rw [apostolBernoulliBaseSeries_def, ite_eq_right hlam,
        PowerSeries.apostolBernoulliNumberSeries_of_ne_one hlam]
  rw [apostolBernoulliOrderPoly_def, hbase, pow_one,
    ← PowerSeries.apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp,
    PowerSeries.coeff_apostolBernoulliPoly,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Bridge from `apostolEulerOrderPoly` at $\alpha = 1$ to `Polynomial.apostolEuler`. -/
theorem apostolEulerOrderPoly_one (n : ℕ) (x₁ lam : ℂ) :
    apostolEulerOrderPoly n 1 x₁ lam = (Polynomial.apostolEuler lam n).eval x₁ := by
  have hbase :
      (PowerSeries.C (2 : ℂ) * (PowerSeries.C lam * PowerSeries.exp ℂ + 1)⁻¹ : PowerSeries ℂ) =
        PowerSeries.apostolEulerNumberSeries lam :=
    rfl
  rw [apostolEulerOrderPoly_def, pow_one, hbase,
    ← PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp,
    PowerSeries.coeff_apostolEulerPoly,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Classical specialization of `apostolEulerOrderPoly` at $\alpha = 1$ and $\lambda = 1$ to
`Polynomial.euler`. -/
theorem apostolEulerOrderPoly_one_one (n : ℕ) (x₁ : ℂ) :
    apostolEulerOrderPoly n 1 x₁ 1 = Polynomial.aeval x₁ (Polynomial.euler n) := by
  rw [apostolEulerOrderPoly_one, Polynomial.apostolEuler_one, Polynomial.eval_map_algebraMap]

/-- At $x_2 = 0$, Remark 2.1's $\eta = \delta = \lambda = 1$ specialization `bellApostolEulerPoly`
reduces to the generalized Genocchi polynomials `apostolGenocchiOrderPoly n alpha x₁ 1`. -/
theorem bellApostolEulerPoly_zero_right (n alpha : ℕ) (x₁ : ℂ) :
    bellApostolEulerPoly n alpha x₁ 0 = apostolGenocchiOrderPoly n alpha x₁ 1 := by
  rw [bellApostolEulerPoly_def, bellApostolPoly_zero_right, apostolGenocchiOrderPoly_eq_luLuo]

/-- At $\alpha = 1$ and $x_2 = 0$, `bellApostolEulerPoly` reduces to `Polynomial.genocchi`. -/
theorem bellApostolEulerPoly_one_zero_right (n : ℕ) (x₁ : ℂ) :
    bellApostolEulerPoly n 1 x₁ 0 = Polynomial.aeval x₁ (Polynomial.genocchi n) := by
  rw [bellApostolEulerPoly_zero_right, apostolGenocchiOrderPoly_one_one]

/-- At $x_2 = 0$, the Euler-parameter specialization $\eta = \lambda = 1, \delta = 0$ reduces to
the higher-order Euler polynomials `apostolEulerOrderPoly n alpha x₁ 1`. -/
theorem bellApostolPoly_eulerParams_zero_right (n alpha : ℕ) (x₁ : ℂ) :
    bellApostolPoly n alpha x₁ 0 1 1 0 = apostolEulerOrderPoly n alpha x₁ 1 := by
  rw [bellApostolPoly_zero_right, apostolEulerOrderPoly_eq_luLuo]

/-- At $\alpha = 1$ and $x_2 = 0$, the Euler-parameter specialization
$\eta = \lambda = 1, \delta = 0$ reduces to Mathlib's `Polynomial.euler`. -/
theorem bellApostolPoly_eulerParams_one_zero_right (n : ℕ) (x₁ : ℂ) :
    bellApostolPoly n 1 x₁ 0 1 1 0 = Polynomial.aeval x₁ (Polynomial.euler n) := by
  rw [bellApostolPoly_eulerParams_zero_right, apostolEulerOrderPoly_one_one]

/-- Complex-analytic generating function for the true Bell-based Euler polynomials
($\eta = \lambda = 1, \delta = 0$) on $\lVert t \rVert < \pi$. -/
theorem hasSum_bellApostolPoly_eulerParams (alpha : ℕ) (x₁ x₂ : ℂ) {t : ℂ}
    (ht : ‖t‖ < Real.pi) :
    HasSum
      (fun n : ℕ ↦ bellApostolPoly n alpha x₁ x₂ 1 1 0 * t ^ n / (n.factorial : ℂ))
      ((2 / (Complex.exp t + 1)) ^ alpha *
        Complex.exp (x₁ * t + x₂ * (Complex.exp t - 1))) := by
  have hnorm : ‖Complex.log (-(1 : ℂ))‖ = Real.pi := by
    rw [Complex.log_neg_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  have ht' : ‖t‖ < ‖Complex.log (-(1 : ℂ))‖ := hnorm.symm ▸ ht
  simpa using
    hasSum_bellApostolPoly alpha x₁ x₂ (lam := 1) one_ne_zero (by norm_num) 1 0 ht'

end Specializations

end Papers.arxiv_2109_10550
