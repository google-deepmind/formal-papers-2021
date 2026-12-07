module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Pham, Christopher Hoyle,
   "Reliability-based topology optimization under random-field material model",
   arXiv:2112.14802v1, https://arxiv.org/abs/2112.14802. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

import PaperLib.Analysis.Fourier.ExponentialKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Karhunen–Loève Expansion and Separable Exponential Covariance Kernel

This module formalizes Section 3.2.1 (Karhunen–Loève expansion) and the Gaussian independence
property of KL coordinates from Pham and Hoyle (2021), *Reliability-based topology optimization
under random-field material model* (`arXiv:2112.14802v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14802.IsFredholmEigenpair`,
  `Papers.arxiv_2112_14802.IsPointwiseFredholmEigenpair`,
  `Papers.arxiv_2112_14802.inner_eq_zero_of_isFredholmEigenpair`,
  `Papers.arxiv_2112_14802.eigenvalue_nonneg_of_isPositive`: Fredholm eigenvalue equation on
  $L^2(D, \mu)$ and pointwise, orthogonality for distinct eigenvalues, and nonnegativity for
  positive covariance operators.
- `Papers.arxiv_2112_14802.klTruncatedField`, `Papers.arxiv_2112_14802.klCoord`,
  `Papers.arxiv_2112_14802.integral_klCoord_eq_zero`,
  `Papers.arxiv_2112_14802.integral_klCoord_mul_klCoord_eq_kronecker`: $M$-term truncated KL
  expansion, KL random coordinate functional, zero mean, and Kronecker-delta covariance via Fubini.
- `Papers.arxiv_2112_14802.norm_sub_sum_smul_inner_sq`,
  `Papers.arxiv_2112_14802.integral_integral_sq_sub_klTruncatedField`,
  `Papers.arxiv_2112_14802.integral_integral_sq_sub_klTruncatedField_klCoord`: Bessel projection
  residual identity and exact integrated mean-square truncation error
  $\int_D K(x, x)\,d\mu - \sum_{i = 1}^M \lambda_i$.
- `Papers.arxiv_2112_14802.hasLaw_klGaussianCoords_pi`,
  `Papers.arxiv_2112_14802.iIndepFun_klGaussianCoords`,
  `Papers.arxiv_2112_14802.indepFun_klGaussianCoords`: mutual independence and product standard
  normal law for zero-mean identity-covariance Gaussian KL coordinates.
- `Papers.arxiv_2112_14802.expCov1D`, `Papers.arxiv_2112_14802.expCov2D`,
  `Papers.arxiv_2112_14802.posSemidef_expCov1D`,
  `Papers.arxiv_2112_14802.posSemidef_expCov2D`,
  `Papers.arxiv_2112_14802.isPointwiseFredholmEigenpair_prod`,
  `Papers.arxiv_2112_14802.intervalIntegral_expCov1D_mul_cos`,
  `Papers.arxiv_2112_14802.exists_expCov1D_cos_eigenfreq`: 1D and 2D separable exponential
  covariance kernels, finite-matrix positive semidefiniteness via Fourier inversion and Hadamard
  products, tensor-product eigenpairs, and analytical 1D cosine eigenpairs on $[-a, a]$.
- `Papers.arxiv_2112_14802.expCov2DLiteralLine1`,
  `Papers.arxiv_2112_14802.expCov2DLiteralLine1_ne_expCov2D`,
  `Papers.arxiv_2112_14802.not_posSemidef_expCov2DLiteralLine1`: counterexample demonstrating the
  discrepancy on the first line of Eq. (7).

## Source correspondence

- `rbto.tex` lines 97–109: `IsFredholmEigenpair`,
  `IsPointwiseFredholmEigenpair`, `klTruncatedField`, `inner_eq_zero_of_isFredholmEigenpair`,
  `eigenvalue_nonneg_of_isPositive`.
- `rbto.tex` lines 110–118: `klCoord`, `integral_klCoord_eq_zero`,
  `integral_klCoord_mul_klCoord_eq_kronecker`, `norm_sub_sum_smul_inner_sq`,
  `integral_integral_sq_sub_klTruncatedField`, `integral_integral_sq_sub_klTruncatedField_klCoord`.
- `rbto.tex` lines 119–129: `expCov1D`, `expCov2D`,
  `posSemidef_expCov1D`, `posSemidef_expCov2D`, `isPointwiseFredholmEigenpair_prod`,
  `intervalIntegral_expCov1D_mul_cos`, `exists_expCov1D_cos_eigenfreq`.
- `rbto.tex` line 229: `hasLaw_klGaussianCoords_pi`, `iIndepFun_klGaussianCoords`,
  `indepFun_klGaussianCoords`.

## Formalization Notes

- `rbto.tex` line 122 vs. line 123: the first line writes
  $\exp((- |s_1 - t_1| / l_1) \times (- |s_2 - t_2| / l_2))$, placing the product of the two
  coordinatewise exponents inside a single exponential rather than multiplying the two exponentials
  $\exp(-|s_1 - t_1|/l_1)\,\exp(-|s_2 - t_2|/l_2)$ as on line 123. On the benchmark domain
  $[0, 60] \times [0, 20]$ with correlation lengths $l_1 = l_2 = 0.6$, line 122 differs from line
  123 (`expCov2DLiteralLine1_ne_expCov2D`) and fails positive semidefiniteness
  (`not_posSemidef_expCov2DLiteralLine1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2112_14802

/-! ### Fredholm Covariance Integral Operator and Eigenpairs -/

section FredholmEigenpair

/-- Fredholm integral eigenvalue relation in $L^2(D, \mu)$: $\mathcal{T}_K e = \lambda e$
for the Hilbert–Schmidt integral operator induced by $K \in L^2(\mu \otimes \mu)$. -/
def IsFredholmEigenpair {D : Type*} [MeasurableSpace D] (μ : Measure D) [SFinite μ]
    (K : Lp ℝ 2 (μ.prod μ)) (lam : ℝ) (e : Lp ℝ 2 μ) : Prop :=
  MeasureTheory.hilbertSchmidtIntegralCLM K e = lam • e

/-- Definitional expansion of `IsFredholmEigenpair`. -/
theorem isFredholmEigenpair_def {D : Type*} [MeasurableSpace D] (μ : Measure D) [SFinite μ]
    (K : Lp ℝ 2 (μ.prod μ)) (lam : ℝ) (e : Lp ℝ 2 μ) :
    IsFredholmEigenpair μ K lam e ↔ MeasureTheory.hilbertSchmidtIntegralCLM K e = lam • e :=
  Iff.rfl

/-- Simp characterization of `IsFredholmEigenpair`. -/
@[simp, grind =]
theorem isFredholmEigenpair_iff {D : Type*} [MeasurableSpace D] (μ : Measure D) [SFinite μ]
    (K : Lp ℝ 2 (μ.prod μ)) (lam : ℝ) (e : Lp ℝ 2 μ) :
    IsFredholmEigenpair μ K lam e ↔ MeasureTheory.hilbertSchmidtIntegralCLM K e = lam • e :=
  Iff.rfl

/-- Pointwise Fredholm integral eigenvalue relation:
$\int_D K(x_1, x_2)\,e(x_2)\,d\mu(x_2) = \lambda\,e(x_1)$ for every $x_1 \in D$. -/
def IsPointwiseFredholmEigenpair {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (K : D → D → ℝ) (lam : ℝ) (e : D → ℝ) : Prop :=
  ∀ x₁ : D, ∫ x₂ : D, K x₁ x₂ * e x₂ ∂μ = lam * e x₁

/-- Definitional expansion of `IsPointwiseFredholmEigenpair`. -/
theorem isPointwiseFredholmEigenpair_def {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (K : D → D → ℝ) (lam : ℝ) (e : D → ℝ) :
    IsPointwiseFredholmEigenpair μ K lam e ↔
      ∀ x₁ : D, ∫ x₂ : D, K x₁ x₂ * e x₂ ∂μ = lam * e x₁ :=
  Iff.rfl

/-- Characterization of `IsPointwiseFredholmEigenpair`. -/
theorem isPointwiseFredholmEigenpair_iff {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (K : D → D → ℝ) (lam : ℝ) (e : D → ℝ) :
    IsPointwiseFredholmEigenpair μ K lam e ↔
      ∀ x₁ : D, ∫ x₂ : D, K x₁ x₂ * e x₂ ∂μ = lam * e x₁ :=
  Iff.rfl

/-- A pointwise Fredholm eigenpair whose kernel and eigenfunction have $L^2$ representatives
induces an $L^2$ `IsFredholmEigenpair`. -/
theorem isFredholmEigenpair_of_isPointwiseFredholmEigenpair {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [SFinite μ] {K_Lp : Lp ℝ 2 (μ.prod μ)} {e_Lp : Lp ℝ 2 μ}
    {K : D → D → ℝ} {lam : ℝ} {e : D → ℝ}
    (hK_ae : K_Lp =ᵐ[μ.prod μ] Function.uncurry K) (he_ae : e_Lp =ᵐ[μ] e)
    (heig : IsPointwiseFredholmEigenpair μ K lam e) :
    IsFredholmEigenpair μ K_Lp lam e_Lp := by
  rw [isFredholmEigenpair_iff, MeasureTheory.hilbertSchmidtIntegralCLM_eq_iff]
  filter_upwards [Measure.ae_ae_of_ae_prod hK_ae, he_ae, Lp.coeFn_smul lam e_Lp] with x₁ hxK
    hxe hsmul
  have hint : ∫ x₂ : D, K_Lp (x₁, x₂) * e_Lp x₂ ∂μ = ∫ x₂ : D, K x₁ x₂ * e x₂ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hxK, he_ae] with x₂ hx₂K hx₂e
    rw [hx₂K, hx₂e, Function.uncurry_apply_pair]
  rw [hint, heig x₁, hsmul, Pi.smul_apply, smul_eq_mul, hxe]

/-- Eigenfunctions of a self-adjoint Hilbert–Schmidt integral operator corresponding to distinct
eigenvalues are orthogonal in $L^2(D, \mu)$. -/
theorem inner_eq_zero_of_isFredholmEigenpair {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [SFinite μ] {K : Lp ℝ 2 (μ.prod μ)}
    (hsa : IsSelfAdjoint (MeasureTheory.hilbertSchmidtIntegralCLM K))
    {lam₁ lam₂ : ℝ} {e₁ e₂ : Lp ℝ 2 μ}
    (he₁ : IsFredholmEigenpair μ K lam₁ e₁) (he₂ : IsFredholmEigenpair μ K lam₂ e₂)
    (hne : lam₁ ≠ lam₂) : ⟪e₁, e₂⟫_ℝ = 0 := by
  have h1 : lam₁ * ⟪e₁, e₂⟫_ℝ = ⟪MeasureTheory.hilbertSchmidtIntegralCLM K e₁, e₂⟫_ℝ := by
    have he₁' : MeasureTheory.hilbertSchmidtIntegralCLM K e₁ = lam₁ • e₁ := he₁
    rw [he₁', inner_smul_left, RCLike.conj_to_real]
  have h2 : lam₂ * ⟪e₁, e₂⟫_ℝ = ⟪e₁, MeasureTheory.hilbertSchmidtIntegralCLM K e₂⟫_ℝ := by
    have he₂' : MeasureTheory.hilbertSchmidtIntegralCLM K e₂ = lam₂ • e₂ := he₂
    rw [he₂', inner_smul_right]
  have hadj : ⟪MeasureTheory.hilbertSchmidtIntegralCLM K e₁, e₂⟫_ℝ =
      ⟪e₁, MeasureTheory.hilbertSchmidtIntegralCLM K e₂⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
  have hdiff : (lam₁ - lam₂) * ⟪e₁, e₂⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Eigenfunctions of a symmetric $L^2$ kernel ($K^\dagger = K$) with distinct eigenvalues are
orthogonal in $L^2(D, \mu)$. -/
theorem inner_eq_zero_of_adjointKernelL2_eq {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [SFinite μ] {K : Lp ℝ 2 (μ.prod μ)} (hK : MeasureTheory.adjointKernelL2 K = K)
    {lam₁ lam₂ : ℝ} {e₁ e₂ : Lp ℝ 2 μ}
    (he₁ : IsFredholmEigenpair μ K lam₁ e₁) (he₂ : IsFredholmEigenpair μ K lam₂ e₂)
    (hne : lam₁ ≠ lam₂) : ⟪e₁, e₂⟫_ℝ = 0 :=
  inner_eq_zero_of_isFredholmEigenpair
    (MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq hK)
    he₁ he₂ hne

/-- Any eigenvalue of a positive Hilbert–Schmidt integral operator with a nonzero eigenfunction is
nonnegative. -/
theorem eigenvalue_nonneg_of_isPositive {D : Type*} [MeasurableSpace D] {μ : Measure D} [SFinite μ]
    {K : Lp ℝ 2 (μ.prod μ)}
    (hpos : (MeasureTheory.hilbertSchmidtIntegralCLM K).IsPositive)
    {lam : ℝ} {e : Lp ℝ 2 μ} (he : IsFredholmEigenpair μ K lam e) (hne : e ≠ 0) :
    0 ≤ lam := by
  have h0 : 0 ≤ ⟪e, MeasureTheory.hilbertSchmidtIntegralCLM K e⟫_ℝ := by
    simpa only [real_inner_comm] using hpos.inner_nonneg_right e
  have he' : MeasureTheory.hilbertSchmidtIntegralCLM K e = lam • e := he
  rw [he', inner_smul_right, real_inner_self_eq_norm_sq] at h0
  have hnorm : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact nonneg_of_mul_nonneg_left h0 hnorm

/-- Pointwise eigenfunctions of a symmetric kernel corresponding to distinct eigenvalues are
orthogonal in $L^2(D, \mu)$. -/
theorem integral_mul_eq_zero_of_isPointwiseFredholmEigenpair {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [SFinite μ] {K : D → D → ℝ} (hsymm : ∀ x₁ x₂ : D, K x₁ x₂ = K x₂ x₁)
    {lam₁ lam₂ : ℝ} {e₁ e₂ : D → ℝ}
    (he₁ : IsPointwiseFredholmEigenpair μ K lam₁ e₁)
    (he₂ : IsPointwiseFredholmEigenpair μ K lam₂ e₂)
    (hint : Integrable (fun p : D × D ↦ e₁ p.1 * K p.1 p.2 * e₂ p.2) (μ.prod μ))
    (hne : lam₁ ≠ lam₂) :
    ∫ x : D, e₁ x * e₂ x ∂μ = 0 := by
  have h1 : lam₂ * ∫ x₁ : D, e₁ x₁ * e₂ x₁ ∂μ =
      ∫ p : D × D, e₁ p.1 * K p.1 p.2 * e₂ p.2 ∂(μ.prod μ) := by
    rw [integral_prod _ hint]
    calc lam₂ * ∫ x₁ : D, e₁ x₁ * e₂ x₁ ∂μ
        = ∫ x₁ : D, e₁ x₁ * (lam₂ * e₂ x₁) ∂μ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun x₁ ↦ by dsimp only; ring)
      _ = ∫ x₁ : D, e₁ x₁ * (∫ x₂ : D, K x₁ x₂ * e₂ x₂ ∂μ) ∂μ :=
            integral_congr_ae (.of_forall fun x₁ ↦ by dsimp only; rw [he₂ x₁])
      _ = ∫ x₁ : D, ∫ x₂ : D, e₁ x₁ * K x₁ x₂ * e₂ x₂ ∂μ ∂μ :=
            integral_congr_ae (.of_forall fun x₁ ↦ by
              dsimp only; rw [← integral_const_mul]
              exact integral_congr_ae (.of_forall fun x₂ ↦ by dsimp only; ring))
  have h2 : lam₁ * ∫ x₂ : D, e₁ x₂ * e₂ x₂ ∂μ =
      ∫ p : D × D, e₁ p.1 * K p.1 p.2 * e₂ p.2 ∂(μ.prod μ) := by
    rw [integral_prod_symm _ hint]
    calc lam₁ * ∫ x₂ : D, e₁ x₂ * e₂ x₂ ∂μ
        = ∫ x₂ : D, (lam₁ * e₁ x₂) * e₂ x₂ ∂μ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun x₂ ↦ by dsimp only; ring)
      _ = ∫ x₂ : D, (∫ x₁ : D, K x₂ x₁ * e₁ x₁ ∂μ) * e₂ x₂ ∂μ :=
            integral_congr_ae (.of_forall fun x₂ ↦ by dsimp only; rw [he₁ x₂])
      _ = ∫ x₂ : D, ∫ x₁ : D, e₁ x₁ * K x₁ x₂ * e₂ x₂ ∂μ ∂μ :=
            integral_congr_ae (.of_forall fun x₂ ↦ by
              dsimp only; rw [← integral_mul_const]
              exact integral_congr_ae (.of_forall fun x₁ ↦ by
                dsimp only; rw [hsymm x₂ x₁]; ring))
  have hdiff : (lam₁ - lam₂) * ∫ x : D, e₁ x * e₂ x ∂μ = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

end FredholmEigenpair

/-! ### Truncated Karhunen–Loève Expansion and Random Coordinates -/

section KLCoordinates

/-- $M$-term truncated Karhunen–Loève expansion of a random field:
$\hat{y}_M(\omega, x) = E[x] + \sum_{i = 1}^M \sqrt{\lambda_i}\,\xi_i(\omega)\,e_i(x)$. -/
def klTruncatedField {D Ω : Type*} {M : ℕ} (mean : D → ℝ) (lam : Fin M → ℝ)
    (xi : Fin M → Ω → ℝ) (e : Fin M → D → ℝ) (ω : Ω) (x : D) : ℝ :=
  mean x + ∑ i : Fin M, Real.sqrt (lam i) * xi i ω * e i x

/-- Definitional expansion of `klTruncatedField`. -/
theorem klTruncatedField_def {D Ω : Type*} {M : ℕ} (mean : D → ℝ) (lam : Fin M → ℝ)
    (xi : Fin M → Ω → ℝ) (e : Fin M → D → ℝ) (ω : Ω) (x : D) :
    klTruncatedField mean lam xi e ω x =
      mean x + ∑ i : Fin M, Real.sqrt (lam i) * xi i ω * e i x := by
  rfl

/-- Evaluation of `klTruncatedField`. -/
@[simp, grind =]
theorem klTruncatedField_apply {D Ω : Type*} {M : ℕ} (mean : D → ℝ) (lam : Fin M → ℝ)
    (xi : Fin M → Ω → ℝ) (e : Fin M → D → ℝ) (ω : Ω) (x : D) :
    klTruncatedField mean lam xi e ω x =
      mean x + ∑ i : Fin M, Real.sqrt (lam i) * xi i ω * e i x := by
  rfl

/-- Zero-term truncation recovers the mean field. -/
theorem klTruncatedField_zero {D Ω : Type*} (mean : D → ℝ) (lam : Fin 0 → ℝ)
    (xi : Fin 0 → Ω → ℝ) (e : Fin 0 → D → ℝ) (ω : Ω) (x : D) :
    klTruncatedField mean lam xi e ω x = mean x := by
  simp [klTruncatedField]

/-- Karhunen–Loève random coordinate functional:
$\xi(\omega) = \lambda^{-1/2} \int_D (y(\omega, x) - E[x])\,e(x)\,d\mu(x)$. -/
def klCoord {D Ω : Type*} [MeasurableSpace D] (μ : Measure D) (mean : D → ℝ) (lam : ℝ)
    (e : D → ℝ) (y : Ω → D → ℝ) (ω : Ω) : ℝ :=
  (1 / Real.sqrt lam) * ∫ x : D, (y ω x - mean x) * e x ∂μ

/-- Definitional expansion of `klCoord`. -/
theorem klCoord_def {D Ω : Type*} [MeasurableSpace D] (μ : Measure D) (mean : D → ℝ) (lam : ℝ)
    (e : D → ℝ) (y : Ω → D → ℝ) (ω : Ω) :
    klCoord μ mean lam e y ω = (1 / Real.sqrt lam) * ∫ x : D, (y ω x - mean x) * e x ∂μ := by
  rfl

/-- Evaluation of `klCoord`. -/
@[simp, grind =]
theorem klCoord_apply {D Ω : Type*} [MeasurableSpace D] (μ : Measure D) (mean : D → ℝ) (lam : ℝ)
    (e : D → ℝ) (y : Ω → D → ℝ) (ω : Ω) :
    klCoord μ mean lam e y ω = (1 / Real.sqrt lam) * ∫ x : D, (y ω x - mean x) * e x ∂μ := by
  rfl

/-- Zero mean of the KL random coordinate functional via Fubini's theorem. -/
theorem integral_klCoord_eq_zero {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure D} [SFinite μ]
    {mean : D → ℝ} {lam : ℝ} {e : D → ℝ} {y : Ω → D → ℝ}
    (hint : Integrable (fun p : Ω × D ↦ (y p.1 p.2 - mean p.2) * e p.2) (P.prod μ))
    (hmean : ∀ x : D, ∫ ω : Ω, y ω x ∂P = mean x) :
    ∫ ω : Ω, klCoord μ mean lam e y ω ∂P = 0 := by
  simp_rw [klCoord_apply]
  rw [integral_const_mul, integral_integral_swap hint]
  have hzero : ∀ᵐ x ∂μ, ∫ ω : Ω, (y ω x - mean x) * e x ∂P = 0 := by
    filter_upwards [hint.prod_left_ae] with x hx
    rw [integral_mul_const]
    by_cases he : e x = 0
    · simp [he]
    · have hsub_int : Integrable (fun ω : Ω ↦ y ω x - mean x) P := by
        have : (fun ω : Ω ↦ y ω x - mean x) =
            fun ω ↦ (e x)⁻¹ * ((y ω x - mean x) * e x) := by
          ext ω
          field_simp [he]
        rw [this]
        exact hx.const_mul (e x)⁻¹
      have hy_int : Integrable (fun ω : Ω ↦ y ω x) P := by
        have : (fun ω : Ω ↦ y ω x) = fun ω ↦ (y ω x - mean x) + mean x := by
          ext ω
          ring
        rw [this]
        exact hsub_int.add (integrable_const (mean x))
      rw [integral_sub hy_int (integrable_const (mean x)), integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, hmean x, sub_self, zero_mul]
  rw [integral_eq_zero_of_ae hzero, mul_zero]

/-- Orthonormality / Kronecker-delta covariance of KL random coordinates via Fubini's theorem and
the Fredholm integral eigenvalue equation. -/
theorem integral_klCoord_mul_klCoord_eq_kronecker {D Ω ι : Type*} [DecidableEq ι]
    [MeasurableSpace D] [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {μ : Measure D} [SFinite μ] {mean : D → ℝ} {lam : ι → ℝ} {e : ι → D → ℝ}
    {y : Ω → D → ℝ} {K : D → D → ℝ} {i j : ι}
    (hlami : 0 < lam i) (hlamj : 0 < lam j)
    (hint : Integrable (fun q : Ω × D × D ↦
      ((y q.1 q.2.1 - mean q.2.1) * e i q.2.1) *
        ((y q.1 q.2.2 - mean q.2.2) * e j q.2.2)) (P.prod (μ.prod μ)))
    (hcov : ∀ x₁ x₂ : D, ∫ ω : Ω, (y ω x₁ - mean x₁) * (y ω x₂ - mean x₂) ∂P = K x₁ x₂)
    (heig : IsPointwiseFredholmEigenpair μ K (lam j) (e j))
    (horth : ∫ x : D, e i x * e j x ∂μ = if i = j then 1 else 0) :
    ∫ ω : Ω, klCoord μ mean (lam i) (e i) y ω * klCoord μ mean (lam j) (e j) y ω ∂P =
      if i = j then 1 else 0 := by
  have hintK : Integrable (fun p : D × D ↦ e i p.1 * (K p.1 p.2 * e j p.2)) (μ.prod μ) := by
    refine hint.integral_prod_right.congr (.of_forall fun p ↦ ?_)
    dsimp only
    have hrew : (fun ω : Ω ↦
        ((y ω p.1 - mean p.1) * e i p.1) * ((y ω p.2 - mean p.2) * e j p.2)) =
        fun ω ↦ ((y ω p.1 - mean p.1) * (y ω p.2 - mean p.2)) * (e i p.1 * e j p.2) := by
      ext ω
      ring
    rw [hrew, integral_mul_const, hcov p.1 p.2]
    ring
  have hprod_eval (ω : Ω) :
      (∫ x₁ : D, (y ω x₁ - mean x₁) * e i x₁ ∂μ) *
        (∫ x₂ : D, (y ω x₂ - mean x₂) * e j x₂ ∂μ) =
      ∫ p : D × D,
        ((y ω p.1 - mean p.1) * e i p.1) * ((y ω p.2 - mean p.2) * e j p.2) ∂(μ.prod μ) :=
    (integral_prod_mul (fun x₁ ↦ (y ω x₁ - mean x₁) * e i x₁)
      (fun x₂ ↦ (y ω x₂ - mean x₂) * e j x₂)).symm
  have houter :
      (∫ ω : Ω, (∫ x₁ : D, (y ω x₁ - mean x₁) * e i x₁ ∂μ) *
          (∫ x₂ : D, (y ω x₂ - mean x₂) * e j x₂ ∂μ) ∂P) =
        lam j * (if i = j then 1 else 0) := by
    simp_rw [hprod_eval]
    rw [integral_integral_swap hint]
    calc
      ∫ p : D × D, (∫ ω : Ω,
          ((y ω p.1 - mean p.1) * e i p.1) * ((y ω p.2 - mean p.2) * e j p.2) ∂P) ∂(μ.prod μ)
        = ∫ p : D × D, e i p.1 * (K p.1 p.2 * e j p.2) ∂(μ.prod μ) := by
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            dsimp only
            have hrew : (fun ω : Ω ↦
                ((y ω p.1 - mean p.1) * e i p.1) * ((y ω p.2 - mean p.2) * e j p.2)) =
                fun ω ↦ ((y ω p.1 - mean p.1) * (y ω p.2 - mean p.2)) *
                  (e i p.1 * e j p.2) := by
              ext ω
              ring
            rw [hrew, integral_mul_const, hcov p.1 p.2]
            ring
      _ = ∫ x₁ : D, ∫ x₂ : D, e i x₁ * (K x₁ x₂ * e j x₂) ∂μ ∂μ := integral_prod _ hintK
      _ = ∫ x₁ : D, e i x₁ * (∫ x₂ : D, K x₁ x₂ * e j x₂ ∂μ) ∂μ := by
            refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
            dsimp only
            rw [integral_const_mul]
      _ = ∫ x₁ : D, lam j * (e i x₁ * e j x₁) ∂μ := by
            refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
            dsimp only
            rw [heig x₁]
            ring
      _ = lam j * ∫ x₁ : D, e i x₁ * e j x₁ ∂μ := integral_const_mul _ _
      _ = lam j * (if i = j then 1 else 0) := by rw [horth]
  calc
    ∫ ω : Ω, klCoord μ mean (lam i) (e i) y ω * klCoord μ mean (lam j) (e j) y ω ∂P
      = ∫ ω : Ω, ((1 / Real.sqrt (lam i)) * (1 / Real.sqrt (lam j))) *
          ((∫ x₁ : D, (y ω x₁ - mean x₁) * e i x₁ ∂μ) *
            (∫ x₂ : D, (y ω x₂ - mean x₂) * e j x₂ ∂μ)) ∂P := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          simp only [klCoord_apply]
          ring
    _ = ((1 / Real.sqrt (lam i)) * (1 / Real.sqrt (lam j))) *
          (lam j * (if i = j then 1 else 0)) := by rw [integral_const_mul, houter]
    _ = if i = j then 1 else 0 := by
          split_ifs with hij
          · subst hij
            have hsq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt hlami.le
            have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hlami).ne'
            field_simp [hne]
            rw [hsq]
          · simp

/-- Cross-moment between the centered field $y(\omega, x) - E[x]$ and the KL coordinate
$\xi(\omega)$ equals $\sqrt{\lambda}\,e(x)$. -/
theorem integral_centered_mul_klCoord {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {μ : Measure D} [SFinite μ]
    {mean : D → ℝ} {lam : ℝ} {e : D → ℝ} {y : Ω → D → ℝ} {K : D → D → ℝ} {x : D}
    (hlam : 0 < lam)
    (hint : Integrable (fun q : Ω × D ↦ (y q.1 x - mean x) * ((y q.1 q.2 - mean q.2) * e q.2))
      (P.prod μ))
    (hcov : ∀ x₁ x₂ : D, ∫ ω : Ω, (y ω x₁ - mean x₁) * (y ω x₂ - mean x₂) ∂P = K x₁ x₂)
    (heig : IsPointwiseFredholmEigenpair μ K lam e) :
    ∫ ω : Ω, (y ω x - mean x) * klCoord μ mean lam e y ω ∂P = Real.sqrt lam * e x := by
  have hswap : (∫ ω : Ω, (y ω x - mean x) * ∫ x₂ : D, (y ω x₂ - mean x₂) * e x₂ ∂μ ∂P) =
      lam * e x := by
    calc
      (∫ ω : Ω, (y ω x - mean x) * ∫ x₂ : D, (y ω x₂ - mean x₂) * e x₂ ∂μ ∂P)
        = ∫ ω : Ω, ∫ x₂ : D, (y ω x - mean x) * ((y ω x₂ - mean x₂) * e x₂) ∂μ ∂P := by
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            dsimp only
            rw [integral_const_mul]
      _ = ∫ x₂ : D, ∫ ω : Ω, (y ω x - mean x) * ((y ω x₂ - mean x₂) * e x₂) ∂P ∂μ :=
            integral_integral_swap hint
      _ = ∫ x₂ : D, K x x₂ * e x₂ ∂μ := by
            refine integral_congr_ae (.of_forall fun x₂ ↦ ?_)
            dsimp only
            have hrew : (fun ω : Ω ↦ (y ω x - mean x) * ((y ω x₂ - mean x₂) * e x₂)) =
                fun ω ↦ ((y ω x - mean x) * (y ω x₂ - mean x₂)) * e x₂ := by
              ext ω
              ring
            rw [hrew, integral_mul_const, hcov x x₂]
      _ = lam * e x := heig x
  have h1 : (fun ω : Ω ↦ (y ω x - mean x) * klCoord μ mean lam e y ω) =
      fun ω ↦ (1 / Real.sqrt lam) *
        ((y ω x - mean x) * ∫ x₂ : D, (y ω x₂ - mean x₂) * e x₂ ∂μ) := by
    ext ω
    simp only [klCoord_apply]
    ring
  rw [h1, integral_const_mul, hswap]
  have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  field_simp [hne]
  rw [hsq]

end KLCoordinates

/-! ### Bessel Residual and Mean-Square Truncation Error -/

section MeanSquareTruncation

/-- Exact Pythagorean/Bessel residual identity in a real inner product space:
for orthonormal $e_1, \dots, e_M$,
$\|u - \sum_i \langle e_i, u \rangle e_i\|^2 = \|u\|^2 - \sum_i \langle e_i, u \rangle^2$. -/
theorem norm_sub_sum_smul_inner_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : ℕ} {e : Fin M → H} (he : Orthonormal ℝ e) (u : H) :
    ‖u - ∑ i : Fin M, ⟪e i, u⟫_ℝ • e i‖ ^ 2 = ‖u‖ ^ 2 - ∑ i : Fin M, ⟪e i, u⟫_ℝ ^ 2 := by
  set p : H := ∑ i : Fin M, ⟪e i, u⟫_ℝ • e i
  have hpu : ⟪p, u⟫_ℝ = ∑ i : Fin M, ⟪e i, u⟫_ℝ ^ 2 := by
    simp only [p, sum_inner, inner_smul_left, RCLike.conj_to_real, sq]
  have hup : ⟪u, p⟫_ℝ = ∑ i : Fin M, ⟪e i, u⟫_ℝ ^ 2 := by rw [real_inner_comm]; exact hpu
  have hpp : ⟪p, p⟫_ℝ = ∑ i : Fin M, ⟪e i, u⟫_ℝ ^ 2 := by
    simp only [p, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsingle : (∑ j : Fin M, ⟪e j, u⟫_ℝ * ⟪e j, e i⟫_ℝ) = ⟪e i, u⟫_ℝ * ⟪e i, e i⟫_ℝ := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [he.2 hji, mul_zero]
    rw [hsingle, real_inner_self_eq_norm_sq, he.1 i, one_pow, mul_one, sq]
  change ‖u - p‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, hup, hpu, hpp]
  ring

/-- Bessel's inequality for a finite orthonormal system in a real inner product space. -/
theorem sum_inner_sq_le_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : ℕ} {e : Fin M → H} (he : Orthonormal ℝ e) (u : H) :
    ∑ i : Fin M, ⟪e i, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hnn : 0 ≤ ‖u - ∑ i : Fin M, ⟪e i, u⟫_ℝ • e i‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sum_smul_inner_sq he u] at hnn
  linarith

/-- Pointwise mean-square truncation residual at $x \in D$ for a centered field with orthonormal
KL coordinates $\xi_i$. -/
theorem integral_sq_sub_klTruncatedField_pointwise {D Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {mean : D → ℝ} {lam : Fin M → ℝ} {xi : Fin M → Ω → ℝ}
    {e : Fin M → D → ℝ} {y : Ω → D → ℝ} {K : D → D → ℝ} {x : D}
    (hlam : ∀ i : Fin M, 0 ≤ lam i)
    (hy_sq : Integrable (fun ω : Ω ↦ (y ω x - mean x) ^ 2) P)
    (hy_xi : ∀ i : Fin M, Integrable (fun ω : Ω ↦ (y ω x - mean x) * xi i ω) P)
    (hxi_sq : ∀ i j : Fin M, Integrable (fun ω : Ω ↦ xi i ω * xi j ω) P)
    (hcov_xx : ∫ ω : Ω, (y ω x - mean x) ^ 2 ∂P = K x x)
    (hcross : ∀ i : Fin M, ∫ ω : Ω, (y ω x - mean x) * xi i ω ∂P = Real.sqrt (lam i) * e i x)
    (hxi_orth : ∀ i j : Fin M, ∫ ω : Ω, xi i ω * xi j ω ∂P = if i = j then 1 else 0) :
    ∫ ω : Ω, (y ω x - klTruncatedField mean lam xi e ω x) ^ 2 ∂P =
      K x x - ∑ i : Fin M, lam i * (e i x) ^ 2 := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin M, Real.sqrt (lam i) * xi i ω * e i x
  have hS_cross_sum : (fun ω : Ω ↦ 2 * ((y ω x - mean x) * S ω)) =
      fun ω ↦ ∑ i : Fin M, (2 * Real.sqrt (lam i) * e i x) * ((y ω x - mean x) * xi i ω) := by
    ext ω; simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hS_sq_sum : (fun ω : Ω ↦ S ω ^ 2) =
      fun ω ↦ ∑ i : Fin M, ∑ j : Fin M,
        (Real.sqrt (lam i) * Real.sqrt (lam j) * e i x * e j x) * (xi i ω * xi j ω) := by
    ext ω; simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hS_cross_int : Integrable (fun ω : Ω ↦ 2 * ((y ω x - mean x) * S ω)) P :=
    hS_cross_sum ▸ integrable_finsetSum Finset.univ fun i _ ↦ (hy_xi i).const_mul _
  have hS_sq_int : Integrable (fun ω : Ω ↦ S ω ^ 2) P :=
    hS_sq_sum ▸ integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hxi_sq i j).const_mul _
  have hrew : (fun ω : Ω ↦ (y ω x - klTruncatedField mean lam xi e ω x) ^ 2) =
      fun ω ↦ ((y ω x - mean x) ^ 2 - 2 * ((y ω x - mean x) * S ω)) + S ω ^ 2 := by
    ext ω; simp only [klTruncatedField_apply, S]; ring
  have hcross_val :
      ∫ ω : Ω, 2 * ((y ω x - mean x) * S ω) ∂P = 2 * ∑ i : Fin M, lam i * (e i x) ^ 2 := by
    rw [hS_cross_sum, integral_finsetSum Finset.univ fun i _ ↦ (hy_xi i).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hcross i]
    calc 2 * Real.sqrt (lam i) * e i x * (Real.sqrt (lam i) * e i x)
        = 2 * ((Real.sqrt (lam i) * Real.sqrt (lam i)) * (e i x) ^ 2) := by ring
      _ = 2 * (lam i * (e i x) ^ 2) := by rw [Real.mul_self_sqrt (hlam i)]
  have hS_sq_val : ∫ ω : Ω, S ω ^ 2 ∂P = ∑ i : Fin M, lam i * (e i x) ^ 2 := by
    rw [hS_sq_sum, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hxi_sq i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hxi_sq i j).const_mul _]
    have hrow : (∑ j : Fin M, ∫ ω : Ω,
        (Real.sqrt (lam i) * Real.sqrt (lam j) * e i x * e j x) * (xi i ω * xi j ω) ∂P) =
        ∫ ω : Ω, (Real.sqrt (lam i) * Real.sqrt (lam i) * e i x * e i x) *
          (xi i ω * xi i ω) ∂P := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [integral_const_mul, hxi_orth i j]; simp [hji.symm]
    rw [hrow, integral_const_mul, hxi_orth i i]
    simp only [↓reduceIte, mul_one]
    calc Real.sqrt (lam i) * Real.sqrt (lam i) * e i x * e i x
        = (Real.sqrt (lam i) * Real.sqrt (lam i)) * (e i x) ^ 2 := by ring
      _ = lam i * (e i x) ^ 2 := by rw [Real.mul_self_sqrt (hlam i)]
  rw [hrew, integral_add (f := fun ω ↦ (y ω x - mean x) ^ 2 - 2 * ((y ω x - mean x) * S ω))
      (g := fun ω ↦ S ω ^ 2) (hy_sq.sub hS_cross_int) hS_sq_int,
    integral_sub (f := fun ω ↦ (y ω x - mean x) ^ 2)
      (g := fun ω ↦ 2 * ((y ω x - mean x) * S ω)) hy_sq hS_cross_int,
    hcov_xx, hcross_val, hS_sq_val]
  ring

/-- Integrated mean-square truncation error for a centered random field with orthonormal KL
coordinates:
$\int_D \int_\Omega (y(\omega, x) - \hat{y}_M(\omega, x))^2\,dP\,d\mu
  = \int_D K(x, x)\,d\mu(x) - \sum_{i = 1}^M \lambda_i$. -/
theorem integral_integral_sq_sub_klTruncatedField {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure D} {M : ℕ}
    {mean : D → ℝ} {lam : Fin M → ℝ} {xi : Fin M → Ω → ℝ} {e : Fin M → D → ℝ}
    {y : Ω → D → ℝ} {K : D → D → ℝ}
    (hlam : ∀ i : Fin M, 0 ≤ lam i)
    (hy_sq : ∀ x : D, Integrable (fun ω : Ω ↦ (y ω x - mean x) ^ 2) P)
    (hy_xi : ∀ (i : Fin M) (x : D), Integrable (fun ω : Ω ↦ (y ω x - mean x) * xi i ω) P)
    (hxi_sq : ∀ i j : Fin M, Integrable (fun ω : Ω ↦ xi i ω * xi j ω) P)
    (hcov_xx : ∀ x : D, ∫ ω : Ω, (y ω x - mean x) ^ 2 ∂P = K x x)
    (hcross : ∀ (i : Fin M) (x : D),
      ∫ ω : Ω, (y ω x - mean x) * xi i ω ∂P = Real.sqrt (lam i) * e i x)
    (hxi_orth : ∀ i j : Fin M, ∫ ω : Ω, xi i ω * xi j ω ∂P = if i = j then 1 else 0)
    (hK_diag : Integrable (fun x : D ↦ K x x) μ)
    (he_sq : ∀ i : Fin M, Integrable (fun x : D ↦ (e i x) ^ 2) μ)
    (he_norm : ∀ i : Fin M, ∫ x : D, (e i x) ^ 2 ∂μ = 1) :
    ∫ x : D, ∫ ω : Ω, (y ω x - klTruncatedField mean lam xi e ω x) ^ 2 ∂P ∂μ =
      (∫ x : D, K x x ∂μ) - ∑ i : Fin M, lam i := by
  have hpt : ∀ x : D, ∫ ω : Ω, (y ω x - klTruncatedField mean lam xi e ω x) ^ 2 ∂P =
      K x x - ∑ i : Fin M, lam i * (e i x) ^ 2 := fun x ↦
    integral_sq_sub_klTruncatedField_pointwise hlam (hy_sq x) (fun i ↦ hy_xi i x) hxi_sq
      (hcov_xx x) (fun i ↦ hcross i x) hxi_orth
  simp_rw [hpt]
  rw [integral_sub hK_diag (integrable_finsetSum Finset.univ fun i _ ↦ (he_sq i).const_mul _),
    integral_finsetSum Finset.univ fun i _ ↦ (he_sq i).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, he_norm i, mul_one]

/-- Integrated mean-square truncation error expressed directly with the KL coordinates
`fun i ↦ klCoord μ mean (lam i) (e i) y`. -/
theorem integral_integral_sq_sub_klTruncatedField_klCoord {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {μ : Measure D} [SFinite μ] {M : ℕ}
    {mean : D → ℝ} {lam : Fin M → ℝ} {e : Fin M → D → ℝ} {y : Ω → D → ℝ} {K : D → D → ℝ}
    (hlam : ∀ i : Fin M, 0 < lam i)
    (hy_sq : ∀ x : D, Integrable (fun ω : Ω ↦ (y ω x - mean x) ^ 2) P)
    (hcross_int : ∀ (i : Fin M) (x : D), Integrable
      (fun q : Ω × D ↦ (y q.1 x - mean x) * ((y q.1 q.2 - mean q.2) * e i q.2)) (P.prod μ))
    (hcoord_int : ∀ i j : Fin M, Integrable (fun q : Ω × D × D ↦
      ((y q.1 q.2.1 - mean q.2.1) * e i q.2.1) *
        ((y q.1 q.2.2 - mean q.2.2) * e j q.2.2)) (P.prod (μ.prod μ)))
    (hcov : ∀ x₁ x₂ : D, ∫ ω : Ω, (y ω x₁ - mean x₁) * (y ω x₂ - mean x₂) ∂P = K x₁ x₂)
    (heig : ∀ i : Fin M, IsPointwiseFredholmEigenpair μ K (lam i) (e i))
    (horth : ∀ i j : Fin M, ∫ x : D, e i x * e j x ∂μ = if i = j then 1 else 0)
    (hK_diag : Integrable (fun x : D ↦ K x x) μ)
    (he_sq : ∀ i : Fin M, Integrable (fun x : D ↦ (e i x) ^ 2) μ) :
    ∫ x : D, ∫ ω : Ω,
        (y ω x - klTruncatedField mean lam
          (fun i ↦ klCoord μ mean (lam i) (e i) y) e ω x) ^ 2 ∂P ∂μ =
      (∫ x : D, K x x ∂μ) - ∑ i : Fin M, lam i := by
  let xi : Fin M → Ω → ℝ := fun i ↦ klCoord μ mean (lam i) (e i) y
  have hy_xi (i : Fin M) (x : D) : Integrable (fun ω : Ω ↦ (y ω x - mean x) * xi i ω) P := by
    have hint := (hcross_int i x).integral_prod_left
    have hrew : (fun ω : Ω ↦ (y ω x - mean x) * xi i ω) =
        fun ω ↦ (1 / Real.sqrt (lam i)) *
          ∫ x₂ : D, (y ω x - mean x) * ((y ω x₂ - mean x₂) * e i x₂) ∂μ := by
      ext ω
      simp only [xi, klCoord_apply, integral_const_mul]
      ring
    rw [hrew]
    exact hint.const_mul _
  have hxi_sq (i j : Fin M) : Integrable (fun ω : Ω ↦ xi i ω * xi j ω) P := by
    have hint := (hcoord_int i j).integral_prod_left
    have hrew : (fun ω : Ω ↦ xi i ω * xi j ω) =
        fun ω ↦ ((1 / Real.sqrt (lam i)) * (1 / Real.sqrt (lam j))) *
          ∫ p : D × D,
            ((y ω p.1 - mean p.1) * e i p.1) * ((y ω p.2 - mean p.2) * e j p.2) ∂(μ.prod μ) := by
      ext ω
      simp only [xi, klCoord_apply]
      rw [integral_prod_mul (fun x₁ ↦ (y ω x₁ - mean x₁) * e i x₁)
        (fun x₂ ↦ (y ω x₂ - mean x₂) * e j x₂)]
      ring
    rw [hrew]
    exact hint.const_mul _
  have hcov_xx (x : D) : ∫ ω : Ω, (y ω x - mean x) ^ 2 ∂P = K x x := by
    simpa only [sq] using hcov x x
  have hcross (i : Fin M) (x : D) :
      ∫ ω : Ω, (y ω x - mean x) * xi i ω ∂P = Real.sqrt (lam i) * e i x :=
    integral_centered_mul_klCoord (hlam i) (hcross_int i x) hcov (heig i)
  have hxi_orth (i j : Fin M) : ∫ ω : Ω, xi i ω * xi j ω ∂P = if i = j then 1 else 0 :=
    integral_klCoord_mul_klCoord_eq_kronecker (hlam i) (hlam j) (hcoord_int i j) hcov (heig j)
      (horth i j)
  have he_norm (i : Fin M) : ∫ x : D, (e i x) ^ 2 ∂μ = 1 := by
    have h := horth i i
    simp only [↓reduceIte] at h
    simpa only [sq] using h
  exact integral_integral_sq_sub_klTruncatedField (fun i ↦ (hlam i).le) hy_sq hy_xi hxi_sq
    hcov_xx hcross hxi_orth hK_diag he_sq he_norm

end MeanSquareTruncation

/-! ### Mutual Independence of Standard Normal KL Coordinates -/

section GaussianIndependence

/-- If a zero-mean Gaussian random vector $\Xi : \Omega \to \mathbb{R}^M$ has identity covariance,
then its joint coordinate map $\omega \mapsto (\Xi(\omega)_i)_{i \in \mathrm{Fin}\,M}$ has the
product standard normal law $\bigotimes_{i = 1}^M \mathcal{N}(0, 1)$. -/
theorem hasLaw_klGaussianCoords_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Ξ : Ω → EuclideanSpace ℝ (Fin M)}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω (i : Fin M) ↦ Ξ ω i) (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) P := by
  have hofLp : HasLaw WithLp.ofLp (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) 1) := by
    refine ⟨(by fun_prop : Measurable (WithLp.ofLp :
        EuclideanSpace ℝ (Fin M) → Fin M → ℝ)).aemeasurable, ?_⟩
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((WithLp.ofLp : EuclideanSpace ℝ (Fin M) → Fin M → ℝ) ∘ WithLp.toLp 2) = id := by
      ext x i
      rfl
    rw [hid, Measure.map_id]
    simp only [PiLp.zero_apply]
  exact hofLp.comp hΞ

/-- Each coordinate $\omega \mapsto \Xi(\omega)_i$ of a standard multivariate Gaussian vector has
standard normal law $\mathcal{N}(0, 1)$. -/
theorem hasLaw_klGaussianCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Ξ : Ω → EuclideanSpace ℝ (Fin M)}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 1) P) (i : Fin M) :
    HasLaw (fun ω ↦ Ξ ω i) (gaussianReal 0 1) P := by
  have heval : HasLaw (fun x : EuclideanSpace ℝ (Fin M) ↦ x i) (gaussianReal 0 1)
      (multivariateGaussian 0 1) := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin M)))
      (S := (1 : Matrix (Fin M) (Fin M) ℝ)) Matrix.PosSemidef.one (i := i)
    simpa only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] using hmp.hasLaw
  exact heval.comp hΞ

/-- All coordinates $(\omega \mapsto \Xi(\omega)_i)_{i \in \mathrm{Fin}\,M}$ of a zero-mean
identity-covariance Gaussian random vector are mutually independent (`iIndepFun`). -/
theorem iIndepFun_klGaussianCoords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Ξ : Ω → EuclideanSpace ℝ (Fin M)}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 1) P) :
    iIndepFun (fun i ω ↦ Ξ ω i) P := by
  have : IsProbabilityMeasure P := hΞ.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi (fun i ↦ hasLaw_klGaussianCoord hΞ i)).mpr
    (hasLaw_klGaussianCoords_pi hΞ)

/-- Any two distinct coordinates $i \ne j$ of a zero-mean identity-covariance Gaussian random
vector are independent (`IndepFun`). -/
theorem indepFun_klGaussianCoords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Ξ : Ω → EuclideanSpace ℝ (Fin M)}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 1) P) {i j : Fin M} (hij : i ≠ j) :
    IndepFun (fun ω ↦ Ξ ω i) (fun ω ↦ Ξ ω j) P := by
  let A : Matrix (Fin 1) (Fin M) ℝ := Matrix.of fun _ k ↦ if k = i then 1 else 0
  let B : Matrix (Fin 1) (Fin M) ℝ := Matrix.of fun _ k ↦ if k = j then 1 else 0
  have hcross : A * (1 : Matrix (Fin M) (Fin M) ℝ) * B.transpose = 0 := by
    ext r s
    simp only [A, B, Matrix.mul_one, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · simp [hki]
  have hind := (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    Matrix.PosSemidef.one hΞ A B).mpr hcross
  have hA_eq : (fun ω ↦ Ξ ω i) = fun ω ↦ (A.toEuclideanLin (Ξ ω)) 0 := by
    ext ω
    simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hB_eq : (fun ω ↦ Ξ ω j) = fun ω ↦ (B.toEuclideanLin (Ξ ω)) 0 := by
    ext ω
    simp [B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hA_eq, hB_eq]
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by fun_prop
  exact hind.comp hm hm

end GaussianIndependence

/-! ### 1D and 2D Separable Exponential Covariance Kernel and Tensor Eigenpairs -/

section ExponentialCovariance

/-- One-dimensional exponential covariance kernel $K_1(s, t) = \exp(-|s - t| / l)$. -/
def expCov1D (l s t : ℝ) : ℝ := Real.exp (-|s - t| / l)

/-- Definitional expansion of `expCov1D`. -/
theorem expCov1D_def (l s t : ℝ) : expCov1D l s t = Real.exp (-|s - t| / l) := by rfl

/-- Simp evaluation of `expCov1D`. -/
@[simp, grind =]
theorem expCov1D_apply (l s t : ℝ) : expCov1D l s t = Real.exp (-|s - t| / l) := by rfl

/-- Symmetry of `expCov1D`. -/
theorem expCov1D_symm (l s t : ℝ) : expCov1D l s t = expCov1D l t s := by
  simp only [expCov1D_apply, abs_sub_comm]

/-- Unit diagonal of `expCov1D`. -/
theorem expCov1D_self (l s : ℝ) : expCov1D l s s = 1 := by
  simp [expCov1D_apply]

/-- Strict positivity of `expCov1D`. -/
theorem expCov1D_pos (l s t : ℝ) : 0 < expCov1D l s t :=
  Real.exp_pos _

/-- Upper bound `expCov1D l s t ≤ 1` for positive correlation length `0 < l`. -/
theorem expCov1D_le_one {l : ℝ} (hl : 0 < l) (s t : ℝ) : expCov1D l s t ≤ 1 := by
  rw [expCov1D_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hl.le

/-- Two-dimensional separable exponential covariance kernel:
$K(\mathbf{s}, \mathbf{t}) = \exp(-|s_1 - t_1| / l_1)\,\exp(-|s_2 - t_2| / l_2)$. -/
def expCov2D (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-|s 0 - t 0| / l₁) * Real.exp (-|s 1 - t 1| / l₂)

/-- Definitional expansion of `expCov2D`. -/
theorem expCov2D_def (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    expCov2D l₁ l₂ s t = Real.exp (-|s 0 - t 0| / l₁) * Real.exp (-|s 1 - t 1| / l₂) := by
  rfl

/-- Simp evaluation of `expCov2D`. -/
@[simp, grind =]
theorem expCov2D_apply (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    expCov2D l₁ l₂ s t = Real.exp (-|s 0 - t 0| / l₁) * Real.exp (-|s 1 - t 1| / l₂) := by
  rfl

/-- Factorization of `expCov2D` into 1D exponential covariances. -/
theorem expCov2D_eq_mul_expCov1D (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    expCov2D l₁ l₂ s t = expCov1D l₁ (s 0) (t 0) * expCov1D l₂ (s 1) (t 1) := by
  rfl

/-- Single-exponential form of `expCov2D`:
$\exp(-|s_1 - t_1|/l_1 - |s_2 - t_2|/l_2)$. -/
theorem expCov2D_eq_exp_sub (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    expCov2D l₁ l₂ s t = Real.exp (-|s 0 - t 0| / l₁ - |s 1 - t 1| / l₂) := by
  rw [expCov2D_apply, ← Real.exp_add]
  congr 1
  ring

/-- Symmetry of `expCov2D`. -/
theorem expCov2D_symm (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    expCov2D l₁ l₂ s t = expCov2D l₁ l₂ t s := by
  simp only [expCov2D_apply, abs_sub_comm]

/-- Unit diagonal of `expCov2D`. -/
theorem expCov2D_self (l₁ l₂ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    expCov2D l₁ l₂ s s = 1 := by
  simp [expCov2D_apply]

/-- Strict positivity of `expCov2D`. -/
theorem expCov2D_pos (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    0 < expCov2D l₁ l₂ s t :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Upper bound `expCov2D l₁ l₂ s t ≤ 1` for positive correlation lengths `0 < l₁`, `0 < l₂`. -/
theorem expCov2D_le_one {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (s t : EuclideanSpace ℝ (Fin 2)) : expCov2D l₁ l₂ s t ≤ 1 := by
  rw [expCov2D_eq_mul_expCov1D]
  calc
    expCov1D l₁ (s 0) (t 0) * expCov1D l₂ (s 1) (t 1)
      ≤ 1 * expCov1D l₂ (s 1) (t 1) :=
        mul_le_mul_of_nonneg_right (expCov1D_le_one hl₁ _ _) (expCov1D_pos _ _ _).le
    _ = expCov1D l₂ (s 1) (t 1) := one_mul _
    _ ≤ 1 := expCov1D_le_one hl₂ _ _

/-- Finite-matrix positive semidefiniteness of the 1D exponential covariance kernel for `0 < l`,
proved via Cauchy–Lorentz Fourier inversion (`Fourier.sum_mul_exp_neg_mul_abs_nonneg`). -/
theorem posSemidef_expCov1D {ι : Type*} [Finite ι] {l : ℝ} (hl : 0 < l) (pts : ι → ℝ) :
    (Matrix.of fun i j : ι ↦ expCov1D l (pts i) (pts j)).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun d ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact expCov1D_symm l (pts j) (pts i)
  · have hquad : star d ⬝ᵥ ((Matrix.of fun i j ↦ expCov1D l (pts i) (pts j)) *ᵥ d) =
        ∑ i : ι, ∑ j : ι, d i * d j * Real.exp (-(l⁻¹ * |pts j - pts i|)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [expCov1D_apply, abs_sub_comm (pts i) (pts j), neg_div, div_eq_inv_mul]
      ring
    rw [hquad]
    exact Fourier.sum_mul_exp_neg_mul_abs_nonneg Finset.univ pts d (inv_pos.mpr hl)

/-- Finite-matrix positive semidefiniteness of the 2D separable exponential covariance kernel for
`0 < l₁`, `0 < l₂`, proved as the Hadamard (Schur) product of two 1D positive semidefinite
exponential covariance matrices. -/
theorem posSemidef_expCov2D {ι : Type*} [Finite ι] {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (pts : ι → EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of fun i j : ι ↦ expCov2D l₁ l₂ (pts i) (pts j)).PosSemidef := by
  have hhad : (Matrix.of fun i j : ι ↦ expCov2D l₁ l₂ (pts i) (pts j)) =
      (Matrix.of fun i j : ι ↦ expCov1D l₁ (pts i 0) (pts j 0)) ⊙
        (Matrix.of fun i j : ι ↦ expCov1D l₂ (pts i 1) (pts j 1)) := by
    ext i j
    rfl
  rw [hhad]
  exact (posSemidef_expCov1D hl₁ fun i ↦ pts i 0).hadamard
    (posSemidef_expCov1D hl₂ fun i ↦ pts i 1)

/-- Separable Fubini eigenpair product theorem: if $(\lambda_1, \varphi_1)$ is a pointwise
Fredholm eigenpair of $K_1$ on $(D_1, \mu_1)$ and $(\lambda_2, \varphi_2)$ is a pointwise Fredholm
eigenpair of $K_2$ on $(D_2, \mu_2)$, then $(\lambda_1 \lambda_2, (s_1, s_2) \mapsto
\varphi_1(s_1)\varphi_2(s_2))$ is a pointwise Fredholm eigenpair of the product kernel
$(K_1 \otimes K_2)(s, t) = K_1(s_1, t_1)\,K_2(s_2, t_2)$ on $(D_1 \times D_2, \mu_1 \otimes
\mu_2)$. -/
theorem isPointwiseFredholmEigenpair_prod {D₁ D₂ : Type*} [MeasurableSpace D₁] [MeasurableSpace D₂]
    {μ₁ : Measure D₁} {μ₂ : Measure D₂} [SFinite μ₁] [SFinite μ₂]
    {K₁ : D₁ → D₁ → ℝ} {K₂ : D₂ → D₂ → ℝ} {lam₁ lam₂ : ℝ} {φ₁ : D₁ → ℝ} {φ₂ : D₂ → ℝ}
    (h₁ : IsPointwiseFredholmEigenpair μ₁ K₁ lam₁ φ₁)
    (h₂ : IsPointwiseFredholmEigenpair μ₂ K₂ lam₂ φ₂) :
    IsPointwiseFredholmEigenpair (μ₁.prod μ₂)
      (fun s t ↦ K₁ s.1 t.1 * K₂ s.2 t.2) (lam₁ * lam₂) (fun s ↦ φ₁ s.1 * φ₂ s.2) := by
  intro s
  have hrew : (fun t : D₁ × D₂ ↦ (K₁ s.1 t.1 * K₂ s.2 t.2) * (φ₁ t.1 * φ₂ t.2)) =
      fun t ↦ (K₁ s.1 t.1 * φ₁ t.1) * (K₂ s.2 t.2 * φ₂ t.2) := by
    ext t
    ring
  rw [hrew, integral_prod_mul (fun t₁ ↦ K₁ s.1 t₁ * φ₁ t₁) (fun t₂ ↦ K₂ s.2 t₂ * φ₂ t₂),
    h₁ s.1, h₂ s.2]
  ring

/-- Inner-product / orthogonality factorization for tensor-product functions on product spaces. -/
theorem integral_prod_mul_tensor {D₁ D₂ : Type*} [MeasurableSpace D₁] [MeasurableSpace D₂]
    (μ₁ : Measure D₁) (μ₂ : Measure D₂) [SFinite μ₁] [SFinite μ₂]
    (φ₁ ψ₁ : D₁ → ℝ) (φ₂ ψ₂ : D₂ → ℝ) :
    ∫ p : D₁ × D₂, (φ₁ p.1 * φ₂ p.2) * (ψ₁ p.1 * ψ₂ p.2) ∂(μ₁.prod μ₂) =
      (∫ x₁ : D₁, φ₁ x₁ * ψ₁ x₁ ∂μ₁) * (∫ x₂ : D₂, φ₂ x₂ * ψ₂ x₂ ∂μ₂) := by
  have hrew : (fun p : D₁ × D₂ ↦ (φ₁ p.1 * φ₂ p.2) * (ψ₁ p.1 * ψ₂ p.2)) =
      fun p ↦ (φ₁ p.1 * ψ₁ p.1) * (φ₂ p.2 * ψ₂ p.2) := by
    ext p
    ring
  rw [hrew, integral_prod_mul (fun x₁ ↦ φ₁ x₁ * ψ₁ x₁) (fun x₂ ↦ φ₂ x₂ * ψ₂ x₂)]

/-- Analytical 1D Fredholm eigenpair identity for `expCov1D` on $[-a, a]$:
whenever $l \omega \sin(\omega a) = \cos(\omega a)$ ($a > 0$, $l \ne 0$), $\cos(\omega s)$ is an
exact eigenfunction with eigenvalue $2l / (1 + l^2 \omega^2)$ for every $s \in [-a, a]$. -/
theorem intervalIntegral_expCov1D_mul_cos {a l ω : ℝ} (hl : l ≠ 0)
    (hfreq : l * ω * Real.sin (ω * a) = Real.cos (ω * a))
    {s : ℝ} (hs : s ∈ Set.Icc (-a) a) :
    ∫ t in (-a)..a, expCov1D l s t * Real.cos (ω * t) =
      (2 * l / (1 + l ^ 2 * ω ^ 2)) * Real.cos (ω * s) := by
  set C : ℝ := l / (1 + l ^ 2 * ω ^ 2)
  have hden : 1 + l ^ 2 * ω ^ 2 ≠ 0 := by positivity
  let F₁ : ℝ → ℝ := fun t ↦
    C * Real.exp ((t - s) / l) * (Real.cos (ω * t) + l * ω * Real.sin (ω * t))
  let F₂ : ℝ → ℝ := fun t ↦
    C * Real.exp ((s - t) / l) * (-Real.cos (ω * t) + l * ω * Real.sin (ω * t))
  have hF₁_deriv (t : ℝ) : HasDerivAt F₁ (Real.exp ((t - s) / l) * Real.cos (ω * t)) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - s) / l) (1 / l) t := by
      simpa using ((hasDerivAt_id t).sub_const s).div_const l
    have hlin2 : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have htrig : HasDerivAt (fun u : ℝ ↦ Real.cos (ω * u) + l * ω * Real.sin (ω * u))
        (-Real.sin (ω * t) * ω + l * ω * (Real.cos (ω * t) * ω)) t :=
      (hlin2.cos).add ((hlin2.sin).const_mul (l * ω))
    convert ((hlin.exp).const_mul C).mul htrig using 1
    dsimp only [C]; field_simp [hl, hden]; ring
  have hF₂_deriv (t : ℝ) : HasDerivAt F₂ (Real.exp ((s - t) / l) * Real.cos (ω * t)) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (s - u) / l) (-1 / l) t := by
      simpa using ((hasDerivAt_id t).const_sub s).div_const l
    have hlin2 : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have htrig : HasDerivAt (fun u : ℝ ↦ -Real.cos (ω * u) + l * ω * Real.sin (ω * u))
        (-(-Real.sin (ω * t) * ω) + l * ω * (Real.cos (ω * t) * ω)) t :=
      (hlin2.cos.neg).add ((hlin2.sin).const_mul (l * ω))
    convert ((hlin.exp).const_mul C).mul htrig using 1
    dsimp only [C]; field_simp [hl, hden]; ring
  have hcont : Continuous (fun t : ℝ ↦ expCov1D l s t * Real.cos (ω * t)) := by
    simp only [expCov1D_apply]; fun_prop
  have hI₁ : ∫ t in (-a)..s, expCov1D l s t * Real.cos (ω * t) = F₁ s - F₁ (-a) := by
    have hcongr : ∫ t in (-a)..s, expCov1D l s t * Real.cos (ω * t) =
        ∫ t in (-a)..s, Real.exp ((t - s) / l) * Real.cos (ω * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hs.1] at ht
        rw [expCov1D_apply, abs_of_nonneg (sub_nonneg.mpr ht.2)]; ring_nf
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF₁_deriv t)
      (Continuous.intervalIntegrable (by fun_prop) (-a) s)
  have hI₂ : ∫ t in s..a, expCov1D l s t * Real.cos (ω * t) = F₂ a - F₂ s := by
    have hcongr : ∫ t in s..a, expCov1D l s t * Real.cos (ω * t) =
        ∫ t in s..a, Real.exp ((s - t) / l) * Real.cos (ω * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hs.2] at ht
        rw [expCov1D_apply, abs_of_nonpos (sub_nonpos.mpr ht.1)]; ring_nf
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF₂_deriv t)
      (Continuous.intervalIntegrable (by fun_prop) s a)
  have hF₁_neg_a : F₁ (-a) = 0 := by
    simp only [F₁, mul_neg, Real.cos_neg, Real.sin_neg]
    rw [show Real.cos (ω * a) + -(l * ω * Real.sin (ω * a)) = 0 by linarith [hfreq], mul_zero]
  have hF₂_a : F₂ a = 0 := by
    simp only [F₂]
    rw [show -Real.cos (ω * a) + l * ω * Real.sin (ω * a) = 0 by linarith [hfreq], mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-a) s) (hcont.intervalIntegrable s a),
    hI₁, hI₂, hF₁_neg_a, hF₂_a]
  simp only [F₁, F₂, sub_self, zero_div, Real.exp_zero, mul_one, sub_zero, zero_sub]
  dsimp only [C]; ring

/-- Existence of a fundamental eigenfrequency $\omega \in (0, \pi / (2a))$ solving
$l \omega \sin(\omega a) = \cos(\omega a)$ for any $a > 0$ and $l > 0$, yielding a strictly positive
1D exponential covariance eigenvalue. -/
theorem exists_expCov1D_cos_eigenfreq {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    ∃ ω ∈ Set.Ioo 0 (Real.pi / (2 * a)),
      l * ω * Real.sin (ω * a) = Real.cos (ω * a) ∧
      0 < 2 * l / (1 + l ^ 2 * ω ^ 2) := by
  let g : ℝ → ℝ := fun ω ↦ l * ω * Real.sin (ω * a) - Real.cos (ω * a)
  have hg_cont : Continuous g := by fun_prop
  have hb_pos : 0 < Real.pi / (2 * a) := div_pos Real.pi_pos (by positivity)
  have hg0 : g 0 < 0 := by
    simp [g]
  have hg_end : 0 < g (Real.pi / (2 * a)) := by
    have harg : Real.pi / (2 * a) * a = Real.pi / 2 := by
      field_simp [ha.ne']
    simp only [g, harg, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, sub_zero]
    positivity
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 0) (g (Real.pi / (2 * a))) := ⟨hg0, hg_end⟩
  obtain ⟨ω, hω_mem, hω_eq⟩ := intermediate_value_Ioo hb_pos.le hg_cont.continuousOn hmem
  refine ⟨ω, hω_mem, sub_eq_zero.mp hω_eq, ?_⟩
  positivity

end ExponentialCovariance

/-! ### Source Erratum Counterexample for First Line of `e:covariance` -/

section CovarianceErratum

/-- Literal expression on the first line of the covariance equation in the source paper:
$K_{\mathrm{err}}(\mathbf{s}, \mathbf{t})
  = \exp\!\left(\frac{-|s_1 - t_1|}{l_1} \times \frac{-|s_2 - t_2|}{l_2}\right)$. -/
def expCov2DLiteralLine1 (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp ((-|s 0 - t 0| / l₁) * (-|s 1 - t 1| / l₂))

/-- Definitional expansion of `expCov2DLiteralLine1`. -/
theorem expCov2DLiteralLine1_def (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    expCov2DLiteralLine1 l₁ l₂ s t = Real.exp ((-|s 0 - t 0| / l₁) * (-|s 1 - t 1| / l₂)) := by
  rfl

/-- Simp evaluation of `expCov2DLiteralLine1`. -/
@[simp, grind =]
theorem expCov2DLiteralLine1_apply (l₁ l₂ : ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    expCov2DLiteralLine1 l₁ l₂ s t = Real.exp ((-|s 0 - t 0| / l₁) * (-|s 1 - t 1| / l₂)) := by
  rfl

/-- On points $\mathbf{s} = (0, 0)$ and $\mathbf{t} = (1, 1)$ inside the benchmark domain
$[0, 60] \times [0, 20]$, the literal first-line expression exceeds $1$ whereas `expCov2D` is
strictly less than $1$, so the two lines are unequal for all $l_1, l_2 > 0$. -/
theorem expCov2DLiteralLine1_ne_expCov2D {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    let s : EuclideanSpace ℝ (Fin 2) := 0
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    s 0 ∈ Set.Icc (0 : ℝ) 60 ∧ s 1 ∈ Set.Icc (0 : ℝ) 20 ∧
      t 0 ∈ Set.Icc (0 : ℝ) 60 ∧ t 1 ∈ Set.Icc (0 : ℝ) 20 ∧
      1 < expCov2DLiteralLine1 l₁ l₂ s t ∧
      expCov2D l₁ l₂ s t < 1 ∧
      expCov2DLiteralLine1 l₁ l₂ s t ≠ expCov2D l₁ l₂ s t := by
  intro s t
  have hs0 : s 0 ∈ Set.Icc (0 : ℝ) 60 := by simp [s]
  have hs1 : s 1 ∈ Set.Icc (0 : ℝ) 20 := by simp [s]
  have ht0 : t 0 ∈ Set.Icc (0 : ℝ) 60 := by simp [t]
  have ht1 : t 1 ∈ Set.Icc (0 : ℝ) 20 := by simp [t]
  have h1 : 1 < expCov2DLiteralLine1 l₁ l₂ s t := by
    simp only [expCov2DLiteralLine1_apply, s, t, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, abs_neg, abs_one, Real.one_lt_exp_iff]
    rw [show (-(1 : ℝ) / l₁) * (-(1 : ℝ) / l₂) = (l₁ * l₂)⁻¹ by ring]
    positivity
  have h2 : expCov2D l₁ l₂ s t < 1 := by
    rw [expCov2D_eq_exp_sub]
    simp only [s, t, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_sub, abs_neg, abs_one, Real.exp_lt_one_iff]
    have ha : 0 < 1 / l₁ := by positivity
    have hb : 0 < 1 / l₂ := by positivity
    rw [neg_div]
    linarith
  exact ⟨hs0, hs1, ht0, ht1, h1, h2, ne_of_gt (h2.trans h1)⟩

/-- Any $2 \times 2$ real positive semidefinite matrix with unit diagonal satisfies $M_{01} \le 1$.
-/
theorem offDiag_le_one_of_posSemidef_unitDiag {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (h00 : M 0 0 = 1) (h11 : M 1 1 = 1) :
    M 0 1 ≤ 1 := by
  have hsymm : M 1 0 = M 0 1 := by
    symm
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.1 1) 0
  have hq := hM.dotProduct_mulVec_nonneg ![1, -1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11, hsymm] at hq
  linarith

/-- For any positive correlation lengths $l_1, l_2 > 0$ (and in particular the benchmark values
$l_1 = l_2 = 0.6$), the $2 \times 2$ evaluation matrix of `expCov2DLiteralLine1` on
$\mathbf{x}_0 = (0, 0), \mathbf{x}_1 = (1, 1) \in [0, 60] \times [0, 20]$ fails positive
semidefiniteness, with quadratic form $2 - 2\exp(1/(l_1 l_2)) < 0$ at $v = (1, -1)$. -/
theorem not_posSemidef_expCov2DLiteralLine1 {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    let pts : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ expCov2DLiteralLine1 l₁ l₂ (pts i) (pts j)
    (∀ i : Fin 2, pts i 0 ∈ Set.Icc (0 : ℝ) 60 ∧ pts i 1 ∈ Set.Icc (0 : ℝ) 20) ∧
      (![(1 : ℝ), -1] ⬝ᵥ (M *ᵥ ![1, -1]) = 2 - 2 * Real.exp (1 / (l₁ * l₂))) ∧
      (![(1 : ℝ), -1] ⬝ᵥ (M *ᵥ ![1, -1]) < 0) ∧
      ¬ M.PosSemidef := by
  intro pts M
  have hdom : ∀ i : Fin 2, pts i 0 ∈ Set.Icc (0 : ℝ) 60 ∧ pts i 1 ∈ Set.Icc (0 : ℝ) 20 := by
    intro i
    fin_cases i <;> simp [pts]
  have h00 : M 0 0 = 1 := by simp [M, pts, expCov2DLiteralLine1_apply]
  have h11 : M 1 1 = 1 := by simp [M, pts, expCov2DLiteralLine1_apply]
  have h01 : M 0 1 = Real.exp (1 / (l₁ * l₂)) := by
    simp only [M, Matrix.of_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      expCov2DLiteralLine1_apply, PiLp.zero_apply, WithLp.ofLp_toLp, zero_sub, abs_neg, abs_one]
    congr 1; ring
  have h10 : M 1 0 = Real.exp (1 / (l₁ * l₂)) := by
    simp only [M, Matrix.of_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      expCov2DLiteralLine1_apply, PiLp.zero_apply, WithLp.ofLp_toLp, sub_zero, abs_one]
    congr 1; ring
  have hquad : ![(1 : ℝ), -1] ⬝ᵥ (M *ᵥ ![1, -1]) = 2 - 2 * Real.exp (1 / (l₁ * l₂)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h00, h11, h01, h10]; ring
  have hlt : ![(1 : ℝ), -1] ⬝ᵥ (M *ᵥ ![1, -1]) < 0 := by
    rw [hquad]
    have hexp : 1 < Real.exp (1 / (l₁ * l₂)) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have hnot : ¬ M.PosSemidef := by
    intro hpsd
    have hge : 0 ≤ ![(1 : ℝ), -1] ⬝ᵥ (M *ᵥ ![1, -1]) := by
      simpa only [Pi.star_def, RCLike.star_def, conj_trivial] using
        hpsd.dotProduct_mulVec_nonneg ![1, -1]
    linarith
  exact ⟨hdom, hquad, hlt, hnot⟩

/-- Benchmark specialization ($l_1 = l_2 = 3 / 5$) of the `expCov2DLiteralLine1` discrepancy and
failure of positive semidefiniteness on $[0, 60] \times [0, 20]$. -/
theorem expCov2DLiteralLine1_benchmark_discrepancy :
    let pts : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ expCov2DLiteralLine1 (3 / 5) (3 / 5) (pts i) (pts j)
    expCov2DLiteralLine1 (3 / 5) (3 / 5) (pts 0) (pts 1) ≠
        expCov2D (3 / 5) (3 / 5) (pts 0) (pts 1) ∧
      ¬ M.PosSemidef := by
  have hl : (0 : ℝ) < 3 / 5 := by norm_num
  have hne := expCov2DLiteralLine1_ne_expCov2D hl hl
  have hpsd := not_posSemidef_expCov2DLiteralLine1 hl hl
  exact ⟨hne.2.2.2.2.2.2, hpsd.2.2.2⟩

end CovarianceErratum

end Papers.arxiv_2112_14802

end
