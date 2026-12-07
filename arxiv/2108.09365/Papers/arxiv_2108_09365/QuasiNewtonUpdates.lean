module

/- Source paper attribution (adapted work):
Title: L-DQN: An Asynchronous Limited-Memory Distributed Quasi-Newton Method
Authors: Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, Mert Gürbüzbalaban
Source: arXiv:2108.09365 (arXiv:2108.09365v2), https://arxiv.org/abs/2108.09365
Copyright: Copyright (c) 2021 the author(s)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.LBFGS
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Quasi-Newton, Limited-Memory, and Master SMW Updates for L-DQN

Matrix-theoretic, differential-calculus, and Sherman–Morrison–Woodbury foundations for the
Limited-Memory Distributed Quasi-Newton (L-DQN) method on `EuclideanSpace ℝ (Fin d)`:

* **Finite-sum empirical risk objective**: `Papers.arxiv_2108_09365.avgObjective` and first-order
  optimality `Papers.arxiv_2108_09365.sum_gradient_eq_zero_of_isMinOn`.
* **Euclidean Hessian and average Hessian**: `Papers.arxiv_2108_09365.hessianMatrix`,
  `Papers.arxiv_2108_09365.avgHessian`, symmetry, continuity, the fundamental-theorem secant
  identity
  `Papers.arxiv_2108_09365.gradient_sub_eq_toEuclideanCLM_avgHessian`, and quadratic-form
  integration
  `Papers.arxiv_2108_09365.dotProduct_avgHessian_mulVec`.
* **BFGS / L-BFGS memory updates**: `Papers.arxiv_2108_09365.ldqnPairUpdate`,
  `Papers.arxiv_2108_09365.ldqnLBFGSMatrix`, `Papers.arxiv_2108_09365.ldqnLBFGS` (Algorithm 1),
  `Papers.arxiv_2108_09365.ldqnMemoryFrom`, and the bridge to `Optimization.lbfgsInvMatrix`.
* **Master Sherman–Morrison–Woodbury updates**: `Papers.arxiv_2108_09365.smwStepOne`,
  `Papers.arxiv_2108_09365.smwStepTwo`, and
  `Papers.arxiv_2108_09365.inv_ldqn_rankTwo_eq_smwStepTwo`.
* **Master iterate and residual identity**: `Papers.arxiv_2108_09365.ldqnMasterStep`,
  `Papers.arxiv_2108_09365.ldqnMasterStep_update_eq`,
  `Papers.arxiv_2108_09365.ldqnMasterStep_sub_eq`, and
  `Papers.arxiv_2108_09365.ldqnMasterStep_sub_eq_of_isMinOn`.

## Source correspondence

Anchored to `arXiv:2108.09365v2`:
* `Introduction.tex` (``): `avgObjective`,
  `sum_gradient_eq_zero_of_isMinOn`.
* `LDQN.tex` (``, ``,
  ``): `ldqnPairUpdate`, `ldqnLBFGSMatrix`, `ldqnLBFGS`,
  `ldqnMemoryFrom`, `ldqnLBFGSMatrix_ldqnMemoryFrom_posDef_and_inv`.
* `LDQN.tex` (``, ``): `smwStepOne`, `smwStepTwo`,
  `inv_ldqn_rankTwo_eq_smwStepTwo`.
* `LDQN.tex` (``, ``) and
  `Appendix.tex`: `hessianMatrix`, `avgHessian`, `gradient_sub_eq_toEuclideanCLM_avgHessian`,
  `dotProduct_avgHessian_mulVec`, `ldqnMasterStep`, `ldqnMasterStep_update_eq`,
  `ldqnMasterStep_sub_eq`, `ldqnMasterStep_sub_eq_of_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2108_09365

/-! ### 1. Finite-Sum ERM Objective -/

section Objective

/-- Finite-sum empirical risk objective `(1 / n) * ∑ i : Fin n, f i x` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def avgObjective {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Definitional formula for `Papers.arxiv_2108_09365.avgObjective`. -/
theorem avgObjective_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    avgObjective f = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

@[simp, grind =]
theorem avgObjective_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    avgObjective f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

/-- First-order optimality condition for the finite-sum empirical risk objective: at a global
minimizer `xStar` with `0 < n` and differentiable components `f i`, the sum of component gradients
vanishes. -/
theorem sum_gradient_eq_zero_of_isMinOn {n d : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (f i) xStar)
    (hmin : IsMinOn (avgObjective f) Set.univ xStar) :
    ∑ i : Fin n, gradient (f i) xStar = 0 := by
  have hloc : IsLocalMin (avgObjective f) xStar :=
    Filter.Eventually.of_forall fun y ↦ hmin (Set.mem_univ y)
  have hsum_fd : HasFDerivAt (fun x ↦ ∑ i : Fin n, f i x)
      (∑ i : Fin n, fderiv ℝ (f i) xStar) xStar :=
    HasFDerivAt.fun_sum fun i _ ↦ (hdiff i).hasFDerivAt
  have havg_fd : HasFDerivAt (avgObjective f)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) xStar) xStar := by
    have hsm : ((n : ℝ)⁻¹ • fun x ↦ ∑ i : Fin n, f i x) = avgObjective f :=
      funext fun x ↦ smul_eq_mul _ _
    exact hsm ▸ hsum_fd.const_smul (n : ℝ)⁻¹
  have hzero : (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) xStar = 0 :=
    hloc.hasFDerivAt_eq_zero havg_fd
  have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hsum_zero : ∑ i : Fin n, fderiv ℝ (f i) xStar = 0 :=
    (smul_eq_zero.mp hzero).resolve_left hinv_ne
  have hdual := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm hsum_zero
  rw [map_sum, map_zero] at hdual
  refine Eq.trans ?_ hdual
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← toDual_gradient (𝕜 := ℝ), LinearIsometryEquiv.symm_apply_apply]

end Objective

/-! ### 2. Euclidean Hessian and Average Hessian -/

section Hessian

private lemma inner_single_toEuclideanCLM_single {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ),
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      A i j := by
  rw [Matrix.inner_toEuclideanCLM, EuclideanSpace.single, PiLp.ofLp_single, PiLp.ofLp_single,
    mulVec_single_one, single_dotProduct, one_mul]
  rfl

/-- Coordinate Hessian matrix of `g : EuclideanSpace ℝ (Fin d) → ℝ` at `x`, obtained via
`(Matrix.toEuclideanCLM).symm (fderiv ℝ (gradient g) x)`. -/
noncomputable def hessianMatrix {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ (gradient g) x)

/-- Definitional formula for `Papers.arxiv_2108_09365.hessianMatrix`. -/
theorem hessianMatrix_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix g x =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ (gradient g) x) := rfl

@[simp, grind =]
theorem toEuclideanCLM_hessianMatrix {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix g x) =
      fderiv ℝ (gradient g) x :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply _

private lemma isSymmetric_fderiv_gradient {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    ((fderiv ℝ (gradient g) x : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := by
  have hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    Filter.Eventually.of_forall fun y ↦ (hg.differentiable (by decide)).differentiableAt
  have hgrad_diff : DifferentiableAt ℝ (gradient g) x :=
    ((hg.gradient_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient hg1 hgrad_diff.hasFDerivAt

/-- Symmetry of the coordinate Hessian matrix `Papers.arxiv_2108_09365.hessianMatrix` for `C²`
functions. -/
theorem isSymm_hessianMatrix {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) : (hessianMatrix g x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, ← inner_single_toEuclideanCLM_single (hessianMatrix g x) j i,
    ← inner_single_toEuclideanCLM_single (hessianMatrix g x) i j, toEuclideanCLM_hessianMatrix]
  conv_lhs => rw [real_inner_comm]
  exact isSymmetric_fderiv_gradient hg x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Hermitian property of `Papers.arxiv_2108_09365.hessianMatrix` over `ℝ` for `C²` functions. -/
theorem isHermitian_hessianMatrix {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix g x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix hg x)

/-- Continuity of `Papers.arxiv_2108_09365.hessianMatrix` for `C²` functions. -/
theorem continuous_hessianMatrix {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) : Continuous (hessianMatrix g) :=
  Matrix.continuous_toEuclideanCLM_symm.comp
    ((hg.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)

/-- Average Hessian matrix along the segment from `x₀` to `x₁`, defined by integrating
`fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀))` over `τ ∈ [0, 1]`. -/
noncomputable def avgHessian {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
    (∫ τ in (0 : ℝ)..1, fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀)))

/-- Definitional formula for `Papers.arxiv_2108_09365.avgHessian`. -/
theorem avgHessian_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    avgHessian g x₀ x₁ =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
        (∫ τ in (0 : ℝ)..1, fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀))) := rfl

@[simp, grind =]
theorem toEuclideanCLM_avgHessian {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (avgHessian g x₀ x₁) =
      ∫ τ in (0 : ℝ)..1, fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀)) :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply _

/-- The average Hessian from `x` to `x` equals the pointwise Hessian at `x`. -/
theorem avgHessian_self {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    avgHessian g x x = hessianMatrix g x := by
  have hconst : (fun τ : ℝ ↦ fderiv ℝ (gradient g) (x + τ • (x - x))) =
      fun _ ↦ fderiv ℝ (gradient g) x := by
    ext τ
    simp
  rw [avgHessian_def, hconst, intervalIntegral.integral_const, sub_zero, one_smul,
    hessianMatrix_def]

private lemma continuous_fderiv_gradient_line {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun τ : ℝ ↦ fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀))) :=
  ((hg.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).comp
    (continuous_const.add (continuous_id.smul continuous_const))

private lemma intervalIntegrable_fderiv_gradient_line {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable
      (fun τ : ℝ ↦ fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀)))
      MeasureTheory.volume 0 1 :=
  (continuous_fderiv_gradient_line hg x₀ x₁).intervalIntegrable 0 1

private lemma intervalIntegrable_fderiv_gradient_line_apply {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (x₀ x₁ v : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable
      (fun τ : ℝ ↦ fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀)) v)
      MeasureTheory.volume 0 1 :=
  ((continuous_fderiv_gradient_line hg x₀ x₁).clm_apply continuous_const).intervalIntegrable 0 1

/-- Symmetry of the average Hessian `Papers.arxiv_2108_09365.avgHessian` for `C²` functions. -/
theorem isSymm_avgHessian {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    (avgHessian g x₀ x₁).IsSymm := by
  have hint := intervalIntegrable_fderiv_gradient_line hg x₀ x₁
  ext i j
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  rw [Matrix.transpose_apply,
    ← inner_single_toEuclideanCLM_single (avgHessian g x₀ x₁) j i,
    ← inner_single_toEuclideanCLM_single (avgHessian g x₀ x₁) i j,
    toEuclideanCLM_avgHessian]
  change ⟪ej, (∫ τ in (0 : ℝ)..1, fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀))) ei⟫_ℝ =
    ⟪ei, (∫ τ in (0 : ℝ)..1, fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀))) ej⟫_ℝ
  rw [ContinuousLinearMap.intervalIntegral_apply hint ei,
    ContinuousLinearMap.intervalIntegral_apply hint ej]
  have hint_ei := intervalIntegrable_fderiv_gradient_line_apply hg x₀ x₁ ei
  have hint_ej := intervalIntegrable_fderiv_gradient_line_apply hg x₀ x₁ ej
  change (innerSL ℝ ej) (∫ τ in (0 : ℝ)..1, fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀)) ei) =
    (innerSL ℝ ei) (∫ τ in (0 : ℝ)..1, fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀)) ej)
  rw [← (innerSL ℝ ej).intervalIntegral_comp_comm hint_ei,
    ← (innerSL ℝ ei).intervalIntegral_comp_comm hint_ej]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [innerSL_apply_apply]
  conv_lhs => rw [real_inner_comm]
  exact isSymmetric_fderiv_gradient hg (x₀ + τ • (x₁ - x₀)) ei ej

/-- Hermitian property of `Papers.arxiv_2108_09365.avgHessian` over `ℝ` for `C²` functions. -/
theorem isHermitian_avgHessian {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    (avgHessian g x₀ x₁).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_avgHessian hg x₀ x₁)

/-- Fundamental theorem of calculus for gradients along a segment: for `C²` functions `g`,
`gradient g x₁ - gradient g x₀ = Matrix.toEuclideanCLM (avgHessian g x₀ x₁) (x₁ - x₀)`. -/
theorem gradient_sub_eq_toEuclideanCLM_avgHessian {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    gradient g x₁ - gradient g x₀ =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (avgHessian g x₀ x₁) (x₁ - x₀) := by
  have hint := intervalIntegrable_fderiv_gradient_line hg x₀ x₁
  have hline_eq : (fun τ : ℝ ↦ x₀ + τ • (x₁ - x₀)) = AffineMap.lineMap x₀ x₁ := by
    ext τ i
    simp [AffineMap.lineMap_apply_module, sub_smul, add_comm]
    ring
  have hgrad_diff : Differentiable ℝ (gradient g) :=
    (hg.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ gradient g (x₀ + t • (x₁ - x₀)))
        (fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀)) (x₁ - x₀)) τ := by
    intro τ _
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x₁ - x₀)) (x₁ - x₀) τ := by
      rw [hline_eq]
      exact AffineMap.hasDerivAt_lineMap
    exact (hgrad_diff (x₀ + τ • (x₁ - x₀))).hasFDerivAt.comp_hasDerivAt τ hline
  have hint_dir := intervalIntegrable_fderiv_gradient_line_apply hg x₀ x₁ (x₁ - x₀)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_dir
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hftc
  rw [toEuclideanCLM_avgHessian, ContinuousLinearMap.intervalIntegral_apply hint (x₁ - x₀),
    hftc]

/-- Quadratic form of the average Hessian equals the segment integral of quadratic forms of the
pointwise Hessian matrix. -/
theorem dotProduct_avgHessian_mulVec {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    v ⬝ᵥ (avgHessian g x₀ x₁ *ᵥ v) =
      ∫ τ in (0 : ℝ)..1, v ⬝ᵥ (hessianMatrix g (x₀ + τ • (x₁ - x₀)) *ᵥ v) := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hint := intervalIntegrable_fderiv_gradient_line hg x₀ x₁
  have hint_u := intervalIntegrable_fderiv_gradient_line_apply hg x₀ x₁ u
  have h1 : v ⬝ᵥ (avgHessian g x₀ x₁ *ᵥ v) =
      ⟪u, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (avgHessian g x₀ x₁) u⟫_ℝ := by
    rw [Matrix.inner_toEuclideanCLM]
  rw [h1, toEuclideanCLM_avgHessian, ContinuousLinearMap.intervalIntegral_apply hint u]
  change (innerSL ℝ u)
      (∫ τ in (0 : ℝ)..1, fderiv ℝ (gradient g) (x₀ + τ • (x₁ - x₀)) u) = _
  rw [← (innerSL ℝ u).intervalIntegral_comp_comm hint_u]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [innerSL_apply_apply, ← toEuclideanCLM_hessianMatrix, Matrix.inner_toEuclideanCLM]

end Hessian

/-! ### 3. BFGS and Limited-Memory L-DQN Updates -/

section LBFGSUpdates

/-- Rank-two L-DQN Hessian update `B + (1 / α) • y ⊗ y - (1 / β) • q ⊗ q`. -/
noncomputable def ldqnPairUpdate {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (y q : Fin d → ℝ) (α β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  B + (1 / α) • Matrix.vecMulVec y y - (1 / β) • Matrix.vecMulVec q q

/-- Definitional formula for `Papers.arxiv_2108_09365.ldqnPairUpdate`. -/
theorem ldqnPairUpdate_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (y q : Fin d → ℝ) (α β : ℝ) :
    ldqnPairUpdate B y q α β =
      B + (1 / α) • Matrix.vecMulVec y y - (1 / β) • Matrix.vecMulVec q q := rfl

@[simp, grind =]
theorem ldqnPairUpdate_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (y q : Fin d → ℝ) (α β : ℝ) (i j : Fin d) :
    ldqnPairUpdate B y q α β i j =
      B i j + (1 / α) * (y i * y j) - (1 / β) * (q i * q j) := rfl

/-- Symmetry preservation of `Papers.arxiv_2108_09365.ldqnPairUpdate`. -/
theorem isSymm_ldqnPairUpdate {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (y q : Fin d → ℝ) (α β : ℝ) : (ldqnPairUpdate B y q α β).IsSymm :=
  IsSymm.ext fun i j ↦ by simp only [ldqnPairUpdate_apply, hB.apply]; ring

/-- Exact identification between `Papers.arxiv_2108_09365.ldqnPairUpdate` and
`Optimization.bfgsUpdate B s y` when `q = B *ᵥ s`, `α = y ⬝ᵥ s`, and `β = s ⬝ᵥ q`. -/
theorem ldqnPairUpdate_eq_bfgsUpdate {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s y q : Fin d → ℝ) (α β : ℝ) (hq : q = B *ᵥ s) (hα : α = y ⬝ᵥ s)
    (hβ : β = s ⬝ᵥ q) :
    ldqnPairUpdate B y q α β = Optimization.bfgsUpdate B s y := by
  subst hq hα hβ
  ext i j
  rw [ldqnPairUpdate_apply, Optimization.bfgsUpdate_apply]
  ring

private lemma foldl_ldqnPairUpdate_add {d : ℕ}
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ))
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    mem.foldl (fun M t ↦ ldqnPairUpdate M t.1 t.2.1 t.2.2.1 t.2.2.2) (A + B) =
      mem.foldl (fun M t ↦ ldqnPairUpdate M t.1 t.2.1 t.2.2.1 t.2.2.2) A + B := by
  induction mem generalizing A with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons]
    have hstep : ldqnPairUpdate (A + B) t.1 t.2.1 t.2.2.1 t.2.2.2 =
        ldqnPairUpdate A t.1 t.2.1 t.2.2.1 t.2.2.2 + B := by
      ext i j
      simp only [ldqnPairUpdate_apply, Matrix.add_apply]
      ring
    rw [hstep, ih]

/-- Dense limited-memory L-DQN Hessian approximation formed by folding
`Papers.arxiv_2108_09365.ldqnPairUpdate` over stored tuples `(y, q, α, β)` starting from `γ • 1`.
-/
noncomputable def ldqnLBFGSMatrix {d : ℕ} (γ : ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  mem.foldl (fun B t ↦ ldqnPairUpdate B t.1 t.2.1 t.2.2.1 t.2.2.2) (γ • 1)

/-- Definitional formula for `Papers.arxiv_2108_09365.ldqnLBFGSMatrix`. -/
theorem ldqnLBFGSMatrix_def {d : ℕ} (γ : ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) :
    ldqnLBFGSMatrix γ mem =
      mem.foldl (fun B t ↦ ldqnPairUpdate B t.1 t.2.1 t.2.2.1 t.2.2.2) (γ • 1) := rfl

@[simp, grind =]
theorem ldqnLBFGSMatrix_nil {d : ℕ} (γ : ℝ) :
    ldqnLBFGSMatrix (d := d) γ [] = γ • 1 := rfl

@[simp, grind =]
theorem ldqnLBFGSMatrix_cons {d : ℕ} (γ : ℝ)
    (t : (Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) :
    ldqnLBFGSMatrix γ (t :: mem) =
      ldqnPairUpdate (ldqnLBFGSMatrix γ mem) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  rw [ldqnLBFGSMatrix_def, List.foldl_cons]
  have h1 : ldqnPairUpdate (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) t.1 t.2.1 t.2.2.1 t.2.2.2 =
      γ • 1 + ((1 / t.2.2.1) • Matrix.vecMulVec t.1 t.1 -
        (1 / t.2.2.2) • Matrix.vecMulVec t.2.1 t.2.1) := by
    rw [ldqnPairUpdate_def, add_sub_assoc]
  rw [h1, foldl_ldqnPairUpdate_add, ← ldqnLBFGSMatrix_def, ldqnPairUpdate_def, add_sub_assoc]

/-- Appending a tuple `(y, q, α, β)` at the end of `mem` applies `ldqnPairUpdate` at the end. -/
theorem ldqnLBFGSMatrix_append_singleton {d : ℕ} (γ : ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ))
    (t : (Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ) :
    ldqnLBFGSMatrix γ (mem ++ [t]) =
      ldqnPairUpdate (ldqnLBFGSMatrix γ mem) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  rw [ldqnLBFGSMatrix_def, List.foldl_concat, ← ldqnLBFGSMatrix_def]

/-- Symmetry preservation of `Papers.arxiv_2108_09365.ldqnLBFGSMatrix`. -/
theorem isSymm_ldqnLBFGSMatrix {d : ℕ} (γ : ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) :
    (ldqnLBFGSMatrix γ mem).IsSymm := by
  induction mem with
  | nil => simp [Matrix.IsSymm, Matrix.transpose_smul]
  | cons t rest ih =>
    rw [ldqnLBFGSMatrix_cons]
    exact isSymm_ldqnPairUpdate ih t.1 t.2.1 t.2.2.1 t.2.2.2

private lemma foldl_ldqnLBFGS_add {d : ℕ}
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) (x a b : Fin d → ℝ) :
    mem.foldl
        (fun u t ↦ u + ((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 - ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1)
        (a + b) =
      mem.foldl
        (fun u t ↦ u + ((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 - ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1)
        a + b := by
  induction mem generalizing a with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons]
    have hstep : a + b + ((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 - ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1 =
        (a + ((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 - ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1) + b := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hstep, ih]

/-- Matrix-free L-DQN Hessian-vector product loop (Algorithm 1): initializes `u = γ • x` and
accumulates `u + ((y ⬝ᵥ x) / α) • y - ((q ⬝ᵥ x) / β) • q` across tuples `(y, q, α, β)` in
`mem`. -/
noncomputable def ldqnLBFGS {d : ℕ} (γ : ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) (x : Fin d → ℝ) : Fin d → ℝ :=
  mem.foldl
    (fun u t ↦ u + ((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 - ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1)
    (γ • x)

/-- Definitional formula for `Papers.arxiv_2108_09365.ldqnLBFGS`. -/
theorem ldqnLBFGS_def {d : ℕ} (γ : ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) (x : Fin d → ℝ) :
    ldqnLBFGS γ mem x =
      mem.foldl
        (fun u t ↦ u + ((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 - ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1)
        (γ • x) := rfl

@[simp, grind =]
theorem ldqnLBFGS_nil {d : ℕ} (γ : ℝ) (x : Fin d → ℝ) :
    ldqnLBFGS γ [] x = γ • x := rfl

@[simp, grind =]
theorem ldqnLBFGS_cons {d : ℕ} (γ : ℝ) (t : (Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) (x : Fin d → ℝ) :
    ldqnLBFGS γ (t :: mem) x =
      ldqnLBFGS γ mem x + ((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 -
        ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1 := by
  rw [ldqnLBFGS_def, List.foldl_cons]
  have h1 : γ • x + ((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 - ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1 =
      γ • x + (((t.1 ⬝ᵥ x) / t.2.2.1) • t.1 - ((t.2.1 ⬝ᵥ x) / t.2.2.2) • t.2.1) := by
    rw [add_sub_assoc]
  rw [h1, foldl_ldqnLBFGS_add, ← ldqnLBFGS_def, add_sub_assoc]

/-- Exact equivalence between the matrix-free loop `Papers.arxiv_2108_09365.ldqnLBFGS` and
matrix-vector
multiplication by `Papers.arxiv_2108_09365.ldqnLBFGSMatrix`. -/
theorem ldqnLBFGS_eq_ldqnLBFGSMatrix_mulVec {d : ℕ} (γ : ℝ)
    (mem : List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)) (x : Fin d → ℝ) :
    ldqnLBFGS γ mem x = ldqnLBFGSMatrix γ mem *ᵥ x := by
  induction mem with
  | nil => simp [smul_mulVec]
  | cons t rest ih =>
    rw [ldqnLBFGS_cons, ldqnLBFGSMatrix_cons, ih, ldqnPairUpdate_def, sub_mulVec, add_mulVec,
      smul_mulVec, smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      op_smul_eq_smul, smul_smul, smul_smul]
    simp only [one_div, inv_mul_eq_div]

/-- Sequentially constructs the L-DQN memory list from an initial matrix `B₀` and an
oldest-to-newest list `pairs` of `(s, y)` pairs, recording `(y, B *ᵥ s, y ⬝ᵥ s, s ⬝ᵥ (B *ᵥ s))`
at each step while updating `B` via `Papers.arxiv_2108_09365.ldqnPairUpdate`. -/
noncomputable def ldqnMemoryFrom {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) :
    List ((Fin d → ℝ) × (Fin d → ℝ)) → List ((Fin d → ℝ) × (Fin d → ℝ) × ℝ × ℝ)
  | [] => []
  | p :: rest =>
    let q := B₀ *ᵥ p.1
    let α := p.2 ⬝ᵥ p.1
    let β := p.1 ⬝ᵥ q
    (p.2, q, α, β) :: ldqnMemoryFrom (ldqnPairUpdate B₀ p.2 q α β) rest

/-- Definitional formula for `Papers.arxiv_2108_09365.ldqnMemoryFrom`. -/
theorem ldqnMemoryFrom_def {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (pairs : List ((Fin d → ℝ) × (Fin d → ℝ))) :
    ldqnMemoryFrom B₀ pairs =
      match pairs with
      | [] => []
      | p :: rest =>
        let q := B₀ *ᵥ p.1
        let α := p.2 ⬝ᵥ p.1
        let β := p.1 ⬝ᵥ q
        (p.2, q, α, β) :: ldqnMemoryFrom (ldqnPairUpdate B₀ p.2 q α β) rest := by
  cases pairs <;> rfl

@[simp, grind =]
theorem ldqnMemoryFrom_nil {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) :
    ldqnMemoryFrom B₀ [] = [] := rfl

@[simp, grind =]
theorem ldqnMemoryFrom_cons {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) (rest : List ((Fin d → ℝ) × (Fin d → ℝ))) :
    ldqnMemoryFrom B₀ (p :: rest) =
      let q := B₀ *ᵥ p.1
      let α := p.2 ⬝ᵥ p.1
      let β := p.1 ⬝ᵥ q
      (p.2, q, α, β) :: ldqnMemoryFrom (ldqnPairUpdate B₀ p.2 q α β) rest := rfl

private lemma foldl_ldqnPairUpdate_ldqnMemoryFrom {d : ℕ}
    (B₀ : Matrix (Fin d) (Fin d) ℝ) (pairs : List ((Fin d → ℝ) × (Fin d → ℝ))) :
    (ldqnMemoryFrom B₀ pairs).foldl
        (fun B t ↦ ldqnPairUpdate B t.1 t.2.1 t.2.2.1 t.2.2.2) B₀ =
      pairs.foldl (fun B p ↦ Optimization.bfgsUpdate B p.1 p.2) B₀ := by
  induction pairs generalizing B₀ with
  | nil => rfl
  | cons p rest ih =>
    simp only [ldqnMemoryFrom_cons, List.foldl_cons]
    have hstep : ldqnPairUpdate B₀ p.2 (B₀ *ᵥ p.1) (p.2 ⬝ᵥ p.1) (p.1 ⬝ᵥ (B₀ *ᵥ p.1)) =
        Optimization.bfgsUpdate B₀ p.1 p.2 :=
      ldqnPairUpdate_eq_bfgsUpdate B₀ p.1 p.2 (B₀ *ᵥ p.1) (p.2 ⬝ᵥ p.1)
        (p.1 ⬝ᵥ (B₀ *ᵥ p.1)) rfl rfl rfl
    rw [hstep, ih]

private lemma foldl_bfgsUpdate_posDef_and_inv {d : ℕ}
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.PosDef)
    {pairs : List ((Fin d → ℝ) × (Fin d → ℝ))}
    (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) :
    let B := pairs.foldl (fun M p ↦ Optimization.bfgsUpdate M p.1 p.2) B₀
    B.PosDef ∧ B⁻¹ = Optimization.lbfgsInvMatrix B₀⁻¹ pairs.reverse := by
  induction pairs generalizing B₀ with
  | nil =>
    exact ⟨hB₀, rfl⟩
  | cons p rest ih =>
    have hp_pos : 0 < p.2 ⬝ᵥ p.1 := hcurv p List.mem_cons_self
    have hp_ne : p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hp_pos
    have hB₁_pd : (Optimization.bfgsUpdate B₀ p.1 p.2).PosDef :=
      Optimization.posDef_bfgsUpdate hB₀ hp_ne hp_pos
    have hB₁_inv : (Optimization.bfgsUpdate B₀ p.1 p.2)⁻¹ =
        Optimization.bfgsInvUpdate B₀⁻¹ p.1 p.2 :=
      Optimization.inv_bfgsUpdate hB₀ hp_ne hp_pos
    have hrest : ∀ q ∈ rest, 0 < q.2 ⬝ᵥ q.1 :=
      fun q hq ↦ hcurv q (List.mem_cons_of_mem p hq)
    obtain ⟨hpd, hinv⟩ := ih hB₁_pd hrest
    refine ⟨hpd, ?_⟩
    simp only [List.foldl_cons, List.reverse_cons]
    rw [hinv, hB₁_inv, Optimization.lbfgsInvMatrix_append_singleton]

/-- Bridge between L-DQN primal memory accumulation and L-BFGS inverse matrix updates:
for `0 < γ` and positive-curvature pairs `∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1` (ordered
oldest-to-newest), the dense L-DQN matrix generated from `γ • 1` is positive definite and its
inverse equals `Optimization.lbfgsInvMatrix ((γ⁻¹) • 1) pairs.reverse`. -/
theorem ldqnLBFGSMatrix_ldqnMemoryFrom_posDef_and_inv {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {pairs : List ((Fin d → ℝ) × (Fin d → ℝ))}
    (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) :
    let B := ldqnLBFGSMatrix γ (ldqnMemoryFrom (γ • 1) pairs)
    B.PosDef ∧ B⁻¹ = Optimization.lbfgsInvMatrix ((γ⁻¹) • 1) pairs.reverse := by
  have hB₀ : (γ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    (Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul hγ
  have hB₀_inv : (γ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (γ⁻¹) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hγ.ne',
      one_smul]
  have hfold : ldqnLBFGSMatrix γ (ldqnMemoryFrom (γ • 1) pairs) =
      pairs.foldl (fun B p ↦ Optimization.bfgsUpdate B p.1 p.2) (γ • 1) := by
    rw [ldqnLBFGSMatrix_def, foldl_ldqnPairUpdate_ldqnMemoryFrom]
  obtain ⟨hpd, hinv⟩ := foldl_bfgsUpdate_posDef_and_inv hB₀ hcurv
  intro B
  dsimp only [B]
  rw [hfold, ← hB₀_inv]
  exact ⟨hpd, hinv⟩

end LBFGSUpdates

/-! ### 4. Master Sherman–Morrison–Woodbury Update -/

section MasterSMW

/-- First Sherman–Morrison–Woodbury step at the master node: updates the inverse Hessian sum
`Hinv` by adding rank-one term `(1 / α) • y ⊗ y`. -/
noncomputable def smwStepOne {d : ℕ} (Hinv : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) (α : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Hinv - (1 / (α + y ⬝ᵥ (Hinv *ᵥ y))) • Matrix.vecMulVec (Hinv *ᵥ y) (Hinv *ᵥ y)

/-- Definitional formula for `Papers.arxiv_2108_09365.smwStepOne`. -/
theorem smwStepOne_def {d : ℕ} (Hinv : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) (α : ℝ) :
    smwStepOne Hinv y α =
      Hinv - (1 / (α + y ⬝ᵥ (Hinv *ᵥ y))) • Matrix.vecMulVec (Hinv *ᵥ y) (Hinv *ᵥ y) := rfl

@[simp, grind =]
theorem smwStepOne_apply {d : ℕ} (Hinv : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) (α : ℝ) (i j : Fin d) :
    smwStepOne Hinv y α i j =
      Hinv i j - (1 / (α + y ⬝ᵥ (Hinv *ᵥ y))) * ((Hinv *ᵥ y) i * (Hinv *ᵥ y) j) := rfl

/-- Second Sherman–Morrison–Woodbury step at the master node: updates the intermediate inverse
matrix `U` by subtracting rank-one term `(1 / β) • q ⊗ q`. -/
noncomputable def smwStepTwo {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d → ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  U + (1 / (β - q ⬝ᵥ (U *ᵥ q))) • Matrix.vecMulVec (U *ᵥ q) (U *ᵥ q)

/-- Definitional formula for `Papers.arxiv_2108_09365.smwStepTwo`. -/
theorem smwStepTwo_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d → ℝ) (β : ℝ) :
    smwStepTwo U q β =
      U + (1 / (β - q ⬝ᵥ (U *ᵥ q))) • Matrix.vecMulVec (U *ᵥ q) (U *ᵥ q) := rfl

@[simp, grind =]
theorem smwStepTwo_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d → ℝ) (β : ℝ) (i j : Fin d) :
    smwStepTwo U q β i j =
      U i j + (1 / (β - q ⬝ᵥ (U *ᵥ q))) * ((U *ᵥ q) i * (U *ᵥ q) j) := rfl

private lemma det_add_vecMulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A.det) (u v : Fin d → ℝ) :
    (A + Matrix.vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_add_replicateCol_mul_replicateRow hA]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol,
    Matrix.det_unique]
  simp

/-- Master rank-two Sherman–Morrison–Woodbury update identity: when `B_rest` is positive
semidefinite, `B_loc` is positive definite, `s ≠ 0`, and `0 < y ⬝ᵥ s`, both `B := B_rest + B_loc`
and `B_next := ldqnPairUpdate B y (B_loc *ᵥ s) (y ⬝ᵥ s) (s ⬝ᵥ (B_loc *ᵥ s))` are positive definite,
both SMW denominators are strictly positive, and `B_next⁻¹` equals
`smwStepTwo (smwStepOne B⁻¹ y α) q β`. -/
theorem inv_ldqn_rankTwo_eq_smwStepTwo {d : ℕ}
    {B_rest B_loc : Matrix (Fin d) (Fin d) ℝ} {s y : Fin d → ℝ}
    (h_rest : B_rest.PosSemidef) (h_loc : B_loc.PosDef)
    (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    let B := B_rest + B_loc
    let α := y ⬝ᵥ s
    let q := B_loc *ᵥ s
    let β := s ⬝ᵥ q
    let B_next := ldqnPairUpdate B y q α β
    B.PosDef ∧
      B_next.PosDef ∧
      0 < α + y ⬝ᵥ (B⁻¹ *ᵥ y) ∧
      0 < β - q ⬝ᵥ (smwStepOne B⁻¹ y α *ᵥ q) ∧
      B_next⁻¹ = smwStepTwo (smwStepOne B⁻¹ y α) q β := by
  intro B α q β B_next
  have hB : B.PosDef := h_loc.posSemidef_add h_rest
  have hbfgs_pd : (Optimization.bfgsUpdate B_loc s y).PosDef :=
    Optimization.posDef_bfgsUpdate h_loc hs hys
  have hB_next_eq : B_next = B_rest + Optimization.bfgsUpdate B_loc s y := by
    ext i j
    dsimp only [B, B_next]
    simp only [ldqnPairUpdate_apply, Matrix.add_apply, Optimization.bfgsUpdate_apply]
    ring
  have hB_next : B_next.PosDef := by
    rw [hB_next_eq]
    exact hbfgs_pd.posSemidef_add h_rest
  have hBinv_nonneg : 0 ≤ y ⬝ᵥ (B⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using hB.inv.posSemidef.dotProduct_mulVec_nonneg y
  have hden1_pos : 0 < α + y ⬝ᵥ (B⁻¹ *ᵥ y) := add_pos_of_pos_of_nonneg hys hBinv_nonneg
  set M₁ : Matrix (Fin d) (Fin d) ℝ := B + Matrix.vecMulVec ((1 / α) • y) y
  have hM₁_herm : M₁.IsHermitian := by
    refine Matrix.isHermitian_iff_isSymm.mpr (IsSymm.ext fun i j ↦ ?_)
    simp only [M₁, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      hB.isHermitian.isSymm.apply]
    ring
  have hM₁ : M₁.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM₁_herm fun v hv ↦ ?_
    have hvB : 0 < v ⬝ᵥ (B *ᵥ v) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
    have hvy : 0 ≤ (1 / α) * (y ⬝ᵥ v) ^ 2 :=
      mul_nonneg (one_div_pos.mpr hys).le (sq_nonneg _)
    have hquad : v ⬝ᵥ (M₁ *ᵥ v) = v ⬝ᵥ (B *ᵥ v) + (1 / α) * (y ⬝ᵥ v) ^ 2 := by
      simp only [M₁, add_mulVec, dotProduct_add, vecMulVec_mulVec, dotProduct_smul,
        op_smul_eq_smul, smul_eq_mul, dotProduct_comm v y]
      ring
    rw [star_trivial, hquad]
    linarith
  have hB_unit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hM₁_det_unit : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hM₁.det_pos.ne'
  have hM₁_unit : IsUnit M₁ := (Matrix.isUnit_iff_isUnit_det M₁).mpr hM₁_det_unit
  set δ₁ : ℝ := 1 + y ⬝ᵥ (B⁻¹ *ᵥ ((1 / α) • y))
  have hα0 : α ≠ 0 := hys.ne'
  have hδ₁_eq : δ₁ = (α + y ⬝ᵥ (B⁻¹ *ᵥ y)) / α := by
    simp only [δ₁, mulVec_smul, dotProduct_smul, smul_eq_mul, one_div]
    field_simp [hα0]
  have hδ₁_pos : 0 < δ₁ := by
    rw [hδ₁_eq]
    exact div_pos hden1_pos hys
  have hδ₁_unit : IsUnit δ₁ := isUnit_iff_ne_zero.mpr hδ₁_pos.ne'
  have hM₁_inv_eq : M₁⁻¹ = smwStepOne B⁻¹ y α := by
    have hsm := Matrix.inv_add_vecMulVec B hB_unit ((1 / α) • y) y hδ₁_unit
    have hyBinv : y ᵥ* B⁻¹ = B⁻¹ *ᵥ y := by
      rw [← Matrix.mulVec_transpose, hB.inv.isHermitian.isSymm.eq]
    rw [hsm, show 1 + y ⬝ᵥ (B⁻¹ *ᵥ ((1 / α) • y)) = δ₁ from rfl, Ring.inverse_eq_inv',
      mulVec_smul, hyBinv, Matrix.smul_vecMulVec, smul_smul, smwStepOne_def]
    congr 2
    rw [hδ₁_eq]
    field_simp [hα0, hden1_pos.ne']
  have hB_next_split : B_next = M₁ + Matrix.vecMulVec (-(1 / β) • q) q := by
    ext i j
    simp only [B_next, ldqnPairUpdate_apply, M₁, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hβ_pos : 0 < β := by
    simpa only [star_trivial] using h_loc.dotProduct_mulVec_pos hs
  have hβ0 : β ≠ 0 := hβ_pos.ne'
  set δ₂ : ℝ := 1 + q ⬝ᵥ (M₁⁻¹ *ᵥ (-(1 / β) • q))
  have hdet_next : B_next.det = M₁.det * δ₂ := by
    rw [hB_next_split]
    exact det_add_vecMulVec M₁ hM₁_det_unit (-(1 / β) • q) q
  have hδ₂_pos : 0 < δ₂ := by
    by_contra hle
    push Not at hle
    have hmul : M₁.det * δ₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM₁.det_pos.le hle
    linarith [hB_next.det_pos]
  have hδ₂_eq : δ₂ = (β - q ⬝ᵥ (smwStepOne B⁻¹ y α *ᵥ q)) / β := by
    simp only [δ₂, mulVec_smul, dotProduct_smul, smul_eq_mul, hM₁_inv_eq]
    field_simp [hβ0]
    ring
  have hden2_pos : 0 < β - q ⬝ᵥ (smwStepOne B⁻¹ y α *ᵥ q) := by
    have hmul : 0 < β * δ₂ := mul_pos hβ_pos hδ₂_pos
    rw [hδ₂_eq, mul_div_cancel₀ _ hβ0] at hmul
    exact hmul
  have hB_next_unit : IsUnit B_next := (Matrix.isUnit_iff_isUnit_det B_next).mpr
    (isUnit_iff_ne_zero.mpr hB_next.det_pos.ne')
  have hδ₂_unit : IsUnit δ₂ :=
    (Matrix.isUnit_add_vecMulVec_iff M₁ hM₁_unit (-(1 / β) • q) q).mp
      (hB_next_split ▸ hB_next_unit)
  have hB_next_inv : B_next⁻¹ = smwStepTwo (smwStepOne B⁻¹ y α) q β := by
    have hsm2 := Matrix.inv_add_vecMulVec M₁ hM₁_unit (-(1 / β) • q) q hδ₂_unit
    have hqM₁inv : q ᵥ* M₁⁻¹ = M₁⁻¹ *ᵥ q := by
      rw [← Matrix.mulVec_transpose, hM₁.inv.isHermitian.isSymm.eq]
    rw [hB_next_split, hsm2, show 1 + q ⬝ᵥ (M₁⁻¹ *ᵥ (-(1 / β) • q)) = δ₂ from rfl,
      Ring.inverse_eq_inv', mulVec_smul, hqM₁inv, Matrix.smul_vecMulVec, smul_smul,
      hM₁_inv_eq, smwStepTwo_def, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [hδ₂_eq]
    field_simp [hβ0, hden2_pos.ne']
  exact ⟨hB, hB_next, hden1_pos, hden2_pos, hB_next_inv⟩

end MasterSMW

/-! ### 5. Master Iterate and Residual Identity -/

section MasterIterate

/-- Master L-DQN global iterate update:
`x^{t+1} = (∑ i, B i)⁻¹ (∑ i, B i (z i) - η • ∑ i, g i)`. -/
noncomputable def ldqnMasterStep {n d : ℕ} (B : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (z g : Fin n → EuclideanSpace ℝ (Fin d)) (η : ℝ) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (∑ i, B i)⁻¹
    (∑ i, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (B i) (z i) - η • ∑ i, g i)

/-- Definitional formula for `Papers.arxiv_2108_09365.ldqnMasterStep`. -/
theorem ldqnMasterStep_def {n d : ℕ} (B : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (z g : Fin n → EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    ldqnMasterStep B z g η =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (∑ i, B i)⁻¹
        (∑ i, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (B i) (z i) - η • ∑ i, g i) := rfl

private lemma sum_update_eq_sum_add_sub {α M : Type*} [DecidableEq α] [Fintype α]
    [AddCommGroup M] (φ : α → M) (i₀ : α) (y : M) :
    ∑ i : α, Function.update φ i₀ y i = (∑ i : α, φ i) + (y - φ i₀) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self,
    ← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ i₀)]
  have herase : ∑ i ∈ Finset.univ.erase i₀, Function.update φ i₀ y i =
      ∑ i ∈ Finset.univ.erase i₀, φ i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) y φ
  rw [herase]
  abel

/-- Incremental master accumulation equivalence: updating worker `i₀`'s matrix `B i₀ ↦ B'`,
iterate `z i₀ ↦ z'`, and gradient `g i₀ ↦ g'` matches the master's incremental updates
`B_tot + (B' - B i₀)`, `u + Δu`, and `g_tot + (g' - g i₀)`. -/
theorem ldqnMasterStep_update_eq {n d : ℕ} (B : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (z g : Fin n → EuclideanSpace ℝ (Fin d)) (η : ℝ) (i₀ : Fin n)
    (B' : Matrix (Fin d) (Fin d) ℝ) (z' g' : EuclideanSpace ℝ (Fin d)) :
    ldqnMasterStep (Function.update B i₀ B') (Function.update z i₀ z')
        (Function.update g i₀ g') η =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (∑ i, B i + (B' - B i₀))⁻¹
        ((∑ i, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (B i) (z i) +
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B' z' -
              Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (B i₀) (z i₀))) -
          η • (∑ i, g i + (g' - g i₀))) := by
  rw [ldqnMasterStep_def, sum_update_eq_sum_add_sub B i₀ B', sum_update_eq_sum_add_sub g i₀ g']
  have hzu :
      (fun i : Fin n ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (Function.update B i₀ B' i) (Function.update z i₀ z' i)) =
      Function.update
        (fun i : Fin n ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (B i) (z i))
        i₀ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B' z') := by
    ext i j
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  rw [hzu, sum_update_eq_sum_add_sub]

/-- Master residual identity along worker iterates: when each `f i` is `C²`, `∑ i, B i` is
invertible, and `∑ i, gradient (f i) xStar = 0`, the master step residual `x^{t+1} - xStar`
equals `∑ i, (∑ j, B j)⁻¹ (B i - η • avgHessian (f i) xStar (z i)) (z i - xStar)`. -/
theorem ldqnMasterStep_sub_eq {n d : ℕ} {B : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {z : Fin n → EuclideanSpace ℝ (Fin d)} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i))
    (hdet : (∑ i : Fin n, B i).det ≠ 0)
    (hgrad0 : ∑ i : Fin n, gradient (f i) xStar = 0) :
    ldqnMasterStep B z (fun i ↦ gradient (f i) (z i)) η - xStar =
      ∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((∑ j : Fin n, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))) (z i - xStar) := by
  set Btot : Matrix (Fin d) (Fin d) ℝ := ∑ i : Fin n, B i
  have hunit : IsUnit Btot.det := isUnit_iff_ne_zero.mpr hdet
  have hxStar : xStar = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Btot⁻¹
      (∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (B i) xStar) := by
    calc xStar = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Btot⁻¹ * Btot) xStar := by
          rw [Matrix.nonsing_inv_mul Btot hunit, map_one, one_apply_eq_self]
      _ = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Btot⁻¹
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Btot xStar) := by
          rw [map_mul, mul_apply_eq_comp]
      _ = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Btot⁻¹
            (∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (B i) xStar) := by
          simp only [Btot, map_sum, sum_apply]
  have hgrad_sub : ∑ i : Fin n, gradient (f i) (z i) =
      ∑ i : Fin n, (gradient (f i) (z i) - gradient (f i) xStar) := by
    rw [Finset.sum_sub_distrib, hgrad0, sub_zero]
  rw [ldqnMasterStep_def]
  conv_lhs => rhs; rw [hxStar]
  rw [← map_sub, hgrad_sub, sub_right_comm, ← Finset.sum_sub_distrib,
    Finset.smul_sum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_sub, gradient_sub_eq_toEuclideanCLM_avgHessian (hf i) xStar (z i),
    ← smul_apply, ← map_smul, ← sub_apply, ← map_sub,
    ← mul_apply_eq_comp, ← map_mul]

/-- Master residual identity at a global minimizer `xStar` of
`Papers.arxiv_2108_09365.avgObjective f`
for `0 < n`, `C²` components `f i`, and invertible `∑ i, B i`. -/
theorem ldqnMasterStep_sub_eq_of_isMinOn {n d : ℕ} (hn : 0 < n)
    {B : Fin n → Matrix (Fin d) (Fin d) ℝ} {z : Fin n → EuclideanSpace ℝ (Fin d)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i))
    (hdet : (∑ i : Fin n, B i).det ≠ 0)
    (hmin : IsMinOn (avgObjective f) Set.univ xStar) :
    ldqnMasterStep B z (fun i ↦ gradient (f i) (z i)) η - xStar =
      ∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((∑ j : Fin n, B j)⁻¹ * (B i - η • avgHessian (f i) xStar (z i))) (z i - xStar) :=
  ldqnMasterStep_sub_eq hf hdet
    (sum_gradient_eq_zero_of_isMinOn hn
      (fun i ↦ ((hf i).differentiable (by decide)).differentiableAt) hmin)

end MasterIterate

end Papers.arxiv_2108_09365
