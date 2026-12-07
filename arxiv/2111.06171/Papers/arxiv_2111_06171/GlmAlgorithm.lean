module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Panos Toulis, Anastasios
   Kyrillidis, "Convergence and Stability of the Stochastic Proximal Point Algorithm with
   Momentum", arXiv:2111.06171v5, https://arxiv.org/abs/2111.06171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Scalar Reduction of SPPAM for Generalized Linear Models

Formalization of the generalized linear model (GLM) scalar reduction for the stochastic proximal
point algorithm with momentum (SPPAM), its unique root existence and sharp interval bracketing,
specializations to linear and Poisson regression (including strong convexity of linear ERM and
failure of global `L`-smoothness for Poisson regression), and an explicit counterexample showing
why the momentum-shifted residual is required in the interval bound.

## Main declarations

- `Papers.arxiv_2111_06171.sppamGlmImplicitStep`: implicit vector update of SPPAM for a GLM
  sample with mean function `h`.
- `Papers.arxiv_2111_06171.sppamGlmScalarEq`: equivalent 1D scalar fixed-point equation for the
  step multiplier `ξ`.
- `Papers.arxiv_2111_06171.sppamGlmVectorUpdate`: explicit vector update given `ξ`.
- `Papers.arxiv_2111_06171.sppamGlmImplicitStep_of_scalarEq` and
  `Papers.arxiv_2111_06171.sppamGlm_vector_iff_scalar`: equivalence between the vector implicit
  step and the 1D scalar equation.
- `Papers.arxiv_2111_06171.sppamGlmShiftedResidual` and
  `Papers.arxiv_2111_06171.sppamGlmUnshiftedResidual`: momentum-shifted and unshifted scalar
  residuals.
- `Papers.arxiv_2111_06171.existsUnique_sppamGlmScalarEq` and
  `Papers.arxiv_2111_06171.existsUnique_sppamGlmImplicitStep`: existence and uniqueness of the
  scalar root and implicit vector iterate when `h` is continuous and monotone and `0 ≤ η`.
- `Papers.arxiv_2111_06171.sppamGlmScalarEq_mem_uIcc_shifted` and
  `Papers.arxiv_2111_06171.sppamGlmScalarEq_mem_uIcc_of_beta_zero`: sharp unordered interval
  bracketing in terms of the shifted residual, reducing to the unshifted residual when `β = 0`.
- `Papers.arxiv_2111_06171.sppamGlmScalarEq_id_iff` and
  `Papers.arxiv_2111_06171.existsUnique_sppamGlmScalarEq_id`: closed-form scalar root and
  unique solvability for linear regression (`h = id`).
- `Papers.arxiv_2111_06171.existsUnique_sppamGlmScalarEq_exp`: existence and uniqueness for
  Poisson regression (`h = Real.exp`).
- `Papers.arxiv_2111_06171.glmLinearLoss`, `Papers.arxiv_2111_06171.glmPoissonLoss`,
  `Papers.arxiv_2111_06171.strongConvexOn_glmLinearErmLoss`, and
  `Papers.arxiv_2111_06171.not_hasLipschitzGrad_glmPoissonLoss`: exact gradients, proximal
  implicit-step equivalence, strong convexity of the linear ERM objective, and non-`L`-smoothness
  of the Poisson regression objective.
- `Papers.arxiv_2111_06171.alg_sppamGlm_interval_counterexample`: counterexample showing that the
  unshifted interval `Set.uIcc 0 r_t` need not contain `ξ` when `β ≠ 0`.

## Source correspondence

- Section 5 and Algorithm 1 of `arXiv:2111.06171v5`: GLM setup, linear (`h = id`) and Poisson
  (`h = Real.exp`) models, scalar fixed-point equation, residual interval bracketing, strong
  convexity of linear regression, and non-`L`-smoothness of Poisson regression.
- Supplement Section C of `arXiv:2111.06171v5`: algebraic equivalence between the `p`-dimensional
  implicit SPPAM step and the 1D scalar equation.

## Formalization Notes

- **Algorithm 1 (Section 5 of `arXiv:2111.06171v5`)**: Algorithm 1 defines
  `r_t = η (b_{i_t} - h(⟪a_{i_t}, x_{t-1}⟫))` and brackets the scalar root `ξ_t` in the
  unordered interval `Set.uIcc 0 r_t` (adapted from SPPA where `β = 0`). When `β ≠ 0`, `ξ_t` need
  not lie in `Set.uIcc 0 r_t` (`alg_sppamGlm_interval_counterexample`); the sharp interval is
  `Set.uIcc 0 r̃_t` using the momentum-shifted residual
  `r̃_t = η (b_{i_t} - h((1 + β) ⟪a_{i_t}, x_{t-1}⟫ - β ⟪a_{i_t}, x_{t-2}⟫))`
  (`sppamGlmScalarEq_mem_uIcc_shifted`).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2111_06171

/-! ### Implicit Update and 1D Scalar Fixed-Point Equation -/

/-- Implicit vector update step of SPPAM for a generalized linear model sample `(a, b)` with mean
function `h`, step size `η`, momentum parameter `β`, current iterate `xCurr`, previous iterate
`xPrev`, and candidate next iterate `xNext`. -/
def sppamGlmImplicitStep {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev xNext : EuclideanSpace ℝ (Fin p)) : Prop :=
  xNext = xCurr + η • ((b - h ⟪a, xNext⟫_ℝ) • a) + β • (xCurr - xPrev)

/-- Definitional unfolding of `sppamGlmImplicitStep`. -/
theorem sppamGlmImplicitStep_def {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev xNext : EuclideanSpace ℝ (Fin p)) :
    sppamGlmImplicitStep h a b η β xCurr xPrev xNext ↔
      xNext = xCurr + η • ((b - h ⟪a, xNext⟫_ℝ) • a) + β • (xCurr - xPrev) :=
  Iff.rfl

/-- One-dimensional scalar fixed-point equation for the SPPAM generalized linear model step
multiplier `ξ` associated with sample `(a, b)`, mean function `h`, step size `η`, momentum
parameter `β`, and iterates `xCurr`, `xPrev`. -/
def sppamGlmScalarEq {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ (Fin p)) (ξ : ℝ) : Prop :=
  ξ = η * (b - h (ξ * ‖a‖ ^ 2 + (1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ))

/-- Definitional unfolding of `sppamGlmScalarEq`. -/
theorem sppamGlmScalarEq_def {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ (Fin p)) (ξ : ℝ) :
    sppamGlmScalarEq h a b η β xCurr xPrev ξ ↔
      ξ = η * (b - h (ξ * ‖a‖ ^ 2 + (1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ)) :=
  Iff.rfl

/-- Explicit vector update of SPPAM for a generalized linear model sample `a` given the scalar step
multiplier `ξ`, momentum parameter `β`, and iterates `xCurr`, `xPrev`. -/
noncomputable def sppamGlmVectorUpdate {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ (Fin p)) (ξ : ℝ) : EuclideanSpace ℝ (Fin p) :=
  xCurr + ξ • a + β • (xCurr - xPrev)

/-- Definitional unfolding of `sppamGlmVectorUpdate`. -/
theorem sppamGlmVectorUpdate_def {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ (Fin p)) (ξ : ℝ) :
    sppamGlmVectorUpdate a β xCurr xPrev ξ = xCurr + ξ • a + β • (xCurr - xPrev) :=
  rfl

/-- Inner product of the feature vector `a` with `sppamGlmVectorUpdate a β xCurr xPrev ξ`. -/
@[simp, grind =]
theorem inner_sppamGlmVectorUpdate_left {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ (Fin p)) (ξ : ℝ) :
    ⟪a, sppamGlmVectorUpdate a β xCurr xPrev ξ⟫_ℝ =
      ξ * ‖a‖ ^ 2 + (1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ := by
  rw [sppamGlmVectorUpdate_def, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-- Any solution `ξ` of `sppamGlmScalarEq` produces a solution
`xNext = sppamGlmVectorUpdate a β xCurr xPrev ξ` of `sppamGlmImplicitStep` for every step size `η`
(including `η = 0`). -/
theorem sppamGlmImplicitStep_of_scalarEq {p : ℕ} {h : ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {b η β : ℝ}
    {xCurr xPrev xNext : EuclideanSpace ℝ (Fin p)} {ξ : ℝ}
    (hξ : sppamGlmScalarEq h a b η β xCurr xPrev ξ)
    (hx : xNext = sppamGlmVectorUpdate a β xCurr xPrev ξ) :
    sppamGlmImplicitStep h a b η β xCurr xPrev xNext := by
  rw [sppamGlmImplicitStep_def, hx, inner_sppamGlmVectorUpdate_left]
  rw [sppamGlmScalarEq_def] at hξ
  rw [sppamGlmVectorUpdate_def, smul_smul, ← hξ]

/-- Equivalence between the `p`-dimensional implicit SPPAM update `sppamGlmImplicitStep` and the
1D scalar fixed-point equation `sppamGlmScalarEq` coupled with `sppamGlmVectorUpdate` for nonzero
step size `η`. -/
theorem sppamGlm_vector_iff_scalar {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (b η β : ℝ) (xCurr xPrev xNext : EuclideanSpace ℝ (Fin p)) (hη : η ≠ 0) :
    sppamGlmImplicitStep h a b η β xCurr xPrev xNext ↔
      ∃ ξ : ℝ, sppamGlmScalarEq h a b η β xCurr xPrev ξ ∧
        xNext = sppamGlmVectorUpdate a β xCurr xPrev ξ := by
  constructor
  · intro hx
    rw [sppamGlmImplicitStep_def, smul_smul] at hx
    refine ⟨η * (b - h ⟪a, xNext⟫_ℝ), ?_, ?_⟩
    · set ξ := η * (b - h ⟪a, xNext⟫_ℝ)
      have hvec : xNext = sppamGlmVectorUpdate a β xCurr xPrev ξ := by
        rw [sppamGlmVectorUpdate_def]
        exact hx
      have hinner : ⟪a, xNext⟫_ℝ =
          ξ * ‖a‖ ^ 2 + (1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ := by
        rw [hvec, inner_sppamGlmVectorUpdate_left]
      have htransfer : h ⟪a, xNext⟫_ℝ = b - ξ / η := by
        have hdiv : ξ / η = b - h ⟪a, xNext⟫_ℝ := by
          dsimp [ξ]
          field_simp [hη]
        linarith
      rw [sppamGlmScalarEq_def, ← hinner, htransfer]
      field_simp [hη]
      ring
    · rw [sppamGlmVectorUpdate_def]
      exact hx
  · rintro ⟨ξ, hξ, hx⟩
    exact sppamGlmImplicitStep_of_scalarEq hξ hx

/-! ### 1D Root Existence, Uniqueness, and Interval Bracketing -/

/-- Momentum-shifted residual `η * (b - h ((1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ))`
determining the sharp interval bracketing for `sppamGlmScalarEq`. -/
noncomputable def sppamGlmShiftedResidual {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (b η β : ℝ) (xCurr xPrev : EuclideanSpace ℝ (Fin p)) : ℝ :=
  η * (b - h ((1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ))

/-- Definitional unfolding of `sppamGlmShiftedResidual`. -/
theorem sppamGlmShiftedResidual_def {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (b η β : ℝ) (xCurr xPrev : EuclideanSpace ℝ (Fin p)) :
    sppamGlmShiftedResidual h a b η β xCurr xPrev =
      η * (b - h ((1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ)) :=
  rfl

/-- Unshifted residual `η * (b - h ⟪a, xCurr⟫_ℝ)` evaluated at the current iterate `xCurr`. -/
noncomputable def sppamGlmUnshiftedResidual {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (b η : ℝ) (xCurr : EuclideanSpace ℝ (Fin p)) : ℝ :=
  η * (b - h ⟪a, xCurr⟫_ℝ)

/-- Definitional unfolding of `sppamGlmUnshiftedResidual`. -/
theorem sppamGlmUnshiftedResidual_def {p : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (b η : ℝ) (xCurr : EuclideanSpace ℝ (Fin p)) :
    sppamGlmUnshiftedResidual h a b η xCurr = η * (b - h ⟪a, xCurr⟫_ℝ) :=
  rfl

/-- At zero momentum (`β = 0`), `sppamGlmShiftedResidual` coincides with
`sppamGlmUnshiftedResidual`. -/
@[simp, grind =]
theorem sppamGlmShiftedResidual_zero_beta {p : ℕ} (h : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin p)) (b η : ℝ) (xCurr xPrev : EuclideanSpace ℝ (Fin p)) :
    sppamGlmShiftedResidual h a b η 0 xCurr xPrev =
      sppamGlmUnshiftedResidual h a b η xCurr := by
  simp [sppamGlmShiftedResidual_def, sppamGlmUnshiftedResidual_def]

/-- Existence and uniqueness of a solution `ξ : ℝ` to the 1D scalar fixed-point equation
`sppamGlmScalarEq` when `h` is continuous and monotone and `0 ≤ η`. -/
theorem existsUnique_sppamGlmScalarEq {p : ℕ} (h : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ (Fin p))
    (hcont : Continuous h) (hmono : Monotone h) (hη : 0 ≤ η) :
    ∃! ξ : ℝ, sppamGlmScalarEq h a b η β xCurr xPrev ξ := by
  set γ₀ : ℝ := (1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ
  set φ : ℝ → ℝ := fun ξ ↦ ξ - η * (b - h (ξ * ‖a‖ ^ 2 + γ₀))
  have hφ_iff : ∀ ξ : ℝ, sppamGlmScalarEq h a b η β xCurr xPrev ξ ↔ φ ξ = 0 := by
    intro ξ
    rw [sppamGlmScalarEq_def, add_sub_assoc]
    dsimp [φ]
    exact sub_eq_zero.symm
  have hφ_cont : Continuous φ :=
    continuous_id.sub
      (continuous_const.mul
        (continuous_const.sub
          (hcont.comp ((continuous_id.mul continuous_const).add continuous_const))))
  have hφ_diff : ∀ {ξ₁ ξ₂ : ℝ}, ξ₁ ≤ ξ₂ → ξ₂ - ξ₁ ≤ φ ξ₂ - φ ξ₁ := by
    intro ξ₁ ξ₂ hle
    have harg : ξ₁ * ‖a‖ ^ 2 + γ₀ ≤ ξ₂ * ‖a‖ ^ 2 + γ₀ :=
      add_le_add_left (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖a‖)) γ₀
    have hh : h (ξ₁ * ‖a‖ ^ 2 + γ₀) ≤ h (ξ₂ * ‖a‖ ^ 2 + γ₀) := hmono harg
    have hηh : η * h (ξ₁ * ‖a‖ ^ 2 + γ₀) ≤ η * h (ξ₂ * ‖a‖ ^ 2 + γ₀) :=
      mul_le_mul_of_nonneg_left hh hη
    have hid : φ ξ₂ - φ ξ₁ =
        (ξ₂ - ξ₁) + (η * h (ξ₂ * ‖a‖ ^ 2 + γ₀) - η * h (ξ₁ * ‖a‖ ^ 2 + γ₀)) := by
      dsimp [φ]
      ring
    linarith
  have hφ_strict : StrictMono φ := by
    intro ξ₁ ξ₂ hlt
    have hle := hφ_diff (le_of_lt hlt)
    linarith
  set u : ℝ := -|φ 0| - 1
  set v : ℝ := |φ 0| + 1
  have hu_le : u ≤ 0 := by
    have habs : 0 ≤ |φ 0| := abs_nonneg _
    linarith
  have hv_ge : 0 ≤ v := by
    have habs : 0 ≤ |φ 0| := abs_nonneg _
    linarith
  have hφ_u : φ u ≤ 0 := by
    have hle := hφ_diff hu_le
    have habs : φ 0 ≤ |φ 0| := le_abs_self _
    dsimp [u] at hle ⊢
    linarith
  have hφ_v : 0 ≤ φ v := by
    have hle := hφ_diff hv_ge
    have habs : -|φ 0| ≤ φ 0 := neg_abs_le _
    dsimp [v] at hle ⊢
    linarith
  obtain ⟨ξ, -, hξ⟩ :=
    intermediate_value_Icc (le_trans hu_le hv_ge) hφ_cont.continuousOn ⟨hφ_u, hφ_v⟩
  refine ⟨ξ, (hφ_iff ξ).mpr hξ, ?_⟩
  intro ξ' hξ'
  exact hφ_strict.injective (((hφ_iff ξ').mp hξ').trans hξ.symm)

/-- Existence and uniqueness of a solution `xNext` to the implicit SPPAM update
`sppamGlmImplicitStep` when `h` is continuous and monotone and `0 ≤ η`. -/
theorem existsUnique_sppamGlmImplicitStep {p : ℕ} (h : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ (Fin p))
    (hcont : Continuous h) (hmono : Monotone h) (hη : 0 ≤ η) :
    ∃! xNext : EuclideanSpace ℝ (Fin p), sppamGlmImplicitStep h a b η β xCurr xPrev xNext := by
  by_cases hη0 : η = 0
  · subst hη0
    refine ⟨xCurr + β • (xCurr - xPrev), ?_, ?_⟩
    · dsimp only
      rw [sppamGlmImplicitStep_def, zero_smul, add_zero]
    · intro y hy
      rw [sppamGlmImplicitStep_def, zero_smul, add_zero] at hy
      exact hy
  · obtain ⟨ξ, hξ, huniq⟩ := existsUnique_sppamGlmScalarEq h a b η β xCurr xPrev hcont hmono hη
    refine ⟨sppamGlmVectorUpdate a β xCurr xPrev ξ, sppamGlmImplicitStep_of_scalarEq hξ rfl, ?_⟩
    intro y hy
    obtain ⟨ξ', hξ', hy'⟩ := (sppamGlm_vector_iff_scalar h a b η β xCurr xPrev y hη0).mp hy
    rw [hy', huniq ξ' hξ']

/-- Sharp unordered interval bracketing: when `h` is monotone and `0 ≤ η`, every solution `ξ` of
`sppamGlmScalarEq` belongs to `Set.uIcc 0 (sppamGlmShiftedResidual h a b η β xCurr xPrev)`. -/
theorem sppamGlmScalarEq_mem_uIcc_shifted {p : ℕ} {h : ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {b η β : ℝ}
    {xCurr xPrev : EuclideanSpace ℝ (Fin p)} {ξ : ℝ}
    (hmono : Monotone h) (hη : 0 ≤ η)
    (hξ : sppamGlmScalarEq h a b η β xCurr xPrev ξ) :
    ξ ∈ Set.uIcc 0 (sppamGlmShiftedResidual h a b η β xCurr xPrev) := by
  rw [sppamGlmScalarEq_def, add_sub_assoc] at hξ
  rw [sppamGlmShiftedResidual_def]
  set γ₀ : ℝ := (1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ
  rcases le_total 0 ξ with h0 | h0
  · refine Set.mem_uIcc.mpr (Or.inl ⟨h0, ?_⟩)
    have harg : γ₀ ≤ ξ * ‖a‖ ^ 2 + γ₀ :=
      le_add_of_nonneg_left (mul_nonneg h0 (sq_nonneg ‖a‖))
    have hsub : b - h (ξ * ‖a‖ ^ 2 + γ₀) ≤ b - h γ₀ :=
      sub_le_sub_left (hmono harg) b
    calc ξ = η * (b - h (ξ * ‖a‖ ^ 2 + γ₀)) := hξ
      _ ≤ η * (b - h γ₀) := mul_le_mul_of_nonneg_left hsub hη
  · refine Set.mem_uIcc.mpr (Or.inr ⟨?_, h0⟩)
    have harg : ξ * ‖a‖ ^ 2 + γ₀ ≤ γ₀ :=
      add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg ‖a‖))
    have hsub : b - h γ₀ ≤ b - h (ξ * ‖a‖ ^ 2 + γ₀) :=
      sub_le_sub_left (hmono harg) b
    calc η * (b - h γ₀) ≤ η * (b - h (ξ * ‖a‖ ^ 2 + γ₀)) :=
        mul_le_mul_of_nonneg_left hsub hη
      _ = ξ := hξ.symm

/-- When `β = 0` (SPPA without momentum), every solution `ξ` of `sppamGlmScalarEq` belongs to
the unshifted unordered interval `Set.uIcc 0 (sppamGlmUnshiftedResidual h a b η xCurr)`. -/
theorem sppamGlmScalarEq_mem_uIcc_of_beta_zero {p : ℕ} {h : ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {b η : ℝ}
    {xCurr xPrev : EuclideanSpace ℝ (Fin p)} {ξ : ℝ}
    (hmono : Monotone h) (hη : 0 ≤ η)
    (hξ : sppamGlmScalarEq h a b η 0 xCurr xPrev ξ) :
    ξ ∈ Set.uIcc 0 (sppamGlmUnshiftedResidual h a b η xCurr) := by
  simpa [sppamGlmShiftedResidual_zero_beta] using
    sppamGlmScalarEq_mem_uIcc_shifted hmono hη hξ

/-! ### Linear and Poisson Regression Specializations and Counterexample -/

/-- Closed-form scalar multiplier characterization for linear regression (`h = id`) whenever
`1 + η * ‖a‖ ^ 2 ≠ 0`. -/
theorem sppamGlmScalarEq_id_iff {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ (Fin p)) (ξ : ℝ)
    (hdenom : 1 + η * ‖a‖ ^ 2 ≠ 0) :
    sppamGlmScalarEq id a b η β xCurr xPrev ξ ↔
      ξ = η * (b - ((1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ)) / (1 + η * ‖a‖ ^ 2) := by
  rw [sppamGlmScalarEq_def, id_eq, eq_div_iff hdenom]
  constructor <;> intro h
  · calc ξ * (1 + η * ‖a‖ ^ 2)
        = ξ + ξ * (η * ‖a‖ ^ 2) := by ring
      _ = η * (b - (ξ * ‖a‖ ^ 2 + (1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ)) +
            ξ * (η * ‖a‖ ^ 2) := by nth_rw 1 [h]
      _ = η * (b - ((1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ)) := by ring
  · calc ξ = ξ * (1 + η * ‖a‖ ^ 2) - ξ * (η * ‖a‖ ^ 2) := by ring
      _ = η * (b - ((1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ)) - ξ * (η * ‖a‖ ^ 2) := by
        rw [h]
      _ = η * (b - (ξ * ‖a‖ ^ 2 + (1 + β) * ⟪a, xCurr⟫_ℝ - β * ⟪a, xPrev⟫_ℝ)) := by ring

/-- Existence and uniqueness of the 1D scalar fixed-point multiplier for linear regression
(`h = id`) and any nonnegative step size `η`. -/
theorem existsUnique_sppamGlmScalarEq_id {p : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (b η β : ℝ) (xCurr xPrev : EuclideanSpace ℝ (Fin p)) (hη : 0 ≤ η) :
    ∃! ξ : ℝ, sppamGlmScalarEq id a b η β xCurr xPrev ξ :=
  existsUnique_sppamGlmScalarEq id a b η β xCurr xPrev continuous_id monotone_id hη

/-- Existence and uniqueness of the 1D scalar fixed-point multiplier for Poisson regression
(`h = Real.exp`) and any nonnegative step size `η`. -/
theorem existsUnique_sppamGlmScalarEq_exp {p : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (b η β : ℝ) (xCurr xPrev : EuclideanSpace ℝ (Fin p)) (hη : 0 ≤ η) :
    ∃! ξ : ℝ, sppamGlmScalarEq Real.exp a b η β xCurr xPrev ξ :=
  existsUnique_sppamGlmScalarEq Real.exp a b η β xCurr xPrev
    Real.continuous_exp Real.exp_strictMono.monotone hη

/-- Explicit counterexample showing that when `β ≠ 0`, a solution `ξ` to `sppamGlmScalarEq` need
not lie in the unshifted interval `Set.uIcc 0 (sppamGlmUnshiftedResidual id a b η xCurr)`. -/
theorem alg_sppamGlm_interval_counterexample :
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let b : ℝ := 0
    let η : ℝ := 1
    let β : ℝ := 9 / 10
    let xCurr : EuclideanSpace ℝ (Fin 1) := 0
    let xPrev : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let ξ : ℝ := -9 / 20
    sppamGlmUnshiftedResidual id a b η xCurr = 0 ∧
      sppamGlmScalarEq id a b η β xCurr xPrev ξ ∧
      ξ ∉ Set.uIcc 0 (sppamGlmUnshiftedResidual id a b η xCurr) := by
  intro a b η β xCurr xPrev ξ
  have ha_norm : ‖a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [a]
  have ha_curr : ⟪a, xCurr⟫_ℝ = 0 := inner_zero_right a
  have ha_prev : ⟪a, xPrev⟫_ℝ = -1 := by
    rw [PiLp.inner_apply]
    simp [a, xPrev]
  have hres : sppamGlmUnshiftedResidual id a b η xCurr = 0 := by
    rw [sppamGlmUnshiftedResidual_def, id_eq, ha_curr]
    norm_num [b, η]
  refine ⟨hres, ?_, ?_⟩
  · rw [sppamGlmScalarEq_def, id_eq, ha_norm, ha_curr, ha_prev]
    norm_num [b, η, β, ξ]
  · rw [hres, Set.uIcc_self, Set.mem_singleton_iff]
    norm_num [ξ]

/-! ### Linear and Poisson GLM Objectives, Strong Convexity, and Non-Smoothness -/

/-- Single-sample linear regression loss `(1 / 2) * (⟪a, x⟫_ℝ - b) ^ 2` corresponding to mean
function `h(γ) = γ`. -/
noncomputable def glmLinearLoss {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * (⟪a, x⟫_ℝ - b) ^ 2

/-- Defining formula for `glmLinearLoss`. -/
theorem glmLinearLoss_def {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    glmLinearLoss a b x = (1 / 2 : ℝ) * (⟪a, x⟫_ℝ - b) ^ 2 := rfl

/-- Single-sample Poisson regression negative log-likelihood `Real.exp ⟪a, x⟫_ℝ - b * ⟪a, x⟫_ℝ`
corresponding to mean function `h(γ) = Real.exp γ`. -/
noncomputable def glmPoissonLoss {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.exp ⟪a, x⟫_ℝ - b * ⟪a, x⟫_ℝ

/-- Defining formula for `glmPoissonLoss`. -/
theorem glmPoissonLoss_def {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    glmPoissonLoss a b x = Real.exp ⟪a, x⟫_ℝ - b * ⟪a, x⟫_ℝ := rfl

private lemma hasGradientAt_glmLinearLoss {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (glmLinearLoss a b) (-((b - id ⟪a, x⟫_ℝ) • a)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ ⟪a, y⟫_ℝ - b)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) a) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) a).hasFDerivAt.sub_const b
  have hsq := (hlin.pow 2).const_mul (1 / 2 : ℝ)
  refine hsq.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, starRingEnd_apply, star_trivial,
    smul_eq_mul, inner_neg_left, inner_smul_left, id_eq, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  ring

/-- Gradient of `glmLinearLoss a b` at `x`:
`gradient (glmLinearLoss a b) x = -((b - ⟪a, x⟫_ℝ) • a)`. -/
@[simp, grind =]
theorem gradient_glmLinearLoss {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    gradient (glmLinearLoss a b) x = -((b - id ⟪a, x⟫_ℝ) • a) :=
  (hasGradientAt_glmLinearLoss a b x).gradient

private lemma hasGradientAt_glmPoissonLoss {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (glmPoissonLoss a b) (-((b - Real.exp ⟪a, x⟫_ℝ) • a)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ ⟪a, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) a) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) a).hasFDerivAt
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ Real.exp ⟪a, y⟫_ℝ)
      (Real.exp ⟪a, x⟫_ℝ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) a) x :=
    (Real.hasDerivAt_exp ⟪a, x⟫_ℝ).comp_hasFDerivAt x ha
  have hsub := hexp.sub (ha.const_mul b)
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply, starRingEnd_apply,
    star_trivial, smul_eq_mul, inner_neg_left, inner_smul_left]
  ring

/-- Gradient of `glmPoissonLoss a b` at `x`:
`gradient (glmPoissonLoss a b) x = -((b - Real.exp ⟪a, x⟫_ℝ) • a)`. -/
@[simp, grind =]
theorem gradient_glmPoissonLoss {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    gradient (glmPoissonLoss a b) x = -((b - Real.exp ⟪a, x⟫_ℝ) • a) :=
  (hasGradientAt_glmPoissonLoss a b x).gradient

/-- Equivalence between `sppamGlmImplicitStep id` and the implicit gradient step for
`glmLinearLoss`. -/
theorem sppamGlmImplicitStep_linear_iff {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev xNext : EuclideanSpace ℝ (Fin p)) :
    sppamGlmImplicitStep id a b η β xCurr xPrev xNext ↔
      xNext = xCurr - η • gradient (glmLinearLoss a b) xNext + β • (xCurr - xPrev) := by
  rw [sppamGlmImplicitStep_def, gradient_glmLinearLoss, smul_neg, sub_neg_eq_add]

/-- Equivalence between `sppamGlmImplicitStep Real.exp` and the implicit gradient step for
`glmPoissonLoss`. -/
theorem sppamGlmImplicitStep_poisson_iff {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b η β : ℝ)
    (xCurr xPrev xNext : EuclideanSpace ℝ (Fin p)) :
    sppamGlmImplicitStep Real.exp a b η β xCurr xPrev xNext ↔
      xNext = xCurr - η • gradient (glmPoissonLoss a b) xNext + β • (xCurr - xPrev) := by
  rw [sppamGlmImplicitStep_def, gradient_glmPoissonLoss, smul_neg, sub_neg_eq_add]

/-- Strong convexity of the finite-sum linear regression empirical risk objective
`x ↦ (1 / n) * ∑ i, glmLinearLoss (a i) (b i) x` when the sample covariance matrix dominates
`μ • 1` in the Loewner order. -/
theorem strongConvexOn_glmLinearErmLoss {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) {μ : ℝ}
    (hcov : μ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
      (1 / (n : ℝ)) • ∑ i : Fin n,
        Matrix.vecMulVec (WithLp.ofLp (a i)) (WithLp.ofLp (a i))) :
    StrongConvexOn Set.univ μ
      (fun x : EuclideanSpace ℝ (Fin p) ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, glmLinearLoss (a i) (b i) x) := by
  let f : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, glmLinearLoss (a i) (b i) x
  have hPos : (((1 / (n : ℝ)) • ∑ i : Fin n,
      Matrix.vecMulVec (WithLp.ofLp (a i)) (WithLp.ofLp (a i))) -
      μ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := Matrix.le_iff.mp hcov
  have hQuad : ∀ z : EuclideanSpace ℝ (Fin p),
      μ * ‖z‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ⟪a i, z⟫_ℝ ^ 2 := by
    intro z
    have hdot := hPos.dotProduct_mulVec_nonneg (WithLp.ofLp z)
    have hz_norm : WithLp.ofLp z ⬝ᵥ WithLp.ofLp z = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq z, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hsum : WithLp.ofLp z ⬝ᵥ
        ((∑ i : Fin n, Matrix.vecMulVec (WithLp.ofLp (a i)) (WithLp.ofLp (a i))) *ᵥ
          WithLp.ofLp z) = ∑ i : Fin n, ⟪a i, z⟫_ℝ ^ 2 := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, sq]
      simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, smul_mulVec, one_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsum, hz_norm] at hdot
    linarith
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hid : f (s • x + t • y) =
      s * f x + t * f y -
        s * t * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * ⟪a i, x - y⟫_ℝ ^ 2) := by
    dsimp only [f]
    simp only [glmLinearLoss, inner_add_right, real_inner_smul_right, inner_sub_right]
    have hs2 : s - s ^ 2 = s * t := by linear_combination -s * hst
    have ht2 : t - t ^ 2 = s * t := by linear_combination -t * hst
    have hterm : ∀ i : Fin n,
        (1 / 2 : ℝ) * (s * ⟪a i, x⟫_ℝ + t * ⟪a i, y⟫_ℝ - b i) ^ 2 =
          s * ((1 / 2 : ℝ) * (⟪a i, x⟫_ℝ - b i) ^ 2) +
          t * ((1 / 2 : ℝ) * (⟪a i, y⟫_ℝ - b i) ^ 2) -
          s * t * ((1 / 2 : ℝ) * (⟪a i, x⟫_ℝ - ⟪a i, y⟫_ℝ) ^ 2) := by
      intro i
      have h1 : (s * ⟪a i, x⟫_ℝ + t * ⟪a i, y⟫_ℝ - b i) =
          s * (⟪a i, x⟫_ℝ - b i) + t * (⟪a i, y⟫_ℝ - b i) := by
        calc s * ⟪a i, x⟫_ℝ + t * ⟪a i, y⟫_ℝ - b i
            = s * ⟪a i, x⟫_ℝ + t * ⟪a i, y⟫_ℝ - (s + t) * b i := by rw [hst, one_mul]
          _ = s * (⟪a i, x⟫_ℝ - b i) + t * (⟪a i, y⟫_ℝ - b i) := by ring
      rw [h1]
      linear_combination -(1 / 2 : ℝ) * (⟪a i, x⟫_ℝ - b i) ^ 2 * hs2 -
        (1 / 2 : ℝ) * (⟪a i, y⟫_ℝ - b i) ^ 2 * ht2
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hle : s * t * (μ / 2 * ‖x - y‖ ^ 2) ≤
      s * t * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * ⟪a i, x - y⟫_ℝ ^ 2) := by
    have hst_nn : 0 ≤ s * t := mul_nonneg hs ht
    have hq := hQuad (x - y)
    have hpull : (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * ⟪a i, x - y⟫_ℝ ^ 2 =
        (1 / 2 : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, ⟪a i, x - y⟫_ℝ ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    rw [hpull]
    nlinarith
  simp only [smul_eq_mul]
  change f (s • x + t • y) ≤ s * f x + t * f y - s * t * (μ / 2 * ‖x - y‖ ^ 2)
  linarith

/-- Non-`L`-smoothness of the Poisson regression objective `glmPoissonLoss a b`: whenever `a ≠ 0`,
there is no `L : ℝ` such that `glmPoissonLoss a b` has an `L`-Lipschitz continuous gradient. -/
theorem not_hasLipschitzGrad_glmPoissonLoss {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (ha : a ≠ 0) :
    ¬ ∃ L : ℝ, TauCeti.HasLipschitzGrad L (glmPoissonLoss a b)
      (gradient (glmPoissonLoss a b)) := by
  rintro ⟨L, hL⟩
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hL_nn : 0 ≤ L := hL.nonneg
  set u : ℝ := 2 * (L + 1) / ‖a‖ ^ 2
  have hu_pos : 0 < u := by positivity
  set t : ℝ := u / ‖a‖ ^ 2
  have ht_pos : 0 < t := by positivity
  have hinner_t : ⟪a, t • a⟫_ℝ = u := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (sq_pos_of_pos ha_pos).ne']
  have hexp_bound : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hlip := hL.lipschitz (t • a) 0
  rw [gradient_glmPoissonLoss, gradient_glmPoissonLoss, inner_zero_right, Real.exp_zero,
    sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip
  have hdiff_grad : -((b - Real.exp ⟪a, t • a⟫_ℝ) • a) - -((b - 1) • a) =
      (Real.exp u - 1) • a := by
    rw [hinner_t]
    module
  have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu_pos.le
  rw [hdiff_grad, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hexp_ge1)] at hlip
  have hlow : (u ^ 2 / 2) * ‖a‖ ≤ (Real.exp u - 1) * ‖a‖ :=
    mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
  have hupp : L * (t * ‖a‖) = L * (u / ‖a‖) := by
    dsimp only [t]
    field_simp
  have hineq : (u ^ 2 / 2) * ‖a‖ ≤ L * (u / ‖a‖) := hlow.trans (hlip.trans_eq hupp)
  have hmul : (u ^ 2 / 2) * ‖a‖ ^ 2 ≤ L * u := by
    calc (u ^ 2 / 2) * ‖a‖ ^ 2 = ((u ^ 2 / 2) * ‖a‖) * ‖a‖ := by ring
      _ ≤ (L * (u / ‖a‖)) * ‖a‖ := mul_le_mul_of_nonneg_right hineq ha_pos.le
      _ = L * u := by field_simp
  have hdiv : (u / 2) * ‖a‖ ^ 2 ≤ L := by
    have hu_eq : (u ^ 2 / 2) * ‖a‖ ^ 2 = ((u / 2) * ‖a‖ ^ 2) * u := by ring
    rw [hu_eq] at hmul
    exact le_of_mul_le_mul_right hmul hu_pos
  have hval : (u / 2) * ‖a‖ ^ 2 = L + 1 := by
    dsimp only [u]
    field_simp
  linarith

end Papers.arxiv_2111_06171
