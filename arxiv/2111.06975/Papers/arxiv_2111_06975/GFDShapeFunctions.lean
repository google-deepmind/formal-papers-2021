module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos A. Mountris, Leiting Dong, Yue
   Guan, Satya N. Atluri, Esther Pueyo, "Meshfree implementation of the cardiac monodomain model
   through the Fragile Points Method", arXiv:2111.06975, https://arxiv.org/abs/2111.06975.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Generalized Finite Difference Shape Functions for the Fragile Points Method

This module formalizes the construction and analytical properties of the local linear trial and
test functions of the Fragile Points Method (FPM) via Generalized Finite Differences (GFD),
following Section 2.2 of Mountris, Dong, Guan, Atluri, and Pueyo (arXiv:2111.06975v2):

1. **Weighted GFD discrete `L²` functional (`gfdObjective`)**: measures the weighted squared
   first-order Taylor residual across a compact support cloud `xSupp` around a subdomain center
   `x₀`. Under constant unit weights it reduces to the Euclidean least-squares residual
   `‖A g - (I₁ V₀ + I₂ VSupp)‖²`.
2. **Design matrix `A`, difference operator `[I₁ I₂]`, and gradient matrix `B`**: defines
   `gfdDesignMatrix`, `gfdDiffLeft`, `gfdDiffRight`, `gfdDiffMatrix`, `gfdGradMatrix`, and the
   weighted counterpart `gfdWeightedGradMatrix`. Under full column rank (`Function.Injective
   A.mulVec`, equivalently column linear independence or spanning displacements), proves symmetry,
   positive definiteness, and invertibility of `Aᵀ * A` and `Aᵀ * diagonal w * A` (`w > 0`), the
   normal equations, and global least-squares uniqueness via `Matrix.isLeastSquaresSol_tfae`.
3. **FPM shape functions `N(x)` and local linear trial function `V_h(x)`**: defines
   `fpmShapeRow` and `fpmTrialFun`, proves equivalence with the Taylor expansion `V₀ + ⟪x - x₀,
   B V_E⟫`, the Kronecker delta property at `x₀`, unconditional constant reproduction and partition
   of unity, exact linear completeness under full column rank, and constant spatial gradient
   everywhere (`HasFDerivAt`, `HasGradientAt`, `gradient`).
4. **Non-vacuity and inter-subdomain discontinuity witnesses**: constructs a concrete 2D unit
   stencil (`d = 2, m = 2`), an overdetermined 1D stencil (`d = 1, m = 2`), and an adjacent 2D
   subdomain pair sharing a Voronoi interface where `V_h` exhibits a jump discontinuity.

## Main declarations

- `Papers.arxiv_2111_06975.gfdObjective`, `Papers.arxiv_2111_06975.gfdDesignMatrix`,
  `Papers.arxiv_2111_06975.gfdDiffLeft`, `Papers.arxiv_2111_06975.gfdDiffRight`,
  `Papers.arxiv_2111_06975.gfdDiffMatrix`, `Papers.arxiv_2111_06975.gfdGradMatrix`,
  `Papers.arxiv_2111_06975.gfdWeightedGradMatrix`.
- `Papers.arxiv_2111_06975.gfdObjective_const_one_eq_norm_sq`,
  `Papers.arxiv_2111_06975.posDef_transpose_mul_self_of_mulVec_injective`,
  `Papers.arxiv_2111_06975.gfdGradMatrix_isLeastSquaresSol`,
  `Papers.arxiv_2111_06975.existsUnique_minimizer_gfdObjective`,
  `Papers.arxiv_2111_06975.existsUnique_minimizer_weighted_gfdObjective`.
- `Papers.arxiv_2111_06975.fpmShapeRow`, `Papers.arxiv_2111_06975.fpmTrialFun`,
  `Papers.arxiv_2111_06975.fpmTrialFun_eq_add_inner`,
  `Papers.arxiv_2111_06975.fpmShapeRow_self`,
  `Papers.arxiv_2111_06975.sum_fpmShapeRow_eq_one`,
  `Papers.arxiv_2111_06975.fpmTrialFun_const`,
  `Papers.arxiv_2111_06975.fpmTrialFun_affine`,
  `Papers.arxiv_2111_06975.gradient_fpmTrialFun`.
- `Papers.arxiv_2111_06975.unitStencil_mulVec_injective`,
  `Papers.arxiv_2111_06975.overdet1dGrad_eq`,
  `Papers.arxiv_2111_06975.adjacentSubdomains_discontinuous_at_interface`.

## Source correspondence

- Section 2.2 (`arXiv:2111.06975v2`): `gfdObjective`, `gfdDesignMatrix`, `gfdDiffLeft`,
  `gfdDiffRight`, `gfdDiffMatrix`, `gfdGradMatrix`, `fpmShapeRow`, `fpmTrialFun`, and their
  least-squares, reproduction, gradient, and discontinuity theorems.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_06975

/-! ### Weighted GFD functional, design matrix, and difference operator -/

section GFDMatrices

/-- The weighted Generalized Finite Difference (GFD) discrete `L²` objective functional
`J(g) = ∑ i, w i * (⟪xSupp i - x₀, g⟫_ℝ - (VSupp i - V₀)) ^ 2` for estimating the gradient `g`
at `x₀` from support coordinates `xSupp` and nodal values `V₀`, `VSupp`. -/
noncomputable def gfdObjective {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (V₀ : ℝ)
    (VSupp : Fin m → ℝ) (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, w i * (⟪xSupp i - x₀, g⟫_ℝ - (VSupp i - V₀)) ^ 2

/-- Definitional formula for `gfdObjective`. -/
theorem gfdObjective_def {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (V₀ : ℝ)
    (VSupp : Fin m → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp w V₀ VSupp g =
      ∑ i : Fin m, w i * (⟪xSupp i - x₀, g⟫_ℝ - (VSupp i - V₀)) ^ 2 := rfl

/-- Evaluating `gfdObjective` with identically zero weights gives `0`. -/
@[simp, grind =]
theorem gfdObjective_zero_weight {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V₀ : ℝ) (VSupp : Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp 0 V₀ VSupp g = 0 := by
  simp [gfdObjective]

/-- The `m × d` GFD design matrix `A` whose `i`-th row is the coordinate displacement
`xSupp i - x₀` in `ℝ^d`. -/
def gfdDesignMatrix {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (xSupp i - x₀) j

/-- Definitional formula for `gfdDesignMatrix`. -/
theorem gfdDesignMatrix_def {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdDesignMatrix x₀ xSupp = Matrix.of fun i j ↦ (xSupp i - x₀) j := rfl

/-- Entrywise evaluation of `gfdDesignMatrix`. -/
@[simp, grind =]
theorem gfdDesignMatrix_apply {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) (j : Fin d) :
    gfdDesignMatrix x₀ xSupp i j = (xSupp i - x₀) j := rfl

private lemma inner_euclideanSpace_eq_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ j : Fin d, u j * v j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Action of `gfdDesignMatrix` on a vector `v : Fin d → ℝ` via `mulVec`. -/
@[simp, grind =]
theorem gfdDesignMatrix_mulVec_apply {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (gfdDesignMatrix x₀ xSupp *ᵥ g.ofLp) i = ⟪xSupp i - x₀, g⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, inner_euclideanSpace_eq_sum]
  rfl

/-- Coordinate evaluation of `(gfdDesignMatrix x₀ xSupp).toEuclideanLin g`. -/
@[simp, grind =]
theorem gfdDesignMatrix_toEuclideanLin_apply {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (gfdDesignMatrix x₀ xSupp).toEuclideanLin g i = ⟪xSupp i - x₀, g⟫_ℝ := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- The `m × 1` matrix `I₁` with all entries `-1`, acting on the central nodal value `V₀` in the
difference vector `I₁ V₀ + I₂ VSupp`. -/
def gfdDiffLeft (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -1

/-- Definitional formula for `gfdDiffLeft`. -/
theorem gfdDiffLeft_def (m : ℕ) :
    gfdDiffLeft m = Matrix.of fun _ _ ↦ -1 := rfl

/-- Entrywise evaluation of `gfdDiffLeft`. -/
@[simp, grind =]
theorem gfdDiffLeft_apply (m : ℕ) (i : Fin m) (j : Fin 1) :
    gfdDiffLeft m i j = -1 := rfl

/-- The `m × m` identity matrix `I₂`, acting on the support nodal values `VSupp` in the
difference vector `I₁ V₀ + I₂ VSupp`. -/
def gfdDiffRight (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := 1

/-- Definitional formula for `gfdDiffRight`. -/
theorem gfdDiffRight_def (m : ℕ) : gfdDiffRight m = 1 := rfl

/-- Entrywise evaluation of `gfdDiffRight`. -/
@[simp, grind =]
theorem gfdDiffRight_apply (m : ℕ) (i j : Fin m) :
    gfdDiffRight m i j = if i = j then 1 else 0 := rfl

/-- The `m × (m + 1)` GFD difference matrix `[I₁ I₂]` mapping nodal patch values
`V_E = [V₀, V₁, …, V_m]^T` to the increments `(V_E (Fin.succ i) - V_E 0)_{i < m}`. -/
def gfdDiffMatrix (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (-1 : ℝ) (fun k ↦ if i = k then 1 else 0) j

/-- Definitional formula for `gfdDiffMatrix`. -/
theorem gfdDiffMatrix_def (m : ℕ) :
    gfdDiffMatrix m =
      Matrix.of fun i j ↦ Fin.cases (-1 : ℝ) (fun k ↦ if i = k then 1 else 0) j := rfl

/-- First-column entry of `gfdDiffMatrix` (matching `I₁`). -/
@[simp, grind =]
theorem gfdDiffMatrix_apply_zero (m : ℕ) (i : Fin m) :
    gfdDiffMatrix m i 0 = -1 := rfl

/-- Support-column entry of `gfdDiffMatrix` (matching `I₂`). -/
@[simp, grind =]
theorem gfdDiffMatrix_apply_succ (m : ℕ) (i k : Fin m) :
    gfdDiffMatrix m i (Fin.succ k) = if i = k then 1 else 0 := rfl

/-- Action of `gfdDiffMatrix m` on a nodal patch vector `V_E : Fin (m + 1) → ℝ`. -/
@[simp, grind =]
theorem gfdDiffMatrix_mulVec_apply (m : ℕ) (V_E : Fin (m + 1) → ℝ) (i : Fin m) :
    (gfdDiffMatrix m *ᵥ V_E) i = V_E (Fin.succ i) - V_E 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, gfdDiffMatrix_apply_zero,
    gfdDiffMatrix_apply_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring

/-- Block splitting `[I₁ I₂] V_E = I₁ V₀ + I₂ VSupp`. -/
theorem gfdDiffMatrix_mulVec_eq_add (m : ℕ) (V_E : Fin (m + 1) → ℝ) :
    gfdDiffMatrix m *ᵥ V_E =
      gfdDiffLeft m *ᵥ (fun _ ↦ V_E 0) + gfdDiffRight m *ᵥ (fun i ↦ V_E (Fin.succ i)) := by
  ext i
  rw [gfdDiffMatrix_mulVec_apply]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, gfdDiffLeft_apply,
    gfdDiffRight_def, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Every constant nodal vector lies in the kernel of `gfdDiffMatrix m`. -/
theorem gfdDiffMatrix_mulVec_const (m : ℕ) (c : ℝ) :
    gfdDiffMatrix m *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp

/-- Under nonnegative weights `0 ≤ w i`, `gfdObjective` equals the squared Euclidean norm of
`(diagonal (Real.sqrt ∘ w) * A) g - diagonal (Real.sqrt ∘ w) (VSupp - V₀)`. -/
theorem gfdObjective_eq_norm_sq_weighted {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (V₀ : ℝ) (VSupp : Fin m → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp w V₀ VSupp g =
      ‖(Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * gfdDesignMatrix x₀ xSupp).toEuclideanLin g -
        WithLp.toLp 2 (fun i ↦ Real.sqrt (w i) * (VSupp i - V₀))‖ ^ 2 := by
  rw [gfdObjective_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp :
      ((Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * gfdDesignMatrix x₀ xSupp).toEuclideanLin g -
          WithLp.toLp 2 (fun i ↦ Real.sqrt (w i) * (VSupp i - V₀))) i =
        Real.sqrt (w i) * (⟪xSupp i - x₀, g⟫_ℝ - (VSupp i - V₀)) := by
    simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, gfdDesignMatrix_mulVec_apply]
    ring
  rw [hcomp, mul_pow, Real.sq_sqrt (hw i)]

/-- Under constant unit weights `w = fun _ ↦ 1`, `gfdObjective` equals the squared Euclidean norm
`‖A g - (I₁ V₀ + I₂ VSupp)‖ ^ 2`. -/
theorem gfdObjective_const_one_eq_norm_sq {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V₀ : ℝ) (VSupp : Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp (fun _ ↦ 1) V₀ VSupp g =
      ‖(gfdDesignMatrix x₀ xSupp).toEuclideanLin g -
        ((gfdDiffLeft m).toEuclideanLin (WithLp.toLp 2 fun _ ↦ V₀) +
          (gfdDiffRight m).toEuclideanLin (WithLp.toLp 2 VSupp))‖ ^ 2 := by
  rw [gfdObjective_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrhs :
      ((gfdDiffLeft m).toEuclideanLin (WithLp.toLp 2 fun _ ↦ V₀) +
          (gfdDiffRight m).toEuclideanLin (WithLp.toLp 2 VSupp)) i =
        VSupp i - V₀ := by
    simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, gfdDiffLeft_apply, gfdDiffRight_def, Matrix.one_mulVec]
    ring
  rw [PiLp.sub_apply, gfdDesignMatrix_toEuclideanLin_apply, hrhs, one_mul]

/-- Constant-weight `gfdObjective` expressed directly in terms of `gfdDiffMatrix m *ᵥ V_E`. -/
theorem gfdObjective_const_one_eq_norm_sq_diff {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i)) g =
      ‖(gfdDesignMatrix x₀ xSupp).toEuclideanLin g -
        WithLp.toLp 2 (gfdDiffMatrix m *ᵥ V_E)‖ ^ 2 := by
  rw [gfdObjective_const_one_eq_norm_sq]
  congr 2
  refine congrArg (_ - ·) ?_
  ext i
  change ((gfdDiffLeft m).toEuclideanLin (WithLp.toLp 2 fun _ ↦ V_E 0) +
      (gfdDiffRight m).toEuclideanLin (WithLp.toLp 2 fun i ↦ V_E (Fin.succ i))) i =
    (gfdDiffMatrix m *ᵥ V_E) i
  rw [gfdDiffMatrix_mulVec_apply]
  simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, gfdDiffLeft_apply, gfdDiffRight_def, Matrix.one_mulVec]
  ring

end GFDMatrices

/-! ### Gradient matrix, normal equations, and least-squares optimality -/

section GradientMatrixAndOptimality

/-- The `d × (m + 1)` GFD gradient matrix `B = (Aᵀ * A)⁻¹ * Aᵀ * [I₁ I₂]` mapping patch nodal
values `V_E` to the estimated gradient `B *ᵥ V_E` at `x₀`. When `A = gfdDesignMatrix x₀ xSupp` has
full column rank (`Function.Injective A.mulVec`), `B = A.pinv * gfdDiffMatrix m`. -/
noncomputable def gfdGradMatrix {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin (m + 1)) ℝ :=
  let A := gfdDesignMatrix x₀ xSupp
  ((Aᵀ * A)⁻¹ * Aᵀ) * gfdDiffMatrix m

/-- Definitional formula for `gfdGradMatrix`. -/
theorem gfdGradMatrix_def {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdGradMatrix x₀ xSupp =
      ((gfdDesignMatrix x₀ xSupp)ᵀ * gfdDesignMatrix x₀ xSupp)⁻¹ *
        (gfdDesignMatrix x₀ xSupp)ᵀ * gfdDiffMatrix m := rfl

/-- The `d × (m + 1)` weighted GFD gradient matrix
`((Aᵀ * diagonal w * A)⁻¹ * (Aᵀ * diagonal w)) * [I₁ I₂]` for weight vector `w : Fin m → ℝ`. -/
noncomputable def gfdWeightedGradMatrix {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) : Matrix (Fin d) (Fin (m + 1)) ℝ :=
  let A := gfdDesignMatrix x₀ xSupp
  ((Aᵀ * Matrix.diagonal w * A)⁻¹ * (Aᵀ * Matrix.diagonal w)) * gfdDiffMatrix m

/-- Definitional formula for `gfdWeightedGradMatrix`. -/
theorem gfdWeightedGradMatrix_def {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    gfdWeightedGradMatrix x₀ xSupp w =
      ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w * gfdDesignMatrix x₀ xSupp)⁻¹ *
        ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w) * gfdDiffMatrix m := rfl

/-- For unit weights `w = fun _ ↦ 1`, `gfdWeightedGradMatrix` reduces to `gfdGradMatrix`. -/
@[simp, grind =]
theorem gfdWeightedGradMatrix_const_one {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdWeightedGradMatrix x₀ xSupp (fun _ ↦ 1) = gfdGradMatrix x₀ xSupp := by
  simp [gfdWeightedGradMatrix_def, gfdGradMatrix_def]

private lemma conjTranspose_eq_transpose_real {p q : Type*} (M : Matrix p q ℝ) : Mᴴ = Mᵀ := by
  ext i j
  simp

/-- Full column rank of `gfdDesignMatrix x₀ xSupp` (`Function.Injective A.mulVec`) is equivalent
to linear independence of its columns. -/
theorem gfdDesignMatrix_mulVec_injective_iff_linearIndependent {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec ↔
      LinearIndependent ℝ (fun j : Fin d ↦ fun i : Fin m ↦ (xSupp i - x₀) j) := by
  rw [Fintype.linearIndependent_iff]
  have hmul (v : Fin d → ℝ) :
      (∑ j : Fin d, v j • fun i : Fin m ↦ (xSupp i - x₀) j) =
        gfdDesignMatrix x₀ xSupp *ᵥ v := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨fun hinj v hv j ↦ ?_, fun hli u v huv ↦ ?_⟩
  · have hzero : gfdDesignMatrix x₀ xSupp *ᵥ v = gfdDesignMatrix x₀ xSupp *ᵥ 0 := by
      rw [Matrix.mulVec_zero, ← hmul, hv]
    exact congrFun (hinj hzero) j
  · have hsub : gfdDesignMatrix x₀ xSupp *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    rw [← hmul] at hsub
    exact funext fun j ↦ sub_eq_zero.mp (hli (u - v) hsub j)

/-- `gfdDesignMatrix x₀ xSupp` has injective `mulVec` iff no nonzero vector in `ℝ^d` is
orthogonal to all support displacements `xSupp i - x₀`. -/
theorem gfdDesignMatrix_mulVec_injective_iff_orth_eq_zero {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec ↔
      ∀ g : EuclideanSpace ℝ (Fin d), (∀ i : Fin m, ⟪xSupp i - x₀, g⟫_ℝ = 0) → g = 0 := by
  refine ⟨fun hinj g hg ↦ ?_, fun horth u v huv ↦ ?_⟩
  · have hzero : gfdDesignMatrix x₀ xSupp *ᵥ g.ofLp = gfdDesignMatrix x₀ xSupp *ᵥ 0 := by
      ext i
      simpa [gfdDesignMatrix_mulVec_apply] using hg i
    exact (WithLp.ofLp_injective 2) (hinj hzero)
  · have hsub : ∀ i : Fin m, ⟪xSupp i - x₀, WithLp.toLp 2 (u - v)⟫_ℝ = 0 := by
      intro i
      rw [← gfdDesignMatrix_mulVec_apply, WithLp.ofLp_toLp, Matrix.mulVec_sub, huv, sub_self,
        Pi.zero_apply]
    have h0 := congrArg WithLp.ofLp (horth (WithLp.toLp 2 (u - v)) hsub)
    exact sub_eq_zero.mp h0

/-- `gfdDesignMatrix x₀ xSupp` has injective `mulVec` iff the support displacements
`xSupp i - x₀` span `EuclideanSpace ℝ (Fin d)`. -/
theorem gfdDesignMatrix_mulVec_injective_iff_span_eq_top {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec ↔
      Submodule.span ℝ (Set.range fun i : Fin m ↦ xSupp i - x₀) = ⊤ := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin m ↦ xSupp i - x₀)
  rw [gfdDesignMatrix_mulVec_injective_iff_orth_eq_zero]
  have horth_iff :
      (∀ g : EuclideanSpace ℝ (Fin d), (∀ i : Fin m, ⟪xSupp i - x₀, g⟫_ℝ = 0) → g = 0) ↔
        Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    refine ⟨fun h g hg ↦ h g fun i ↦ ?_, fun h g hg ↦ h g ?_⟩
    · have hmem : xSupp i - x₀ ∈ S := Submodule.subset_span ⟨i, rfl⟩
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' S g).mp hg (xSupp i - x₀) hmem
    · rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨i, rfl⟩ := hmem
        exact hg i
      | zero => exact inner_zero_left _
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul r _ _ ha => rw [inner_smul_left, ha, mul_zero]
  exact horth_iff.trans Submodule.orthogonal_eq_bot_iff

/-- When `gfdDesignMatrix x₀ xSupp` has injective `mulVec`, its Gram matrix `Aᵀ * A` is symmetric
positive definite. -/
theorem posDef_transpose_mul_self_of_mulVec_injective {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    ((gfdDesignMatrix x₀ xSupp)ᵀ * gfdDesignMatrix x₀ xSupp).PosDef := by
  rw [← conjTranspose_eq_transpose_real]
  exact Matrix.PosDef.conjTranspose_mul_self _ hA

/-- When the columns of `gfdDesignMatrix x₀ xSupp` are linearly independent, `Aᵀ * A` is
symmetric positive definite. -/
theorem posDef_transpose_mul_self_of_linearIndependent {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun i : Fin m ↦ (xSupp i - x₀) j)) :
    ((gfdDesignMatrix x₀ xSupp)ᵀ * gfdDesignMatrix x₀ xSupp).PosDef :=
  posDef_transpose_mul_self_of_mulVec_injective x₀ xSupp
    ((gfdDesignMatrix_mulVec_injective_iff_linearIndependent x₀ xSupp).mpr hli)

/-- When `gfdDesignMatrix x₀ xSupp` has injective `mulVec`, the normal matrix `Aᵀ * A` is
invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_of_mulVec_injective {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    IsUnit ((gfdDesignMatrix x₀ xSupp)ᵀ * gfdDesignMatrix x₀ xSupp) :=
  (posDef_transpose_mul_self_of_mulVec_injective x₀ xSupp hA).isUnit

/-- When the columns of `gfdDesignMatrix x₀ xSupp` are linearly independent, `Aᵀ * A` is
invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_of_linearIndependent {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun i : Fin m ↦ (xSupp i - x₀) j)) :
    IsUnit ((gfdDesignMatrix x₀ xSupp)ᵀ * gfdDesignMatrix x₀ xSupp) :=
  (posDef_transpose_mul_self_of_linearIndependent x₀ xSupp hli).isUnit

/-- The unweighted normal matrix `Aᵀ * A` is symmetric (`IsSymm`). -/
theorem isSymm_transpose_mul_self {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    ((gfdDesignMatrix x₀ xSupp)ᵀ * gfdDesignMatrix x₀ xSupp).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The weighted normal matrix `Aᵀ * diagonal w * A` is symmetric (`IsSymm`) for any weight
vector `w`. -/
theorem isSymm_transpose_mul_diagonal_mul_self {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w * gfdDesignMatrix x₀ xSupp).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- For strictly positive weights `∀ i, 0 < w i` and full-column-rank `A`, the weighted normal
matrix `Aᵀ * diagonal w * A` is symmetric positive definite. -/
theorem posDef_transpose_mul_diagonal_mul_self {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w * gfdDesignMatrix x₀ xSupp).PosDef := by
  rw [← conjTranspose_eq_transpose_real]
  exact (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hA

/-- For strictly positive weights `∀ i, 0 < w i` and full-column-rank `A`, the weighted normal
matrix `Aᵀ * diagonal w * A` is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_diagonal_mul_self {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    IsUnit ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w * gfdDesignMatrix x₀ xSupp) :=
  (posDef_transpose_mul_diagonal_mul_self x₀ xSupp hw hA).isUnit

/-- Under full column rank, `gfdGradMatrix` coincides with `A.pinv * gfdDiffMatrix m`. -/
theorem gfdGradMatrix_eq_pinv_mul {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    gfdGradMatrix x₀ xSupp = (gfdDesignMatrix x₀ xSupp).pinv * gfdDiffMatrix m := by
  rw [gfdGradMatrix_def, Matrix.pinv_eq_of_mulVec_injective hA, conjTranspose_eq_transpose_real]

/-- **Unweighted normal equations.** Under full column rank, `g* = gfdGradMatrix x₀ xSupp *ᵥ V_E`
solves `(Aᵀ * A) *ᵥ g* = Aᵀ *ᵥ (gfdDiffMatrix m *ᵥ V_E)`. -/
theorem gfdGradMatrix_normal_mulVec {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    ((gfdDesignMatrix x₀ xSupp)ᵀ * gfdDesignMatrix x₀ xSupp) *ᵥ
        (gfdGradMatrix x₀ xSupp *ᵥ V_E) =
      (gfdDesignMatrix x₀ xSupp)ᵀ *ᵥ (gfdDiffMatrix m *ᵥ V_E) := by
  let A := gfdDesignMatrix x₀ xSupp
  have hdet : IsUnit (Aᵀ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_mulVec_injective x₀ xSupp hA)
  calc (Aᵀ * A) *ᵥ (gfdGradMatrix x₀ xSupp *ᵥ V_E)
      = ((Aᵀ * A) * ((Aᵀ * A)⁻¹ * Aᵀ * gfdDiffMatrix m)) *ᵥ V_E := by
          rw [gfdGradMatrix_def, Matrix.mulVec_mulVec]
    _ = (((Aᵀ * A) * (Aᵀ * A)⁻¹) * Aᵀ * gfdDiffMatrix m) *ᵥ V_E := by
          simp only [Matrix.mul_assoc]
    _ = (Aᵀ * gfdDiffMatrix m) *ᵥ V_E := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    _ = Aᵀ *ᵥ (gfdDiffMatrix m *ᵥ V_E) := (Matrix.mulVec_mulVec _ _ _).symm

/-- **Weighted normal equations.** For strictly positive weights `∀ i, 0 < w i` and
full-column-rank `A`, `g_w = gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E` satisfies
`(Aᵀ * diagonal w * A) *ᵥ g_w = (Aᵀ * diagonal w) *ᵥ (gfdDiffMatrix m *ᵥ V_E)`. -/
theorem gfdWeightedGradMatrix_normal_mulVec {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (V_E : Fin (m + 1) → ℝ) (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w * gfdDesignMatrix x₀ xSupp) *ᵥ
        (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E) =
      ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w) *ᵥ (gfdDiffMatrix m *ᵥ V_E) := by
  let A := gfdDesignMatrix x₀ xSupp
  have hdet : IsUnit (Aᵀ * Matrix.diagonal w * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_transpose_mul_diagonal_mul_self x₀ xSupp hw hA)
  calc (Aᵀ * Matrix.diagonal w * A) *ᵥ (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)
      = ((Aᵀ * Matrix.diagonal w * A) *
          (((Aᵀ * Matrix.diagonal w * A)⁻¹ * (Aᵀ * Matrix.diagonal w)) * gfdDiffMatrix m)) *ᵥ
            V_E := by
          rw [gfdWeightedGradMatrix_def, Matrix.mulVec_mulVec]
    _ = (((Aᵀ * Matrix.diagonal w * A) * (Aᵀ * Matrix.diagonal w * A)⁻¹) *
          (Aᵀ * Matrix.diagonal w) * gfdDiffMatrix m) *ᵥ V_E := by
          simp only [Matrix.mul_assoc]
    _ = ((Aᵀ * Matrix.diagonal w) * gfdDiffMatrix m) *ᵥ V_E := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    _ = (Aᵀ * Matrix.diagonal w) *ᵥ (gfdDiffMatrix m *ᵥ V_E) :=
          (Matrix.mulVec_mulVec _ _ _).symm

/-- **Exact quadratic excess identity for weighted GFD.** Whenever `gStar` satisfies the
weighted normal equations `(Aᵀ * diagonal w * A) *ᵥ gStar.ofLp = (Aᵀ * diagonal w) *ᵥ ([I₁ I₂]
V_E)`, the objective excess at any `g` equals `∑ i, w i * ⟪xSupp i - x₀, g - gStar⟫_ℝ ^ 2`. -/
theorem gfdObjective_sub_eq_of_normal_mulVec {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (V_E : Fin (m + 1) → ℝ)
    {gStar : EuclideanSpace ℝ (Fin d)}
    (hnorm : ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w * gfdDesignMatrix x₀ xSupp) *ᵥ
        gStar.ofLp =
      ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w) *ᵥ (gfdDiffMatrix m *ᵥ V_E))
    (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) g -
        gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) gStar =
      ∑ i : Fin m, w i * ⟪xSupp i - x₀, g - gStar⟫_ℝ ^ 2 := by
  let A := gfdDesignMatrix x₀ xSupp
  let diff := gfdDiffMatrix m *ᵥ V_E
  have hres0 : Aᵀ *ᵥ (Matrix.diagonal w *ᵥ (A *ᵥ gStar.ofLp - diff)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc Aᵀ (Matrix.diagonal w) A, hnorm, sub_self]
  have hcross :
      ∑ i : Fin m, w i * (⟪xSupp i - x₀, gStar⟫_ℝ - (V_E (Fin.succ i) - V_E 0)) *
          ⟪xSupp i - x₀, g - gStar⟫_ℝ = 0 := by
    have hdot :
        (g - gStar).ofLp ⬝ᵥ (Aᵀ *ᵥ (Matrix.diagonal w *ᵥ (A *ᵥ gStar.ofLp - diff))) = 0 := by
      rw [hres0, dotProduct_zero]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
    convert hdot using 1
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply, gfdDesignMatrix_mulVec_apply,
      gfdDiffMatrix_mulVec_apply, A, diff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [gfdObjective_def, gfdObjective_def, ← Finset.sum_sub_distrib]
  have hsplit :
      (∑ i : Fin m, (w i * (⟪xSupp i - x₀, g⟫_ℝ - (V_E (Fin.succ i) - V_E 0)) ^ 2 -
          w i * (⟪xSupp i - x₀, gStar⟫_ℝ - (V_E (Fin.succ i) - V_E 0)) ^ 2)) =
        2 * (∑ i : Fin m, w i * (⟪xSupp i - x₀, gStar⟫_ℝ - (V_E (Fin.succ i) - V_E 0)) *
            ⟪xSupp i - x₀, g - gStar⟫_ℝ) +
          ∑ i : Fin m, w i * ⟪xSupp i - x₀, g - gStar⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : ⟪xSupp i - x₀, g⟫_ℝ = ⟪xSupp i - x₀, gStar⟫_ℝ + ⟪xSupp i - x₀, g - gStar⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hlin]
    ring
  rw [hsplit, hcross, mul_zero, zero_add]

/-- Via `Matrix.isLeastSquaresSol_tfae`, under full column rank, `g* = gfdGradMatrix x₀ xSupp *ᵥ
V_E` is a Euclidean least-squares solution for `(gfdDesignMatrix x₀ xSupp, [I₁ I₂] V_E)`. -/
theorem gfdGradMatrix_isLeastSquaresSol {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    (gfdDesignMatrix x₀ xSupp).IsLeastSquaresSol
      (WithLp.toLp 2 (gfdDiffMatrix m *ᵥ V_E))
      (WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)) := by
  let A := gfdDesignMatrix x₀ xSupp
  let b := WithLp.toLp 2 (gfdDiffMatrix m *ᵥ V_E)
  let gStar := WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)
  refine ((Matrix.isLeastSquaresSol_tfae A b gStar).out 2 1).mp ?_
  apply WithLp.ofLp_injective 2
  change (Aᴴ * A) *ᵥ gStar.ofLp = Aᴴ *ᵥ b.ofLp
  rw [conjTranspose_eq_transpose_real]
  exact gfdGradMatrix_normal_mulVec x₀ xSupp V_E hA

/-- `g* = WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)` minimizes the unweighted GFD objective
over all `g : EuclideanSpace ℝ (Fin d)` when `gfdDesignMatrix x₀ xSupp` has full column rank. -/
theorem gfdGradMatrix_minimizes_gfdObjective {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i))
        (WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)) ≤
      gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i)) g := by
  rw [gfdObjective_const_one_eq_norm_sq_diff, gfdObjective_const_one_eq_norm_sq_diff]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  exact (Matrix.isLeastSquaresSol_def _ _ _).mp
    (gfdGradMatrix_isLeastSquaresSol x₀ xSupp V_E hA) g

/-- Any global minimizer of the unweighted GFD objective under full column rank equals
`WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)`. -/
theorem gfdGradMatrix_eq_of_minimizes_gfdObjective {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec)
    {g : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ y : EuclideanSpace ℝ (Fin d),
      gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i)) g ≤
        gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i)) y) :
    g = WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E) := by
  let A := gfdDesignMatrix x₀ xSupp
  let b := WithLp.toLp 2 (gfdDiffMatrix m *ᵥ V_E)
  let gStar := WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)
  have hls : A.IsLeastSquaresSol b g := by
    rw [Matrix.isLeastSquaresSol_def]
    intro y
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← gfdObjective_const_one_eq_norm_sq_diff,
      ← gfdObjective_const_one_eq_norm_sq_diff]
    exact hmin y
  have hnorm_g : (Aᴴ * A).toEuclideanLin g = Aᴴ.toEuclideanLin b :=
    ((Matrix.isLeastSquaresSol_tfae A b g).out 1 2).mp hls
  have hnorm_star : (Aᴴ * A).toEuclideanLin gStar = Aᴴ.toEuclideanLin b :=
    ((Matrix.isLeastSquaresSol_tfae A b gStar).out 1 2).mp
      (gfdGradMatrix_isLeastSquaresSol x₀ xSupp V_E hA)
  have hmul : (Aᵀ * A) *ᵥ g.ofLp = (Aᵀ * A) *ᵥ gStar.ofLp := by
    have heq := congrArg WithLp.ofLp (hnorm_g.trans hnorm_star.symm)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, conjTranspose_eq_transpose_real]
      using heq
  have hinj : Function.Injective (Aᵀ * A).mulVec :=
    (posDef_transpose_mul_self_of_mulVec_injective x₀ xSupp hA).mulVec_injective
  exact (WithLp.ofLp_injective 2) (hinj hmul)

/-- **Uniqueness and optimality of the unweighted GFD gradient.** When `gfdDesignMatrix x₀ xSupp`
has full column rank, there exists a unique global minimizer of the unweighted GFD objective,
namely `WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)`. -/
theorem existsUnique_minimizer_gfdObjective {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    ∃! gStar : EuclideanSpace ℝ (Fin d), ∀ g : EuclideanSpace ℝ (Fin d),
      gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i)) gStar ≤
        gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i)) g :=
  ⟨WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E),
    gfdGradMatrix_minimizes_gfdObjective x₀ xSupp V_E hA,
    fun _ hg ↦ gfdGradMatrix_eq_of_minimizes_gfdObjective x₀ xSupp V_E hA hg⟩

/-- Direct normal-equation quadratic excess identity for the unweighted GFD minimizer. -/
theorem gfdGradMatrix_excess_eq {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i)) g -
        gfdObjective x₀ xSupp (fun _ ↦ 1) (V_E 0) (fun i ↦ V_E (Fin.succ i))
          (WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)) =
      ∑ i : Fin m,
        ⟪xSupp i - x₀, g - WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)⟫_ℝ ^ 2 := by
  let gStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)
  have hdiag1 : Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  have hnorm :
      ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) *
          gfdDesignMatrix x₀ xSupp) *ᵥ gStar.ofLp =
        ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ))) *ᵥ
          (gfdDiffMatrix m *ᵥ V_E) := by
    rw [hdiag1, Matrix.mul_one]
    exact gfdGradMatrix_normal_mulVec x₀ xSupp V_E hA
  simpa only [one_mul] using
    gfdObjective_sub_eq_of_normal_mulVec x₀ xSupp (fun _ ↦ 1) V_E hnorm g

private lemma transpose_sqrt_diag_mul_self {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A)ᵀ *
        (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A) =
      Aᵀ * Matrix.diagonal w * A := by
  have hdiag :
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) =
        Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1 with i
    exact Real.mul_self_sqrt (hw i)
  calc (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A)ᵀ *
          (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A)
      = Aᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (w i)))ᵀ *
          (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A) := by
          rw [Matrix.transpose_mul]
    _ = Aᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (w i))) * A := by
          rw [Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
    _ = Aᵀ * Matrix.diagonal w * A := by rw [hdiag]

/-- Via `Matrix.isLeastSquaresSol_tfae`, for positive weights `∀ i, 0 < w i` and full-column-rank
`A`, `gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E` solves the rescaled Euclidean least-squares problem
with design matrix `diagonal (Real.sqrt ∘ w) * A`. -/
theorem gfdWeightedGradMatrix_isLeastSquaresSol {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (V_E : Fin (m + 1) → ℝ) (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * gfdDesignMatrix x₀ xSupp).IsLeastSquaresSol
      (WithLp.toLp 2 (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *ᵥ (gfdDiffMatrix m *ᵥ V_E)))
      (WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)) := by
  let S : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (w i))
  let Aw := S * gfdDesignMatrix x₀ xSupp
  let bw := WithLp.toLp 2 (S *ᵥ (gfdDiffMatrix m *ᵥ V_E))
  let gw := WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)
  refine ((Matrix.isLeastSquaresSol_tfae Aw bw gw).out 2 1).mp ?_
  apply WithLp.ofLp_injective 2
  change (Awᴴ * Aw) *ᵥ gw.ofLp = Awᴴ *ᵥ bw.ofLp
  rw [conjTranspose_eq_transpose_real]
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  have hAwT : Awᵀ * Aw = (gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w *
      gfdDesignMatrix x₀ xSupp := transpose_sqrt_diag_mul_self _ hw0
  have hS : S * S = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1 with i
    exact Real.mul_self_sqrt (hw0 i)
  have hRhs : Awᵀ *ᵥ bw.ofLp =
      ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w) *ᵥ (gfdDiffMatrix m *ᵥ V_E) := by
    dsimp [Aw, bw]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc (gfdDesignMatrix x₀ xSupp)ᵀ S S, hS,
      ← Matrix.mulVec_mulVec]
  rw [hAwT, hRhs]
  exact gfdWeightedGradMatrix_normal_mulVec x₀ xSupp hw V_E hA

/-- For strictly positive weights `∀ i, 0 < w i` and full-column-rank `A`,
`WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)` minimizes the weighted GFD objective. -/
theorem gfdWeightedGradMatrix_minimizes_gfdObjective {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (V_E : Fin (m + 1) → ℝ) (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec)
    (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i))
        (WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)) ≤
      gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) g := by
  let gStar : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)
  have hnorm :
      ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w * gfdDesignMatrix x₀ xSupp) *ᵥ
          gStar.ofLp =
        ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w) *ᵥ (gfdDiffMatrix m *ᵥ V_E) :=
    gfdWeightedGradMatrix_normal_mulVec x₀ xSupp hw V_E hA
  have hdiff := gfdObjective_sub_eq_of_normal_mulVec x₀ xSupp w V_E hnorm g
  have hnn : 0 ≤ ∑ i : Fin m, w i * ⟪xSupp i - x₀, g - gStar⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
  change gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) gStar ≤
    gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) g
  linarith

/-- Any global minimizer of the strictly positively weighted GFD objective under full column rank
equals `WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)`. -/
theorem gfdWeightedGradMatrix_eq_of_minimizes_gfdObjective {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (V_E : Fin (m + 1) → ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec)
    {g : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ y : EuclideanSpace ℝ (Fin d),
      gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) g ≤
        gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) y) :
    g = WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E) := by
  let gStar : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)
  have hnorm :
      ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w * gfdDesignMatrix x₀ xSupp) *ᵥ
          gStar.ofLp =
        ((gfdDesignMatrix x₀ xSupp)ᵀ * Matrix.diagonal w) *ᵥ (gfdDiffMatrix m *ᵥ V_E) :=
    gfdWeightedGradMatrix_normal_mulVec x₀ xSupp hw V_E hA
  have hdiff := gfdObjective_sub_eq_of_normal_mulVec x₀ xSupp w V_E hnorm g
  have hle : gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) g ≤
      gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) gStar := hmin gStar
  have hsum_le : ∑ i : Fin m, w i * ⟪xSupp i - x₀, g - gStar⟫_ℝ ^ 2 ≤ 0 := by linarith
  have hsum_nn : ∀ i ∈ Finset.univ, 0 ≤ w i * ⟪xSupp i - x₀, g - gStar⟫_ℝ ^ 2 :=
    fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
  have hzero : ∀ i : Fin m, ⟪xSupp i - x₀, g - gStar⟫_ℝ = 0 := by
    intro i
    have hterm : w i * ⟪xSupp i - x₀, g - gStar⟫_ℝ ^ 2 = 0 :=
      le_antisymm (le_trans (Finset.single_le_sum hsum_nn (Finset.mem_univ i)) hsum_le)
        (hsum_nn i (Finset.mem_univ i))
    rcases mul_eq_zero.mp hterm with hwi | hsq
    · exact absurd hwi (hw i).ne'
    · exact sq_eq_zero_iff.mp hsq
  have hsub0 : g - gStar = 0 :=
    (gfdDesignMatrix_mulVec_injective_iff_orth_eq_zero x₀ xSupp).mp hA (g - gStar) hzero
  exact sub_eq_zero.mp hsub0

/-- **Weighted GFD least-squares optimality and uniqueness.** For strictly positive weights
`∀ i, 0 < w i` and full-column-rank `gfdDesignMatrix x₀ xSupp`, there is a unique global
minimizer of the weighted GFD objective, equal to
`WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E)`. -/
theorem existsUnique_minimizer_weighted_gfdObjective {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (V_E : Fin (m + 1) → ℝ) (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    ∃! gStar : EuclideanSpace ℝ (Fin d), ∀ g : EuclideanSpace ℝ (Fin d),
      gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) gStar ≤
        gfdObjective x₀ xSupp w (V_E 0) (fun i ↦ V_E (Fin.succ i)) g :=
  ⟨WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSupp w *ᵥ V_E),
    gfdWeightedGradMatrix_minimizes_gfdObjective x₀ xSupp hw V_E hA,
    fun _ hg ↦ gfdWeightedGradMatrix_eq_of_minimizes_gfdObjective x₀ xSupp hw V_E hA hg⟩

end GradientMatrixAndOptimality

/-! ### FPM shape functions, trial function properties, and constant gradient -/

section ShapeFunctionsAndTrialFun

/-- The FPM shape function row vector `N(x) = [x - x₀] B + [1, 0, …, 0]` in `ℝ^(m + 1)`
associated with subdomain center `x₀` and support nodes `xSupp`. -/
noncomputable def fpmShapeRow {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Fin (m + 1) → ℝ :=
  (x - x₀).ofLp ᵥ* gfdGradMatrix x₀ xSupp + Pi.single 0 1

/-- Definitional formula for `fpmShapeRow`. -/
theorem fpmShapeRow_def {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    fpmShapeRow x₀ xSupp x = (x - x₀).ofLp ᵥ* gfdGradMatrix x₀ xSupp + Pi.single 0 1 := rfl

/-- Central-node shape function value `N_0(x)`. -/
@[simp, grind =]
theorem fpmShapeRow_apply_zero {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    fpmShapeRow x₀ xSupp x 0 = ((x - x₀).ofLp ᵥ* gfdGradMatrix x₀ xSupp) 0 + 1 := by
  simp [fpmShapeRow]

/-- Support-node shape function value `N_{i+1}(x)`. -/
@[simp, grind =]
theorem fpmShapeRow_apply_succ {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    fpmShapeRow x₀ xSupp x (Fin.succ i) =
      ((x - x₀).ofLp ᵥ* gfdGradMatrix x₀ xSupp) (Fin.succ i) := by
  simp [fpmShapeRow, Fin.succ_ne_zero]

/-- The FPM local linear trial function `V_h(x) = N(x) · V_E` for nodal values
`V_E : Fin (m + 1) → ℝ`. -/
noncomputable def fpmTrialFun {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct (fpmShapeRow x₀ xSupp x) V_E

/-- Definitional formula for `fpmTrialFun`. -/
theorem fpmTrialFun_def {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fpmTrialFun x₀ xSupp V_E x = dotProduct (fpmShapeRow x₀ xSupp x) V_E := rfl

/-- **Exact equivalence between the shape-function form `N(x) V_E` and the Taylor form
`V₀ + ⟪x - x₀, B V_E⟫_ℝ`.** -/
theorem fpmTrialFun_eq_add_inner {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fpmTrialFun x₀ xSupp V_E x =
      V_E 0 + ⟪x - x₀, WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)⟫_ℝ := by
  rw [fpmTrialFun_def, fpmShapeRow_def, add_dotProduct, ← Matrix.dotProduct_mulVec]
  have h0 : dotProduct (Pi.single 0 (1 : ℝ)) V_E = V_E 0 := by
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hinner :
      dotProduct (x - x₀).ofLp (gfdGradMatrix x₀ xSupp *ᵥ V_E) =
        ⟪x - x₀, WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)⟫_ℝ := by
    rw [inner_euclideanSpace_eq_sum]
    rfl
  rw [h0, hinner, add_comm]

/-- **Kronecker delta at the central node:** `N(x₀) = [1, 0, …, 0]`. -/
@[simp, grind =]
theorem fpmShapeRow_self {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    fpmShapeRow x₀ xSupp x₀ = Pi.single 0 1 := by
  simp [fpmShapeRow]

/-- **Nodal interpolation at the central node:** `V_h(x₀) = V_E 0`. -/
@[simp, grind =]
theorem fpmTrialFun_self {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ) :
    fpmTrialFun x₀ xSupp V_E x₀ = V_E 0 := by
  simp [fpmTrialFun_eq_add_inner]

/-- Every constant nodal vector lies in the kernel of `gfdGradMatrix` (unconditionally, without
any full-rank assumption). -/
theorem gfdGradMatrix_mulVec_const {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    gfdGradMatrix x₀ xSupp *ᵥ (fun _ ↦ c) = 0 := by
  rw [gfdGradMatrix_def, ← Matrix.mulVec_mulVec, gfdDiffMatrix_mulVec_const, Matrix.mulVec_zero]

/-- Every constant nodal vector lies in the kernel of `gfdWeightedGradMatrix` (unconditionally). -/
theorem gfdWeightedGradMatrix_mulVec_const {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (c : ℝ) :
    gfdWeightedGradMatrix x₀ xSupp w *ᵥ (fun _ ↦ c) = 0 := by
  rw [gfdWeightedGradMatrix_def, ← Matrix.mulVec_mulVec, gfdDiffMatrix_mulVec_const,
    Matrix.mulVec_zero]

/-- **Partition of unity:** the FPM shape functions sum to `1` at every `x : ℝ^d`, even without
a full-rank assumption on `gfdDesignMatrix`. -/
@[simp, grind =]
theorem sum_fpmShapeRow_eq_one {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin (m + 1), fpmShapeRow x₀ xSupp x j = 1 := by
  have hdot :
      ∑ j : Fin (m + 1), fpmShapeRow x₀ xSupp x j =
        fpmTrialFun x₀ xSupp (fun _ ↦ 1) x := by
    simp [fpmTrialFun_def, dotProduct]
  rw [hdot, fpmTrialFun_eq_add_inner, gfdGradMatrix_mulVec_const]
  simp

/-- **Constant reproduction:** `V_h(x) = c` everywhere when all patch nodal values equal `c`, even
without a full-rank assumption on `gfdDesignMatrix`. -/
theorem fpmTrialFun_const {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fpmTrialFun x₀ xSupp (fun _ ↦ c) x = c := by
  rw [fpmTrialFun_eq_add_inner, gfdGradMatrix_mulVec_const]
  simp

/-- Indexed patch node family `[x₀, xSupp 0, …, xSupp (m - 1)]` in `Fin (m + 1) → ℝ^d`. -/
def gfdPatchNode {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases x₀ xSupp

/-- The `0`-th node of `gfdPatchNode` is the central point `x₀`. -/
@[simp, grind =]
theorem gfdPatchNode_zero {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdPatchNode x₀ xSupp 0 = x₀ := rfl

/-- The `(i + 1)`-th node of `gfdPatchNode` is the support point `xSupp i`. -/
@[simp, grind =]
theorem gfdPatchNode_succ {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    gfdPatchNode x₀ xSupp (Fin.succ i) = xSupp i := rfl

/-- Under full column rank, `gfdGradMatrix` recovers the exact gradient `g` of any affine
nodal distribution `u(y) = c + ⟪g, y - x₀⟫_ℝ`. -/
theorem gfdGradMatrix_mulVec_affine {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    gfdGradMatrix x₀ xSupp *ᵥ (fun j ↦ c + ⟪g, gfdPatchNode x₀ xSupp j - x₀⟫_ℝ) = g.ofLp := by
  let A := gfdDesignMatrix x₀ xSupp
  let V_E : Fin (m + 1) → ℝ := fun j ↦ c + ⟪g, gfdPatchNode x₀ xSupp j - x₀⟫_ℝ
  have hdiff : gfdDiffMatrix m *ᵥ V_E = A *ᵥ g.ofLp := by
    ext i
    simp only [V_E, gfdDiffMatrix_mulVec_apply, gfdPatchNode_succ, gfdPatchNode_zero, sub_self,
      inner_zero_right, add_zero, gfdDesignMatrix_mulVec_apply, real_inner_comm, A]
    ring
  have hdet : IsUnit (Aᵀ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_mulVec_injective x₀ xSupp hA)
  calc gfdGradMatrix x₀ xSupp *ᵥ V_E
      = ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ (gfdDiffMatrix m *ᵥ V_E) := by
          rw [gfdGradMatrix_def, Matrix.mulVec_mulVec]
    _ = ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ (A *ᵥ g.ofLp) := by rw [hdiff]
    _ = (((Aᵀ * A)⁻¹ * (Aᵀ * A))) *ᵥ g.ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = g.ofLp := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Exact linear completeness:** under full column rank, `fpmTrialFun` reproduces any affine
function `y ↦ c + ⟪g, y - x₀⟫_ℝ` identically on `ℝ^d`. -/
theorem fpmTrialFun_affine {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec)
    (x : EuclideanSpace ℝ (Fin d)) :
    fpmTrialFun x₀ xSupp (fun j ↦ c + ⟪g, gfdPatchNode x₀ xSupp j - x₀⟫_ℝ) x =
      c + ⟪g, x - x₀⟫_ℝ := by
  rw [fpmTrialFun_eq_add_inner, gfdGradMatrix_mulVec_affine x₀ xSupp c g hA]
  simp [real_inner_comm]

/-- Function-valued form of exact gradient recovery for any affine function `u`. -/
theorem gfdGradMatrix_mulVec_of_affine {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} {g : EuclideanSpace ℝ (Fin d)} (hu : ∀ y, u y = c + ⟪g, y - x₀⟫_ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec) :
    gfdGradMatrix x₀ xSupp *ᵥ (u ∘ gfdPatchNode x₀ xSupp) = g.ofLp := by
  have heq : (u ∘ gfdPatchNode x₀ xSupp) = fun j ↦ c + ⟪g, gfdPatchNode x₀ xSupp j - x₀⟫_ℝ :=
    funext fun j ↦ hu (gfdPatchNode x₀ xSupp j)
  rw [heq]
  exact gfdGradMatrix_mulVec_affine x₀ xSupp c g hA

/-- Function-valued form of exact linear completeness for any affine function `u`. -/
theorem fpmTrialFun_of_affine {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} {g : EuclideanSpace ℝ (Fin d)} (hu : ∀ y, u y = c + ⟪g, y - x₀⟫_ℝ)
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec)
    (x : EuclideanSpace ℝ (Fin d)) :
    fpmTrialFun x₀ xSupp (u ∘ gfdPatchNode x₀ xSupp) x = u x := by
  have heq : (u ∘ gfdPatchNode x₀ xSupp) = fun j ↦ c + ⟪g, gfdPatchNode x₀ xSupp j - x₀⟫_ℝ :=
    funext fun j ↦ hu (gfdPatchNode x₀ xSupp j)
  rw [heq, fpmTrialFun_affine x₀ xSupp c g hA, hu x]

/-- **Linear coordinate reproduction:** under full column rank, the shape functions reproduce
every coordinate functional `y ↦ y k`. -/
theorem sum_fpmShapeRow_mul_coord {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (hA : Function.Injective (gfdDesignMatrix x₀ xSupp).mulVec)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∑ j : Fin (m + 1), fpmShapeRow x₀ xSupp x j * gfdPatchNode x₀ xSupp j k = x k := by
  let eₖ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k 1)
  have hu (y : EuclideanSpace ℝ (Fin d)) : y k = x₀ k + ⟪eₖ, y - x₀⟫_ℝ := by
    rw [inner_euclideanSpace_eq_sum]
    have hsum : (∑ j : Fin d, eₖ j * (y - x₀) j) = y k - x₀ k := by
      simp only [eₖ, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.sub_apply]
    rw [hsum]
    ring
  have hrep := fpmTrialFun_of_affine x₀ xSupp hu hA x
  simpa [fpmTrialFun_def, dotProduct] using hrep

/-- **Fréchet differentiability with constant differential:** `fpmTrialFun x₀ xSupp V_E` has
constant Fréchet derivative `toDual ℝ _ (WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E))`
at every point `x : EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_fpmTrialFun {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fpmTrialFun x₀ xSupp V_E)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E))) x := by
  let gVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) gVec
  have hfun : fpmTrialFun x₀ xSupp V_E = fun y ↦ V_E 0 + L (y - x₀) := by
    ext y
    rw [fpmTrialFun_eq_add_inner, real_inner_comm]
    rfl
  rw [hfun]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hlin : HasFDerivAt (fun y ↦ L (y - x₀)) L x := by
    have hcomp := L.hasFDerivAt.comp x hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hadd := (hasFDerivAt_const (V_E 0) x).add hlin
  rw [zero_add] at hadd
  exact hadd

/-- **Constant spatial gradient (`HasGradientAt`):** at every `x`, `fpmTrialFun x₀ xSupp V_E` has
gradient `WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)`. -/
theorem hasGradientAt_fpmTrialFun {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fpmTrialFun x₀ xSupp V_E)
      (WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_fpmTrialFun x₀ xSupp V_E x)

/-- **Constant spatial gradient formula:** `gradient (fpmTrialFun x₀ xSupp V_E) x` is
`WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)` everywhere, justifying exact one-point
integration of the stiffness integrand `Bᵀ D B`. -/
@[simp]
theorem gradient_fpmTrialFun {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fpmTrialFun x₀ xSupp V_E) x =
      WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E) :=
  (hasGradientAt_fpmTrialFun x₀ xSupp V_E x).gradient

/-- Constant Fréchet derivative formula for `fpmTrialFun`. -/
@[simp]
theorem fderiv_fpmTrialFun {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fpmTrialFun x₀ xSupp V_E) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E)) :=
  (hasFDerivAt_fpmTrialFun x₀ xSupp V_E x).fderiv

/-- Global differentiability of `fpmTrialFun x₀ xSupp V_E` on `EuclideanSpace ℝ (Fin d)`. -/
theorem differentiable_fpmTrialFun {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (V_E : Fin (m + 1) → ℝ) :
    Differentiable ℝ (fpmTrialFun x₀ xSupp V_E) :=
  fun x ↦ (hasFDerivAt_fpmTrialFun x₀ xSupp V_E x).differentiableAt

end ShapeFunctionsAndTrialFun

/-! ### Non-vacuity and inter-subdomain discontinuity witnesses -/

section ConcreteWitnesses

private lemma fin1_cases {P : Fin 1 → Prop} (h0 : P 0) (j : Fin 1) : P j := by
  fin_cases j
  exact h0

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (j : Fin 2) : P j := by
  fin_cases j
  · exact h0
  · exact h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (j : Fin 3) :
    P j := by
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma cons1_zero {α : Type*} (a : α) : ![a] 0 = a := rfl
private lemma cons2_zero {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma cons2_one {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private lemma cons3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma cons3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma cons3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private lemma gfdDiffMatrix_two_eq :
    gfdDiffMatrix 2 = Matrix.of ![![(-1 : ℝ), 1, 0], ![-1, 0, 1]] := by
  ext i j
  induction i using fin2_cases <;> induction j using fin3_cases
  · exact gfdDiffMatrix_apply_zero 2 0
  · change gfdDiffMatrix 2 0 (Fin.succ 0) = 1; rw [gfdDiffMatrix_apply_succ]; simp
  · change gfdDiffMatrix 2 0 (Fin.succ 1) = 0; rw [gfdDiffMatrix_apply_succ]; simp
  · exact gfdDiffMatrix_apply_zero 2 1
  · change gfdDiffMatrix 2 1 (Fin.succ 0) = 0; rw [gfdDiffMatrix_apply_succ]; simp
  · change gfdDiffMatrix 2 1 (Fin.succ 1) = 1; rw [gfdDiffMatrix_apply_succ]; simp

/-- Central point `(0, 0)` of the canonical 2D unit simplex stencil. -/
noncomputable def unitStencilCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 0]

/-- Definitional formula for `unitStencilCenter`. -/
theorem unitStencilCenter_def : unitStencilCenter = WithLp.toLp 2 ![0, 0] := rfl

/-- Support points `(1, 0)` and `(0, 1)` of the canonical 2D unit simplex stencil. -/
noncomputable def unitStencilSupp : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- On the 2D unit simplex stencil, `gfdDesignMatrix` equals the `2 × 2` identity matrix. -/
theorem unitStencilDesign_eq_one :
    gfdDesignMatrix unitStencilCenter unitStencilSupp = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gfdDesignMatrix_apply, unitStencilCenter, unitStencilSupp]

/-- The 2D unit simplex stencil has full column rank (`Function.Injective A.mulVec`). -/
theorem unitStencil_mulVec_injective :
    Function.Injective (gfdDesignMatrix unitStencilCenter unitStencilSupp).mulVec := by
  rw [unitStencilDesign_eq_one]
  intro u v huv
  simpa using huv

/-- On the 2D unit simplex stencil, `gfdGradMatrix` equals `gfdDiffMatrix 2`, i.e.
`Matrix.of ![![-1, 1, 0], ![-1, 0, 1]]`. -/
theorem unitStencilGrad_eq :
    gfdGradMatrix unitStencilCenter unitStencilSupp =
      Matrix.of ![![-1, 1, 0], ![-1, 0, 1]] := by
  rw [gfdGradMatrix_def, unitStencilDesign_eq_one, Matrix.transpose_one, Matrix.one_mul, inv_one,
    Matrix.one_mul, Matrix.one_mul, gfdDiffMatrix_two_eq]

/-- On the 2D unit simplex stencil, the FPM shape functions reduce to standard linear
barycentric coordinates `[1 - x₀ - x₁, x₀, x₁]`. -/
theorem unitStencilShapeRow_eq (x : EuclideanSpace ℝ (Fin 2)) :
    fpmShapeRow unitStencilCenter unitStencilSupp x = ![1 - x 0 - x 1, x 0, x 1] := by
  have hx0 : unitStencilCenter 0 = 0 := rfl
  have hx1 : unitStencilCenter 1 = 0 := rfl
  ext j
  rw [fpmShapeRow_def, unitStencilGrad_eq]
  induction j using fin3_cases
  · simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
      Matrix.of_apply, Pi.single_eq_same, hx0, hx1, cons2_zero, cons2_one, cons3_zero]
    ring
  · simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
      Matrix.of_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, hx0, hx1, cons2_zero, cons2_one,
      cons3_one]
    ring
  · simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
      Matrix.of_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, hx0, hx1, cons2_zero, cons2_one,
      cons3_two]
    ring

/-- Direct linear reproduction check on the 2D unit simplex stencil. -/
theorem unitStencil_linear_reproduction (c a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fpmTrialFun unitStencilCenter unitStencilSupp ![c, c + a, c + b] x =
      c + a * x 0 + b * x 1 := by
  rw [fpmTrialFun_def, unitStencilShapeRow_eq, dotProduct, Fin.sum_univ_three]
  rw [cons3_zero, cons3_zero, cons3_one, cons3_one, cons3_two, cons3_two]
  ring

/-- Weighted positive definiteness check on the 2D unit simplex stencil for weights `[2, 3]`. -/
theorem unitStencil_weighted_posDef :
    ((gfdDesignMatrix unitStencilCenter unitStencilSupp)ᵀ * Matrix.diagonal ![2, 3] *
      gfdDesignMatrix unitStencilCenter unitStencilSupp).PosDef := by
  refine posDef_transpose_mul_diagonal_mul_self unitStencilCenter unitStencilSupp ?_
    unitStencil_mulVec_injective
  intro i
  fin_cases i <;> norm_num

/-- Overdetermined 1D stencil center `0`. -/
noncomputable def overdet1dCenter : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![0]

/-- Overdetermined 1D stencil support points `[1, 2]`. -/
noncomputable def overdet1dSupp : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]

/-- Full column rank of the overdetermined `2 × 1` 1D design matrix. -/
theorem overdet1d_mulVec_injective :
    Function.Injective (gfdDesignMatrix overdet1dCenter overdet1dSupp).mulVec := by
  intro u v huv
  have h0 := congrFun huv 0
  ext j
  fin_cases j
  simpa [gfdDesignMatrix_apply, overdet1dCenter, overdet1dSupp, Matrix.mulVec, dotProduct] using h0

/-- Explicit normal matrix `(Aᵀ * A) 0 0 = 5` and gradient matrix `B = [-3/5, 1/5, 2/5]` on the
overdetermined 1D stencil. -/
theorem overdet1dGrad_eq :
    gfdGradMatrix overdet1dCenter overdet1dSupp =
      Matrix.of ![![-(3 / 5 : ℝ), 1 / 5, 2 / 5]] := by
  let A := gfdDesignMatrix overdet1dCenter overdet1dSupp
  have hAtA : Aᵀ * A = Matrix.of ![![(5 : ℝ)]] := by
    ext i j
    induction i using fin1_cases
    induction j using fin1_cases
    simp [A, gfdDesignMatrix_apply, overdet1dCenter, overdet1dSupp, Matrix.mul_apply,
      Fin.sum_univ_two]
    norm_num
  have hinv : (Aᵀ * A)⁻¹ = Matrix.of ![![(1 / 5 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAtA]
    ext i j
    induction i using fin1_cases
    induction j using fin1_cases
    simp [Matrix.mul_apply]
  rw [gfdGradMatrix_def, hinv, gfdDiffMatrix_two_eq]
  ext i j
  induction i using fin1_cases
  induction j using fin3_cases
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
      gfdDesignMatrix_apply, overdet1dCenter, overdet1dSupp, PiLp.sub_apply, Matrix.of_apply,
      sub_zero, cons1_zero, cons2_zero, cons2_one, cons3_zero]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
      gfdDesignMatrix_apply, overdet1dCenter, overdet1dSupp, PiLp.sub_apply, Matrix.of_apply,
      sub_zero, cons1_zero, cons2_zero, cons2_one, cons3_one]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
      gfdDesignMatrix_apply, overdet1dCenter, overdet1dSupp, PiLp.sub_apply, Matrix.of_apply,
      sub_zero, cons1_zero, cons2_zero, cons2_one, cons3_two]
    norm_num

/-- Adjacent right-cell center `(1, 0)` sharing the Voronoi bisector `x₀ = 1/2` with
`unitStencilCenter = (0, 0)`. -/
noncomputable def rightCellCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional formula for `rightCellCenter`. -/
theorem rightCellCenter_def : rightCellCenter = WithLp.toLp 2 ![1, 0] := rfl

/-- Adjacent right-cell support points `(0, 0)` and `(1, 1)`. -/
noncomputable def rightCellSupp : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1]]

/-- Full column rank of the adjacent right-cell stencil `gfdDesignMatrix`. -/
theorem rightCell_mulVec_injective :
    Function.Injective (gfdDesignMatrix rightCellCenter rightCellSupp).mulVec := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  ext j
  fin_cases j
  · simpa [gfdDesignMatrix_apply, rightCellCenter, rightCellSupp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using h0
  · simpa [gfdDesignMatrix_apply, rightCellCenter, rightCellSupp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using h1

/-- Explicit gradient matrix of the adjacent right-cell stencil:
`Matrix.of ![![1, -1, 0], ![-1, 0, 1]]`. -/
theorem rightCellGrad_eq :
    gfdGradMatrix rightCellCenter rightCellSupp =
      Matrix.of ![![1, -1, 0], ![-1, 0, 1]] := by
  let A := gfdDesignMatrix rightCellCenter rightCellSupp
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, gfdDesignMatrix_apply, rightCellCenter, rightCellSupp, Matrix.mul_apply,
        Fin.sum_univ_two]
  rw [gfdGradMatrix_def, hAtA, inv_one, Matrix.one_mul, gfdDiffMatrix_two_eq]
  ext i j
  induction i using fin2_cases <;> induction j using fin3_cases
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, gfdDesignMatrix_apply,
      rightCellCenter, rightCellSupp, PiLp.sub_apply, Matrix.of_apply, cons2_zero, cons2_one,
      cons3_zero]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, gfdDesignMatrix_apply,
      rightCellCenter, rightCellSupp, PiLp.sub_apply, Matrix.of_apply, cons2_zero, cons2_one,
      cons3_one]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, gfdDesignMatrix_apply,
      rightCellCenter, rightCellSupp, PiLp.sub_apply, Matrix.of_apply, cons2_zero, cons2_one,
      cons3_two]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, gfdDesignMatrix_apply,
      rightCellCenter, rightCellSupp, PiLp.sub_apply, Matrix.of_apply, cons2_zero, cons2_one,
      cons3_zero]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, gfdDesignMatrix_apply,
      rightCellCenter, rightCellSupp, PiLp.sub_apply, Matrix.of_apply, cons2_zero, cons2_one,
      cons3_one]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, gfdDesignMatrix_apply,
      rightCellCenter, rightCellSupp, PiLp.sub_apply, Matrix.of_apply, cons2_zero, cons2_one,
      cons3_two]
    norm_num

/-- **Inter-subdomain discontinuity along a shared Voronoi edge:** along the entire interface line
`xInt y = (1/2, y)` equidistant from `(0, 0)` and `(1, 0)`, the two adjacent full-rank FPM
subdomains produce trial values `y` and `0` for the nodal field `u(0,0) = 0, u(1,0) = 0,
u(0,1) = 1, u(1,1) = 0`, exhibiting a nonzero jump everywhere except `y = 0`. -/
theorem adjacentSubdomains_discontinuous_along_edge (y : ℝ) (hy : y ≠ 0) :
    let xInt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, y]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if z 1 = 1 ∧ z 0 = 0 then 1 else 0
    Function.Injective (gfdDesignMatrix unitStencilCenter unitStencilSupp).mulVec ∧
      Function.Injective (gfdDesignMatrix rightCellCenter rightCellSupp).mulVec ∧
      ‖xInt - unitStencilCenter‖ = ‖xInt - rightCellCenter‖ ∧
      fpmTrialFun unitStencilCenter unitStencilSupp
          (u ∘ gfdPatchNode unitStencilCenter unitStencilSupp) xInt ≠
        fpmTrialFun rightCellCenter rightCellSupp
          (u ∘ gfdPatchNode rightCellCenter rightCellSupp) xInt := by
  intro xInt u
  refine ⟨unitStencil_mulVec_injective, rightCell_mulVec_injective, ?_, ?_⟩
  · have hsq : ‖xInt - unitStencilCenter‖ ^ 2 = ‖xInt - rightCellCenter‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
        xInt, unitStencilCenter, rightCellCenter, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · have hleft :
        fpmTrialFun unitStencilCenter unitStencilSupp
            (u ∘ gfdPatchNode unitStencilCenter unitStencilSupp) xInt = y := by
      have hVE : (u ∘ gfdPatchNode unitStencilCenter unitStencilSupp) = ![0, 0 + 0, 0 + 1] := by
        ext j
        induction j using fin3_cases
        · simp [u, unitStencilCenter]
        · change u (unitStencilSupp 0) = 0 + 0; simp [u, unitStencilSupp]
        · change u (unitStencilSupp 1) = 0 + 1; simp [u, unitStencilSupp]
      rw [hVE, unitStencil_linear_reproduction 0 0 1 xInt]
      simp [xInt]
    have hright :
        fpmTrialFun rightCellCenter rightCellSupp
            (u ∘ gfdPatchNode rightCellCenter rightCellSupp) xInt = 0 := by
      have hVE : (u ∘ gfdPatchNode rightCellCenter rightCellSupp) = fun _ ↦ 0 := by
        ext j
        induction j using fin3_cases
        · simp [u, rightCellCenter]
        · change u (rightCellSupp 0) = 0; simp [u, rightCellSupp]
        · change u (rightCellSupp 1) = 0; simp [u, rightCellSupp]
      rw [hVE, fpmTrialFun_const]
    rw [hleft, hright]
    exact hy

/-- **Inter-subdomain discontinuity witness:** two adjacent Voronoi subdomains around `(0, 0)` and
`(1, 0)` with full-rank stencils and a consistent global nodal field `u(0,0) = 0, u(1,0) = 0,
u(0,1) = 1, u(1,1) = 0` produce distinct trial values at the shared interface midpoint
`(1/2, 1/2)`. -/
theorem adjacentSubdomains_discontinuous_at_interface :
    let xInt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ if y 1 = 1 ∧ y 0 = 0 then 1 else 0
    Function.Injective (gfdDesignMatrix unitStencilCenter unitStencilSupp).mulVec ∧
      Function.Injective (gfdDesignMatrix rightCellCenter rightCellSupp).mulVec ∧
      ‖xInt - unitStencilCenter‖ = ‖xInt - rightCellCenter‖ ∧
      fpmTrialFun unitStencilCenter unitStencilSupp
          (u ∘ gfdPatchNode unitStencilCenter unitStencilSupp) xInt ≠
        fpmTrialFun rightCellCenter rightCellSupp
          (u ∘ gfdPatchNode rightCellCenter rightCellSupp) xInt :=
  adjacentSubdomains_discontinuous_along_edge (1 / 2) (by norm_num)

end ConcreteWitnesses

end Papers.arxiv_2111_06975
