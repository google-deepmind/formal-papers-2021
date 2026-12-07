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

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2111_06975.FPMWeakForm
public import Papers.arxiv_2111_06975.GFDShapeFunctions
public import Papers.arxiv_2111_06975.MonodomainModel

/-!
# Point Matrices, Global Scatter-Add Assembly, and Semidiscrete FPM ODE

Formalizes Section 2.4 (`eq:fpm_pointmatrices`, `eq:fpm_matrixform`) of Mountris, Dong, Guan,
Atluri, and Pueyo (*Meshfree implementation of the cardiac monodomain model through the Fragile
Points Method*, `arXiv:2111.06975v2`, `main.tex` lines 255–277)
under standard Lean axioms.

## Main declarations

- **Point and interface matrices (`eq:fpm_pointmatrices`)**: `fpmPointCapacityMatrix`,
  `fpmPointDiffusionMatrix`, `fpmInterfaceMatrix`, their bilinear-form identities
  (`dotProduct_fpmPointCapacityMatrix_mulVec`, `dotProduct_fpmPointDiffusionMatrix_mulVec`,
  `dotProduct_fpmInterfaceMatrix_mulVec`), symmetry, positive semidefiniteness, and constant-vector
  nullspace (`fpmPointDiffusionMatrix_mulVec_const`, `fpmInterfaceMatrix_mulVec_const`).
- **Global scatter-add assembly and semidiscrete ODE (`eq:fpm_matrixform`)**: `scatterAddMatrix`,
  `FPMDiscretization`, `assembleFPMCapacity`, `assembleFPMDiffusion`,
  `dotProduct_assembleFPMCapacity_mulVec`, `dotProduct_assembleFPMDiffusion_mulVec`,
  `assembleFPMCapacity_isSymm`, `assembleFPMCapacity_posSemidef`,
  `assembleFPMDiffusion_isSymm`, `assembleFPMDiffusion_mulVec_const`,
  `assembleFPMDiffusion_posSemidef_of_coercive`, and `fpmSemidiscrete_ode`.

## Source correspondence

- `main.tex` (Section 2.4):
  - Eq. `eq:fpm_pointmatrices`: `fpmPointCapacityMatrix`, `fpmPointDiffusionMatrix`,
    `fpmInterfaceMatrix`, `dotProduct_fpmPointCapacityMatrix_mulVec`,
    `dotProduct_fpmPointDiffusionMatrix_mulVec`, `dotProduct_fpmInterfaceMatrix_mulVec`.
  - Eq. `eq:fpm_matrixform`: `FPMDiscretization`, `assembleFPMCapacity`, `assembleFPMDiffusion`,
    `dotProduct_assembleFPMCapacity_mulVec`, `dotProduct_assembleFPMDiffusion_mulVec`,
    `fpmSemidiscrete_ode`.

## Formalization Notes

In Section 2.4 (`main.tex` line 276), the paper asserts that the assembled global diffusion
matrix `K` is positive definite. Here `assembleFPMDiffusion_mulVec_const` shows `K *ᵥ 1 = 0`
under the pure Neumann boundary conditions of `eq:monodomain`; see
`Papers/arxiv_2111_06975/FPMCoercivityErratum.lean` and `README.md#formalization-notes` for the
concrete counterexample, penalty threshold, and repaired positive-definiteness theorems.
-/

@[expose] public section

noncomputable section

open Bornology InnerProductSpace Matrix MeasureTheory Metric Module Set TauCeti
open TauCeti.Semigroups NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_06975

/-! ## 1. Point and Interface FPM Matrices (`eq:fpm_pointmatrices`) -/

section FPMMatrices

variable {d : ℕ}

private lemma integrableOn_of_continuous_isBounded_domain {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsBounded s) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    IntegrableOn g s :=
  (hg.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

private lemma continuous_fpmShapeRow {m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)) :
    Continuous (fun x ↦ fpmShapeRow x₀ xSupp x i) := by
  have heq : (fun x ↦ fpmShapeRow x₀ xSupp x i) =
      fun x ↦ (∑ k : Fin d, (x k - x₀ k) * gfdGradMatrix x₀ xSupp k i) +
        (Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) i := by
    ext x; simp [fpmShapeRow_def, Matrix.vecMul, dotProduct]
  rw [heq]; have : ∀ k : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) :=
    fun k ↦ PiLp.continuous_apply 2 _ k
  fun_prop

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec_local (D : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) :
    ⟪WithLp.toLp 2 u, D.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ = u ⬝ᵥ (D *ᵥ v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

/-- Point normalized capacity matrix `C_E = ∫_E Nᵀ N dΩ` (`eq:fpm_pointmatrices`). -/
def fpmPointCapacityMatrix {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ ∫ x in E, fpmShapeRow x₀ xSupp x i * fpmShapeRow x₀ xSupp x j

/-- Definitional unfolding of `fpmPointCapacityMatrix`. -/
theorem fpmPointCapacityMatrix_def {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    fpmPointCapacityMatrix E x₀ xSupp =
      Matrix.of fun i j ↦ ∫ x in E, fpmShapeRow x₀ xSupp x i * fpmShapeRow x₀ xSupp x j := rfl

/-- Point diffusion matrix `K_E = ∫_E Bᵀ D B dΩ` (`eq:fpm_pointmatrices`). -/
def fpmPointDiffusionMatrix {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let B := gfdGradMatrix x₀ xSupp; Matrix.of fun i j ↦ ∫ _ in E, (Bᵀ * D * B) i j

/-- Closed-form volume scaling `K_E = volume.real E • (Bᵀ D B)` for constant `D` and `B`. -/
theorem fpmPointDiffusionMatrix_eq_volume_smul {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin d) (Fin d) ℝ) :
    fpmPointDiffusionMatrix E x₀ xSupp D =
      volume.real E • ((gfdGradMatrix x₀ xSupp)ᵀ * D * gfdGradMatrix x₀ xSupp) := by
  ext i j; simp [fpmPointDiffusionMatrix, smul_eq_mul]

/-- Equivalence `v ⬝ᵥ (C_E *ᵥ w) = ∫_E v_h w_h dΩ` for the point capacity matrix. -/
theorem dotProduct_fpmPointCapacityMatrix_mulVec {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hbdd : IsBounded E)
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (v w : Fin (m + 1) → ℝ) :
    v ⬝ᵥ (fpmPointCapacityMatrix E x₀ xSupp *ᵥ w) =
      ∫ x in E, fpmTrialFun x₀ xSupp v x * fpmTrialFun x₀ xSupp w x := by
  have cN := continuous_fpmShapeRow x₀ xSupp
  have hint : ∀ i j : Fin (m + 1), IntegrableOn
      (fun x ↦ v i * w j * (fpmShapeRow x₀ xSupp x i * fpmShapeRow x₀ xSupp x j)) E :=
    fun i j ↦ integrableOn_of_continuous_isBounded_domain hbdd (by fun_prop)
  have hint_i : ∀ i : Fin (m + 1), IntegrableOn
      (fun x ↦ ∑ j, v i * w j * (fpmShapeRow x₀ xSupp x i * fpmShapeRow x₀ xSupp x j)) E :=
    fun i ↦ integrableOn_of_continuous_isBounded_domain hbdd (by fun_prop)
  calc v ⬝ᵥ (fpmPointCapacityMatrix E x₀ xSupp *ᵥ w)
      = ∑ i, ∑ j, v i * w j * ∫ x in E, fpmShapeRow x₀ xSupp x i * fpmShapeRow x₀ xSupp x j := by
        simp only [dotProduct, Matrix.mulVec, fpmPointCapacityMatrix, Matrix.of_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, ∫ x in E, v i * w j * (fpmShapeRow x₀ xSupp x i * fpmShapeRow x₀ xSupp x j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    _ = ∑ i, ∫ x in E, ∑ j, v i * w j * (fpmShapeRow x₀ xSupp x i * fpmShapeRow x₀ xSupp x j) :=
        Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    _ = ∫ x in E, ∑ i, ∑ j, v i * w j * (fpmShapeRow x₀ xSupp x i * fpmShapeRow x₀ xSupp x j) :=
        (integral_finsetSum _ fun i _ ↦ hint_i i).symm
    _ = ∫ x in E, fpmTrialFun x₀ xSupp v x * fpmTrialFun x₀ xSupp w x := by
        congr 1; ext x
        rw [fpmTrialFun_def, fpmTrialFun_def, dotProduct, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equivalence `v ⬝ᵥ (K_E *ᵥ w) = ∫_E ⟪∇v_h, D ∇w_h⟫ dΩ` for the point diffusion matrix. -/
theorem dotProduct_fpmPointDiffusionMatrix_mulVec {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin (m + 1) → ℝ) :
    v ⬝ᵥ (fpmPointDiffusionMatrix E x₀ xSupp D *ᵥ w) =
      ∫ x in E, ⟪gradient (fpmTrialFun x₀ xSupp v) x,
        D.toEuclideanLin (gradient (fpmTrialFun x₀ xSupp w) x)⟫_ℝ := by
  rw [fpmPointDiffusionMatrix_eq_volume_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    setIntegral_fpmTrialFun_stiffness_eq_dotProduct]

/-- Symmetry of the point capacity matrix `C_E`. -/
theorem fpmPointCapacityMatrix_isSymm {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    (fpmPointCapacityMatrix E x₀ xSupp).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, fpmPointCapacityMatrix, Matrix.of_apply, mul_comm]

/-- Positive semidefiniteness of `C_E` on any bounded subdomain `E`. -/
theorem fpmPointCapacityMatrix_posSemidef {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : IsBounded E) (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    (fpmPointCapacityMatrix E x₀ xSupp).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (fpmPointCapacityMatrix_isSymm E x₀ xSupp)) fun v ↦ ?_
  rw [star_trivial, dotProduct_fpmPointCapacityMatrix_mulVec hbdd]
  exact integral_nonneg fun x ↦ mul_self_nonneg _

/-- Symmetry of `K_E` whenever `D` is symmetric. -/
theorem fpmPointDiffusionMatrix_isSymm {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) :
    (fpmPointDiffusionMatrix E x₀ xSupp D).IsSymm := by
  rw [fpmPointDiffusionMatrix_eq_volume_smul, Matrix.IsSymm, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, hD.eq, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Positive semidefiniteness of `K_E` whenever `D` is positive semidefinite. -/
theorem fpmPointDiffusionMatrix_posSemidef {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosSemidef) :
    (fpmPointDiffusionMatrix E x₀ xSupp D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (fpmPointDiffusionMatrix_isSymm E x₀ xSupp
      (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian))) fun v ↦ ?_
  rw [star_trivial, dotProduct_fpmPointDiffusionMatrix_mulVec, setIntegral_fpmTrialFun_stiffness_eq,
    inner_toEuclideanLin_eq_dotProduct_mulVec_local]
  exact mul_nonneg ENNReal.toReal_nonneg (by
    simpa using hD.dotProduct_mulVec_nonneg (gfdGradMatrix x₀ xSupp *ᵥ v))

/-- Every constant nodal vector lies in the kernel of `K_E` (`K_E *ᵥ c = 0`). -/
theorem fpmPointDiffusionMatrix_mulVec_const {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    fpmPointDiffusionMatrix E x₀ xSupp D *ᵥ (fun _ ↦ c) = 0 := by
  rw [fpmPointDiffusionMatrix_eq_volume_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, gfdGradMatrix_mulVec_const, Matrix.mulVec_zero, Matrix.mulVec_zero,
    smul_zero]

/-- Internal boundary diffusion matrix `K_h` (`eq:fpm_pointmatrices`) for an interior facet
`e ∈ ∂E₁ ∩ ∂E₂` between subdomains with outward unit normals `n₁` and `n₂ = -n₁`. -/
def fpmInterfaceMatrix {m₁ m₂ : ℕ} (e : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ : EuclideanSpace ℝ (Fin d)) (xSupp₁ : Fin m₁ → EuclideanSpace ℝ (Fin d))
    (D₁ : Matrix (Fin d) (Fin d) ℝ) (n₁ : EuclideanSpace ℝ (Fin d))
    (x₂ : EuclideanSpace ℝ (Fin d)) (xSupp₂ : Fin m₂ → EuclideanSpace ℝ (Fin d))
    (D₂ : Matrix (Fin d) (Fin d) ℝ) (n₂ : EuclideanSpace ℝ (Fin d)) (η h_e : ℝ) :
    Matrix (Fin (m₁ + 1) ⊕ Fin (m₂ + 1)) (Fin (m₁ + 1) ⊕ Fin (m₂ + 1)) ℝ :=
  let B₁ := gfdGradMatrix x₁ xSupp₁; let B₂ := gfdGradMatrix x₂ xSupp₂
  let g₁ := n₁.ofLp ᵥ* (D₁ * B₁); let g₂ := n₂.ofLp ᵥ* (D₂ * B₂)
  let g₁₂ := n₁.ofLp ᵥ* (D₂ * B₂); let g₂₁ := n₂.ofLp ᵥ* (D₁ * B₁)
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ ∫ x in e, (-(1 / 2 : ℝ) * (fpmShapeRow x₁ xSupp₁ x i * g₁ j +
      g₁ i * fpmShapeRow x₁ xSupp₁ x j) +
      (η / h_e) * (fpmShapeRow x₁ xSupp₁ x i * fpmShapeRow x₁ xSupp₁ x j)) ∂μHE[d - 1])
    (Matrix.of fun i j ↦ ∫ x in e, (-(1 / 2 : ℝ) * (fpmShapeRow x₁ xSupp₁ x i * g₁₂ j +
      g₂₁ i * fpmShapeRow x₂ xSupp₂ x j) -
      (η / h_e) * (fpmShapeRow x₁ xSupp₁ x i * fpmShapeRow x₂ xSupp₂ x j)) ∂μHE[d - 1])
    (Matrix.of fun i j ↦ ∫ x in e, (-(1 / 2 : ℝ) * (fpmShapeRow x₂ xSupp₂ x i * g₂₁ j +
      g₁₂ i * fpmShapeRow x₁ xSupp₁ x j) -
      (η / h_e) * (fpmShapeRow x₂ xSupp₂ x i * fpmShapeRow x₁ xSupp₁ x j)) ∂μHE[d - 1])
    (Matrix.of fun i j ↦ ∫ x in e, (-(1 / 2 : ℝ) * (fpmShapeRow x₂ xSupp₂ x i * g₂ j +
      g₂ i * fpmShapeRow x₂ xSupp₂ x j) +
      (η / h_e) * (fpmShapeRow x₂ xSupp₂ x i * fpmShapeRow x₂ xSupp₂ x j)) ∂μHE[d - 1])

/-- Unconditional symmetry of the internal boundary diffusion matrix `K_h`. -/
theorem fpmInterfaceMatrix_isSymm {m₁ m₂ : ℕ} (e : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ : EuclideanSpace ℝ (Fin d)) (xSupp₁ : Fin m₁ → EuclideanSpace ℝ (Fin d))
    (D₁ : Matrix (Fin d) (Fin d) ℝ) (n₁ : EuclideanSpace ℝ (Fin d))
    (x₂ : EuclideanSpace ℝ (Fin d)) (xSupp₂ : Fin m₂ → EuclideanSpace ℝ (Fin d))
    (D₂ : Matrix (Fin d) (Fin d) ℝ) (n₂ : EuclideanSpace ℝ (Fin d)) (η h_e : ℝ) :
    (fpmInterfaceMatrix e x₁ xSupp₁ D₁ n₁ x₂ xSupp₂ D₂ n₂ η h_e).IsSymm := by
  refine Matrix.IsSymm.fromBlocks ?_ ?_ ?_ <;>
    · ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1; ext x; ring

private lemma vecMul_mul_vec_eq_inner_gradient {d m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin d) (Fin d) ℝ) (n : EuclideanSpace ℝ (Fin d)) (w : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (n.ofLp ᵥ* (D * gfdGradMatrix x₀ xSupp)) ⬝ᵥ w =
      ⟪n, D.toEuclideanLin (gradient (fpmTrialFun x₀ xSupp w) x)⟫_ℝ := by
  rw [gradient_fpmTrialFun, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  exact (inner_toEuclideanLin_eq_dotProduct_mulVec_local D n.ofLp
    (gfdGradMatrix x₀ xSupp *ᵥ w)).symm

private lemma integrableOn_of_isBounded_hausdorff_lt_top {e : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : IsBounded e) (hlt : μHE[d - 1] e < ⊤) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g) : IntegrableOn g e μHE[d - 1] := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hg.continuousOn
  exact Measure.integrableOn_of_bounded hlt.ne hg.aestronglyMeasurable
    (ae_mono (Measure.restrict_mono hR le_rfl)
      (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet fun x hx ↦ hM x hx))

private lemma sum_dotProduct_fromBlocks_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (K₁₁ : Matrix α α ℝ) (K₁₂ : Matrix α β ℝ) (K₂₁ : Matrix β α ℝ) (K₂₂ : Matrix β β ℝ)
    (v₁ w₁ : α → ℝ) (v₂ w₂ : β → ℝ) :
    (Sum.elim v₁ v₂) ⬝ᵥ (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂ *ᵥ Sum.elim w₁ w₂) =
      v₁ ⬝ᵥ (K₁₁ *ᵥ w₁) + v₁ ⬝ᵥ (K₁₂ *ᵥ w₂) + v₂ ⬝ᵥ (K₂₁ *ᵥ w₁) + v₂ ⬝ᵥ (K₂₂ *ᵥ w₂) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

private lemma block_quad_integral {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {e : Set (EuclideanSpace ℝ (Fin d))} (hbdd : IsBounded e) (hlt : μHE[d - 1] e < ⊤)
    (f : ι₁ → ι₂ → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ i j, Continuous (f i j))
    (v : ι₁ → ℝ) (w : ι₂ → ℝ) :
    v ⬝ᵥ ((Matrix.of fun i j ↦ ∫ x in e, f i j x ∂μHE[d - 1]) *ᵥ w) =
      ∫ x in e, ∑ i : ι₁, ∑ j : ι₂, v i * w j * f i j x ∂μHE[d - 1] := by
  have hint : ∀ i j, IntegrableOn (fun x ↦ v i * w j * f i j x) e μHE[d - 1] :=
    fun i j ↦ integrableOn_of_isBounded_hausdorff_lt_top hbdd hlt (continuous_const.mul (hf i j))
  have hint_i : ∀ i, IntegrableOn (fun x ↦ ∑ j : ι₂, v i * w j * f i j x) e μHE[d - 1] :=
    fun i ↦ integrableOn_of_isBounded_hausdorff_lt_top hbdd hlt (by fun_prop)
  calc v ⬝ᵥ ((Matrix.of fun i j ↦ ∫ x in e, f i j x ∂μHE[d - 1]) *ᵥ w)
      = ∑ i, ∑ j, v i * w j * ∫ x in e, f i j x ∂μHE[d - 1] := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, ∫ x in e, v i * w j * f i j x ∂μHE[d - 1] :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    _ = ∑ i, ∫ x in e, ∑ j, v i * w j * f i j x ∂μHE[d - 1] :=
        Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    _ = ∫ x in e, ∑ i, ∑ j, v i * w j * f i j x ∂μHE[d - 1] :=
        (integral_finsetSum _ fun i _ ↦ hint_i i).symm

private lemma sum_block_bilinear {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : ι₁ → ℝ) (b : ι₂ → ℝ) (c₁ c₂ : ℝ) (p₁ r₁ : ι₁ → ℝ) (p₂ r₂ : ι₂ → ℝ) :
    ∑ i : ι₁, ∑ j : ι₂, a i * b j * (c₁ * (p₁ i * r₂ j + r₁ i * p₂ j) + c₂ * (p₁ i * p₂ j)) =
      c₁ * ((∑ i, a i * p₁ i) * (∑ j, b j * r₂ j) + (∑ i, a i * r₁ i) * (∑ j, b j * p₂ j)) +
        c₂ * ((∑ i, a i * p₁ i) * (∑ j, b j * p₂ j)) := by
  have hfact : ∀ (u : ι₁ → ℝ) (v : ι₂ → ℝ),
      ∑ i : ι₁, ∑ j : ι₂, a i * b j * (u i * v j) = (∑ i, a i * u i) * (∑ j, b j * v j) := by
    intro u v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∑ i, ∑ j, a i * b j * (c₁ * (p₁ i * r₂ j + r₁ i * p₂ j) + c₂ * (p₁ i * p₂ j))
      = c₁ * (∑ i, ∑ j, a i * b j * (p₁ i * r₂ j)) +
          c₁ * (∑ i, ∑ j, a i * b j * (r₁ i * p₂ j)) +
          c₂ * (∑ i, ∑ j, a i * b j * (p₁ i * p₂ j)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by rw [hfact p₁ r₂, hfact r₁ p₂, hfact p₁ p₂]; ring

private lemma integral_add_four {e : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure _}
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IntegrableOn f₁ e μ) (h₂ : IntegrableOn f₂ e μ)
    (h₃ : IntegrableOn f₃ e μ) (h₄ : IntegrableOn f₄ e μ) :
    (∫ x in e, f₁ x ∂μ) + (∫ x in e, f₂ x ∂μ) + (∫ x in e, f₃ x ∂μ) + (∫ x in e, f₄ x ∂μ) =
      ∫ x in e, f₁ x + f₂ x + f₃ x + f₄ x ∂μ := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) e μ := h₁.add h₂
  have h123 : IntegrableOn (fun x ↦ f₁ x + f₂ x + f₃ x) e μ := h12.add h₃
  rw [← integral_add h₁ h₂, ← integral_add h12 h₃, ← integral_add h123 h₄]

/-- Exact facet-integral representation of `fpmInterfaceMatrix` (`K_h`) matching the interior
consistency, symmetry, and penalty terms of `eq:fpm_consistent` when `n₂ = -n₁`. -/
theorem dotProduct_fpmInterfaceMatrix_mulVec {m₁ m₂ : ℕ}
    {e : Set (EuclideanSpace ℝ (Fin d))} (hbdd : IsBounded e) (hlt : μHE[d - 1] e < ⊤)
    (x₁ : EuclideanSpace ℝ (Fin d)) (xSupp₁ : Fin m₁ → EuclideanSpace ℝ (Fin d))
    (D₁ : Matrix (Fin d) (Fin d) ℝ) (n₁ : EuclideanSpace ℝ (Fin d))
    (x₂ : EuclideanSpace ℝ (Fin d)) (xSupp₂ : Fin m₂ → EuclideanSpace ℝ (Fin d))
    (D₂ : Matrix (Fin d) (Fin d) ℝ) {n₂ : EuclideanSpace ℝ (Fin d)} (hn : n₂ = -n₁)
    (η h_e : ℝ) (v₁ w₁ : Fin (m₁ + 1) → ℝ) (v₂ w₂ : Fin (m₂ + 1) → ℝ) :
    (Sum.elim v₁ v₂) ⬝ᵥ
        (fpmInterfaceMatrix e x₁ xSupp₁ D₁ n₁ x₂ xSupp₂ D₂ n₂ η h_e *ᵥ Sum.elim w₁ w₂) =
      ∫ x in e,
        (-(fpmAvg (.internal
              ⟪n₁, D₁.toEuclideanLin (gradient (fpmTrialFun x₁ xSupp₁ w₁) x)⟫_ℝ
              ⟪n₁, D₂.toEuclideanLin (gradient (fpmTrialFun x₂ xSupp₂ w₂) x)⟫_ℝ) *
            fpmJump (.internal (fpmTrialFun x₁ xSupp₁ v₁ x) (fpmTrialFun x₂ xSupp₂ v₂ x))) -
          fpmAvg (.internal
              ⟪n₁, D₁.toEuclideanLin (gradient (fpmTrialFun x₁ xSupp₁ v₁) x)⟫_ℝ
              ⟪n₁, D₂.toEuclideanLin (gradient (fpmTrialFun x₂ xSupp₂ v₂) x)⟫_ℝ) *
            fpmJump (.internal (fpmTrialFun x₁ xSupp₁ w₁ x) (fpmTrialFun x₂ xSupp₂ w₂ x)) +
          (η / h_e) *
            (fpmJump (.internal (fpmTrialFun x₁ xSupp₁ w₁ x) (fpmTrialFun x₂ xSupp₂ w₂ x)) *
              fpmJump (.internal (fpmTrialFun x₁ xSupp₁ v₁ x) (fpmTrialFun x₂ xSupp₂ v₂ x))))
        ∂μHE[d - 1] := by
  let N₁ := fpmShapeRow x₁ xSupp₁; let N₂ := fpmShapeRow x₂ xSupp₂
  let g₁ := n₁.ofLp ᵥ* (D₁ * gfdGradMatrix x₁ xSupp₁)
  let g₂ := n₂.ofLp ᵥ* (D₂ * gfdGradMatrix x₂ xSupp₂)
  let g₁₂ := n₁.ofLp ᵥ* (D₂ * gfdGradMatrix x₂ xSupp₂)
  let g₂₁ := n₂.ofLp ᵥ* (D₁ * gfdGradMatrix x₁ xSupp₁)
  have cN₁ := continuous_fpmShapeRow x₁ xSupp₁; have cN₂ := continuous_fpmShapeRow x₂ xSupp₂
  let f₁₁ := fun i j x ↦ -(1 / 2 : ℝ) * (N₁ x i * g₁ j + g₁ i * N₁ x j) +
    (η / h_e) * (N₁ x i * N₁ x j)
  let f₂₂ := fun i j x ↦ -(1 / 2 : ℝ) * (N₂ x i * g₂ j + g₂ i * N₂ x j) +
    (η / h_e) * (N₂ x i * N₂ x j)
  let f₁₂ := fun i j x ↦ -(1 / 2 : ℝ) * (N₁ x i * g₁₂ j + g₂₁ i * N₂ x j) +
    (-(η / h_e)) * (N₁ x i * N₂ x j)
  let f₂₁ := fun i j x ↦ -(1 / 2 : ℝ) * (N₂ x i * g₂₁ j + g₁₂ i * N₁ x j) +
    (-(η / h_e)) * (N₂ x i * N₁ x j)
  have hI : ∀ {ι₁ ι₂} [Fintype ι₁] [Fintype ι₂] (F : ι₁ → ι₂ → EuclideanSpace ℝ (Fin d) → ℝ)
      (hF : ∀ i j, Continuous (F i j)) (a : ι₁ → ℝ) (b : ι₂ → ℝ),
      IntegrableOn (fun x ↦ ∑ i, ∑ j, a i * b j * F i j x) e μHE[d - 1] := fun _ _ _ _ ↦
    integrableOn_of_isBounded_hausdorff_lt_top hbdd hlt (by fun_prop)
  have hblocks : fpmInterfaceMatrix e x₁ xSupp₁ D₁ n₁ x₂ xSupp₂ D₂ n₂ η h_e =
      Matrix.fromBlocks (Matrix.of fun i j ↦ ∫ x in e, f₁₁ i j x ∂μHE[d - 1])
        (Matrix.of fun i j ↦ ∫ x in e, f₁₂ i j x ∂μHE[d - 1])
        (Matrix.of fun i j ↦ ∫ x in e, f₂₁ i j x ∂μHE[d - 1])
        (Matrix.of fun i j ↦ ∫ x in e, f₂₂ i j x ∂μHE[d - 1]) := by
    ext p q; rcases p with i | i <;> rcases q with j | j
    · simp only [fpmInterfaceMatrix, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      dsimp only [f₁₁]
    · simp only [fpmInterfaceMatrix, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      dsimp only [f₁₂, N₁, N₂, g₁₂, g₂₁]; congr 1; ext x; ring
    · simp only [fpmInterfaceMatrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      dsimp only [f₂₁, N₁, N₂, g₁₂, g₂₁]; congr 1; ext x; ring
    · simp only [fpmInterfaceMatrix, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      dsimp only [f₂₂]
  rw [hblocks, sum_dotProduct_fromBlocks_mulVec,
    block_quad_integral hbdd hlt f₁₁ (fun _ _ ↦ by fun_prop) v₁ w₁,
    block_quad_integral hbdd hlt f₁₂ (fun _ _ ↦ by fun_prop) v₁ w₂,
    block_quad_integral hbdd hlt f₂₁ (fun _ _ ↦ by fun_prop) v₂ w₁,
    block_quad_integral hbdd hlt f₂₂ (fun _ _ ↦ by fun_prop) v₂ w₂,
    integral_add_four (hI f₁₁ (fun _ _ ↦ by fun_prop) v₁ w₁)
      (hI f₁₂ (fun _ _ ↦ by fun_prop) v₁ w₂) (hI f₂₁ (fun _ _ ↦ by fun_prop) v₂ w₁)
      (hI f₂₂ (fun _ _ ↦ by fun_prop) v₂ w₂)]
  congr 1; ext x
  have hg₂_eq : g₂ = -g₁₂ := by
    ext j; simp [g₂, g₁₂, hn, Matrix.vecMul, dotProduct]
  have hg₂₁_eq : g₂₁ = -g₁ := by
    ext j; simp [g₂₁, g₁, hn, Matrix.vecMul, dotProduct]
  have hv₁_eq : ∑ i, v₁ i * N₁ x i = fpmTrialFun x₁ xSupp₁ v₁ x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hv₂_eq : ∑ i, v₂ i * N₂ x i = fpmTrialFun x₂ xSupp₂ v₂ x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hw₁_eq : ∑ j, w₁ j * N₁ x j = fpmTrialFun x₁ xSupp₁ w₁ x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hw₂_eq : ∑ j, w₂ j * N₂ x j = fpmTrialFun x₂ xSupp₂ w₂ x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hgv₁ : ∑ i, v₁ i * g₁ i =
      ⟪n₁, D₁.toEuclideanLin (gradient (fpmTrialFun x₁ xSupp₁ v₁) x)⟫_ℝ := by
    rw [← vecMul_mul_vec_eq_inner_gradient x₁ xSupp₁ D₁ n₁ v₁ x]
    simp [dotProduct, g₁, mul_comm]
  have hgw₁ : ∑ j, w₁ j * g₁ j =
      ⟪n₁, D₁.toEuclideanLin (gradient (fpmTrialFun x₁ xSupp₁ w₁) x)⟫_ℝ := by
    rw [← vecMul_mul_vec_eq_inner_gradient x₁ xSupp₁ D₁ n₁ w₁ x]
    simp [dotProduct, g₁, mul_comm]
  have hgv₂ : ∑ i, v₂ i * g₁₂ i =
      ⟪n₁, D₂.toEuclideanLin (gradient (fpmTrialFun x₂ xSupp₂ v₂) x)⟫_ℝ := by
    rw [← vecMul_mul_vec_eq_inner_gradient x₂ xSupp₂ D₂ n₁ v₂ x]
    simp [dotProduct, g₁₂, mul_comm]
  have hgw₂ : ∑ j, w₂ j * g₁₂ j =
      ⟪n₁, D₂.toEuclideanLin (gradient (fpmTrialFun x₂ xSupp₂ w₂) x)⟫_ℝ := by
    rw [← vecMul_mul_vec_eq_inner_gradient x₂ xSupp₂ D₂ n₁ w₂ x]
    simp [dotProduct, g₁₂, mul_comm]
  dsimp only [f₁₁, f₁₂, f₂₁, f₂₂]
  rw [sum_block_bilinear v₁ w₁ _ _ (N₁ x) g₁ (N₁ x) g₁,
    sum_block_bilinear v₁ w₂ _ _ (N₁ x) g₂₁ (N₂ x) g₁₂,
    sum_block_bilinear v₂ w₁ _ _ (N₂ x) g₁₂ (N₁ x) g₂₁,
    sum_block_bilinear v₂ w₂ _ _ (N₂ x) g₂ (N₂ x) g₂]
  simp only [hg₂_eq, hg₂₁_eq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv₁_eq, hv₂_eq,
    hw₁_eq, hw₂_eq, hgv₁, hgw₁, hgv₂, hgw₂, fpmAvg_internal, fpmJump_internal]
  ring

private lemma vecMul_gfd_sum_zero {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    ∑ j, (n.ofLp ᵥ* (D * gfdGradMatrix x₀ xSupp)) j = 0 := by
  have h1 : (D * gfdGradMatrix x₀ xSupp) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, gfdGradMatrix_mulVec_const, Matrix.mulVec_zero]
  have h2 : (n.ofLp ᵥ* (D * gfdGradMatrix x₀ xSupp)) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [← Matrix.dotProduct_mulVec, h1, dotProduct_zero]
  simpa [dotProduct] using h2

private lemma sum_row_const {ι : Type*} [Fintype ι] (a₀ r₀ b₀ c : ℝ) (p q : ι → ℝ)
    (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 0) :
    ∑ j : ι, (-(1 / 2 : ℝ) * (a₀ * q j + r₀ * p j) + b₀ * (a₀ * p j)) * c =
      (-(1 / 2 : ℝ) * r₀ + b₀ * a₀) * c := by
  calc ∑ j : ι, (-(1 / 2 : ℝ) * (a₀ * q j + r₀ * p j) + b₀ * (a₀ * p j)) * c
      = (-(1 / 2 : ℝ) * a₀ * c) * ∑ j, q j + (-(1 / 2 : ℝ) * r₀ + b₀ * a₀) * c * ∑ j, p j := by
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (-(1 / 2 : ℝ) * r₀ + b₀ * a₀) * c := by rw [hq, hp]; ring

private lemma interface_row_sum_zero {d m₁ m₂ : ℕ}
    {e : Set (EuclideanSpace ℝ (Fin d))} (hbdd : IsBounded e) (hlt : μHE[d - 1] e < ⊤)
    (N₁ : EuclideanSpace ℝ (Fin d) → Fin (m₁ + 1) → ℝ) (cN₁ : ∀ j, Continuous (fun x ↦ N₁ x j))
    (N₂ : EuclideanSpace ℝ (Fin d) → Fin (m₂ + 1) → ℝ) (cN₂ : ∀ j, Continuous (fun x ↦ N₂ x j))
    (hN₁ : ∀ x, ∑ j, N₁ x j = 1) (hN₂ : ∀ x, ∑ j, N₂ x j = 1)
    (g₁ g₂ : Fin (m₁ + 1) → ℝ) (g₁₂ : Fin (m₂ + 1) → ℝ)
    (hg₁ : ∑ j, g₁ j = 0) (hg₁₂ : ∑ j, g₁₂ j = 0) (hopp : g₂ = -g₁) (s c : ℝ) (i : Fin (m₁ + 1)) :
    (∑ j : Fin (m₁ + 1), ∫ x in e, (-(1 / 2 : ℝ) * (N₁ x i * g₁ j + g₁ i * N₁ x j) +
        s * (N₁ x i * N₁ x j)) * c ∂μHE[d - 1]) +
      (∑ j : Fin (m₂ + 1), ∫ x in e, (-(1 / 2 : ℝ) * (N₁ x i * g₁₂ j + g₂ i * N₂ x j) -
        s * (N₁ x i * N₂ x j)) * c ∂μHE[d - 1]) = 0 := by
  have hI₁ : ∀ j, IntegrableOn (fun x ↦ (-(1 / 2 : ℝ) * (N₁ x i * g₁ j + g₁ i * N₁ x j) +
      s * (N₁ x i * N₁ x j)) * c) e μHE[d - 1] := fun j ↦
    integrableOn_of_isBounded_hausdorff_lt_top hbdd hlt (by have := cN₁ i; have := cN₁ j; fun_prop)
  have hI₂ : ∀ j, IntegrableOn (fun x ↦ (-(1 / 2 : ℝ) * (N₁ x i * g₁₂ j + g₂ i * N₂ x j) -
      s * (N₁ x i * N₂ x j)) * c) e μHE[d - 1] := fun j ↦
    integrableOn_of_isBounded_hausdorff_lt_top hbdd hlt (by have := cN₁ i; have := cN₂ j; fun_prop)
  have hs₁ : IntegrableOn (fun x ↦ ∑ j, (-(1 / 2 : ℝ) * (N₁ x i * g₁ j + g₁ i * N₁ x j) +
      s * (N₁ x i * N₁ x j)) * c) e μHE[d - 1] :=
    integrableOn_of_isBounded_hausdorff_lt_top hbdd hlt (by have := cN₁; fun_prop)
  have hs₂ : IntegrableOn (fun x ↦ ∑ j, (-(1 / 2 : ℝ) * (N₁ x i * g₁₂ j + g₂ i * N₂ x j) -
      s * (N₁ x i * N₂ x j)) * c) e μHE[d - 1] :=
    integrableOn_of_isBounded_hausdorff_lt_top hbdd hlt (by have := cN₁ i; have := cN₂; fun_prop)
  rw [← integral_finsetSum _ fun j _ ↦ hI₁ j, ← integral_finsetSum _ fun j _ ↦ hI₂ j,
    ← integral_add hs₁ hs₂]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  have h2' : ∑ j : Fin (m₂ + 1), (-(1 / 2 : ℝ) * (N₁ x i * g₁₂ j + g₂ i * N₂ x j) -
      s * (N₁ x i * N₂ x j)) * c = (-(1 / 2 : ℝ) * g₂ i + (-s) * N₁ x i) * c := by
    simpa [sub_eq_add_neg, neg_mul] using
      sum_row_const (N₁ x i) (g₂ i) (-s) c (N₂ x) g₁₂ (hN₂ x) hg₁₂
  rw [sum_row_const (N₁ x i) (g₁ i) s c (N₁ x) g₁ (hN₁ x) hg₁, h2', congrFun hopp i, Pi.neg_apply]
  ring

/-- Constant nodal vectors lie in the kernel of `fpmInterfaceMatrix` (`K_h *ᵥ c = 0`). -/
theorem fpmInterfaceMatrix_mulVec_const {m₁ m₂ : ℕ}
    {e : Set (EuclideanSpace ℝ (Fin d))} (hbdd : IsBounded e) (hlt : μHE[d - 1] e < ⊤)
    (x₁ : EuclideanSpace ℝ (Fin d)) (xSupp₁ : Fin m₁ → EuclideanSpace ℝ (Fin d))
    (D₁ : Matrix (Fin d) (Fin d) ℝ) (n₁ : EuclideanSpace ℝ (Fin d))
    (x₂ : EuclideanSpace ℝ (Fin d)) (xSupp₂ : Fin m₂ → EuclideanSpace ℝ (Fin d))
    (D₂ : Matrix (Fin d) (Fin d) ℝ) {n₂ : EuclideanSpace ℝ (Fin d)} (hn : n₂ = -n₁)
    (η h_e c : ℝ) :
    fpmInterfaceMatrix e x₁ xSupp₁ D₁ n₁ x₂ xSupp₂ D₂ n₂ η h_e *ᵥ (fun _ ↦ c) = 0 := by
  let g₁ := n₁.ofLp ᵥ* (D₁ * gfdGradMatrix x₁ xSupp₁)
  let g₂ := n₂.ofLp ᵥ* (D₂ * gfdGradMatrix x₂ xSupp₂)
  let g₁₂ := n₁.ofLp ᵥ* (D₂ * gfdGradMatrix x₂ xSupp₂)
  let g₂₁ := n₂.ofLp ᵥ* (D₁ * gfdGradMatrix x₁ xSupp₁)
  have hg₂_eq : g₂ = -g₁₂ := by ext j; simp [g₂, g₁₂, hn, Matrix.vecMul, dotProduct]
  have hg₂₁_eq : g₂₁ = -g₁ := by ext j; simp [g₂₁, g₁, hn, Matrix.vecMul, dotProduct]
  ext p; rcases p with i | i
  · have hr := interface_row_sum_zero hbdd hlt (fpmShapeRow x₁ xSupp₁)
      (continuous_fpmShapeRow x₁ xSupp₁) (fpmShapeRow x₂ xSupp₂)
      (continuous_fpmShapeRow x₂ xSupp₂) (sum_fpmShapeRow_eq_one x₁ xSupp₁)
      (sum_fpmShapeRow_eq_one x₂ xSupp₂) g₁ g₂₁ g₁₂
      (vecMul_gfd_sum_zero x₁ xSupp₁ D₁ n₁) (vecMul_gfd_sum_zero x₂ xSupp₂ D₂ n₁)
      hg₂₁_eq (η / h_e) c i
    simpa [Matrix.mulVec, dotProduct, fpmInterfaceMatrix, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, integral_mul_const]
      using hr
  · have hr := interface_row_sum_zero hbdd hlt (fpmShapeRow x₂ xSupp₂)
      (continuous_fpmShapeRow x₂ xSupp₂) (fpmShapeRow x₁ xSupp₁)
      (continuous_fpmShapeRow x₁ xSupp₁) (sum_fpmShapeRow_eq_one x₂ xSupp₂)
      (sum_fpmShapeRow_eq_one x₁ xSupp₁) g₂ g₁₂ g₂₁
      (vecMul_gfd_sum_zero x₂ xSupp₂ D₂ n₂) (vecMul_gfd_sum_zero x₁ xSupp₁ D₁ n₂)
      (by ext j; simp [hg₂_eq]) (η / h_e) c i
    rw [add_comm] at hr
    simpa [Matrix.mulVec, dotProduct, fpmInterfaceMatrix, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, integral_mul_const]
      using hr

/-! ## 2. Global Scatter-Add Assembly and Semidiscrete FPM ODE (`eq:fpm_matrixform`) -/

/-- Scatter-add operator `(S_ι A)_{p,q} = ∑_{i, j : ι i = p, ι j = q} A_{i,j}` assembling a
local element/interface matrix into global `N × N` degrees of freedom. -/
def scatterAddMatrix {α : Type*} [Fintype α] {N : ℕ} (ι : α → Fin N)
    (A : Matrix α α ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦ ∑ i : α, ∑ j : α, if ι i = p ∧ ι j = q then A i j else 0

/-- Adjointness of `scatterAddMatrix` with restriction `v ↦ v ∘ ι`. -/
theorem dotProduct_scatterAddMatrix_mulVec {α : Type*} [Fintype α] {N : ℕ}
    (ι : α → Fin N) (A : Matrix α α ℝ) (v w : Fin N → ℝ) :
    v ⬝ᵥ (scatterAddMatrix ι A *ᵥ w) = (v ∘ ι) ⬝ᵥ (A *ᵥ (w ∘ ι)) := by
  simp only [dotProduct, Matrix.mulVec, scatterAddMatrix, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  trans ∑ i : α, ∑ j : α, ∑ p : Fin N, ∑ q : Fin N,
      if ι i = p ∧ ι j = q then v p * (A i j * w q) else 0
  · let F : (Fin N × Fin N) × (α × α) → ℝ := fun ⟨⟨p, q⟩, ⟨i, j⟩⟩ ↦
      v p * ((if ι i = p ∧ ι j = q then A i j else 0) * w q)
    let G : (α × α) × (Fin N × Fin N) → ℝ := fun ⟨⟨i, j⟩, ⟨p, q⟩⟩ ↦
      if ι i = p ∧ ι j = q then v p * (A i j * w q) else 0
    have hlhs : (∑ p : Fin N, ∑ q : Fin N, ∑ i : α, ∑ j : α,
        v p * ((if ι i = p ∧ ι j = q then A i j else 0) * w q)) =
        ∑ z : (Fin N × Fin N) × (α × α), F z := by
      simp only [Fintype.sum_prod_type, F]
    have hrhs : (∑ i : α, ∑ j : α, ∑ p : Fin N, ∑ q : Fin N,
        if ι i = p ∧ ι j = q then v p * (A i j * w q) else 0) =
        ∑ z : (α × α) × (Fin N × Fin N), G z := by
      simp only [Fintype.sum_prod_type, G]
    rw [hlhs, hrhs, ← Equiv.sum_comp (Equiv.prodComm (α × α) (Fin N × Fin N)) F]
    refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, ⟨p, q⟩⟩ _ ↦ ?_
    dsimp only [Equiv.prodComm_apply, Prod.swap, F, G]; split_ifs <;> ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [ite_and]

/-- `scatterAddMatrix` preserves matrix symmetry. -/
theorem isSymm_scatterAddMatrix {α : Type*} [Fintype α] {N : ℕ}
    (ι : α → Fin N) {A : Matrix α α ℝ} (hA : A.IsSymm) : (scatterAddMatrix ι A).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, scatterAddMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : ι i = q ∧ ι j = p
  · simp [h, hA.apply j i]
  · have h' : ¬(ι j = p ∧ ι i = q) := fun ⟨a, b⟩ ↦ h ⟨b, a⟩; simp [h, h']

/-- `scatterAddMatrix` preserves positive semidefiniteness. -/
theorem posSemidef_scatterAddMatrix {α : Type*} [Fintype α] {N : ℕ}
    (ι : α → Fin N) {A : Matrix α α ℝ} (hA : A.PosSemidef) :
    (scatterAddMatrix ι A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_scatterAddMatrix ι (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian))) fun v ↦ ?_
  rw [star_trivial, dotProduct_scatterAddMatrix_mulVec]
  simpa using hA.dotProduct_mulVec_nonneg (v ∘ ι)

/-- `scatterAddMatrix` preserves constant-vector nullspace `A *ᵥ c = 0`. -/
theorem scatterAddMatrix_mulVec_const {α : Type*} [Fintype α] {N : ℕ}
    (ι : α → Fin N) {A : Matrix α α ℝ} (c : ℝ) (hA : A *ᵥ (fun _ ↦ c) = 0) :
    scatterAddMatrix ι A *ᵥ (fun _ ↦ c) = 0 := by
  ext p; simp only [Matrix.mulVec, dotProduct, scatterAddMatrix, Matrix.of_apply, Pi.zero_apply]
  calc ∑ q : Fin N, (∑ i : α, ∑ j : α, if ι i = p ∧ ι j = q then A i j else 0) * c
      = ∑ i : α, if ι i = p then (∑ j : α, A i j * c) else 0 := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; by_cases hi : ι i = p <;> simp [hi]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
          split_ifs with hi
          · simpa [Matrix.mulVec, dotProduct] using congrFun hA i
          · rfl

/-- Complete spatial discretization of the FPM cardiac monodomain diffusion problem on `N` global
nodes (`eq:fpm_pointmatrices`–`eq:fpm_matrixform`). -/
structure FPMDiscretization (d N : ℕ) where
  /-- Conforming polyhedral partition of `Ω`. -/
  partition : FPMPartition d
  /-- Support-stencil neighbor count `m_k` for each subdomain `k`. -/
  m : Fin partition.numSubdomains → ℕ
  /-- Subdomain collocation point `x_0^{(k)}` for each subdomain `k`. -/
  center : Fin partition.numSubdomains → EuclideanSpace ℝ (Fin d)
  /-- Support-domain neighbor coordinates `x_1^{(k)}, ..., x_{m_k}^{(k)}`. -/
  supp : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin d)
  /-- Local-to-global degree-of-freedom map `[0, ..., m_k] → Fin N` for each subdomain `k`. -/
  scatter : ∀ k, Fin (m k + 1) → Fin N
  /-- Piecewise-constant cardiac fiber diffusion tensor `D_k` on each subdomain `k`. -/
  diffTensor : Fin partition.numSubdomains → Matrix (Fin d) (Fin d) ℝ

/-- Piecewise-linear broken FPM trial function on subdomain `k` associated with global nodal
vector `V : Fin N → ℝ`. -/
def FPMDiscretization.trialFun {d N : ℕ} (disc : FPMDiscretization d N) (V : Fin N → ℝ)
    (k : Fin disc.partition.numSubdomains) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fpmTrialFun (disc.center k) (disc.supp k) (V ∘ disc.scatter k) x

/-- Piecewise-constant Euclidean linear diffusion operator induced by `disc.diffTensor`. -/
def FPMDiscretization.diffOp {d N : ℕ} (disc : FPMDiscretization d N) :
    Fin disc.partition.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  fun k _ ↦ (disc.diffTensor k).toEuclideanLin

/-- Assembled global normalized capacity matrix `C = ∑_E S_E(C_E)`. -/
def assembleFPMCapacity {d N : ℕ} (disc : FPMDiscretization d N) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ k : Fin disc.partition.numSubdomains,
    scatterAddMatrix (disc.scatter k)
      (fpmPointCapacityMatrix (disc.partition.subdomain k).domain (disc.center k) (disc.supp k))

/-- Assembled global FPM diffusion matrix `K = ∑_E S_E(K_E) + ∑_{e ∈ Γ_h} S_e(K_h)`. -/
def assembleFPMDiffusion {d N : ℕ} (disc : FPMDiscretization d N) (η : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (∑ k : Fin disc.partition.numSubdomains,
    scatterAddMatrix (disc.scatter k)
      (fpmPointDiffusionMatrix (disc.partition.subdomain k).domain
        (disc.center k) (disc.supp k) (disc.diffTensor k))) +
  ∑ e : Fin disc.partition.numIntFaces,
    scatterAddMatrix
      (Sum.elim (disc.scatter (disc.partition.leftSub e))
        (disc.scatter (disc.partition.rightSub e)))
      (fpmInterfaceMatrix (disc.partition.intFaceSet e)
        (disc.center (disc.partition.leftSub e)) (disc.supp (disc.partition.leftSub e))
        (disc.diffTensor (disc.partition.leftSub e)) (disc.partition.intNormal e)
        (disc.center (disc.partition.rightSub e)) (disc.supp (disc.partition.rightSub e))
        (disc.diffTensor (disc.partition.rightSub e))
        ((disc.partition.subdomain (disc.partition.rightSub e)).normal
          (disc.partition.rightFacet e))
        η (disc.partition.faceLength e))

/-- Symmetry of the global capacity matrix `C`. -/
theorem assembleFPMCapacity_isSymm {d N : ℕ} (disc : FPMDiscretization d N) :
    (assembleFPMCapacity disc).IsSymm := by
  rw [assembleFPMCapacity, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    isSymm_scatterAddMatrix _ (fpmPointCapacityMatrix_isSymm _ _ _)

/-- Positive semidefiniteness of the global capacity matrix `C`. -/
theorem assembleFPMCapacity_posSemidef {d N : ℕ} (disc : FPMDiscretization d N) :
    (assembleFPMCapacity disc).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (assembleFPMCapacity_isSymm disc)) fun v ↦ ?_
  simp only [star_trivial, assembleFPMCapacity, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_nonneg fun k _ ↦ by
    simpa using (posSemidef_scatterAddMatrix (disc.scatter k)
      (fpmPointCapacityMatrix_posSemidef (disc.partition.subdomain k).isBounded_domain
        (disc.center k) (disc.supp k))).dotProduct_mulVec_nonneg v

/-- Symmetry of the global diffusion matrix `K` whenever every subdomain diffusion tensor is
symmetric. -/
theorem assembleFPMDiffusion_isSymm {d N : ℕ} (disc : FPMDiscretization d N)
    (hD : ∀ k, (disc.diffTensor k).IsSymm) (η : ℝ) :
    (assembleFPMDiffusion disc η).IsSymm := by
  rw [assembleFPMDiffusion, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sum,
    Matrix.transpose_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ isSymm_scatterAddMatrix _
      (fpmPointDiffusionMatrix_isSymm _ _ _ (hD k))
  · exact Finset.sum_congr rfl fun e _ ↦ isSymm_scatterAddMatrix _
      (fpmInterfaceMatrix_isSymm _ _ _ _ _ _ _ _ _ _ _)

/-- Every constant nodal vector lies in the kernel of the global Neumann FPM diffusion matrix
(`K *ᵥ (fun _ ↦ c) = 0`). -/
theorem assembleFPMDiffusion_mulVec_const {d N : ℕ} (disc : FPMDiscretization d N) (η c : ℝ) :
    assembleFPMDiffusion disc η *ᵥ (fun _ ↦ c) = 0 := by
  rw [assembleFPMDiffusion, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
  have h1 : (∑ k : Fin disc.partition.numSubdomains,
      scatterAddMatrix (disc.scatter k) (fpmPointDiffusionMatrix (disc.partition.subdomain k).domain
        (disc.center k) (disc.supp k) (disc.diffTensor k)) *ᵥ fun _ ↦ c) = 0 :=
    Finset.sum_eq_zero fun k _ ↦
      scatterAddMatrix_mulVec_const _ c (fpmPointDiffusionMatrix_mulVec_const _ _ _ _ c)
  have h2 : (∑ e : Fin disc.partition.numIntFaces,
      scatterAddMatrix (Sum.elim (disc.scatter (disc.partition.leftSub e))
        (disc.scatter (disc.partition.rightSub e)))
        (fpmInterfaceMatrix (disc.partition.intFaceSet e)
          (disc.center (disc.partition.leftSub e)) (disc.supp (disc.partition.leftSub e))
          (disc.diffTensor (disc.partition.leftSub e)) (disc.partition.intNormal e)
          (disc.center (disc.partition.rightSub e)) (disc.supp (disc.partition.rightSub e))
          (disc.diffTensor (disc.partition.rightSub e))
          ((disc.partition.subdomain (disc.partition.rightSub e)).normal
            (disc.partition.rightFacet e))
          η (disc.partition.faceLength e)) *ᵥ fun _ ↦ c) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ scatterAddMatrix_mulVec_const _ c
      (fpmInterfaceMatrix_mulVec_const
        ((disc.partition.subdomain (disc.partition.leftSub e)).isBounded_facet _)
        ((disc.partition.subdomain (disc.partition.leftSub e)).hausdorffMeasure_facet_lt_top _)
        _ _ _ _ _ _ _ (disc.partition.normal_eq_neg e) η _ c)
  rw [h1, h2, add_zero]

/-- Exact broken `L^2` inner product representation `v ⬝ᵥ (C *ᵥ w) = ∑_E ∫_E v_h w_h dΩ` for
the global capacity matrix. -/
theorem dotProduct_assembleFPMCapacity_mulVec {d N : ℕ} (disc : FPMDiscretization d N)
    (v w : Fin N → ℝ) :
    v ⬝ᵥ (assembleFPMCapacity disc *ᵥ w) =
      ∑ k : Fin disc.partition.numSubdomains, ∫ x in (disc.partition.subdomain k).domain,
        disc.trialFun v k x * disc.trialFun w k x := by
  simp only [assembleFPMCapacity, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_scatterAddMatrix_mulVec,
    dotProduct_fpmPointCapacityMatrix_mulVec (disc.partition.subdomain k).isBounded_domain]; rfl

private lemma continuous_trialFun {d N : ℕ} (disc : FPMDiscretization d N)
    (u : Fin N → ℝ) (k : Fin disc.partition.numSubdomains) : Continuous (disc.trialFun u k) := by
  have heq : disc.trialFun u k =
      fun x ↦ ∑ i, fpmShapeRow (disc.center k) (disc.supp k) x i * (u ∘ disc.scatter k) i := rfl
  rw [heq]; have := continuous_fpmShapeRow (disc.center k) (disc.supp k); fun_prop

private lemma interface_scatter_quad_eq {d N : ℕ} (disc : FPMDiscretization d N) (η : ℝ)
    (v w : Fin N → ℝ) (e : Fin disc.partition.numIntFaces) :
    v ⬝ᵥ (scatterAddMatrix (Sum.elim (disc.scatter (disc.partition.leftSub e))
        (disc.scatter (disc.partition.rightSub e)))
      (fpmInterfaceMatrix (disc.partition.intFaceSet e)
        (disc.center (disc.partition.leftSub e)) (disc.supp (disc.partition.leftSub e))
        (disc.diffTensor (disc.partition.leftSub e)) (disc.partition.intNormal e)
        (disc.center (disc.partition.rightSub e)) (disc.supp (disc.partition.rightSub e))
        (disc.diffTensor (disc.partition.rightSub e))
        ((disc.partition.subdomain (disc.partition.rightSub e)).normal
          (disc.partition.rightFacet e))
        η (disc.partition.faceLength e)) *ᵥ w) =
      (-(∫ x in disc.partition.intFaceSet e,
          fpmAvg (.internal
            ⟪disc.partition.intNormal e, disc.diffOp (disc.partition.leftSub e) x
              (gradient (disc.trialFun w (disc.partition.leftSub e)) x)⟫_ℝ
            ⟪disc.partition.intNormal e, disc.diffOp (disc.partition.rightSub e) x
              (gradient (disc.trialFun w (disc.partition.rightSub e)) x)⟫_ℝ) *
            fpmJump (.internal (disc.trialFun v (disc.partition.leftSub e) x)
              (disc.trialFun v (disc.partition.rightSub e) x)) ∂μHE[d - 1]) -
        ∫ x in disc.partition.intFaceSet e,
          fpmAvg (.internal
            ⟪disc.partition.intNormal e, disc.diffOp (disc.partition.leftSub e) x
              (gradient (disc.trialFun v (disc.partition.leftSub e)) x)⟫_ℝ
            ⟪disc.partition.intNormal e, disc.diffOp (disc.partition.rightSub e) x
              (gradient (disc.trialFun v (disc.partition.rightSub e)) x)⟫_ℝ) *
            fpmJump (.internal (disc.trialFun w (disc.partition.leftSub e) x)
              (disc.trialFun w (disc.partition.rightSub e) x)) ∂μHE[d - 1]) +
      η * ((1 / disc.partition.faceLength e) * ∫ x in disc.partition.intFaceSet e,
        fpmJump (.internal (disc.trialFun w (disc.partition.leftSub e) x)
          (disc.trialFun w (disc.partition.rightSub e) x)) *
        fpmJump (.internal (disc.trialFun v (disc.partition.leftSub e) x)
          (disc.trialFun v (disc.partition.rightSub e) x)) ∂μHE[d - 1]) := by
  let P := disc.partition
  have hcomp : ∀ (u : Fin N → ℝ),
      u ∘ Sum.elim (disc.scatter (P.leftSub e)) (disc.scatter (P.rightSub e)) =
        Sum.elim (u ∘ disc.scatter (P.leftSub e)) (u ∘ disc.scatter (P.rightSub e)) := fun u ↦ by
    ext p; rcases p with i | i <;> rfl
  rw [dotProduct_scatterAddMatrix_mulVec, hcomp v, hcomp w,
    dotProduct_fpmInterfaceMatrix_mulVec ((P.subdomain (P.leftSub e)).isBounded_facet _)
      ((P.subdomain (P.leftSub e)).hausdorffMeasure_facet_lt_top _) _ _ _ _ _ _ _
      (P.normal_eq_neg e)]
  have intF : ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous F →
      IntegrableOn F (P.intFaceSet e) μHE[d - 1] := fun hF ↦
    integrableOn_of_isBounded_hausdorff_lt_top ((P.subdomain (P.leftSub e)).isBounded_facet _)
      ((P.subdomain (P.leftSub e)).hausdorffMeasure_facet_lt_top _) hF
  have hcvL := continuous_trialFun disc v (P.leftSub e)
  have hcvR := continuous_trialFun disc v (P.rightSub e)
  have hcwL := continuous_trialFun disc w (P.leftSub e)
  have hcwR := continuous_trialFun disc w (P.rightSub e)
  have hcg : ∀ (u : Fin N → ℝ) (k : Fin disc.partition.numSubdomains),
      Continuous (fun x ↦ ⟪P.intNormal e, disc.diffOp k x (gradient (disc.trialFun u k) x)⟫_ℝ) :=
    fun u k ↦ by
      have heq : (fun x ↦ ⟪P.intNormal e, disc.diffOp k x (gradient (disc.trialFun u k) x)⟫_ℝ) =
          fun _ ↦ ⟪P.intNormal e, disc.diffOp k 0
            (WithLp.toLp 2 (gfdGradMatrix (disc.center k) (disc.supp k) *ᵥ
              (u ∘ disc.scatter k)))⟫_ℝ := by
        change (fun x ↦ ⟪P.intNormal e, disc.diffOp k x
          (gradient (fpmTrialFun (disc.center k) (disc.supp k) (u ∘ disc.scatter k)) x)⟫_ℝ) = _
        simp_rw [gradient_fpmTrialFun]; rfl
      rw [heq]; exact continuous_const
  have havg_w : Continuous (fun x ↦ fpmAvg (.internal
      ⟪P.intNormal e, disc.diffOp (P.leftSub e) x
        (gradient (disc.trialFun w (P.leftSub e)) x)⟫_ℝ
      ⟪P.intNormal e, disc.diffOp (P.rightSub e) x
        (gradient (disc.trialFun w (P.rightSub e)) x)⟫_ℝ)) := by
    simp only [fpmAvg_internal]; exact ((hcg w _).add (hcg w _)).div_const 2
  have havg_v : Continuous (fun x ↦ fpmAvg (.internal
      ⟪P.intNormal e, disc.diffOp (P.leftSub e) x
        (gradient (disc.trialFun v (P.leftSub e)) x)⟫_ℝ
      ⟪P.intNormal e, disc.diffOp (P.rightSub e) x
        (gradient (disc.trialFun v (P.rightSub e)) x)⟫_ℝ)) := by
    simp only [fpmAvg_internal]; exact ((hcg v _).add (hcg v _)).div_const 2
  have hI1 : IntegrableOn (fun x ↦ -(fpmAvg (.internal
      ⟪P.intNormal e, disc.diffOp (P.leftSub e) x
        (gradient (disc.trialFun w (P.leftSub e)) x)⟫_ℝ
      ⟪P.intNormal e, disc.diffOp (P.rightSub e) x
        (gradient (disc.trialFun w (P.rightSub e)) x)⟫_ℝ) *
      fpmJump (.internal (disc.trialFun v (P.leftSub e) x)
        (disc.trialFun v (P.rightSub e) x)))) (P.intFaceSet e) μHE[d - 1] :=
    (intF (havg_w.mul (hcvL.sub hcvR))).neg
  have hI2 : IntegrableOn (fun x ↦ -(fpmAvg (.internal
      ⟪P.intNormal e, disc.diffOp (P.leftSub e) x
        (gradient (disc.trialFun v (P.leftSub e)) x)⟫_ℝ
      ⟪P.intNormal e, disc.diffOp (P.rightSub e) x
        (gradient (disc.trialFun v (P.rightSub e)) x)⟫_ℝ) *
      fpmJump (.internal (disc.trialFun w (P.leftSub e) x)
        (disc.trialFun w (P.rightSub e) x)))) (P.intFaceSet e) μHE[d - 1] :=
    (intF (havg_v.mul (hcwL.sub hcwR))).neg
  have hI3 : IntegrableOn (fun x ↦ (η / P.faceLength e) *
      (fpmJump (.internal (disc.trialFun w (P.leftSub e) x)
        (disc.trialFun w (P.rightSub e) x)) *
      fpmJump (.internal (disc.trialFun v (P.leftSub e) x)
        (disc.trialFun v (P.rightSub e) x)))) (P.intFaceSet e) μHE[d - 1] :=
    intF ((continuous_const (y := η / P.faceLength e)).mul
      ((hcwL.sub hcwR).mul (hcvL.sub hcvR)))
  have hmul : η * ((1 / P.faceLength e) * ∫ x in P.intFaceSet e,
      fpmJump (.internal (disc.trialFun w (P.leftSub e) x) (disc.trialFun w (P.rightSub e) x)) *
        fpmJump (.internal (disc.trialFun v (disc.partition.leftSub e) x)
          (disc.trialFun v (disc.partition.rightSub e) x)) ∂μHE[d - 1]) =
      ∫ x in P.intFaceSet e, (η / P.faceLength e) *
        (fpmJump (.internal (disc.trialFun w (P.leftSub e) x) (disc.trialFun w (P.rightSub e) x)) *
          fpmJump (.internal (disc.trialFun v (P.leftSub e) x)
            (disc.trialFun v (P.rightSub e) x))) ∂μHE[d - 1] := by
    rw [← mul_assoc, mul_one_div, ← integral_const_mul]
  have hI12 : IntegrableOn (fun x ↦
      -(fpmAvg (.internal
          ⟪P.intNormal e, disc.diffOp (P.leftSub e) x
            (gradient (disc.trialFun w (P.leftSub e)) x)⟫_ℝ
          ⟪P.intNormal e, disc.diffOp (P.rightSub e) x
            (gradient (disc.trialFun w (P.rightSub e)) x)⟫_ℝ) *
        fpmJump (.internal (disc.trialFun v (P.leftSub e) x)
          (disc.trialFun v (P.rightSub e) x))) +
      -(fpmAvg (.internal
          ⟪P.intNormal e, disc.diffOp (P.leftSub e) x
            (gradient (disc.trialFun v (P.leftSub e)) x)⟫_ℝ
          ⟪P.intNormal e, disc.diffOp (P.rightSub e) x
            (gradient (disc.trialFun v (P.rightSub e)) x)⟫_ℝ) *
        fpmJump (.internal (disc.trialFun w (P.leftSub e) x)
          (disc.trialFun w (P.rightSub e) x)))) (P.intFaceSet e) μHE[d - 1] :=
    hI1.add hI2
  simp_rw [sub_eq_add_neg]
  rw [hmul, ← integral_neg, ← integral_neg, ← integral_add hI1 hI2,
    ← integral_add hI12 hI3]
  rfl

/-- Exact matrix-to-bilinear-form equivalence `v ⬝ᵥ (K *ᵥ w) = fpmBilinear P D η (trialFun w)
(trialFun v)` connecting `eq:fpm_matrixform` (`K V`) to `eq:fpm_consistent`. -/
theorem dotProduct_assembleFPMDiffusion_mulVec {d N : ℕ} (disc : FPMDiscretization d N)
    (η : ℝ) (v w : Fin N → ℝ) :
    v ⬝ᵥ (assembleFPMDiffusion disc η *ᵥ w) =
      fpmBilinear disc.partition disc.diffOp η (disc.trialFun w) (disc.trialFun v) := by
  rw [fpmBilinear_eq_sum, fpmBulkForm_def, fpmFluxForm_def, fpmFluxForm_def, fpmJumpForm_def]
  simp only [assembleFPMDiffusion, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add,
    dotProduct_sum]
  have hbulk : ∑ k : Fin disc.partition.numSubdomains,
      v ⬝ᵥ (scatterAddMatrix (disc.scatter k) (fpmPointDiffusionMatrix
        (disc.partition.subdomain k).domain (disc.center k) (disc.supp k)
        (disc.diffTensor k)) *ᵥ w) =
      ∑ k : Fin disc.partition.numSubdomains, ∫ x in (disc.partition.subdomain k).domain,
        ⟪gradient (disc.trialFun v k) x, disc.diffOp k x (gradient (disc.trialFun w k) x)⟫_ℝ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [dotProduct_scatterAddMatrix_mulVec, dotProduct_fpmPointDiffusionMatrix_mulVec]; rfl
  rw [hbulk]; simp_rw [interface_scatter_quad_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

/-- Positive semidefiniteness of the global diffusion matrix `K` whenever the interior penalty
`η` satisfies the SIPG coercivity threshold `2 C_tr^2 / c₁ + c₁ / 2 ≤ η`. -/
theorem assembleFPMDiffusion_posSemidef_of_coercive {d N : ℕ} (disc : FPMDiscretization d N)
    (hD : ∀ k, (disc.diffTensor k).IsSymm) {gradSq jumpSq : (Fin N → ℝ) → ℝ} {c₁ C_tr η : ℝ}
    (hc₁ : 0 < c₁) (hgrad_nonneg : ∀ w, 0 ≤ gradSq w) (hjump_nonneg : ∀ w, 0 ≤ jumpSq w)
    (hbulk : ∀ w, c₁ * gradSq w ≤ fpmBulkForm disc.partition disc.diffOp
      (disc.trialFun w) (disc.trialFun w))
    (hjump : ∀ w, fpmJumpForm disc.partition (disc.trialFun w) (disc.trialFun w) = jumpSq w)
    (hflux : ∀ u w, |fpmFluxForm disc.partition disc.diffOp (disc.trialFun u) (disc.trialFun w)| ≤
      C_tr * Real.sqrt (gradSq u) * Real.sqrt (jumpSq w))
    (hη : 2 * C_tr ^ 2 / c₁ + c₁ / 2 ≤ η) :
    (assembleFPMDiffusion disc η).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (assembleFPMDiffusion_isSymm disc hD η)) fun v ↦ ?_
  rw [star_trivial, dotProduct_assembleFPMDiffusion_mulVec]
  exact (mul_nonneg (by positivity) (add_nonneg (hgrad_nonneg v) (hjump_nonneg v))).trans
    (fpmBilinear_coercive disc.partition disc.diffOp disc.trialFun hc₁ hgrad_nonneg
      hjump_nonneg hbulk hjump hflux hη v)

private lemma semidiscrete_const_steady {N : ℕ} {C K : Matrix (Fin N) (Fin N) ℝ} (c : ℝ)
    (hK : K *ᵥ (fun _ ↦ c) = 0) : semidiscreteDiffusionOp C K (fun _ ↦ c) = 0 := by
  rw [semidiscreteDiffusionOp_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hK,
    Matrix.mulVec_zero, neg_zero]

/-- Exact semidiscrete FPM pure-diffusion solution `V_diff(t) = exp(-t C⁻¹ K) V₀` solving
`C dV/dt + K V = 0` (`eq:fpm_matrixform`) and preserving spatially uniform steady states. -/
theorem fpmSemidiscrete_ode {d N : ℕ} (disc : FPMDiscretization d N) (η : ℝ)
    (hC : IsUnit (assembleFPMCapacity disc)) (V₀ : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let A_D := semidiscreteDiffusionOp (assembleFPMCapacity disc) (assembleFPMDiffusion disc η)
    let V_diff := (StronglyContinuousSemigroup.ofBounded A_D).realOperator t V₀
    HasDerivAt (fun s ↦ NormedSpace.exp (s • A_D) V₀) (A_D V_diff) t ∧
      assembleFPMCapacity disc *ᵥ (A_D V_diff) + assembleFPMDiffusion disc η *ᵥ V_diff = 0 ∧
      ∀ c : ℝ, A_D (fun _ ↦ c) = 0 :=
  ⟨(semidiscreteDiffusionOp_ode hC V₀ ht).1, (semidiscreteDiffusionOp_ode hC V₀ ht).2,
    fun c ↦ semidiscrete_const_steady c (assembleFPMDiffusion_mulVec_const disc η c)⟩

end FPMMatrices

end Papers.arxiv_2111_06975

end
