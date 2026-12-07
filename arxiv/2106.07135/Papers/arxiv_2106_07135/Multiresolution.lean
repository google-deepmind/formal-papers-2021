module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoqi Yang, Navjot Singh, Cao Xiao, Cheng
   Qian, Edgar Solomonik, Jimeng Sun, "MTC: Multiresolution Tensor Completion from Partial and
   Coarse Observations", arXiv:2106.07135 (v1), https://arxiv.org/abs/2106.07135. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07135.CoupledProblem

/-!
# Multiresolution Factorization: Aspect Subsampling and Factor Interpolation

This module formalizes the multiresolution outer-loop operators of multiresolution tensor
completion (`arXiv:2106.07135v2`) under standard Lean axioms, covering multi-aspect tensor and
aggregation subsampling, resolution-level coupled objectives with known-aggregation propagation,
continuous stride-2 subsampling and neighborhood-averaging interpolation, categorical slab-density
ranking and copy/fill interpolation, and aggregated-mode coarse-to-fine transitions.

## Main declarations

* `Papers.arxiv_2106_07135.subsampleTensor3`, `Papers.arxiv_2106_07135.subsampleFactor`,
  `Papers.arxiv_2106_07135.subsampleAggMatrix`, `Papers.arxiv_2106_07135.subsampleTensor3_mul`,
  `Papers.arxiv_2106_07135.subsampleTensor3_kruskal`,
  `Papers.arxiv_2106_07135.subsampleTensor3_interimTensor`: multi-aspect tensor, factor, and 2D
  aggregation subsampling, and commutation with masking, Kruskal products, and EM interim tensors.
* `Papers.arxiv_2106_07135.ResolutionInstance`, `Papers.arxiv_2106_07135.CoupledFactors`,
  `Papers.arxiv_2106_07135.resolutionInterim`, `Papers.arxiv_2106_07135.resolutionLoss`,
  `Papers.arxiv_2106_07135.IsKnownAggConsistent`, `Papers.arxiv_2106_07135.withPropagatedQ₂`:
  resolution-level problem instances, coupled five-factor iterates, and `Q₂ = P₂ * V` propagation.
* `Papers.arxiv_2106_07135.coarseHalfDim`, `Papers.arxiv_2106_07135.card_filter_even_fin`,
  `Papers.arxiv_2106_07135.continuousSubsampleIdx`,
  `Papers.arxiv_2106_07135.continuousSubsampleFactor`,
  `Papers.arxiv_2106_07135.continuousInterpolate`,
  `Papers.arxiv_2106_07135.continuousSubsampleFactor_continuousInterpolate`,
  `Papers.arxiv_2106_07135.continuousInterpolate_odd_eq_avg_neighbors`,
  `Papers.arxiv_2106_07135.continuousInterpolateLinearMap`,
  `Papers.arxiv_2106_07135.continuousInterpolate_affine_of_lt`: continuous-mode halving, stride-2
  subsampling, neighborhood-smoothing interpolation, linearity, and affine/norm preservation.
* `Papers.arxiv_2106_07135.tensorNnz`, `Papers.arxiv_2106_07135.slabNnzCount2`,
  `Papers.arxiv_2106_07135.IsDenseHalfSelection`, `Papers.arxiv_2106_07135.denseHalfFinset`,
  `Papers.arxiv_2106_07135.denseHalfOrderEmb`,
  `Papers.arxiv_2106_07135.tensorNnz_le_two_mul_sum_denseHalf_mode2`,
  `Papers.arxiv_2106_07135.categoricalInterpolate`, `Papers.arxiv_2106_07135.IsUnitBoxBounded`:
  slab non-zero counts, canonical dense-half selection, dominant-volume bounds, and copy/fill.
* `Papers.arxiv_2106_07135.subsampleResolutionInstance`,
  `Papers.arxiv_2106_07135.interpolateCoupledFactors`,
  `Papers.arxiv_2106_07135.exists_nontrivial_multiresolution_witness`: multi-aspect coarse
  transitions, coupled interpolation, and `4 × 4 × 4` verification witness.

## Source correspondence

Corresponds to Section 4 (``) in `method.tex` of `arXiv:2106.07135v2`:
* `method.tex` §4.1 Steps (1)–(3), Eqs. (8)–(13) (``): `ResolutionInstance`,
  `CoupledFactors`, `resolutionInterim`, `resolutionInterim_eq_interimTensor`, `resolutionLoss`,
  `IsKnownAggConsistent`, `withPropagatedQ₂`.
* `method.tex` §4.2: `subsampleMode1`, `subsampleMode2`, `subsampleMode3`, `subsampleTensor3`,
  `subsampleFactor`, `subsampleTensor3_mul`, `IsBinaryMask.subsampleTensor3`,
  `subsampleTensor3_kruskal`, `subsampleTensor3_interimTensor`.
* `method.tex` §4.3 (``), Eqs. (14)–(18) (``,
  ``, ``): `coarseHalfDim`, `card_filter_even_fin`,
  `continuousSubsampleIdx`, `continuousSubsampleFactor`, `continuousInterpolate`,
  `continuousSubsampleFactor_continuousInterpolate`, `continuousInterpolate_odd_eq_avg_neighbors`,
  `continuousInterpolateLinearMap`, `continuousInterpolate_const_rows`,
  `continuousInterpolate_affine_of_lt`, `abs_continuousInterpolate_le`.
* `method.tex` §4.4, Eqs. (19)–(21): `tensorNnz`, `slabNnzCount1`, `slabNnzCount2`,
  `slabNnzCount3`, `sum_slabNnzCount2_eq_tensorNnz`, `IsDenseHalfSelection`, `slabDensityRank`,
  `denseHalfFinset`, `isDenseHalfSelection_denseHalfFinset`, `denseHalfOrderEmb`,
  `sum_univ_le_two_mul_sum_of_isDenseHalfSelection`, `tensorNnz_le_two_mul_sum_denseHalf_mode2`,
  `categoricalInterpolate`, `subsampleFactor_categoricalInterpolate`, `IsUnitBoxBounded`.
* `method.tex` §4.5: `subsampleAggMatrix`, `mode1AspectEmb`, `mode2AspectEmb`, `coarse1AspectEmb`,
  `coarse2AspectEmb`, `subsampleResolutionInstance`, `interpolateCoupledFactors`,
  `isKnownAggConsistent_interpolateCoupledFactors`, `subsampleFactor_interpolateCoupledFactors_U`,
  `subsampleFactor_interpolateCoupledFactors_V`,
  `continuousSubsampleFactor_interpolateCoupledFactors_W`,
  `subsampleFactor_interpolateCoupledFactors_Q₁`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_07135

open scoped Matrix

/-! ### 1. Aspect subsampling and the resolution-level coupled problem -/

section SubsamplingAndResolutionAPI
variable {I₁' I₁ I₂' I₂ I₃' I₃ J' J I' I J₁ J₂ R : ℕ}

section SubsampleTensorBasic
variable (σ₁ : Fin I₁' → Fin I₁) (σ₂ : Fin I₂' → Fin I₂) (σ₃ : Fin I₃' → Fin I₃)
  (X : Tensor3 I₁ I₂ I₃)

/-- Subsamples a three-mode tensor along mode `1` via index map `σ₁ : Fin I₁' → Fin I₁`. -/
def subsampleMode1 : Tensor3 I₁' I₂ I₃ := of3 fun i₁ i₂ i₃ ↦ eval3 X (σ₁ i₁) i₂ i₃
/-- Subsamples a three-mode tensor along mode `2` via index map `σ₂ : Fin I₂' → Fin I₂`. -/
def subsampleMode2 : Tensor3 I₁ I₂' I₃ := of3 fun i₁ i₂ i₃ ↦ eval3 X i₁ (σ₂ i₂) i₃
/-- Subsamples a three-mode tensor along mode `3` via index map `σ₃ : Fin I₃' → Fin I₃`. -/
def subsampleMode3 : Tensor3 I₁ I₂ I₃' := of3 fun i₁ i₂ i₃ ↦ eval3 X i₁ i₂ (σ₃ i₃)
/-- Simultaneously subsamples a three-mode tensor along all three modes via `(σ₁, σ₂, σ₃)`. -/
def subsampleTensor3 : Tensor3 I₁' I₂' I₃' := of3 fun i₁ i₂ i₃ ↦ eval3 X (σ₁ i₁) (σ₂ i₂) (σ₃ i₃)

/-- Definitional expansion of `subsampleMode1`. -/
theorem subsampleMode1_def : subsampleMode1 σ₁ X = of3 fun i₁ i₂ i₃ ↦ eval3 X (σ₁ i₁) i₂ i₃ := rfl
/-- Definitional expansion of `subsampleMode2`. -/
theorem subsampleMode2_def : subsampleMode2 σ₂ X = of3 fun i₁ i₂ i₃ ↦ eval3 X i₁ (σ₂ i₂) i₃ := rfl
/-- Definitional expansion of `subsampleMode3`. -/
theorem subsampleMode3_def : subsampleMode3 σ₃ X = of3 fun i₁ i₂ i₃ ↦ eval3 X i₁ i₂ (σ₃ i₃) := rfl
/-- Definitional expansion of `subsampleTensor3`. -/
theorem subsampleTensor3_def :
    subsampleTensor3 σ₁ σ₂ σ₃ X = of3 fun i₁ i₂ i₃ ↦ eval3 X (σ₁ i₁) (σ₂ i₂) (σ₃ i₃) := rfl

@[simp, grind =] theorem eval3_subsampleMode1 (i₁ : Fin I₁') (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (subsampleMode1 σ₁ X) i₁ i₂ i₃ = eval3 X (σ₁ i₁) i₂ i₃ := rfl
@[simp, grind =] theorem eval3_subsampleMode2 (i₁ : Fin I₁) (i₂ : Fin I₂') (i₃ : Fin I₃) :
    eval3 (subsampleMode2 σ₂ X) i₁ i₂ i₃ = eval3 X i₁ (σ₂ i₂) i₃ := rfl
@[simp, grind =] theorem eval3_subsampleMode3 (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃') :
    eval3 (subsampleMode3 σ₃ X) i₁ i₂ i₃ = eval3 X i₁ i₂ (σ₃ i₃) := rfl
@[simp, grind =] theorem eval3_subsampleTensor3 (i₁ : Fin I₁') (i₂ : Fin I₂') (i₃ : Fin I₃') :
    eval3 (subsampleTensor3 σ₁ σ₂ σ₃ X) i₁ i₂ i₃ = eval3 X (σ₁ i₁) (σ₂ i₂) (σ₃ i₃) := rfl

/-- Sequential single-mode subsampling along modes `1`, `2`, `3` equals `subsampleTensor3`. -/
theorem subsampleMode3_subsampleMode2_subsampleMode1 :
    subsampleMode3 σ₃ (subsampleMode2 σ₂ (subsampleMode1 σ₁ X)) = subsampleTensor3 σ₁ σ₂ σ₃ X := by
  apply tensor3_ext; simp

@[simp, grind =] theorem subsampleTensor3_id : subsampleTensor3 id id id X = X := by
  apply tensor3_ext; simp
end SubsampleTensorBasic

/-- Functoriality of `subsampleTensor3` under composition of mode index maps. -/
theorem subsampleTensor3_comp {I₁'' I₂'' I₃'' : ℕ}
    (τ₁ : Fin I₁'' → Fin I₁') (τ₂ : Fin I₂'' → Fin I₂') (τ₃ : Fin I₃'' → Fin I₃')
    (σ₁ : Fin I₁' → Fin I₁) (σ₂ : Fin I₂' → Fin I₂) (σ₃ : Fin I₃' → Fin I₃)
    (X : Tensor3 I₁ I₂ I₃) :
    subsampleTensor3 τ₁ τ₂ τ₃ (subsampleTensor3 σ₁ σ₂ σ₃ X) =
      subsampleTensor3 (σ₁ ∘ τ₁) (σ₂ ∘ τ₂) (σ₃ ∘ τ₃) X := by apply tensor3_ext; simp

section SubsampleTensorAlgebra
variable (σ₁ : Fin I₁' → Fin I₁) (σ₂ : Fin I₂' → Fin I₂) (σ₃ : Fin I₃' → Fin I₃)

@[simp, grind =] theorem subsampleTensor3_zero :
    subsampleTensor3 σ₁ σ₂ σ₃ (0 : Tensor3 I₁ I₂ I₃) = 0 := by apply tensor3_ext; simp
@[simp, grind =] theorem subsampleTensor3_one :
    subsampleTensor3 σ₁ σ₂ σ₃ (1 : Tensor3 I₁ I₂ I₃) = 1 := by apply tensor3_ext; simp
/-- Additivity of `subsampleTensor3`. -/
theorem subsampleTensor3_add (X Y : Tensor3 I₁ I₂ I₃) :
    subsampleTensor3 σ₁ σ₂ σ₃ (X + Y) =
      subsampleTensor3 σ₁ σ₂ σ₃ X + subsampleTensor3 σ₁ σ₂ σ₃ Y := by apply tensor3_ext; simp
/-- Subtraction compatibility of `subsampleTensor3`. -/
theorem subsampleTensor3_sub (X Y : Tensor3 I₁ I₂ I₃) :
    subsampleTensor3 σ₁ σ₂ σ₃ (X - Y) =
      subsampleTensor3 σ₁ σ₂ σ₃ X - subsampleTensor3 σ₁ σ₂ σ₃ Y := by apply tensor3_ext; simp
/-- Negation compatibility of `subsampleTensor3`. -/
theorem subsampleTensor3_neg (X : Tensor3 I₁ I₂ I₃) :
    subsampleTensor3 σ₁ σ₂ σ₃ (-X) = -subsampleTensor3 σ₁ σ₂ σ₃ X := by apply tensor3_ext; simp
/-- Entrywise (Hadamard) product compatibility of `subsampleTensor3`: subsampling a masked
observation `M * X` equals masking the subsampled tensor by the subsampled mask. -/
theorem subsampleTensor3_mul (M X : Tensor3 I₁ I₂ I₃) :
    subsampleTensor3 σ₁ σ₂ σ₃ (M * X) =
      subsampleTensor3 σ₁ σ₂ σ₃ M * subsampleTensor3 σ₁ σ₂ σ₃ X := by apply tensor3_ext; simp
/-- Scalar multiplication compatibility of `subsampleTensor3`. -/
theorem subsampleTensor3_smul (c : ℝ) (X : Tensor3 I₁ I₂ I₃) :
    subsampleTensor3 σ₁ σ₂ σ₃ (c • X) = c • subsampleTensor3 σ₁ σ₂ σ₃ X := by
  apply tensor3_ext; simp
end SubsampleTensorAlgebra

/-- Subsampling preserves binary observation masks (`IsBinaryMask`). -/
theorem IsBinaryMask.subsampleTensor3 {M : Tensor3 I₁ I₂ I₃} (hM : IsBinaryMask M)
    (σ₁ : Fin I₁' → Fin I₁) (σ₂ : Fin I₂' → Fin I₂) (σ₃ : Fin I₃' → Fin I₃) :
    IsBinaryMask (_root_.Papers.arxiv_2106_07135.subsampleTensor3 σ₁ σ₂ σ₃ M) := by
  rw [isBinaryMask_iff] at hM ⊢
  intro x; rw [subsampleTensor3_def, of3_apply, eval3_def]; exact hM _

section SubsampleFactorAPI
variable (σ : Fin I' → Fin I) (A B : Matrix (Fin I) (Fin R) ℝ)

/-- Subsamples the rows of a factor matrix `A : Matrix (Fin I) (Fin R) ℝ` via `σ : Fin I' → Fin I`.
-/
def subsampleFactor : Matrix (Fin I') (Fin R) ℝ := A.submatrix σ id
/-- Definitional expansion of `subsampleFactor`. -/
theorem subsampleFactor_def : subsampleFactor σ A = A.submatrix σ id := rfl
@[simp, grind =] theorem subsampleFactor_apply (i : Fin I') (r : Fin R) :
    subsampleFactor σ A i r = A (σ i) r := rfl
@[simp, grind =] theorem subsampleFactor_id : subsampleFactor id A = A := rfl
/-- Composition law for `subsampleFactor`. -/
theorem subsampleFactor_comp {I'' : ℕ} (τ : Fin I'' → Fin I') :
    subsampleFactor τ (subsampleFactor σ A) = subsampleFactor (σ ∘ τ) A := rfl
@[simp, grind =] theorem subsampleFactor_zero :
    subsampleFactor σ (0 : Matrix (Fin I) (Fin R) ℝ) = 0 := rfl
/-- Additivity of `subsampleFactor`. -/
theorem subsampleFactor_add :
    subsampleFactor σ (A + B) = subsampleFactor σ A + subsampleFactor σ B := rfl
/-- Subtraction compatibility of `subsampleFactor`. -/
theorem subsampleFactor_sub :
    subsampleFactor σ (A - B) = subsampleFactor σ A - subsampleFactor σ B := rfl
/-- Scalar linearity of `subsampleFactor`. -/
theorem subsampleFactor_smul (c : ℝ) : subsampleFactor σ (c • A) = c • subsampleFactor σ A := rfl
end SubsampleFactorAPI

section SubsampleAggAPI
variable (σ_coarse : Fin J' → Fin J) (σ_fine : Fin I' → Fin I) (P Q : Matrix (Fin J) (Fin I) ℝ)

/-- Subsamples a known aggregation matrix `P : Matrix (Fin J) (Fin I) ℝ` simultaneously along its
coarse row aspect `σ_coarse` and fine column aspect `σ_fine`. -/
def subsampleAggMatrix : Matrix (Fin J') (Fin I') ℝ := P.submatrix σ_coarse σ_fine
/-- Definitional expansion of `subsampleAggMatrix`. -/
theorem subsampleAggMatrix_def :
    subsampleAggMatrix σ_coarse σ_fine P = P.submatrix σ_coarse σ_fine := rfl
@[simp, grind =] theorem subsampleAggMatrix_apply (j : Fin J') (i : Fin I') :
    subsampleAggMatrix σ_coarse σ_fine P j i = P (σ_coarse j) (σ_fine i) := rfl
@[simp, grind =] theorem subsampleAggMatrix_id : subsampleAggMatrix id id P = P := rfl
/-- Composition law for `subsampleAggMatrix`. -/
theorem subsampleAggMatrix_comp {J'' I'' : ℕ} (τ_coarse : Fin J'' → Fin J')
    (τ_fine : Fin I'' → Fin I') :
    subsampleAggMatrix τ_coarse τ_fine (subsampleAggMatrix σ_coarse σ_fine P) =
      subsampleAggMatrix (σ_coarse ∘ τ_coarse) (σ_fine ∘ τ_fine) P := rfl
@[simp, grind =] theorem subsampleAggMatrix_zero :
    subsampleAggMatrix σ_coarse σ_fine (0 : Matrix (Fin J) (Fin I) ℝ) = 0 := rfl
/-- Additivity of `subsampleAggMatrix`. -/
theorem subsampleAggMatrix_add :
    subsampleAggMatrix σ_coarse σ_fine (P + Q) =
      subsampleAggMatrix σ_coarse σ_fine P + subsampleAggMatrix σ_coarse σ_fine Q := rfl
/-- Scalar linearity of `subsampleAggMatrix`. -/
theorem subsampleAggMatrix_smul (c : ℝ) :
    subsampleAggMatrix σ_coarse σ_fine (c • P) = c • subsampleAggMatrix σ_coarse σ_fine P := rfl
end SubsampleAggAPI

/-- Subsampling a Kruskal tensor `kruskal U V W` equals reconstructing from the row-subsampled
factor matrices. -/
theorem subsampleTensor3_kruskal (σ₁ : Fin I₁' → Fin I₁) (σ₂ : Fin I₂' → Fin I₂)
    (σ₃ : Fin I₃' → Fin I₃) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    subsampleTensor3 σ₁ σ₂ σ₃ (kruskal U V W) =
      kruskal (subsampleFactor σ₁ U) (subsampleFactor σ₂ V) (subsampleFactor σ₃ W) := by
  apply tensor3_ext; simp

/-- Subsampling commutes with expectation-maximization interim-tensor construction. -/
theorem subsampleTensor3_interimTensor (σ₁ : Fin I₁' → Fin I₁) (σ₂ : Fin I₂' → Fin I₂)
    (σ₃ : Fin I₃' → Fin I₃) (M X : Tensor3 I₁ I₂ I₃)
    (Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) :
    subsampleTensor3 σ₁ σ₂ σ₃ (interimTensor M X Uₖ Vₖ Wₖ) =
      interimTensor (subsampleTensor3 σ₁ σ₂ σ₃ M) (subsampleTensor3 σ₁ σ₂ σ₃ X)
        (subsampleFactor σ₁ Uₖ) (subsampleFactor σ₂ Vₖ) (subsampleFactor σ₃ Wₖ) := by
  rw [interimTensor_def, interimTensor_def, subsampleTensor3_add, subsampleTensor3_mul,
    subsampleTensor3_mul, subsampleTensor3_sub, subsampleTensor3_one, subsampleTensor3_kruskal]

/-- Accessible problem inputs at a single multiresolution level `(I₁, I₂, I₃, J₁, J₂)`: binary
observation mask, masked partial observation, mode-1 and mode-2 coarse tensors, known mode-2
aggregation matrix, and coarse penalty weights. -/
@[ext]
structure ResolutionInstance (I₁ I₂ I₃ J₁ J₂ : ℕ) where
  /-- Observation mask `M` on `I₁ × I₂ × I₃`. -/
  mask : Tensor3 I₁ I₂ I₃
  /-- Partially observed tensor `M * X` on `I₁ × I₂ × I₃`. -/
  partialObs : Tensor3 I₁ I₂ I₃
  /-- Mode-1 coarse observation tensor `C₁` on `J₁ × I₂ × I₃`. -/
  coarse1 : Tensor3 J₁ I₂ I₃
  /-- Mode-2 coarse observation tensor `C₂` on `I₁ × J₂ × I₃`. -/
  coarse2 : Tensor3 I₁ J₂ I₃
  /-- Known mode-2 aggregation matrix `P₂ : Matrix (Fin J₂) (Fin I₂) ℝ`. -/
  knownP2 : Matrix (Fin J₂) (Fin I₂) ℝ
  /-- Regularization weight `λ₁` on the mode-1 coarse residual. -/
  lam₁ : ℝ
  /-- Regularization weight `λ₂` on the mode-2 coarse residual. -/
  lam₂ : ℝ

/-- Coupled five-factor iterate `(U, V, W, Q₁, Q₂)` of CP rank `R` at resolution
`(I₁, I₂, I₃, J₁, J₂)`. -/
@[ext]
structure CoupledFactors (I₁ I₂ I₃ J₁ J₂ R : ℕ) where
  /-- Fine mode-1 factor matrix `U : Matrix (Fin I₁) (Fin R) ℝ`. -/
  U : Matrix (Fin I₁) (Fin R) ℝ
  /-- Fine mode-2 factor matrix `V : Matrix (Fin I₂) (Fin R) ℝ`. -/
  V : Matrix (Fin I₂) (Fin R) ℝ
  /-- Fine mode-3 factor matrix `W : Matrix (Fin I₃) (Fin R) ℝ`. -/
  W : Matrix (Fin I₃) (Fin R) ℝ
  /-- Coarse mode-1 auxiliary factor matrix `Q₁ : Matrix (Fin J₁) (Fin R) ℝ`. -/
  Q₁ : Matrix (Fin J₁) (Fin R) ℝ
  /-- Coarse mode-2 auxiliary factor matrix `Q₂ : Matrix (Fin J₂) (Fin R) ℝ`. -/
  Q₂ : Matrix (Fin J₂) (Fin R) ℝ

/-- Resolution-level interim tensor formed from `inst.partialObs` and previous iterate `prev`. -/
def resolutionInterim (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (prev : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) : Tensor3 I₁ I₂ I₃ :=
  inst.partialObs + (1 - inst.mask) * kruskal prev.U prev.V prev.W
/-- Definitional expansion of `resolutionInterim`. -/
theorem resolutionInterim_def (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (prev : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    resolutionInterim inst prev =
      inst.partialObs + (1 - inst.mask) * kruskal prev.U prev.V prev.W := rfl

/-- When `inst.partialObs = inst.mask * X`, `resolutionInterim` coincides with `interimTensor`. -/
theorem resolutionInterim_eq_interimTensor {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    {X : Tensor3 I₁ I₂ I₃} (hObs : inst.partialObs = inst.mask * X)
    (prev : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    resolutionInterim inst prev = interimTensor inst.mask X prev.U prev.V prev.W := by
  rw [resolutionInterim_def, hObs, interimTensor_def]

/-- Subsampling `resolutionInterim inst prev` equals forming `resolutionInterim` on the subsampled
problem inputs and subsampled previous factors. -/
theorem subsampleTensor3_resolutionInterim (σ₁ : Fin I₁' → Fin I₁) (σ₂ : Fin I₂' → Fin I₂)
    (σ₃ : Fin I₃' → Fin I₃) (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (prev : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    subsampleTensor3 σ₁ σ₂ σ₃ (resolutionInterim inst prev) =
      subsampleTensor3 σ₁ σ₂ σ₃ inst.partialObs +
        (1 - subsampleTensor3 σ₁ σ₂ σ₃ inst.mask) *
          kruskal (subsampleFactor σ₁ prev.U) (subsampleFactor σ₂ prev.V)
            (subsampleFactor σ₃ prev.W) := by
  rw [resolutionInterim_def, subsampleTensor3_add, subsampleTensor3_mul, subsampleTensor3_sub,
    subsampleTensor3_one, subsampleTensor3_kruskal]

/-- Coupled decomposition surrogate loss at a single resolution level with previous iterate `prev`
and candidate iterate `cur`. -/
noncomputable def resolutionLoss (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (prev cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) : ℝ :=
  coupledLoss (resolutionInterim inst prev) inst.coarse1 inst.coarse2 inst.lam₁ inst.lam₂
    cur.U cur.V cur.W cur.Q₁ cur.Q₂
/-- Definitional expansion of `resolutionLoss`. -/
theorem resolutionLoss_def (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (prev cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    resolutionLoss inst prev cur =
      coupledLoss (resolutionInterim inst prev) inst.coarse1 inst.coarse2 inst.lam₁ inst.lam₂
        cur.U cur.V cur.W cur.Q₁ cur.Q₂ := rfl

/-- Nonnegativity of `resolutionLoss` under nonnegative regularization weights. -/
theorem resolutionLoss_nonneg {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    (h₁ : 0 ≤ inst.lam₁) (h₂ : 0 ≤ inst.lam₂)
    (prev cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    0 ≤ resolutionLoss inst prev cur := by
  rw [resolutionLoss_def, coupledLoss_def]
  exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg h₁ (sq_nonneg _)))
    (mul_nonneg h₂ (sq_nonneg _))

/-- Known-aggregation consistency constraint `Q₂ = P₂ * V` on coupled factors. -/
def IsKnownAggConsistent (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ)
    (F : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) : Prop := F.Q₂ = P₂ * F.V
/-- Definitional expansion of `IsKnownAggConsistent`. -/
theorem isKnownAggConsistent_def (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ)
    (F : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    IsKnownAggConsistent P₂ F ↔ F.Q₂ = P₂ * F.V := Iff.rfl
@[simp, grind =] theorem isKnownAggConsistent_iff {P₂ : Matrix (Fin J₂) (Fin I₂) ℝ}
    {F : CoupledFactors I₁ I₂ I₃ J₁ J₂ R} :
    IsKnownAggConsistent P₂ F ↔ F.Q₂ = P₂ * F.V := Iff.rfl

section PropagatedQ₂API
variable (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ)
  (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
  (Q₁ : Matrix (Fin J₁) (Fin R) ℝ)

/-- Assembles coupled factors `(U, V, W, Q₁, P₂ * V)` by propagating `V` through known `P₂`. -/
def withPropagatedQ₂ : CoupledFactors I₁ I₂ I₃ J₁ J₂ R := ⟨U, V, W, Q₁, P₂ * V⟩
/-- Definitional expansion of `withPropagatedQ₂`. -/
theorem withPropagatedQ₂_def :
    withPropagatedQ₂ P₂ U V W Q₁ = CoupledFactors.mk U V W Q₁ (P₂ * V) := rfl
@[simp, grind =] theorem withPropagatedQ₂_U : (withPropagatedQ₂ P₂ U V W Q₁).U = U := rfl
@[simp, grind =] theorem withPropagatedQ₂_V : (withPropagatedQ₂ P₂ U V W Q₁).V = V := rfl
@[simp, grind =] theorem withPropagatedQ₂_W : (withPropagatedQ₂ P₂ U V W Q₁).W = W := rfl
@[simp, grind =] theorem withPropagatedQ₂_Q₁ : (withPropagatedQ₂ P₂ U V W Q₁).Q₁ = Q₁ := rfl
@[simp, grind =] theorem withPropagatedQ₂_Q₂ : (withPropagatedQ₂ P₂ U V W Q₁).Q₂ = P₂ * V := rfl
/-- `withPropagatedQ₂` always satisfies `IsKnownAggConsistent`. -/
theorem isKnownAggConsistent_withPropagatedQ₂ :
    IsKnownAggConsistent P₂ (withPropagatedQ₂ P₂ U V W Q₁) := rfl
end PropagatedQ₂API

/-- Majorization of `originalProblemLoss` by `resolutionLoss` whenever `inst.mask` is binary,
`inst.partialObs = inst.mask * X`, `cur.Q₁ = P₁ * cur.U`, and `IsKnownAggConsistent` holds. -/
theorem originalProblemLoss_le_resolutionLoss {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    (hM : IsBinaryMask inst.mask) {X : Tensor3 I₁ I₂ I₃} (hObs : inst.partialObs = inst.mask * X)
    (prev : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) {cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R}
    {P₁ : Matrix (Fin J₁) (Fin I₁) ℝ} (hQ₁ : cur.Q₁ = P₁ * cur.U)
    (hQ₂ : IsKnownAggConsistent inst.knownP2 cur) :
    originalProblemLoss inst.mask X inst.coarse1 inst.coarse2 inst.knownP2
        inst.lam₁ inst.lam₂ cur.U cur.V cur.W P₁ ≤
      resolutionLoss inst prev cur := by
  rw [resolutionLoss_def, resolutionInterim_eq_interimTensor hObs, hQ₁,
    isKnownAggConsistent_iff.mp hQ₂]
  exact originalProblemLoss_le_coupledLoss hM X inst.coarse1 inst.coarse2 inst.knownP2
    inst.lam₁ inst.lam₂ prev.U prev.V prev.W cur.U cur.V cur.W P₁

/-- Exact tangency `resolutionLoss inst cur cur = originalProblemLoss ...` at `prev = cur`. -/
theorem resolutionLoss_self_eq_originalProblemLoss {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    {X : Tensor3 I₁ I₂ I₃} (hObs : inst.partialObs = inst.mask * X)
    {cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R} {P₁ : Matrix (Fin J₁) (Fin I₁) ℝ}
    (hQ₁ : cur.Q₁ = P₁ * cur.U) (hQ₂ : IsKnownAggConsistent inst.knownP2 cur) :
    resolutionLoss inst cur cur =
      originalProblemLoss inst.mask X inst.coarse1 inst.coarse2 inst.knownP2
        inst.lam₁ inst.lam₂ cur.U cur.V cur.W P₁ := by
  rw [resolutionLoss_def, resolutionInterim_eq_interimTensor hObs, hQ₁,
    isKnownAggConsistent_iff.mp hQ₂]
  exact coupledLoss_interimTensor_self inst.mask X inst.coarse1 inst.coarse2 inst.knownP2
    inst.lam₁ inst.lam₂ cur.U cur.V cur.W P₁

end SubsamplingAndResolutionAPI

/-! ### 2. Single continuous mode: stride-2 subsampling and neighborhood-smoothing interpolation -/

section ContinuousModeAPI
variable {I R : ℕ}

/-- Coarse mode dimension `⌈I / 2⌉ = (I + 1) / 2` produced by halving an aspect of size `I`. -/
def coarseHalfDim (I : ℕ) : ℕ := (I + 1) / 2
/-- Definitional expansion of `coarseHalfDim`. -/
theorem coarseHalfDim_def (I : ℕ) : coarseHalfDim I = (I + 1) / 2 := rfl
@[simp, grind =] theorem coarseHalfDim_zero : coarseHalfDim 0 = 0 := rfl
@[simp, grind =] theorem coarseHalfDim_one : coarseHalfDim 1 = 1 := rfl

/-- When `I` is even, `coarseHalfDim I = I / 2`. -/
theorem coarseHalfDim_of_even {I : ℕ} (h : Even I) : coarseHalfDim I = I / 2 := by
  rcases h with ⟨m, rfl⟩; rw [coarseHalfDim_def]; omega
/-- When `I` is odd, `coarseHalfDim I = I / 2 + 1`. -/
theorem coarseHalfDim_of_odd {I : ℕ} (h : Odd I) : coarseHalfDim I = I / 2 + 1 := by
  rcases h with ⟨m, rfl⟩; rw [coarseHalfDim_def]; omega
/-- Ceiling lower bound `I ≤ 2 * coarseHalfDim I`. -/
theorem le_two_mul_coarseHalfDim (I : ℕ) : I ≤ 2 * coarseHalfDim I := by
  rw [coarseHalfDim_def]; omega
/-- Ceiling upper bound `2 * coarseHalfDim I ≤ I + 1`. -/
theorem two_mul_coarseHalfDim_le_succ (I : ℕ) : 2 * coarseHalfDim I ≤ I + 1 := by
  rw [coarseHalfDim_def]; omega
/-- Monotonicity bound `coarseHalfDim I ≤ I`. -/
theorem coarseHalfDim_le (I : ℕ) : coarseHalfDim I ≤ I := by
  rw [coarseHalfDim_def]; omega
/-- Positivity preservation: `0 < coarseHalfDim I` whenever `0 < I`. -/
theorem coarseHalfDim_pos {I : ℕ} (hI : 0 < I) : 0 < coarseHalfDim I := by
  rw [coarseHalfDim_def]; omega
/-- Strict dimension reduction: `coarseHalfDim I < I` whenever `1 < I`. -/
theorem coarseHalfDim_lt {I : ℕ} (hI : 1 < I) : coarseHalfDim I < I := by
  rw [coarseHalfDim_def]; omega

private lemma two_mul_lt_of_lt_coarseHalfDim {I k : ℕ} (hk : k < coarseHalfDim I) : 2 * k < I := by
  rw [coarseHalfDim_def] at hk; omega
private lemma div_two_lt_coarseHalfDim {I : ℕ} (i : Fin I) : i.1 / 2 < coarseHalfDim I := by
  have hi := i.2; rw [coarseHalfDim_def]; omega
private lemma div_two_succ_lt_coarseHalfDim {I : ℕ} (i : Fin I) (hodd : ¬ i.1 % 2 = 0)
    (hint : i.1 + 1 < I) : i.1 / 2 + 1 < coarseHalfDim I := by
  rw [coarseHalfDim_def]; omega

/-- Stride-2 index embedding `k ↦ 2 * k` from `Fin (coarseHalfDim I)` into `Fin I` (selecting the
0-based even slabs `0, 2, 4, ...`, corresponding to 1-based `{1, 3, 5, ...}`). -/
def continuousSubsampleIdx (k : Fin (coarseHalfDim I)) : Fin I :=
  ⟨2 * k.1, by exact two_mul_lt_of_lt_coarseHalfDim k.2⟩
/-- Definitional expansion of `continuousSubsampleIdx`. -/
theorem continuousSubsampleIdx_def (k : Fin (coarseHalfDim I)) :
    continuousSubsampleIdx k = ⟨2 * k.1, by exact two_mul_lt_of_lt_coarseHalfDim k.2⟩ := rfl
@[simp, grind =] theorem val_continuousSubsampleIdx (k : Fin (coarseHalfDim I)) :
    (continuousSubsampleIdx k).1 = 2 * k.1 := rfl

/-- `continuousSubsampleIdx` is strictly monotone. -/
theorem strictMono_continuousSubsampleIdx : StrictMono (@continuousSubsampleIdx I) := by
  intro a b hab
  change 2 * a.1 < 2 * b.1
  have hab' : a.1 < b.1 := hab; omega

/-- `continuousSubsampleIdx` is injective. -/
theorem continuousSubsampleIdx_injective : Function.Injective (@continuousSubsampleIdx I) :=
  strictMono_continuousSubsampleIdx.injective

/-- The subset of 0-based even indices in `Fin I` has exact cardinality `coarseHalfDim I`. -/
theorem card_filter_even_fin (I : ℕ) :
    ((Finset.univ : Finset (Fin I)).filter fun i ↦ Even i.1).card = coarseHalfDim I := by
  have himg : ((Finset.univ : Finset (Fin I)).filter fun i ↦ Even i.1) =
      Finset.univ.image (@continuousSubsampleIdx I) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨⟨i.1 / 2, div_two_lt_coarseHalfDim i⟩, ?_⟩
      ext; dsimp; omega
    · rintro ⟨k, rfl⟩
      exact ⟨k.1, by simp [two_mul]⟩
  rw [himg, Finset.card_image_of_injective _ continuousSubsampleIdx_injective, Finset.card_fin]

/-- Continuous-mode factor subsampling selecting stride-2 rows `2 * k` of `W`. -/
def continuousSubsampleFactor (W : Matrix (Fin I) (Fin R) ℝ) :
    Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ :=
  subsampleFactor continuousSubsampleIdx W
/-- Definitional expansion of `continuousSubsampleFactor`. -/
theorem continuousSubsampleFactor_def (W : Matrix (Fin I) (Fin R) ℝ) :
    continuousSubsampleFactor W = subsampleFactor continuousSubsampleIdx W := rfl
@[simp, grind =] theorem continuousSubsampleFactor_apply (W : Matrix (Fin I) (Fin R) ℝ)
    (k : Fin (coarseHalfDim I)) (r : Fin R) :
    continuousSubsampleFactor W k r = W (continuousSubsampleIdx k) r := rfl

/-- Neighborhood-smoothing factor interpolation from `Fin (coarseHalfDim I)` to `Fin I`: copies
coarse row `j` onto even row `2 * j`, averages `j` and `j + 1` onto interior odd row `2 * j + 1`
when `2 * j + 2 < I`, and replicates the last coarse row onto row `I - 1` when `I` is even. -/
noncomputable def continuousInterpolate (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) :
    Matrix (Fin I) (Fin R) ℝ :=
  Matrix.of fun i r ↦
    if hpar : i.1 % 2 = 0 then
      W_low ⟨i.1 / 2, by exact div_two_lt_coarseHalfDim i⟩ r
    else if hint : i.1 + 1 < I then
      (W_low ⟨i.1 / 2, by exact div_two_lt_coarseHalfDim i⟩ r +
        W_low ⟨i.1 / 2 + 1, by exact div_two_succ_lt_coarseHalfDim i hpar hint⟩ r) / 2
    else
      W_low ⟨i.1 / 2, by exact div_two_lt_coarseHalfDim i⟩ r

/-- Definitional expansion of `continuousInterpolate`. -/
theorem continuousInterpolate_def (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) :
    continuousInterpolate W_low = Matrix.of fun i r ↦
      if hpar : i.1 % 2 = 0 then
        W_low ⟨i.1 / 2, by exact div_two_lt_coarseHalfDim i⟩ r
      else if hint : i.1 + 1 < I then
        (W_low ⟨i.1 / 2, by exact div_two_lt_coarseHalfDim i⟩ r +
          W_low ⟨i.1 / 2 + 1, by exact div_two_succ_lt_coarseHalfDim i hpar hint⟩ r) / 2
      else
        W_low ⟨i.1 / 2, by exact div_two_lt_coarseHalfDim i⟩ r := rfl

/-- Evaluation of `continuousInterpolate` on 0-based even rows `⟨2 * j, hj⟩`. -/
@[simp, grind =] theorem continuousInterpolate_even
    (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) (j : ℕ) (hj : 2 * j < I) (r : Fin R) :
    continuousInterpolate W_low ⟨2 * j, hj⟩ r =
      W_low ⟨j, by rw [coarseHalfDim_def]; omega⟩ r := by
  have hpar : (2 * j) % 2 = 0 := by omega
  simp only [continuousInterpolate_def, Matrix.of_apply, hpar, dite_true]
  have hfin : (⟨(2 * j) / 2, div_two_lt_coarseHalfDim ⟨2 * j, hj⟩⟩ : Fin (coarseHalfDim I)) =
      ⟨j, by rw [coarseHalfDim_def]; omega⟩ := by ext; dsimp; omega
  rw [hfin]

/-- Evaluation of `continuousInterpolate` on interior 0-based odd rows `⟨2 * j + 1, _⟩` with
`2 * j + 2 < I`. -/
@[simp, grind =] theorem continuousInterpolate_odd_interior
    (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) (j : ℕ) (hj : 2 * j + 2 < I) (r : Fin R) :
    continuousInterpolate W_low ⟨2 * j + 1, by omega⟩ r =
      (W_low ⟨j, by rw [coarseHalfDim_def]; omega⟩ r +
        W_low ⟨j + 1, by rw [coarseHalfDim_def]; omega⟩ r) / 2 := by
  have hpar : ¬ (2 * j + 1) % 2 = 0 := by omega
  have hint : (2 * j + 1) + 1 < I := by omega
  simp only [continuousInterpolate_def, Matrix.of_apply, hpar, dite_false, hint, dite_true]
  have h0 : (⟨(2 * j + 1) / 2, div_two_lt_coarseHalfDim ⟨2 * j + 1, by omega⟩⟩ :
      Fin (coarseHalfDim I)) = ⟨j, by rw [coarseHalfDim_def]; omega⟩ := by ext; dsimp; omega
  have h1 : (⟨(2 * j + 1) / 2 + 1,
      div_two_succ_lt_coarseHalfDim ⟨2 * j + 1, by omega⟩ hpar hint⟩ :
      Fin (coarseHalfDim I)) = ⟨j + 1, by rw [coarseHalfDim_def]; omega⟩ := by ext; dsimp; omega
  rw [h0, h1]

/-- Evaluation of `continuousInterpolate` on the final row `I - 1` when `I` is even and positive. -/
theorem continuousInterpolate_last_of_even
    (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) (hEven : Even I) (hPos : 0 < I)
    (r : Fin R) :
    continuousInterpolate W_low ⟨I - 1, Nat.sub_lt hPos Nat.one_pos⟩ r =
      W_low ⟨I / 2 - 1, by rcases hEven with ⟨m, rfl⟩; rw [coarseHalfDim_def]; omega⟩ r := by
  rcases hEven with ⟨m, rfl⟩
  have hpar : ¬ (m + m - 1) % 2 = 0 := by omega
  have hint : ¬ (m + m - 1) + 1 < m + m := by omega
  simp only [continuousInterpolate_def, Matrix.of_apply, hpar, dite_false, hint]
  have hfin : (⟨(m + m - 1) / 2,
      div_two_lt_coarseHalfDim ⟨m + m - 1, Nat.sub_lt hPos Nat.one_pos⟩⟩ :
      Fin (coarseHalfDim (m + m))) =
      ⟨(m + m) / 2 - 1, by rw [coarseHalfDim_def]; omega⟩ := by ext; dsimp; omega
  rw [hfin]

/-- Section identity: stride-2 subsampling after `continuousInterpolate` recovers `W_low` exactly.
-/
@[simp, grind =] theorem continuousSubsampleFactor_continuousInterpolate
    (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) :
    continuousSubsampleFactor (continuousInterpolate W_low) = W_low := by
  ext k r
  rw [continuousSubsampleFactor_apply, continuousSubsampleIdx_def, continuousInterpolate_even]

/-- Every interior odd slab of `continuousInterpolate W_low` equals the arithmetic mean of its two
neighboring selected ("dark") even slabs. -/
theorem continuousInterpolate_odd_eq_avg_neighbors
    (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) (j : ℕ) (hj : 2 * j + 2 < I) (r : Fin R) :
    continuousInterpolate W_low ⟨2 * j + 1, by omega⟩ r =
      (continuousInterpolate W_low ⟨2 * j, by omega⟩ r +
        continuousInterpolate W_low ⟨2 * j + 2, hj⟩ r) / 2 := by
  have h2 : (⟨2 * j + 2, hj⟩ : Fin I) = ⟨2 * (j + 1), by omega⟩ := by ext; dsimp; omega
  rw [continuousInterpolate_odd_interior W_low j hj r,
    continuousInterpolate_even W_low j (by omega) r, h2,
    continuousInterpolate_even W_low (j + 1) (by omega) r]

@[simp, grind =] theorem continuousInterpolate_zero :
    continuousInterpolate (0 : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) = 0 := by
  ext i r; simp only [continuousInterpolate_def, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> norm_num
/-- Additivity of `continuousInterpolate`. -/
theorem continuousInterpolate_add (A B : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) :
    continuousInterpolate (A + B) = continuousInterpolate A + continuousInterpolate B := by
  ext i r; simp only [continuousInterpolate_def, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring
/-- Scalar linearity of `continuousInterpolate`. -/
theorem continuousInterpolate_smul (c : ℝ) (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) :
    continuousInterpolate (c • W_low) = c • continuousInterpolate W_low := by
  ext i r; simp only [continuousInterpolate_def, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `continuousInterpolate` packaged as an `ℝ`-linear map between factor matrix spaces. -/
noncomputable def continuousInterpolateLinearMap (I R : ℕ) :
    Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ →ₗ[ℝ] Matrix (Fin I) (Fin R) ℝ where
  toFun := continuousInterpolate
  map_add' := continuousInterpolate_add
  map_smul' := continuousInterpolate_smul
/-- Definitional expansion of `continuousInterpolateLinearMap`. -/
theorem continuousInterpolateLinearMap_def (I R : ℕ) :
    continuousInterpolateLinearMap I R =
      { toFun := continuousInterpolate, map_add' := continuousInterpolate_add,
        map_smul' := continuousInterpolate_smul } := rfl
@[simp, grind =] theorem continuousInterpolateLinearMap_apply
    (W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ) :
    continuousInterpolateLinearMap I R W_low = continuousInterpolate W_low := rfl

/-- Constant-column reproduction: `continuousInterpolate` reproduces row-constant factor matrices
exactly for every mode size `I` (both odd and even). -/
theorem continuousInterpolate_const_rows (c : Fin R → ℝ) :
    continuousInterpolate (Matrix.of fun (_ : Fin (coarseHalfDim I)) r ↦ c r) =
      Matrix.of fun (_ : Fin I) r ↦ c r := by
  ext i r; simp only [continuousInterpolate_def, Matrix.of_apply]; split_ifs <;> ring

/-- Interior affine reproduction: if `W_low k r = a r + (2 * k.1) * b r`, then
`continuousInterpolate W_low i r = a r + i.1 * b r` on every row `i` with
`i.1 + 1 < 2 * coarseHalfDim I` (all rows when `I` is odd, and all non-final rows when `I` is even).
-/
theorem continuousInterpolate_affine_of_lt {W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ}
    {a b : Fin R → ℝ} (hAff : ∀ k r, W_low k r = a r + (2 * (k.1 : ℝ)) * b r)
    (i : Fin I) (hi : i.1 + 1 < 2 * coarseHalfDim I) (r : Fin R) :
    continuousInterpolate W_low i r = a r + (i.1 : ℝ) * b r := by
  by_cases hpar : i.1 % 2 = 0
  · have hij : i = ⟨2 * (i.1 / 2), by have := i.2; omega⟩ := by ext; dsimp; omega
    rw [hij, continuousInterpolate_even, hAff]; dsimp; push_cast; ring
  · have hint : 2 * (i.1 / 2) + 2 < I := by have := two_mul_coarseHalfDim_le_succ I; omega
    have hij : i = ⟨2 * (i.1 / 2) + 1, by omega⟩ := by ext; dsimp; omega
    rw [hij, continuousInterpolate_odd_interior W_low (i.1 / 2) hint r, hAff, hAff]
    dsimp; push_cast; ring

/-- Full-domain affine reproduction when `I` is odd: every row of `Fin I` satisfies exact affine
reproduction under `continuousInterpolate`. -/
theorem continuousInterpolate_affine_of_odd (hOdd : Odd I)
    {W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ} {a b : Fin R → ℝ}
    (hAff : ∀ k r, W_low k r = a r + (2 * (k.1 : ℝ)) * b r) (i : Fin I) (r : Fin R) :
    continuousInterpolate W_low i r = a r + (i.1 : ℝ) * b r := by
  apply continuousInterpolate_affine_of_lt hAff i _ r
  rcases hOdd with ⟨m, rfl⟩; have hi := i.2; rw [coarseHalfDim_def]; omega

/-- Entrywise `ℓ∞` bound preservation under `continuousInterpolate`. -/
theorem abs_continuousInterpolate_le {W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ} {B : ℝ}
    (hB : ∀ k r, |W_low k r| ≤ B) (i : Fin I) (r : Fin R) :
    |continuousInterpolate W_low i r| ≤ B := by
  simp only [continuousInterpolate_def, Matrix.of_apply]
  split_ifs with hpar hint
  · exact hB _ r
  · have hsum : |W_low ⟨i.1 / 2, div_two_lt_coarseHalfDim i⟩ r +
        W_low ⟨i.1 / 2 + 1, div_two_succ_lt_coarseHalfDim i hpar hint⟩ r| ≤ B + B :=
      le_trans (abs_add_le _ _) (add_le_add (hB _ r) (hB _ r))
    rw [abs_div, Nat.abs_ofNat]; linarith
  · exact hB _ r

/-- Closed-interval `[a, b]` preservation under `continuousInterpolate`. -/
theorem continuousInterpolate_mem_Icc {W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ} {a b : ℝ}
    (hIcc : ∀ k r, W_low k r ∈ Set.Icc a b) (i : Fin I) (r : Fin R) :
    continuousInterpolate W_low i r ∈ Set.Icc a b := by
  simp only [continuousInterpolate_def, Matrix.of_apply]
  split_ifs with hpar hint
  · exact hIcc _ r
  · obtain ⟨ha₀, hb₀⟩ := hIcc ⟨i.1 / 2, div_two_lt_coarseHalfDim i⟩ r
    obtain ⟨ha₁, hb₁⟩ := hIcc ⟨i.1 / 2 + 1, div_two_succ_lt_coarseHalfDim i hpar hint⟩ r
    exact ⟨by linarith, by linarith⟩
  · exact hIcc _ r

end ContinuousModeAPI

/-! ### 3. Single categorical mode: slab non-zero density selection and copy/fill interpolation -/

section CategoricalModeAPI
variable {I₁ I₂ I₃ I I_low I_high R : ℕ}

/-- Total number of non-zero entries in a three-mode tensor `T : Tensor3 I₁ I₂ I₃`. -/
noncomputable def tensorNnz (T : Tensor3 I₁ I₂ I₃) : ℕ :=
  ((Finset.univ : Finset (Fin I₁ × Fin I₂ × Fin I₃)).filter
    fun p ↦ eval3 T p.1 p.2.1 p.2.2 ≠ 0).card
/-- Number of non-zero entries in the `i₁`-th mode-1 slab of `T`. -/
noncomputable def slabNnzCount1 (T : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) : ℕ :=
  ((Finset.univ : Finset (Fin I₂ × Fin I₃)).filter fun p ↦ eval3 T i₁ p.1 p.2 ≠ 0).card
/-- Number of non-zero entries in the `i₂`-th mode-2 slab of `T`. -/
noncomputable def slabNnzCount2 (T : Tensor3 I₁ I₂ I₃) (i₂ : Fin I₂) : ℕ :=
  ((Finset.univ : Finset (Fin I₁ × Fin I₃)).filter fun p ↦ eval3 T p.1 i₂ p.2 ≠ 0).card
/-- Number of non-zero entries in the `i₃`-th mode-3 slab of `T`. -/
noncomputable def slabNnzCount3 (T : Tensor3 I₁ I₂ I₃) (i₃ : Fin I₃) : ℕ :=
  ((Finset.univ : Finset (Fin I₁ × Fin I₂)).filter fun p ↦ eval3 T p.1 p.2 i₃ ≠ 0).card

/-- Definitional expansion of `tensorNnz`. -/
theorem tensorNnz_def (T : Tensor3 I₁ I₂ I₃) :
    tensorNnz T = ((Finset.univ : Finset (Fin I₁ × Fin I₂ × Fin I₃)).filter
      fun p ↦ eval3 T p.1 p.2.1 p.2.2 ≠ 0).card := rfl
/-- Definitional expansion of `slabNnzCount1`. -/
theorem slabNnzCount1_def (T : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) :
    slabNnzCount1 T i₁ =
      ((Finset.univ : Finset (Fin I₂ × Fin I₃)).filter fun p ↦ eval3 T i₁ p.1 p.2 ≠ 0).card := rfl
/-- Definitional expansion of `slabNnzCount2`. -/
theorem slabNnzCount2_def (T : Tensor3 I₁ I₂ I₃) (i₂ : Fin I₂) :
    slabNnzCount2 T i₂ =
      ((Finset.univ : Finset (Fin I₁ × Fin I₃)).filter fun p ↦ eval3 T p.1 i₂ p.2 ≠ 0).card := rfl
/-- Definitional expansion of `slabNnzCount3`. -/
theorem slabNnzCount3_def (T : Tensor3 I₁ I₂ I₃) (i₃ : Fin I₃) :
    slabNnzCount3 T i₃ =
      ((Finset.univ : Finset (Fin I₁ × Fin I₂)).filter fun p ↦ eval3 T p.1 p.2 i₃ ≠ 0).card := rfl

private lemma tensorNnz_eq_triple_sum (T : Tensor3 I₁ I₂ I₃) :
    tensorNnz T = ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃,
      if eval3 T i₁ i₂ i₃ ≠ 0 then 1 else 0 := by
  rw [tensorNnz_def, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Fintype.sum_prod_type _

@[simp, grind =] theorem tensorNnz_zero : tensorNnz (0 : Tensor3 I₁ I₂ I₃) = 0 := by
  rw [tensorNnz_eq_triple_sum]; simp

/-- `tensorNnz T = 0` if and only if `T = 0`. -/
@[simp, grind =] theorem tensorNnz_eq_zero_iff {T : Tensor3 I₁ I₂ I₃} :
    tensorNnz T = 0 ↔ T = 0 := by
  rw [tensorNnz_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; apply tensor3_ext; intro i₁ i₂ i₃
    have hp := h (Finset.mem_univ (i₁, i₂, i₃))
    push Not at hp; exact hp
  · rintro rfl ⟨i₁, i₂, i₃⟩ _; simp

/-- Upper bound `tensorNnz T ≤ I₁ * I₂ * I₃`. -/
theorem tensorNnz_le_mul (T : Tensor3 I₁ I₂ I₃) : tensorNnz T ≤ I₁ * I₂ * I₃ := by
  calc tensorNnz T
      ≤ (Finset.univ : Finset (Fin I₁ × Fin I₂ × Fin I₃)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = I₁ * I₂ * I₃ := by simp [Nat.mul_assoc]

/-- Summing mode-1 slab non-zero counts over `Fin I₁` partitions `tensorNnz T`. -/
theorem sum_slabNnzCount1_eq_tensorNnz (T : Tensor3 I₁ I₂ I₃) :
    ∑ i₁ : Fin I₁, slabNnzCount1 T i₁ = tensorNnz T := by
  rw [tensorNnz_eq_triple_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [slabNnzCount1_def, Finset.card_filter, Fintype.sum_prod_type]

/-- Summing mode-2 slab non-zero counts over `Fin I₂` partitions `tensorNnz T`. -/
theorem sum_slabNnzCount2_eq_tensorNnz (T : Tensor3 I₁ I₂ I₃) :
    ∑ i₂ : Fin I₂, slabNnzCount2 T i₂ = tensorNnz T := by
  rw [tensorNnz_eq_triple_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [slabNnzCount2_def, Finset.card_filter, Fintype.sum_prod_type]

/-- Summing mode-3 slab non-zero counts over `Fin I₃` partitions `tensorNnz T`. -/
theorem sum_slabNnzCount3_eq_tensorNnz (T : Tensor3 I₁ I₂ I₃) :
    ∑ i₃ : Fin I₃, slabNnzCount3 T i₃ = tensorNnz T := by
  rw [tensorNnz_eq_triple_sum]
  calc ∑ i₃ : Fin I₃, slabNnzCount3 T i₃
      = ∑ i₃ : Fin I₃, ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂,
          if eval3 T i₁ i₂ i₃ ≠ 0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
        rw [slabNnzCount3_def, Finset.card_filter, Fintype.sum_prod_type]
    _ = ∑ i₁ : Fin I₁, ∑ i₃ : Fin I₃, ∑ i₂ : Fin I₂,
          if eval3 T i₁ i₂ i₃ ≠ 0 then 1 else 0 := Finset.sum_comm
    _ = ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃,
          if eval3 T i₁ i₂ i₃ ≠ 0 then 1 else 0 :=
        Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm

/-- A subset `S ⊆ Fin I` is a dense-half selection for count vector `cnt : Fin I → ℕ` if
`|S| = coarseHalfDim I` and every selected index dominates every unselected index (`cnt j ≤ cnt i`).
-/
def IsDenseHalfSelection (cnt : Fin I → ℕ) (S : Finset (Fin I)) : Prop :=
  S.card = coarseHalfDim I ∧ ∀ i ∈ S, ∀ j ∉ S, cnt j ≤ cnt i
/-- Definitional expansion of `IsDenseHalfSelection`. -/
theorem isDenseHalfSelection_def (cnt : Fin I → ℕ) (S : Finset (Fin I)) :
    IsDenseHalfSelection cnt S ↔
      S.card = coarseHalfDim I ∧ ∀ i ∈ S, ∀ j ∉ S, cnt j ≤ cnt i := Iff.rfl
@[simp, grind =] theorem isDenseHalfSelection_iff {cnt : Fin I → ℕ} {S : Finset (Fin I)} :
    IsDenseHalfSelection cnt S ↔
      S.card = coarseHalfDim I ∧ ∀ i ∈ S, ∀ j ∉ S, cnt j ≤ cnt i := Iff.rfl

/-- Strict rank of `i : Fin I` in non-increasing `cnt` order (breaking ties by smaller index),
equal to the number of indices `j` with `cnt i < cnt j` or `cnt i = cnt j ∧ j < i`. -/
def slabDensityRank (cnt : Fin I → ℕ) (i : Fin I) : ℕ :=
  ((Finset.univ : Finset (Fin I)).filter
    fun j ↦ cnt i < cnt j ∨ (cnt i = cnt j ∧ j.1 < i.1)).card
/-- Definitional expansion of `slabDensityRank`. -/
theorem slabDensityRank_def (cnt : Fin I → ℕ) (i : Fin I) :
    slabDensityRank cnt i = ((Finset.univ : Finset (Fin I)).filter
      fun j ↦ cnt i < cnt j ∨ (cnt i = cnt j ∧ j.1 < i.1)).card := rfl

/-- Every index `i : Fin I` has `slabDensityRank cnt i < I`. -/
theorem slabDensityRank_lt (cnt : Fin I → ℕ) (i : Fin I) : slabDensityRank cnt i < I := by
  have hsub : ((Finset.univ : Finset (Fin I)).filter
      fun j ↦ cnt i < cnt j ∨ (cnt i = cnt j ∧ j.1 < i.1)) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨i, Finset.mem_univ i, by simp⟩
  simpa [slabDensityRank_def] using Finset.card_lt_card hsub

private lemma slabDensityRank_lt_of_beats (cnt : Fin I → ℕ) {i j : Fin I}
    (h : cnt j < cnt i ∨ (cnt j = cnt i ∧ i.1 < j.1)) :
    slabDensityRank cnt i < slabDensityRank cnt j := by
  rw [slabDensityRank_def, slabDensityRank_def]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega

/-- `slabDensityRank cnt` is injective on `Fin I`. -/
theorem slabDensityRank_injective (cnt : Fin I → ℕ) :
    Function.Injective (slabDensityRank cnt) := by
  intro i j hij
  by_contra hne
  have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
  have htri : (cnt j < cnt i ∨ (cnt j = cnt i ∧ i.1 < j.1)) ∨
      (cnt i < cnt j ∨ (cnt i = cnt j ∧ j.1 < i.1)) := by omega
  rcases htri with h | h
  · exact absurd hij (ne_of_lt (slabDensityRank_lt_of_beats cnt h))
  · exact absurd hij (ne_of_gt (slabDensityRank_lt_of_beats cnt h))

/-- Canonical dense-half subset selecting the `coarseHalfDim I` indices of largest count (with
ties broken deterministically toward smaller indices). -/
def denseHalfFinset (cnt : Fin I → ℕ) : Finset (Fin I) :=
  (Finset.univ : Finset (Fin I)).filter fun i ↦ slabDensityRank cnt i < coarseHalfDim I
/-- Definitional expansion of `denseHalfFinset`. -/
theorem denseHalfFinset_def (cnt : Fin I → ℕ) :
    denseHalfFinset cnt =
      (Finset.univ : Finset (Fin I)).filter fun i ↦ slabDensityRank cnt i < coarseHalfDim I := rfl

/-- `denseHalfFinset cnt` has exact cardinality `coarseHalfDim I`. -/
@[simp, grind =] theorem card_denseHalfFinset (cnt : Fin I → ℕ) :
    (denseHalfFinset cnt).card = coarseHalfDim I := by
  let rankFin : Fin I → Fin I := fun i ↦ ⟨slabDensityRank cnt i, slabDensityRank_lt cnt i⟩
  have hinj : Function.Injective rankFin := fun i j h ↦
    slabDensityRank_injective cnt (congr_arg Fin.val h)
  have hbij : Function.Bijective rankFin :=
    (Fintype.bijective_iff_injective_and_card rankFin).mpr ⟨hinj, rfl⟩
  let emb : Fin I ↪ Fin I := ⟨rankFin, hinj⟩
  let lowEmb : Fin (coarseHalfDim I) ↪ Fin I :=
    ⟨Fin.castLE (coarseHalfDim_le I), Fin.castLE_injective (coarseHalfDim_le I)⟩
  have hmap : (denseHalfFinset cnt).map emb = Finset.univ.map lowEmb := by
    ext r
    simp only [Finset.mem_map, Finset.mem_univ, true_and, denseHalfFinset_def, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨slabDensityRank cnt i, hi⟩, by ext; rfl⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨i, hi⟩ := hbij.2 (lowEmb k)
      have hval : slabDensityRank cnt i = k.1 := congr_arg Fin.val hi
      exact ⟨i, hval ▸ k.2, hi⟩
  simpa using congr_arg Finset.card hmap

/-- `denseHalfFinset cnt` is a valid dense-half selection for every count vector `cnt`. -/
theorem isDenseHalfSelection_denseHalfFinset (cnt : Fin I → ℕ) :
    IsDenseHalfSelection cnt (denseHalfFinset cnt) := by
  refine ⟨card_denseHalfFinset cnt, fun i hi j hj ↦ ?_⟩
  simp only [denseHalfFinset_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hlt : slabDensityRank cnt i < slabDensityRank cnt j := by omega
  by_contra hgt
  have hbeats : cnt i < cnt j := by omega
  exact absurd (slabDensityRank_lt_of_beats cnt (Or.inl hbeats)) (by omega)

/-- Canonical order-preserving embedding `Fin (coarseHalfDim I) ↪o Fin I` enumerating
`denseHalfFinset cnt` in strictly increasing index order. -/
def denseHalfOrderEmb (cnt : Fin I → ℕ) : Fin (coarseHalfDim I) ↪o Fin I :=
  (denseHalfFinset cnt).orderEmbOfFin (card_denseHalfFinset cnt)
/-- Definitional expansion of `denseHalfOrderEmb`. -/
theorem denseHalfOrderEmb_def (cnt : Fin I → ℕ) :
    denseHalfOrderEmb cnt = (denseHalfFinset cnt).orderEmbOfFin (card_denseHalfFinset cnt) := rfl

/-- Every index in the image of `denseHalfOrderEmb cnt` belongs to `denseHalfFinset cnt`. -/
theorem denseHalfOrderEmb_mem (cnt : Fin I → ℕ) (k : Fin (coarseHalfDim I)) :
    denseHalfOrderEmb cnt k ∈ denseHalfFinset cnt :=
  Finset.orderEmbOfFin_mem (denseHalfFinset cnt) (card_denseHalfFinset cnt) k

/-- The Finset image of `denseHalfOrderEmb cnt` equals `denseHalfFinset cnt`. -/
@[simp, grind =] theorem map_denseHalfOrderEmb (cnt : Fin I → ℕ) :
    Finset.univ.map (denseHalfOrderEmb cnt).toEmbedding = denseHalfFinset cnt := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
    denseHalfOrderEmb_def]
  constructor
  · rintro ⟨k, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ k
  · intro hi
    have hset : Set.range ((denseHalfFinset cnt).orderEmbOfFin (card_denseHalfFinset cnt)) =
        (denseHalfFinset cnt : Set (Fin I)) :=
      Finset.range_orderEmbOfFin (denseHalfFinset cnt) (card_denseHalfFinset cnt)
    exact Set.mem_range.mp (hset.symm ▸ hi)

/-- Dominant-volume complement inequality: for any dense-half selection `S`, the sum of counts over
unselected indices `Sᶜ` does not exceed the sum of counts over selected indices `S`. -/
theorem sum_compl_le_sum_of_isDenseHalfSelection {cnt : Fin I → ℕ} {S : Finset (Fin I)}
    (hS : IsDenseHalfSelection cnt S) :
    ∑ j ∈ Sᶜ, cnt j ≤ ∑ i ∈ S, cnt i := by
  rcases Sᶜ.eq_empty_or_nonempty with hEmpty | hNe
  · simp [hEmpty]
  · have hCardLe : Sᶜ.card ≤ S.card := by
      have htot : S.card + Sᶜ.card = I := by simp
      have hceil := le_two_mul_coarseHalfDim I
      have hScard := hS.1
      omega
    have hSNe : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hNe) hCardLe)
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S cnt hSNe
    calc ∑ j ∈ Sᶜ, cnt j
        ≤ ∑ _j ∈ Sᶜ, cnt i₀ := by
          refine Finset.sum_le_sum fun j hj ↦ hS.2 i₀ hi₀ j ?_
          simpa using hj
      _ = Sᶜ.card * cnt i₀ := by simp
      _ ≤ S.card * cnt i₀ := Nat.mul_le_mul_right (cnt i₀) hCardLe
      _ = ∑ _i ∈ S, cnt i₀ := by simp
      _ ≤ ∑ i ∈ S, cnt i := Finset.sum_le_sum fun i hi ↦ hmin i hi

/-- Dominant-volume total bound: any dense-half selection `S` captures at least half of the total
count sum across `Fin I`. -/
theorem sum_univ_le_two_mul_sum_of_isDenseHalfSelection {cnt : Fin I → ℕ} {S : Finset (Fin I)}
    (hS : IsDenseHalfSelection cnt S) :
    ∑ i : Fin I, cnt i ≤ 2 * ∑ i ∈ S, cnt i := by
  have hpart := Finset.sum_add_sum_compl S cnt
  have hcompl := sum_compl_le_sum_of_isDenseHalfSelection hS
  omega

/-- The canonical mode-1 dense-half slab selection accounts for at least half of `tensorNnz T`. -/
theorem tensorNnz_le_two_mul_sum_denseHalf_mode1 (T : Tensor3 I₁ I₂ I₃) :
    tensorNnz T ≤ 2 * ∑ i₁ ∈ denseHalfFinset (slabNnzCount1 T), slabNnzCount1 T i₁ := by
  rw [← sum_slabNnzCount1_eq_tensorNnz]
  exact sum_univ_le_two_mul_sum_of_isDenseHalfSelection
    (isDenseHalfSelection_denseHalfFinset (slabNnzCount1 T))

/-- The canonical mode-2 dense-half slab selection accounts for at least half of `tensorNnz T`. -/
theorem tensorNnz_le_two_mul_sum_denseHalf_mode2 (T : Tensor3 I₁ I₂ I₃) :
    tensorNnz T ≤ 2 * ∑ i₂ ∈ denseHalfFinset (slabNnzCount2 T), slabNnzCount2 T i₂ := by
  rw [← sum_slabNnzCount2_eq_tensorNnz]
  exact sum_univ_le_two_mul_sum_of_isDenseHalfSelection
    (isDenseHalfSelection_denseHalfFinset (slabNnzCount2 T))

/-- The canonical mode-3 dense-half slab selection accounts for at least half of `tensorNnz T`. -/
theorem tensorNnz_le_two_mul_sum_denseHalf_mode3 (T : Tensor3 I₁ I₂ I₃) :
    tensorNnz T ≤ 2 * ∑ i₃ ∈ denseHalfFinset (slabNnzCount3 T), slabNnzCount3 T i₃ := by
  rw [← sum_slabNnzCount3_eq_tensorNnz]
  exact sum_univ_le_two_mul_sum_of_isDenseHalfSelection
    (isDenseHalfSelection_denseHalfFinset (slabNnzCount3 T))

section CategoricalInterpolateAPI
variable (σ : Fin I_low ↪ Fin I_high) (V_low : Matrix (Fin I_low) (Fin R) ℝ)
  (fill : Matrix (Fin I_high) (Fin R) ℝ)

/-- Categorical-mode copy/fill factor interpolation: copies row `k` of `V_low` onto selected fine
row `σ k`, and fills unselected fine rows from `fill` (e.g. entries drawn from `[-1, 1]`). -/
noncomputable def categoricalInterpolate : Matrix (Fin I_high) (Fin R) ℝ :=
  Matrix.of fun i r ↦ if h : ∃ k : Fin I_low, σ k = i then V_low h.choose r else fill i r
/-- Definitional expansion of `categoricalInterpolate`. -/
theorem categoricalInterpolate_def :
    categoricalInterpolate σ V_low fill = Matrix.of fun i r ↦
      if h : ∃ k : Fin I_low, σ k = i then V_low h.choose r else fill i r := rfl
/-- On any selected row `σ k`, `categoricalInterpolate` copies row `k` of `V_low`. -/
@[simp, grind =] theorem categoricalInterpolate_apply_map (k : Fin I_low) (r : Fin R) :
    categoricalInterpolate σ V_low fill (σ k) r = V_low k r := by
  have hex : ∃ k' : Fin I_low, σ k' = σ k := ⟨k, rfl⟩
  simp only [categoricalInterpolate_def, Matrix.of_apply, hex, dite_true]
  rw [σ.injective hex.choose_spec]
/-- On any unselected row `i ∉ Finset.univ.map σ`, `categoricalInterpolate` evaluates to `fill i r`.
-/
theorem categoricalInterpolate_apply_of_notMem {i : Fin I_high} (hi : i ∉ Finset.univ.map σ)
    (r : Fin R) : categoricalInterpolate σ V_low fill i r = fill i r := by
  have hno : ¬ ∃ k : Fin I_low, σ k = i := fun ⟨k, hk⟩ ↦
    hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
  simp [categoricalInterpolate_def, hno]
/-- Section identity: subsampling `categoricalInterpolate σ V_low fill` along `σ` recovers `V_low`
independently of `fill`. -/
@[simp, grind =] theorem subsampleFactor_categoricalInterpolate :
    subsampleFactor σ (categoricalInterpolate σ V_low fill) = V_low := by ext k r; simp
end CategoricalInterpolateAPI

/-- Closed-interval `[a, b]` preservation under `categoricalInterpolate`. -/
theorem categoricalInterpolate_mem_Icc (σ : Fin I_low ↪ Fin I_high)
    {V_low : Matrix (Fin I_low) (Fin R) ℝ} {fill : Matrix (Fin I_high) (Fin R) ℝ} {a b : ℝ}
    (hV : ∀ k r, V_low k r ∈ Set.Icc a b) (hFill : ∀ i r, fill i r ∈ Set.Icc a b)
    (i : Fin I_high) (r : Fin R) :
    categoricalInterpolate σ V_low fill i r ∈ Set.Icc a b := by
  simp only [categoricalInterpolate_def, Matrix.of_apply]
  split_ifs with h; · exact hV h.choose r
  · exact hFill i r

/-- Entrywise `[-1, 1]` unit-box bound predicate on a factor matrix. -/
def IsUnitBoxBounded (A : Matrix (Fin I) (Fin R) ℝ) : Prop := ∀ i r, A i r ∈ Set.Icc (-1 : ℝ) 1
/-- Definitional expansion of `IsUnitBoxBounded`. -/
theorem isUnitBoxBounded_def (A : Matrix (Fin I) (Fin R) ℝ) :
    IsUnitBoxBounded A ↔ ∀ i r, A i r ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl
@[simp, grind =] theorem isUnitBoxBounded_iff {A : Matrix (Fin I) (Fin R) ℝ} :
    IsUnitBoxBounded A ↔ ∀ i r, A i r ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl
/-- Row subsampling preserves `IsUnitBoxBounded`. -/
theorem IsUnitBoxBounded.subsampleFactor {A : Matrix (Fin I) (Fin R) ℝ}
    (hA : IsUnitBoxBounded A) (σ : Fin I_low → Fin I) :
    IsUnitBoxBounded (_root_.Papers.arxiv_2106_07135.subsampleFactor σ A) := fun k r ↦ hA (σ k) r
/-- Continuous neighborhood-smoothing interpolation preserves `IsUnitBoxBounded`. -/
theorem IsUnitBoxBounded.continuousInterpolate {W_low : Matrix (Fin (coarseHalfDim I)) (Fin R) ℝ}
    (hW : IsUnitBoxBounded W_low) :
    IsUnitBoxBounded (_root_.Papers.arxiv_2106_07135.continuousInterpolate W_low) :=
  continuousInterpolate_mem_Icc hW
/-- Categorical copy/fill interpolation preserves `IsUnitBoxBounded` whenever both `V_low` and
`fill` have entries in `[-1, 1]`. -/
theorem IsUnitBoxBounded.categoricalInterpolate (σ : Fin I_low ↪ Fin I_high)
    {V_low : Matrix (Fin I_low) (Fin R) ℝ} {fill : Matrix (Fin I_high) (Fin R) ℝ}
    (hV : IsUnitBoxBounded V_low) (hFill : IsUnitBoxBounded fill) :
    IsUnitBoxBounded (_root_.Papers.arxiv_2106_07135.categoricalInterpolate σ V_low fill) :=
  categoricalInterpolate_mem_Icc σ hV hFill

end CategoricalModeAPI

/-! ### 4. Aggregated modes and recursive multiresolution transition -/

section MultiresolutionHierarchyAPI
variable {I₁ I₂ I₃ J₁ J₂ R : ℕ}

section SubsampleInstanceAPI
variable (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)

/-- Canonical dense-half embedding for the fine mode-1 categorical aspect (derived from `coarse2`).
-/
noncomputable def mode1AspectEmb : Fin (coarseHalfDim I₁) ↪ Fin I₁ :=
  (denseHalfOrderEmb (slabNnzCount1 inst.coarse2)).toEmbedding
/-- Canonical dense-half embedding for the fine mode-2 categorical aspect (derived from `coarse1`).
-/
noncomputable def mode2AspectEmb : Fin (coarseHalfDim I₂) ↪ Fin I₂ :=
  (denseHalfOrderEmb (slabNnzCount2 inst.coarse1)).toEmbedding
/-- Canonical dense-half embedding for the coarse mode-1 categorical aspect (derived from
`coarse1`). -/
noncomputable def coarse1AspectEmb : Fin (coarseHalfDim J₁) ↪ Fin J₁ :=
  (denseHalfOrderEmb (slabNnzCount1 inst.coarse1)).toEmbedding
/-- Canonical dense-half embedding for the coarse mode-2 categorical aspect (derived from
`coarse2`). -/
noncomputable def coarse2AspectEmb : Fin (coarseHalfDim J₂) ↪ Fin J₂ :=
  (denseHalfOrderEmb (slabNnzCount2 inst.coarse2)).toEmbedding

/-- Definitional expansion of `mode1AspectEmb`. -/
theorem mode1AspectEmb_def :
    mode1AspectEmb inst = (denseHalfOrderEmb (slabNnzCount1 inst.coarse2)).toEmbedding := rfl
/-- Definitional expansion of `mode2AspectEmb`. -/
theorem mode2AspectEmb_def :
    mode2AspectEmb inst = (denseHalfOrderEmb (slabNnzCount2 inst.coarse1)).toEmbedding := rfl
/-- Definitional expansion of `coarse1AspectEmb`. -/
theorem coarse1AspectEmb_def :
    coarse1AspectEmb inst = (denseHalfOrderEmb (slabNnzCount1 inst.coarse1)).toEmbedding := rfl
/-- Definitional expansion of `coarse2AspectEmb`. -/
theorem coarse2AspectEmb_def :
    coarse2AspectEmb inst = (denseHalfOrderEmb (slabNnzCount2 inst.coarse2)).toEmbedding := rfl

/-- Simultaneous aspect-consistent coarsening of a `ResolutionInstance` from
`(I₁, I₂, I₃, J₁, J₂)` to `(coarseHalfDim I₁, coarseHalfDim I₂, coarseHalfDim I₃,
coarseHalfDim J₁, coarseHalfDim J₂)`, applying categorical dense-half subsampling on modes `1`
and `2`, stride-2 subsampling on continuous mode `3`, and 2D subsampling on `knownP2`. -/
noncomputable def subsampleResolutionInstance :
    ResolutionInstance (coarseHalfDim I₁) (coarseHalfDim I₂) (coarseHalfDim I₃)
      (coarseHalfDim J₁) (coarseHalfDim J₂) where
  mask := subsampleTensor3 (mode1AspectEmb inst) (mode2AspectEmb inst)
    continuousSubsampleIdx inst.mask
  partialObs := subsampleTensor3 (mode1AspectEmb inst) (mode2AspectEmb inst)
    continuousSubsampleIdx inst.partialObs
  coarse1 := subsampleTensor3 (coarse1AspectEmb inst) (mode2AspectEmb inst)
    continuousSubsampleIdx inst.coarse1
  coarse2 := subsampleTensor3 (mode1AspectEmb inst) (coarse2AspectEmb inst)
    continuousSubsampleIdx inst.coarse2
  knownP2 := subsampleAggMatrix (coarse2AspectEmb inst) (mode2AspectEmb inst) inst.knownP2
  lam₁ := inst.lam₁
  lam₂ := inst.lam₂

/-- Definitional expansion of `subsampleResolutionInstance`. -/
theorem subsampleResolutionInstance_def :
    subsampleResolutionInstance inst =
      { mask := subsampleTensor3 (mode1AspectEmb inst) (mode2AspectEmb inst)
          continuousSubsampleIdx inst.mask
        partialObs := subsampleTensor3 (mode1AspectEmb inst) (mode2AspectEmb inst)
          continuousSubsampleIdx inst.partialObs
        coarse1 := subsampleTensor3 (coarse1AspectEmb inst) (mode2AspectEmb inst)
          continuousSubsampleIdx inst.coarse1
        coarse2 := subsampleTensor3 (mode1AspectEmb inst) (coarse2AspectEmb inst)
          continuousSubsampleIdx inst.coarse2
        knownP2 := subsampleAggMatrix (coarse2AspectEmb inst) (mode2AspectEmb inst) inst.knownP2
        lam₁ := inst.lam₁, lam₂ := inst.lam₂ } := rfl
@[simp, grind =] theorem subsampleResolutionInstance_mask :
    (subsampleResolutionInstance inst).mask =
      subsampleTensor3 (mode1AspectEmb inst) (mode2AspectEmb inst)
        continuousSubsampleIdx inst.mask := rfl
@[simp, grind =] theorem subsampleResolutionInstance_partialObs :
    (subsampleResolutionInstance inst).partialObs =
      subsampleTensor3 (mode1AspectEmb inst) (mode2AspectEmb inst)
        continuousSubsampleIdx inst.partialObs := rfl
@[simp, grind =] theorem subsampleResolutionInstance_coarse1 :
    (subsampleResolutionInstance inst).coarse1 =
      subsampleTensor3 (coarse1AspectEmb inst) (mode2AspectEmb inst)
        continuousSubsampleIdx inst.coarse1 := rfl
@[simp, grind =] theorem subsampleResolutionInstance_coarse2 :
    (subsampleResolutionInstance inst).coarse2 =
      subsampleTensor3 (mode1AspectEmb inst) (coarse2AspectEmb inst)
        continuousSubsampleIdx inst.coarse2 := rfl
@[simp, grind =] theorem subsampleResolutionInstance_knownP2 :
    (subsampleResolutionInstance inst).knownP2 =
      subsampleAggMatrix (coarse2AspectEmb inst) (mode2AspectEmb inst) inst.knownP2 := rfl
@[simp, grind =] theorem subsampleResolutionInstance_lam₁ :
    (subsampleResolutionInstance inst).lam₁ = inst.lam₁ := rfl
@[simp, grind =] theorem subsampleResolutionInstance_lam₂ :
    (subsampleResolutionInstance inst).lam₂ = inst.lam₂ := rfl
end SubsampleInstanceAPI

/-- `subsampleResolutionInstance` preserves binary observation masks. -/
theorem IsBinaryMask.subsampleResolutionInstance {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    (hM : IsBinaryMask inst.mask) :
    IsBinaryMask (_root_.Papers.arxiv_2106_07135.subsampleResolutionInstance inst).mask :=
  hM.subsampleTensor3 (mode1AspectEmb inst) (mode2AspectEmb inst) continuousSubsampleIdx

/-- Subsampling `inst` preserves the masked-observation structure `partialObs = mask * X` on the
subsampled underlying tensor. -/
theorem subsampleResolutionInstance_partialObs_masked {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    {X : Tensor3 I₁ I₂ I₃} (hObs : inst.partialObs = inst.mask * X) :
    (subsampleResolutionInstance inst).partialObs =
      (subsampleResolutionInstance inst).mask *
        subsampleTensor3 (mode1AspectEmb inst) (mode2AspectEmb inst) continuousSubsampleIdx X := by
  rw [subsampleResolutionInstance_partialObs, subsampleResolutionInstance_mask, hObs,
    subsampleTensor3_mul]

/-- Coarse-level coupled five-factor iterate corresponding to a fine resolution
`(I₁, I₂, I₃, J₁, J₂)`. -/
abbrev CoarseCoupledFactors (I₁ I₂ I₃ J₁ J₂ R : ℕ) : Type :=
  CoupledFactors (coarseHalfDim I₁) (coarseHalfDim I₂) (coarseHalfDim I₃)
    (coarseHalfDim J₁) (coarseHalfDim J₂) R

/-- Coarse-to-fine coupled factor interpolation: interpolates `U`, `V`, and `Q₁` categorically
along their respective aspect embeddings, interpolates `W` via continuous neighborhood smoothing,
and computes `Q₂ := inst.knownP2 * V_high` via the known-aggregation constraint. -/
noncomputable def interpolateCoupledFactors (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (low : CoarseCoupledFactors I₁ I₂ I₃ J₁ J₂ R)
    (fillU : Matrix (Fin I₁) (Fin R) ℝ) (fillV : Matrix (Fin I₂) (Fin R) ℝ)
    (fillQ₁ : Matrix (Fin J₁) (Fin R) ℝ) : CoupledFactors I₁ I₂ I₃ J₁ J₂ R :=
  withPropagatedQ₂ inst.knownP2
    (categoricalInterpolate (mode1AspectEmb inst) low.U fillU)
    (categoricalInterpolate (mode2AspectEmb inst) low.V fillV)
    (continuousInterpolate low.W)
    (categoricalInterpolate (coarse1AspectEmb inst) low.Q₁ fillQ₁)

section InterpolateCoupledAPI
variable (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
  (low : CoarseCoupledFactors I₁ I₂ I₃ J₁ J₂ R)
  (fillU : Matrix (Fin I₁) (Fin R) ℝ) (fillV : Matrix (Fin I₂) (Fin R) ℝ)
  (fillQ₁ : Matrix (Fin J₁) (Fin R) ℝ)

/-- Definitional expansion of `interpolateCoupledFactors`. -/
theorem interpolateCoupledFactors_def :
    interpolateCoupledFactors inst low fillU fillV fillQ₁ =
      withPropagatedQ₂ inst.knownP2
        (categoricalInterpolate (mode1AspectEmb inst) low.U fillU)
        (categoricalInterpolate (mode2AspectEmb inst) low.V fillV)
        (continuousInterpolate low.W)
        (categoricalInterpolate (coarse1AspectEmb inst) low.Q₁ fillQ₁) := rfl
@[simp, grind =] theorem interpolateCoupledFactors_U :
    (interpolateCoupledFactors inst low fillU fillV fillQ₁).U =
      categoricalInterpolate (mode1AspectEmb inst) low.U fillU := rfl
@[simp, grind =] theorem interpolateCoupledFactors_V :
    (interpolateCoupledFactors inst low fillU fillV fillQ₁).V =
      categoricalInterpolate (mode2AspectEmb inst) low.V fillV := rfl
@[simp, grind =] theorem interpolateCoupledFactors_W :
    (interpolateCoupledFactors inst low fillU fillV fillQ₁).W = continuousInterpolate low.W := rfl
@[simp, grind =] theorem interpolateCoupledFactors_Q₁ :
    (interpolateCoupledFactors inst low fillU fillV fillQ₁).Q₁ =
      categoricalInterpolate (coarse1AspectEmb inst) low.Q₁ fillQ₁ := rfl
@[simp, grind =] theorem interpolateCoupledFactors_Q₂ :
    (interpolateCoupledFactors inst low fillU fillV fillQ₁).Q₂ =
      inst.knownP2 * categoricalInterpolate (mode2AspectEmb inst) low.V fillV := rfl
/-- `interpolateCoupledFactors` unconditionally enforces `IsKnownAggConsistent` at the target
high resolution. -/
theorem isKnownAggConsistent_interpolateCoupledFactors :
    IsKnownAggConsistent inst.knownP2 (interpolateCoupledFactors inst low fillU fillV fillQ₁) := rfl
/-- Subsampling the interpolated fine factor `U` along `mode1AspectEmb inst` recovers `low.U`. -/
theorem subsampleFactor_interpolateCoupledFactors_U :
    subsampleFactor (mode1AspectEmb inst)
      (interpolateCoupledFactors inst low fillU fillV fillQ₁).U = low.U := by simp
/-- Subsampling the interpolated fine factor `V` along `mode2AspectEmb inst` recovers `low.V`. -/
theorem subsampleFactor_interpolateCoupledFactors_V :
    subsampleFactor (mode2AspectEmb inst)
      (interpolateCoupledFactors inst low fillU fillV fillQ₁).V = low.V := by simp
/-- Continuous stride-2 subsampling of the interpolated fine factor `W` recovers `low.W`. -/
theorem continuousSubsampleFactor_interpolateCoupledFactors_W :
    continuousSubsampleFactor (interpolateCoupledFactors inst low fillU fillV fillQ₁).W =
      low.W := by simp
/-- Subsampling the interpolated coarse factor `Q₁` along `coarse1AspectEmb inst` recovers
`low.Q₁`. -/
theorem subsampleFactor_interpolateCoupledFactors_Q₁ :
    subsampleFactor (coarse1AspectEmb inst)
      (interpolateCoupledFactors inst low fillU fillV fillQ₁).Q₁ = low.Q₁ := by simp
end InterpolateCoupledAPI

/-- Simultaneous `[-1, 1]` unit-box bound preservation across all four interpolated factors
`(U, V, W, Q₁)`. -/
theorem unitBoxBounded_interpolateCoupledFactors (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    {low : CoarseCoupledFactors I₁ I₂ I₃ J₁ J₂ R}
    {fillU : Matrix (Fin I₁) (Fin R) ℝ} {fillV : Matrix (Fin I₂) (Fin R) ℝ}
    {fillQ₁ : Matrix (Fin J₁) (Fin R) ℝ}
    (hU : IsUnitBoxBounded low.U) (hV : IsUnitBoxBounded low.V)
    (hW : IsUnitBoxBounded low.W) (hQ₁ : IsUnitBoxBounded low.Q₁)
    (hFillU : IsUnitBoxBounded fillU) (hFillV : IsUnitBoxBounded fillV)
    (hFillQ₁ : IsUnitBoxBounded fillQ₁) :
    IsUnitBoxBounded (interpolateCoupledFactors inst low fillU fillV fillQ₁).U ∧
      IsUnitBoxBounded (interpolateCoupledFactors inst low fillU fillV fillQ₁).V ∧
      IsUnitBoxBounded (interpolateCoupledFactors inst low fillU fillV fillQ₁).W ∧
      IsUnitBoxBounded (interpolateCoupledFactors inst low fillU fillV fillQ₁).Q₁ :=
  ⟨hU.categoricalInterpolate (mode1AspectEmb inst) hFillU,
    hV.categoricalInterpolate (mode2AspectEmb inst) hFillV,
    hW.continuousInterpolate,
    hQ₁.categoricalInterpolate (coarse1AspectEmb inst) hFillQ₁⟩

end MultiresolutionHierarchyAPI

/-! ### 5. Non-degenerate `4 × 4 × 4` multiresolution witness -/

private lemma mem_denseHalfFinset_of_pos_prefix {I : ℕ} {cnt : Fin I → ℕ}
    (hpos : ∀ i : Fin I, i.1 < coarseHalfDim I → 0 < cnt i)
    (hzero : ∀ j : Fin I, coarseHalfDim I ≤ j.1 → cnt j = 0)
    {i : Fin I} (hi : i.1 < coarseHalfDim I) :
    i ∈ denseHalfFinset cnt := by
  let lowEmb : Fin (coarseHalfDim I) ↪ Fin I :=
    ⟨Fin.castLE (coarseHalfDim_le I), Fin.castLE_injective (coarseHalfDim_le I)⟩
  let pref : Finset (Fin I) := Finset.univ.map lowEmb
  have hsub : ((Finset.univ : Finset (Fin I)).filter
      fun j ↦ cnt i < cnt j ∨ (cnt i = cnt j ∧ j.1 < i.1)) ⊂ pref := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_map.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, by ext; rfl⟩, by simp⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hji : 0 < cnt i := hpos i hi
      have hjlt : j.1 < coarseHalfDim I := by
        by_contra hge; rw [hzero j (by omega)] at hj; omega
      exact Finset.mem_map.mpr ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, by ext; rfl⟩
  have hlt : slabDensityRank cnt i < coarseHalfDim I := by
    simpa [slabDensityRank_def, pref] using Finset.card_lt_card hsub
  simp [denseHalfFinset_def, hlt]

private lemma recover_prefix_supported {I : ℕ} {cnt : Fin I → ℕ}
    (σ : Fin (coarseHalfDim I) ↪ Fin I) (hImg : Finset.univ.map σ = denseHalfFinset cnt)
    (hDense : ∀ i : Fin I, i.1 < coarseHalfDim I → i ∈ denseHalfFinset cnt)
    (A : Matrix (Fin I) (Fin 2) ℝ)
    (hSupp : ∀ (i : Fin I) (r : Fin 2), coarseHalfDim I ≤ i.1 → A i r = 0) :
    categoricalInterpolate σ (subsampleFactor σ A) 0 = A := by
  ext i r
  by_cases hi : i.1 < coarseHalfDim I
  · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp (hImg.symm ▸ hDense i hi); simp
  · by_cases hmem : i ∈ Finset.univ.map σ
    · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hmem; simp
    · rw [categoricalInterpolate_apply_of_notMem _ _ _ hmem, Matrix.zero_apply,
        hSupp i r (by omega)]

/-- Joint non-vacuity witness on a `4 × 4 × 4` problem with coarse dimensions `J₁ = J₂ = 2` and CP
rank `R = 2`, exhibiting a partial binary mask (`M ≠ 0`, `M ≠ 1`), one-hot aggregation matrices
with singular Gram matrix `P₂ᵀ * P₂`, unit-box bounded factors with non-constant interior-smoothed
continuous factor `W` (`W 1 1 = 1 / 2`), dense-half dominant-volume inequality, and a coarse
`2 × 2 × 2` (`1 × 2` coarse auxiliary) factor solution whose `interpolateCoupledFactors` image
recovers all coarse factors upon subsampling, satisfies `IsKnownAggConsistent`, and achieves zero
fine-resolution loss. -/
theorem exists_nontrivial_multiresolution_witness :
    ∃ (inst : ResolutionInstance 4 4 4 2 2) (X : Tensor3 4 4 4)
      (P₁ : Matrix (Fin 2) (Fin 4) ℝ) (low : CoarseCoupledFactors 4 4 4 2 2 2),
      let high := interpolateCoupledFactors inst low 0 0 0
      IsBinaryMask inst.mask ∧ inst.mask ≠ 0 ∧ inst.mask ≠ 1 ∧
      IsBinaryMask (subsampleResolutionInstance inst).mask ∧
      IsOneHotCols P₁ ∧ IsOneHotCols inst.knownP2 ∧ ¬ IsUnit (inst.knownP2ᵀ * inst.knownP2) ∧
      inst.partialObs = inst.mask * X ∧ X ≠ 0 ∧
      IsUnitBoxBounded high.U ∧ IsUnitBoxBounded high.V ∧
      IsUnitBoxBounded high.W ∧ IsUnitBoxBounded high.Q₁ ∧
      high.W 1 1 = (high.W 0 1 + high.W 2 1) / 2 ∧ high.W 1 1 = 1 / 2 ∧
      tensorNnz inst.coarse1 ≤
        2 * ∑ i₂ ∈ denseHalfFinset (slabNnzCount2 inst.coarse1), slabNnzCount2 inst.coarse1 i₂ ∧
      IsKnownAggConsistent inst.knownP2 high ∧
      subsampleFactor (mode1AspectEmb inst) high.U = low.U ∧
      subsampleFactor (mode2AspectEmb inst) high.V = low.V ∧
      continuousSubsampleFactor high.W = low.W ∧
      subsampleFactor (coarse1AspectEmb inst) high.Q₁ = low.Q₁ ∧
      X = kruskal high.U high.V high.W ∧
      resolutionLoss inst high high = 0 := by
  let M : Tensor3 4 4 4 := of3 fun i₁ _ _ ↦ if i₁.1 < 2 then 1 else 0
  let φ : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  let P : Matrix (Fin 2) (Fin 4) ℝ := oneHotOfMap φ
  let W_low : Matrix (Fin (coarseHalfDim 4)) (Fin 2) ℝ :=
    Matrix.of fun k r ↦ if r.1 = 0 then 1 else (k.1 : ℝ)
  let U : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i r ↦ if i.1 < 2 ∧ i.1 = r.1 then 1 else 0
  let W : Matrix (Fin 4) (Fin 2) ℝ := continuousInterpolate W_low
  let X : Tensor3 4 4 4 := kruskal U U W
  let C₁ : Tensor3 2 4 4 := mode1Prod P X
  let C₂ : Tensor3 4 2 4 := mode2Prod P X
  let inst : ResolutionInstance 4 4 4 2 2 := ⟨M, M * X, C₁, C₂, P, 1, 1⟩
  let low : CoarseCoupledFactors 4 4 4 2 2 2 :=
    { U := subsampleFactor (mode1AspectEmb inst) U, V := subsampleFactor (mode2AspectEmb inst) U
      W := W_low, Q₁ := subsampleFactor (coarse1AspectEmb inst) (P * U)
      Q₂ := (subsampleResolutionInstance inst).knownP2 * subsampleFactor (mode2AspectEmb inst) U }
  have hM : IsBinaryMask inst.mask := by
    rw [isBinaryMask_iff]; intro x; dsimp only [inst, M]; rw [of3_apply]
    by_cases h : (x 0).1 < 2 <;> simp [h]
  have hM0 : inst.mask ≠ 0 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 0 0 0) h; simp [inst, M] at hval
  have hM1 : inst.mask ≠ 1 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 2 0 0) h; simp [inst, M] at hval
  have hW00 : W 0 0 = 1 := by
    change continuousInterpolate W_low ⟨2 * 0, by decide⟩ 0 = 1
    rw [continuousInterpolate_even]; simp [W_low]
  have hW21 : W 2 1 = 1 := by
    change continuousInterpolate W_low ⟨2 * 1, by decide⟩ 1 = 1
    rw [continuousInterpolate_even]; simp [W_low]
  have hX0 : X ≠ 0 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 0 0 0) h
    simp [X, U, Fin.sum_univ_two, hW00] at hval
  have hPU : P * U = Matrix.of fun j _ ↦ if j.1 = 0 then 1 else 0 := by
    ext j r
    simp only [P, U, φ, oneHotOfMap_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]
    fin_cases j <;> fin_cases r <;> norm_num
  have hBoxU : IsUnitBoxBounded U := fun i r ↦ by
    dsimp only [U, Matrix.of_apply]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hBoxPU : IsUnitBoxBounded (P * U) := fun j r ↦ by
    rw [hPU]; dsimp only [Matrix.of_apply]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hBoxWLow : IsUnitBoxBounded W_low := fun k r ↦ by
    dsimp only [W_low, Matrix.of_apply]; have hk : k.1 < 2 := k.2
    split_ifs; · exact ⟨by norm_num, by norm_num⟩
    · interval_cases k.1 <;> exact ⟨by norm_num, by norm_num⟩
  have hUSupp : ∀ (i : Fin 4) (r : Fin 2), coarseHalfDim 4 ≤ i.1 → U i r = 0 := by
    intro i r hi; dsimp only [U, Matrix.of_apply]; rw [coarseHalfDim_def] at hi
    split_ifs with h; · rcases h with ⟨h1, _⟩; omega
    · rfl
  have hPUSupp : ∀ (j : Fin 2) (r : Fin 2), coarseHalfDim 2 ≤ j.1 → (P * U) j r = 0 := by
    intro j r hj; rw [hPU]; dsimp only [Matrix.of_apply]; rw [coarseHalfDim_def] at hj
    split_ifs with h; · omega
    · rfl
  have hDense2 : ∀ i₂ : Fin 4, i₂.1 < coarseHalfDim 4 →
      i₂ ∈ denseHalfFinset (slabNnzCount2 C₁) := by
    refine fun i₂ hi₂ ↦ mem_denseHalfFinset_of_pos_prefix (fun i hi ↦ ?_) (fun j hj ↦ ?_) hi₂
    · rw [slabNnzCount2_def, Finset.card_pos, Finset.filter_nonempty_iff]
      revert hi; fin_cases i <;> intro hi
      · exact ⟨(0, 0), Finset.mem_univ _, by
          dsimp only [C₁, X]; rw [mode1Prod_kruskal, hPU]; simp [U, Fin.sum_univ_two, hW00]⟩
      · exact ⟨(0, 2), Finset.mem_univ _, by
          dsimp only [C₁, X]; rw [mode1Prod_kruskal, hPU]; simp [U, Fin.sum_univ_two, hW21]⟩
      · simp [coarseHalfDim_def] at hi
      · simp [coarseHalfDim_def] at hi
    · rw [slabNnzCount2_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      have h0 : ∀ r, U j r = 0 := fun r ↦ hUSupp j r hj
      intro ⟨j₁, i₃⟩ _; simp [C₁, X, mode1Prod_kruskal, h0]
  have hDense1 : ∀ i₁ : Fin 4, i₁.1 < coarseHalfDim 4 →
      i₁ ∈ denseHalfFinset (slabNnzCount1 C₂) := by
    refine fun i₁ hi₁ ↦ mem_denseHalfFinset_of_pos_prefix (fun i hi ↦ ?_) (fun j hj ↦ ?_) hi₁
    · rw [slabNnzCount1_def, Finset.card_pos, Finset.filter_nonempty_iff]
      revert hi; fin_cases i <;> intro hi
      · exact ⟨(0, 0), Finset.mem_univ _, by
          dsimp only [C₂, X]; rw [mode2Prod_kruskal, hPU]; simp [U, Fin.sum_univ_two, hW00]⟩
      · exact ⟨(0, 2), Finset.mem_univ _, by
          dsimp only [C₂, X]; rw [mode2Prod_kruskal, hPU]; simp [U, Fin.sum_univ_two, hW21]⟩
      · simp [coarseHalfDim_def] at hi
      · simp [coarseHalfDim_def] at hi
    · rw [slabNnzCount1_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      have h0 : ∀ r, U j r = 0 := fun r ↦ hUSupp j r hj
      intro ⟨j₂, i₃⟩ _; simp [C₂, X, mode2Prod_kruskal, h0]
  have hDenseJ1 : ∀ j₁ : Fin 2, j₁.1 < coarseHalfDim 2 →
      j₁ ∈ denseHalfFinset (slabNnzCount1 C₁) := by
    refine fun j₁ hj₁ ↦ mem_denseHalfFinset_of_pos_prefix (fun j hj ↦ ?_) (fun j hj ↦ ?_) hj₁
    · rw [slabNnzCount1_def, Finset.card_pos, Finset.filter_nonempty_iff]
      revert hj; fin_cases j <;> intro hj
      · exact ⟨(0, 0), Finset.mem_univ _, by
          dsimp only [C₁, X]; rw [mode1Prod_kruskal, hPU]; simp [U, Fin.sum_univ_two, hW00]⟩
      · simp [coarseHalfDim_def] at hj
    · rw [slabNnzCount1_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      have h0 : ∀ r, (P * U) j r = 0 := fun r ↦ hPUSupp j r hj
      intro ⟨i₂, i₃⟩ _; simp [C₁, X, mode1Prod_kruskal, h0]
  have hHighU : (interpolateCoupledFactors inst low 0 0 0).U = U :=
    recover_prefix_supported (mode1AspectEmb inst) (map_denseHalfOrderEmb _) hDense1 U hUSupp
  have hHighV : (interpolateCoupledFactors inst low 0 0 0).V = U :=
    recover_prefix_supported (mode2AspectEmb inst) (map_denseHalfOrderEmb _) hDense2 U hUSupp
  have hHighQ₁ : (interpolateCoupledFactors inst low 0 0 0).Q₁ = P * U :=
    recover_prefix_supported (coarse1AspectEmb inst) (map_denseHalfOrderEmb _) hDenseJ1
      (P * U) hPUSupp
  have hBox04 : IsUnitBoxBounded (0 : Matrix (Fin 4) (Fin 2) ℝ) :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hBox02 : IsUnitBoxBounded (0 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hBoxes := unitBoxBounded_interpolateCoupledFactors inst (low := low)
    (fillU := 0) (fillV := 0) (fillQ₁ := 0)
    (hBoxU.subsampleFactor _) (hBoxU.subsampleFactor _) hBoxWLow (hBoxPU.subsampleFactor _)
    hBox04 hBox04 hBox02
  have hW11_avg : W 1 1 = (W 0 1 + W 2 1) / 2 :=
    continuousInterpolate_odd_eq_avg_neighbors W_low 0 (by decide) 1
  have hW11_val : W 1 1 = 1 / 2 := by
    change continuousInterpolate W_low ⟨2 * 0 + 1, by decide⟩ 1 = 1 / 2
    rw [continuousInterpolate_odd_interior W_low 0 (by decide) 1]; simp [W_low]
  refine ⟨inst, X, P, low, ?_⟩
  dsimp only
  refine ⟨hM, hM0, hM1, hM.subsampleResolutionInstance, isOneHotCols_oneHotOfMap φ,
    isOneHotCols_oneHotOfMap φ, not_isUnit_transpose_mul_self_of_lt P (by decide), rfl, hX0,
    hBoxes.1, hBoxes.2.1, hBoxes.2.2.1, hBoxes.2.2.2, hW11_avg, hW11_val,
    tensorNnz_le_two_mul_sum_denseHalf_mode2 inst.coarse1,
    isKnownAggConsistent_interpolateCoupledFactors inst low 0 0 0,
    subsampleFactor_interpolateCoupledFactors_U inst low 0 0 0,
    subsampleFactor_interpolateCoupledFactors_V inst low 0 0 0,
    continuousSubsampleFactor_interpolateCoupledFactors_W inst low 0 0 0,
    subsampleFactor_interpolateCoupledFactors_Q₁ inst low 0 0 0,
    by rw [hHighU, hHighV, interpolateCoupledFactors_W], ?_⟩
  rw [resolutionLoss_self_eq_originalProblemLoss rfl (P₁ := P) (by rw [hHighQ₁, hHighU])
    (isKnownAggConsistent_interpolateCoupledFactors inst low 0 0 0),
    hHighU, hHighV, interpolateCoupledFactors_W]
  dsimp only [inst, low, C₁, C₂, X, W]
  rw [originalProblemLoss_def, mode1Prod_kruskal, mode2Prod_kruskal]; simp

end Papers.arxiv_2106_07135
