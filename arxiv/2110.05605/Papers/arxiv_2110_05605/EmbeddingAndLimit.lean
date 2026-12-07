module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Nathan Mankovich, Jacob D.
   Moorman, "Randomized Extended Kaczmarz is a Limit Point of Sketch-and-Project",
   arXiv:2110.05605, https://arxiv.org/abs/2110.05605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05605.BackgroundKaczmarz
public import Papers.arxiv_2110_05605.SketchAndProject

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Saddle-Point Embedding of REK, Non-Realizability, and the SAP-REK($\epsilon$) Zero-Limit

This module formalizes the recovery of Randomized Kaczmarz (RK) within Sketch-and-Project (SAP),
the saddle-point consistent embedding of Randomized Extended Kaczmarz (REK), the block-diagonal
symmetry obstruction showing that REK is not an instance of SAP on that embedded system, the
$\epsilon$-regularized SAP-REK($\epsilon$) family, its exact $2 \times 2$ inner Gram inverse and
block update operators, the $\epsilon \to 0^+$ recovery of both the REK sampling laws and the REK
iteration step, and the limiting normalized projection spectral calculation from Sections 2.2, 3.1,
3.2, and 4 of Jarman, Mankovich, and Moorman (`arXiv:2110.05605v2`), proved in Lean with standard
axioms.

## Main declarations

- **Recovering RK inside SAP**: `rkSketchMatrix`, `sapZ_rk_eq_vecMulVec`, `sapStep_rk_eq_rkStep`,
  `sum_rkRowPMF_sapZ_rk`, `integral_rkRowPMF_sapZ_rk`, `minPosEigenvalue_transpose_mul_self`,
  `minPosEigenvalue_mul_transpose_self`, `minPosEigenvalue_integral_rkRowPMF_sapZ_rk`,
  `posDef_integral_rkRowPMF_sapZ_rk`, `minEigenvalue_integral_rkRowPMF_sapZ_rk`.
- **Saddle-point embedding & REK block form**: `rekEmbedMatrix`, `rekEmbedRhs`, `rekEmbedOpt`,
  `rekEmbedMatrix_mulVec_opt`, `rekEmbed_consistent`, `rekBlockGain`, `rekBlockOp`, `rekBlockStep`,
  `rekBlockStep_eq_rekStep`.
- **Block-diagonal SAP symmetry obstruction**: `sapStep_x_indep_of_z_iff_z_indep_of_x`,
  `sapStep_x_indep_of_z_of_z_indep_of_x`, `exists_rekZStep_apply_ne_zero_iff`,
  `rekBlockStep_not_sapStep_fromBlocks`, `rekBlockStep_not_sapStep_fromBlocks_of_ne`.
- **SAP-REK($\epsilon$) family, $2 \times 2$ reduction, and $\epsilon \to 0^+$ limits**:
  `sapRekSketch`, `sapRekMetric`, `posDef_sapRekMetric`, `inv_sapRekMetric`,
  `bNormSq_sapRekMetric`, `bNormSq_sapRekMetric_sub_opt`, `sqrt_sapRekMetric`,
  `inv_sqrt_sapRekMetric`, `not_isUnit_sapRekMetric_zero`, `sapRekRowPMF`, `sapRekPairPMF`,
  `tendsto_sapRekRowPMF_nhdsWithin_zero`, `tendsto_sapRekPairPMF_nhdsWithin_zero`, `sapRekStep`,
  `sapRekIter`, `sapRekGramDet`, `sapRekGramDet_pos`, `sapRekInnerGram_eq_fromBlocks`,
  `pinv_sapRekInnerGram`, `sapRekStep_eq_explicit`, `tendsto_sapRekStep_nhdsWithin_zero`,
  `sapRekStep_inr_sub_mem_range_transpose`, `sapRekIter_inr_mem_range_transpose`,
  `sapRekIter_inr_sub_leastSquaresSol_mem_range_transpose`.
- **Explicit `sapZ` / `sapNormalizedProj` blocks and limiting spectrum**: `sapRekZ_eq_block`,
  `sapRekNormalizedProj_eq_block`, `posSemidef_sapRekNormalizedProj_sub_droppedDet`,
  `rekLimitProj`, `tendsto_sapRekNormalizedProj_nhdsWithin_zero`, `sum_rekPairPMF_rekLimitProj`,
  `integral_rekPairPMF_rekLimitProj`, `minPosEigenvalue_integral_rekLimitProj`.

## Source correspondence

- `main.tex`, Section 2.2 (lines 414 & 436): `rkSketchMatrix`,
  `sapStep_rk_eq_rkStep`, `sapZ_rk_eq_vecMulVec`, `integral_rkRowPMF_sapZ_rk`,
  `minPosEigenvalue_integral_rkRowPMF_sapZ_rk`, `minEigenvalue_integral_rkRowPMF_sapZ_rk`.
- `main.tex`, Section 3.1 (`\label{rekisnotsap}`, lines 489–576):
  Eq. `\label{eqn:consistent-system}` (`rekEmbedMatrix`, `rekEmbedRhs`, `rekEmbedOpt`),
  Eq. `\label{rekmatrixupdate}` (`rekBlockStep`, `rekBlockStep_eq_rekStep`), Proposition 3.1 &
  Remark 3.2 (`sapStep_x_indep_of_z_iff_z_indep_of_x`, `rekBlockStep_not_sapStep_fromBlocks`).
- `main.tex`, Section 3.2 (`\label{SAP-REKlimit}`, lines 578–760):
  Algorithm 3 `\label{SAPREKcode}` (`sapRekSketch`, `sapRekMetric`, `sapRekRowPMF`,
  `sapRekPairPMF`, `sapRekStep`, `sapRekIter`), Remark 3.3 (`not_isUnit_sapRekMetric_zero`),
  sampling limits (`tendsto_sapRekRowPMF_nhdsWithin_zero`, `tendsto_sapRekPairPMF_nhdsWithin_zero`),
  explicit $2 \times 2$ Gram inverse & step (`pinv_sapRekInnerGram`, `sapRekStep_eq_explicit`), and
  $\epsilon \to 0^+$ step convergence (`tendsto_sapRekStep_nhdsWithin_zero`).
- `main.tex`, Section 4 (`\label{SAP-REKanalysis}`, lines 791–832):
  `sapRekZ_eq_block`, `sapRekNormalizedProj_eq_block`, and Remark 4.2 (`rekLimitProj`,
  `tendsto_sapRekNormalizedProj_nhdsWithin_zero`, `minPosEigenvalue_integral_rekLimitProj`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_05605

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

private lemma emb_dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-! ### 1. Recovering Randomized Kaczmarz inside Sketch-and-Project -/

section RecoveringRK

variable {m n : ℕ}

/-- Coordinate column-sketch matrix `I_{:i} : Matrix (Fin m) (Fin 1) ℝ` selecting row `i`. -/
def rkSketchMatrix (m : ℕ) (i : Fin m) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r = i then 1 else 0
/-- Definitional formula for `rkSketchMatrix`. -/
theorem rkSketchMatrix_def (m : ℕ) (i : Fin m) :
    rkSketchMatrix m i = Matrix.of fun r _ ↦ if r = i then 1 else 0 := rfl
/-- Entrywise evaluation of `rkSketchMatrix`. -/
@[simp, grind =] theorem rkSketchMatrix_apply (m : ℕ) (i r : Fin m) (c : Fin 1) :
    rkSketchMatrix m i r c = if r = i then 1 else 0 := rfl
/-- Left-multiplying `A` by `(rkSketchMatrix m i)ᵀ` extracts `rowVec A i` as a `1 × n` matrix. -/
theorem transpose_rkSketchMatrix_mul (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rkSketchMatrix m i)ᵀ * A = Matrix.of fun _ j ↦ A i j := by ext c j; simp [Matrix.mul_apply]
/-- Right-multiplying `A` by `rkSketchMatrix n j` extracts `colVec A j` as an `m × 1` matrix. -/
theorem mul_rkSketchMatrix (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    A * rkSketchMatrix n j = Matrix.of fun r _ ↦ A r j := by ext r c; simp [Matrix.mul_apply]
/-- Right-multiplying `Aᵀ` by `rkSketchMatrix m i` extracts `rowVec A i` as an `n × 1` matrix. -/
theorem transpose_mul_rkSketchMatrix (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Aᵀ * rkSketchMatrix m i = Matrix.of fun j _ ↦ A i j := by ext j c; simp [Matrix.mul_apply]
/-- Applying `(rkSketchMatrix m i)ᵀ` to a vector `v : Fin m → ℝ` extracts coordinate `v i`. -/
@[simp, grind =] theorem transpose_rkSketchMatrix_mulVec (v : Fin m → ℝ) (i : Fin m) :
    (rkSketchMatrix m i)ᵀ *ᵥ v = fun _ ↦ v i := by ext c; simp [Matrix.mulVec, dotProduct]

private lemma emb_pinv_fin_one (α : ℝ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ α).pinv = Matrix.of fun (_ _ : Fin 1) ↦ α⁻¹ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j; rcases eq_or_ne α 0 with rfl | hα <;> simp [Matrix.mul_apply, *]
  · ext i j; rcases eq_or_ne α 0 with rfl | hα <;> simp [Matrix.mul_apply, *]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_; rw [Subsingleton.elim i j]; simp
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_; rw [Subsingleton.elim i j]; simp

private lemma emb_rk_innerGram (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rkSketchMatrix m i)ᵀ * A * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * Aᵀ * rkSketchMatrix m i =
      Matrix.of fun _ _ ↦ rowVec A i ⬝ᵥ rowVec A i := by
  ext r c
  rw [inv_one, Matrix.mul_one, Matrix.mul_assoc ((rkSketchMatrix m i)ᵀ * A),
    transpose_rkSketchMatrix_mul, transpose_mul_rkSketchMatrix]
  simp [Matrix.mul_apply, dotProduct, rowVec_apply]

/-- For `B = 1` and `rkSketchMatrix m i`, `sapZ` equals the rank-one row outer product. -/
theorem sapZ_rk_eq_vecMulVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    sapZ A (1 : Matrix (Fin n) (Fin n) ℝ) (rkSketchMatrix m i) =
      (rowVec A i ⬝ᵥ rowVec A i)⁻¹ • Matrix.vecMulVec (rowVec A i) (rowVec A i) := by
  rw [sapZ_def, emb_rk_innerGram, emb_pinv_fin_one, Matrix.mul_assoc (Aᵀ * _ * _),
    transpose_rkSketchMatrix_mul, transpose_mul_rkSketchMatrix]
  ext j k; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, rowVec_apply, mul_assoc, mul_left_comm]

/-- Choosing `B = 1` and `S = rkSketchMatrix m i` in SAP recovers `rkStep A b i x`. -/
theorem sapStep_rk_eq_rkStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (x : Fin n → ℝ) :
    sapStep A b (1 : Matrix (Fin n) (Fin n) ℝ) (rkSketchMatrix m i) x = rkStep A b i x := by
  rw [sapStep_def, rkStep_def, emb_rk_innerGram, emb_pinv_fin_one, inv_one, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, transpose_rkSketchMatrix_mulVec, ← Matrix.mulVec_mulVec,
    transpose_mul_rkSketchMatrix]
  ext j; have hres : (A *ᵥ x - b) i = rowVec A i ⬝ᵥ x - b i := rfl
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, hres,
    rowVec_apply, div_eq_mul_inv]; ring

private lemma emb_sum_vecMulVec_rowVec (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, Matrix.vecMulVec (rowVec A i) (rowVec A i)) = Aᵀ * A := by
  ext j k; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, rowVec_apply]
private lemma emb_sum_vecMulVec_colVec (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ j : Fin n, Matrix.vecMulVec (colVec A j) (colVec A j)) = A * Aᵀ := by
  ext r s; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, colVec_apply]

private lemma emb_integral_pmf_matrix {α κ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype κ] [DecidableEq κ] (D : PMF α) (F : α → Matrix κ κ ℝ) :
    ∫ a, F a ∂D.toMeasure = ∑ a : α, (D a).toReal • F a := by
  have hfin : D.support.Finite := Set.toFinite _
  rw [D.integral_toMeasure_eq_sum_of_support_finite hfin F]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  have ha0 : D a = 0 := (D.apply_eq_zero_iff a).mpr fun hmem ↦ ha (hfin.mem_toFinset.mpr hmem)
  simp [ha0]

/-- Under `rkRowPMF A hA`, the finite-sum expectation of `sapZ A 1 (rkSketchMatrix m i)` equals
`(frobNormSq A)⁻¹ • (Aᵀ * A)`. -/
theorem sum_rkRowPMF_sapZ_rk {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    (∑ i : Fin m, (rkRowPMF A hA i).toReal •
        sapZ A (1 : Matrix (Fin n) (Fin n) ℝ) (rkSketchMatrix m i)) =
      (frobNormSq A)⁻¹ • (Aᵀ * A) := by
  have hterm : ∀ i : Fin m, (rkRowPMF A hA i).toReal •
      sapZ A (1 : Matrix (Fin n) (Fin n) ℝ) (rkSketchMatrix m i) =
      (frobNormSq A)⁻¹ • Matrix.vecMulVec (rowVec A i) (rowVec A i) := fun i ↦ by
    rw [rkRowPMF_toReal, sapZ_rk_eq_vecMulVec, smul_smul]
    by_cases hi : rowVec A i = 0
    · simp [hi]
    · have hii := Matrix.dotProduct_self_ne_zero_iff.mpr hi; congr 1; field_simp [hii]
  simp_rw [hterm, ← Finset.smul_sum, emb_sum_vecMulVec_rowVec]

/-- Bochner expectation `E_{i ~ rkRowPMF}[sapZ A 1 I_{:i}] = (frobNormSq A)⁻¹ • (Aᵀ * A)`. -/
theorem integral_rkRowPMF_sapZ_rk {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    (∫ i, sapZ A (1 : Matrix (Fin n) (Fin n) ℝ) (rkSketchMatrix m i) ∂(rkRowPMF A hA).toMeasure) =
      (frobNormSq A)⁻¹ • (Aᵀ * A) := by rw [emb_integral_pmf_matrix, sum_rkRowPMF_sapZ_rk hA]

private lemma emb_posSemidef_transpose_mul_self (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A
private lemma emb_transpose_mul_self_ne_zero {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    Aᵀ * A ≠ 0 := fun h0 ↦ by
  have htr : (Aᵀ * A).trace = frobNormSq A := by
    rw [frobNormSq_def, Finset.sum_comm]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  exact (frobNormSq_pos_iff.mpr hA).ne' (htr ▸ by simp [h0])

/-- Gram identity `minPosEigenvalue (Aᵀ * A) = A.minPosSingularValue ^ 2`. -/
theorem minPosEigenvalue_transpose_mul_self (A : Matrix (Fin m) (Fin n) ℝ) :
    minPosEigenvalue (Aᵀ * A) = A.minPosSingularValue ^ 2 := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hpsd : (Aᵀ * A).PosSemidef := emb_posSemidef_transpose_mul_self A
    have hne : Aᵀ * A ≠ 0 := emb_transpose_mul_self_ne_zero hA
    have hH : (Aᵀ * A).IsHermitian := hpsd.isHermitian
    have heig_sq : ∀ k : Fin (Fintype.card (Fin n)),
        hH.eigenvalues₀ k = (A.toEuclideanLin.singularValues k.val) ^ 2 := fun k ↦ by
      rw [A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace k]
      change (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues finrank_euclideanSpace k =
        A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace k
      congr 1
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_mul_same]
    have hleast_eig := isLeast_minPosEigenvalue hpsd hne
    have hleast_sv := A.isLeast_minPosSingularValue hA
    refine hleast_eig.unique ⟨?_, ?_⟩
    · have hpos_sv : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
      have hrank_pos : 0 < A.rank := by
        rw [Matrix.minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
          ← A.rank_eq_finrank_range_toEuclideanLin] at hpos_sv; omega
      have hlt : A.rank - 1 < Fintype.card (Fin n) := by have := A.rank_le_card_width; omega
      let k₀ : Fin (Fintype.card (Fin n)) := ⟨A.rank - 1, hlt⟩
      refine ⟨?_, sq_pos_of_pos hpos_sv⟩
      rw [hH.spectrum_real_eq_range_eigenvalues]
      refine ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k₀, ?_⟩
      rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, heig_sq k₀,
        Matrix.minPosSingularValue_def]
    · rintro μ ⟨hμ_spec, hμ_pos⟩
      rw [hH.spectrum_real_eq_range_eigenvalues] at hμ_spec; rcases hμ_spec with ⟨j, rfl⟩
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      let k : Fin (Fintype.card (Fin n)) := e.symm j
      have hjk : hH.eigenvalues j = hH.eigenvalues₀ k := by
        rw [(e.apply_symm_apply j).symm, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
      rw [hjk, heig_sq k] at hμ_pos ⊢
      have hsv_pos : 0 < A.toEuclideanLin.singularValues k.val := by
        nlinarith [A.toEuclideanLin.singularValues_nonneg k.val]
      exact pow_le_pow_left₀ A.minPosSingularValue_nonneg (hleast_sv.2 ⟨⟨k.val, rfl⟩, hsv_pos⟩) 2

/-- Dual Gram identity: `minPosEigenvalue (A * Aᵀ) = A.minPosSingularValue ^ 2`. -/
theorem minPosEigenvalue_mul_transpose_self (A : Matrix (Fin m) (Fin n) ℝ) :
    minPosEigenvalue (A * Aᵀ) = A.minPosSingularValue ^ 2 := by
  simpa only [Matrix.transpose_transpose, minPosSingularValue_transpose] using
    minPosEigenvalue_transpose_mul_self Aᵀ

/-- For `A ≠ 0`, `minPosEigenvalue` of the RK expected SAP operator equals
`A.minPosSingularValue ^ 2 / frobNormSq A`. -/
theorem minPosEigenvalue_integral_rkRowPMF_sapZ_rk {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    minPosEigenvalue (∫ i, sapZ A (1 : Matrix (Fin n) (Fin n) ℝ) (rkSketchMatrix m i)
      ∂(rkRowPMF A hA).toMeasure) = A.minPosSingularValue ^ 2 / frobNormSq A := by
  rw [integral_rkRowPMF_sapZ_rk hA, minPosEigenvalue_smul (inv_nonneg.mpr (frobNormSq_nonneg A)),
    minPosEigenvalue_transpose_mul_self, div_eq_inv_mul]

/-- When `A.mulVec` is injective and `A ≠ 0`, the RK expected SAP operator is `PosDef`. -/
theorem posDef_integral_rkRowPMF_sapZ_rk {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (hinj : Function.Injective A.mulVec) :
    (∫ i, sapZ A (1 : Matrix (Fin n) (Fin n) ℝ) (rkSketchMatrix m i)
      ∂(rkRowPMF A hA).toMeasure).PosDef := by
  rw [integral_rkRowPMF_sapZ_rk hA]
  have hATA : (Aᵀ * A).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (emb_posSemidef_transpose_mul_self A).isHermitian
      fun x hx ↦ ?_
    have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
    have hquad : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]; exact lt_of_le_of_ne (emb_dotProduct_self_nonneg _)
      (Ne.symm (Matrix.dotProduct_self_ne_zero_iff.mpr hAx))
  exact hATA.smul (inv_pos.mpr (frobNormSq_pos_iff.mpr hA))

/-- When `A.mulVec` is injective and `[NeZero n]`, `minEigenvalue` of the RK expected SAP operator
equals `A.minPosSingularValue ^ 2 / frobNormSq A` and `A.minSingularValue ^ 2 / frobNormSq A`. -/
theorem minEigenvalue_integral_rkRowPMF_sapZ_rk [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (hinj : Function.Injective A.mulVec) :
    (posDef_integral_rkRowPMF_sapZ_rk hA hinj).isHermitian.minEigenvalue =
        A.minPosSingularValue ^ 2 / frobNormSq A ∧
      (posDef_integral_rkRowPMF_sapZ_rk hA hinj).isHermitian.minEigenvalue =
        A.minSingularValue ^ 2 / frobNormSq A := by
  have hpd := posDef_integral_rkRowPMF_sapZ_rk hA hinj
  have hmpe : hpd.isHermitian.minEigenvalue = A.minPosSingularValue ^ 2 / frobNormSq A := by
    rw [← minPosEigenvalue_eq_minEigenvalue_of_posDef hpd,
      minPosEigenvalue_integral_rkRowPMF_sapZ_rk hA]
  have hinj_eucl : Function.Injective A.toEuclideanLin := fun u v huv ↦
    WithLp.ofLp_injective 2 (hinj (congrArg (WithLp.ofLp (p := 2)) huv))
  exact ⟨hmpe, hmpe.trans
    (by rw [Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinj_eucl])⟩

end RecoveringRK

/-! ### 2. Saddle-Point Consistent Embedding and Block Matrix Form of REK -/

section SaddlePointEmbedding

variable {m n : ℕ}

/-- Saddle-point consistent embedding matrix `M = [Aᵀ, 0; I, A]`. -/
def rekEmbedMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks Aᵀ 0 1 A
/-- Definitional formula for `rekEmbedMatrix`. -/
theorem rekEmbedMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    rekEmbedMatrix A = Matrix.fromBlocks Aᵀ 0 1 A := rfl
/-- Transpose of `rekEmbedMatrix A` in block form. -/
@[simp, grind =] theorem transpose_rekEmbedMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    (rekEmbedMatrix A)ᵀ = Matrix.fromBlocks A 1 0 Aᵀ := by
  simp [rekEmbedMatrix_def, Matrix.fromBlocks_transpose]
/-- Block action of `rekEmbedMatrix A` on a stacked state `Sum.elim z x`. -/
@[simp, grind =] theorem rekEmbedMatrix_mulVec (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    (x : Fin n → ℝ) : rekEmbedMatrix A *ᵥ Sum.elim z x = Sum.elim (Aᵀ *ᵥ z) (z + A *ᵥ x) := by
  have hc1 : Sum.elim z x ∘ Sum.inl = z := rfl; have hc2 : Sum.elim z x ∘ Sum.inr = x := rfl
  rw [rekEmbedMatrix_def, Matrix.fromBlocks_mulVec, hc1, hc2]; simp

/-- Saddle-point embedded right-hand side `c = [0; b] : Fin n ⊕ Fin m → ℝ`. -/
def rekEmbedRhs (b : Fin m → ℝ) : Fin n ⊕ Fin m → ℝ := Sum.elim (0 : Fin n → ℝ) b
/-- Definitional formula for `rekEmbedRhs`. -/
theorem rekEmbedRhs_def (b : Fin m → ℝ) :
    (rekEmbedRhs b : Fin n ⊕ Fin m → ℝ) = Sum.elim (0 : Fin n → ℝ) b := rfl
/-- Left (`Fin n`) component of `rekEmbedRhs b` is `0`. -/
@[simp, grind =] theorem rekEmbedRhs_inl (b : Fin m → ℝ) (j : Fin n) :
    rekEmbedRhs b (Sum.inl j) = 0 := rfl
/-- Right (`Fin m`) component of `rekEmbedRhs b` is `b`. -/
@[simp, grind =] theorem rekEmbedRhs_inr (b : Fin m → ℝ) (i : Fin m) :
    (rekEmbedRhs b : Fin n ⊕ Fin m → ℝ) (Sum.inr i) = b i := rfl
/-- `rekEmbedRhs 0` is the zero vector. -/
@[simp, grind =] theorem rekEmbedRhs_zero :
    (rekEmbedRhs (0 : Fin m → ℝ) : Fin n ⊕ Fin m → ℝ) = 0 := by ext (j | i) <;> rfl

/-- Canonical saddle-point solution `y⋆ = [orthResidual A b; leastSquaresSol A b]`. -/
noncomputable def rekEmbedOpt (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Fin m ⊕ Fin n → ℝ := Sum.elim (orthResidual A b) (leastSquaresSol A b)
/-- Definitional formula for `rekEmbedOpt`. -/
theorem rekEmbedOpt_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    rekEmbedOpt A b = Sum.elim (orthResidual A b) (leastSquaresSol A b) := rfl
/-- Left (`z`) component of `rekEmbedOpt A b` is `orthResidual A b`. -/
@[simp, grind =] theorem rekEmbedOpt_inl (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : rekEmbedOpt A b (Sum.inl i) = orthResidual A b i := rfl
/-- Right (`x`) component of `rekEmbedOpt A b` is `leastSquaresSol A b`. -/
@[simp, grind =] theorem rekEmbedOpt_inr (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : Fin n) : rekEmbedOpt A b (Sum.inr j) = leastSquaresSol A b j := rfl
/-- Exact consistency: `rekEmbedMatrix A *ᵥ rekEmbedOpt A b = rekEmbedRhs b`. -/
@[simp, grind =] theorem rekEmbedMatrix_mulVec_opt (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : rekEmbedMatrix A *ᵥ rekEmbedOpt A b = rekEmbedRhs b := by
  rw [rekEmbedOpt_def, rekEmbedMatrix_mulVec, rekEmbedRhs_def, transpose_mulVec_orthResidual,
    add_comm, mulVec_leastSquaresSol_add_orthResidual]
/-- Universal solvability of `rekEmbedMatrix A *ᵥ y = rekEmbedRhs b` for every `(A, b)`. -/
theorem rekEmbed_consistent (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃ y : Fin m ⊕ Fin n → ℝ, rekEmbedMatrix A *ᵥ y = rekEmbedRhs b :=
  ⟨rekEmbedOpt A b, rekEmbedMatrix_mulVec_opt A b⟩

/-- Every solution `Sum.elim z x` of `rekEmbedMatrix A *ᵥ Sum.elim z x = rekEmbedRhs b`
uniquely determines `z = orthResidual A b` and `A *ᵥ x = b - orthResidual A b`. -/
theorem eq_orthResidual_of_rekEmbedMatrix_mulVec {A : Matrix (Fin m) (Fin n) ℝ} {b z : Fin m → ℝ}
    {x : Fin n → ℝ} (hy : rekEmbedMatrix A *ᵥ Sum.elim z x = rekEmbedRhs b) :
    z = orthResidual A b ∧ A *ᵥ x = b - orthResidual A b := by
  rw [rekEmbedMatrix_mulVec, rekEmbedRhs_def] at hy
  have hz_ker : Aᵀ *ᵥ z = 0 := congrArg (· ∘ Sum.inl) hy
  have hsum : z + A *ᵥ x = b := congrArg (· ∘ Sum.inr) hy
  have hdiff_range : z - orthResidual A b = A *ᵥ (leastSquaresSol A b - x) := by
    rw [Matrix.mulVec_sub, orthResidual_eq_sub, eq_sub_of_add_eq hsum]; abel
  have hdiff_ker : Aᵀ *ᵥ (z - orthResidual A b) = 0 := by
    rw [Matrix.mulVec_sub, hz_ker, transpose_mulVec_orthResidual, sub_self]
  have hdot : (z - orthResidual A b) ⬝ᵥ (z - orthResidual A b) = 0 := by
    calc (z - orthResidual A b) ⬝ᵥ (z - orthResidual A b)
        = (z - orthResidual A b) ⬝ᵥ (A *ᵥ (leastSquaresSol A b - x)) := by nth_rw 2 [hdiff_range]
      _ = (Aᵀ *ᵥ (z - orthResidual A b)) ⬝ᵥ (leastSquaresSol A b - x) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = 0 := by rw [hdiff_ker, zero_dotProduct]
  have hz_eq : z = orthResidual A b := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)
  exact ⟨hz_eq, eq_sub_of_add_eq' (hz_eq ▸ hsum)⟩

/-- Left block-diagonal gain matrix in the block representation of one REK update. -/
noncomputable def rekBlockGain (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m ⊕ Fin n) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks ((colVec A j ⬝ᵥ colVec A j)⁻¹ • (A * rkSketchMatrix n j)) 0
    0 ((rowVec A i ⬝ᵥ rowVec A i)⁻¹ • (Aᵀ * rkSketchMatrix m i))
/-- Definitional formula for `rekBlockGain`. -/
theorem rekBlockGain_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rekBlockGain A i j = Matrix.fromBlocks
      ((colVec A j ⬝ᵥ colVec A j)⁻¹ • (A * rkSketchMatrix n j)) 0
      0 ((rowVec A i ⬝ᵥ rowVec A i)⁻¹ • (Aᵀ * rkSketchMatrix m i)) := rfl
/-- Right block operator in the block representation of one REK update. -/
noncomputable def rekBlockOp (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (A * rkSketchMatrix n j)ᵀ 0
    ((rkSketchMatrix m i)ᵀ *
      (1 - (colVec A j ⬝ᵥ colVec A j)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j)))
    ((rkSketchMatrix m i)ᵀ * A)
/-- Definitional formula for `rekBlockOp`. -/
theorem rekBlockOp_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rekBlockOp A i j = Matrix.fromBlocks (A * rkSketchMatrix n j)ᵀ 0
      ((rkSketchMatrix m i)ᵀ *
        (1 - (colVec A j ⬝ᵥ colVec A j)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j)))
      ((rkSketchMatrix m i)ᵀ * A) := rfl
/-- Coupled block-matrix form of a single REK iteration on `Fin m ⊕ Fin n → ℝ`. -/
noncomputable def rekBlockStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (j : Fin n) (y : Fin m ⊕ Fin n → ℝ) : Fin m ⊕ Fin n → ℝ :=
  y - rekBlockGain A i j *ᵥ (rekBlockOp A i j *ᵥ y - Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ b i))
/-- Definitional formula for `rekBlockStep`. -/
theorem rekBlockStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m) (j : Fin n)
    (y : Fin m ⊕ Fin n → ℝ) : rekBlockStep A b i j y =
      y - rekBlockGain A i j *ᵥ
        (rekBlockOp A i j *ᵥ y - Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ b i)) := rfl

private lemma emb_one_sub_colProj_mulVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n)
    (z : Fin m → ℝ) :
    (1 - (colVec A j ⬝ᵥ colVec A j)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j)) *ᵥ z =
      rekZStep A j z := by
  ext r; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, rekZStep_def]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, colVec_apply]; simp_rw [mul_assoc, ← Finset.mul_sum]; ring

/-- `rekBlockStep A b i j` reproduces the paired REK step `rekStep` unconditionally. -/
theorem rekBlockStep_eq_rekStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (j : Fin n) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    rekBlockStep A b i j (Sum.elim z x) =
      Sum.elim (rekStep A b (i, j) (z, x)).1 (rekStep A b (i, j) (z, x)).2 := by
  have hc1 : Sum.elim z x ∘ Sum.inl = z := rfl; have hc2 : Sum.elim z x ∘ Sum.inr = x := rfl
  have hop1 : (A * rkSketchMatrix n j)ᵀ *ᵥ z = fun _ ↦ colVec A j ⬝ᵥ z := by
    ext c; rw [mul_rkSketchMatrix]; simp [Matrix.mulVec, dotProduct, colVec_apply]
  have hop2 : ((rkSketchMatrix m i)ᵀ *
      (1 - (colVec A j ⬝ᵥ colVec A j)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j))) *ᵥ z =
      fun _ ↦ rekZStep A j z i := by
    rw [← Matrix.mulVec_mulVec, emb_one_sub_colProj_mulVec, transpose_rkSketchMatrix_mulVec]
  have hop3 : ((rkSketchMatrix m i)ᵀ * A) *ᵥ x = fun _ ↦ rowVec A i ⬝ᵥ x := by
    rw [← Matrix.mulVec_mulVec, transpose_rkSketchMatrix_mulVec]; rfl
  have hop : rekBlockOp A i j *ᵥ Sum.elim z x - Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ b i) =
      Sum.elim (fun _ ↦ colVec A j ⬝ᵥ z)
        (fun _ ↦ rowVec A i ⬝ᵥ x - b i + rekZStep A j z i) := by
    rw [rekBlockOp_def, Matrix.fromBlocks_mulVec, hc1, hc2, hop1, hop2, hop3]; ext (c | c)
    · simp
    · simp only [Sum.elim_inr, Pi.sub_apply, Pi.add_apply]; ring
  rw [rekBlockStep_def, hop, rekBlockGain_def, Matrix.fromBlocks_mulVec]
  have hd1 : Sum.elim (fun _ : Fin 1 ↦ colVec A j ⬝ᵥ z)
      (fun _ : Fin 1 ↦ rowVec A i ⬝ᵥ x - b i + rekZStep A j z i) ∘ Sum.inl =
      fun _ ↦ colVec A j ⬝ᵥ z := rfl
  have hd2 : Sum.elim (fun _ : Fin 1 ↦ colVec A j ⬝ᵥ z)
      (fun _ : Fin 1 ↦ rowVec A i ⬝ᵥ x - b i + rekZStep A j z i) ∘ Sum.inr =
      fun _ ↦ rowVec A i ⬝ᵥ x - b i + rekZStep A j z i := rfl
  rw [hd1, hd2, mul_rkSketchMatrix, transpose_mul_rkSketchMatrix]; ext (r | k)
  · simp only [Pi.sub_apply, Sum.elim_inl, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, rekStep_fst, rekZStep_def,
      colVec_apply, div_eq_mul_inv]; ring
  · simp only [Pi.sub_apply, Sum.elim_inr, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, rekStep_snd, rekXStep_def,
      rowVec_apply, div_eq_mul_inv]; ring

/-- Left (`z`) component of `rekBlockStep A b i j (Sum.elim z x)` is `rekZStep A j z`. -/
@[simp, grind =] theorem rekBlockStep_comp_inl (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (j : Fin n) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    rekBlockStep A b i j (Sum.elim z x) ∘ Sum.inl = rekZStep A j z := by
  rw [rekBlockStep_eq_rekStep]; rfl
/-- Right (`x`) component of `rekBlockStep A b i j (Sum.elim z x)`. -/
@[simp, grind =] theorem rekBlockStep_comp_inr (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (j : Fin n) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    rekBlockStep A b i j (Sum.elim z x) ∘ Sum.inr = rekXStep A b i (rekZStep A j z) x := by
  rw [rekBlockStep_eq_rekStep]; rfl

end SaddlePointEmbedding

/-! ### 3. Block-Diagonal SAP Symmetry Obstruction and Non-Realizability of REK -/

section SymmetryObstruction

private lemma emb_inv_fromBlocks_zero {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {B₁ : Matrix α α ℝ} {B₂ : Matrix β β ℝ} (hB₁ : IsUnit B₁) (hB₂ : IsUnit B₂) :
    (Matrix.fromBlocks B₁ (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) B₂)⁻¹ =
      Matrix.fromBlocks B₁⁻¹ 0 0 B₂⁻¹ := by
  have hd₁ : IsUnit B₁.det := (Matrix.isUnit_iff_isUnit_det B₁).mp hB₁
  have hd₂ : IsUnit B₂.det := (Matrix.isUnit_iff_isUnit_det B₂).mp hB₂
  refine Matrix.inv_eq_left_inv ?_; rw [Matrix.fromBlocks_multiply]
  simp [Matrix.nonsing_inv_mul B₁ hd₁, Matrix.nonsing_inv_mul B₂ hd₂, Matrix.fromBlocks_one]
private lemma emb_isSymm_fromBlocks_zero {α β : Type*} {B₁ : Matrix α α ℝ} {B₂ : Matrix β β ℝ}
    (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm) :
    (Matrix.fromBlocks B₁ (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) B₂).IsSymm := by
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, h₁.eq, h₂.eq]; simp
private lemma emb_mulVec_const_iff_eq_zero {α β : Type*} [Fintype β] (K : Matrix α β ℝ) :
    (∀ u₁ u₂ : β → ℝ, K *ᵥ u₁ = K *ᵥ u₂) ↔ K = 0 := by
  classical
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ by simpa using congrFun (h (Pi.single j 1) 0) i,
    fun h ↦ by simp [h]⟩

/-- **Block-diagonal SAP coupling equivalence**: for any linear system `(M, c)` on `Fin m ⊕ Fin n`,
any sketch `S`, and any block-diagonal SPD metric `Matrix.fromBlocks B₁ 0 0 B₂`, the `z`-update is
independent of `x` iff the `x`-update is independent of `z`. -/
theorem sapStep_x_indep_of_z_iff_z_indep_of_x {m n : ℕ} {κ q : Type*} [Fintype κ] [Fintype q]
    (M : Matrix κ (Fin m ⊕ Fin n) ℝ) (c : κ → ℝ)
    {B₁ : Matrix (Fin m) (Fin m) ℝ} {B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (S : Matrix κ q ℝ) :
    (∀ (z : Fin m → ℝ) (x₁ x₂ : Fin n → ℝ),
        sapStep M c (Matrix.fromBlocks B₁ 0 0 B₂) S (Sum.elim z x₁) ∘ Sum.inl =
          sapStep M c (Matrix.fromBlocks B₁ 0 0 B₂) S (Sum.elim z x₂) ∘ Sum.inl) ↔
      (∀ (z₁ z₂ : Fin m → ℝ) (x : Fin n → ℝ),
        sapStep M c (Matrix.fromBlocks B₁ 0 0 B₂) S (Sum.elim z₁ x) ∘ Sum.inr =
          sapStep M c (Matrix.fromBlocks B₁ 0 0 B₂) S (Sum.elim z₂ x) ∘ Sum.inr) := by
  let B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks B₁ 0 0 B₂
  have hB_symm : B.IsSymm :=
    emb_isSymm_fromBlocks_zero hB₁.isHermitian.isSymm hB₂.isHermitian.isSymm
  let Z : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := sapZ M B S
  have hZ_symm : Zᵀ = Z := (isSymm_sapZ hB_symm M S).eq
  let Z₁₁ : Matrix (Fin m) (Fin m) ℝ := Z.toBlocks₁₁
  let Z₁₂ : Matrix (Fin m) (Fin n) ℝ := Z.toBlocks₁₂
  let Z₂₂ : Matrix (Fin n) (Fin n) ℝ := Z.toBlocks₂₂
  have hZ₂₁ : Z.toBlocks₂₁ = Z₁₂ᵀ :=
    Matrix.ext fun j i ↦ (congrArg (fun X ↦ X (Sum.inr j) (Sum.inl i)) hZ_symm).symm
  have hZ_blocks : Z = Matrix.fromBlocks Z₁₁ Z₁₂ Z₁₂ᵀ Z₂₂ := by
    simpa only [Z₁₁, Z₁₂, Z₂₂, hZ₂₁] using (Matrix.fromBlocks_toBlocks Z).symm
  have hBZ : B⁻¹ * Z = Matrix.fromBlocks (B₁⁻¹ * Z₁₁) (B₁⁻¹ * Z₁₂)
      (B₂⁻¹ * Z₁₂ᵀ) (B₂⁻¹ * Z₂₂) := by
    rw [emb_inv_fromBlocks_zero hB₁.isUnit hB₂.isUnit, hZ_blocks, Matrix.fromBlocks_multiply]; simp
  let v₀ : Fin m ⊕ Fin n → ℝ := (B⁻¹ * Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ) *ᵥ c
  have hinl : ∀ (z : Fin m → ℝ) (x : Fin n → ℝ), sapStep M c B S (Sum.elim z x) ∘ Sum.inl =
      z - (B₁⁻¹ * Z₁₁) *ᵥ z - (B₁⁻¹ * Z₁₂) *ᵥ x + (v₀ ∘ Sum.inl) := fun z x ↦ by
    have hc1 : Sum.elim z x ∘ Sum.inl = z := rfl; have hc2 : Sum.elim z x ∘ Sum.inr = x := rfl
    rw [sapStep_eq_sub_inv_sapZ_add M c B S (Sum.elim z x)]
    change (Sum.elim z x - (B⁻¹ * Z) *ᵥ Sum.elim z x + v₀) ∘ Sum.inl = _
    rw [hBZ, Matrix.fromBlocks_mulVec, hc1, hc2]
    ext i; simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Sum.elim_inl]; ring
  have hinr : ∀ (z : Fin m → ℝ) (x : Fin n → ℝ), sapStep M c B S (Sum.elim z x) ∘ Sum.inr =
      x - (B₂⁻¹ * Z₁₂ᵀ) *ᵥ z - (B₂⁻¹ * Z₂₂) *ᵥ x + (v₀ ∘ Sum.inr) := fun z x ↦ by
    have hc1 : Sum.elim z x ∘ Sum.inl = z := rfl; have hc2 : Sum.elim z x ∘ Sum.inr = x := rfl
    rw [sapStep_eq_sub_inv_sapZ_add M c B S (Sum.elim z x)]
    change (Sum.elim z x - (B⁻¹ * Z) *ᵥ Sum.elim z x + v₀) ∘ Sum.inr = _
    rw [hBZ, Matrix.fromBlocks_mulVec, hc1, hc2]
    ext j; simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Sum.elim_inr]; ring
  have hd₁ : IsUnit B₁.det := (Matrix.isUnit_iff_isUnit_det B₁).mp hB₁.isUnit
  have hd₂ : IsUnit B₂.det := (Matrix.isUnit_iff_isUnit_det B₂).mp hB₂.isUnit
  have h1 : (∀ (z : Fin m → ℝ) (x₁ x₂ : Fin n → ℝ), sapStep M c B S (Sum.elim z x₁) ∘ Sum.inl =
      sapStep M c B S (Sum.elim z x₂) ∘ Sum.inl) ↔ B₁⁻¹ * Z₁₂ = 0 := by
    rw [← emb_mulVec_const_iff_eq_zero]
    refine ⟨fun h x₁ x₂ ↦ ?_, fun h z x₁ x₂ ↦ by simp only [hinl, h x₁ x₂]⟩
    have hz := h 0 x₁ x₂; simp only [hinl, Matrix.mulVec_zero, sub_zero, zero_sub] at hz
    ext i; have hi := congrFun hz i; simp only [Pi.add_apply, Pi.neg_apply] at hi; linarith
  have h2 : (∀ (z₁ z₂ : Fin m → ℝ) (x : Fin n → ℝ), sapStep M c B S (Sum.elim z₁ x) ∘ Sum.inr =
      sapStep M c B S (Sum.elim z₂ x) ∘ Sum.inr) ↔ B₂⁻¹ * Z₁₂ᵀ = 0 := by
    rw [← emb_mulVec_const_iff_eq_zero]
    refine ⟨fun h z₁ z₂ ↦ ?_, fun h z₁ z₂ x ↦ by simp only [hinr, h z₁ z₂]⟩
    have hx := h z₁ z₂ 0; simp only [hinr, Matrix.mulVec_zero, sub_zero, zero_sub] at hx
    ext j; have hj := congrFun hx j; simp only [Pi.add_apply, Pi.neg_apply] at hj; linarith
  have h3 : B₁⁻¹ * Z₁₂ = 0 ↔ Z₁₂ = 0 := ⟨fun h ↦ by
    rw [← Matrix.one_mul Z₁₂, ← Matrix.mul_nonsing_inv B₁ hd₁, Matrix.mul_assoc, h,
      Matrix.mul_zero], fun h ↦ by simp [h]⟩
  have h4 : B₂⁻¹ * Z₁₂ᵀ = 0 ↔ Z₁₂ = 0 := ⟨fun h ↦ Matrix.transpose_eq_zero.mp <| by
    rw [← Matrix.one_mul Z₁₂ᵀ, ← Matrix.mul_nonsing_inv B₂ hd₂, Matrix.mul_assoc, h,
      Matrix.mul_zero], fun h ↦ by simp [h]⟩
  exact h1.trans (h3.trans (h4.symm.trans h2.symm))

/-- **Symmetry obstruction on the REK saddle-point embedding**: for any sketch `S` and
block-diagonal SPD weight `Matrix.fromBlocks B₁ 0 0 B₂` on `(rekEmbedMatrix A, rekEmbedRhs b)`, if
the `z`-update is independent of `x`, then the `x`-update is also independent of `z`. -/
theorem sapStep_x_indep_of_z_of_z_indep_of_x {m n : ℕ} {q : Type*} [Fintype q]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {B₁ : Matrix (Fin m) (Fin m) ℝ} {B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (S : Matrix (Fin n ⊕ Fin m) q ℝ)
    (hz : ∀ (z : Fin m → ℝ) (x₁ x₂ : Fin n → ℝ),
      sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S
          (Sum.elim z x₁) ∘ Sum.inl =
        sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S
          (Sum.elim z x₂) ∘ Sum.inl) :
    ∀ (z₁ z₂ : Fin m → ℝ) (x : Fin n → ℝ),
      sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S
          (Sum.elim z₁ x) ∘ Sum.inr =
        sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S
          (Sum.elim z₂ x) ∘ Sum.inr :=
  (sapStep_x_indep_of_z_iff_z_indep_of_x (rekEmbedMatrix A) (rekEmbedRhs b) hB₁ hB₂ S).mp hz

/-- Exact characterization of when `rekZStep A j z i` depends nontrivially on `z`. -/
theorem exists_rekZStep_apply_ne_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) :
    (∃ z : Fin m → ℝ, rekZStep A j z i ≠ 0) ↔
      ¬ (colVec A j ≠ 0 ∧ ∀ r : Fin m, r ≠ i → A r j = 0) := by
  constructor
  · rintro ⟨z, hz⟩ ⟨hj, hsupp⟩; apply hz
    have hdot_z : colVec A j ⬝ᵥ z = A i j * z i := by
      rw [dotProduct, Finset.sum_eq_single i]
      · rfl
      · intro r _ hri; simp [colVec_apply, hsupp r hri]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hdot_self : colVec A j ⬝ᵥ colVec A j = (A i j) ^ 2 := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp [colVec_apply, sq]
      · intro r _ hri; simp [colVec_apply, hsupp r hri]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have haij : A i j ≠ 0 := fun h0 ↦
      Matrix.dotProduct_self_ne_zero_iff.mpr hj (by simp [hdot_self, h0])
    rw [rekZStep_def]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, colVec_apply, hdot_z, hdot_self]
    field_simp [haij]; ring
  · intro hnot
    by_cases hj : colVec A j = 0
    · refine ⟨Pi.single i 1, ?_⟩; rw [rekZStep_def]; simp [hj]
    · push Not at hnot; obtain ⟨r, hri, harj⟩ := hnot hj
      by_cases haij : A i j = 0
      · refine ⟨Pi.single i 1, ?_⟩
        have hdot : colVec A j ⬝ᵥ Pi.single i (1 : ℝ) = 0 := by
          rw [dotProduct_single, mul_one, colVec_apply, haij]
        rw [rekZStep_def]; simp [hdot]
      · refine ⟨Pi.single r 1, ?_⟩
        have hjj : colVec A j ⬝ᵥ colVec A j ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hj
        have hdot : colVec A j ⬝ᵥ Pi.single r (1 : ℝ) = A r j := by
          rw [dotProduct_single, mul_one, colVec_apply]
        rw [rekZStep_def]
        simp only [Pi.sub_apply, Pi.single_eq_of_ne hri.symm, Pi.smul_apply, smul_eq_mul,
          colVec_apply, hdot, zero_sub, neg_ne_zero]
        exact mul_ne_zero (div_ne_zero harj hjj) haij

/-- **Non-realizability of REK as a block-diagonal SAP step**: whenever `rowVec A i ≠ 0` and
`¬ (colVec A j ≠ 0 ∧ ∀ r ≠ i, A r j = 0)`, no finite sketch `S` and block-diagonal SPD weight
`Matrix.fromBlocks B₁ 0 0 B₂` can realize `rekBlockStep A b i j` as `sapStep` on
`(rekEmbedMatrix A, rekEmbedRhs b)`. -/
theorem rekBlockStep_not_sapStep_fromBlocks.{u} {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) {i : Fin m} {j : Fin n} (hi : rowVec A i ≠ 0)
    (hj : ¬ (colVec A j ≠ 0 ∧ ∀ r : Fin m, r ≠ i → A r j = 0)) :
    ¬ ∃ (q : Type u) (_ : Fintype q) (B₁ : Matrix (Fin m) (Fin m) ℝ)
        (B₂ : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n ⊕ Fin m) q ℝ),
        B₁.PosDef ∧ B₂.PosDef ∧
        ∀ y : Fin m ⊕ Fin n → ℝ, rekBlockStep A b i j y =
          sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S y := by
  rintro ⟨q, hfq, B₁, B₂, S, hB₁, hB₂, heq⟩
  have hz_indep : ∀ (z : Fin m → ℝ) (x₁ x₂ : Fin n → ℝ),
      sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S
          (Sum.elim z x₁) ∘ Sum.inl =
        sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S
          (Sum.elim z x₂) ∘ Sum.inl := fun z x₁ x₂ ↦ by
    rw [← heq (Sum.elim z x₁), ← heq (Sum.elim z x₂), rekBlockStep_comp_inl, rekBlockStep_comp_inl]
  have hx_indep := sapStep_x_indep_of_z_of_z_indep_of_x A b hB₁ hB₂ S hz_indep
  obtain ⟨z, hz_ne⟩ := (exists_rekZStep_apply_ne_zero_iff A i j).mpr hj
  have hxeq := hx_indep z 0 0
  rw [← heq (Sum.elim z 0), ← heq (Sum.elim 0 0), rekBlockStep_comp_inr,
    rekBlockStep_comp_inr] at hxeq
  have hz0 : rekZStep A j 0 = 0 := by rw [rekZStep_def]; simp
  rw [hz0] at hxeq
  have hii : rowVec A i ⬝ᵥ rowVec A i ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hi
  obtain ⟨k, hk⟩ : ∃ k : Fin n, rowVec A i k ≠ 0 := Function.ne_iff.mp hi
  have hkeq := congrFun hxeq k
  simp only [rekXStep_def, dotProduct_zero, zero_sub, Pi.zero_apply, add_zero, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, neg_div] at hkeq
  have hscalar : (-b i + rekZStep A j z i) / (rowVec A i ⬝ᵥ rowVec A i) =
      -(b i / (rowVec A i ⬝ᵥ rowVec A i)) := mul_right_cancel₀ hk (by linarith)
  have hmul := congrArg (· * (rowVec A i ⬝ᵥ rowVec A i)) hscalar
  rw [div_mul_cancel₀ _ hii, neg_mul, div_mul_cancel₀ _ hii] at hmul
  exact hz_ne (by linarith)

/-- Off-diagonal non-realizability corollary when `rowVec A i ≠ 0` and `A r j ≠ 0` for `r ≠ i`. -/
theorem rekBlockStep_not_sapStep_fromBlocks_of_ne.{u} {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) {i r : Fin m} {j : Fin n} (hi : rowVec A i ≠ 0) (hri : r ≠ i)
    (harj : A r j ≠ 0) :
    ¬ ∃ (q : Type u) (_ : Fintype q) (B₁ : Matrix (Fin m) (Fin m) ℝ)
        (B₂ : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n ⊕ Fin m) q ℝ),
        B₁.PosDef ∧ B₂.PosDef ∧
        ∀ y : Fin m ⊕ Fin n → ℝ, rekBlockStep A b i j y =
          sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S y :=
  rekBlockStep_not_sapStep_fromBlocks b hi fun ⟨_, hsupp⟩ ↦ harj (hsupp r hri)

end SymmetryObstruction

/-! ### 4. The SAP-REK($\epsilon$) Family, $2 \times 2$ Reduction, and $\epsilon \to 0^+$ Limit -/

section SapRekAndLimit

/-- Two-column block-diagonal sketching matrix `S = [I_{:j}, 0; 0, I_{:i}]` of SAP-REK. -/
def sapRekSketch (n m : ℕ) (i : Fin m) (j : Fin n) :
    Matrix (Fin n ⊕ Fin m) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (rkSketchMatrix n j) 0 0 (rkSketchMatrix m i)
/-- Definitional formula for `sapRekSketch`. -/
theorem sapRekSketch_def (n m : ℕ) (i : Fin m) (j : Fin n) :
    sapRekSketch n m i j = Matrix.fromBlocks (rkSketchMatrix n j) 0 0 (rkSketchMatrix m i) := rfl

/-- Block-diagonal projection metric `B_ε = [I_m, 0; 0, ε I_n]` of SAP-REK($\epsilon$). -/
def sapRekMetric (m n : ℕ) (ε : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 0 (ε • 1)
/-- Definitional formula for `sapRekMetric`. -/
theorem sapRekMetric_def (m n : ℕ) (ε : ℝ) :
    sapRekMetric m n ε = Matrix.fromBlocks 1 0 0 (ε • 1) := rfl
/-- `sapRekMetric m n ε` is symmetric for every `ε : ℝ`. -/
theorem isSymm_sapRekMetric (m n : ℕ) (ε : ℝ) : (sapRekMetric m n ε).IsSymm :=
  sapRekMetric_def m n ε ▸ emb_isSymm_fromBlocks_zero Matrix.isSymm_one (Matrix.isSymm_one.smul ε)
/-- `sapRekMetric m n ε` is Hermitian for every `ε : ℝ`. -/
theorem isHermitian_sapRekMetric (m n : ℕ) (ε : ℝ) : (sapRekMetric m n ε).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_sapRekMetric m n ε)
/-- For `0 ≤ ε`, `sapRekMetric m n ε` is positive semidefinite. -/
theorem posSemidef_sapRekMetric {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    (sapRekMetric m n ε).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_sapRekMetric m n ε) fun y ↦ ?_
  have hy : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := by ext (i | j) <;> rfl
  rw [star_trivial, hy, ← bNormSq_def, sapRekMetric_def, bNormSq_fromBlocks_one_smul_one]
  exact add_nonneg (emb_dotProduct_self_nonneg _) (mul_nonneg hε (emb_dotProduct_self_nonneg _))

/-- For `0 < ε`, `sapRekMetric m n ε` is positive definite. -/
theorem posDef_sapRekMetric {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (sapRekMetric m n ε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_sapRekMetric m n ε) fun y hy ↦ ?_
  have hsum : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := by ext (i | j) <;> rfl
  rw [star_trivial, hsum, ← bNormSq_def, sapRekMetric_def, bNormSq_fromBlocks_one_smul_one]
  have h1 := emb_dotProduct_self_nonneg (y ∘ Sum.inl)
  have h2 := emb_dotProduct_self_nonneg (y ∘ Sum.inr)
  by_cases hy1 : y ∘ Sum.inl = 0
  · have hy2 : y ∘ Sum.inr ≠ 0 := fun h0 ↦ hy (by rw [hsum, hy1, h0]; ext (i | j) <;> rfl)
    exact add_pos_of_nonneg_of_pos h1
      (mul_pos hε (lt_of_le_of_ne h2 (Ne.symm (Matrix.dotProduct_self_ne_zero_iff.mpr hy2))))
  · have h1pos := lt_of_le_of_ne h1 (Ne.symm (Matrix.dotProduct_self_ne_zero_iff.mpr hy1))
    exact add_pos_of_pos_of_nonneg h1pos (mul_nonneg hε.le h2)

/-- Nonsingular inverse of `sapRekMetric m n ε` for `ε ≠ 0`. -/
theorem inv_sapRekMetric {m n : ℕ} {ε : ℝ} (hε : ε ≠ 0) :
    (sapRekMetric m n ε)⁻¹ = Matrix.fromBlocks 1 0 0 (ε⁻¹ • 1) := by
  refine Matrix.inv_eq_left_inv ?_; rw [sapRekMetric_def, Matrix.fromBlocks_multiply]
  ext (i | j) (k | l) <;> simp [hε, Matrix.one_apply]
/-- Squared `B_ε`-norm of a stacked vector `Sum.elim z x`. -/
@[simp, grind =] theorem bNormSq_sapRekMetric (m n : ℕ) (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    bNormSq (sapRekMetric m n ε) (Sum.elim z x) = (z ⬝ᵥ z) + ε * (x ⬝ᵥ x) := by
  rw [sapRekMetric_def, bNormSq_fromBlocks_one_smul_one]
/-- Squared `B_ε`-norm error relative to `rekEmbedOpt A b`. -/
theorem bNormSq_sapRekMetric_sub_opt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    bNormSq (sapRekMetric m n ε) (Sum.elim z x - rekEmbedOpt A b) =
      (z - orthResidual A b) ⬝ᵥ (z - orthResidual A b) +
        ε * ((x - leastSquaresSol A b) ⬝ᵥ (x - leastSquaresSol A b)) := by
  have hsub : Sum.elim z x - rekEmbedOpt A b =
      Sum.elim (z - orthResidual A b) (x - leastSquaresSol A b) := by ext (i | j) <;> rfl
  rw [hsub, bNormSq_sapRekMetric]

private local instance emb_instNonUnitalCFC {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical infer_instance

/-- Continuous-functional-calculus square root of `sapRekMetric m n ε` for `0 ≤ ε`. -/
theorem sqrt_sapRekMetric_of_nonneg {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    CFC.sqrt (sapRekMetric m n ε) = Matrix.fromBlocks 1 0 0 (Real.sqrt ε • 1) := by
  let R : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 0 (Real.sqrt ε • 1)
  have hR_nn : 0 ≤ R := (posSemidef_sapRekMetric (Real.sqrt_nonneg ε)).nonneg
  have hB_nn : 0 ≤ sapRekMetric m n ε := (posSemidef_sapRekMetric hε).nonneg
  refine (CFC.sqrt_eq_iff (sapRekMetric m n ε) R hB_nn hR_nn).mpr ?_
  dsimp only [R]; rw [sapRekMetric_def, Matrix.fromBlocks_multiply]
  simp [smul_smul, Real.mul_self_sqrt hε]
/-- Matrix square root `CFC.sqrt (sapRekMetric m n ε)` for `0 < ε`. -/
theorem sqrt_sapRekMetric {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    CFC.sqrt (sapRekMetric m n ε) = Matrix.fromBlocks 1 0 0 (Real.sqrt ε • 1) :=
  sqrt_sapRekMetric_of_nonneg hε.le
/-- Inverse matrix square root `(CFC.sqrt (sapRekMetric m n ε))⁻¹` for `0 < ε`. -/
theorem inv_sqrt_sapRekMetric {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (CFC.sqrt (sapRekMetric m n ε))⁻¹ = Matrix.fromBlocks 1 0 0 ((Real.sqrt ε)⁻¹ • 1) := by
  rw [sqrt_sapRekMetric hε, ← sapRekMetric_def]; exact inv_sapRekMetric (Real.sqrt_pos.mpr hε).ne'
/-- At `ε = 0` on a nonempty column space `[NeZero n]`, `sapRekMetric m n 0` is singular. -/
theorem not_isUnit_sapRekMetric_zero (m n : ℕ) [NeZero n] : ¬ IsUnit (sapRekMetric m n 0) := by
  rw [Matrix.isUnit_iff_isUnit_det, sapRekMetric_def, zero_smul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, Matrix.det_zero]; exact not_isUnit_zero
/-- Any nonzero matrix `A : Matrix (Fin m) (Fin n) ℝ` has `0 < m`. -/
theorem pos_rows_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact False.elim (hA (Matrix.ext fun i ↦ Fin.elim0 i))
  · exact hm

/-- The SAP-REK($\epsilon$) row-sampling weights sum to `1` in `ℝ≥0∞` (`0 < m`, `0 < ε`). -/
theorem sum_ofReal_sapRekRowProb_eq_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ}
    (hm : 0 < m) (hε : 0 < ε) :
    (∑ i : Fin m, ENNReal.ofReal
      ((1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) / ((m : ℝ) + ε⁻¹ * frobNormSq A))) = 1 := by
  have hden_pos : 0 < (m : ℝ) + ε⁻¹ * frobNormSq A := add_pos_of_pos_of_nonneg
    (Nat.cast_pos.mpr hm) (mul_nonneg (inv_nonneg.mpr hε.le) (frobNormSq_nonneg A))
  have hnum_nn : ∀ i : Fin m, 0 ≤ 1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i) := fun i ↦
    add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hε.le) (emb_dotProduct_self_nonneg _))
  have hsum_num : (∑ i : Fin m, (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i))) =
      (m : ℝ) + ε⁻¹ * frobNormSq A := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_rowVec_dotProduct_eq_frobNormSq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hnum_nn i) hden_pos.le,
    ← Finset.sum_div, hsum_num, div_self hden_pos.ne', ENNReal.ofReal_one]

/-- SAP-REK($\epsilon$) row-sampling `PMF` on `Fin m` (`0 < m`, `0 < ε`). -/
noncomputable def sapRekRowPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hm : 0 < m)
    (hε : 0 < ε) : PMF (Fin m) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal
      ((1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) / ((m : ℝ) + ε⁻¹ * frobNormSq A)))
    (sum_ofReal_sapRekRowProb_eq_one A hm hε)
/-- Definitional formula for `sapRekRowPMF`. -/
theorem sapRekRowPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hm : 0 < m)
    (hε : 0 < ε) : sapRekRowPMF A ε hm hε = PMF.ofFintype (fun i ↦ ENNReal.ofReal
      ((1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) / ((m : ℝ) + ε⁻¹ * frobNormSq A)))
      (sum_ofReal_sapRekRowProb_eq_one A hm hε) := rfl
/-- Evaluation of `sapRekRowPMF` in `ℝ≥0∞`. -/
@[simp, grind =] theorem sapRekRowPMF_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (hm : 0 < m) (hε : 0 < ε) (i : Fin m) : sapRekRowPMF A ε hm hε i = ENNReal.ofReal
      ((1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) / ((m : ℝ) + ε⁻¹ * frobNormSq A)) := rfl
/-- Real probability mass `(sapRekRowPMF A ε hm hε i).toReal`. -/
@[grind =] theorem sapRekRowPMF_toReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (hm : 0 < m) (hε : 0 < ε) (i : Fin m) : (sapRekRowPMF A ε hm hε i).toReal =
      (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) / ((m : ℝ) + ε⁻¹ * frobNormSq A) :=
  ENNReal.toReal_ofReal <| div_nonneg
    (add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hε.le) (emb_dotProduct_self_nonneg _)))
    (add_nonneg (Nat.cast_nonneg m) (mul_nonneg (inv_nonneg.mpr hε.le) (frobNormSq_nonneg A)))

/-- Independent row-column product sampling law on `Fin m × Fin n` for SAP-REK($\epsilon$). -/
noncomputable def sapRekPairPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hA : A ≠ 0)
    (hε : 0 < ε) : PMF (Fin m × Fin n) :=
  (sapRekRowPMF A ε (pos_rows_of_ne_zero hA) hε).bind fun i ↦ (rekColPMF A hA).map (i, ·)
/-- Definitional formula for `sapRekPairPMF`. -/
theorem sapRekPairPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hA : A ≠ 0)
    (hε : 0 < ε) : sapRekPairPMF A ε hA hε =
      (sapRekRowPMF A ε (pos_rows_of_ne_zero hA) hε).bind fun i ↦ (rekColPMF A hA).map (i, ·) :=
  rfl
/-- Product mass identity for `sapRekPairPMF` in `ℝ≥0∞`. -/
@[simp, grind =] theorem sapRekPairPMF_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (hA : A ≠ 0) (hε : 0 < ε) (p : Fin m × Fin n) : sapRekPairPMF A ε hA hε p =
      sapRekRowPMF A ε (pos_rows_of_ne_zero hA) hε p.1 * rekColPMF A hA p.2 := by
  rcases p with ⟨i, j⟩; rw [sapRekPairPMF_def, PMF.bind_apply, tsum_fintype]
  refine (Finset.sum_eq_single i (fun i' _ hi' ↦ ?_) (by simp)).trans ?_
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero fun b _ ↦ by simp [hi'.symm], mul_zero]
  · congr 1; rw [PMF.map_apply, tsum_fintype]
    exact (Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'.symm]) (by simp)).trans (by simp)
/-- Real product mass formula for `sapRekPairPMF`. -/
@[grind =] theorem sapRekPairPMF_toReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (hA : A ≠ 0) (hε : 0 < ε) (p : Fin m × Fin n) : (sapRekPairPMF A ε hA hε p).toReal =
      (sapRekRowPMF A ε (pos_rows_of_ne_zero hA) hε p.1).toReal *
        (rekColPMF A hA p.2).toReal := by rw [sapRekPairPMF_apply, ENNReal.toReal_mul]

/-- As `ε → 0⁺`, the SAP-REK row-sampling weight converges to `(rkRowPMF A hA i).toReal`. -/
theorem tendsto_sapRekRowProb_nhdsWithin_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (i : Fin m) :
    Tendsto (fun ε : ℝ ↦ (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) / ((m : ℝ) + ε⁻¹ * frobNormSq A))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rkRowPMF A hA i).toReal) := by
  have hF : frobNormSq A ≠ 0 := (frobNormSq_pos_iff.mpr hA).ne'
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (ε + rowVec A i ⬝ᵥ rowVec A i) / (ε * (m : ℝ) + frobNormSq A)) 0 :=
    (continuousAt_id.add continuousAt_const).div
      ((continuousAt_id.mul continuousAt_const).add continuousAt_const) (by simp [hF])
  have h0 : ((0 : ℝ) + rowVec A i ⬝ᵥ rowVec A i) / ((0 : ℝ) * (m : ℝ) + frobNormSq A) =
      (rkRowPMF A hA i).toReal := by rw [rkRowPMF_toReal]; simp
  refine (h0 ▸ tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto).congr'
    (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε ↦ ?_))
  have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
  have hden : (m : ℝ) + ε⁻¹ * frobNormSq A ≠ 0 := (add_pos_of_pos_of_nonneg
    (Nat.cast_pos.mpr (pos_rows_of_ne_zero hA))
    (mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp hε).le) (frobNormSq_nonneg A))).ne'
  have hmul : ε * ((m : ℝ) + ε⁻¹ * frobNormSq A) = ε * (m : ℝ) + frobNormSq A := by
    field_simp [hε0]
  have hden2 : ε * (m : ℝ) + frobNormSq A ≠ 0 := hmul ▸ mul_ne_zero hε0 hden
  field_simp [hε0, hden, hden2]

/-- As `ε → 0⁺`, `(sapRekRowPMF A ε hm hε i).toReal` converges to `(rkRowPMF A hA i).toReal`. -/
theorem tendsto_sapRekRowPMF_nhdsWithin_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (hm : 0 < m) (i : Fin m) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then (sapRekRowPMF A ε hm hε i).toReal else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rkRowPMF A hA i).toReal) :=
  (tendsto_sapRekRowProb_nhdsWithin_zero hA i).congr' <| eventuallyEq_nhdsWithin_iff.mpr <|
    Eventually.of_forall fun ε hε ↦ by
      have hpos : 0 < ε := Set.mem_Ioi.mp hε; simp only [hpos, ↓reduceDIte, sapRekRowPMF_toReal]

/-- As `ε → 0⁺`, `(sapRekPairPMF A ε hA hε p).toReal` converges to `(rekPairPMF A hA p).toReal`. -/
theorem tendsto_sapRekPairPMF_nhdsWithin_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (p : Fin m × Fin n) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then (sapRekPairPMF A ε hA hε p).toReal else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rekPairPMF A hA p).toReal) := by
  rw [rekPairPMF_toReal]
  exact ((tendsto_sapRekRowPMF_nhdsWithin_zero hA (pos_rows_of_ne_zero hA) p.1).mul_const
    (rekColPMF A hA p.2).toReal).congr' <| eventuallyEq_nhdsWithin_iff.mpr <|
    Eventually.of_forall fun ε hε ↦ by
      have hpos : 0 < ε := Set.mem_Ioi.mp hε; simp only [hpos, ↓reduceDIte, sapRekPairPMF_toReal]

/-- Single iteration of SAP-REK($\epsilon$) on `Fin m ⊕ Fin n → ℝ` for row `i` and column `j`. -/
noncomputable def sapRekStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ε : ℝ)
    (i : Fin m) (j : Fin n) (y : Fin m ⊕ Fin n → ℝ) : Fin m ⊕ Fin n → ℝ :=
  sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (sapRekMetric m n ε) (sapRekSketch n m i j) y
/-- Definitional formula for `sapRekStep`. -/
theorem sapRekStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ε : ℝ)
    (i : Fin m) (j : Fin n) (y : Fin m ⊕ Fin n → ℝ) :
    sapRekStep A b ε i j y =
      sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (sapRekMetric m n ε) (sapRekSketch n m i j) y :=
  rfl

/-- Random SAP-REK($\epsilon$) trajectory driven by a sequence of row-column index pairs
`ij : ℕ → Ω → Fin m × Fin n`. -/
noncomputable def sapRekIter {Ω : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ε : ℝ) (ij : ℕ → Ω → Fin m × Fin n) (y₀ : Fin m ⊕ Fin n → ℝ) :
    ℕ → Ω → Fin m ⊕ Fin n → ℝ :=
  sapIter (rekEmbedMatrix A) (rekEmbedRhs b) (sapRekMetric m n ε)
    (fun k ω ↦ sapRekSketch n m (ij k ω).1 (ij k ω).2) y₀
/-- Definitional formula for `sapRekIter`. -/
theorem sapRekIter_def {Ω : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ε : ℝ) (ij : ℕ → Ω → Fin m × Fin n) (y₀ : Fin m ⊕ Fin n → ℝ) :
    sapRekIter A b ε ij y₀ = sapIter (rekEmbedMatrix A) (rekEmbedRhs b) (sapRekMetric m n ε)
      (fun k ω ↦ sapRekSketch n m (ij k ω).1 (ij k ω).2) y₀ := rfl
/-- Initial iterate of `sapRekIter` is `y₀`. -/
@[simp, grind =] theorem sapRekIter_zero {Ω : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (ij : ℕ → Ω → Fin m × Fin n) (y₀ : Fin m ⊕ Fin n → ℝ) (ω : Ω) :
    sapRekIter A b ε ij y₀ 0 ω = y₀ := rfl
/-- Recursive step formula for `sapRekIter` in terms of `sapRekStep`. -/
@[simp, grind =] theorem sapRekIter_succ {Ω : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (ij : ℕ → Ω → Fin m × Fin n) (y₀ : Fin m ⊕ Fin n → ℝ) (k : ℕ)
    (ω : Ω) :
    sapRekIter A b ε ij y₀ (k + 1) ω =
      sapRekStep A b ε (ij k ω).1 (ij k ω).2 (sapRekIter A b ε ij y₀ k ω) := rfl

/-- Determinant `‖A_{:j}‖² * (1 + ε⁻¹ * ‖A_{i:}‖²) - A_{ij}²` of the $2 \times 2$ SAP-REK
inner sketched Gram matrix. -/
noncomputable def sapRekGramDet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (i : Fin m)
    (j : Fin n) : ℝ :=
  (colVec A j ⬝ᵥ colVec A j) * (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) - (A i j) ^ 2
/-- Definitional formula for `sapRekGramDet`. -/
theorem sapRekGramDet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (i : Fin m)
    (j : Fin n) :
    sapRekGramDet A ε i j =
      (colVec A j ⬝ᵥ colVec A j) * (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) - (A i j) ^ 2 := rfl

private lemma emb_entry_sq_le_colVec_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : (A i j) ^ 2 ≤ colVec A j ⬝ᵥ colVec A j := by
  simpa [dotProduct, colVec_apply, sq] using Finset.single_le_sum (f := fun r : Fin m ↦ (A r j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
private lemma emb_entry_sq_le_rowVec_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : (A i j) ^ 2 ≤ rowVec A i ⬝ᵥ rowVec A i := by
  simpa [dotProduct, rowVec_apply, sq] using Finset.single_le_sum (f := fun c : Fin n ↦ (A i c) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Whenever `colVec A j ≠ 0` and `0 < ε`, the $2 \times 2$ SAP-REK($\epsilon$) inner Gram
determinant `sapRekGramDet A ε i j` is strictly positive (for every row `i`, zero or nonzero). -/
theorem sapRekGramDet_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (i : Fin m)
    {j : Fin n} (hj : colVec A j ≠ 0) (hε : 0 < ε) :
    0 < sapRekGramDet A ε i j := by
  rw [sapRekGramDet_def]
  have hcol_pos : 0 < colVec A j ⬝ᵥ colVec A j :=
    lt_of_le_of_ne (emb_dotProduct_self_nonneg _)
      (Ne.symm (Matrix.dotProduct_self_ne_zero_iff.mpr hj))
  have hcol_ge : (A i j) ^ 2 ≤ colVec A j ⬝ᵥ colVec A j := emb_entry_sq_le_colVec_dotProduct A i j
  have hrew : (colVec A j ⬝ᵥ colVec A j) * (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) - (A i j) ^ 2 =
      ((colVec A j ⬝ᵥ colVec A j) - (A i j) ^ 2) +
        (colVec A j ⬝ᵥ colVec A j) * (ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) := by ring
  rw [hrew]
  rcases eq_or_ne (A i j) 0 with haij | haij
  · have h1 : 0 < (colVec A j ⬝ᵥ colVec A j) - (A i j) ^ 2 := by simp [haij, hcol_pos]
    exact add_pos_of_pos_of_nonneg h1
      (mul_nonneg hcol_pos.le (mul_nonneg (inv_nonneg.mpr hε.le) (emb_dotProduct_self_nonneg _)))
  · have hrow_pos : 0 < rowVec A i ⬝ᵥ rowVec A i :=
      (sq_pos_of_ne_zero haij).trans_le (emb_entry_sq_le_rowVec_dotProduct A i j)
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hcol_ge)
      (mul_pos hcol_pos (mul_pos (inv_pos.mpr hε) hrow_pos))

private lemma emb_sketched_rekEmbedMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) :
    (sapRekSketch n m i j)ᵀ * rekEmbedMatrix A =
      Matrix.fromBlocks (A * rkSketchMatrix n j)ᵀ 0
        (rkSketchMatrix m i)ᵀ ((rkSketchMatrix m i)ᵀ * A) := by
  have hcolT : (rkSketchMatrix n j)ᵀ * Aᵀ = (A * rkSketchMatrix n j)ᵀ := by
    rw [Matrix.transpose_mul]
  rw [sapRekSketch_def, rekEmbedMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    hcolT]; simp

private lemma emb_transpose_rekEmbedMatrix_mul_sketch {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j =
      Matrix.fromBlocks (A * rkSketchMatrix n j) (rkSketchMatrix m i)
        0 (Aᵀ * rkSketchMatrix m i) := by
  rw [transpose_rekEmbedMatrix, sapRekSketch_def, Matrix.fromBlocks_multiply]; simp

private lemma emb_inv_metric_mul_transpose_mul_sketch {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (i : Fin m) (j : Fin n) :
    (sapRekMetric m n ε)⁻¹ * (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j =
      Matrix.fromBlocks (A * rkSketchMatrix n j) (rkSketchMatrix m i)
        0 (ε⁻¹ • (Aᵀ * rkSketchMatrix m i)) := by
  rw [Matrix.mul_assoc, emb_transpose_rekEmbedMatrix_mul_sketch, inv_sapRekMetric hε,
    Matrix.fromBlocks_multiply]; simp

/-- Exact $2 \times 2$ block formula for the SAP-REK($\epsilon$) inner sketched Gram matrix
`Sᵀ * M * B_ε⁻¹ * Mᵀ * S` (`ε ≠ 0`). -/
theorem sapRekInnerGram_eq_fromBlocks {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (i : Fin m) (j : Fin n) :
    (sapRekSketch n m i j)ᵀ * rekEmbedMatrix A * (sapRekMetric m n ε)⁻¹ *
        (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ colVec A j ⬝ᵥ colVec A j)
        (Matrix.of fun (_ _ : Fin 1) ↦ A i j) (Matrix.of fun (_ _ : Fin 1) ↦ A i j)
        (Matrix.of fun (_ _ : Fin 1) ↦ 1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) := by
  have hassoc : (sapRekSketch n m i j)ᵀ * rekEmbedMatrix A * (sapRekMetric m n ε)⁻¹ *
      (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j =
      ((sapRekSketch n m i j)ᵀ * rekEmbedMatrix A) *
        ((sapRekMetric m n ε)⁻¹ * (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, emb_sketched_rekEmbedMatrix, emb_inv_metric_mul_transpose_mul_sketch A hε i j,
    Matrix.fromBlocks_multiply]
  congr 1
  · simp only [Matrix.zero_mul, add_zero]; ext r c; rw [mul_rkSketchMatrix]
    simp [Matrix.mul_apply, dotProduct, colVec_apply]
  · simp only [Matrix.zero_mul, add_zero]; ext r c; rw [mul_rkSketchMatrix]; simp [Matrix.mul_apply]
  · simp only [Matrix.mul_zero, add_zero]; ext r c; rw [mul_rkSketchMatrix]; simp [Matrix.mul_apply]
  · ext r c; rw [transpose_rkSketchMatrix_mul, transpose_mul_rkSketchMatrix]
    suffices (∑ k : Fin n, A i k * (ε⁻¹ * A i k)) = ε⁻¹ * ∑ k : Fin n, A i k * A i k by
      simpa [Matrix.mul_apply, dotProduct, rowVec_apply] using this
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma emb_pinv_two_by_two_blocks {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b)
      (Matrix.of fun (_ _ : Fin 1) ↦ c) (Matrix.of fun (_ _ : Fin 1) ↦ d)).pinv =
    (a * d - b * c)⁻¹ • Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ d)
      (Matrix.of fun (_ _ : Fin 1) ↦ -b) (Matrix.of fun (_ _ : Fin 1) ↦ -c)
      (Matrix.of fun (_ _ : Fin 1) ↦ a) := by
  let r : ℝ := (a * d - b * c)⁻¹
  have hr : (a * d - b * c) * r = 1 := mul_inv_cancel₀ hdet
  let H := Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b)
    (Matrix.of fun (_ _ : Fin 1) ↦ c) (Matrix.of fun (_ _ : Fin 1) ↦ d)
  let G := r • Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ d)
    (Matrix.of fun (_ _ : Fin 1) ↦ -b) (Matrix.of fun (_ _ : Fin 1) ↦ -c)
    (Matrix.of fun (_ _ : Fin 1) ↦ a)
  have hHG : H * G = 1 := by
    ext (i | i) (j | j) <;>
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [H, G, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul]
      grind
  have hGH : G * H = 1 := by
    ext (i | i) (j | j) <;>
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [H, G, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul]
      grind
  have hunit : IsUnit H := isUnit_iff_exists_inv.mpr ⟨G, hHG⟩
  change H.pinv = G; rw [Matrix.IsUnit.pinv_eq_inv hunit, Matrix.inv_eq_left_inv hGH]

/-- Explicit $2 \times 2$ inverse = Moore–Penrose pseudoinverse of the SAP-REK($\epsilon$) inner
sketched Gram matrix whenever `colVec A j ≠ 0` and `0 < ε`. -/
theorem pinv_sapRekInnerGram {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (i : Fin m)
    {j : Fin n} (hj : colVec A j ≠ 0) (hε : 0 < ε) :
    ((sapRekSketch n m i j)ᵀ * rekEmbedMatrix A * (sapRekMetric m n ε)⁻¹ *
        (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j).pinv =
      (sapRekGramDet A ε i j)⁻¹ • Matrix.fromBlocks
        (Matrix.of fun (_ _ : Fin 1) ↦ 1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i))
        (Matrix.of fun (_ _ : Fin 1) ↦ -A i j) (Matrix.of fun (_ _ : Fin 1) ↦ -A i j)
        (Matrix.of fun (_ _ : Fin 1) ↦ colVec A j ⬝ᵥ colVec A j) := by
  have hdet : (colVec A j ⬝ᵥ colVec A j) * (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) -
      A i j * A i j ≠ 0 := by simpa [sapRekGramDet_def, sq] using (sapRekGramDet_pos i hj hε).ne'
  rw [sapRekInnerGram_eq_fromBlocks A hε.ne' i j, emb_pinv_two_by_two_blocks hdet,
    sapRekGramDet_def, sq]

private lemma emb_mul_fin_one_scalar {κ : Type*} (M : Matrix κ (Fin 1) ℝ) (α : ℝ) :
    M * Matrix.of (fun (_ _ : Fin 1) ↦ α) = α • M := by
  ext r c; rw [Subsingleton.elim c 0]; simp [Matrix.mul_apply, mul_comm]

/-- Explicit coupled block-matrix update formula for `sapRekStep A b ε i j y` when
`colVec A j ≠ 0` and `0 < ε`. -/
theorem sapRekStep_eq_explicit {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) {ε : ℝ}
    (i : Fin m) {j : Fin n} (hj : colVec A j ≠ 0) (hε : 0 < ε) (y : Fin m ⊕ Fin n → ℝ) :
    sapRekStep A b ε i j y =
      y - ((sapRekGramDet A ε i j)⁻¹ • Matrix.fromBlocks
        ((1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) • (A * rkSketchMatrix n j) -
          A i j • rkSketchMatrix m i)
        ((-A i j) • (A * rkSketchMatrix n j) + (colVec A j ⬝ᵥ colVec A j) • rkSketchMatrix m i)
        ((-(ε⁻¹ * A i j)) • (Aᵀ * rkSketchMatrix m i))
        ((ε⁻¹ * (colVec A j ⬝ᵥ colVec A j)) • (Aᵀ * rkSketchMatrix m i))) *ᵥ
      (Matrix.fromBlocks (A * rkSketchMatrix n j)ᵀ 0
          (rkSketchMatrix m i)ᵀ ((rkSketchMatrix m i)ᵀ * A) *ᵥ y -
        Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ b i)) := by
  have hS_res : (sapRekSketch n m i j)ᵀ *ᵥ (rekEmbedMatrix A *ᵥ y - rekEmbedRhs b) =
      Matrix.fromBlocks (A * rkSketchMatrix n j)ᵀ 0
          (rkSketchMatrix m i)ᵀ ((rkSketchMatrix m i)ᵀ * A) *ᵥ y -
        Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ b i) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, emb_sketched_rekEmbedMatrix]; congr 1
    rw [sapRekSketch_def, rekEmbedRhs_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
    have hc1 : Sum.elim (0 : Fin n → ℝ) b ∘ Sum.inl = 0 := rfl
    have hc2 : Sum.elim (0 : Fin n → ℝ) b ∘ Sum.inr = b := rfl
    rw [hc1, hc2, transpose_rkSketchMatrix_mulVec]; ext (c | c) <;> simp
  rw [sapRekStep_def, sapStep_def, ← Matrix.mulVec_mulVec (rekEmbedMatrix A *ᵥ y - rekEmbedRhs b),
    hS_res]
  congr 2
  rw [pinv_sapRekInnerGram i hj hε, emb_inv_metric_mul_transpose_mul_sketch A hε.ne' i j,
    Matrix.mul_smul, Matrix.fromBlocks_multiply]
  congr 2
  · rw [emb_mul_fin_one_scalar, emb_mul_fin_one_scalar, neg_smul, sub_eq_add_neg]
  · rw [emb_mul_fin_one_scalar, emb_mul_fin_one_scalar]
  · simp [emb_mul_fin_one_scalar, smul_smul, mul_comm]
  · simp [emb_mul_fin_one_scalar, smul_smul]

/-- **Main zero-regularization limit theorem**: for every row `i` with `rowVec A i ≠ 0`, every
column `j` with `colVec A j ≠ 0`, and every state `y : Fin m ⊕ Fin n → ℝ`, `sapRekStep A b ε i j y`
converges to `rekBlockStep A b i j y` as `ε → 0⁺`. -/
theorem tendsto_sapRekStep_nhdsWithin_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) {i : Fin m} {j : Fin n} (hi : rowVec A i ≠ 0) (hj : colVec A j ≠ 0)
    (y : Fin m ⊕ Fin n → ℝ) :
    Tendsto (fun ε ↦ sapRekStep A b ε i j y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rekBlockStep A b i j y)) := by
  let z : Fin m → ℝ := y ∘ Sum.inl; let x : Fin n → ℝ := y ∘ Sum.inr
  have hy_eq : y = Sum.elim z x := by ext (r | k) <;> rfl
  rw [hy_eq, rekBlockStep_eq_rekStep]
  have hcol_ne : colVec A j ⬝ᵥ colVec A j ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hj
  have hrow_ne : rowVec A i ⬝ᵥ rowVec A i ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hi
  let c_col : ℝ := colVec A j ⬝ᵥ colVec A j; let c_row : ℝ := rowVec A i ⬝ᵥ rowVec A i
  let r₁ : ℝ := colVec A j ⬝ᵥ z; let r₂ : ℝ := z i + rowVec A i ⬝ᵥ x - b i
  let den : ℝ → ℝ := fun ε ↦ c_col * (ε + c_row) - ε * (A i j) ^ 2
  have hden0 : den 0 = c_col * c_row := by simp [den]
  have hden_ne : den 0 ≠ 0 := hden0 ▸ mul_ne_zero hcol_ne hrow_ne
  have hden_cont : ContinuousAt den 0 :=
    (continuousAt_const.mul (continuousAt_id.add continuousAt_const)).sub
      (continuousAt_id.mul continuousAt_const)
  let F : ℝ → Fin m ⊕ Fin n → ℝ := fun ε ↦ Sum.elim
    (fun r ↦ z r - (((ε + c_row) * A r j - ε * A i j * (if r = i then 1 else 0)) * r₁ +
        (-ε * A i j * A r j + ε * c_col * (if r = i then 1 else 0)) * r₂) / den ε)
    (fun k ↦ x k - ((-A i j * A i k) * r₁ + (c_col * A i k) * r₂) / den ε)
  have hF0 : F 0 = Sum.elim (rekStep A b (i, j) (z, x)).1 (rekStep A b (i, j) (z, x)).2 := by
    ext (r | k)
    · simp only [F, Sum.elim_inl, hden0, zero_add, zero_mul, sub_zero, neg_zero, add_zero,
        rekStep_fst, rekZStep_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, colVec_apply, r₁,
        c_col, c_row]; field_simp [hcol_ne, hrow_ne]
    · simp only [F, Sum.elim_inr, hden0, rekStep_snd, rekXStep_def, rekZStep_def, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, rowVec_apply, colVec_apply, r₁, r₂, c_col, c_row]
      field_simp [hcol_ne, hrow_ne]; ring
  have hF_cont : ContinuousAt F 0 := by
    refine continuousAt_pi.mpr ?_; rintro (r | k)
    · simp only [F, Sum.elim_inl]
      refine continuousAt_const.sub (ContinuousAt.div ?_ hden_cont hden_ne)
      exact (((continuousAt_id.add continuousAt_const).mul continuousAt_const |>.sub
          (continuousAt_id.mul continuousAt_const |>.mul continuousAt_const)).mul
          continuousAt_const).add
        (((continuousAt_id.neg.mul continuousAt_const |>.mul continuousAt_const).add
          (continuousAt_id.mul continuousAt_const |>.mul continuousAt_const)).mul
          continuousAt_const)
    · simp only [F, Sum.elim_inr]
      exact continuousAt_const.sub (continuousAt_const.div hden_cont hden_ne)
  have hF_lim : Tendsto F (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Sum.elim (rekStep A b (i, j) (z, x)).1 (rekStep A b (i, j) (z, x)).2)) :=
    hF0 ▸ tendsto_nhdsWithin_of_tendsto_nhds hF_cont.tendsto
  refine hF_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε_mem ↦ ?_))
  have hε : 0 < ε := Set.mem_Ioi.mp hε_mem; have hε0 : ε ≠ 0 := hε.ne'
  have hdet_ne : sapRekGramDet A ε i j ≠ 0 := (sapRekGramDet_pos i hj hε).ne'
  have hden_eq : den ε = ε * sapRekGramDet A ε i j := by
    dsimp only [den, c_col, c_row]; rw [sapRekGramDet_def]; field_simp [hε0]
  rw [sapRekStep_eq_explicit b i hj hε (Sum.elim z x)]
  have hres_eq : Matrix.fromBlocks (A * rkSketchMatrix n j)ᵀ 0
        (rkSketchMatrix m i)ᵀ ((rkSketchMatrix m i)ᵀ * A) *ᵥ Sum.elim z x -
      Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ b i) = Sum.elim (fun _ ↦ r₁) (fun _ ↦ r₂) := by
    have hc1 : Sum.elim z x ∘ Sum.inl = z := rfl; have hc2 : Sum.elim z x ∘ Sum.inr = x := rfl
    rw [Matrix.fromBlocks_mulVec, hc1, hc2]; ext (c | c)
    · rw [mul_rkSketchMatrix]; simp [Matrix.mulVec, dotProduct, colVec_apply, r₁]
    · rw [← Matrix.mulVec_mulVec, transpose_rkSketchMatrix_mulVec, transpose_rkSketchMatrix_mulVec]
      simp [r₂, Matrix.mulVec, rowVec_apply, dotProduct, add_sub_assoc]
  rw [hres_eq, Matrix.smul_mulVec, Matrix.fromBlocks_mulVec]
  have hd1 : Sum.elim (fun _ : Fin 1 ↦ r₁) (fun _ : Fin 1 ↦ r₂) ∘ Sum.inl = fun _ ↦ r₁ := rfl
  have hd2 : Sum.elim (fun _ : Fin 1 ↦ r₁) (fun _ : Fin 1 ↦ r₂) ∘ Sum.inr = fun _ ↦ r₂ := rfl
  rw [hd1, hd2, mul_rkSketchMatrix, transpose_mul_rkSketchMatrix]; ext (r | k)
  · simp only [F, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      rkSketchMatrix_apply, hden_eq, c_col, c_row]; field_simp [hε0, hdet_ne]
  · simp only [F, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.smul_apply, Matrix.of_apply, hden_eq, c_col]; field_simp [hε0, hdet_ne]

/-- **Single-step row-space invariance for SAP-REK($\epsilon$)**: for every `ε : ℝ`, `i : Fin m`,
`j : Fin n`, and `y : Fin m ⊕ Fin n → ℝ`, `sapRekStep A b ε i j y ∘ Sum.inr - y ∘ Sum.inr` lies in
`Set.range Aᵀ.mulVec`. -/
theorem sapRekStep_inr_sub_mem_range_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (i : Fin m) (j : Fin n) (y : Fin m ⊕ Fin n → ℝ) :
    sapRekStep A b ε i j y ∘ Sum.inr - y ∘ Sum.inr ∈ Set.range Aᵀ.mulVec := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, funext fun k ↦ Fin.elim0 k⟩
  · have : NeZero n := ⟨hn.ne'⟩
    rcases eq_or_ne ε 0 with rfl | hε
    · have hndet := (Matrix.isUnit_iff_isUnit_det _).not.mp (not_isUnit_sapRekMetric_zero m n)
      refine ⟨0, ?_⟩
      rw [sapRekStep_def, sapStep_def, Matrix.nonsing_inv_apply_not_isUnit _ hndet]; simp
    · let G := (sapRekSketch n m i j)ᵀ * rekEmbedMatrix A * (sapRekMetric m n ε)⁻¹ *
        (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j
      let u : Fin 1 ⊕ Fin 1 → ℝ :=
        (G.pinv * (sapRekSketch n m i j)ᵀ) *ᵥ (rekEmbedMatrix A *ᵥ y - rekEmbedRhs b)
      have hstep : sapRekStep A b ε i j y =
          y - ((sapRekMetric m n ε)⁻¹ * (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j) *ᵥ u := by
        rw [sapRekStep_def, sapStep_def]; dsimp only [u, G]
        rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      rw [hstep, emb_inv_metric_mul_transpose_mul_sketch A hε i j, Matrix.fromBlocks_mulVec]
      refine ⟨-(ε⁻¹ • (rkSketchMatrix m i *ᵥ (u ∘ Sum.inr))), ?_⟩
      ext k; simp [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- **Trajectory row-space preservation for SAP-REK($\epsilon$)**: if `x₀ ∈ Set.range Aᵀ.mulVec`,
every iterate `sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr` lies in `Set.range Aᵀ.mulVec`. -/
theorem sapRekIter_inr_mem_range_transpose {Ω : Type*} {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (ε : ℝ) (ij : ℕ → Ω → Fin m × Fin n) (z₀ : Fin m → ℝ) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) (k : ℕ) (ω : Ω) :
    sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr ∈ Set.range Aᵀ.mulVec := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
      rw [sapRekIter_succ]; rcases ih with ⟨u, hu⟩
      rcases sapRekStep_inr_sub_mem_range_transpose A b ε (ij k ω).1 (ij k ω).2
        (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω) with ⟨v, hv⟩
      exact ⟨u + v, by rw [Matrix.mulVec_add, hu, hv]; abel⟩

/-- When `x₀ ∈ Set.range Aᵀ.mulVec`, the `x`-error relative to `leastSquaresSol A b` remains in
`Set.range Aᵀ.mulVec` for every `k` and `ω`. -/
theorem sapRekIter_inr_sub_leastSquaresSol_mem_range_transpose {Ω : Type*} {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (ε : ℝ) (ij : ℕ → Ω → Fin m × Fin n)
    (z₀ : Fin m → ℝ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) (k : ℕ) (ω : Ω) :
    sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr - leastSquaresSol A b ∈
      Set.range Aᵀ.mulVec := by
  rcases sapRekIter_inr_mem_range_transpose b ε ij z₀ hx₀ k ω with ⟨u, hu⟩
  rcases leastSquaresSol_mem_range_transpose A b with ⟨v, hv⟩
  exact ⟨u - v, by rw [Matrix.mulVec_sub, hu, hv]⟩

end SapRekAndLimit

/-! ### 5. Explicit `sapZ` / `sapNormalizedProj` Block Formulas and Limiting Spectrum -/

section NormalizedProjAndRemark

variable {m n : ℕ}

private lemma emb_outer_col_col (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (A * rkSketchMatrix n j) * (A * rkSketchMatrix n j)ᵀ =
      Matrix.vecMulVec (colVec A j) (colVec A j) := by
  ext r s; rw [mul_rkSketchMatrix]; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, colVec_apply]
private lemma emb_outer_col_single (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (A * rkSketchMatrix n j) * (rkSketchMatrix m i)ᵀ =
      Matrix.vecMulVec (colVec A j) (Pi.single i 1) := by
  ext r s; rw [mul_rkSketchMatrix]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, colVec_apply, Pi.single_apply, eq_comm]
private lemma emb_outer_single_col (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rkSketchMatrix m i * (A * rkSketchMatrix n j)ᵀ =
      Matrix.vecMulVec (Pi.single i 1) (colVec A j) := by
  ext r s; rw [mul_rkSketchMatrix]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, colVec_apply, Pi.single_apply]
private lemma emb_outer_single_single (i : Fin m) :
    rkSketchMatrix m i * (rkSketchMatrix m i)ᵀ =
      Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i 1) := by
  ext r s; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply]
private lemma emb_outer_col_row (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (A * rkSketchMatrix n j) * ((rkSketchMatrix m i)ᵀ * A) =
      Matrix.vecMulVec (colVec A j) (rowVec A i) := by
  ext r k; rw [mul_rkSketchMatrix, transpose_rkSketchMatrix_mul]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, colVec_apply, rowVec_apply]
private lemma emb_outer_single_row (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rkSketchMatrix m i * ((rkSketchMatrix m i)ᵀ * A) =
      Matrix.vecMulVec (Pi.single i 1) (rowVec A i) := by
  ext r k; rw [transpose_rkSketchMatrix_mul]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, rowVec_apply, Pi.single_apply]
private lemma emb_outer_row_col (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (Aᵀ * rkSketchMatrix m i) * (A * rkSketchMatrix n j)ᵀ =
      Matrix.vecMulVec (rowVec A i) (colVec A j) := by
  ext k r; rw [transpose_mul_rkSketchMatrix, mul_rkSketchMatrix]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, rowVec_apply, colVec_apply]
private lemma emb_outer_row_single (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (Aᵀ * rkSketchMatrix m i) * (rkSketchMatrix m i)ᵀ =
      Matrix.vecMulVec (rowVec A i) (Pi.single i 1) := by
  ext k r; rw [transpose_mul_rkSketchMatrix]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, rowVec_apply, Pi.single_apply, eq_comm]
private lemma emb_outer_row_row (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (Aᵀ * rkSketchMatrix m i) * ((rkSketchMatrix m i)ᵀ * A) =
      Matrix.vecMulVec (rowVec A i) (rowVec A i) := by
  ext k l; rw [transpose_mul_rkSketchMatrix, transpose_rkSketchMatrix_mul]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, rowVec_apply]

/-- Explicit $2 \times 2$ block formula for `sapZ` of SAP-REK($\epsilon$) when `colVec A j ≠ 0`
and `0 < ε`. -/
theorem sapRekZ_eq_block {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (i : Fin m) {j : Fin n}
    (hj : colVec A j ≠ 0) (hε : 0 < ε) :
    sapZ (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m i j) =
      (sapRekGramDet A ε i j)⁻¹ • Matrix.fromBlocks
        ((1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) • Matrix.vecMulVec (colVec A j) (colVec A j) -
          A i j • Matrix.vecMulVec (colVec A j) (Pi.single i 1) -
          A i j • Matrix.vecMulVec (Pi.single i 1) (colVec A j) +
          (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1))
        ((-A i j) • Matrix.vecMulVec (colVec A j) (rowVec A i) +
          (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (Pi.single i 1) (rowVec A i))
        ((-A i j) • Matrix.vecMulVec (rowVec A i) (colVec A j) +
          (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (rowVec A i) (Pi.single i 1))
        ((colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (rowVec A i) (rowVec A i)) := by
  have hassoc : sapZ (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m i j) =
      (((rekEmbedMatrix A)ᵀ * sapRekSketch n m i j) *
        ((sapRekSketch n m i j)ᵀ * rekEmbedMatrix A * (sapRekMetric m n ε)⁻¹ *
          (rekEmbedMatrix A)ᵀ * sapRekSketch n m i j).pinv) *
      ((sapRekSketch n m i j)ᵀ * rekEmbedMatrix A) := by simp only [sapZ_def, Matrix.mul_assoc]
  rw [hassoc, pinv_sapRekInnerGram i hj hε, emb_transpose_rekEmbedMatrix_mul_sketch,
    emb_sketched_rekEmbedMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  congr 2
  · simp only [emb_mul_fin_one_scalar, Matrix.add_mul, Matrix.smul_mul, neg_smul, Matrix.neg_mul,
      emb_outer_col_col, emb_outer_col_single, emb_outer_single_col, emb_outer_single_single]; abel
  · simp only [emb_mul_fin_one_scalar, Matrix.mul_zero, zero_add, Matrix.add_mul,
      Matrix.smul_mul, emb_outer_col_row, emb_outer_single_row]
  · simp only [emb_mul_fin_one_scalar, Matrix.zero_mul, zero_add, Matrix.smul_mul,
      emb_outer_row_col, emb_outer_row_single]
  · simp only [emb_mul_fin_one_scalar, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      Matrix.smul_mul, emb_outer_row_row]

/-- Explicit $2 \times 2$ block formula for `sapNormalizedProj` of SAP-REK($\epsilon$) when
`colVec A j ≠ 0` and `0 < ε`. -/
theorem sapRekNormalizedProj_eq_block {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (i : Fin m)
    {j : Fin n} (hj : colVec A j ≠ 0) (hε : 0 < ε) :
    sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m i j) =
      (sapRekGramDet A ε i j)⁻¹ • Matrix.fromBlocks
        ((1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) • Matrix.vecMulVec (colVec A j) (colVec A j) -
          A i j • Matrix.vecMulVec (colVec A j) (Pi.single i 1) -
          A i j • Matrix.vecMulVec (Pi.single i 1) (colVec A j) +
          (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1))
        ((Real.sqrt ε)⁻¹ • ((-A i j) • Matrix.vecMulVec (colVec A j) (rowVec A i) +
          (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (Pi.single i 1) (rowVec A i)))
        ((Real.sqrt ε)⁻¹ • ((-A i j) • Matrix.vecMulVec (rowVec A i) (colVec A j) +
          (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (rowVec A i) (Pi.single i 1)))
        ((ε⁻¹ * (colVec A j ⬝ᵥ colVec A j)) • Matrix.vecMulVec (rowVec A i) (rowVec A i)) := by
  have hsq_inv : (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ = ε⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hε.le]
  rw [sapNormalizedProj_def, inv_sqrt_sapRekMetric hε, sapRekZ_eq_block i hj hε,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 2
  · simp
  · simp
  · simp
  · simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, ← mul_assoc, mul_comm _ (Real.sqrt ε)⁻¹, hsq_inv]

/-- Dropping `- (A i j) ^ 2` from `sapRekGramDet A ε i j` yields a Loewner minorant of
`sapNormalizedProj` whenever `colVec A j ≠ 0` and `0 < ε`. -/
theorem posSemidef_sapRekNormalizedProj_sub_droppedDet {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (i : Fin m) {j : Fin n} (hj : colVec A j ≠ 0) (hε : 0 < ε) :
    let P := sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m i j)
    let Δ₀ := (colVec A j ⬝ᵥ colVec A j) * (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i))
    (P - (sapRekGramDet A ε i j / Δ₀) • P).PosSemidef := by
  intro P Δ₀
  have hP := posSemidef_sapNormalizedProj (posDef_sapRekMetric hε) (rekEmbedMatrix A)
    (sapRekSketch n m i j)
  have hΔ_pos := sapRekGramDet_pos i hj hε
  have hΔ_le : sapRekGramDet A ε i j ≤ Δ₀ := by rw [sapRekGramDet_def]; linarith [sq_nonneg (A i j)]
  have hc : 0 ≤ 1 - sapRekGramDet A ε i j / Δ₀ :=
    sub_nonneg.mpr ((div_le_one (hΔ_pos.trans_le hΔ_le)).mpr hΔ_le)
  have hrew : P - (sapRekGramDet A ε i j / Δ₀) • P = (1 - sapRekGramDet A ε i j / Δ₀) • P := by
    rw [sub_smul, one_smul]
  rw [hrew]; exact hP.smul hc

/-- Decoupled $\epsilon \to 0^+$ limit
`[A_{:j} A_{:j}ᵀ / ‖A_{:j}‖², 0; 0, A_{i:}ᵀ A_{i:} / ‖A_{i:}‖²]` of `sapNormalizedProj`. -/
noncomputable def rekLimitProj (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    ((colVec A j ⬝ᵥ colVec A j)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j)) 0 0
    ((rowVec A i ⬝ᵥ rowVec A i)⁻¹ • Matrix.vecMulVec (rowVec A i) (rowVec A i))
/-- Definitional formula for `rekLimitProj`. -/
theorem rekLimitProj_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rekLimitProj A i j = Matrix.fromBlocks
      ((colVec A j ⬝ᵥ colVec A j)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j)) 0 0
      ((rowVec A i ⬝ᵥ rowVec A i)⁻¹ • Matrix.vecMulVec (rowVec A i) (rowVec A i)) := rfl

/-- As `ε → 0⁺`, `sapNormalizedProj` for SAP-REK($\epsilon$) converges to `rekLimitProj A i j`
whenever `rowVec A i ≠ 0` and `colVec A j ≠ 0`. -/
theorem tendsto_sapRekNormalizedProj_nhdsWithin_zero {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m}
    {j : Fin n} (hi : rowVec A i ≠ 0) (hj : colVec A j ≠ 0) :
    Tendsto
      (fun ε ↦ sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m i j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rekLimitProj A i j)) := by
  have hcol_ne : colVec A j ⬝ᵥ colVec A j ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hj
  have hrow_ne : rowVec A i ⬝ᵥ rowVec A i ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hi
  let c_col : ℝ := colVec A j ⬝ᵥ colVec A j; let c_row : ℝ := rowVec A i ⬝ᵥ rowVec A i
  let den : ℝ → ℝ := fun ε ↦ c_col * (ε + c_row) - ε * (A i j) ^ 2
  have hden0 : den 0 = c_col * c_row := by simp [den]
  have hden_ne : den 0 ≠ 0 := hden0 ▸ mul_ne_zero hcol_ne hrow_ne
  have hden_cont : ContinuousAt den 0 :=
    (continuousAt_const.mul (continuousAt_id.add continuousAt_const)).sub
      (continuousAt_id.mul continuousAt_const)
  let N₁₁ : ℝ → Matrix (Fin m) (Fin m) ℝ := fun ε ↦
    (ε + c_row) • Matrix.vecMulVec (colVec A j) (colVec A j) -
      (ε * A i j) • Matrix.vecMulVec (colVec A j) (Pi.single i 1) -
      (ε * A i j) • Matrix.vecMulVec (Pi.single i 1) (colVec A j) +
      (ε * c_col) • Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1)
  let M₁₂ : Matrix (Fin m) (Fin n) ℝ := (-A i j) • Matrix.vecMulVec (colVec A j) (rowVec A i) +
    c_col • Matrix.vecMulVec (Pi.single i 1) (rowVec A i)
  let M₂₁ : Matrix (Fin n) (Fin m) ℝ := (-A i j) • Matrix.vecMulVec (rowVec A i) (colVec A j) +
    c_col • Matrix.vecMulVec (rowVec A i) (Pi.single i 1)
  let M₂₂ : Matrix (Fin n) (Fin n) ℝ := c_col • Matrix.vecMulVec (rowVec A i) (rowVec A i)
  let F : ℝ → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fun ε ↦
    (den ε)⁻¹ • Matrix.fromBlocks (N₁₁ ε) (Real.sqrt ε • M₁₂) (Real.sqrt ε • M₂₁) M₂₂
  have hF0 : F 0 = rekLimitProj A i j := by
    ext (r | k) (s | l)
    · simp only [F, rekLimitProj_def, hden0, N₁₁, zero_add, zero_mul, zero_smul, sub_zero,
        add_zero, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, smul_eq_mul, c_col, c_row]
      field_simp [hcol_ne, hrow_ne]
    · simp [F, rekLimitProj_def]
    · simp [F, rekLimitProj_def]
    · simp only [F, rekLimitProj_def, hden0, M₂₂, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
        smul_eq_mul, c_col, c_row]; field_simp [hcol_ne, hrow_ne]
  have hsqrt_cont : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
  have hF_lim : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (rekLimitProj A i j)) := by
    rw [← hF0]
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.mpr fun a ↦
      tendsto_pi_nhds.mpr fun b ↦ ?_)
    rcases a with r | k <;> rcases b with s | l
    · simp only [F, N₁₁, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
        Matrix.sub_apply, smul_eq_mul]
      exact ContinuousAt.tendsto <| (hden_cont.inv₀ hden_ne).mul <|
        ((((continuousAt_id.add continuousAt_const).mul continuousAt_const).sub
          ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)).sub
          ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)).add
          ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)
    · simp only [F, Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, smul_eq_mul]
      exact ContinuousAt.tendsto <| (hden_cont.inv₀ hden_ne).mul (hsqrt_cont.mul continuousAt_const)
    · simp only [F, Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, smul_eq_mul]
      exact ContinuousAt.tendsto <| (hden_cont.inv₀ hden_ne).mul (hsqrt_cont.mul continuousAt_const)
    · simp only [F, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul]
      exact ContinuousAt.tendsto <| (hden_cont.inv₀ hden_ne).mul continuousAt_const
  refine hF_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε_mem ↦ ?_))
  have hε : 0 < ε := Set.mem_Ioi.mp hε_mem; have hε0 : ε ≠ 0 := hε.ne'
  have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hdet_ne : sapRekGramDet A ε i j ≠ 0 := (sapRekGramDet_pos i hj hε).ne'
  have hden_eq : den ε = ε * sapRekGramDet A ε i j := by
    dsimp only [den, c_col, c_row]; rw [sapRekGramDet_def]; field_simp [hε0]
  rw [sapRekNormalizedProj_eq_block i hj hε]; ext (r | k) (s | l)
  · simp only [F, N₁₁, hden_eq, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
      Matrix.sub_apply, smul_eq_mul, c_col, c_row]; field_simp [hε0, hdet_ne]
  · simp only [F, M₁₂, hden_eq, Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, smul_eq_mul, c_col]
    field_simp [hε0, hdet_ne, hsqrt_ne]; rw [Real.sq_sqrt hε.le]
  · simp only [F, M₂₁, hden_eq, Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, smul_eq_mul, c_col]
    field_simp [hε0, hdet_ne, hsqrt_ne]; rw [Real.sq_sqrt hε.le]
  · simp only [F, M₂₂, hden_eq, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul, c_col]
    field_simp [hε0, hdet_ne]

/-- Under `rekPairPMF A hA` (`A ≠ 0`), the finite-sum expectation of `rekLimitProj A p.1 p.2`
equals `(frobNormSq A)⁻¹ • Matrix.fromBlocks (A * Aᵀ) 0 0 (Aᵀ * A)`. -/
theorem sum_rekPairPMF_rekLimitProj {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    (∑ p : Fin m × Fin n, (rekPairPMF A hA p).toReal • rekLimitProj A p.1 p.2) =
      (frobNormSq A)⁻¹ • Matrix.fromBlocks (A * Aᵀ) 0 0 (Aᵀ * A) := by
  have hF : frobNormSq A ≠ 0 := (frobNormSq_pos_iff.mpr hA).ne'
  have hrow_prob : ∑ i : Fin m, (rkRowPMF A hA i).toReal = 1 := by
    simp_rw [rkRowPMF_toReal, ← Finset.sum_div, sum_rowVec_dotProduct_eq_frobNormSq, div_self hF]
  have hcol_prob : ∑ j : Fin n, (rekColPMF A hA j).toReal = 1 := by
    simp_rw [rekColPMF_toReal, ← Finset.sum_div, sum_colVec_dotProduct_eq_frobNormSq, div_self hF]
  have hcol_sum : (∑ j : Fin n, (rekColPMF A hA j).toReal •
      ((colVec A j ⬝ᵥ colVec A j)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j))) =
      (frobNormSq A)⁻¹ • (A * Aᵀ) := by
    have hterm : ∀ j : Fin n, (rekColPMF A hA j).toReal •
        ((colVec A j ⬝ᵥ colVec A j)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j)) =
        (frobNormSq A)⁻¹ • Matrix.vecMulVec (colVec A j) (colVec A j) := fun j ↦ by
      rw [rekColPMF_toReal, smul_smul]
      by_cases hj : colVec A j = 0
      · simp [hj]
      · have hjj := Matrix.dotProduct_self_ne_zero_iff.mpr hj; congr 1; field_simp [hjj]
    simp_rw [hterm, ← Finset.smul_sum, emb_sum_vecMulVec_colVec]
  have hrow_sum : (∑ i : Fin m, (rkRowPMF A hA i).toReal •
      ((rowVec A i ⬝ᵥ rowVec A i)⁻¹ • Matrix.vecMulVec (rowVec A i) (rowVec A i))) =
      (frobNormSq A)⁻¹ • (Aᵀ * A) := by
    simpa only [sapZ_rk_eq_vecMulVec] using sum_rkRowPMF_sapZ_rk hA
  ext (r | k) (s | l)
  · rw [Fintype.sum_prod_type]
    simp only [Matrix.sum_apply, Matrix.smul_apply, rekLimitProj_def, Matrix.fromBlocks_apply₁₁,
      rekPairPMF_toReal, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hrow_prob,
      one_mul]
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (fun M ↦ M r s) hcol_sum
  · simp [rekLimitProj_def, Matrix.sum_apply]
  · simp [rekLimitProj_def, Matrix.sum_apply]
  · rw [Fintype.sum_prod_type_right]
    simp only [Matrix.sum_apply, Matrix.smul_apply, rekLimitProj_def, Matrix.fromBlocks_apply₂₂,
      rekPairPMF_toReal, smul_eq_mul]
    have hswap : ∀ j : Fin n,
        (∑ i : Fin m, (rkRowPMF A hA i).toReal * (rekColPMF A hA j).toReal *
            ((rowVec A i ⬝ᵥ rowVec A i)⁻¹ * Matrix.vecMulVec (rowVec A i) (rowVec A i) k l)) =
          (rekColPMF A hA j).toReal * ∑ i : Fin m, (rkRowPMF A hA i).toReal *
            ((rowVec A i ⬝ᵥ rowVec A i)⁻¹ * Matrix.vecMulVec (rowVec A i) (rowVec A i) k l) :=
      fun j ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hswap, ← Finset.sum_mul, hcol_prob, one_mul]
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (fun M ↦ M k l) hrow_sum

/-- Bochner expectation of `rekLimitProj` under `(rekPairPMF A hA).toMeasure`. -/
theorem integral_rekPairPMF_rekLimitProj {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    (∫ p, rekLimitProj A p.1 p.2 ∂(rekPairPMF A hA).toMeasure) =
      (frobNormSq A)⁻¹ • Matrix.fromBlocks (A * Aᵀ) 0 0 (Aᵀ * A) := by
  rw [emb_integral_pmf_matrix, sum_rekPairPMF_rekLimitProj hA]

/-- The smallest positive eigenvalue of `∫ p, rekLimitProj A p.1 p.2 ∂(rekPairPMF A hA).toMeasure`
equals `A.minPosSingularValue ^ 2 / frobNormSq A`. -/
theorem minPosEigenvalue_integral_rekLimitProj {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    minPosEigenvalue (∫ p, rekLimitProj A p.1 p.2 ∂(rekPairPMF A hA).toMeasure) =
      A.minPosSingularValue ^ 2 / frobNormSq A := by
  have hAT : Aᵀ ≠ 0 := by simpa using hA
  have hpsd1 : (A * Aᵀ).PosSemidef := by simpa using emb_posSemidef_transpose_mul_self Aᵀ
  have hpsd2 : (Aᵀ * A).PosSemidef := emb_posSemidef_transpose_mul_self A
  have hne1 : A * Aᵀ ≠ 0 := by simpa using emb_transpose_mul_self_ne_zero hAT
  have hne2 : Aᵀ * A ≠ 0 := emb_transpose_mul_self_ne_zero hA
  rw [integral_rekPairPMF_rekLimitProj hA,
    minPosEigenvalue_smul (inv_nonneg.mpr (frobNormSq_nonneg A)),
    minPosEigenvalue_fromBlocks_zero hpsd1 hpsd2 hne1 hne2,
    minPosEigenvalue_mul_transpose_self, minPosEigenvalue_transpose_mul_self, min_self,
    div_eq_inv_mul]

end NormalizedProjAndRemark

end Papers.arxiv_2110_05605
