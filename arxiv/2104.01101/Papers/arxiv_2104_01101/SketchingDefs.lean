module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Edgar Solomonik, "Fast and
   Accurate Randomized Algorithms for Low-rank Tensor Decompositions", arXiv:2104.01101,
   https://arxiv.org/abs/2104.01101. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2104_01101.Defs

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Leverage Scores, Matrix and Tensor Coherence, and Accurate Sketching Matrices

This module formalizes the sketching definitions, importance-sampling matrices, coherence
invariants, and `(γ, δ, ε)`-accurate sketching matrix interface of Linjian Ma and Edgar Solomonik,
*Fast and Accurate Randomized Algorithms for Low-rank Tensor Decompositions*
(`arXiv:2104.01101v2`), under standard Lean axioms:

1. **Column-space leverage scores (`colSpaceLeverageScore`)**: basis-invariant row leverage scores
   via `colSpaceProjector`, equivalence with `Matrix.leverageScore` and squared row norms on any
   orthonormal column basis, and sum-to-rank / sum-to-width identities.
2. **Importance sampling based on leverage scores (`leverageSamplingProb`,
   `leverageSamplingMatrix`)**: row-subsampling probabilities `ℓ_i(P) / R`, row-subsampling sketch
   matrix, factored `D * Ω` decomposition (`leverageSamplingMatrix_eq_diag_mul_indicator`), and
   measurability (`measurable_leverageSamplingMatrix`).
3. **Matrix and tensor coherence (`matrixCoherence`, `tensorModeCoherence`)**: basis-invariant
   coherence `μ(U) = (n / r) * max_i ‖Q_Uᵀ e_i‖₂` and mode-matricization coherence `μ(T_{(i)}ᵀ)`.
4. **`(γ, δ, ε)`-accurate sketching matrices (`IsAccurateSketchingMatrix`)**: measurable random
   sketch predicate, singular-value vs. subspace-embedding equivalence, invariance across all
   orthonormal bases of `range P`, and joint `(1 - δ)` probability union bounds
   (`IsAccurateSketchingMatrix.probReal_joint_bounds`).
-/

public section

namespace Papers.arxiv_2104_01101

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Column-Space Leverage Scores -/

/-- Leverage score `ℓ_i(P) = (Q Qᵀ)_{i,i}` of row `i` of `P`, canonically represented via the
diagonal of the orthogonal column-space projector `colSpaceProjector P i i`. -/
noncomputable def colSpaceLeverageScore {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (i : α) : ℝ :=
  colSpaceProjector P i i

/-- Unapplied definitional expansion of `colSpaceLeverageScore`. -/
theorem colSpaceLeverageScore_def {α β : Type*} [Fintype α] [Fintype β] (P : Matrix α β ℝ) :
    colSpaceLeverageScore P = fun i ↦ colSpaceProjector P i i := by rfl

/-- Evaluation formula for `colSpaceLeverageScore`. -/
@[simp, grind =]
theorem colSpaceLeverageScore_apply {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (i : α) :
    colSpaceLeverageScore P i = colSpaceProjector P i i := by rfl

/-- Every column-space leverage score is nonnegative. -/
theorem colSpaceLeverageScore_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (i : α) :
    0 ≤ colSpaceLeverageScore P i := by
  have hidem : colSpaceProjector P = colSpaceProjector P * (colSpaceProjector P)ᵀ := by
    rw [colSpaceProjector_transpose, colSpaceProjector_mul_colSpaceProjector]
  rw [colSpaceLeverageScore_apply, hidem, Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦ by rw [Matrix.transpose_apply, ← sq]; exact sq_nonneg _

/-- For any column-orthonormal basis `Q` of `range P`, `colSpaceLeverageScore P i` equals
`Q.leverageScore i`. -/
theorem colSpaceLeverageScore_eq_leverageScore {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {P : Matrix α β ℝ} {Q : Matrix α γ ℝ} (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin) (i : α) :
    colSpaceLeverageScore P i = Q.leverageScore i := by
  rw [colSpaceLeverageScore_apply,
    colSpaceProjector_eq_mul_transpose_of_orthonormal_basis hQ hrange,
    Matrix.mul_apply, Matrix.leverageScore_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq]

/-- For any column-orthonormal basis `Q` of `range P`, `colSpaceLeverageScore P i` equals the
squared Euclidean norm `∑ j, Q i j ^ 2` of row `i` of `Q`. -/
theorem colSpaceLeverageScore_eq_sum_sq {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {P : Matrix α β ℝ} {Q : Matrix α γ ℝ} (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin) (i : α) :
    colSpaceLeverageScore P i = ∑ j : γ, Q i j ^ 2 := by
  rw [colSpaceLeverageScore_eq_leverageScore hQ hrange, Matrix.leverageScore_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- For any matrix `P : Matrix (Fin s) (Fin R) ℝ`, the row leverage scores sum to `P.rank`. -/
theorem sum_colSpaceLeverageScore_eq_rank {s R : ℕ} (P : Matrix (Fin s) (Fin R) ℝ) :
    ∑ i : Fin s, colSpaceLeverageScore P i = (P.rank : ℝ) := by
  obtain ⟨Q, R₀, hQ, hPQR⟩ := Matrix.exists_real_colSpace_factor P
  have hR₀_rank : R₀.rank = Fintype.card (Fin P.rank) := by
    refine le_antisymm R₀.rank_le_card_height ?_
    calc Fintype.card (Fin P.rank) = P.rank := Fintype.card_fin P.rank
      _ = (Q * R₀).rank := congrArg Matrix.rank hPQR
      _ ≤ R₀.rank := Matrix.rank_mul_le_right Q R₀
  have hsurj : Function.Surjective R₀.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hR₀_rank
  have hmulP : ∀ u : Fin R → ℝ, P *ᵥ u = Q *ᵥ (R₀ *ᵥ u) := fun u ↦ by
    rw [Matrix.mulVec_mulVec, ← hPQR]
  have hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨R₀.toEuclideanLin x, WithLp.ofLp_injective 2 ?_⟩
      change Q *ᵥ (R₀ *ᵥ x.ofLp) = P *ᵥ x.ofLp
      exact (hmulP x.ofLp).symm
    · rintro _ ⟨y, rfl⟩
      obtain ⟨v, hv⟩ := hsurj y.ofLp
      refine ⟨WithLp.toLp 2 v, WithLp.ofLp_injective 2 ?_⟩
      change P *ᵥ v = Q *ᵥ y.ofLp
      rw [hmulP, hv]
  have hQ_conj : Qᴴ * Q = 1 := by
    rw [show Qᴴ = Qᵀ by ext a b; simp]
    exact Matrix.isOrthonormalCols_iff.mp hQ
  simp_rw [colSpaceLeverageScore_eq_leverageScore hQ hrange]
  rw [Matrix.sum_leverageScore_eq_card hQ_conj, Fintype.card_fin]

/-- For a full-column-rank matrix `P : Matrix α β ℝ` (`Function.Injective P.mulVec`), the leverage
scores sum to `Fintype.card β`. -/
theorem sum_colSpaceLeverageScore_eq_card {α β : Type*} [Fintype α] [Fintype β]
    {P : Matrix α β ℝ} (hP : Function.Injective P.mulVec) :
    ∑ i : α, colSpaceLeverageScore P i = (Fintype.card β : ℝ) := by
  classical
  have hinj : Function.Injective P.toEuclideanLin :=
    fun x y hxy ↦ WithLp.ofLp_injective 2 (hP (congrArg WithLp.ofLp hxy))
  obtain ⟨Q, hQ_conj, hrange⟩ := Matrix.exists_orthonormal_range_eq_of_injective hinj
  have hQ : Q.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by rwa [show Qᵀ = Qᴴ by ext a b; simp])
  simp_rw [colSpaceLeverageScore_eq_leverageScore hQ hrange]
  exact Matrix.sum_leverageScore_eq_card hQ_conj

/-- For a full-column-rank matrix `P : Matrix (Fin s) (Fin R) ℝ`, the leverage scores sum to `R`. -/
theorem sum_colSpaceLeverageScore_eq_of_mulVec_injective {s R : ℕ}
    {P : Matrix (Fin s) (Fin R) ℝ} (hP : Function.Injective P.mulVec) :
    ∑ i : Fin s, colSpaceLeverageScore P i = (R : ℝ) := by
  rw [sum_colSpaceLeverageScore_eq_card hP, Fintype.card_fin]

/-! ### 2. Importance Sampling Based on Leverage Scores -/

/-- Importance-sampling probability `p_i = ℓ_i(P) / |β|` for row `i` of `P : Matrix α β ℝ`. -/
noncomputable def leverageSamplingProb {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (i : α) : ℝ :=
  colSpaceLeverageScore P i / (Fintype.card β : ℝ)

/-- Unapplied definitional expansion of `leverageSamplingProb`. -/
theorem leverageSamplingProb_def {α β : Type*} [Fintype α] [Fintype β] (P : Matrix α β ℝ) :
    leverageSamplingProb P = fun i ↦ colSpaceLeverageScore P i / (Fintype.card β : ℝ) := by rfl

/-- Evaluation formula for `leverageSamplingProb`. -/
@[simp, grind =]
theorem leverageSamplingProb_apply {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (i : α) :
    leverageSamplingProb P i = colSpaceLeverageScore P i / (Fintype.card β : ℝ) := by rfl

/-- Specialization of `leverageSamplingProb` to `P : Matrix (Fin s) (Fin R) ℝ`:
`leverageSamplingProb P i = colSpaceLeverageScore P i / R`. -/
theorem leverageSamplingProb_fin {s R : ℕ} (P : Matrix (Fin s) (Fin R) ℝ) (i : Fin s) :
    leverageSamplingProb P i = colSpaceLeverageScore P i / (R : ℝ) := by
  simp [leverageSamplingProb_apply]

/-- Every leverage-score sampling probability is nonnegative. -/
theorem leverageSamplingProb_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (i : α) :
    0 ≤ leverageSamplingProb P i :=
  div_nonneg (colSpaceLeverageScore_nonneg P i) (Nat.cast_nonneg _)

/-- When `P : Matrix α β ℝ` has full column rank and `Nonempty β`, `leverageSamplingProb P` sums
to `1`. -/
theorem sum_leverageSamplingProb_eq_one {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] {P : Matrix α β ℝ} (hP : Function.Injective P.mulVec) :
    ∑ i : α, leverageSamplingProb P i = 1 := by
  simp_rw [leverageSamplingProb_apply, ← Finset.sum_div, sum_colSpaceLeverageScore_eq_card hP]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- For any column-orthonormal basis `Q : Matrix α β ℝ` of `range P` (`[Nonempty β]`),
`leverageSamplingProb P i` coincides with `(Matrix.leverageScorePMF hQ i).toReal`. -/
theorem leverageSamplingProb_eq_leverageScorePMF_toReal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty β] {P Q : Matrix α β ℝ} (hQ_conj : Qᴴ * Q = 1)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin) (i : α) :
    leverageSamplingProb P i = (Matrix.leverageScorePMF hQ_conj i).toReal := by
  have hQ : Q.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by rwa [show Qᵀ = Qᴴ by ext a b; simp])
  rw [leverageSamplingProb_apply, colSpaceLeverageScore_eq_leverageScore hQ hrange,
    Matrix.leverageScorePMF_toReal]

/-- Leverage-score importance-sampling sketch matrix `S ∈ ℝ^{m × |α|}` mapping a sample tuple
`ω : Fin m → α` to `Matrix.rowSubsampleSketch (leverageSamplingProb P) ω`. -/
noncomputable def leverageSamplingMatrix {m : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (P : Matrix α β ℝ) (ω : Fin m → α) : Matrix (Fin m) α ℝ :=
  Matrix.rowSubsampleSketch (leverageSamplingProb P) ω

/-- Definitional expansion of `leverageSamplingMatrix`. -/
theorem leverageSamplingMatrix_def {m : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (P : Matrix α β ℝ) (ω : Fin m → α) :
    leverageSamplingMatrix P ω = Matrix.rowSubsampleSketch (leverageSamplingProb P) ω := by rfl

/-- Entrywise evaluation of `leverageSamplingMatrix`. -/
@[simp, grind =]
theorem leverageSamplingMatrix_apply {m : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (P : Matrix α β ℝ) (ω : Fin m → α) (j : Fin m) (i : α) :
    leverageSamplingMatrix P ω j i =
      if i = ω j then 1 / Real.sqrt ((m : ℝ) * leverageSamplingProb P (ω j)) else 0 := by
  exact Matrix.rowSubsampleSketch_apply (𝕜 := ℝ) (leverageSamplingProb P) ω j i

/-- Binary row-selection indicator matrix `Ω ∈ ℝ^{m × |α|}` with `Ω(j, i) = 1` iff `i = ω j`. -/
def rowSamplingIndicator {m : ℕ} {α : Type*} [DecidableEq α] (ω : Fin m → α) :
    Matrix (Fin m) α ℝ :=
  Matrix.of fun j i ↦ if i = ω j then 1 else 0

/-- Definitional expansion of `rowSamplingIndicator`. -/
theorem rowSamplingIndicator_def {m : ℕ} {α : Type*} [DecidableEq α] (ω : Fin m → α) :
    rowSamplingIndicator ω = Matrix.of fun j i ↦ if i = ω j then 1 else 0 := by rfl

/-- Entrywise evaluation of `rowSamplingIndicator`. -/
@[simp, grind =]
theorem rowSamplingIndicator_apply {m : ℕ} {α : Type*} [DecidableEq α]
    (ω : Fin m → α) (j : Fin m) (i : α) :
    rowSamplingIndicator ω j i = if i = ω j then 1 else 0 := by rfl

/-- Diagonal importance-rescaling matrix `D ∈ ℝ^{m × m}` with diagonal entries
`1 / √(m * leverageSamplingProb P (ω j))`. -/
noncomputable def leverageRescalingDiag {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (ω : Fin m → α) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j ↦ 1 / Real.sqrt ((m : ℝ) * leverageSamplingProb P (ω j))

/-- Definitional expansion of `leverageRescalingDiag`. -/
theorem leverageRescalingDiag_def {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (ω : Fin m → α) :
    leverageRescalingDiag P ω =
      Matrix.diagonal fun j ↦ 1 / Real.sqrt ((m : ℝ) * leverageSamplingProb P (ω j)) := by rfl

/-- Diagonal entry of `leverageRescalingDiag`. -/
@[simp, grind =]
theorem leverageRescalingDiag_apply_self {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (ω : Fin m → α) (j : Fin m) :
    leverageRescalingDiag P ω j j = 1 / Real.sqrt ((m : ℝ) * leverageSamplingProb P (ω j)) := by
  rw [leverageRescalingDiag_def, Matrix.diagonal_apply_eq]

/-- Factored decomposition `S = D * Ω` of `leverageSamplingMatrix` into its rescaling diagonal
matrix `leverageRescalingDiag` and binary row-selection matrix `rowSamplingIndicator`. -/
theorem leverageSamplingMatrix_eq_diag_mul_indicator {m : ℕ} {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] (P : Matrix α β ℝ) (ω : Fin m → α) :
    leverageSamplingMatrix P ω = leverageRescalingDiag P ω * rowSamplingIndicator ω := by
  ext j i
  rw [leverageSamplingMatrix_apply, leverageRescalingDiag_def, Matrix.diagonal_mul,
    rowSamplingIndicator_apply]
  split_ifs <;> ring

/-- Measurability of `leverageSamplingMatrix P` on the finite discrete sample space `Fin m → α`. -/
theorem measurable_leverageSamplingMatrix {m : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace (Matrix (Fin m) α ℝ)] (P : Matrix α β ℝ) :
    Measurable (leverageSamplingMatrix P : (Fin m → α) → Matrix (Fin m) α ℝ) :=
  measurable_of_finite _

/-! ### 3. Matrix and Tensor Coherence -/

/-- Matrix coherence `μ(U) = (|α| / |β|) * max_{i ∈ α} ‖Q_Uᵀ e_i‖₂` of `U : Matrix α β ℝ`
(`0` when `α` is empty), invariant across all orthonormal bases `Q_U` of `range U`. -/
noncomputable def matrixCoherence {α β : Type*} [Fintype α] [Fintype β]
    (U : Matrix α β ℝ) : ℝ :=
  if hα : (Finset.univ : Finset α).Nonempty then
    ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) *
      Finset.univ.sup' hα (fun i : α ↦ Real.sqrt (colSpaceProjector U i i))
  else 0

/-- Definitional expansion of `matrixCoherence`. -/
theorem matrixCoherence_def {α β : Type*} [Fintype α] [Fintype β] (U : Matrix α β ℝ) :
    matrixCoherence U =
      if hα : (Finset.univ : Finset α).Nonempty then
        ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) *
          Finset.univ.sup' hα (fun i : α ↦ Real.sqrt (colSpaceProjector U i i))
      else 0 := by rfl

/-- For any orthonormal basis `Q_U` of `range U` on a nonempty row index type `α`,
`matrixCoherence U` equals `(|α| / |β|) * max_{i ∈ α} ‖Q_Uᵀ e_i‖₂`. -/
theorem matrixCoherence_eq_of_orthonormal_basis {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (hα : (Finset.univ : Finset α).Nonempty) {U : Matrix α β ℝ} {Q_U : Matrix α γ ℝ}
    (hQ : Q_U.IsOrthonormalCols)
    (hrange : LinearMap.range U.toEuclideanLin = LinearMap.range Q_U.toEuclideanLin) :
    matrixCoherence U =
      ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) * Finset.univ.sup' hα
        (fun i : α ↦ ‖Q_Uᵀ.toEuclideanLin (EuclideanSpace.single i 1)‖) := by
  rw [matrixCoherence_def]; split_ifs
  congr 1; refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
  rw [← colSpaceLeverageScore_apply, colSpaceLeverageScore_eq_leverageScore hQ hrange,
    Matrix.leverageScore_def]
  have hsq : ‖Q_Uᵀ.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 = ∑ j : γ, ‖Q_U i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heval : (Q_Uᵀ.toEuclideanLin (EuclideanSpace.single i 1)).ofLp j = Q_U i j := by
      change (Q_Uᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) j = Q_U i j
      simp [PiLp.ofLp_single, Matrix.mulVec_single]
    exact congrArg (fun x : ℝ ↦ ‖x‖ ^ 2) heval
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `Fin`-indexed specialization of `matrixCoherence_eq_of_orthonormal_basis` for `0 < n`. -/
theorem matrixCoherence_fin_eq_of_orthonormal_basis {n r k : ℕ} (hn : 0 < n)
    {U : Matrix (Fin n) (Fin r) ℝ} {Q_U : Matrix (Fin n) (Fin k) ℝ}
    (hQ : Q_U.IsOrthonormalCols)
    (hrange : LinearMap.range U.toEuclideanLin = LinearMap.range Q_U.toEuclideanLin) :
    matrixCoherence U =
      ((n : ℝ) / (r : ℝ)) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ‖Q_Uᵀ.toEuclideanLin (EuclideanSpace.single i 1)‖) := by
  simpa using
    matrixCoherence_eq_of_orthonormal_basis ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hQ hrange

/-- Mode-`i` matricization coherence `μ(T_{(i)}ᵀ)` of an order-`d` tensor `T`. -/
noncomputable def tensorModeCoherence {d : ℕ} {s : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (i : Fin d) : ℝ :=
  matrixCoherence (Matrix.modeUnfold i T)ᵀ

/-- Unapplied definitional expansion of `tensorModeCoherence`. -/
theorem tensorModeCoherence_def {d : ℕ} {s : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ) :
    tensorModeCoherence T = fun i ↦ matrixCoherence (Matrix.modeUnfold i T)ᵀ := by rfl

/-- Evaluation formula for `tensorModeCoherence`. -/
@[simp, grind =]
theorem tensorModeCoherence_apply {d : ℕ} {s : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (i : Fin d) :
    tensorModeCoherence T i = matrixCoherence (Matrix.modeUnfold i T)ᵀ := by rfl

/-! ### 4. `(γ, δ, ε)`-Accurate Sketching Matrices and Joint Probability Bounds -/

/-- A measurable random matrix `S : Ω → Matrix (Fin m) (Fin s) ℝ` is a `(γ, δ, ε)`-accurate
sketching matrix for `P : Matrix (Fin s) (Fin R) ℝ` under `μ` if for an orthonormal basis `Q_P`
of `range P`:
(1) with probability `≥ 1 - δ / 2`, every singular value `σ_i(S ω * Q_P)` satisfies
`1 - γ ≤ σ_i^2 ≤ 1 + γ`, and
(2) for every matrix `B`, with probability `≥ 1 - δ / 2`,
`‖Q_Pᵀ * (S ω)ᵀ * S ω * B - Q_Pᵀ * B‖_F^2 ≤ ε^2 * ‖B‖_F^2`. -/
def IsAccurateSketchingMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m s R : ℕ}
    (S : Ω → Matrix (Fin m) (Fin s) ℝ) (P : Matrix (Fin s) (Fin R) ℝ) (γ δ ε : ℝ) : Prop :=
  Measurable S ∧
  ∃ Q_P : Matrix (Fin s) (Fin R) ℝ,
    Q_P.IsOrthonormalCols ∧
    LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin ∧
    (1 - δ / 2 ≤ μ.real {ω | ∀ i : Fin R,
      1 - γ ≤ (S ω * Q_P).singularValue i ^ 2 ∧ (S ω * Q_P).singularValue i ^ 2 ≤ 1 + γ}) ∧
    ∀ {n : ℕ} (B : Matrix (Fin s) (Fin n) ℝ),
      1 - δ / 2 ≤ μ.real {ω | ‖Q_Pᵀ * (S ω)ᵀ * S ω * B - Q_Pᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2}

/-- Definitional expansion of `IsAccurateSketchingMatrix`. -/
theorem isAccurateSketchingMatrix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m s R : ℕ}
    (S : Ω → Matrix (Fin m) (Fin s) ℝ) (P : Matrix (Fin s) (Fin R) ℝ) (γ δ ε : ℝ) :
    IsAccurateSketchingMatrix μ S P γ δ ε ↔
      Measurable S ∧
      ∃ Q_P : Matrix (Fin s) (Fin R) ℝ,
        Q_P.IsOrthonormalCols ∧
        LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin ∧
        (1 - δ / 2 ≤ μ.real {ω | ∀ i : Fin R,
          1 - γ ≤ (S ω * Q_P).singularValue i ^ 2 ∧ (S ω * Q_P).singularValue i ^ 2 ≤ 1 + γ}) ∧
        ∀ {n : ℕ} (B : Matrix (Fin s) (Fin n) ℝ),
          1 - δ / 2 ≤ μ.real {ω | ‖Q_Pᵀ * (S ω)ᵀ * S ω * B - Q_Pᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} := by
  rfl

/-- Simplification characterization of `IsAccurateSketchingMatrix`. -/
@[simp, grind =]
theorem isAccurateSketchingMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m s R : ℕ}
    {S : Ω → Matrix (Fin m) (Fin s) ℝ} {P : Matrix (Fin s) (Fin R) ℝ} {γ δ ε : ℝ} :
    IsAccurateSketchingMatrix μ S P γ δ ε ↔
      Measurable S ∧
      ∃ Q_P : Matrix (Fin s) (Fin R) ℝ,
        Q_P.IsOrthonormalCols ∧
        LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin ∧
        (1 - δ / 2 ≤ μ.real {ω | ∀ i : Fin R,
          1 - γ ≤ (S ω * Q_P).singularValue i ^ 2 ∧ (S ω * Q_P).singularValue i ^ 2 ≤ 1 + γ}) ∧
        ∀ {n : ℕ} (B : Matrix (Fin s) (Fin n) ℝ),
          1 - δ / 2 ≤ μ.real {ω | ‖Q_Pᵀ * (S ω)ᵀ * S ω * B - Q_Pᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} := by
  rfl

/-- Extract the measurability of `S` from `IsAccurateSketchingMatrix`. -/
theorem IsAccurateSketchingMatrix.measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m s R : ℕ} {S : Ω → Matrix (Fin m) (Fin s) ℝ} {P : Matrix (Fin s) (Fin R) ℝ} {γ δ ε : ℝ}
    (hacc : IsAccurateSketchingMatrix μ S P γ δ ε) : Measurable S :=
  hacc.1

/-- Singular-value bounds `1 - γ ≤ σ_i(M * Q_P)^2 ≤ 1 + γ` for `0 ≤ γ < 1` and `Q_P`
column-orthonormal imply `M.IsSubspaceEmbedding (LinearMap.range Q_P.toEuclideanLin) γ`. -/
theorem isSubspaceEmbedding_of_singularValue_sq_bounds {m s R : ℕ}
    {M : Matrix (Fin m) (Fin s) ℝ} {Q_P : Matrix (Fin s) (Fin R) ℝ} {γ : ℝ}
    (hQ : Q_P.IsOrthonormalCols) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hσ : ∀ i : Fin R, 1 - γ ≤ (M * Q_P).singularValue i ^ 2 ∧
      (M * Q_P).singularValue i ^ 2 ≤ 1 + γ) :
    M.IsSubspaceEmbedding (LinearMap.range Q_P.toEuclideanLin) γ := by
  refine ⟨hγ0, hγ1, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hmul : M.toEuclideanLin (Q_P.toEuclideanLin x) = (M * Q_P).toEuclideanLin x :=
    WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
  rw [hQ.norm_toEuclideanLin, hmul]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · have hlo : ((M * Q_P).singularValue (R - 1) * ‖x‖) ^ 2 ≤ ‖(M * Q_P).toEuclideanLin x‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (norm_nonneg _))
        (Matrix.singularValue_min_mul_norm_le_norm_apply hR (M * Q_P) x) 2
    have hhi : ‖(M * Q_P).toEuclideanLin x‖ ^ 2 ≤ ((M * Q_P).singularValue 0 * ‖x‖) ^ 2 := by
      have h0 := Matrix.norm_toEuclideanLin_le_spectralNorm (M * Q_P) x
      rw [← Matrix.singularValue_zero_eq_spectralNorm] at h0
      exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    refine ⟨?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_right (hσ ⟨R - 1, Nat.sub_lt hR zero_lt_one⟩).1
        (sq_nonneg ‖x‖)).trans ?_
      simpa [mul_pow] using hlo
    · refine hhi.trans ?_
      simpa [mul_pow] using mul_le_mul_of_nonneg_right (hσ ⟨0, hR⟩).2 (sq_nonneg ‖x‖)

/-- Equivalence between `M.IsSubspaceEmbedding (LinearMap.range Q_P.toEuclideanLin) γ` and
`0 ≤ γ < 1` together with `1 - γ ≤ σ_i(M * Q_P)^2 ≤ 1 + γ` for all `i : Fin R`. -/
theorem isSubspaceEmbedding_iff_singularValue_sq_bounds {m s R : ℕ}
    {M : Matrix (Fin m) (Fin s) ℝ} {Q_P : Matrix (Fin s) (Fin R) ℝ} {γ : ℝ}
    (hQ : Q_P.IsOrthonormalCols) :
    M.IsSubspaceEmbedding (LinearMap.range Q_P.toEuclideanLin) γ ↔
      0 ≤ γ ∧ γ < 1 ∧ ∀ i : Fin R,
        1 - γ ≤ (M * Q_P).singularValue i ^ 2 ∧ (M * Q_P).singularValue i ^ 2 ≤ 1 + γ := by
  constructor
  · intro hemb
    refine ⟨hemb.1, hemb.2.1, fun i ↦ ?_⟩
    let A := (M * Q_P).toEuclideanLin
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin R)) = R := by simp
    let x : EuclideanSpace ℝ (Fin R) := A.rightSingularBasis (Fin.cast hfin.symm i)
    have hx_norm : ‖x‖ = 1 := A.rightSingularBasis.orthonormal.1 _
    have hAx : ‖A x‖ = (M * Q_P).singularValue i := by
      simpa [x, A, Matrix.singularValue_def] using
        LinearMap.norm_apply_rightSingularBasis A (Fin.cast hfin.symm i)
    have hmul : M.toEuclideanLin (Q_P.toEuclideanLin x) = A x :=
      WithLp.ofLp_injective 2 (by simp [A, Matrix.mulVec_mulVec])
    have hbds := hemb.2.2 (Q_P.toEuclideanLin x) ⟨x, rfl⟩
    simpa [hQ.norm_toEuclideanLin, hx_norm, hmul, hAx] using hbds
  · rintro ⟨hγ0, hγ1, hσ⟩
    exact isSubspaceEmbedding_of_singularValue_sq_bounds hQ hγ0 hγ1 hσ

private theorem orthonormal_change_of_basis {s R : ℕ} {Q₁ Q₂ : Matrix (Fin s) (Fin R) ℝ}
    (hQ₁ : Q₁.IsOrthonormalCols) (hQ₂ : Q₂.IsOrthonormalCols)
    (hrange : LinearMap.range Q₁.toEuclideanLin = LinearMap.range Q₂.toEuclideanLin) :
    Q₁ * (Q₁ᵀ * Q₂) = Q₂ ∧ (Q₂ᵀ * Q₁).IsOrthonormalCols := by
  have h1 : Q₁ * (Q₁ᵀ * Q₂) = Q₂ := by
    rw [← Matrix.mul_assoc,
      ← colSpaceProjector_eq_mul_transpose_of_orthonormal_basis hQ₁ hrange.symm]
    exact colSpaceProjector_mul_self Q₂
  have h2 : Q₂ * (Q₂ᵀ * Q₁) = Q₁ := by
    rw [← Matrix.mul_assoc,
      ← colSpaceProjector_eq_mul_transpose_of_orthonormal_basis hQ₂ hrange]
    exact colSpaceProjector_mul_self Q₁
  refine ⟨h1, ?_⟩
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, h2]
  exact Matrix.isOrthonormalCols_iff.mp hQ₁

/-- Basis-invariance of `IsAccurateSketchingMatrix`: both defining probability bounds hold for
every orthonormal basis `Q` of `LinearMap.range P.toEuclideanLin`. -/
theorem IsAccurateSketchingMatrix.bounds_of_orthonormal_basis {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m s R : ℕ} {S : Ω → Matrix (Fin m) (Fin s) ℝ}
    {P Q : Matrix (Fin s) (Fin R) ℝ} {γ δ ε : ℝ}
    (hacc : IsAccurateSketchingMatrix μ S P γ δ ε) (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin) :
    (1 - δ / 2 ≤ μ.real {ω | ∀ i : Fin R,
      1 - γ ≤ (S ω * Q).singularValue i ^ 2 ∧ (S ω * Q).singularValue i ^ 2 ≤ 1 + γ}) ∧
    ∀ {n : ℕ} (B : Matrix (Fin s) (Fin n) ℝ),
      1 - δ / 2 ≤ μ.real {ω | ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} := by
  rcases hacc with ⟨_, Q_P, hQP, hrangeP, h1, h2⟩
  obtain ⟨hmul, hWt⟩ := orthonormal_change_of_basis hQP hQ (hrangeP.symm.trans hrange)
  have hsig : ∀ ω i, (S ω * Q).singularValue i = (S ω * Q_P).singularValue i := fun ω i ↦ by
    have hSQ : S ω * Q = (S ω * Q_P) * (Qᵀ * Q_P)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hmul]
    rw [hSQ, hWt.singularValue_mul_transpose_right]
  have hnorm : ∀ {n : ℕ} (B : Matrix (Fin s) (Fin n) ℝ) ω,
      ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ = ‖Q_Pᵀ * (S ω)ᵀ * S ω * B - Q_Pᵀ * B‖ := fun B ω ↦ by
    have hQt : (Qᵀ * Q_P) * Q_Pᵀ = Qᵀ := by
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hmul
    have hdiff : Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B =
        (Qᵀ * Q_P) * (Q_Pᵀ * (S ω)ᵀ * S ω * B - Q_Pᵀ * B) := by
      calc Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B
          = ((Qᵀ * Q_P) * Q_Pᵀ) * (S ω)ᵀ * S ω * B - ((Qᵀ * Q_P) * Q_Pᵀ) * B := by rw [hQt]
        _ = (Qᵀ * Q_P) * (Q_Pᵀ * (S ω)ᵀ * S ω * B - Q_Pᵀ * B) := by
          simp [Matrix.mul_sub, Matrix.mul_assoc]
    rw [hdiff, hWt.frobenius_norm_mul_left_eq]
  exact ⟨by simpa only [hsig] using h1, fun B ↦ by simpa only [hnorm] using h2 B⟩

/-- Equivalence characterizing `IsAccurateSketchingMatrix` on any fixed orthonormal basis `Q` of
`LinearMap.range P.toEuclideanLin`. -/
theorem isAccurateSketchingMatrix_iff_of_orthonormal_basis {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m s R : ℕ} {S : Ω → Matrix (Fin m) (Fin s) ℝ}
    {P Q : Matrix (Fin s) (Fin R) ℝ} {γ δ ε : ℝ} (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin) :
    IsAccurateSketchingMatrix μ S P γ δ ε ↔
      Measurable S ∧
      (1 - δ / 2 ≤ μ.real {ω | ∀ i : Fin R,
        1 - γ ≤ (S ω * Q).singularValue i ^ 2 ∧ (S ω * Q).singularValue i ^ 2 ≤ 1 + γ}) ∧
      ∀ {n : ℕ} (B : Matrix (Fin s) (Fin n) ℝ),
        1 - δ / 2 ≤ μ.real {ω | ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} :=
  ⟨fun hacc ↦ ⟨hacc.1, hacc.bounds_of_orthonormal_basis hQ hrange⟩,
    fun ⟨hS, h1, h2⟩ ↦ ⟨hS, Q, hQ, hrange, h1, h2⟩⟩

private theorem denseRange_ratToEuclidean (R : ℕ) :
    DenseRange (fun v : Fin R → ℚ ↦ WithLp.toLp 2 (fun j ↦ (v j : ℝ))) := by
  rw [Metric.denseRange_iff]
  intro x δ hδ
  have hc : 0 < δ / ((R : ℝ) + 1) := div_pos hδ (by positivity)
  choose v hv1 hv2 using fun j : Fin R ↦ exists_rat_btwn (sub_lt_self (x.ofLp j) hc)
  refine ⟨v, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖x - WithLp.toLp 2 (fun j ↦ (v j : ℝ))‖ ^ 2 ≤
      (R : ℝ) * (δ / ((R : ℝ) + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin R, ‖x.ofLp j - (v j : ℝ)‖ ^ 2
        ≤ ∑ _ : Fin R, (δ / ((R : ℝ) + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]
          have habs : |x.ofLp j - (v j : ℝ)| ≤ δ / ((R : ℝ) + 1) :=
            abs_le.mpr ⟨by linarith [hv2 j], by linarith [hv1 j]⟩
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (R : ℝ) * (δ / ((R : ℝ) + 1)) ^ 2 := by simp
  have hlt : (R : ℝ) * (δ / ((R : ℝ) + 1)) ^ 2 < δ ^ 2 := by
    have hle : (R : ℝ) ≤ ((R : ℝ) + 1) ^ 2 - 1 := by nlinarith
    have hpos : 0 < ((R : ℝ) + 1) ^ 2 := by positivity
    rw [div_pow, mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith [sq_pos_of_pos hδ]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hsq.trans_lt hlt)

private theorem measurableSet_isSubspaceEmbedding {Ω : Type*} [MeasurableSpace Ω] {m s R : ℕ}
    {S : Ω → Matrix (Fin m) (Fin s) ℝ} (hS : Measurable S)
    {Q : Matrix (Fin s) (Fin R) ℝ} (hQ : Q.IsOrthonormalCols) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    MeasurableSet {ω | (S ω).IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) γ} := by
  let castRat : (Fin R → ℚ) → EuclideanSpace ℝ (Fin R) :=
    fun v ↦ WithLp.toLp 2 (fun j ↦ (v j : ℝ))
  have hdense := denseRange_ratToEuclidean R
  have heq : {ω | (S ω).IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) γ} =
      ⋂ v : Fin R → ℚ,
        {ω | (1 - γ) * ‖castRat v‖ ^ 2 ≤ ‖(S ω * Q).toEuclideanLin (castRat v)‖ ^ 2} ∩
        {ω | ‖(S ω * Q).toEuclideanLin (castRat v)‖ ^ 2 ≤ (1 + γ) * ‖castRat v‖ ^ 2} := by
    ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hemb v
      have hmul : (S ω).toEuclideanLin (Q.toEuclideanLin (castRat v)) =
          (S ω * Q).toEuclideanLin (castRat v) :=
        WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
      have hb := hemb.2.2 (Q.toEuclideanLin (castRat v)) ⟨castRat v, rfl⟩
      rwa [hQ.norm_toEuclideanLin, hmul] at hb
    · intro hv
      refine ⟨hγ0, hγ1, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hmul : (S ω).toEuclideanLin (Q.toEuclideanLin x) = (S ω * Q).toEuclideanLin x :=
        WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
      rw [hQ.norm_toEuclideanLin, hmul]
      let L := (S ω * Q).toEuclideanLin.toContinuousLinearMap
      have hcl₁ : IsClosed {z : EuclideanSpace ℝ (Fin R) | (1 - γ) * ‖z‖ ^ 2 ≤ ‖L z‖ ^ 2} :=
        isClosed_le (continuous_const.mul (continuous_norm.pow 2))
          ((continuous_norm.comp L.continuous).pow 2)
      have hcl₂ : IsClosed {z : EuclideanSpace ℝ (Fin R) | ‖L z‖ ^ 2 ≤ (1 + γ) * ‖z‖ ^ 2} :=
        isClosed_le ((continuous_norm.comp L.continuous).pow 2)
          (continuous_const.mul (continuous_norm.pow 2))
      exact ⟨hcl₁.closure_subset_iff.mpr (by rintro _ ⟨v, rfl⟩; exact (hv v).1) (hdense x),
        hcl₂.closure_subset_iff.mpr (by rintro _ ⟨v, rfl⟩; exact (hv v).2) (hdense x)⟩
  rw [heq]
  refine MeasurableSet.iInter fun v ↦ ?_
  have hfn : Measurable fun ω ↦ ‖(S ω * Q).toEuclideanLin (castRat v)‖ ^ 2 := by
    have hexpr : (fun ω ↦ ‖(S ω * Q).toEuclideanLin (castRat v)‖ ^ 2) =
        fun ω ↦ ∑ a : Fin m, (∑ j : Fin R, (∑ b : Fin s, S ω a b * Q b j) * (v j : ℝ)) ^ 2 := by
      ext ω; rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
    rw [hexpr]
    refine Finset.measurable_sum _ fun a _ ↦ ?_
    refine (Finset.measurable_sum _ fun j _ ↦ ?_).pow_const 2
    exact (Finset.measurable_sum _ fun b _ ↦
      (hS.eval_matrix.mul measurable_const)).mul measurable_const
  exact (measurableSet_le measurable_const hfn).inter (measurableSet_le hfn measurable_const)

private theorem measurableSet_amm_error {Ω : Type*} [MeasurableSpace Ω] {m s R n : ℕ}
    {S : Ω → Matrix (Fin m) (Fin s) ℝ} (hS : Measurable S)
    (Q : Matrix (Fin s) (Fin R) ℝ) (B : Matrix (Fin s) (Fin n) ℝ) (c : ℝ) :
    MeasurableSet {ω | ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 ≤ c} := by
  have htr : Measurable fun ω ↦ (S ω)ᵀ :=
    Measurable.of_eval_matrix _ fun b a ↦ hS.eval_matrix
  have hprod : Measurable fun ω ↦ Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B := by
    have h1 : Measurable fun ω ↦ Qᵀ * (S ω)ᵀ :=
      TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk htr)
    have h2 : Measurable fun ω ↦ Qᵀ * (S ω)ᵀ * S ω :=
      TauCeti.measurable_matrix_mul.comp (h1.prodMk hS)
    have h3 : Measurable fun ω ↦ Qᵀ * (S ω)ᵀ * S ω * B :=
      TauCeti.measurable_matrix_mul.comp (h2.prodMk measurable_const)
    exact Measurable.of_eval_matrix _ fun i j ↦ h3.eval_matrix.sub measurable_const
  have hfn : Measurable fun ω ↦ ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 := by
    have hexpr : (fun ω ↦ ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2) =
        fun ω ↦ ∑ i : Fin R, ∑ j : Fin n, (Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B) i j ^ 2 := by
      ext ω
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm
    rw [hexpr]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      hprod.eval_matrix.pow_const 2
  exact measurableSet_le hfn measurable_const

/-- Joint `(1 - δ)` probability union bound for `IsAccurateSketchingMatrix`: on a probability
space `(Ω, μ)` with `0 ≤ γ < 1`, both the `γ`-subspace embedding property on `range Q` and the
approximate matrix multiplication bound for `B` hold simultaneously with probability `≥ 1 - δ`. -/
theorem IsAccurateSketchingMatrix.probReal_joint_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m s R n : ℕ}
    {S : Ω → Matrix (Fin m) (Fin s) ℝ} {P Q : Matrix (Fin s) (Fin R) ℝ} {γ δ ε : ℝ}
    (hacc : IsAccurateSketchingMatrix μ S P γ δ ε) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin)
    (B : Matrix (Fin s) (Fin n) ℝ) :
    1 - δ ≤ μ.real {ω | (S ω).IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) γ ∧
      ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} := by
  obtain ⟨h1, h2⟩ := hacc.bounds_of_orthonormal_basis hQ hrange
  let E₁ : Set Ω := {ω | (S ω).IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) γ}
  let E₂ : Set Ω := {ω | ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2}
  have hE₁_eq : E₁ = {ω | ∀ i : Fin R,
      1 - γ ≤ (S ω * Q).singularValue i ^ 2 ∧ (S ω * Q).singularValue i ^ 2 ≤ 1 + γ} := by
    ext ω
    simp only [E₁, Set.mem_ofPred, isSubspaceEmbedding_iff_singularValue_sq_bounds hQ]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hγ0, hγ1, h⟩⟩
  have h1' : 1 - δ / 2 ≤ μ.real E₁ := by rwa [hE₁_eq]
  have h2' : 1 - δ / 2 ≤ μ.real E₂ := h2 B
  have hm₁ : MeasurableSet E₁ := measurableSet_isSubspaceEmbedding hacc.1 hQ hγ0 hγ1
  have hm₂ : MeasurableSet E₂ := measurableSet_amm_error hacc.1 Q B (ε ^ 2 * ‖B‖ ^ 2)
  have h1c : μ.real E₁ᶜ ≤ δ / 2 := by rw [measureReal_compl hm₁, probReal_univ]; linarith
  have h2c : μ.real E₂ᶜ ≤ δ / 2 := by rw [measureReal_compl hm₂, probReal_univ]; linarith
  have huc : μ.real (E₁ ∩ E₂)ᶜ ≤ δ := by
    rw [Set.compl_inter]
    exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
  have hcompl := measureReal_compl (hm₁.inter hm₂) (μ := μ)
  rw [probReal_univ] at hcompl
  change 1 - δ ≤ μ.real (E₁ ∩ E₂)
  linarith

/-- Singular-value form of `IsAccurateSketchingMatrix.probReal_joint_bounds`. -/
theorem IsAccurateSketchingMatrix.probReal_joint_singularValue_bounds {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m s R n : ℕ}
    {S : Ω → Matrix (Fin m) (Fin s) ℝ} {P Q : Matrix (Fin s) (Fin R) ℝ} {γ δ ε : ℝ}
    (hacc : IsAccurateSketchingMatrix μ S P γ δ ε) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin)
    (B : Matrix (Fin s) (Fin n) ℝ) :
    1 - δ ≤ μ.real {ω |
      (∀ i : Fin R, 1 - γ ≤ (S ω * Q).singularValue i ^ 2 ∧
        (S ω * Q).singularValue i ^ 2 ≤ 1 + γ) ∧
      ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} := by
  have hjoint := hacc.probReal_joint_bounds hγ0 hγ1 hQ hrange B
  have hset : {ω | (S ω).IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) γ ∧
      ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} =
      {ω | (∀ i : Fin R, 1 - γ ≤ (S ω * Q).singularValue i ^ 2 ∧
        (S ω * Q).singularValue i ^ 2 ≤ 1 + γ) ∧
      ‖Qᵀ * (S ω)ᵀ * S ω * B - Qᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred, isSubspaceEmbedding_iff_singularValue_sq_bounds hQ]
    exact ⟨fun ⟨h, hb⟩ ↦ ⟨h.2.2, hb⟩, fun ⟨h, hb⟩ ↦ ⟨⟨hγ0, hγ1, h⟩, hb⟩⟩
  rwa [hset] at hjoint

end Papers.arxiv_2104_01101
