module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Eisenmann, Felix Krahmer, Max
   Pfeffer, André Uschmajew, "Riemannian thresholding methods for row-sparse and low-rank matrix
   recovery", arXiv:2103.02356, https://arxiv.org/abs/2103.02356. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Constraint Sets, Exact Metric Projections, and Quasi-Optimal Projections

Formalizes constraint sets for row-sparse low-rank recovery, exact metric projections onto
`\mathcal{N}_s`, `\mathcal{M}_k`, `\mathcal{M}_{k,S}`, and `\mathcal{M}_{k,s}`, quasi-optimal
projections `\mathbf{T}_k \circ \mathbf{H}_s` and `\mathbf{H}_s \circ \mathbf{T}_k` (strict
`< \sqrt{2}` bounds and `3 × 2` equality witness), and the `\mu / 2` local optimality
neighborhood.

## Source correspondence (`main.tex`, `arXiv:2103.02356v2`)

- Constraint sets & `\label{eq: problem}`: `frobenius_norm_sq_eq_sum_entries`, `rowZeroCount`,
  `rowSparseSet`, `lowRankSet`, `lowRankRowSparseSet`,
  `lowRankRowSparseSet_eq_rowSparseSet_of_le`, `measurementOp`, `IsRecoverySolution`.
- Exact projection onto `\mathcal{M}_{k,s}` (lines 209–219): `rowRestrict`, `topSingularSqSum`,
  `frobenius_norm_sub_truncatedSVD_rowRestrict_sq`, `topSingularSqSum_rowRestrict_mono`,
  `mem_metricProjSet_lowRankRowSparseSet_iff_of_le`.
- Quasi-optimal projections (`\label{prop: quasioptimal}` & lines 300–302):
  `rowHardThreshold`, `quasiProj`, `quasiProjRev`,
  `frobenius_norm_sub_le_sqrt_two_mul_of_mem_lowRankSet_rowSparseSet`,
  `frobenius_norm_sub_le_sqrt_two_mul_of_mem_rowSparseSet_lowRankSet`,
  `frobenius_norm_sub_lt_sqrt_two_mul_of_unique_rowSparse`,
  `frobenius_norm_sub_lt_sqrt_two_mul_of_unique_lowRank`,
  `exists_quasiProj_realization_eq_sqrt_two_mul_fin_3_2`.
- Local optimality neighborhood (`\label{lemma: localoptimal proj}`): `fixedSupportLowRankSet`,
  `minNonzeroRowNorm`, `metricProjSet_rowSparseSet_eq_singleton_of_norm_sub_lt`,
  `metricProjSet_lowRankRowSparseSet_eq_of_norm_sub_lt`, and sharp `≤ \mu/2` variants.

## Formalization notes

- Proof of exact projection onto `\mathcal{M}_{k,s}` (`main.tex`, l. 216): RHS reads
  `\|X\|_F^2 - \|X_S\|_F^2` instead of `\|X\|_F^2 - (\sigma_1^2(X_S) + \dots + \sigma_k^2(X_S))`,
  formalized in `frobenius_norm_sub_truncatedSVD_rowRestrict_sq`. Main statement unaffected.
-/

@[expose] public section
noncomputable section

open Filter Finset Metric Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2103_02356

/-! ### 1. Frobenius Norm Bridges -/
section FrobeniusBridges
variable {m n : Type*} [Fintype m] [Fintype n]

theorem frobenius_norm_eq_matrixFrobNorm (A : Matrix m n ℝ) : ‖A‖ = A.matrixFrobNorm :=
  (Matrix.matrixFrobNorm_eq_frobenius_norm A).symm

theorem frobenius_norm_sq_eq_sum_entries (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobenius_norm_eq_matrixFrobNorm, Matrix.matrixFrobNorm_sq]; simp [sq_abs]

theorem frobenius_norm_sq_eq_sum_rowL2Norm_sq (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, A.rowL2Norm i ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_entries]
  exact Finset.sum_congr rfl fun i _ ↦ (A.rowL2Norm_sq i).symm

theorem rowL2Norm_le_frobenius_norm (A : Matrix m n ℝ) (i : m) : A.rowL2Norm i ≤ ‖A‖ := by
  refine (sq_le_sq₀ (A.rowL2Norm_nonneg i) (norm_nonneg A)).mp ?_
  rw [frobenius_norm_sq_eq_sum_rowL2Norm_sq]
  exact Finset.single_le_sum (fun r _ ↦ sq_nonneg (A.rowL2Norm r)) (Finset.mem_univ i)
end FrobeniusBridges

/-! ### 2. Constraint Sets and Recovery Problem -/
section ConstraintSets

/-- Number of nonzero rows `‖X‖₀`. -/
def rowZeroCount {m n : Type*} [Fintype m] (X : Matrix m n ℝ) : ℕ := X.nonzeroRowFinset.card

theorem rowZeroCount_def {m n : Type*} [Fintype m] (X : Matrix m n ℝ) :
    rowZeroCount X = X.nonzeroRowFinset.card := rfl

@[simp] theorem rowZeroCount_zero {m n : Type*} [Fintype m] :
    rowZeroCount (0 : Matrix m n ℝ) = 0 := by simp [rowZeroCount_def]

@[simp] theorem rowZeroCount_eq_zero_iff {m n : Type*} [Fintype m] {X : Matrix m n ℝ} :
    rowZeroCount X = 0 ↔ X = 0 := by
  rw [rowZeroCount_def, Finset.card_eq_zero, Matrix.nonzeroRowFinset_eq_empty_iff]

theorem rowZeroCount_smul_le {m n : Type*} [Fintype m] (c : ℝ) (X : Matrix m n ℝ) :
    rowZeroCount (c • X) ≤ rowZeroCount X := by
  refine Finset.card_le_card fun i hi ↦ ?_
  obtain ⟨j, hj⟩ := ((c • X).mem_nonzeroRowFinset_iff i).mp hi; rw [Matrix.smul_apply] at hj
  exact (X.mem_nonzeroRowFinset_iff i).mpr ⟨j, right_ne_zero_of_smul hj⟩

theorem rowZeroCount_add_le {m n : Type*} [Fintype m] (X Y : Matrix m n ℝ) :
    rowZeroCount (X + Y) ≤ rowZeroCount X + rowZeroCount Y := by
  classical
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  obtain ⟨j, hj⟩ := ((X + Y).mem_nonzeroRowFinset_iff i).mp hi
  rw [Finset.mem_union, Matrix.mem_nonzeroRowFinset_iff, Matrix.mem_nonzeroRowFinset_iff]
  by_contra hnot; push Not at hnot; exact hj (by simp [hnot.1 j, hnot.2 j])

theorem rowZeroCount_mul_le {m n p : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (B : Matrix n p ℝ) : rowZeroCount (X * B) ≤ rowZeroCount X :=
  Finset.card_le_card (Matrix.nonzeroRowFinset_mul_subset X B)

theorem rank_le_rowZeroCount {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    X.rank ≤ rowZeroCount X := Matrix.rank_le_card_nonzeroRowFinset X

/-- Row `s`-sparse matrices `\mathcal{N}_s`. -/
def rowSparseSet (s : ℕ) (m n : Type*) [Fintype m] : Set (Matrix m n ℝ) :=
  {X | rowZeroCount X ≤ s}

@[simp, grind =] theorem mem_rowSparseSet_iff {s : ℕ} {m n : Type*} [Fintype m]
    {X : Matrix m n ℝ} : X ∈ rowSparseSet s m n ↔ rowZeroCount X ≤ s := Iff.rfl

theorem rowSparseSet_nonempty (s : ℕ) (m n : Type*) [Fintype m] :
    (rowSparseSet s m n).Nonempty := ⟨0, by simp⟩

theorem smul_mem_rowSparseSet {s : ℕ} {m n : Type*} [Fintype m] (c : ℝ)
    {X : Matrix m n ℝ} (hX : X ∈ rowSparseSet s m n) : c • X ∈ rowSparseSet s m n :=
  (rowZeroCount_smul_le c X).trans hX

theorem add_mem_rowSparseSet {s₁ s₂ : ℕ} {m n : Type*} [Fintype m] {X Y : Matrix m n ℝ}
    (hX : X ∈ rowSparseSet s₁ m n) (hY : Y ∈ rowSparseSet s₂ m n) :
    X + Y ∈ rowSparseSet (s₁ + s₂) m n := (rowZeroCount_add_le X Y).trans (add_le_add hX hY)

theorem isClosed_rowSparseSet (s : ℕ) (m n : Type*) [Fintype m] :
    IsClosed (rowSparseSet s m n) := by
  classical
  have heq : rowSparseSet s m n = ⋃ S ∈ {S : Finset m | S.card ≤ s},
      ⋂ i ∈ {i : m | i ∉ S}, ⋂ j : n, (fun X : Matrix m n ℝ ↦ X i j) ⁻¹' {0} := by
    ext X; simp only [mem_rowSparseSet_iff, rowZeroCount_def, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    refine ⟨fun hX ↦ ⟨X.nonzeroRowFinset, hX, fun i hi j ↦ by
        by_contra hne; exact hi ((X.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩)⟩,
      fun ⟨S, hS, h0⟩ ↦ (Finset.card_le_card fun i hi ↦ by
        by_contra hiS; obtain ⟨j, hj⟩ := (X.mem_nonzeroRowFinset_iff i).mp hi
        exact hj (h0 i hiS j)).trans hS⟩
  rw [heq]; exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ ↦ isClosed_biInter
    fun _ _ ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage (continuous_id.matrix_elem _ _)

/-- Rank-`≤ k` matrices `\mathcal{M}_k`. -/
def lowRankSet (k : ℕ) (m n : Type*) [Fintype n] : Set (Matrix m n ℝ) :=
  {X | X.rank ≤ k}

@[simp, grind =] theorem mem_lowRankSet_iff {k : ℕ} {m n : Type*} [Fintype n]
    {X : Matrix m n ℝ} : X ∈ lowRankSet k m n ↔ X.rank ≤ k := Iff.rfl

theorem lowRankSet_nonempty (k : ℕ) (m n : Type*) [Fintype n] :
    (lowRankSet k m n).Nonempty := ⟨0, by simp⟩

theorem smul_mem_lowRankSet {k : ℕ} {m n : Type*} [Fintype n] (c : ℝ)
    {X : Matrix m n ℝ} (hX : X ∈ lowRankSet k m n) : c • X ∈ lowRankSet k m n := by
  classical rw [mem_lowRankSet_iff, show c • X = X * Matrix.diagonal (fun _ ↦ c) by
    ext i j; simp [mul_comm]]; exact (Matrix.rank_mul_le_left _ _).trans hX

theorem add_mem_lowRankSet {k₁ k₂ : ℕ} {m n : Type*} [Fintype n]
    {X Y : Matrix m n ℝ} (hX : X ∈ lowRankSet k₁ m n) (hY : Y ∈ lowRankSet k₂ m n) :
    X + Y ∈ lowRankSet (k₁ + k₂) m n := (Matrix.rank_add_le X Y).trans (add_le_add hX hY)

theorem isClosed_lowRankSet (k : ℕ) (m n : Type*) [Finite m] [Fintype n] :
    IsClosed (lowRankSet k m n) := Matrix.isClosed_setOfPred_rank_le k

/-- The cone `\mathcal{M}_{k,s} = \mathcal{M}_k \cap \mathcal{N}_s`. -/
def lowRankRowSparseSet (k s : ℕ) (m n : Type*) [Fintype m] [Fintype n] : Set (Matrix m n ℝ) :=
  lowRankSet k m n ∩ rowSparseSet s m n

@[simp, grind =] theorem mem_lowRankRowSparseSet_iff {k s : ℕ} {m n : Type*} [Fintype m]
    [Fintype n] {X : Matrix m n ℝ} :
    X ∈ lowRankRowSparseSet k s m n ↔ X.rank ≤ k ∧ rowZeroCount X ≤ s := Iff.rfl

theorem lowRankRowSparseSet_nonempty (k s : ℕ) (m n : Type*) [Fintype m] [Fintype n] :
    (lowRankRowSparseSet k s m n).Nonempty := ⟨0, by simp⟩

theorem smul_mem_lowRankRowSparseSet {k s : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) {X : Matrix m n ℝ} (hX : X ∈ lowRankRowSparseSet k s m n) :
    c • X ∈ lowRankRowSparseSet k s m n :=
  ⟨smul_mem_lowRankSet c hX.1, smul_mem_rowSparseSet c hX.2⟩

theorem add_mem_lowRankRowSparseSet {k₁ k₂ s₁ s₂ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    {X Y : Matrix m n ℝ} (hX : X ∈ lowRankRowSparseSet k₁ s₁ m n)
    (hY : Y ∈ lowRankRowSparseSet k₂ s₂ m n) :
    X + Y ∈ lowRankRowSparseSet (k₁ + k₂) (s₁ + s₂) m n :=
  ⟨add_mem_lowRankSet hX.1 hY.1, add_mem_rowSparseSet hX.2 hY.2⟩

theorem linearCombo_three_mem_lowRankRowSparseSet {k s : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (c₁ c₂ c₃ : ℝ) {X₁ X₂ X₃ : Matrix m n ℝ} (h₁ : X₁ ∈ lowRankRowSparseSet k s m n)
    (h₂ : X₂ ∈ lowRankRowSparseSet k s m n) (h₃ : X₃ ∈ lowRankRowSparseSet k s m n) :
    c₁ • X₁ + c₂ • X₂ + c₃ • X₃ ∈ lowRankRowSparseSet (3 * k) (3 * s) m n := by
  have h := add_mem_lowRankRowSparseSet (add_mem_lowRankRowSparseSet
    (smul_mem_lowRankRowSparseSet c₁ h₁) (smul_mem_lowRankRowSparseSet c₂ h₂))
    (smul_mem_lowRankRowSparseSet c₃ h₃)
  rwa [show k + k + k = 3 * k by omega, show s + s + s = 3 * s by omega] at h

theorem lowRankRowSparseSet_eq_rowSparseSet_of_le {k s : ℕ} (hsk : s ≤ k)
    (m n : Type*) [Fintype m] [Fintype n] :
    lowRankRowSparseSet k s m n = rowSparseSet s m n := by
  ext X; simp only [mem_lowRankRowSparseSet_iff, mem_rowSparseSet_iff, and_iff_right_iff_imp]
  exact fun hX ↦ (rank_le_rowZeroCount X).trans (hX.trans hsk)

theorem isClosed_lowRankRowSparseSet (k s : ℕ) (m n : Type*) [Fintype m] [Fintype n] :
    IsClosed (lowRankRowSparseSet k s m n) :=
  (isClosed_lowRankSet k m n).inter (isClosed_rowSparseSet s m n)

/-- Fixed-support low-rank variety `\mathcal{M}_{k,S}`. -/
def fixedSupportLowRankSet (k : ℕ) {m : Type*} (S : Finset m) (n : Type*)
    [Fintype m] [Fintype n] : Set (Matrix m n ℝ) := {X | X.rank ≤ k ∧ X.nonzeroRowFinset ⊆ S}

@[simp, grind =] theorem mem_fixedSupportLowRankSet_iff {k : ℕ} {m : Type*} {S : Finset m}
    {n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} :
    X ∈ fixedSupportLowRankSet k S n ↔ X.rank ≤ k ∧ X.nonzeroRowFinset ⊆ S := Iff.rfl

theorem fixedSupportLowRankSet_nonempty (k : ℕ) {m : Type*} (S : Finset m) (n : Type*)
    [Fintype m] [Fintype n] : (fixedSupportLowRankSet k S n).Nonempty := ⟨0, by simp⟩

theorem fixedSupportLowRankSet_subset_lowRankRowSparseSet {k s : ℕ} {m : Type*} {S : Finset m}
    (hS : S.card ≤ s) (n : Type*) [Fintype m] [Fintype n] :
    fixedSupportLowRankSet k S n ⊆ lowRankRowSparseSet k s m n :=
  fun _ hX ↦ ⟨hX.1, (Finset.card_le_card hX.2).trans hS⟩

/-- Linear measurement operator `X ↦ (⟪A_p, X⟫_F)_p` into `EuclideanSpace ℝ p`. -/
def measurementOp {m n p : Type*} [Fintype m] [Fintype n]
    (A_mat : p → Matrix m n ℝ) : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p where
  toFun X := WithLp.toLp 2 fun i ↦ ⟪A_mat i, X⟫_ℝ
  map_add' X Y := by
    ext i; dsimp
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c X := by
    ext i; dsimp
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem measurementOp_apply {m n p : Type*} [Fintype m] [Fintype n]
    (A_mat : p → Matrix m n ℝ) (X : Matrix m n ℝ) (i : p) :
    measurementOp A_mat X i = ⟪A_mat i, X⟫_ℝ := rfl

theorem measurementOp_eq_iff {m n p : Type*} [Fintype m] [Fintype n]
    (A_mat : p → Matrix m n ℝ) (X : Matrix m n ℝ) (y : EuclideanSpace ℝ p) :
    measurementOp A_mat X = y ↔ ∀ i : p, ⟪A_mat i, X⟫_ℝ = y i :=
  ⟨fun h i ↦ by simpa using congr_fun (congrArg WithLp.ofLp h) i, fun h ↦ by ext i; exact h i⟩

/-- Recovery problem predicate: `A X = y` and `X ∈ lowRankRowSparseSet k s m n`. -/
def IsRecoverySolution {m n p : Type*} [Fintype m] [Fintype n] (k s : ℕ)
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (X : Matrix m n ℝ) : Prop := A X = y ∧ X ∈ lowRankRowSparseSet k s m n

@[simp, grind =] theorem isRecoverySolution_iff {m n p : Type*} [Fintype m] [Fintype n]
    {k s : ℕ} {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p} {y : EuclideanSpace ℝ p}
    {X : Matrix m n ℝ} :
    IsRecoverySolution k s A y X ↔ A X = y ∧ X ∈ lowRankRowSparseSet k s m n := Iff.rfl

end ConstraintSets

/-! ### 3. Row Restriction `X_S` and Pythagorean Identities -/
section RowRestrict

/-- Row restriction `X_S` zeroing all rows outside `S`. -/
def rowRestrict {m n : Type*} (S : Finset m) (X : Matrix m n ℝ) : Matrix m n ℝ := by
  classical exact Matrix.of fun i j ↦ if i ∈ S then X i j else 0

@[simp, grind =] theorem rowRestrict_apply {m n : Type*} [DecidableEq m]
    (S : Finset m) (X : Matrix m n ℝ) (i : m) (j : n) :
    rowRestrict S X i j = if i ∈ S then X i j else 0 := by classical simp [rowRestrict]

private theorem rowRestrict_apply_classical {m n : Type*}
    (S : Finset m) (X : Matrix m n ℝ) (i : m) (j : n) :
    rowRestrict S X i j = @ite ℝ (i ∈ S) (Classical.propDecidable _) (X i j) 0 := by
  classical simp [rowRestrict]

theorem rowRestrict_eq_diagonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    (S : Finset m) (X : Matrix m n ℝ) :
    rowRestrict S X = Matrix.diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) * X := by
  ext i j; rw [rowRestrict_apply, Matrix.diagonal_mul]; split_ifs <;> simp

theorem rowRestrict_eq_self_of_nonzeroRowFinset_subset {m n : Type*} [Fintype m]
    {S : Finset m} {X : Matrix m n ℝ} (hX : X.nonzeroRowFinset ⊆ S) : rowRestrict S X = X := by
  classical
  ext i j; rw [rowRestrict_apply]; split_ifs with hi
  · rfl
  · by_contra hne; exact hi (hX ((X.mem_nonzeroRowFinset_iff i).mpr ⟨j, Ne.symm hne⟩))

theorem nonzeroRowFinset_rowRestrict_subset {m n : Type*} [Fintype m]
    (S : Finset m) (X : Matrix m n ℝ) : (rowRestrict S X).nonzeroRowFinset ⊆ S := by
  classical
  intro i hi; obtain ⟨j, hj⟩ := ((rowRestrict S X).mem_nonzeroRowFinset_iff i).mp hi
  by_contra hiS; rw [rowRestrict_apply_classical] at hj; simp [hiS] at hj

theorem rowZeroCount_rowRestrict_le {m n : Type*} [Fintype m]
    (S : Finset m) (X : Matrix m n ℝ) : rowZeroCount (rowRestrict S X) ≤ S.card :=
  Finset.card_le_card (nonzeroRowFinset_rowRestrict_subset S X)

theorem rank_rowRestrict_le {m n : Type*} [Finite m] [Fintype n]
    (S : Finset m) (X : Matrix m n ℝ) : (rowRestrict S X).rank ≤ X.rank := by
  classical
  have := Fintype.ofFinite m
  have : DecidableEq m := Classical.decEq m
  rw [rowRestrict_eq_diagonal_mul]; exact Matrix.rank_mul_le_right _ _

theorem rowRestrict_mul {m n p : Type*} [Fintype n]
    (S : Finset m) (X : Matrix m n ℝ) (B : Matrix n p ℝ) :
    rowRestrict S (X * B) = rowRestrict S X * B := by
  classical
  ext i j; simp only [rowRestrict_apply_classical, Matrix.mul_apply]; split_ifs <;> simp

theorem rowL2Norm_rowRestrict {m n : Type*} [Fintype n] [DecidableEq m]
    (S : Finset m) (X : Matrix m n ℝ) (i : m) :
    (rowRestrict S X).rowL2Norm i = if i ∈ S then X.rowL2Norm i else 0 := by
  by_cases hi : i ∈ S <;> simp [Matrix.rowL2Norm_def, rowRestrict_apply, hi]

theorem frobenius_inner_rowRestrict_left {m n : Type*} [Fintype m] [Fintype n]
    {S : Finset m} {X Y : Matrix m n ℝ} (hY : Y.nonzeroRowFinset ⊆ S) :
    ⟪rowRestrict S X, Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  classical
  simp only [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowRestrict_apply_classical]; split_ifs with hi
  · rfl
  · have hY0 : Y i j = 0 := by
      by_contra hne; exact hi (hY ((Y.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩))
    simp [hY0]

theorem frobenius_inner_sub_rowRestrict_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {S : Finset m} (X : Matrix m n ℝ) {Y : Matrix m n ℝ} (hY : Y.nonzeroRowFinset ⊆ S) :
    ⟪X - rowRestrict S X, Y⟫_ℝ = 0 := by
  rw [inner_sub_left, frobenius_inner_rowRestrict_left hY, sub_self]

/-- **Pythagorean splitting for `rowRestrict`**. -/
theorem frobenius_norm_sub_sq_eq_add_rowRestrict {m n : Type*} [Fintype m] [Fintype n]
    {S : Finset m} (X : Matrix m n ℝ) {Y : Matrix m n ℝ} (hY : Y.nonzeroRowFinset ⊆ S) :
    ‖X - Y‖ ^ 2 = ‖X - rowRestrict S X‖ ^ 2 + ‖rowRestrict S X - Y‖ ^ 2 := by
  have hsub : (rowRestrict S X - Y).nonzeroRowFinset ⊆ S := by
    classical
    intro i hi; obtain ⟨j, hj⟩ := ((rowRestrict S X - Y).mem_nonzeroRowFinset_iff i).mp hi
    by_contra hiS
    have h2 : Y i j = 0 := by
      by_contra hne; exact hiS (hY ((Y.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩))
    have h0 : rowRestrict S X i j = 0 := by
      rw [rowRestrict_apply_classical]; by_cases h : i ∈ S
      · exact absurd h hiS
      · simp [h]
    rw [Matrix.sub_apply, h0, h2, sub_self] at hj; exact hj rfl
  have hsplit : X - Y = (X - rowRestrict S X) + (rowRestrict S X - Y) := by abel
  conv_lhs => rw [hsplit, norm_add_sq_real, frobenius_inner_sub_rowRestrict_eq_zero X hsub]
  ring

theorem frobenius_norm_sq_rowRestrict {m n : Type*} [Fintype m] [Fintype n]
    (S : Finset m) (X : Matrix m n ℝ) : ‖rowRestrict S X‖ ^ 2 = ∑ i ∈ S, X.rowL2Norm i ^ 2 := by
  classical
  have : DecidableEq m := Classical.decEq m
  rw [frobenius_norm_sq_eq_sum_rowL2Norm_sq]
  simp_rw [rowL2Norm_rowRestrict, apply_ite (· ^ 2), zero_pow two_ne_zero]
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

theorem frobenius_norm_sub_rowRestrict_sq {m n : Type*} [Fintype m] [Fintype n]
    (S : Finset m) (X : Matrix m n ℝ) :
    ‖X - rowRestrict S X‖ ^ 2 = ‖X‖ ^ 2 - ‖rowRestrict S X‖ ^ 2 := by
  have h := frobenius_norm_sub_sq_eq_add_rowRestrict (S := S) X (Y := (0 : Matrix m n ℝ)) (by simp)
  rw [sub_zero, sub_zero] at h; linarith

end RowRestrict

/-! ### 4. Exact Projections onto `\mathcal{N}_s`, `\mathcal{M}_k`, and `\mathcal{M}_{k,S}` -/
section ComponentProjections

private lemma sum_sq_rowL2Norm_le_of_isTopMagnitudeSupport {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} {X : Matrix m n ℝ} {S T : Finset m}
    (hS : Matrix.IsTopMagnitudeSupport s X.rowL2Norm S) (hT : T.card ≤ s) :
    (∑ i ∈ T, X.rowL2Norm i ^ 2) ≤ ∑ i ∈ S, X.rowL2Norm i ^ 2 := by
  classical
  have hT_le_S : T.card ≤ S.card := hS.1 ▸ le_min hT (Finset.card_le_univ T)
  have hcard_sdiff : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T; rw [Finset.inter_comm S T] at h2; omega
  have hsdiff_le : (∑ i' ∈ T \ S, X.rowL2Norm i' ^ 2) ≤ ∑ i ∈ S \ T, X.rowL2Norm i ^ 2 := by
    by_cases hemp : (T \ S) = ∅
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (T \ S) (fun i' ↦ X.rowL2Norm i' ^ 2)
      (Finset.nonempty_iff_ne_empty.mpr hemp)
    refine ((Finset.sum_le_card_nsmul _ _ _ hmax).trans (nsmul_le_nsmul_left
      (sq_nonneg (X.rowL2Norm i₀)) hcard_sdiff)).trans (Finset.card_nsmul_le_sum (S \ T)
      (fun i ↦ X.rowL2Norm i ^ 2) (X.rowL2Norm i₀ ^ 2) fun i hi ↦ ?_)
    have hle := hS.2 i (Finset.mem_sdiff.mp hi).1 i₀ (Finset.mem_sdiff.mp hi₀).2
    rw [abs_of_nonneg (X.rowL2Norm_nonneg _), abs_of_nonneg (X.rowL2Norm_nonneg _)] at hle
    exact pow_le_pow_left₀ (X.rowL2Norm_nonneg _) hle 2
  have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T S) (f := (X.rowL2Norm · ^ 2))).symm
  have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter S T) (f := (X.rowL2Norm · ^ 2))).symm
  rw [Finset.sdiff_union_inter] at h1 h2; rw [Finset.inter_comm S T] at h2; linarith

private lemma isTopMagnitudeSupport_rowL2Norm_of_max {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} {X : Matrix m n ℝ} {S : Finset m} (hcard : S.card = min s (Fintype.card m))
    (hmax : ∀ T : Finset m, T.card ≤ s →
      (∑ i ∈ T, X.rowL2Norm i ^ 2) ≤ ∑ i ∈ S, X.rowL2Norm i ^ 2) :
    Matrix.IsTopMagnitudeSupport s X.rowL2Norm S := by
  classical
  have : DecidableEq m := Classical.decEq m
  refine ⟨hcard, fun i hi i' hi' ↦ ?_⟩
  have hi'_not : i' ∉ S.erase i := fun hm ↦ hi' (Finset.mem_of_mem_erase hm)
  have hle := hmax (insert i' (S.erase i)) (by
    rw [Finset.card_insert_of_notMem hi'_not, Finset.card_erase_of_mem hi,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩), hcard]; exact min_le_left _ _)
  rw [Finset.sum_insert hi'_not] at hle
  have hS := Finset.add_sum_erase S (fun k ↦ X.rowL2Norm k ^ 2) hi
  rw [abs_of_nonneg (X.rowL2Norm_nonneg _), abs_of_nonneg (X.rowL2Norm_nonneg _)]
  exact (sq_le_sq₀ (X.rowL2Norm_nonneg _) (X.rowL2Norm_nonneg _)).mp (by linarith)

/-- Exact top-`s` Euclidean row-norm characterization of `metricProjSet (rowSparseSet s m n)`. -/
theorem mem_metricProjSet_rowSparseSet_iff {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} {X Y : Matrix m n ℝ} :
    Y ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X ↔
      ∃ S : Finset m, Matrix.IsTopMagnitudeSupport s X.rowL2Norm S ∧ Y = rowRestrict S X := by
  classical
  let S₀ := (Matrix.exists_isTopMagnitudeSupport s X.rowL2Norm).choose
  have hS₀ := (Matrix.exists_isTopMagnitudeSupport s X.rowL2Norm).choose_spec
  have hS₀_card : S₀.card ≤ s := hS₀.1 ▸ min_le_left _ _
  have hS₀_mem : rowRestrict S₀ X ∈ rowSparseSet s m n :=
    (rowZeroCount_rowRestrict_le S₀ X).trans hS₀_card
  have hZ_ge : ∀ Z ∈ rowSparseSet s m n, ‖X - rowRestrict S₀ X‖ ^ 2 ≤ ‖X - Z‖ ^ 2 := fun Z hZ ↦ by
    have hs := frobenius_norm_sub_sq_eq_add_rowRestrict X
      (Y := Z) (S := Z.nonzeroRowFinset) Finset.Subset.rfl
    rw [frobenius_norm_sub_rowRestrict_sq, frobenius_norm_sq_rowRestrict] at hs
    rw [frobenius_norm_sub_rowRestrict_sq, frobenius_norm_sq_rowRestrict]
    linarith [sum_sq_rowL2Norm_le_of_isTopMagnitudeSupport hS₀ hZ,
      sq_nonneg ‖rowRestrict Z.nonzeroRowFinset X - Z‖]
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (rowSparseSet_nonempty s m n)]
  refine ⟨fun ⟨hY_mem, hY_le⟩ ↦ ?_, fun ⟨S, hS, hYeq⟩ ↦ ?_⟩
  · have hY_sq : ‖X - Y‖ ^ 2 = ‖X - rowRestrict S₀ X‖ ^ 2 := le_antisymm (pow_le_pow_left₀
      (norm_nonneg _) (by simpa [dist_eq_norm] using hY_le _ hS₀_mem) 2) (hZ_ge Y hY_mem)
    let T := Y.nonzeroRowFinset
    have hs := frobenius_norm_sub_sq_eq_add_rowRestrict X (Y := Y) (S := T) Finset.Subset.rfl
    rw [hY_sq, frobenius_norm_sub_rowRestrict_sq, frobenius_norm_sub_rowRestrict_sq,
      frobenius_norm_sq_rowRestrict, frobenius_norm_sq_rowRestrict] at hs
    have hmaxT := sum_sq_rowL2Norm_le_of_isTopMagnitudeSupport hS₀ hY_mem
    have hdiff0 : ‖rowRestrict T X - Y‖ ^ 2 = 0 := by linarith [sq_nonneg ‖rowRestrict T X - Y‖]
    have hY_eq : Y = rowRestrict T X :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))).symm
    have hsumT : (∑ i ∈ T, X.rowL2Norm i ^ 2) = ∑ i ∈ S₀, X.rowL2Norm i ^ 2 := by linarith
    let r := min s (Fintype.card m)
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := Tᶜ) (n := r - T.card) (by
      rw [Finset.card_compl]; have : r ≤ Fintype.card m := min_le_right _ _
      have : T.card ≤ Fintype.card m := Finset.card_le_univ T; omega)
    have hdisj : Disjoint T E :=
      Finset.disjoint_left.mpr fun i hiT hiE ↦ (Finset.mem_compl.mp (hE_sub hiE)) hiT
    have hTE_card : (T ∪ E).card = r := by
      rw [Finset.card_union_of_disjoint hdisj, hE_card]
      have : T.card ≤ r := le_min hY_mem (Finset.card_le_univ T); omega
    have hTE_max := sum_sq_rowL2Norm_le_of_isTopMagnitudeSupport hS₀
      (T := T ∪ E) (hTE_card ▸ min_le_left _ _)
    rw [Finset.sum_union hdisj, hsumT] at hTE_max
    have hE_zero : ∀ i ∈ E, X.rowL2Norm i = 0 := fun i hiE ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        (le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) i hiE
    have hE_sum : (∑ i ∈ E, X.rowL2Norm i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hE_zero i hi]
    have hTE_sum : (∑ i ∈ T ∪ E, X.rowL2Norm i ^ 2) = ∑ i ∈ S₀, X.rowL2Norm i ^ 2 := by
      rw [Finset.sum_union hdisj, hsumT, hE_sum, add_zero]
    refine ⟨T ∪ E, isTopMagnitudeSupport_rowL2Norm_of_max hTE_card fun U hU ↦
      hTE_sum ▸ sum_sq_rowL2Norm_le_of_isTopMagnitudeSupport hS₀ hU, ?_⟩
    rw [hY_eq]; ext i j; rw [rowRestrict_apply, rowRestrict_apply]
    by_cases hiT : i ∈ T <;> by_cases hiE : i ∈ E
    · simp only [Finset.mem_union, hiT, hiE, or_self, ↓reduceIte]
    · simp only [Finset.mem_union, hiT, hiE, or_false, ↓reduceIte]
    · simp only [Finset.mem_union, hiT, hiE, false_or, ↓reduceIte]
      exact (congr_fun ((X.rowL2Norm_eq_zero_iff i).mp (hE_zero i hiE)) j).symm
    · simp only [Finset.mem_union, hiT, hiE, or_self, ↓reduceIte]
  · subst hYeq
    refine ⟨(rowZeroCount_rowRestrict_le S X).trans (hS.1 ▸ min_le_left _ _), fun Z hZ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖X - rowRestrict S X‖ ^ 2 = ‖X - rowRestrict S₀ X‖ ^ 2 := by
      rw [frobenius_norm_sub_rowRestrict_sq, frobenius_norm_sub_rowRestrict_sq,
        frobenius_norm_sq_rowRestrict, frobenius_norm_sq_rowRestrict]
      have h1 := sum_sq_rowL2Norm_le_of_isTopMagnitudeSupport hS hS₀_card
      have h2 := sum_sq_rowL2Norm_le_of_isTopMagnitudeSupport hS₀ (hS.1 ▸ min_le_left _ _)
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq.le.trans (hZ_ge Z hZ))

/-- Canonical row hard-thresholding `\mathbf{H}_s(X)`. -/
def rowHardThreshold {m n : Type*} [Fintype m] [Fintype n] (s : ℕ) (X : Matrix m n ℝ) :
    Matrix m n ℝ := rowRestrict (Matrix.exists_isTopMagnitudeSupport s X.rowL2Norm).choose X

theorem rowHardThreshold_mem_metricProjSet {m n : Type*} [Fintype m] [Fintype n]
    (s : ℕ) (X : Matrix m n ℝ) :
    rowHardThreshold s X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X :=
  mem_metricProjSet_rowSparseSet_iff.mpr
    ⟨_, (Matrix.exists_isTopMagnitudeSupport s X.rowL2Norm).choose_spec, rfl⟩

theorem metricProjSet_rowSparseSet_nonempty {m n : Type*} [Fintype m] [Fintype n]
    (s : ℕ) (X : Matrix m n ℝ) : (NormedSpace.metricProjSet (rowSparseSet s m n) X).Nonempty :=
  ⟨rowHardThreshold s X, rowHardThreshold_mem_metricProjSet s X⟩

theorem truncatedSVD_mem_metricProjSet_lowRankSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (k : ℕ) (X : Matrix m n ℝ) :
    X.truncatedSVD k ∈ NormedSpace.metricProjSet (lowRankSet k m n) X := by
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty k m n)]
  refine ⟨X.rank_truncatedSVD_le k, fun Z hZ ↦ ?_⟩; rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [X.frobenius_norm_sub_truncatedSVD_sq k]
  exact X.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hZ

theorem bestRankApprox_mem_metricProjSet_lowRankSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (k : ℕ) (X : Matrix m n ℝ) :
    Matrix.bestRankApprox k X ∈ NormedSpace.metricProjSet (lowRankSet k m n) X := by
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty k m n)]
  refine ⟨Matrix.rank_bestRankApprox_le k X, fun Z hZ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev X (Matrix.bestRankApprox k X), norm_sub_rev X Z,
    frobenius_norm_eq_matrixFrobNorm, frobenius_norm_eq_matrixFrobNorm]
  exact Matrix.matrixFrobNorm_bestRankApprox_sub_le X hZ

theorem metricProjSet_lowRankSet_nonempty {m n : Type*} [Fintype m] [Fintype n]
    (k : ℕ) (X : Matrix m n ℝ) : (NormedSpace.metricProjSet (lowRankSet k m n) X).Nonempty := by
  classical exact ⟨X.truncatedSVD k, truncatedSVD_mem_metricProjSet_lowRankSet k X⟩

/-- Mirsky–Eckart–Young characterization of `NormedSpace.metricProjSet (lowRankSet k m n) X`. -/
theorem mem_metricProjSet_lowRankSet_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {k : ℕ} {X Y : Matrix m n ℝ} :
    Y ∈ NormedSpace.metricProjSet (lowRankSet k m n) X ↔ Y.rank ≤ k ∧
      ‖X - Y‖ ^ 2 = ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
        (X.toEuclideanLin.singularValues j) ^ 2 := by
  have hT := truncatedSVD_mem_metricProjSet_lowRankSet k X
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty k m n)] at hT ⊢
  refine ⟨fun ⟨hYk, hle⟩ ↦ ⟨hYk, ?_⟩, fun ⟨hYk, hsq⟩ ↦ ⟨hYk, fun Z hZ ↦ ?_⟩⟩
  · have hnorm : ‖X - Y‖ = ‖X - X.truncatedSVD k‖ := le_antisymm
      (by simpa [dist_eq_norm] using hle _ hT.1) (by simpa [dist_eq_norm] using hT.2 Y hYk)
    rw [hnorm, X.frobenius_norm_sub_truncatedSVD_sq k]
  · rw [dist_eq_norm, dist_eq_norm]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hsq]; exact X.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hZ

/-- **Row-space projection identity**: every `Y ∈ metricProjSet (lowRankSet k m n) X` satisfies
`Y = X * Matrix.rowProj Y`. -/
theorem eq_mul_rowProj_of_mem_metricProjSet_lowRankSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k : ℕ} {X Y : Matrix m n ℝ}
    (hY : Y ∈ NormedSpace.metricProjSet (lowRankSet k m n) X) : Y = X * Matrix.rowProj Y := by
  let P := Matrix.rowProj Y; let Z := X * P
  have hP_sym : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.conjTranspose_rowProj Y
  have h0 : P * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.rowProj_mul_self Y, sub_self]
  have horth : ⟪X - Z, Z - Y⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      show X - Z = X * (1 - P) by simp [Z, Matrix.mul_sub],
      show Z - Y = (X - Y) * P by rw [Matrix.sub_mul, Matrix.mul_rowProj_self_matrix Y],
      Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hP_sym,
      ← Matrix.mul_assoc ((1 - P) * Xᵀ), Matrix.trace_mul_comm _ P,
      ← Matrix.mul_assoc P ((1 - P) * Xᵀ), ← Matrix.mul_assoc P (1 - P), h0,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have hpyth : ‖X - Y‖ ^ 2 = ‖X - Z‖ ^ 2 + ‖Z - Y‖ ^ 2 := by
    conv_lhs => rw [show X - Y = (X - Z) + (Z - Y) by abel, norm_add_sq_real, horth]
    ring
  have hle : ‖X - Y‖ ^ 2 ≤ ‖X - Z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by
    simpa [dist_eq_norm] using ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
      (lowRankSet_nonempty k m n)).mp hY).2 Z
      ((Matrix.rank_mul_le_right X P).trans ((Matrix.rank_rowProj Y).symm ▸ hY.1))) 2
  have hZY0 : ‖Z - Y‖ ^ 2 = 0 := by linarith [sq_nonneg ‖Z - Y‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hZY0))).symm

theorem nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet {m n : Type*} [Fintype m]
    [Fintype n] {k : ℕ} {X Y : Matrix m n ℝ}
    (hY : Y ∈ NormedSpace.metricProjSet (lowRankSet k m n) X) :
    Y.nonzeroRowFinset ⊆ X.nonzeroRowFinset := by
  classical
  rw [eq_mul_rowProj_of_mem_metricProjSet_lowRankSet hY]
  exact Matrix.nonzeroRowFinset_mul_subset X (Matrix.rowProj Y)

theorem rowZeroCount_le_of_mem_metricProjSet_lowRankSet {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} {X Y : Matrix m n ℝ} (hY : Y ∈ NormedSpace.metricProjSet (lowRankSet k m n) X) :
    rowZeroCount Y ≤ rowZeroCount X :=
  Finset.card_le_card (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet hY)

/-- Metric projection onto `fixedSupportLowRankSet k S n` equals projection of `X_S` onto
`lowRankSet k m n`. -/
theorem metricProjSet_fixedSupportLowRankSet_eq {m n : Type*} [Fintype m] [Fintype n]
    (k : ℕ) (S : Finset m) (X : Matrix m n ℝ) :
    NormedSpace.metricProjSet (fixedSupportLowRankSet k S n) X =
      NormedSpace.metricProjSet (lowRankSet k m n) (rowRestrict S X) := by
  classical
  ext Z
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (fixedSupportLowRankSet_nonempty k S n),
    NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty k m n)]
  have hT_mem := truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S X)
  have hT_supp : ((rowRestrict S X).truncatedSVD k).nonzeroRowFinset ⊆ S :=
    (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet hT_mem).trans
      (nonzeroRowFinset_rowRestrict_subset S X)
  refine ⟨fun ⟨⟨hZk, hZS⟩, hmin⟩ ↦ ⟨hZk, fun W hW ↦ ?_⟩,
    fun ⟨hZk, hmin⟩ ↦ ⟨⟨hZk, ?_⟩, fun W hW ↦ ?_⟩⟩
  · have hmin' := hmin _ ⟨(rowRestrict S X).rank_truncatedSVD_le k, hT_supp⟩
    rw [dist_eq_norm, dist_eq_norm] at hmin'
    have hle := pow_le_pow_left₀ (norm_nonneg _) hmin' 2
    rw [frobenius_norm_sub_sq_eq_add_rowRestrict X hZS,
      frobenius_norm_sub_sq_eq_add_rowRestrict X hT_supp] at hle
    have hTW' := ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
      (lowRankSet_nonempty k m n)).mp hT_mem).2 W hW
    rw [dist_eq_norm, dist_eq_norm] at hTW'
    have hTW := pow_le_pow_left₀ (norm_nonneg _) hTW' 2
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · exact (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet
      ((NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty k m n)).mpr
        ⟨hZk, hmin⟩)).trans (nonzeroRowFinset_rowRestrict_subset S X)
  · have hZS := (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet
      ((NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty k m n)).mpr
        ⟨hZk, hmin⟩)).trans (nonzeroRowFinset_rowRestrict_subset S X)
    have hmin' := hmin W hW.1
    rw [dist_eq_norm, dist_eq_norm] at hmin'
    have hle := pow_le_pow_left₀ (norm_nonneg _) hmin' 2
    rw [dist_eq_norm, dist_eq_norm]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sub_sq_eq_add_rowRestrict X hZS,
      frobenius_norm_sub_sq_eq_add_rowRestrict X hW.2]; linarith

theorem metricProjSet_fixedSupportLowRankSet_nonempty {m n : Type*} [Fintype m] [Fintype n]
    (k : ℕ) (S : Finset m) (X : Matrix m n ℝ) :
    (NormedSpace.metricProjSet (fixedSupportLowRankSet k S n) X).Nonempty := by
  rw [metricProjSet_fixedSupportLowRankSet_eq]; exact metricProjSet_lowRankSet_nonempty k _

end ComponentProjections

/-! ### 5. Exact Metric Projection onto `\mathcal{M}_{k,s}` -/
section ExactLowRankSparseProjection

/-- Sum of squares of top `k` singular values `\sigma_1^2(A) + \dots + \sigma_k^2(A)`. -/
def topSingularSqSum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k : ℕ) (A : Matrix m n ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter
      (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < k),
    (A.toEuclideanLin.singularValues j) ^ 2

theorem frobenius_norm_sq_sub_truncatedSVD_add_topSingularSqSum {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) :
    ‖A - A.truncatedSVD k‖ ^ 2 + topSingularSqSum k A = ‖A‖ ^ 2 := by
  have h0 := A.frobenius_norm_sub_truncatedSVD_sq 0
  rw [A.truncatedSVD_zero, sub_zero, show Finset.univ.filter (fun j : Fin
      (min (Fintype.card n) (Fintype.card m)) ↦ 0 ≤ (j : ℕ)) = Finset.univ by ext; simp] at h0
  rw [A.frobenius_norm_sub_truncatedSVD_sq k, topSingularSqSum, h0]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < k)
    (fun j ↦ (A.toEuclideanLin.singularValues j) ^ 2)
  rw [show Finset.univ.filter (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
      ¬ (j : ℕ) < k) = Finset.univ.filter (fun j : Fin
      (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)) by ext; simp [not_lt]] at hpart
  linarith

theorem frobenius_norm_sub_truncatedSVD_sq_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k : ℕ) (A : Matrix m n ℝ) : ‖A - A.truncatedSVD k‖ ^ 2 = ‖A‖ ^ 2 - topSingularSqSum k A := by
  linarith [frobenius_norm_sq_sub_truncatedSVD_add_topSingularSqSum k A]

/-- Exact squared distance to `(rowRestrict S X).truncatedSVD k` (correcting line 216 of the
source proof). -/
theorem frobenius_norm_sub_truncatedSVD_rowRestrict_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (S : Finset m) (k : ℕ) (X : Matrix m n ℝ) :
    ‖X - (rowRestrict S X).truncatedSVD k‖ ^ 2 =
      ‖X‖ ^ 2 - topSingularSqSum k (rowRestrict S X) := by
  have hsupp : ((rowRestrict S X).truncatedSVD k).nonzeroRowFinset ⊆ S :=
    (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet
      (truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S X))).trans
      (nonzeroRowFinset_rowRestrict_subset S X)
  rw [frobenius_norm_sub_sq_eq_add_rowRestrict X hsupp, frobenius_norm_sub_rowRestrict_sq,
    frobenius_norm_sub_truncatedSVD_sq_eq]; ring

theorem topSingularSqSum_rowRestrict_mono {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {S₁ S₂ : Finset m} (hS : S₁ ⊆ S₂) (k : ℕ) (X : Matrix m n ℝ) :
    topSingularSqSum k (rowRestrict S₁ X) ≤ topSingularSqSum k (rowRestrict S₂ X) := by
  let T₁ := (rowRestrict S₁ X).truncatedSVD k
  have hT₁_supp : T₁.nonzeroRowFinset ⊆ S₂ :=
    (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet
      (truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S₁ X))).trans
      ((nonzeroRowFinset_rowRestrict_subset S₁ X).trans hS)
  have hopt := (NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty k m n)).mp
    (truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S₂ X))
  have hle_dist := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [dist_eq_norm] using hopt.2 T₁ ((rowRestrict S₁ X).rank_truncatedSVD_le k)) 2
  have hsplit := frobenius_norm_sub_sq_eq_add_rowRestrict X (S := S₂) hT₁_supp
  rw [frobenius_norm_sub_truncatedSVD_rowRestrict_sq] at hsplit
  have hsq2 := frobenius_norm_sub_truncatedSVD_rowRestrict_sq S₂ k X
  have hsupp2 : ((rowRestrict S₂ X).truncatedSVD k).nonzeroRowFinset ⊆ S₂ :=
    (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet
      (truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S₂ X))).trans
      (nonzeroRowFinset_rowRestrict_subset S₂ X)
  rw [frobenius_norm_sub_sq_eq_add_rowRestrict X hsupp2] at hsq2
  linarith

private lemma frobenius_norm_sub_sq_of_mem_fixedSupportLowRankSet {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (k : ℕ) (S : Finset m) (X : Matrix m n ℝ)
    {Z : Matrix m n ℝ} (hZ : Z ∈ fixedSupportLowRankSet k S n) :
    ‖X‖ ^ 2 - topSingularSqSum k (rowRestrict S X) ≤ ‖X - Z‖ ^ 2 ∧
      (‖X - Z‖ ^ 2 = ‖X‖ ^ 2 - topSingularSqSum k (rowRestrict S X) ↔
        Z ∈ NormedSpace.metricProjSet (lowRankSet k m n) (rowRestrict S X)) := by
  have hT := (NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty k m n)).mp
    (truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S X))
  have hZ_split := frobenius_norm_sub_sq_eq_add_rowRestrict X hZ.2
  have hT_supp : ((rowRestrict S X).truncatedSVD k).nonzeroRowFinset ⊆ S :=
    (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet
      (truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S X))).trans
      (nonzeroRowFinset_rowRestrict_subset S X)
  have hT_split := frobenius_norm_sub_sq_eq_add_rowRestrict X hT_supp
  rw [frobenius_norm_sub_truncatedSVD_rowRestrict_sq] at hT_split
  have hle_T := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hT.2 Z hZ.1) 2
  refine ⟨by linarith, ?_⟩
  rw [← metricProjSet_fixedSupportLowRankSet_eq,
    NormedSpace.mem_metricProjSet_iff_forall_dist_le (fixedSupportLowRankSet_nonempty k S n)]
  refine ⟨fun heq ↦ ⟨hZ, fun W hW ↦ ?_⟩, fun ⟨_, hmin⟩ ↦ ?_⟩
  · have hW_le := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hT.2 W hW.1) 2
    have hW_split := frobenius_norm_sub_sq_eq_add_rowRestrict X hW.2
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · have hmin' := hmin _ ⟨(rowRestrict S X).rank_truncatedSVD_le k, hT_supp⟩
    rw [dist_eq_norm, dist_eq_norm] at hmin'
    have hle1 := pow_le_pow_left₀ (norm_nonneg _) hmin' 2
    rw [frobenius_norm_sub_truncatedSVD_rowRestrict_sq] at hle1; linarith

/-- General characterization of `NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X`. -/
theorem mem_metricProjSet_lowRankRowSparseSet_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {k s : ℕ} {X Z : Matrix m n ℝ} :
    Z ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X ↔
      ∃ S' : Finset m, S'.card = min s (Fintype.card m) ∧
        (∀ S : Finset m, S.card ≤ s →
          topSingularSqSum k (rowRestrict S X) ≤ topSingularSqSum k (rowRestrict S' X)) ∧
        Z ∈ NormedSpace.metricProjSet (lowRankSet k m n) (rowRestrict S' X) := by
  classical
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankRowSparseSet_nonempty k s m n)]
  constructor
  · rintro ⟨⟨hZk, hZs⟩, hmin⟩
    let r := min s (Fintype.card m); let T := Z.nonzeroRowFinset
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := Tᶜ) (n := r - T.card) (by
      rw [Finset.card_compl]; have : r ≤ Fintype.card m := min_le_right _ _
      have : T.card ≤ Fintype.card m := Finset.card_le_univ T; omega)
    have hdisj : Disjoint T E :=
      Finset.disjoint_left.mpr fun i hiT hiE ↦ (Finset.mem_compl.mp (hE_sub hiE)) hiT
    let S' := T ∪ E
    have hS'_card : S'.card = r := by
      rw [Finset.card_union_of_disjoint hdisj, hE_card]
      have : T.card ≤ r := le_min hZs (Finset.card_le_univ T); omega
    have hZ_fixed : Z ∈ fixedSupportLowRankSet k S' n := ⟨hZk, Finset.subset_union_left⟩
    have hZ_min_S' : Z ∈ NormedSpace.metricProjSet (fixedSupportLowRankSet k S' n) X := by
      rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (fixedSupportLowRankSet_nonempty k S' n)]
      exact ⟨hZ_fixed, fun W hW ↦ hmin W
        (fixedSupportLowRankSet_subset_lowRankRowSparseSet (hS'_card ▸ min_le_left _ _) n hW)⟩
    rw [metricProjSet_fixedSupportLowRankSet_eq] at hZ_min_S'
    refine ⟨S', hS'_card, fun S hS ↦ ?_, hZ_min_S'⟩
    have hZ_eq :=
      ((frobenius_norm_sub_sq_of_mem_fixedSupportLowRankSet k S' X hZ_fixed).2).mpr hZ_min_S'
    have hTS_mem : (rowRestrict S X).truncatedSVD k ∈ lowRankRowSparseSet k s m n :=
      ⟨(rowRestrict S X).rank_truncatedSVD_le k,
        (Finset.card_le_card ((nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet
          (truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S X))).trans
          (nonzeroRowFinset_rowRestrict_subset S X))).trans hS⟩
    have hle := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hmin _ hTS_mem) 2
    rw [hZ_eq, frobenius_norm_sub_truncatedSVD_rowRestrict_sq] at hle; linarith
  · rintro ⟨S', hS'_card, hmax, hZ⟩
    have hZ_fixed : Z ∈ fixedSupportLowRankSet k S' n := by
      have hZm := hZ; rw [← metricProjSet_fixedSupportLowRankSet_eq] at hZm; exact hZm.1
    have hZ_eq := ((frobenius_norm_sub_sq_of_mem_fixedSupportLowRankSet k S' X hZ_fixed).2).mpr hZ
    have hsub :=
      fixedSupportLowRankSet_subset_lowRankRowSparseSet (k := k) (hS'_card ▸ min_le_left _ _) n
    refine ⟨hsub hZ_fixed, fun W hW ↦ ?_⟩
    have hW_lb := (frobenius_norm_sub_sq_of_mem_fixedSupportLowRankSet k W.nonzeroRowFinset X
      ⟨hW.1, Finset.Subset.rfl⟩).1
    have hmaxW := hmax W.nonzeroRowFinset hW.2
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Exact characterization of `NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X` when
`s ≤ Fintype.card m`. -/
theorem mem_metricProjSet_lowRankRowSparseSet_iff_of_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {k s : ℕ} (hs : s ≤ Fintype.card m) {X Z : Matrix m n ℝ} :
    Z ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X ↔
      ∃ S' : Finset m, S'.card = s ∧
        (∀ S : Finset m, S.card = s →
          topSingularSqSum k (rowRestrict S X) ≤ topSingularSqSum k (rowRestrict S' X)) ∧
        Z ∈ NormedSpace.metricProjSet (lowRankSet k m n) (rowRestrict S' X) := by
  classical
  rw [mem_metricProjSet_lowRankRowSparseSet_iff, min_eq_left hs]
  refine exists_congr fun S' ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h S hS ↦ h S hS.le, fun h S hS ↦ ?_⟩
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := Sᶜ) (n := s - S.card)
    (by rw [Finset.card_compl]; have := Finset.card_le_univ S; omega)
  have hdisj : Disjoint S E :=
    Finset.disjoint_left.mpr fun i hiS hiE ↦ (Finset.mem_compl.mp (hE_sub hiE)) hiS
  exact (topSingularSqSum_rowRestrict_mono Finset.subset_union_left k X).trans
    (h (S ∪ E) (by rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega))

theorem metricProjSet_lowRankRowSparseSet_nonempty {m n : Type*} [Fintype m] [Fintype n]
    (k s : ℕ) (X : Matrix m n ℝ) :
    (NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X).Nonempty := by
  classical
  let r := min s (Fintype.card m)
  obtain ⟨S', hS'_mem, hS'_max⟩ := Finset.exists_max_image (Finset.univ.powersetCard r)
    (fun S ↦ topSingularSqSum k (rowRestrict S X))
    (Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; exact min_le_right _ _))
  refine ⟨(rowRestrict S' X).truncatedSVD k, mem_metricProjSet_lowRankRowSparseSet_iff.mpr
    ⟨S', (Finset.mem_powersetCard.mp hS'_mem).2, fun S hS ↦ ?_,
      truncatedSVD_mem_metricProjSet_lowRankSet k (rowRestrict S' X)⟩⟩
  have hSr : S.card ≤ r := le_min hS (Finset.card_le_univ S)
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := Sᶜ) (n := r - S.card)
    (by rw [Finset.card_compl]; have := Finset.card_le_univ S
        have : r ≤ Fintype.card m := min_le_right _ _; omega)
  have hdisj : Disjoint S E :=
    Finset.disjoint_left.mpr fun i hiS hiE ↦ (Finset.mem_compl.mp (hE_sub hiE)) hiS
  exact (topSingularSqSum_rowRestrict_mono Finset.subset_union_left k X).trans
    (hS'_max (S ∪ E) (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega⟩))

end ExactLowRankSparseProjection

/-! ### 6. Quasi-Optimal Projections `\mathbf{P}_{k,s}`, `\hat{\mathbf{P}}_{k,s}` & Remark 2.3 -/
section QuasiOptimal

/-- Canonical quasi-optimal projection `\mathbf{P}_{k,s}(X) = \mathbf{T}_k(\mathbf{H}_s(X))`. -/
def quasiProj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k s : ℕ) (X : Matrix m n ℝ) : Matrix m n ℝ := Matrix.bestRankApprox k (rowHardThreshold s X)

theorem quasiProj_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k s : ℕ) (X : Matrix m n ℝ) :
    quasiProj k s X = Matrix.bestRankApprox k (rowHardThreshold s X) := rfl

/-- Canonical reversed quasi-optimal projection `\hat{\mathbf{P}}_{k,s}(X)`. -/
def quasiProjRev {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k s : ℕ) (X : Matrix m n ℝ) : Matrix m n ℝ := rowHardThreshold s (Matrix.bestRankApprox k X)

theorem quasiProjRev_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k s : ℕ) (X : Matrix m n ℝ) :
    quasiProjRev k s X = rowHardThreshold s (Matrix.bestRankApprox k X) := rfl

theorem mem_lowRankRowSparseSet_of_mem_metricProjSet_lowRankSet_rowSparseSet {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {X H_X P_X : Matrix m n ℝ}
    (hH : H_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X)
    (hP : P_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) H_X) :
    P_X ∈ lowRankRowSparseSet k s m n :=
  ⟨hP.1, (rowZeroCount_le_of_mem_metricProjSet_lowRankSet hP).trans hH.1⟩

theorem mem_lowRankRowSparseSet_of_mem_metricProjSet_rowSparseSet_lowRankSet {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {X T_X Phat_X : Matrix m n ℝ}
    (hT : T_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) X)
    (hP : Phat_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) T_X) :
    Phat_X ∈ lowRankRowSparseSet k s m n := by
  obtain ⟨S, _, rfl⟩ := mem_metricProjSet_rowSparseSet_iff.mp hP
  exact ⟨(rank_rowRestrict_le S T_X).trans hT.1, hP.1⟩

theorem quasiProj_mem_lowRankRowSparseSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k s : ℕ) (X : Matrix m n ℝ) : quasiProj k s X ∈ lowRankRowSparseSet k s m n :=
  mem_lowRankRowSparseSet_of_mem_metricProjSet_lowRankSet_rowSparseSet
    (rowHardThreshold_mem_metricProjSet s X)
    (bestRankApprox_mem_metricProjSet_lowRankSet k (rowHardThreshold s X))

theorem quasiProjRev_mem_lowRankRowSparseSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k s : ℕ) (X : Matrix m n ℝ) : quasiProjRev k s X ∈ lowRankRowSparseSet k s m n :=
  mem_lowRankRowSparseSet_of_mem_metricProjSet_rowSparseSet_lowRankSet
    (bestRankApprox_mem_metricProjSet_lowRankSet k X)
    (rowHardThreshold_mem_metricProjSet s (Matrix.bestRankApprox k X))

private lemma frobenius_inner_mul_one_sub_rowProj_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A B Y : Matrix m n ℝ) :
    ⟪A * (1 - Matrix.rowProj Y), B * Matrix.rowProj Y⟫_ℝ = 0 := by
  let P := Matrix.rowProj Y
  have hP_sym : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.conjTranspose_rowProj Y
  have h0 : P * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.rowProj_mul_self Y, sub_self]
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_one, hP_sym, ← Matrix.mul_assoc ((1 - P) * Aᵀ), Matrix.trace_mul_comm _ P,
    ← Matrix.mul_assoc P ((1 - P) * Aᵀ), ← Matrix.mul_assoc P (1 - P), h0, Matrix.zero_mul,
    Matrix.zero_mul, Matrix.trace_zero]

private lemma frobenius_norm_mul_rowProj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A Y : Matrix m n ℝ) :
    ‖A * Matrix.rowProj Y‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  conv_rhs => rw [show A = A * (1 - Matrix.rowProj Y) + A * Matrix.rowProj Y by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]]
  rw [norm_add_sq_real, frobenius_inner_mul_one_sub_rowProj_right]
  linarith [sq_nonneg ‖A * (1 - Matrix.rowProj Y)‖]

private lemma quasiProj_sq_bound_aux {m n : Type*} [Fintype m] [Fintype n]
    {k s : ℕ} {X H_X P_X : Matrix m n ℝ}
    (hH : H_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X)
    (hP : P_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) H_X)
    {T_X : Matrix m n ℝ} (hT : T_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) X) :
    ‖X - P_X‖ ^ 2 ≤ ‖X - T_X‖ ^ 2 + ‖X - H_X‖ ^ 2 := by
  classical
  obtain ⟨S, _, hHeq⟩ := mem_metricProjSet_rowSparseSet_iff.mp hH; subst hHeq
  have hT_eq : T_X = X * Matrix.rowProj T_X := eq_mul_rowProj_of_mem_metricProjSet_lowRankSet hT
  let P := Matrix.rowProj T_X; let W := rowRestrict S X * P
  have hW_rk : W.rank ≤ k :=
    (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_rowProj T_X).symm ▸ hT.1)
  have hW_supp : W.nonzeroRowFinset ⊆ S :=
    (Matrix.nonzeroRowFinset_mul_subset _ _).trans (nonzeroRowFinset_rowRestrict_subset S X)
  have hP_supp : P_X.nonzeroRowFinset ⊆ S :=
    (nonzeroRowFinset_subset_of_mem_metricProjSet_lowRankSet hP).trans
      (nonzeroRowFinset_rowRestrict_subset S X)
  have hHP_dist := ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
    (lowRankSet_nonempty k m n)).mp hP).2 W hW_rk
  rw [dist_eq_norm, dist_eq_norm] at hHP_dist
  have hHP_le := pow_le_pow_left₀ (norm_nonneg _) hHP_dist 2
  have hPX_sq : ‖X - P_X‖ ^ 2 ≤ ‖X - W‖ ^ 2 := by
    rw [frobenius_norm_sub_sq_eq_add_rowRestrict X hP_supp,
      frobenius_norm_sub_sq_eq_add_rowRestrict X hW_supp]; linarith
  have horth : ⟪X - T_X, (X - rowRestrict S X) * P⟫_ℝ = 0 := by
    rw [show X - T_X = X * (1 - P) by
      rw [Matrix.mul_sub, Matrix.mul_one]; exact congrArg (X - ·) hT_eq]
    exact frobenius_inner_mul_one_sub_rowProj_right X (X - rowRestrict S X) T_X
  have hW_sq : ‖X - W‖ ^ 2 = ‖X - T_X‖ ^ 2 + ‖(X - rowRestrict S X) * P‖ ^ 2 := by
    conv_lhs => rw [show X - W = (X - T_X) + (X - rowRestrict S X) * P by
      rw [hT_eq]; simp only [W, P, Matrix.sub_mul]; abel, norm_add_sq_real, horth]
    ring
  linarith [frobenius_norm_mul_rowProj_le (X - rowRestrict S X) T_X]

private lemma quasiProjRev_sq_bound_aux {m n : Type*} [Fintype m] [Fintype n]
    {k s : ℕ} {X T_X Phat_X : Matrix m n ℝ}
    (hT : T_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) X)
    (hP : Phat_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) T_X)
    {H_X : Matrix m n ℝ} (hH : H_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X) :
    ‖X - Phat_X‖ ^ 2 ≤ ‖X - T_X‖ ^ 2 + ‖X - H_X‖ ^ 2 := by
  classical
  obtain ⟨S', _, hPeq⟩ := mem_metricProjSet_rowSparseSet_iff.mp hP
  obtain ⟨S, _, hHeq⟩ := mem_metricProjSet_rowSparseSet_iff.mp hH; subst hPeq hHeq
  have hT_eq : T_X = X * Matrix.rowProj T_X := eq_mul_rowProj_of_mem_metricProjSet_lowRankSet hT
  let P := Matrix.rowProj T_X; let W := rowRestrict S X * P
  have hTP_dist := ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
    (rowSparseSet_nonempty s m n)).mp hP).2 W ((rowZeroCount_mul_le _ _).trans hH.1)
  rw [dist_eq_norm, dist_eq_norm] at hTP_dist
  have hTP_le := pow_le_pow_left₀ (norm_nonneg _) hTP_dist 2
  have horth_P : ⟪X - T_X, T_X - rowRestrict S' T_X⟫_ℝ = 0 := by
    rw [show X - T_X = X * (1 - P) by
        rw [Matrix.mul_sub, Matrix.mul_one]; exact congrArg (X - ·) hT_eq,
      show T_X - rowRestrict S' T_X = (X - rowRestrict S' X) * P by
        rw [hT_eq, rowRestrict_mul, ← Matrix.sub_mul]]
    exact frobenius_inner_mul_one_sub_rowProj_right X (X - rowRestrict S' X) T_X
  have hXP_sq : ‖X - rowRestrict S' T_X‖ ^ 2 = ‖X - T_X‖ ^ 2 + ‖T_X - rowRestrict S' T_X‖ ^ 2 := by
    conv_lhs => rw [show X - rowRestrict S' T_X = (X - T_X) + (T_X - rowRestrict S' T_X) by abel,
      norm_add_sq_real, horth_P]
    ring
  have hproj_le := frobenius_norm_mul_rowProj_le (X - rowRestrict S X) T_X
  rw [← (show T_X - W = (X - rowRestrict S X) * P by rw [hT_eq, ← Matrix.sub_mul])] at hproj_le
  linarith

private lemma sqrt_two_mul_of_sq_sum_le {m n : Type*} [Fintype m] [Fintype n] {k s : ℕ}
    {X T_X H_X P Z : Matrix m n ℝ}
    (hT : T_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) X)
    (hH : H_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X)
    (hsq : ‖X - P‖ ^ 2 ≤ ‖X - T_X‖ ^ 2 + ‖X - H_X‖ ^ 2)
    (hZ : Z ∈ lowRankRowSparseSet k s m n) : ‖X - P‖ ≤ Real.sqrt 2 * ‖X - Z‖ := by
  have hXT_le := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [dist_eq_norm] using ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
      (lowRankSet_nonempty k m n)).mp hT).2 Z hZ.1) 2
  have hXH_le := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [dist_eq_norm] using ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
      (rowSparseSet_nonempty s m n)).mp hH).2 Z hZ.2) 2
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith

/-- **Quasi-optimality of `\mathbf{P}_{k,s} = \mathbf{T}_k \circ \mathbf{H}_s`**. -/
theorem frobenius_norm_sub_le_sqrt_two_mul_of_mem_lowRankSet_rowSparseSet {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {X H_X P_X Z : Matrix m n ℝ}
    (hH : H_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X)
    (hP : P_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) H_X)
    (hZ : Z ∈ lowRankRowSparseSet k s m n) : ‖X - P_X‖ ≤ Real.sqrt 2 * ‖X - Z‖ :=
  let ⟨_, hT⟩ := metricProjSet_lowRankSet_nonempty k X
  sqrt_two_mul_of_sq_sum_le hT hH (quasiProj_sq_bound_aux hH hP hT) hZ

/-- **Quasi-optimality of `\hat{\mathbf{P}}_{k,s} = \mathbf{H}_s \circ \mathbf{T}_k`**. -/
theorem frobenius_norm_sub_le_sqrt_two_mul_of_mem_rowSparseSet_lowRankSet {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {X T_X Phat_X Z : Matrix m n ℝ}
    (hT : T_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) X)
    (hP : Phat_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) T_X)
    (hZ : Z ∈ lowRankRowSparseSet k s m n) : ‖X - Phat_X‖ ≤ Real.sqrt 2 * ‖X - Z‖ :=
  let ⟨_, hH⟩ := metricProjSet_rowSparseSet_nonempty s X
  sqrt_two_mul_of_sq_sum_le hT hH (quasiProjRev_sq_bound_aux hT hP hH) hZ

theorem frobenius_norm_sub_quasiProj_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k s : ℕ) (X : Matrix m n ℝ) {Z : Matrix m n ℝ} (hZ : Z ∈ lowRankRowSparseSet k s m n) :
    ‖X - quasiProj k s X‖ ≤ Real.sqrt 2 * ‖X - Z‖ :=
  frobenius_norm_sub_le_sqrt_two_mul_of_mem_lowRankSet_rowSparseSet
    (rowHardThreshold_mem_metricProjSet s X)
    (bestRankApprox_mem_metricProjSet_lowRankSet k (rowHardThreshold s X)) hZ

theorem frobenius_norm_sub_quasiProjRev_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (k s : ℕ) (X : Matrix m n ℝ) {Z : Matrix m n ℝ} (hZ : Z ∈ lowRankRowSparseSet k s m n) :
    ‖X - quasiProjRev k s X‖ ≤ Real.sqrt 2 * ‖X - Z‖ :=
  frobenius_norm_sub_le_sqrt_two_mul_of_mem_rowSparseSet_lowRankSet
    (bestRankApprox_mem_metricProjSet_lowRankSet k X)
    (rowHardThreshold_mem_metricProjSet s (Matrix.bestRankApprox k X)) hZ

private lemma strict_sqrt_two_mul_core {m n : Type*} [Fintype m] [Fintype n]
    {X A B P P_opt : Matrix m n ℝ} {SA SB : Set (Matrix m n ℝ)}
    (hneA : SA.Nonempty) (hneB : SB.Nonempty)
    (huniq : ∃! Y, Y ∈ NormedSpace.metricProjSet SA X)
    (hA : A ∈ NormedSpace.metricProjSet SA X) (hB : B ∈ NormedSpace.metricProjSet SB X)
    (hP : P ∈ NormedSpace.metricProjSet SB A)
    (hsq : ‖X - P‖ ^ 2 ≤ ‖X - B‖ ^ 2 + ‖X - A‖ ^ 2)
    (hoptA : P_opt ∈ SA) (hoptB : P_opt ∈ SB) (hX : X ≠ P_opt)
    (heq : ‖X - P‖ = Real.sqrt 2 * ‖X - P_opt‖) : False := by
  have hA_opt := (NormedSpace.mem_metricProjSet_iff_forall_dist_le hneA).mp hA
  have hB_opt := (NormedSpace.mem_metricProjSet_iff_forall_dist_le hneB).mp hB
  have hXA_le := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [dist_eq_norm] using hA_opt.2 P_opt hoptA) 2
  have hXB_le := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [dist_eq_norm] using hB_opt.2 P_opt hoptB) 2
  have hXP_sq : ‖X - P‖ ^ 2 = 2 * ‖X - P_opt‖ ^ 2 := by
    rw [heq, mul_pow, Real.sq_sqrt (by norm_num)]
  have hXA_eq : ‖X - A‖ = ‖X - P_opt‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hAeq : A = P_opt := huniq.unique hA ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
    hneA).mpr ⟨hoptA, fun Z hZ ↦ by simpa [dist_eq_norm, hXA_eq] using hA_opt.2 Z hZ⟩)
  have hPeq : P = A := by
    have h0 := ((NormedSpace.mem_metricProjSet_iff_forall_dist_le hneB).mp hP).2 A (hAeq ▸ hoptB)
    rw [dist_self, dist_eq_norm] at h0
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))).symm
  rw [hPeq, hAeq] at heq
  have hpos : 0 < ‖X - P_opt‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hX)
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-- Strict quasi-optimality of `\mathbf{T}_k \circ \mathbf{H}_s` when `X ∉ \mathcal{M}_{k,s}` and
`\mathbf{H}_s(X)` is single-valued. -/
theorem frobenius_norm_sub_lt_sqrt_two_mul_of_unique_rowSparse {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {X H_X P_X P_opt : Matrix m n ℝ}
    (hX : X ∉ lowRankRowSparseSet k s m n)
    (huniq : ∃! Y, Y ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X)
    (hH : H_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X)
    (hP : P_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) H_X)
    (hopt : P_opt ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X) :
    ‖X - P_X‖ < Real.sqrt 2 * ‖X - P_opt‖ :=
  lt_of_le_of_ne (frobenius_norm_sub_le_sqrt_two_mul_of_mem_lowRankSet_rowSparseSet hH hP hopt.1)
    fun heq ↦ let ⟨_, hT⟩ := metricProjSet_lowRankSet_nonempty k X; strict_sqrt_two_mul_core
      (rowSparseSet_nonempty s m n) (lowRankSet_nonempty k m n) huniq
      hH hT hP (quasiProj_sq_bound_aux hH hP hT) hopt.1.2 hopt.1.1 (fun h ↦ hX (h ▸ hopt.1)) heq

theorem frobenius_norm_sub_quasiProj_lt_of_unique {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {k s : ℕ} {X P_opt : Matrix m n ℝ}
    (hX : X ∉ lowRankRowSparseSet k s m n)
    (huniq : ∃! Y, Y ∈ NormedSpace.metricProjSet (rowSparseSet s m n) X)
    (hopt : P_opt ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X) :
    ‖X - quasiProj k s X‖ < Real.sqrt 2 * ‖X - P_opt‖ :=
  frobenius_norm_sub_lt_sqrt_two_mul_of_unique_rowSparse hX huniq
    (rowHardThreshold_mem_metricProjSet s X)
    (bestRankApprox_mem_metricProjSet_lowRankSet k (rowHardThreshold s X)) hopt

/-- Strict quasi-optimality of `\mathbf{H}_s \circ \mathbf{T}_k` when `X ∉ \mathcal{M}_{k,s}` and
`\mathbf{T}_k(X)` is single-valued. -/
theorem frobenius_norm_sub_lt_sqrt_two_mul_of_unique_lowRank {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {X T_X Phat_X P_opt : Matrix m n ℝ}
    (hX : X ∉ lowRankRowSparseSet k s m n)
    (huniq : ∃! Y, Y ∈ NormedSpace.metricProjSet (lowRankSet k m n) X)
    (hT : T_X ∈ NormedSpace.metricProjSet (lowRankSet k m n) X)
    (hP : Phat_X ∈ NormedSpace.metricProjSet (rowSparseSet s m n) T_X)
    (hopt : P_opt ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X) :
    ‖X - Phat_X‖ < Real.sqrt 2 * ‖X - P_opt‖ :=
  lt_of_le_of_ne (frobenius_norm_sub_le_sqrt_two_mul_of_mem_rowSparseSet_lowRankSet hT hP hopt.1)
    fun heq ↦ let ⟨_, hH⟩ := metricProjSet_rowSparseSet_nonempty s X; strict_sqrt_two_mul_core
      (lowRankSet_nonempty k m n) (rowSparseSet_nonempty s m n) huniq hT hH hP
      (by rw [add_comm]; exact quasiProjRev_sq_bound_aux hT hP hH)
      hopt.1.1 hopt.1.2 (fun h ↦ hX (h ▸ hopt.1)) heq

theorem frobenius_norm_sub_quasiProjRev_lt_of_unique {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {k s : ℕ} {X P_opt : Matrix m n ℝ}
    (hX : X ∉ lowRankRowSparseSet k s m n)
    (huniq : ∃! Y, Y ∈ NormedSpace.metricProjSet (lowRankSet k m n) X)
    (hopt : P_opt ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) X) :
    ‖X - quasiProjRev k s X‖ < Real.sqrt 2 * ‖X - P_opt‖ :=
  frobenius_norm_sub_lt_sqrt_two_mul_of_unique_lowRank hX huniq
    (bestRankApprox_mem_metricProjSet_lowRankSet k X)
    (rowHardThreshold_mem_metricProjSet s (Matrix.bestRankApprox k X)) hopt

private lemma top2_minor_zero_of_rank_le_one (Z : Matrix (Fin 3) (Fin 2) ℝ) (hZ : Z.rank ≤ 1) :
    Z 0 0 * Z 1 1 = Z 0 1 * Z 1 0 := by
  let Z2 : Matrix (Fin 2) (Fin 2) ℝ := Z.submatrix Fin.castSucc id
  have hZ2_rk : Z2.rank ≤ 1 := (Matrix.rank_submatrix_le Z Fin.castSucc id).trans hZ
  have hdet : Z2.det = 0 := by
    by_contra hne
    have hrk2 : Z2.rank = 2 := by
      simpa using Z2.rank_of_isUnit ((Z2.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hne))
    omega
  rw [Matrix.det_fin_two] at hdet; exact sub_eq_zero.mp hdet

/-- **Sharpness witness (`3 × 2`, `k = 1 < s = 2`)**: equality `‖X - P_X‖ = √2 * ‖X - P_opt‖`
is attained for `X = ![![1, 0], ![0, 1], ![0, 1]]`. -/
theorem exists_quasiProj_realization_eq_sqrt_two_mul_fin_3_2 :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 1]]
    ∃ H_X ∈ NormedSpace.metricProjSet (rowSparseSet 2 (Fin 3) (Fin 2)) X,
      ∃ P_X ∈ NormedSpace.metricProjSet (lowRankSet 1 (Fin 3) (Fin 2)) H_X,
        ∃ P_opt ∈ NormedSpace.metricProjSet (lowRankRowSparseSet 1 2 (Fin 3) (Fin 2)) X,
          0 < ‖X - P_opt‖ ∧ ‖X - P_X‖ = Real.sqrt 2 * ‖X - P_opt‖ := by
  extract_lets X
  let H_X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let P_X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
  let P_opt : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1], ![0, 1]]
  have hrowX : ∀ i : Fin 3, X.rowL2Norm i = 1 := fun i ↦ by
    fin_cases i <;> simp [Matrix.rowL2Norm_def, X, Fin.sum_univ_two]
  have hH_mem : H_X ∈ NormedSpace.metricProjSet (rowSparseSet 2 (Fin 3) (Fin 2)) X :=
    mem_metricProjSet_rowSparseSet_iff.mpr ⟨{0, 1}, ⟨by decide, fun i _ i' _ ↦ by
      simp [hrowX]⟩, by ext i j; fin_cases i <;> fin_cases j <;> simp [H_X, X]⟩
  have hPX_rank : P_X.rank ≤ 1 := by
    rw [show P_X = Matrix.of ![![(1 : ℝ)], ![0], ![0]] * Matrix.of ![![(1 : ℝ), 0]] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P_X, Matrix.mul_apply]]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)
  have hP_mem : P_X ∈ NormedSpace.metricProjSet (lowRankSet 1 (Fin 3) (Fin 2)) H_X := by
    rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankSet_nonempty 1 _ _)]
    refine ⟨hPX_rank, fun Z hZ ↦ ?_⟩; rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num [H_X, P_X]
    have hid : (1 - Z 0 0) ^ 2 + Z 0 1 ^ 2 + Z 1 0 ^ 2 + (1 - Z 1 1) ^ 2 = 1 +
        (Z 0 0 + Z 1 1 - 1) ^ 2 + (Z 0 1 - Z 1 0) ^ 2 - 2 * (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0) := by
      ring
    have hdet := top2_minor_zero_of_rank_le_one Z hZ
    nlinarith [sq_nonneg (Z 0 0 + Z 1 1 - 1), sq_nonneg (Z 0 1 - Z 1 0),
      sq_nonneg (Z 2 0), sq_nonneg (Z 2 1)]
  have hPopt_rank : P_opt.rank ≤ 1 := by
    rw [show P_opt = Matrix.of ![![(0 : ℝ)], ![1], ![1]] * Matrix.of ![![(0 : ℝ), 1]] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P_opt, Matrix.mul_apply]]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)
  have hPopt_sparse : rowZeroCount P_opt ≤ 2 := by
    refine (Finset.card_le_card (t := {1, 2}) fun i hi ↦ ?_).trans (by decide)
    obtain ⟨j, hj⟩ := (P_opt.mem_nonzeroRowFinset_iff i).mp hi
    fin_cases i
    · fin_cases j <;> norm_num [P_opt] at hj
    · decide
    · decide
  have hPopt_mem :
      P_opt ∈ NormedSpace.metricProjSet (lowRankRowSparseSet 1 2 (Fin 3) (Fin 2)) X := by
    rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankRowSparseSet_nonempty 1 2 _ _)]
    refine ⟨⟨hPopt_rank, hPopt_sparse⟩, fun Z hZ ↦ ?_⟩; rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ∉ Z.nonzeroRowFinset := by
      by_contra hall; push Not at hall; have hcard : Z.nonzeroRowFinset.card ≤ 2 := hZ.2
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at hcard; omega
    have hZi : ∀ j : Fin 2, Z i j = 0 := fun j ↦ by
      by_contra hne; exact hi ((Z.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩)
    have hle_row : 1 ≤ ‖X - Z‖ ^ 2 := by
      have hsq1 : (1 : ℝ) = (X - Z).rowL2Norm i ^ 2 := by
        have h1 : (X - Z).rowL2Norm i ^ 2 = X.rowL2Norm i ^ 2 := by
          rw [Matrix.rowL2Norm_sq, Matrix.rowL2Norm_sq]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hZi j]
        rw [h1, hrowX i]; norm_num
      rw [hsq1, frobenius_norm_sq_eq_sum_rowL2Norm_sq]
      exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ((X - Z).rowL2Norm r)) (Finset.mem_univ i)
    have hXopt_sq : ‖X - P_opt‖ ^ 2 = 1 := by
      simp only [frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num [X, P_opt]
    linarith
  have hXopt_norm : ‖X - P_opt‖ = 1 := by
    have hXopt_sq : ‖X - P_opt‖ ^ 2 = 1 := by
      simp only [frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num [X, P_opt]
    nlinarith [norm_nonneg (X - P_opt)]
  have hXP_norm : ‖X - P_X‖ = Real.sqrt 2 := by
    have hsq : ‖X - P_X‖ ^ 2 = 2 := by
      simp only [frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num [X, P_X]
    rw [← Real.sqrt_sq (norm_nonneg (X - P_X)), hsq]
  exact ⟨H_X, hH_mem, P_X, hP_mem, P_opt, hPopt_mem, by rw [hXopt_norm]; norm_num,
    by rw [hXP_norm, hXopt_norm, mul_one]⟩

end QuasiOptimal

/-! ### 7. Local Optimality Neighborhood -/
section LocalOptimalProj

/-- Minimum Euclidean row norm among nonzero rows (`0` when `X = 0`). -/
def minNonzeroRowNorm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  if h : X.nonzeroRowFinset.Nonempty then X.nonzeroRowFinset.inf' h X.rowL2Norm else 0

theorem minNonzeroRowNorm_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    minNonzeroRowNorm X =
      if h : X.nonzeroRowFinset.Nonempty then X.nonzeroRowFinset.inf' h X.rowL2Norm else 0 :=
  rfl

theorem minNonzeroRowNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 ≤ minNonzeroRowNorm X := by
  rw [minNonzeroRowNorm]; split_ifs with h
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' h X.rowL2Norm; exact hi ▸ X.rowL2Norm_nonneg i
  · exact le_rfl

theorem minNonzeroRowNorm_pos_iff {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 < minNonzeroRowNorm X ↔ X ≠ 0 := by
  rw [minNonzeroRowNorm]; split_ifs with h
  · refine ⟨fun _ h0 ↦ by simp [h0] at h, fun _ ↦ ?_⟩
    obtain ⟨i, hiS, hi⟩ := Finset.exists_mem_eq_inf' h X.rowL2Norm
    refine hi ▸ lt_of_le_of_ne (X.rowL2Norm_nonneg i) (Ne.symm fun h0 ↦ ?_)
    rw [X.rowL2Norm_eq_zero_iff] at h0
    obtain ⟨j, hj⟩ := (X.mem_nonzeroRowFinset_iff i).mp hiS; exact hj (congr_fun h0 j)
  · simp only [lt_self_iff_false, false_iff, not_not]
    rwa [Finset.not_nonempty_iff_eq_empty, Matrix.nonzeroRowFinset_eq_empty_iff] at h

theorem minNonzeroRowNorm_pos {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} (hX : X.nonzeroRowFinset.Nonempty) : 0 < minNonzeroRowNorm X :=
  (minNonzeroRowNorm_pos_iff X).mpr (fun h0 ↦ by simp [h0] at hX)

theorem minNonzeroRowNorm_le_rowL2Norm {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} {i : m} (hi : i ∈ X.nonzeroRowFinset) :
    minNonzeroRowNorm X ≤ X.rowL2Norm i := by
  rw [minNonzeroRowNorm]; split_ifs with h
  · exact Finset.inf'_le X.rowL2Norm hi
  · exact absurd ⟨i, hi⟩ h

private lemma one_le_s_of_norm_sub_lt {m n : Type*} [Fintype m] [Fintype n] {s : ℕ}
    {Xstar Y : Matrix m n ℝ} (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ < minNonzeroRowNorm Xstar / 2) : 1 ≤ s := by
  have hne : Xstar.nonzeroRowFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Matrix.nonzeroRowFinset_eq_empty_iff]
    exact (minNonzeroRowNorm_pos_iff Xstar).mp (by linarith [norm_nonneg (Y - Xstar)])
  exact hsupp ▸ Nat.succ_le_iff.mpr (Finset.card_pos.mpr hne)

private lemma rowL2Norm_lt_rowL2Norm_of_norm_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} (hs : 1 ≤ s) {Xstar Y : Matrix m n ℝ} (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2)
    {i j : m} (hi : i ∈ Xstar.nonzeroRowFinset) (hj : j ∉ Xstar.nonzeroRowFinset) :
    Y.rowL2Norm j < Y.rowL2Norm i := by
  classical
  have hμ_pos : 0 < minNonzeroRowNorm Xstar :=
    minNonzeroRowNorm_pos (Finset.card_pos.mp (by rw [← rowZeroCount_def, hsupp]; omega))
  have hXj : Xstar.row j = 0 := by
    by_contra hne; exact hj ((Xstar.mem_nonzeroRowFinset_iff_row_ne_zero j).mpr hne)
  have hYj_eq : (Y - Xstar).rowL2Norm j = Y.rowL2Norm j := by
    rw [Matrix.rowL2Norm_def, Matrix.rowL2Norm_def]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun c _ ↦ ?_)
    have hXc : Xstar j c = 0 := by simpa [Matrix.row_apply] using congr_fun hXj c
    simp [hXc]
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  have hsq_ij : (Y - Xstar).rowL2Norm i ^ 2 + Y.rowL2Norm j ^ 2 ≤ ‖Y - Xstar‖ ^ 2 := by
    rw [← hYj_eq, frobenius_norm_sq_eq_sum_rowL2Norm_sq,
      ← Finset.sum_pair (f := fun r ↦ (Y - Xstar).rowL2Norm r ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hY_sq := pow_le_pow_left₀ (norm_nonneg _) hY 2
  have hlt_μ : (Y - Xstar).rowL2Norm i + Y.rowL2Norm j < minNonzeroRowNorm Xstar :=
    (sq_lt_sq₀ (add_nonneg (Matrix.rowL2Norm_nonneg _ _) (Matrix.rowL2Norm_nonneg _ _))
      hμ_pos.le).mp (by nlinarith [sq_nonneg ((Y - Xstar).rowL2Norm i - Y.rowL2Norm j)])
  have htri : Xstar.rowL2Norm i ≤ Y.rowL2Norm i + (Y - Xstar).rowL2Norm i := by
    have hle := Matrix.rowL2Norm_add_le Y (-(Y - Xstar)) i
    rwa [show Y + (-(Y - Xstar)) = Xstar by abel, Matrix.rowL2Norm_neg] at hle
  linarith [minNonzeroRowNorm_le_rowL2Norm hi]

/-- Sharp `≤ μ / 2` local row-projection uniqueness. -/
theorem metricProjSet_rowSparseSet_eq_singleton_of_norm_sub_le {m n : Type*}
    [Fintype m] [Fintype n] {s : ℕ} (hs : 1 ≤ s) {Xstar Y : Matrix m n ℝ}
    (hsupp : rowZeroCount Xstar = s) (hY : ‖Y - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2) :
    NormedSpace.metricProjSet (rowSparseSet s m n) Y =
      {rowRestrict Xstar.nonzeroRowFinset Y} := by
  classical
  let Sstar := Xstar.nonzeroRowFinset
  have htop : Matrix.IsTopMagnitudeSupport s Y.rowL2Norm Sstar :=
    ⟨by rw [← rowZeroCount_def, hsupp, min_eq_left (hsupp ▸ Xstar.card_nonzeroRowFinset_le)],
      fun i hi j hj ↦ by
        rw [abs_of_nonneg (Y.rowL2Norm_nonneg _), abs_of_nonneg (Y.rowL2Norm_nonneg _)]
        exact (rowL2Norm_lt_rowL2Norm_of_norm_sub_le hs hsupp hY hi hj).le⟩
  ext Z; rw [mem_metricProjSet_rowSparseSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨Sstar, htop, rfl⟩⟩; rintro ⟨S, hS, rfl⟩
  suffices hS_eq : S = Sstar by subst hS_eq; rfl
  by_contra hne
  obtain ⟨i, hiSstar, hi_notS⟩ := Finset.not_subset.mp fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (hS.1.trans htop.1.symm).le).symm
  have hsdiff_pos : 0 < (S \ Sstar).card := by
    have h1 := Finset.card_sdiff_add_card_inter S Sstar
    have h2 := Finset.card_sdiff_add_card_inter Sstar S; rw [Finset.inter_comm Sstar S] at h2
    have hpos : 0 < (Sstar \ S).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiSstar, hi_notS⟩⟩
    have hcard : S.card = Sstar.card := hS.1.trans htop.1.symm; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hsdiff_pos
  rcases Finset.mem_sdiff.mp hj with ⟨hjS, hj_notSstar⟩
  have hle := hS.2 j hjS i hi_notS
  rw [abs_of_nonneg (Y.rowL2Norm_nonneg _), abs_of_nonneg (Y.rowL2Norm_nonneg _)] at hle
  linarith [rowL2Norm_lt_rowL2Norm_of_norm_sub_le hs hsupp hY hiSstar hj_notSstar]

theorem rowHardThreshold_eq_rowRestrict_of_norm_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} (hs : 1 ≤ s) {Xstar Y : Matrix m n ℝ}
    (hsupp : rowZeroCount Xstar = s) (hY : ‖Y - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2) :
    rowHardThreshold s Y = rowRestrict Xstar.nonzeroRowFinset Y := by
  have hmem := rowHardThreshold_mem_metricProjSet s Y
  rwa [metricProjSet_rowSparseSet_eq_singleton_of_norm_sub_le hs hsupp hY,
    Set.mem_singleton_iff] at hmem

theorem metricProjSet_rowSparseSet_eq_singleton_of_norm_sub_lt {m n : Type*}
    [Fintype m] [Fintype n] {s : ℕ} {Xstar Y : Matrix m n ℝ}
    (hsupp : rowZeroCount Xstar = s) (hY : ‖Y - Xstar‖ < minNonzeroRowNorm Xstar / 2) :
    NormedSpace.metricProjSet (rowSparseSet s m n) Y =
      {rowRestrict Xstar.nonzeroRowFinset Y} :=
  metricProjSet_rowSparseSet_eq_singleton_of_norm_sub_le
    (one_le_s_of_norm_sub_lt hsupp hY) hsupp hY.le

theorem rowHardThreshold_eq_rowRestrict_of_norm_sub_lt {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} {Xstar Y : Matrix m n ℝ}
    (hsupp : rowZeroCount Xstar = s) (hY : ‖Y - Xstar‖ < minNonzeroRowNorm Xstar / 2) :
    rowHardThreshold s Y = rowRestrict Xstar.nonzeroRowFinset Y :=
  rowHardThreshold_eq_rowRestrict_of_norm_sub_le (one_le_s_of_norm_sub_lt hsupp hY) hsupp hY.le

private lemma norm_sub_strict_lt_of_not_mem_fixedSupport_of_norm_sub_le {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} (hs : 1 ≤ s) {Xstar Y W₀ Z : Matrix m n ℝ}
    (hXstar : Xstar ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2)
    (hW₀ : W₀ ∈ NormedSpace.metricProjSet (fixedSupportLowRankSet k Xstar.nonzeroRowFinset n) Y)
    (hZ : Z ∈ lowRankRowSparseSet k s m n)
    (hZ_not : Z ∉ fixedSupportLowRankSet k Xstar.nonzeroRowFinset n) : ‖Y - W₀‖ < ‖Y - Z‖ := by
  classical
  let Sstar := Xstar.nonzeroRowFinset
  have hμ_pos : 0 < minNonzeroRowNorm Xstar :=
    minNonzeroRowNorm_pos (Finset.card_pos.mp (by rw [← rowZeroCount_def, hsupp]; omega))
  have hZ_card : Z.nonzeroRowFinset.card ≤ Sstar.card := by
    have h1 : Z.nonzeroRowFinset.card ≤ s := hZ.2
    have h2 : Sstar.card = s := hsupp
    omega
  obtain ⟨i, hiSstar, hi_notZ⟩ := Finset.not_subset.mp fun hsub ↦
    hZ_not ⟨hZ.1, (Finset.eq_of_subset_of_card_le hsub hZ_card).symm.subset⟩
  have hZi : ∀ j : n, Z i j = 0 := fun j ↦ by
    by_contra hne; exact hi_notZ ((Z.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩)
  have hYi_le_YZ : Y.rowL2Norm i ≤ ‖Y - Z‖ := by
    refine (sq_le_sq₀ (Y.rowL2Norm_nonneg i) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_rowL2Norm_sq, ← show (Y - Z).rowL2Norm i ^ 2 = Y.rowL2Norm i ^ 2
      by rw [Matrix.rowL2Norm_sq, Matrix.rowL2Norm_sq]
         exact Finset.sum_congr rfl fun j _ ↦ by simp [hZi j]]
    exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ((Y - Z).rowL2Norm r)) (Finset.mem_univ i)
  have htri : Xstar.rowL2Norm i ≤ Y.rowL2Norm i + (Y - Xstar).rowL2Norm i := by
    have hle := Matrix.rowL2Norm_add_le Y (-(Y - Xstar)) i
    rwa [show Y + (-(Y - Xstar)) = Xstar by abel, Matrix.rowL2Norm_neg] at hle
  have hW₀_opt := (NormedSpace.mem_metricProjSet_iff_forall_dist_le
    (fixedSupportLowRankSet_nonempty k Sstar n)).mp hW₀
  have hW₀_le : ‖Y - W₀‖ ≤ ‖Y - Xstar‖ := by
    simpa [dist_eq_norm] using hW₀_opt.2 Xstar ⟨hXstar.1, Finset.Subset.rfl⟩
  have hμ_le := minNonzeroRowNorm_le_rowL2Norm hiSstar
  have hdiff_i_le := rowL2Norm_le_frobenius_norm (Y - Xstar) i
  by_contra hnot_lt; push Not at hnot_lt
  have hW₀_eq : ‖Y - W₀‖ = minNonzeroRowNorm Xstar / 2 := by linarith
  have hYX_eq : ‖Y - Xstar‖ = minNonzeroRowNorm Xstar / 2 := by linarith
  have hdiff_i_eq : (Y - Xstar).rowL2Norm i = minNonzeroRowNorm Xstar / 2 := by linarith
  have hXi_eq : Xstar.rowL2Norm i = minNonzeroRowNorm Xstar := by linarith
  have hYi_eq : Y.rowL2Norm i = minNonzeroRowNorm Xstar / 2 := by linarith
  have hother_zero : ∀ r : m, r ≠ i → Y.row r = Xstar.row r := fun r hri ↦ by
    have hsum_sq : ‖Y - Xstar‖ ^ 2 = (Y - Xstar).rowL2Norm i ^ 2 := by rw [hYX_eq, hdiff_i_eq]
    rw [frobenius_norm_sq_eq_sum_rowL2Norm_sq, ← Finset.add_sum_erase Finset.univ
      (fun r ↦ (Y - Xstar).rowL2Norm r ^ 2) (Finset.mem_univ i)] at hsum_sq
    have hr0 : (Y - Xstar).rowL2Norm r = 0 := sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (by linarith) r
        (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩)
    rw [Matrix.rowL2Norm_eq_zero_iff] at hr0; ext j; exact sub_eq_zero.mp (congr_fun hr0 j)
  have hi_half : ∀ j : n, Y i j = (1 / 2 : ℝ) * Xstar i j := fun j ↦ by
    have h2Y : ∑ c : n, (2 * Y i c - Xstar i c) ^ 2 = 0 := by
      have hid : ∑ c : n, (2 * Y i c - Xstar i c) ^ 2 =
          2 * Y.rowL2Norm i ^ 2 + 2 * (Y - Xstar).rowL2Norm i ^ 2 - Xstar.rowL2Norm i ^ 2 := by
        rw [Matrix.rowL2Norm_sq, Matrix.rowL2Norm_sq, Matrix.rowL2Norm_sq]
        simp only [Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hid, hYi_eq, hdiff_i_eq, hXi_eq]; ring
    linarith [sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      h2Y j (Finset.mem_univ j))]
  have hY_diag : Y = Matrix.diagonal (fun r ↦ if r = i then (1 / 2 : ℝ) else 1) * Xstar := by
    ext r j; rw [Matrix.diagonal_mul]; by_cases hri : r = i
    · subst hri; simp [hi_half j]
    · have hj := congr_fun (hother_zero r hri) j; simp only [Matrix.row_apply] at hj; simp [hri, hj]
  have hY_mem : Y ∈ fixedSupportLowRankSet k Sstar n :=
    ⟨hY_diag ▸ (Matrix.rank_mul_le_right _ _).trans hXstar.1, fun r hr ↦ by
      by_cases hri : r = i
      · exact hri ▸ hiSstar
      · rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hr ⊢
        simpa [hother_zero r hri] using hr⟩
  have hW₀_0 : ‖Y - W₀‖ ≤ 0 := by simpa [dist_eq_norm] using hW₀_opt.2 Y hY_mem
  linarith

/-- Sharp `≤ μ / 2` local optimality of `\mathbf{P}_{k,s}`. -/
theorem metricProjSet_lowRankRowSparseSet_eq_of_norm_sub_le {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} (hs : 1 ≤ s) {Xstar Y : Matrix m n ℝ}
    (hXstar : Xstar ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2) :
    NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) Y =
      NormedSpace.metricProjSet (lowRankSet k m n) (rowRestrict Xstar.nonzeroRowFinset Y) := by
  rw [← metricProjSet_fixedSupportLowRankSet_eq]; let Sstar := Xstar.nonzeroRowFinset
  have hS_sub : fixedSupportLowRankSet k Sstar n ⊆ lowRankRowSparseSet k s m n :=
    fixedSupportLowRankSet_subset_lowRankRowSparseSet hsupp.le n
  obtain ⟨W₀, hW₀⟩ := metricProjSet_fixedSupportLowRankSet_nonempty k Sstar Y
  have hW₀_opt := (NormedSpace.mem_metricProjSet_iff_forall_dist_le
    (fixedSupportLowRankSet_nonempty k Sstar n)).mp hW₀
  ext Z
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (lowRankRowSparseSet_nonempty k s m n),
    NormedSpace.mem_metricProjSet_iff_forall_dist_le (fixedSupportLowRankSet_nonempty k Sstar n)]
  refine ⟨fun ⟨hZ_mem, hZ_min⟩ ↦ ⟨?_, fun W hW ↦ hZ_min W (hS_sub hW)⟩,
    fun ⟨hZ_in, hZ_min⟩ ↦ ⟨hS_sub hZ_in, fun W hW ↦ ?_⟩⟩
  · by_contra hZ_not
    have hlt := norm_sub_strict_lt_of_not_mem_fixedSupport_of_norm_sub_le hs hXstar hsupp hY
      hW₀ hZ_mem hZ_not
    have hle := hZ_min W₀ (hS_sub hW₀.1); rw [dist_eq_norm, dist_eq_norm] at hle; linarith
  · by_cases hW_in : W ∈ fixedSupportLowRankSet k Sstar n
    · exact hZ_min W hW_in
    · have hZW₀ : dist Y Z = dist Y W₀ := le_antisymm (hZ_min W₀ hW₀.1) (hW₀_opt.2 Z hZ_in)
      have hlt := norm_sub_strict_lt_of_not_mem_fixedSupport_of_norm_sub_le hs hXstar hsupp hY
        hW₀ hW hW_in
      rw [dist_eq_norm, dist_eq_norm] at hZW₀
      rw [dist_eq_norm, dist_eq_norm, hZW₀]; exact hlt.le

/-- Local optimality of `\mathbf{P}_{k,s}` under `‖Y - Xstar‖ < minNonzeroRowNorm Xstar / 2`. -/
theorem metricProjSet_lowRankRowSparseSet_eq_of_norm_sub_lt {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {Xstar Y : Matrix m n ℝ}
    (hXstar : Xstar ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ < minNonzeroRowNorm Xstar / 2) :
    NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) Y =
      NormedSpace.metricProjSet (lowRankSet k m n) (rowRestrict Xstar.nonzeroRowFinset Y) :=
  metricProjSet_lowRankRowSparseSet_eq_of_norm_sub_le
    (one_le_s_of_norm_sub_lt hsupp hY) hXstar hsupp hY.le

theorem quasiProj_mem_metricProjSet_lowRankRowSparseSet_of_norm_sub_le {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {k s : ℕ} (hs : 1 ≤ s) {Xstar Y : Matrix m n ℝ}
    (hXstar : Xstar ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2) :
    quasiProj k s Y ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) Y := by
  rw [metricProjSet_lowRankRowSparseSet_eq_of_norm_sub_le hs hXstar hsupp hY,
    quasiProj, rowHardThreshold_eq_rowRestrict_of_norm_sub_le hs hsupp hY]
  exact bestRankApprox_mem_metricProjSet_lowRankSet k (rowRestrict Xstar.nonzeroRowFinset Y)

theorem quasiProj_mem_metricProjSet_lowRankRowSparseSet_of_norm_sub_lt {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {k s : ℕ} {Xstar Y : Matrix m n ℝ}
    (hXstar : Xstar ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ < minNonzeroRowNorm Xstar / 2) :
    quasiProj k s Y ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) Y :=
  quasiProj_mem_metricProjSet_lowRankRowSparseSet_of_norm_sub_le
    (one_le_s_of_norm_sub_lt hsupp hY) hXstar hsupp hY.le

theorem mem_metricProjSet_lowRankRowSparseSet_iff_exists_of_norm_sub_le {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} (hs : 1 ≤ s) {Xstar Y Z : Matrix m n ℝ}
    (hXstar : Xstar ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2) :
    Z ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) Y ↔
      ∃ H_Y ∈ NormedSpace.metricProjSet (rowSparseSet s m n) Y,
        Z ∈ NormedSpace.metricProjSet (lowRankSet k m n) H_Y := by
  rw [metricProjSet_lowRankRowSparseSet_eq_of_norm_sub_le hs hXstar hsupp hY,
    metricProjSet_rowSparseSet_eq_singleton_of_norm_sub_le hs hsupp hY]; simp

theorem mem_metricProjSet_lowRankRowSparseSet_iff_exists_of_norm_sub_lt {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {Xstar Y Z : Matrix m n ℝ}
    (hXstar : Xstar ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hY : ‖Y - Xstar‖ < minNonzeroRowNorm Xstar / 2) :
    Z ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) Y ↔
      ∃ H_Y ∈ NormedSpace.metricProjSet (rowSparseSet s m n) Y,
        Z ∈ NormedSpace.metricProjSet (lowRankSet k m n) H_Y :=
  mem_metricProjSet_lowRankRowSparseSet_iff_exists_of_norm_sub_le
    (one_le_s_of_norm_sub_lt hsupp hY) hXstar hsupp hY.le

end LocalOptimalProj

end Papers.arxiv_2103_02356

end
