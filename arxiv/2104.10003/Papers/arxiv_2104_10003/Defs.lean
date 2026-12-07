module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lauziere, Ryan Christensen, Hari
   Shroff, Radu Balan, "An Exact Hypergraph Matching Algorithm for Nuclear Identification in
   Embryonic Caenorhabditis elegans", arXiv:2104.10003 (v3), https://arxiv.org/abs/2104.10003,
   DOI: https://doi.org/10.1371/journal.pone.0277343. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypergraph Matching Domain, Objectives, and Branch Stratification (`arXiv:2104.10003v3`)

This module formalizes the foundational mathematical objects of `arXiv:2104.10003v3` under
standard Lean axioms:

1. **Assignment matrix domain**: the binary one-to-one assignment matrix space `IsAssignmentMatrix`
   (`assignmentMatrixSet n₁ n₂`) and its canonical equivalence `assignmentMatrixEquiv` with
   injective vertex correspondences `Fin n₁ ↪ Fin n₂`, including exact feasibility (`n₁ ≤ n₂`)
   and column-sum equality in the balanced case `n₁ = n₂`.
2. **Quadratic and hypergraph matching objectives**: the quadratic assignment problem objective
   `qapObjective`, degree-`d` hyperedge dissimilarity families `DissimilarityFamily`, the degree-`d`
   term `degreeObjective`, and the full degree-`n₁` hypergraph matching objective
   `hypergraphObjective`, together with exact evaluation on injective correspondences.
3. **Branch-`k` candidate pool and cost stratification**: the ordered pool `branchPermutations`
   of `k`-tuples of distinct target points (`length = n₂.descFactorial k = n₂! / (n₂ - k)!`),
   branch-resolved hyperedge sets `branchHyperedges`, degree-`d` branch cost `branchDegreeCost`,
   initial selection rule `selectionRule1`, general selection rule `selectionRule`, and higher-order
   aggregation rule `aggregationRule`, together with prefix-locality and non-negativity APIs.

## Main declarations

* `Papers.arxiv_2104_10003.IsAssignmentMatrix`,
  `Papers.arxiv_2104_10003.assignmentMatrixSet`,
  `Papers.arxiv_2104_10003.embeddingToMatrix`,
  `Papers.arxiv_2104_10003.matrixToEmbedding`,
  `Papers.arxiv_2104_10003.assignmentMatrixEquiv`,
  `Papers.arxiv_2104_10003.assignmentMatrixSet_nonempty_iff`.
* `Papers.arxiv_2104_10003.qapObjective`,
  `Papers.arxiv_2104_10003.DissimilarityTensor`,
  `Papers.arxiv_2104_10003.DissimilarityFamily`,
  `Papers.arxiv_2104_10003.IsNonnegDissimilarity`,
  `Papers.arxiv_2104_10003.degreeObjective`,
  `Papers.arxiv_2104_10003.hypergraphObjective`,
  `Papers.arxiv_2104_10003.hypergraphObjective_embeddingToMatrix`.
* `Papers.arxiv_2104_10003.branchCount`,
  `Papers.arxiv_2104_10003.branchPermutations`,
  `Papers.arxiv_2104_10003.length_branchPermutations`,
  `Papers.arxiv_2104_10003.branchHyperedges`,
  `Papers.arxiv_2104_10003.branchDegreeCost`,
  `Papers.arxiv_2104_10003.selectionRule1`,
  `Papers.arxiv_2104_10003.selectionRule`,
  `Papers.arxiv_2104_10003.aggregationRule`.

## Source correspondence

Corresponds to `plos_latex_template.tex` (`arXiv:2104.10003v3`):
* Eq. (1) and Eq. (21) (lines 89–92, 910–912): `IsAssignmentMatrix`, `assignmentMatrixSet`,
  `assignmentMatrixEquiv`.
* Eq. (2) (lines 96–102): `qapObjective`.
* Eq. (3) and Eq. (7) (lines 108–110, 687–690): `degreeObjective`, `hypergraphObjective`.
* Methods *Exact Hypergraph Matching* (line 266, permutation pool `P`): `branchCount`,
  `branchPermutations`, `length_branchPermutations`.
* Eq. (4) (lines 276–279, 694–697): `selectionRule1`.
* Eq. (5) (lines 283–287, 699–703): `selectionRule`.
* Eq. (6) (lines 291–294, 705–715): `branchDegreeCost`, `aggregationRule`.

## Formalization notes

None in this module; see `Papers/arxiv_2104_10003/README.md` for downstream statement notes.
-/

public section

namespace Papers.arxiv_2104_10003

/-! ### 1. Assignment Matrix Space and Injective Correspondences -/

section AssignmentDomain

/-- Binary one-to-one assignment matrix constraints on an `n₁ × n₂` real matrix `X`: every entry
lies in `{0, 1}`, every column sums to at most `1`, and every row sums to `1`. -/
def IsAssignmentMatrix {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  (∀ i j, X i j = 0 ∨ X i j = 1) ∧
    (∀ j, ∑ i, X i j ≤ 1) ∧
    (∀ i, ∑ j, X i j = 1)

@[simp, grind =]
theorem isAssignmentMatrix_iff {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    IsAssignmentMatrix X ↔
      (∀ i j, X i j = 0 ∨ X i j = 1) ∧
        (∀ j, ∑ i, X i j ≤ 1) ∧
        (∀ i, ∑ j, X i j = 1) := by
  rfl

/-- The set of `n₁ × n₂` binary one-to-one assignment matrices. -/
def assignmentMatrixSet (n₁ n₂ : ℕ) : Set (Matrix (Fin n₁) (Fin n₂) ℝ) :=
  {X | IsAssignmentMatrix X}

theorem assignmentMatrixSet_def (n₁ n₂ : ℕ) :
    assignmentMatrixSet n₁ n₂ = {X | IsAssignmentMatrix X} := by
  rfl

@[simp, grind =]
theorem mem_assignmentMatrixSet_iff {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    X ∈ assignmentMatrixSet n₁ n₂ ↔ IsAssignmentMatrix X := by
  rfl

/-- Every entry of an assignment matrix is non-negative. -/
theorem IsAssignmentMatrix.entry_nonneg {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsAssignmentMatrix X) (i : Fin n₁) (j : Fin n₂) : 0 ≤ X i j := by
  rcases hX.1 i j with h0 | h1 <;> linarith

/-- Every entry of an assignment matrix is at most `1`. -/
theorem IsAssignmentMatrix.entry_le_one {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsAssignmentMatrix X) (i : Fin n₁) (j : Fin n₂) : X i j ≤ 1 := by
  rcases hX.1 i j with h0 | h1 <;> linarith

/-- In each row `i` of an assignment matrix `X`, there exists a unique column `j` with
`X i j = 1`. -/
theorem IsAssignmentMatrix.existsUnique_col {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsAssignmentMatrix X) (i : Fin n₁) : ∃! j : Fin n₂, X i j = 1 := by
  have hsum : ∑ j, X i j = 1 := hX.2.2 i
  have hex : ∃ j : Fin n₂, X i j = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ j : Fin n₂, X i j = 0 := fun j ↦
      (hX.1 i j).resolve_right (hnone j)
    have : ∑ j, X i j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    linarith
  rcases hex with ⟨j₀, hj₀⟩
  refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
  by_contra hne
  have hpair : ({j₁, j₀} : Finset (Fin n₂)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ j ∈ ({j₁, j₀} : Finset (Fin n₂)), X i j ≤ ∑ j, X i j :=
    Finset.sum_le_sum_of_subset_of_nonneg hpair fun j _ _ ↦ hX.entry_nonneg i j
  rw [Finset.sum_pair hne, hj₁, hj₀, hsum] at hle
  linarith

/-- Distinct rows of an assignment matrix cannot both have `1` in the same column. -/
theorem IsAssignmentMatrix.row_injective {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsAssignmentMatrix X) {i₁ i₂ : Fin n₁} {j : Fin n₂}
    (h₁ : X i₁ j = 1) (h₂ : X i₂ j = 1) : i₁ = i₂ := by
  by_contra hne
  have hpair : ({i₁, i₂} : Finset (Fin n₁)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ i ∈ ({i₁, i₂} : Finset (Fin n₁)), X i j ≤ ∑ i, X i j :=
    Finset.sum_le_sum_of_subset_of_nonneg hpair fun i _ _ ↦ hX.entry_nonneg i j
  have hcol : ∑ i, X i j ≤ 1 := hX.2.1 j
  rw [Finset.sum_pair hne, h₁, h₂] at hle
  linarith

/-- Binary indicator matrix associated to an injective correspondence `σ : Fin n₁ ↪ Fin n₂`. -/
def embeddingToMatrix {n₁ n₂ : ℕ} (σ : Fin n₁ ↪ Fin n₂) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

theorem embeddingToMatrix_def {n₁ n₂ : ℕ} (σ : Fin n₁ ↪ Fin n₂) :
    embeddingToMatrix σ = Matrix.of fun i j ↦ if σ i = j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem embeddingToMatrix_apply {n₁ n₂ : ℕ} (σ : Fin n₁ ↪ Fin n₂) (i : Fin n₁) (j : Fin n₂) :
    embeddingToMatrix σ i j = if σ i = j then 1 else 0 := by
  rfl

/-- For every injective correspondence `σ : Fin n₁ ↪ Fin n₂`, `embeddingToMatrix σ` satisfies
`IsAssignmentMatrix`. -/
theorem isAssignmentMatrix_embeddingToMatrix {n₁ n₂ : ℕ} (σ : Fin n₁ ↪ Fin n₂) :
    IsAssignmentMatrix (embeddingToMatrix σ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : σ i = j <;> simp [h]
  · classical
    by_cases hex : ∃ i, σ i = j
    · rcases hex with ⟨i₀, rfl⟩
      have hsum : ∑ i : Fin n₁, (if σ i = σ i₀ then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne
          exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne (σ.injective heq))
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i₀))
      simp only [embeddingToMatrix_apply]
      exact hsum.le
    · push Not at hex
      have hsum : ∑ i : Fin n₁, (if σ i = j then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hex i h)
      simp only [embeddingToMatrix_apply, hsum, zero_le_one]
  · simp

/-- Injective vertex correspondence extracted from an assignment matrix `X`. -/
noncomputable def matrixToEmbedding {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hX : IsAssignmentMatrix X) : Fin n₁ ↪ Fin n₂ where
  toFun i := (hX.existsUnique_col i).choose
  inj' i₁ i₂ heq := by
    have h₁ : X i₁ ((hX.existsUnique_col i₁).choose) = 1 :=
      (hX.existsUnique_col i₁).choose_spec.1
    have h₂ : X i₂ ((hX.existsUnique_col i₁).choose) = 1 := by
      simpa [heq] using (hX.existsUnique_col i₂).choose_spec.1
    exact hX.row_injective h₁ h₂

@[simp]
theorem matrixToEmbedding_apply_eq_iff {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsAssignmentMatrix X) (i : Fin n₁) (j : Fin n₂) :
    matrixToEmbedding X hX i = j ↔ X i j = 1 := by
  constructor
  · rintro rfl
    exact (hX.existsUnique_col i).choose_spec.1
  · intro hj
    exact ((hX.existsUnique_col i).choose_spec.2 j hj).symm

@[simp]
theorem embeddingToMatrix_matrixToEmbedding {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsAssignmentMatrix X) :
    embeddingToMatrix (matrixToEmbedding X hX) = X := by
  ext i j
  rw [embeddingToMatrix_apply]
  by_cases h : matrixToEmbedding X hX i = j
  · have h1 : X i j = 1 := (matrixToEmbedding_apply_eq_iff hX i j).mp h
    simp [h, h1]
  · have hne1 : X i j ≠ 1 := mt (matrixToEmbedding_apply_eq_iff hX i j).mpr h
    have h0 : X i j = 0 := (hX.1 i j).resolve_right hne1
    simp [h, h0]

@[simp]
theorem matrixToEmbedding_embeddingToMatrix {n₁ n₂ : ℕ} (σ : Fin n₁ ↪ Fin n₂) :
    matrixToEmbedding (embeddingToMatrix σ) (isAssignmentMatrix_embeddingToMatrix σ) = σ := by
  ext i
  have h : embeddingToMatrix σ i (σ i) = 1 := by simp
  have hiff := matrixToEmbedding_apply_eq_iff (isAssignmentMatrix_embeddingToMatrix σ) i (σ i)
  exact congrArg Fin.val (hiff.mpr h)

/-- Canonical bijection between `n₁ × n₂` assignment matrices and injective maps
`Fin n₁ ↪ Fin n₂`. -/
noncomputable def assignmentMatrixEquiv (n₁ n₂ : ℕ) :
    {X : Matrix (Fin n₁) (Fin n₂) ℝ // IsAssignmentMatrix X} ≃ (Fin n₁ ↪ Fin n₂) where
  toFun X := matrixToEmbedding X.1 X.2
  invFun σ := ⟨embeddingToMatrix σ, isAssignmentMatrix_embeddingToMatrix σ⟩
  left_inv X := Subtype.ext (embeddingToMatrix_matrixToEmbedding X.2)
  right_inv σ := matrixToEmbedding_embeddingToMatrix σ

@[simp]
theorem assignmentMatrixEquiv_apply {n₁ n₂ : ℕ}
    (X : {X : Matrix (Fin n₁) (Fin n₂) ℝ // IsAssignmentMatrix X}) :
    assignmentMatrixEquiv n₁ n₂ X = matrixToEmbedding X.1 X.2 := by
  rfl

@[simp]
theorem assignmentMatrixEquiv_symm_apply_coe {n₁ n₂ : ℕ} (σ : Fin n₁ ↪ Fin n₂) :
    ((assignmentMatrixEquiv n₁ n₂).symm σ : Matrix (Fin n₁) (Fin n₂) ℝ) =
      embeddingToMatrix σ := by
  rfl

/-- The assignment matrix domain `assignmentMatrixSet n₁ n₂` is nonempty if and only if
`n₁ ≤ n₂`. -/
theorem assignmentMatrixSet_nonempty_iff {n₁ n₂ : ℕ} :
    (assignmentMatrixSet n₁ n₂).Nonempty ↔ n₁ ≤ n₂ := by
  constructor
  · rintro ⟨X, hX⟩
    have σ := matrixToEmbedding X hX
    simpa using Fintype.card_le_of_injective σ σ.injective
  · intro hle
    exact ⟨embeddingToMatrix (Fin.castLEEmb hle),
      isAssignmentMatrix_embeddingToMatrix (Fin.castLEEmb hle)⟩

/-- The assignment matrix domain `assignmentMatrixSet n₁ n₂` is always finite. -/
theorem finite_assignmentMatrixSet (n₁ n₂ : ℕ) : (assignmentMatrixSet n₁ n₂).Finite := by
  have hfin : Finite (assignmentMatrixSet n₁ n₂) :=
    Finite.of_equiv (Fin n₁ ↪ Fin n₂) (assignmentMatrixEquiv n₁ n₂).symm
  exact Set.finite_coe_iff.mp hfin

/-- When `n₁ = n₂`, every column of an assignment matrix sums to `1`. -/
theorem IsAssignmentMatrix.col_sum_eq_one_of_eq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsAssignmentMatrix X) (j : Fin n) : ∑ i, X i j = 1 := by
  by_contra hne
  have hlt : ∑ i, X i j < 1 := lt_of_le_of_ne (hX.2.1 j) hne
  have hsum_cols : ∑ j' : Fin n, ∑ i : Fin n, X i j' < ∑ _j' : Fin n, (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun j' _ ↦ hX.2.1 j') ⟨j, Finset.mem_univ j, hlt⟩
  have hsum_rows : ∑ j' : Fin n, ∑ i : Fin n, X i j' = ∑ _j' : Fin n, (1 : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ hX.2.2 i
  linarith

end AssignmentDomain

/-! ### 2. QAP and Degree-`n₁` Hypergraph Matching Objectives -/

section Objectives

/-- The quadratic assignment problem objective combining pairwise edge dissimilarities `D` and
unary vertex dissimilarities `C` on an `n₁ × n₂` matrix `X`. -/
def qapObjective {n₁ n₂ : ℕ} (C : Matrix (Fin n₁) (Fin n₂) ℝ)
    (D : Fin n₁ → Fin n₂ → Fin n₁ → Fin n₂ → ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, D i j k l * X i j * X k l) + ∑ i, ∑ j, C i j * X i j

theorem qapObjective_def {n₁ n₂ : ℕ} (C : Matrix (Fin n₁) (Fin n₂) ℝ)
    (D : Fin n₁ → Fin n₂ → Fin n₁ → Fin n₂ → ℝ) :
    qapObjective C D = fun X ↦
      (∑ i, ∑ j, ∑ k, ∑ l, D i j k l * X i j * X k l) + ∑ i, ∑ j, C i j * X i j := by
  rfl

@[simp, grind =]
theorem qapObjective_apply {n₁ n₂ : ℕ} (C : Matrix (Fin n₁) (Fin n₂) ℝ)
    (D : Fin n₁ → Fin n₂ → Fin n₁ → Fin n₂ → ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    qapObjective C D X =
      (∑ i, ∑ j, ∑ k, ∑ l, D i j k l * X i j * X k l) + ∑ i, ∑ j, C i j * X i j := by
  rfl

/-- Evaluation of `qapObjective` on an injective assignment `embeddingToMatrix σ`. -/
theorem qapObjective_embeddingToMatrix {n₁ n₂ : ℕ} (C : Matrix (Fin n₁) (Fin n₂) ℝ)
    (D : Fin n₁ → Fin n₂ → Fin n₁ → Fin n₂ → ℝ) (σ : Fin n₁ ↪ Fin n₂) :
    qapObjective C D (embeddingToMatrix σ) =
      (∑ i, ∑ k, D i (σ i) k (σ k)) + ∑ i, C i (σ i) := by
  simp [qapObjective]

/-- A degree-`d` hyperedge dissimilarity tensor mapping a `d`-tuple of reference vertices in
`Fin n₁` and a `d`-tuple of target vertices in `Fin n₂` to a real dissimilarity cost. -/
abbrev DissimilarityTensor (n₁ n₂ d : ℕ) : Type :=
  (Fin d → Fin n₁) → (Fin d → Fin n₂) → ℝ

/-- A family of hyperedge dissimilarity tensors indexed by hyperedge degree `d : ℕ`. -/
abbrev DissimilarityFamily (n₁ n₂ : ℕ) : Type :=
  ∀ d : ℕ, DissimilarityTensor n₁ n₂ d

/-- Entrywise non-negativity of a hyperedge dissimilarity family across all degrees and tuples. -/
def IsNonnegDissimilarity {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) : Prop :=
  ∀ (d : ℕ) (l : Fin d → Fin n₁) (l' : Fin d → Fin n₂), 0 ≤ Z d l l'

@[simp, grind =]
theorem isNonnegDissimilarity_iff {n₁ n₂ : ℕ} {Z : DissimilarityFamily n₁ n₂} :
    IsNonnegDissimilarity Z ↔ ∀ d l l', 0 ≤ Z d l l' := by
  rfl

/-- The finset of strictly increasing `d`-tuples of reference vertices in `Fin n₁`, representing
ordered hyperedges `1 ≤ l₁ < l₂ < ⋯ < l_d ≤ n₁`. -/
def strictMonoTuples (d n₁ : ℕ) : Finset (Fin d → Fin n₁) :=
  Finset.univ.filter (StrictMono : (Fin d → Fin n₁) → Prop)

theorem strictMonoTuples_def (d n₁ : ℕ) :
    strictMonoTuples d n₁ = Finset.univ.filter (StrictMono : (Fin d → Fin n₁) → Prop) := by
  rfl

@[simp, grind =]
theorem mem_strictMonoTuples_iff {d n₁ : ℕ} {l : Fin d → Fin n₁} :
    l ∈ strictMonoTuples d n₁ ↔ StrictMono l := by
  simp [strictMonoTuples]

/-- Lower bound `r ≤ l r` along any strictly increasing tuple `l : Fin d → Fin n₁`. -/
theorem strictMono_index_le_val {d n₁ : ℕ} {l : Fin d → Fin n₁} (hl : StrictMono l) :
    ∀ r : Fin d, (r : ℕ) ≤ (l r : ℕ) := by
  intro ⟨r, hr⟩
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hr' : r < d := Nat.lt_of_succ_lt hr
    have hlt : (l ⟨r, hr'⟩ : ℕ) < (l ⟨r + 1, hr⟩ : ℕ) :=
      hl (show (⟨r, hr'⟩ : Fin d) < ⟨r + 1, hr⟩ from Nat.lt_succ_self r)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hr') hlt)

/-- No strictly increasing `d`-tuple in `Fin n₁` exists when `n₁ < d`. -/
theorem strictMonoTuples_eq_empty_of_lt {d n₁ : ℕ} (h : n₁ < d) :
    strictMonoTuples d n₁ = ∅ := by
  ext l
  simp only [mem_strictMonoTuples_iff, Finset.notMem_empty, iff_false]
  intro hl
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le n₁) h
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hle : d - 1 ≤ (l last : ℕ) := strictMono_index_le_val hl last
  have hlt : (l last : ℕ) < n₁ := (l last).isLt
  omega

/-- Degree-`d` component of the hypergraph matching objective on a matrix `X`. -/
def degreeObjective {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (d : ℕ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  ∑ l ∈ strictMonoTuples d n₁, ∑ l' : Fin d → Fin n₂, Z d l l' * ∏ r : Fin d, X (l r) (l' r)

theorem degreeObjective_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (d : ℕ) :
    degreeObjective Z d = fun X ↦
      ∑ l ∈ strictMonoTuples d n₁,
        ∑ l' : Fin d → Fin n₂, Z d l l' * ∏ r : Fin d, X (l r) (l' r) := by
  rfl

@[simp, grind =]
theorem degreeObjective_apply {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (d : ℕ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    degreeObjective Z d X =
      ∑ l ∈ strictMonoTuples d n₁,
        ∑ l' : Fin d → Fin n₂, Z d l l' * ∏ r : Fin d, X (l r) (l' r) := by
  rfl

/-- The full degree-`n₁` hypergraph matching objective summing `degreeObjective Z d X` over
`d ∈ {1, …, n₁}`. -/
def hypergraphObjective {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 n₁, degreeObjective Z d X

theorem hypergraphObjective_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) :
    hypergraphObjective Z = fun X ↦ ∑ d ∈ Finset.Icc 1 n₁, degreeObjective Z d X := by
  rfl

@[simp, grind =]
theorem hypergraphObjective_apply {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    hypergraphObjective Z X = ∑ d ∈ Finset.Icc 1 n₁, degreeObjective Z d X := by
  rfl

/-- On an assignment matrix `embeddingToMatrix σ`, the product `∏ r, X (l r) (l' r)` isolates the
single target tuple `l' = σ ∘ l`. -/
private theorem prod_embeddingToMatrix_eq_ite {n₁ n₂ d : ℕ} (σ : Fin n₁ ↪ Fin n₂)
    (l : Fin d → Fin n₁) (l' : Fin d → Fin n₂) :
    (∏ r : Fin d, embeddingToMatrix σ (l r) (l' r)) = if l' = σ ∘ l then 1 else 0 := by
  by_cases h : l' = σ ∘ l
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]
    have hex : ∃ r : Fin d, l' r ≠ σ (l r) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨r₀, hr₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀.symm])

/-- Evaluation of `degreeObjective` on `embeddingToMatrix σ`. -/
theorem degreeObjective_embeddingToMatrix {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (d : ℕ)
    (σ : Fin n₁ ↪ Fin n₂) :
    degreeObjective Z d (embeddingToMatrix σ) =
      ∑ l ∈ strictMonoTuples d n₁, Z d l (σ ∘ l) := by
  rw [degreeObjective_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hinner :
      (∑ l' : Fin d → Fin n₂, Z d l l' * ∏ r : Fin d, embeddingToMatrix σ (l r) (l' r)) =
        ∑ l' : Fin d → Fin n₂, if l' = σ ∘ l then Z d l l' else 0 := by
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [prod_embeddingToMatrix_eq_ite]
    by_cases h : l' = σ ∘ l <;> simp [h]
  rw [hinner]
  simp

/-- Evaluation of `hypergraphObjective` on `embeddingToMatrix σ`. -/
theorem hypergraphObjective_embeddingToMatrix {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (σ : Fin n₁ ↪ Fin n₂) :
    hypergraphObjective Z (embeddingToMatrix σ) =
      ∑ d ∈ Finset.Icc 1 n₁, ∑ l ∈ strictMonoTuples d n₁, Z d l (σ ∘ l) := by
  rw [hypergraphObjective_apply]
  exact Finset.sum_congr rfl fun d _ ↦ degreeObjective_embeddingToMatrix Z d σ

/-- Evaluation of `hypergraphObjective` on any assignment matrix `X` via its extracted embedding
`matrixToEmbedding X hX`. -/
theorem hypergraphObjective_eq_sum_matrixToEmbedding {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} (hX : IsAssignmentMatrix X) :
    hypergraphObjective Z X =
      ∑ d ∈ Finset.Icc 1 n₁, ∑ l ∈ strictMonoTuples d n₁, Z d l (matrixToEmbedding X hX ∘ l) := by
  conv_lhs => rw [← embeddingToMatrix_matrixToEmbedding hX]
  exact hypergraphObjective_embeddingToMatrix Z (matrixToEmbedding X hX)

/-- Non-negativity of `hypergraphObjective` on `assignmentMatrixSet` for non-negative
dissimilarity families. -/
theorem hypergraphObjective_nonneg {n₁ n₂ : ℕ} {Z : DissimilarityFamily n₁ n₂}
    (hZ : IsNonnegDissimilarity Z) {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsAssignmentMatrix X) : 0 ≤ hypergraphObjective Z X := by
  rw [hypergraphObjective_eq_sum_matrixToEmbedding Z hX]
  exact Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun l _ ↦ hZ d l _

end Objectives

/-! ### 3. Branch-`k` Permutation Pool and Cost Stratification -/

section Stratification

/-- Number of branch steps `⌈n₁ / k⌉ = (n₁ + k - 1) / k` required to assign `n₁` vertices in
blocks of size at most `k`. When `k ∣ n₁` and `0 < k`, this equals `n₁ / k`. -/
def branchCount (n₁ k : ℕ) : ℕ :=
  (n₁ + k - 1) / k

theorem branchCount_def (n₁ k : ℕ) : branchCount n₁ k = (n₁ + k - 1) / k := by
  rfl

/-- When `k ∣ n₁` and `0 < k`, `branchCount n₁ k` equals `n₁ / k`. -/
theorem branchCount_eq_div_of_dvd {n₁ k : ℕ} (hk : 0 < k) (hdvd : k ∣ n₁) :
    branchCount n₁ k = n₁ / k := by
  rcases hdvd with ⟨M, rfl⟩
  rw [branchCount_def]
  have h1 : k * M + k - 1 = k * M + (k - 1) := by omega
  rw [h1, Nat.add_comm (k * M), Nat.add_mul_div_left _ _ hk,
    Nat.div_eq_of_lt (Nat.sub_lt hk Nat.zero_lt_one), zero_add, Nat.mul_div_cancel_left M hk]

@[simp]
theorem branchCount_one (n₁ : ℕ) : branchCount n₁ 1 = n₁ := by
  simp [branchCount]

theorem branchCount_self {n₁ : ℕ} (hn : 0 < n₁) : branchCount n₁ n₁ = 1 := by
  exact (branchCount_eq_div_of_dvd hn (dvd_refl n₁)).trans (Nat.div_self hn)

theorem le_branchCount_mul {n₁ k : ℕ} (hk : 0 < k) : n₁ ≤ branchCount n₁ k * k := by
  rw [branchCount_def]
  have hmod := Nat.div_add_mod (n₁ + k - 1) k
  have hlt : (n₁ + k - 1) % k < k := Nat.mod_lt _ hk
  have hmul : k * ((n₁ + k - 1) / k) = (n₁ + k - 1) / k * k := Nat.mul_comm _ _
  omega

theorem pred_branchCount_mul_lt {n₁ k : ℕ} (hn : 0 < n₁) (hk : 0 < k) :
    (branchCount n₁ k - 1) * k < n₁ := by
  rw [branchCount_def]
  have hpos : 0 < (n₁ + k - 1) / k := by
    apply Nat.div_pos _ hk
    omega
  have hmod := Nat.div_add_mod (n₁ + k - 1) k
  have hmul : k * ((n₁ + k - 1) / k) = (n₁ + k - 1) / k * k := Nat.mul_comm _ _
  have hsub : ((n₁ + k - 1) / k - 1) * k = (n₁ + k - 1) / k * k - k := by
    rw [Nat.sub_mul, one_mul]
  omega

theorem branchCount_pos {n₁ k : ℕ} (hn : 0 < n₁) (hk : 0 < k) : 0 < branchCount n₁ k := by
  have h := le_branchCount_mul (n₁ := n₁) hk
  by_contra h0
  have hzero : branchCount n₁ k = 0 := Nat.eq_zero_of_not_pos h0
  rw [hzero, zero_mul] at h
  omega

/-- Number of vertices in `Fin n₁` assigned upon completion of branch `m`, namely
`min (m * k) n₁`. -/
def assignedPrefixLen (n₁ k m : ℕ) : ℕ :=
  min (m * k) n₁

@[simp, grind =]
theorem assignedPrefixLen_apply (n₁ k m : ℕ) :
    assignedPrefixLen n₁ k m = min (m * k) n₁ := by
  rfl

theorem assignedPrefixLen_zero (n₁ k : ℕ) : assignedPrefixLen n₁ k 0 = 0 := by
  simp [assignedPrefixLen]

theorem assignedPrefixLen_branchCount {n₁ k : ℕ} (hk : 0 < k) :
    assignedPrefixLen n₁ k (branchCount n₁ k) = n₁ :=
  min_eq_right (le_branchCount_mul hk)

/-- Number of vertices assigned during the `m`-th branch (`1`-indexed). When `k ∣ n₁` and
`1 ≤ m ≤ n₁ / k`, this equals `k`. -/
def branchBlockSize (n₁ k m : ℕ) : ℕ :=
  assignedPrefixLen n₁ k m - assignedPrefixLen n₁ k (m - 1)

theorem branchBlockSize_def (n₁ k m : ℕ) :
    branchBlockSize n₁ k m = assignedPrefixLen n₁ k m - assignedPrefixLen n₁ k (m - 1) := by
  rfl

theorem branchBlockSize_eq_of_dvd {n₁ k m : ℕ} (hk : 0 < k) (hdvd : k ∣ n₁)
    (hm1 : 1 ≤ m) (hmM : m ≤ n₁ / k) :
    branchBlockSize n₁ k m = k := by
  rcases hdvd with ⟨M, rfl⟩
  rw [Nat.mul_div_cancel_left M hk] at hmM
  have h1 : m * k ≤ k * M := by
    rw [Nat.mul_comm k M]
    exact Nat.mul_le_mul_right k hmM
  have h2 : (m - 1) * k ≤ k * M := by
    rw [Nat.mul_comm k M]
    exact Nat.mul_le_mul_right k (le_trans (Nat.sub_le m 1) hmM)
  have hsub : m * k - (m - 1) * k = k := by
    have hmul : m * k = (m - 1) * k + k := by
      calc m * k = (m - 1 + 1) * k := by rw [Nat.sub_add_cancel hm1]
      _ = (m - 1) * k + k := by rw [Nat.add_mul, one_mul]
    omega
  rw [branchBlockSize_def, assignedPrefixLen_apply, assignedPrefixLen_apply,
    min_eq_left h1, min_eq_left h2, hsub]

/-- Canonical duplicate-free list of all `b`-tuples of distinct elements from `Fin n₂`,
representing the candidate `k`-permutation pool `P`. -/
def branchPermutations (n₂ : ℕ) : ℕ → List (List (Fin n₂))
  | 0 => [[]]
  | b + 1 =>
    (List.finRange n₂).flatMap fun x ↦
      ((branchPermutations n₂ b).filter (fun xs ↦ x ∉ xs)).map (fun xs ↦ x :: xs)

@[simp]
theorem branchPermutations_zero (n₂ : ℕ) : branchPermutations n₂ 0 = [[]] := by
  rfl

theorem branchPermutations_succ (n₂ b : ℕ) :
    branchPermutations n₂ (b + 1) =
      (List.finRange n₂).flatMap fun x ↦
        ((branchPermutations n₂ b).filter (fun xs ↦ x ∉ xs)).map (fun xs ↦ x :: xs) := by
  rfl

@[simp, grind =]
theorem mem_branchPermutations_iff {n₂ b : ℕ} {xs : List (Fin n₂)} :
    xs ∈ branchPermutations n₂ b ↔ xs.length = b ∧ xs.Nodup := by
  induction b generalizing xs with
  | zero =>
    simp only [branchPermutations_zero, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, List.nodup_nil⟩
    · rintro ⟨hlen, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | succ b ih =>
    simp only [branchPermutations, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ys, ⟨hys_mem, hx_not⟩, rfl⟩
      rcases ih.mp hys_mem with ⟨hlen, hnodup⟩
      exact ⟨by simp [hlen], List.nodup_cons.mpr ⟨hx_not, hnodup⟩⟩
    · intro ⟨hlen, hnodup⟩
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        rw [List.nodup_cons] at hnodup
        exact ⟨x, ys, ⟨ih.mpr ⟨by simpa using hlen, hnodup.2⟩, hnodup.1⟩, rfl⟩

/-- `branchPermutations n₂ b` contains no duplicate `b`-tuples. -/
theorem nodup_branchPermutations (n₂ b : ℕ) : (branchPermutations n₂ b).Nodup := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [branchPermutations]
    rw [List.nodup_flatMap]
    refine ⟨fun x _ ↦ ?_, ?_⟩
    · exact (ih.filter _).map (fun _ _ h ↦ (List.cons.inj h).2)
    · refine (List.nodup_finRange n₂).pairwise_of_forall_ne fun x _ y _ hne zs hzx hzy ↦ ?_
      simp only [List.mem_map] at hzx hzy
      rcases hzx with ⟨xs, _, rfl⟩
      rcases hzy with ⟨ys, _, hcons⟩
      exact hne (List.cons.inj hcons).1.symm

private lemma sum_ite_eq_length_filter {α : Type*} (p : α → Bool) (l : List α) :
    (l.map fun x ↦ if p x then 1 else 0).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a
    · simp [hp, ih]
    · simp [hp, ih, Nat.add_comm]

private lemma length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- Exact cardinality of the `b`-permutation pool `branchPermutations n₂ b`:
`(branchPermutations n₂ b).length = n₂.descFactorial b` (which equals `n₂! / (n₂ - b)!`
whenever `b ≤ n₂`). -/
theorem length_branchPermutations (n₂ b : ℕ) :
    (branchPermutations n₂ b).length = n₂.descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hb : n₂ < b + 1
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hb, List.length_eq_zero_iff]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro xs hmem
      rcases mem_branchPermutations_iff.mp hmem with ⟨hlen, hnodup⟩
      have hle : xs.length ≤ Fintype.card (Fin n₂) := hnodup.length_le_card
      simp only [Fintype.card_fin, hlen] at hle
      omega
    · push Not at hb
      have htotal :
          ((List.finRange n₂).map fun x ↦
            ((branchPermutations n₂ b).filter (fun xs ↦ x ∉ xs)).length).sum =
          ((branchPermutations n₂ b).map fun xs ↦
            ((List.finRange n₂).filter (fun x ↦ x ∉ xs)).length).sum := by
        have hswap : ∀ (L : List (List (Fin n₂))),
            ((List.finRange n₂).map fun x ↦ (L.filter (fun xs ↦ x ∉ xs)).length).sum =
              (L.map fun xs ↦ ((List.finRange n₂).filter (fun x ↦ x ∉ xs)).length).sum := by
          intro L
          induction L with
          | nil => simp
          | cons hd tl ihL =>
            have hstep :
                ((List.finRange n₂).map fun x ↦
                  ((hd :: tl).filter (fun xs ↦ x ∉ xs)).length).sum =
                ((List.finRange n₂).map fun x ↦
                  (if decide (x ∉ hd) then 1 else 0) +
                    (tl.filter (fun xs ↦ x ∉ xs)).length).sum := by
              congr 1
              refine List.map_congr_left fun x _ ↦ ?_
              by_cases hx : x ∉ hd
              · simp [hx, Nat.add_comm]
              · simp [hx]
            rw [hstep, List.sum_map_add, ihL]
            simp only [List.map_cons, List.sum_cons]
            congr 1
            exact sum_ite_eq_length_filter (fun x ↦ decide (x ∉ hd)) (List.finRange n₂)
        exact hswap (branchPermutations n₂ b)
      simp only [branchPermutations, List.length_flatMap, List.length_map]
      rw [htotal]
      have hconst : ∀ xs ∈ branchPermutations n₂ b,
          ((List.finRange n₂).filter (fun x ↦ x ∉ xs)).length = n₂ - b := by
        intro xs hxs
        rcases mem_branchPermutations_iff.mp hxs with ⟨hlen, hnodup⟩
        have hpart :
            ((List.finRange n₂).filter (fun x ↦ x ∈ xs)).length +
              ((List.finRange n₂).filter (fun x ↦ x ∉ xs)).length =
                (List.finRange n₂).length := by
          simpa using length_filter_add_not (fun x : Fin n₂ ↦ decide (x ∈ xs))
            (List.finRange n₂)
        have hin : ((List.finRange n₂).filter (fun x ↦ x ∈ xs)).length = b := by
          have hsub : List.Perm ((List.finRange n₂).filter (fun x ↦ x ∈ xs)) xs := by
            refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n₂).filter _) hnodup).mpr ?_
            intro x
            simp
          rw [hsub.length_eq, hlen]
        rw [List.length_finRange, hin] at hpart
        omega
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul, ih,
        Nat.descFactorial_succ, Nat.mul_comm]

/-- Factorial ratio formula `|P| = n₂! / (n₂ - k)!` when `k ≤ n₂`. -/
theorem length_branchPermutations_eq_div_factorial {n₂ k : ℕ} (hk : k ≤ n₂) :
    (branchPermutations n₂ k).length = n₂.factorial / (n₂ - k).factorial := by
  rw [length_branchPermutations, Nat.descFactorial_eq_div hk]

/-- Strictly increasing degree-`d` hyperedges in `Fin n₁` whose largest vertex index belongs to
branch `m` (`(m - 1) * k ≤ l (d - 1) < m * k`, `1`-indexed in `m`). -/
def branchHyperedges (n₁ k m d : ℕ) : Finset (Fin d → Fin n₁) :=
  Finset.univ.filter fun l : Fin d → Fin n₁ ↦
    StrictMono l ∧ ∃ hd : 0 < d,
      (m - 1) * k ≤ (l ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : ℕ) ∧
        (l ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : ℕ) < m * k

theorem branchHyperedges_def (n₁ k m d : ℕ) :
    branchHyperedges n₁ k m d =
      Finset.univ.filter fun l : Fin d → Fin n₁ ↦
        StrictMono l ∧ ∃ hd : 0 < d,
          (m - 1) * k ≤ (l ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : ℕ) ∧
            (l ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : ℕ) < m * k := by
  rfl

@[simp, grind =]
theorem mem_branchHyperedges_iff {n₁ k m d : ℕ} {l : Fin d → Fin n₁} :
    l ∈ branchHyperedges n₁ k m d ↔
      StrictMono l ∧ ∃ hd : 0 < d,
        (m - 1) * k ≤ (l ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : ℕ) ∧
          (l ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : ℕ) < m * k := by
  simp [branchHyperedges]

@[simp]
theorem branchHyperedges_zero_right (n₁ k m : ℕ) : branchHyperedges n₁ k m 0 = ∅ := by
  ext l
  simp [branchHyperedges]

@[simp]
theorem branchHyperedges_zero_branch (n₁ k d : ℕ) : branchHyperedges n₁ k 0 d = ∅ := by
  ext l
  simp [branchHyperedges]

/-- Every coordinate of `l ∈ branchHyperedges n₁ k m d` lies strictly below
`assignedPrefixLen n₁ k m = min (m * k) n₁`. -/
theorem branchHyperedges_coord_lt {n₁ k m d : ℕ} {l : Fin d → Fin n₁}
    (hl : l ∈ branchHyperedges n₁ k m d) (r : Fin d) :
    (l r : ℕ) < assignedPrefixLen n₁ k m := by
  rcases (mem_branchHyperedges_iff.mp hl) with ⟨hmono, hd, _, hlt⟩
  rw [assignedPrefixLen_apply]
  refine lt_min ?_ (l r).isLt
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hrle : r ≤ last := Fin.le_def.mpr (by have := r.isLt; simp [last]; omega)
  have hle : (l r : ℕ) ≤ (l last : ℕ) := Fin.le_def.mp (hmono.monotone hrle)
  exact lt_of_le_of_lt hle hlt

/-- No strictly increasing `d`-tuple can have its maximum below `m * k` when `m * k < d`. -/
theorem branchHyperedges_eq_empty_of_gt {n₁ k m d : ℕ} (hd : m * k < d) :
    branchHyperedges n₁ k m d = ∅ := by
  ext l
  simp only [mem_branchHyperedges_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hmono, hd0, _, hlt⟩
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩
  have hle : d - 1 ≤ (l last : ℕ) := strictMono_index_le_val hmono last
  have hl_eq : (l ⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩ : ℕ) = (l last : ℕ) := rfl
  omega

/-- Hyperedge sets resolved at distinct branches `m₁ ≠ m₂` are pairwise disjoint. -/
theorem disjoint_branchHyperedges {n₁ k m₁ m₂ d : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (branchHyperedges n₁ k m₁ d) (branchHyperedges n₁ k m₂ d) := by
  rw [Finset.disjoint_left]
  intro l h₁ h₂
  rcases (mem_branchHyperedges_iff.mp h₁) with ⟨_, hd, hlo₁, hhi₁⟩
  rcases (mem_branchHyperedges_iff.mp h₂) with ⟨_, _, hlo₂, hhi₂⟩
  by_cases hm₁ : m₁ = 0
  · subst hm₁; simp at hhi₁
  · by_cases hm₂ : m₂ = 0
    · subst hm₂; simp at hhi₂
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : m₁ * k ≤ (m₂ - 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
      · have : m₂ * k ≤ (m₁ - 1) * k := Nat.mul_le_mul_right k (by omega)
        omega

/-- Degree-`d` hyperedge dissimilarity resolved at branch `m` (`\Xi^{(d)}_m` in the paper). -/
def branchDegreeCost {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m d : ℕ)
    (φ : Fin n₁ → Fin n₂) : ℝ :=
  ∑ l ∈ branchHyperedges n₁ k m d, Z d l (φ ∘ l)

theorem branchDegreeCost_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m d : ℕ) :
    branchDegreeCost Z k m d = fun φ ↦ ∑ l ∈ branchHyperedges n₁ k m d, Z d l (φ ∘ l) := by
  rfl

@[simp, grind =]
theorem branchDegreeCost_apply {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m d : ℕ)
    (φ : Fin n₁ → Fin n₂) :
    branchDegreeCost Z k m d φ = ∑ l ∈ branchHyperedges n₁ k m d, Z d l (φ ∘ l) := by
  rfl

theorem branchDegreeCost_eq_zero_of_gt {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    {k m d : ℕ} (hd : m * k < d) (φ : Fin n₁ → Fin n₂) :
    branchDegreeCost Z k m d φ = 0 := by
  simp [branchDegreeCost, branchHyperedges_eq_empty_of_gt hd]

/-- Initial branch selection rule `H₁` summing `branchDegreeCost Z k 1 d` over degrees
`1 ≤ d ≤ k`. -/
def selectionRule1 {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (φ : Fin n₁ → Fin n₂) : ℝ :=
  ∑ d ∈ Finset.Icc 1 k, branchDegreeCost Z k 1 d φ

theorem selectionRule1_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) :
    selectionRule1 Z k = fun φ ↦ ∑ d ∈ Finset.Icc 1 k, branchDegreeCost Z k 1 d φ := by
  rfl

@[simp, grind =]
theorem selectionRule1_apply {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (φ : Fin n₁ → Fin n₂) :
    selectionRule1 Z k φ = ∑ d ∈ Finset.Icc 1 k, branchDegreeCost Z k 1 d φ := by
  rfl

/-- Branch selection rule `H_m` (`1`-indexed in `m`): `selectionRule1` at `m = 1`, and
`∑ d ∈ Icc 1 (2 * k), branchDegreeCost Z k m d` for `m ≥ 2` (`0` at `m = 0`). -/
def selectionRule {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) : ℝ :=
  if m = 0 then 0
  else if m = 1 then selectionRule1 Z k φ
  else ∑ d ∈ Finset.Icc 1 (2 * k), branchDegreeCost Z k m d φ

theorem selectionRule_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ) :
    selectionRule Z k m = fun φ ↦
      if m = 0 then 0
      else if m = 1 then selectionRule1 Z k φ
      else ∑ d ∈ Finset.Icc 1 (2 * k), branchDegreeCost Z k m d φ := by
  rfl

@[simp]
theorem selectionRule_zero {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (φ : Fin n₁ → Fin n₂) : selectionRule Z k 0 φ = 0 := by
  simp [selectionRule]

@[simp]
theorem selectionRule_one {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (φ : Fin n₁ → Fin n₂) : selectionRule Z k 1 φ = selectionRule1 Z k φ := by
  simp [selectionRule]

theorem selectionRule_of_two_le {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) {m : ℕ}
    (hm : 2 ≤ m) (φ : Fin n₁ → Fin n₂) :
    selectionRule Z k m φ = ∑ d ∈ Finset.Icc 1 (2 * k), branchDegreeCost Z k m d φ := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  simp [selectionRule, hm0, hm1]

/-- Uniform formula `H_m = ∑ d ∈ Icc 1 (2 * k), branchDegreeCost Z k m d` valid for all `m ≥ 1`
(since degrees `k < d ≤ 2 * k` vanish identically at `m = 1`). -/
theorem selectionRule_eq_sum_Icc_two_mul {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (φ : Fin n₁ → Fin n₂) :
    selectionRule Z k m φ = ∑ d ∈ Finset.Icc 1 (2 * k), branchDegreeCost Z k m d φ := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [selectionRule_one, selectionRule1_apply]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun d hd hnot ↦ ?_
    simp only [Finset.mem_Icc] at hd hnot
    have hgt : 1 * k < d := by omega
    exact branchDegreeCost_eq_zero_of_gt Z hgt φ
  · exact selectionRule_of_two_le Z k (by omega) φ

/-- Higher-order aggregation rule `I_m` summing `branchDegreeCost Z k m d` over degrees
`2 * k + 1 ≤ d ≤ m * k` (vanishing automatically when `m ≤ 2`). -/
def aggregationRule {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) : ℝ :=
  ∑ d ∈ Finset.Icc (2 * k + 1) (m * k), branchDegreeCost Z k m d φ

theorem aggregationRule_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ) :
    aggregationRule Z k m = fun φ ↦
      ∑ d ∈ Finset.Icc (2 * k + 1) (m * k), branchDegreeCost Z k m d φ := by
  rfl

@[simp, grind =]
theorem aggregationRule_apply {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) :
    aggregationRule Z k m φ =
      ∑ d ∈ Finset.Icc (2 * k + 1) (m * k), branchDegreeCost Z k m d φ := by
  rfl

theorem aggregationRule_of_le_two {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    {m : ℕ} (hm : m ≤ 2) (φ : Fin n₁ → Fin n₂) :
    aggregationRule Z k m φ = 0 := by
  rw [aggregationRule_apply]
  have hemp : Finset.Icc (2 * k + 1) (m * k) = ∅ := by
    rw [Finset.Icc_eq_empty_iff]
    nlinarith
  simp [hemp]

/-- Prefix-locality of `branchDegreeCost`: it depends only on `φ v` for
`(v : ℕ) < assignedPrefixLen n₁ k m`. -/
theorem branchDegreeCost_congr {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m d : ℕ)
    {φ₁ φ₂ : Fin n₁ → Fin n₂}
    (h : ∀ v : Fin n₁, (v : ℕ) < assignedPrefixLen n₁ k m → φ₁ v = φ₂ v) :
    branchDegreeCost Z k m d φ₁ = branchDegreeCost Z k m d φ₂ := by
  rw [branchDegreeCost_apply, branchDegreeCost_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  congr 1
  ext r
  exact congrArg Fin.val (h (l r) (branchHyperedges_coord_lt hl r))

/-- Prefix-locality of `selectionRule`: `H_m` depends only on the first `min (m * k) n₁`
vertex assignments. -/
theorem selectionRule_congr {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    {φ₁ φ₂ : Fin n₁ → Fin n₂}
    (h : ∀ v : Fin n₁, (v : ℕ) < assignedPrefixLen n₁ k m → φ₁ v = φ₂ v) :
    selectionRule Z k m φ₁ = selectionRule Z k m φ₂ := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [selectionRule_eq_sum_Icc_two_mul Z k (by omega),
      selectionRule_eq_sum_Icc_two_mul Z k (by omega)]
    exact Finset.sum_congr rfl fun d _ ↦ branchDegreeCost_congr Z k m d h

/-- Prefix-locality of `aggregationRule`: `I_m` depends only on the first `min (m * k) n₁`
vertex assignments. -/
theorem aggregationRule_congr {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    {φ₁ φ₂ : Fin n₁ → Fin n₂}
    (h : ∀ v : Fin n₁, (v : ℕ) < assignedPrefixLen n₁ k m → φ₁ v = φ₂ v) :
    aggregationRule Z k m φ₁ = aggregationRule Z k m φ₂ := by
  rw [aggregationRule_apply, aggregationRule_apply]
  exact Finset.sum_congr rfl fun d _ ↦ branchDegreeCost_congr Z k m d h

/-- Non-negativity of `branchDegreeCost` under `IsNonnegDissimilarity`. -/
theorem branchDegreeCost_nonneg {n₁ n₂ : ℕ} {Z : DissimilarityFamily n₁ n₂}
    (hZ : IsNonnegDissimilarity Z) (k m d : ℕ) (φ : Fin n₁ → Fin n₂) :
    0 ≤ branchDegreeCost Z k m d φ :=
  Finset.sum_nonneg fun l _ ↦ hZ d l (φ ∘ l)

/-- Non-negativity of `selectionRule` under `IsNonnegDissimilarity`. -/
theorem selectionRule_nonneg {n₁ n₂ : ℕ} {Z : DissimilarityFamily n₁ n₂}
    (hZ : IsNonnegDissimilarity Z) (k m : ℕ) (φ : Fin n₁ → Fin n₂) :
    0 ≤ selectionRule Z k m φ := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [selectionRule_eq_sum_Icc_two_mul Z k (by omega)]
    exact Finset.sum_nonneg fun d _ ↦ branchDegreeCost_nonneg hZ k m d φ

/-- Non-negativity of `aggregationRule` under `IsNonnegDissimilarity`. -/
theorem aggregationRule_nonneg {n₁ n₂ : ℕ} {Z : DissimilarityFamily n₁ n₂}
    (hZ : IsNonnegDissimilarity Z) (k m : ℕ) (φ : Fin n₁ → Fin n₂) :
    0 ≤ aggregationRule Z k m φ :=
  Finset.sum_nonneg fun d _ ↦ branchDegreeCost_nonneg hZ k m d φ

end Stratification

end Papers.arxiv_2104_10003
