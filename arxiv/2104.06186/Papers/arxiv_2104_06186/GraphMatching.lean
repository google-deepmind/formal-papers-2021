module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Raveaux, "On the unification of the
   graph edit distance and graph matching problems", arXiv:2104.06186 (v2),
   https://arxiv.org/abs/2104.06186, DOI: https://doi.org/10.1016/j.patrec.2021.02.014. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.PEquiv
public import Papers.arxiv_2104_06186.Defs

/-!
# Graph Matching Model (GMM) and Partial-Assignment Optimization

Formalization of the Quadratic-Assignment Graph Matching Model (GMM) from Section 2.1 and the
corresponding affinity-matrix quadratic form from Section 5 of the unification of Graph Matching
(GM) and Graph Edit Distance (GED) (`arXiv:2104.06186v2`).

## Main declarations

All declarations live in `Papers.arxiv_2104_06186.AttributedGraph`:

- **Feasible partial-assignment matrices**: `IsMatchingFeasible`, `isMatchingFeasible_def`,
  `isMatchingFeasible_iff`, `zero_isMatchingFeasible`, `finite_isMatchingFeasible`, and
  projection/injectivity/cardinality bounds (`isBinaryMatrix`, `colSum_le_one`, `rowSum_le_one`,
  `nonneg`, `le_one`, `eq_of_col`, `eq_of_row`, `sum_le_card_left`, `sum_le_card_right`).
- **Equivalence with partial equivalences**: `pequivToMatchingMatrix`,
  `pequivToMatchingMatrix_bot`, `pequivToMatchingMatrix_isMatchingFeasible`,
  `matchingEquivPEquiv`, `matchingEquivPEquiv_apply_mem_iff`,
  `matchingEquivPEquiv_apply_eq_some_iff`, `matchingEquivPEquiv_symm_apply`,
  `equivToMatchingMatrix`, `equivToMatchingMatrix_isMatchingFeasible`.
- **Matching objective and affinity matrix**: `matchingScore`, `matchingScore_def`,
  `matchingScore_zero`, `affinityMatrix`, `affinityMatrix_def`,
  `dotProduct_mulVec_affinityMatrix_eq`.
- **Graph matching optimization (Model GMM)**: `IsMatchingOptimal`, `isMatchingOptimal_def`,
  `isMatchingOptimal_iff`, `maxMatchingScore`, `maxMatchingScore_def`,
  `matchingScore_image_nonempty`, `matchingScore_image_bddAbove`, `exists_isMatchingOptimal`,
  `matchingScore_le_maxMatchingScore`, `le_maxMatchingScore`, `maxMatchingScore_le`,
  `zero_le_maxMatchingScore`, `isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore`,
  `exists_matchingScore_eq_maxMatchingScore`.

## Source correspondence

- `elsarticle-template-1-num.tex`:
  - Section 2.1 (Model 1 `GMM`, Eqs. `(1a)`–`(1d)`):
    `IsMatchingFeasible`, `IsMatchingOptimal`, `maxMatchingScore`, `exists_isMatchingOptimal`.
  - Section 2.1 (Eq. `(2)`): `matchingScore`.
  - Section 5 (Model 3 `GMM'`, similarity matrix `K` of size `|V₁|·|V₂| × |V₁|·|V₂|`):
    `affinityMatrix`, `dotProduct_mulVec_affinityMatrix_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06186

open Finset PaperLib

namespace AttributedGraph

/-! ### Feasible partial-assignment matrices -/

section MatchingFeasible

variable {V₁ V₂ : Type*}

/-- Predicate asserting that `Y : Matrix V₁ V₂ ℝ` is a feasible partial-assignment matrix for
graph matching: every entry is binary (`0` or `1`), every column sum is at most `1`, and every
row sum is at most `1`. -/
@[expose] def IsMatchingFeasible [Fintype V₁] [Fintype V₂] (Y : Matrix V₁ V₂ ℝ) : Prop :=
  UnitCommitment.IsBinaryMatrix Y ∧
    (∀ k : V₂, UnitCommitment.colSum Y k ≤ 1) ∧
    ∀ i : V₁, UnitCommitment.rowSum Y i ≤ 1

/-- Definitional unfolding of `IsMatchingFeasible`. -/
lemma isMatchingFeasible_def [Fintype V₁] [Fintype V₂] (Y : Matrix V₁ V₂ ℝ) :
    IsMatchingFeasible Y =
      (UnitCommitment.IsBinaryMatrix Y ∧
        (∀ k : V₂, UnitCommitment.colSum Y k ≤ 1) ∧
        ∀ i : V₁, UnitCommitment.rowSum Y i ≤ 1) := rfl

/-- Equivalence characterization of `IsMatchingFeasible`. -/
@[grind =]
theorem isMatchingFeasible_iff [Fintype V₁] [Fintype V₂] (Y : Matrix V₁ V₂ ℝ) :
    IsMatchingFeasible Y ↔
      UnitCommitment.IsBinaryMatrix Y ∧
        (∀ k : V₂, UnitCommitment.colSum Y k ≤ 1) ∧
        ∀ i : V₁, UnitCommitment.rowSum Y i ≤ 1 := by
  rw [isMatchingFeasible_def Y]

namespace IsMatchingFeasible

variable [Fintype V₁] [Fintype V₂]

/-- A feasible matching matrix is binary (`{0, 1}`-valued). -/
theorem isBinaryMatrix {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) :
    UnitCommitment.IsBinaryMatrix Y := hY.1

/-- Every column sum of a feasible matching matrix is at most `1`. -/
theorem colSum_le_one {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) (k : V₂) :
    UnitCommitment.colSum Y k ≤ 1 := hY.2.1 k

/-- Every row sum of a feasible matching matrix is at most `1`. -/
theorem rowSum_le_one {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) (i : V₁) :
    UnitCommitment.rowSum Y i ≤ 1 := hY.2.2 i

/-- Every entry of a feasible matching matrix is nonnegative. -/
theorem nonneg {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) (i : V₁) (k : V₂) :
    0 ≤ Y i k :=
  (hY.isBinaryMatrix.isUnitBoxMatrix i k).1

/-- Every entry of a feasible matching matrix is at most `1`. -/
theorem le_one {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) (i : V₁) (k : V₂) :
    Y i k ≤ 1 :=
  (hY.isBinaryMatrix.isUnitBoxMatrix i k).2

/-- Injectivity across column `k`: at most one vertex `i : V₁` can be matched to `k : V₂`. -/
theorem eq_of_col {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y)
    {i₁ i₂ : V₁} {k : V₂} (h₁ : Y i₁ k = 1) (h₂ : Y i₂ k = 1) : i₁ = i₂ := by
  classical
  by_contra hne
  have hle : Y i₁ k + Y i₂ k ≤ UnitCommitment.colSum Y k := by
    rw [UnitCommitment.colSum_apply]
    calc
      Y i₁ k + Y i₂ k = ∑ i ∈ ({i₁, i₂} : Finset V₁), Y i k :=
        (Finset.sum_pair (f := fun i ↦ Y i k) hne).symm
      _ ≤ ∑ i : V₁, Y i k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hY.nonneg i k
  linarith [hY.colSum_le_one k]

/-- Functionality across row `i`: vertex `i : V₁` can be matched to at most one `k : V₂`. -/
theorem eq_of_row {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y)
    {i : V₁} {k₁ k₂ : V₂} (h₁ : Y i k₁ = 1) (h₂ : Y i k₂ = 1) : k₁ = k₂ := by
  classical
  by_contra hne
  have hle : Y i k₁ + Y i k₂ ≤ UnitCommitment.rowSum Y i := by
    rw [UnitCommitment.rowSum_apply]
    calc
      Y i k₁ + Y i k₂ = ∑ k ∈ ({k₁, k₂} : Finset V₂), Y i k :=
        (Finset.sum_pair (f := fun k ↦ Y i k) hne).symm
      _ ≤ ∑ k : V₂, Y i k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hY.nonneg i k
  linarith [hY.rowSum_le_one i]

/-- The total number of matched pairs in a feasible matching matrix is at most `|V₁|`. -/
theorem sum_le_card_left {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) :
    ∑ i : V₁, ∑ k : V₂, Y i k ≤ Fintype.card V₁ := by
  calc
    ∑ i : V₁, ∑ k : V₂, Y i k = ∑ i : V₁, UnitCommitment.rowSum Y i := by
      simp only [UnitCommitment.rowSum_apply]
    _ ≤ ∑ _i : V₁, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hY.rowSum_le_one i
    _ = Fintype.card V₁ := by simp

/-- The total number of matched pairs in a feasible matching matrix is at most `|V₂|`. -/
theorem sum_le_card_right {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) :
    ∑ i : V₁, ∑ k : V₂, Y i k ≤ Fintype.card V₂ := by
  calc
    ∑ i : V₁, ∑ k : V₂, Y i k = ∑ k : V₂, ∑ i : V₁, Y i k := Finset.sum_comm
    _ = ∑ k : V₂, UnitCommitment.colSum Y k := by simp only [UnitCommitment.colSum_apply]
    _ ≤ ∑ _k : V₂, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hY.colSum_le_one k
    _ = Fintype.card V₂ := by simp

end IsMatchingFeasible

/-- The all-zero matrix (empty partial matching) is feasible on any finite vertex sets. -/
theorem zero_isMatchingFeasible [Fintype V₁] [Fintype V₂] :
    IsMatchingFeasible (0 : Matrix V₁ V₂ ℝ) := by
  rw [isMatchingFeasible_iff]
  exact ⟨UnitCommitment.IsBinaryMatrix.zero, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- The set of feasible matching matrices on finite vertex types `V₁` and `V₂` is finite. -/
theorem finite_isMatchingFeasible [Fintype V₁] [Fintype V₂] :
    {Y : Matrix V₁ V₂ ℝ | IsMatchingFeasible Y}.Finite :=
  UnitCommitment.finite_isBinaryMatrix.subset fun _ hY ↦ hY.isBinaryMatrix

end MatchingFeasible

/-! ### Correspondence with partial equivalences `PEquiv` -/

section PEquivBridge

variable {V₁ V₂ : Type*}

/-- Binary assignment matrix associated to a partial equivalence `f : V₁ ≃. V₂`, placing `1` at
`(i, k)` whenever `f i = some k` and `0` otherwise. -/
@[expose] noncomputable def pequivToMatchingMatrix (f : V₁ ≃. V₂) : Matrix V₁ V₂ ℝ :=
  Matrix.of fun i k ↦ by classical exact if f i = some k then 1 else 0

/-- Definitional unfolding of `pequivToMatchingMatrix`. -/
lemma pequivToMatchingMatrix_def (f : V₁ ≃. V₂) :
    pequivToMatchingMatrix f =
      Matrix.of fun i k ↦ by classical exact if f i = some k then 1 else 0 := rfl

/-- Entrywise evaluation of `pequivToMatchingMatrix f`. -/
@[simp]
theorem pequivToMatchingMatrix_apply (f : V₁ ≃. V₂) (i : V₁) (k : V₂) :
    pequivToMatchingMatrix f i k = by classical exact if f i = some k then 1 else 0 := rfl

/-- The empty partial equivalence `⊥` corresponds to the zero matrix. -/
@[simp]
theorem pequivToMatchingMatrix_bot :
    pequivToMatchingMatrix (⊥ : V₁ ≃. V₂) = 0 := by
  ext i k
  simp

/-- The assignment matrix induced by a partial equivalence `f : V₁ ≃. V₂` is matching feasible. -/
theorem pequivToMatchingMatrix_isMatchingFeasible [Fintype V₁] [Fintype V₂]
    (f : V₁ ≃. V₂) : IsMatchingFeasible (pequivToMatchingMatrix f) := by
  rw [isMatchingFeasible_iff]
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · simp only [pequivToMatchingMatrix_apply]
    split_ifs <;> simp
  · rw [UnitCommitment.colSum_apply]
    rcases hk : f.symm k with _ | i₀
    · refine (Finset.sum_nonpos fun i _ ↦ ?_).trans zero_le_one
      have hne : f i ≠ some k := fun hik ↦ by
        have hsym := (f.eq_some_iff).mpr hik
        rw [hk] at hsym
        cases hsym
      simp [hne]
    · have hi₀ : f i₀ = some k := (f.eq_some_iff).mp hk
      calc
        ∑ i : V₁, pequivToMatchingMatrix f i k = pequivToMatchingMatrix f i₀ k := by
          refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
          have hnot : f i ≠ some k := fun hik ↦ hne (f.inj hik hi₀)
          simp [hnot]
        _ = 1 := by simp [hi₀]
        _ ≤ 1 := le_rfl
  · rw [UnitCommitment.rowSum_apply]
    rcases hi : f i with _ | k₀
    · refine (Finset.sum_nonpos fun k _ ↦ ?_).trans zero_le_one
      simp [hi]
    · calc
        ∑ k : V₂, pequivToMatchingMatrix f i k = pequivToMatchingMatrix f i k₀ := by
          refine Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ k₀)))
          simp [hi, Ne.symm hne]
        _ = 1 := by simp [hi]
        _ ≤ 1 := le_rfl

end PEquivBridge

/-- Explicit bijection between feasible matching matrices on finite vertex types `V₁`, `V₂` and
partial equivalences `V₁ ≃. V₂`. -/
@[expose] noncomputable def matchingEquivPEquiv (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    {Y : Matrix V₁ V₂ ℝ // IsMatchingFeasible Y} ≃ (V₁ ≃. V₂) where
  toFun Y :=
    { toFun := fun i ↦ by
        classical exact if h : ∃ k : V₂, Y.1 i k = 1 then some h.choose else none
      invFun := fun k ↦ by
        classical exact if h : ∃ i : V₁, Y.1 i k = 1 then some h.choose else none
      inv := fun i k ↦ by
        classical
        have hrow : (if h : ∃ k' : V₂, Y.1 i k' = 1 then some h.choose else none) = some k ↔
            Y.1 i k = 1 := by
          split_ifs with h
          · exact ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec,
              fun hik ↦ congrArg some (Y.2.eq_of_row h.choose_spec hik)⟩
          · exact ⟨False.elim, fun hik ↦ h ⟨k, hik⟩⟩
        have hcol : (if h : ∃ i' : V₁, Y.1 i' k = 1 then some h.choose else none) = some i ↔
            Y.1 i k = 1 := by
          split_ifs with h
          · exact ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec,
              fun hik ↦ congrArg some (Y.2.eq_of_col h.choose_spec hik)⟩
          · exact ⟨False.elim, fun hik ↦ h ⟨i, hik⟩⟩
        exact hcol.trans hrow.symm }
  invFun f := ⟨pequivToMatchingMatrix f, pequivToMatchingMatrix_isMatchingFeasible f⟩
  left_inv Y := by
    classical
    apply Subtype.ext
    ext i k
    have hrow : (if h : ∃ k' : V₂, Y.1 i k' = 1 then some h.choose else none) = some k ↔
        Y.1 i k = 1 := by
      split_ifs with h
      · exact ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec,
          fun hik ↦ congrArg some (Y.2.eq_of_row h.choose_spec hik)⟩
      · exact ⟨False.elim, fun hik ↦ h ⟨k, hik⟩⟩
    rcases Y.2.isBinaryMatrix i k with h0 | h1
    · have hne :
          (by classical exact if h : ∃ k' : V₂, Y.1 i k' = 1 then some h.choose else none) ≠
            some k := by
        intro heq; rw [hrow, h0] at heq; exact zero_ne_one heq
      change pequivToMatchingMatrix _ i k = Y.1 i k
      simp [pequivToMatchingMatrix_apply, h0, hne]
    · have heq := hrow.mpr h1
      change pequivToMatchingMatrix _ i k = Y.1 i k
      simp [pequivToMatchingMatrix_apply, h1, heq]
  right_inv f := by
    classical
    refine PEquiv.ext fun i ↦ Option.ext fun k ↦ ?_
    change
      (by classical
        exact if h : ∃ k' : V₂, pequivToMatchingMatrix f i k' = 1 then some h.choose else none) =
        some k ↔ f i = some k
    have hrow : (if h : ∃ k' : V₂, pequivToMatchingMatrix f i k' = 1
        then some h.choose else none) = some k ↔ pequivToMatchingMatrix f i k = 1 := by
      split_ifs with h
      · exact ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec,
          fun hik ↦ congrArg some
            ((pequivToMatchingMatrix_isMatchingFeasible f).eq_of_row h.choose_spec hik)⟩
      · exact ⟨False.elim, fun hik ↦ h ⟨k, hik⟩⟩
    rw [hrow]
    simp [pequivToMatchingMatrix_apply]

section PEquivBridgeLemmas

variable {V₁ V₂ : Type*}

/-- Membership characterization of the partial equivalence induced by a feasible matching
matrix `Y`. -/
theorem matchingEquivPEquiv_apply_mem_iff [Fintype V₁] [Fintype V₂]
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingFeasible Y}) (i : V₁) (k : V₂) :
    k ∈ matchingEquivPEquiv V₁ V₂ Y i ↔ Y.1 i k = 1 := by
  classical
  change (if h : ∃ k' : V₂, Y.1 i k' = 1 then some h.choose else none) = some k ↔ Y.1 i k = 1
  split_ifs with h
  · exact ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec,
      fun hik ↦ congrArg some (Y.2.eq_of_row h.choose_spec hik)⟩
  · exact ⟨False.elim, fun hik ↦ h ⟨k, hik⟩⟩

/-- `Option.some` evaluation characterization of `matchingEquivPEquiv`. -/
@[simp]
theorem matchingEquivPEquiv_apply_eq_some_iff [Fintype V₁] [Fintype V₂]
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingFeasible Y}) (i : V₁) (k : V₂) :
    matchingEquivPEquiv V₁ V₂ Y i = some k ↔ Y.1 i k = 1 :=
  matchingEquivPEquiv_apply_mem_iff Y i k

/-- Evaluation of `(matchingEquivPEquiv V₁ V₂).symm` on a partial equivalence `f`. -/
@[simp]
theorem matchingEquivPEquiv_symm_apply [Fintype V₁] [Fintype V₂] (f : V₁ ≃. V₂) :
    ((matchingEquivPEquiv V₁ V₂).symm f : Matrix V₁ V₂ ℝ) = pequivToMatchingMatrix f := rfl

/-- Binary permutation/matching matrix associated to a total vertex bijection `e : V₁ ≃ V₂`. -/
@[expose] noncomputable def equivToMatchingMatrix (e : V₁ ≃ V₂) : Matrix V₁ V₂ ℝ :=
  pequivToMatchingMatrix e.toPEquiv

/-- Definitional unfolding of `equivToMatchingMatrix`. -/
lemma equivToMatchingMatrix_def (e : V₁ ≃ V₂) :
    equivToMatchingMatrix e = pequivToMatchingMatrix e.toPEquiv := rfl

/-- Entrywise evaluation of `equivToMatchingMatrix e`. -/
@[simp]
theorem equivToMatchingMatrix_apply (e : V₁ ≃ V₂) (i : V₁) (k : V₂) :
    equivToMatchingMatrix e i k = by classical exact if e i = k then 1 else 0 := by
  classical
  by_cases h : e i = k <;> simp [equivToMatchingMatrix_def, h]

/-- Every permutation matrix induced by a bijection `e : V₁ ≃ V₂` is matching feasible. -/
theorem equivToMatchingMatrix_isMatchingFeasible [Fintype V₁] [Fintype V₂] (e : V₁ ≃ V₂) :
    IsMatchingFeasible (equivToMatchingMatrix e) :=
  pequivToMatchingMatrix_isMatchingFeasible e.toPEquiv

end PEquivBridgeLemmas

/-! ### Matching objective and affinity matrix -/

section MatchingScoreAndAffinity

variable {V₁ V₂ L_V L_E : Type*}

/-- Quadratic graph-matching score `S(G₁, G₂, Y)` combining first-order vertex similarities
`s.vertexSim i k * Y i k` and second-order directed-arc similarities
`s.edgeSim e₁ e₂ * Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2`. -/
@[expose] noncomputable def matchingScore [Fintype V₁] [Fintype V₂]
    {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}
    (s : GraphSimilarity G₁ G₂) (Y : Matrix V₁ V₂ ℝ) : ℝ :=
  (∑ i : V₁, ∑ k : V₂, s.vertexSim i k * Y i k) +
    ∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
      s.edgeSim e₁ e₂ * Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2

/-- Definitional unfolding of `matchingScore`. -/
lemma matchingScore_def [Fintype V₁] [Fintype V₂]
    {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}
    (s : GraphSimilarity G₁ G₂) (Y : Matrix V₁ V₂ ℝ) :
    matchingScore s Y =
      (∑ i : V₁, ∑ k : V₂, s.vertexSim i k * Y i k) +
        ∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
          s.edgeSim e₁ e₂ * Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2 := rfl

/-- The matching score of the zero matrix vanishes. -/
@[simp]
theorem matchingScore_zero [Fintype V₁] [Fintype V₂]
    {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}
    (s : GraphSimilarity G₁ G₂) :
    matchingScore s 0 = 0 := by
  rw [matchingScore_def s]
  simp

/-- Affinity matrix `K` of dimension `(|V₁| · |V₂|) × (|V₁| · |V₂|)` encoding vertex similarities
on the diagonal (`p = q`) and directed-arc similarities on compatible arc pairs `(p.1, q.1)` and
`(p.2, q.2)` (adding both terms if self-loops are present). -/
@[expose] noncomputable def affinityMatrix (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (s : GraphSimilarity G₁ G₂) :
    Matrix (V₁ × V₂) (V₁ × V₂) ℝ :=
  Matrix.of fun p q ↦ by
    classical
    exact (if p = q then s.vertexSim p.1 p.2 else 0) +
      (if h : G₁.digraph.Adj p.1 q.1 ∧ G₂.digraph.Adj p.2 q.2
       then s.edgeSim ⟨(p.1, q.1), h.1⟩ ⟨(p.2, q.2), h.2⟩ else 0)

/-- Definitional unfolding of `affinityMatrix`. -/
lemma affinityMatrix_def (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (s : GraphSimilarity G₁ G₂) :
    affinityMatrix G₁ G₂ s = Matrix.of fun p q ↦ by
      classical
      exact (if p = q then s.vertexSim p.1 p.2 else 0) +
        (if h : G₁.digraph.Adj p.1 q.1 ∧ G₂.digraph.Adj p.2 q.2
         then s.edgeSim ⟨(p.1, q.1), h.1⟩ ⟨(p.2, q.2), h.2⟩ else 0) := rfl

/-- Entrywise evaluation of `affinityMatrix G₁ G₂ s`. -/
@[simp]
theorem affinityMatrix_apply (G₁ : AttributedGraph V₁ L_V L_E)
    (G₂ : AttributedGraph V₂ L_V L_E) (s : GraphSimilarity G₁ G₂) (p q : V₁ × V₂) :
    affinityMatrix G₁ G₂ s p q = by
      classical
      exact (if p = q then s.vertexSim p.1 p.2 else 0) +
        (if h : G₁.digraph.Adj p.1 q.1 ∧ G₂.digraph.Adj p.2 q.2
         then s.edgeSim ⟨(p.1, q.1), h.1⟩ ⟨(p.2, q.2), h.2⟩ else 0) := rfl

/-- On any binary matrix `Y`, the quadratic form `y ⬝ᵥ (affinityMatrix G₁ G₂ s).mulVec y` of the
vectorized matrix `y p = Y p.1 p.2` equals `matchingScore s Y`. -/
theorem dotProduct_mulVec_affinityMatrix_eq [Fintype V₁] [Fintype V₂]
    {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}
    (s : GraphSimilarity G₁ G₂) {Y : Matrix V₁ V₂ ℝ}
    (hY : UnitCommitment.IsBinaryMatrix Y) :
    (fun p : V₁ × V₂ ↦ Y p.1 p.2) ⬝ᵥ
        (affinityMatrix G₁ G₂ s).mulVec (fun p : V₁ × V₂ ↦ Y p.1 p.2) =
      matchingScore s Y := by
  classical
  let y : V₁ × V₂ → ℝ := fun p ↦ Y p.1 p.2
  have hy_sq : ∀ p : V₁ × V₂, y p * y p = y p := fun p ↦ by
    rcases hY p.1 p.2 with h0 | h1
    · simp [y, h0]
    · simp [y, h1]
  have hsplit :
      y ⬝ᵥ (affinityMatrix G₁ G₂ s).mulVec y =
        (∑ p : V₁ × V₂, ∑ q : V₁ × V₂,
          y p * (if p = q then s.vertexSim p.1 p.2 else 0) * y q) +
        (∑ p : V₁ × V₂, ∑ q : V₁ × V₂,
          y p * (if h : G₁.digraph.Adj p.1 q.1 ∧ G₂.digraph.Adj p.2 q.2
                 then s.edgeSim ⟨(p.1, q.1), h.1⟩ ⟨(p.2, q.2), h.2⟩ else 0) * y q) := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, affinityMatrix_apply,
      Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc]
  have hdiag :
      (∑ p : V₁ × V₂, ∑ q : V₁ × V₂,
        y p * (if p = q then s.vertexSim p.1 p.2 else 0) * y q) =
      ∑ i : V₁, ∑ k : V₂, s.vertexSim i k * Y i k := by
    calc
      (∑ p : V₁ × V₂, ∑ q : V₁ × V₂,
          y p * (if p = q then s.vertexSim p.1 p.2 else 0) * y q)
        = ∑ p : V₁ × V₂, y p * s.vertexSim p.1 p.2 * y p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hqp
            simp [Ne.symm hqp]
          · intro hp; exact False.elim (hp (Finset.mem_univ p))
      _ = ∑ p : V₁ × V₂, s.vertexSim p.1 p.2 * (y p * y p) := by
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = ∑ p : V₁ × V₂, s.vertexSim p.1 p.2 * y p := by
          refine Finset.sum_congr rfl fun p _ ↦ by rw [hy_sq p]
      _ = ∑ i : V₁, ∑ k : V₂, s.vertexSim i k * Y i k := by
          exact Fintype.sum_prod_type fun p : V₁ × V₂ ↦ s.vertexSim p.1 p.2 * y p
  have hedge :
      (∑ p : V₁ × V₂, ∑ q : V₁ × V₂,
        y p * (if h : G₁.digraph.Adj p.1 q.1 ∧ G₂.digraph.Adj p.2 q.2
               then s.edgeSim ⟨(p.1, q.1), h.1⟩ ⟨(p.2, q.2), h.2⟩ else 0) * y q) =
      ∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
        s.edgeSim e₁ e₂ * Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2 := by
    let term : (V₁ × V₂) × (V₁ × V₂) → ℝ := fun r ↦
      if h : G₁.digraph.Adj r.1.1 r.2.1 ∧ G₂.digraph.Adj r.1.2 r.2.2
      then s.edgeSim ⟨(r.1.1, r.2.1), h.1⟩ ⟨(r.1.2, r.2.2), h.2⟩ *
        Y r.1.1 r.1.2 * Y r.2.1 r.2.2
      else 0
    let S : Finset ((V₁ × V₂) × (V₁ × V₂)) :=
      Finset.univ.filter fun r ↦ G₁.digraph.Adj r.1.1 r.2.1 ∧ G₂.digraph.Adj r.1.2 r.2.2
    have hsum_term :
        (∑ p : V₁ × V₂, ∑ q : V₁ × V₂,
          y p * (if h : G₁.digraph.Adj p.1 q.1 ∧ G₂.digraph.Adj p.2 q.2
                 then s.edgeSim ⟨(p.1, q.1), h.1⟩ ⟨(p.2, q.2), h.2⟩ else 0) * y q) =
        ∑ r : (V₁ × V₂) × (V₁ × V₂), term r := by
      rw [Fintype.sum_prod_type (f := term)]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [term, y]
      split_ifs <;> ring
    rw [hsum_term]
    have hfilt : ∑ r : (V₁ × V₂) × (V₁ × V₂), term r = ∑ r ∈ S, term r := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      have hnot : ¬ (G₁.digraph.Adj r.1.1 r.2.1 ∧ G₂.digraph.Adj r.1.2 r.2.2) := by
        simpa [S] using hr
      simp [term, hnot]
    rw [hfilt]
    have hbij :
        ∑ r ∈ S, term r =
          ∑ x ∈ G₁.arcFinset ×ˢ G₂.arcFinset,
            s.edgeSim x.1 x.2 * Y x.1.1.1 x.2.1.1 * Y x.1.1.2 x.2.1.2 := by
      refine Finset.sum_bij
        (fun r hr ↦
          (⟨(r.1.1, r.2.1), Digraph.mem_arcSet_iff.mpr (Finset.mem_filter.mp hr).2.1⟩,
           ⟨(r.1.2, r.2.2), Digraph.mem_arcSet_iff.mpr (Finset.mem_filter.mp hr).2.2⟩))
        (fun r hr ↦ Finset.mem_product.mpr ⟨mem_arcFinset _ _, mem_arcFinset _ _⟩)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          have h11 : r₁.1.1 = r₂.1.1 := congrArg (fun x ↦ x.1.1.1) h
          have h21 : r₁.2.1 = r₂.2.1 := congrArg (fun x ↦ x.1.1.2) h
          have h12 : r₁.1.2 = r₂.1.2 := congrArg (fun x ↦ x.2.1.1) h
          have h22 : r₁.2.2 = r₂.2.2 := congrArg (fun x ↦ x.2.1.2) h
          exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22))
        (fun x hx ↦ by
          refine ⟨((x.1.1.1, x.2.1.1), (x.1.1.2, x.2.1.2)), ?_, ?_⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _,
               ⟨Digraph.mem_arcSet_iff.mp x.1.2, Digraph.mem_arcSet_iff.mp x.2.2⟩⟩
          · exact Prod.ext (Subtype.ext (Prod.ext rfl rfl)) (Subtype.ext (Prod.ext rfl rfl)))
        (fun r hr ↦ by
          have hcond : G₁.digraph.Adj r.1.1 r.2.1 ∧ G₂.digraph.Adj r.1.2 r.2.2 :=
            (Finset.mem_filter.mp hr).2
          simp [term, hcond])
    rw [hbij, Finset.sum_product'
      (f := fun e₁ e₂ ↦ s.edgeSim e₁ e₂ * Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2)]
  rw [matchingScore_def, hsplit, hdiag, hedge]

end MatchingScoreAndAffinity

/-! ### Graph Matching Model (GMM) optimization -/

section MatchingOptimization

variable {V₁ V₂ L_V L_E : Type*} [Fintype V₁] [Fintype V₂]
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Predicate stating that `YStar` is an optimal solution to the Graph Matching Model (GMM)
for similarity `s`: it is matching feasible and maximizes `matchingScore s` among all feasible
matching matrices. -/
@[expose] def IsMatchingOptimal (s : GraphSimilarity G₁ G₂) (YStar : Matrix V₁ V₂ ℝ) : Prop :=
  IsMatchingFeasible YStar ∧ ∀ Y, IsMatchingFeasible Y → matchingScore s Y ≤ matchingScore s YStar

/-- Definitional unfolding of `IsMatchingOptimal`. -/
lemma isMatchingOptimal_def (s : GraphSimilarity G₁ G₂) (YStar : Matrix V₁ V₂ ℝ) :
    IsMatchingOptimal s YStar =
      (IsMatchingFeasible YStar ∧
        ∀ Y, IsMatchingFeasible Y → matchingScore s Y ≤ matchingScore s YStar) := rfl

/-- Equivalence characterization of `IsMatchingOptimal`. -/
@[grind =]
theorem isMatchingOptimal_iff (s : GraphSimilarity G₁ G₂) (YStar : Matrix V₁ V₂ ℝ) :
    IsMatchingOptimal s YStar ↔
      IsMatchingFeasible YStar ∧
        ∀ Y, IsMatchingFeasible Y → matchingScore s Y ≤ matchingScore s YStar := by
  rw [isMatchingOptimal_def s YStar]

/-- Maximum achievable matching score over all feasible partial-assignment matrices on finite
graphs `G₁` and `G₂`. -/
@[expose] noncomputable def maxMatchingScore (s : GraphSimilarity G₁ G₂) : ℝ :=
  sSup (matchingScore s '' {Y | IsMatchingFeasible Y})

/-- Definitional unfolding of `maxMatchingScore`. -/
lemma maxMatchingScore_def (s : GraphSimilarity G₁ G₂) :
    maxMatchingScore s = sSup (matchingScore s '' {Y | IsMatchingFeasible Y}) := rfl

/-- The set of achievable matching scores over feasible matching matrices is nonempty (witnessed by
the zero matrix). -/
theorem matchingScore_image_nonempty (s : GraphSimilarity G₁ G₂) :
    (matchingScore s '' {Y | IsMatchingFeasible Y}).Nonempty :=
  ⟨matchingScore s 0, 0, zero_isMatchingFeasible, rfl⟩

/-- The set of achievable matching scores over feasible matching matrices on finite graphs is
bounded above. -/
theorem matchingScore_image_bddAbove (s : GraphSimilarity G₁ G₂) :
    BddAbove (matchingScore s '' {Y | IsMatchingFeasible Y}) :=
  (finite_isMatchingFeasible.image (matchingScore s)).bddAbove

/-- Every finite graph-matching instance admits an optimal feasible partial-assignment matrix. -/
theorem exists_isMatchingOptimal (s : GraphSimilarity G₁ G₂) :
    ∃ YStar, IsMatchingOptimal s YStar := by
  obtain ⟨YStar, hfeas, hmax⟩ := UnitCommitment.exists_max_of_finite_binary
    (fun _ hY ↦ hY.isBinaryMatrix) ⟨0, zero_isMatchingFeasible⟩ (matchingScore s)
  exact ⟨YStar, (isMatchingOptimal_iff s YStar).mpr ⟨hfeas, hmax⟩⟩

/-- The matching score of any feasible matching matrix is at most `maxMatchingScore s`. -/
theorem matchingScore_le_maxMatchingScore (s : GraphSimilarity G₁ G₂)
    {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) :
    matchingScore s Y ≤ maxMatchingScore s := by
  rw [maxMatchingScore_def]
  exact le_csSup (matchingScore_image_bddAbove s) ⟨Y, hY, rfl⟩

/-- Any real lower bound on the matching score of some feasible matrix is at most
`maxMatchingScore s`. -/
theorem le_maxMatchingScore (s : GraphSimilarity G₁ G₂)
    {r : ℝ} {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) (hr : r ≤ matchingScore s Y) :
    r ≤ maxMatchingScore s :=
  hr.trans (matchingScore_le_maxMatchingScore s hY)

/-- Any upper bound on all feasible matching scores bounds `maxMatchingScore s` from above. -/
theorem maxMatchingScore_le (s : GraphSimilarity G₁ G₂) {r : ℝ}
    (hr : ∀ Y, IsMatchingFeasible Y → matchingScore s Y ≤ r) :
    maxMatchingScore s ≤ r := by
  rw [maxMatchingScore_def]
  refine csSup_le (matchingScore_image_nonempty s) ?_
  rintro _ ⟨Y, hY, rfl⟩
  exact hr Y hY

/-- `maxMatchingScore s` is always nonnegative (achieved at least by the empty matching `0`). -/
theorem zero_le_maxMatchingScore (s : GraphSimilarity G₁ G₂) :
    0 ≤ maxMatchingScore s := by
  simpa using matchingScore_le_maxMatchingScore s zero_isMatchingFeasible

/-- A feasible matrix `YStar` is optimal if and only if its score equals `maxMatchingScore s`. -/
theorem isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore
    (s : GraphSimilarity G₁ G₂) (YStar : Matrix V₁ V₂ ℝ) :
    IsMatchingOptimal s YStar ↔
      IsMatchingFeasible YStar ∧ matchingScore s YStar = maxMatchingScore s := by
  rw [isMatchingOptimal_iff]
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, le_antisymm ?_ ?_⟩, fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun Y hY ↦ ?_⟩⟩
  · exact matchingScore_le_maxMatchingScore s hfeas
  · exact maxMatchingScore_le s hmax
  · rw [heq]
    exact matchingScore_le_maxMatchingScore s hY

/-- There exists a feasible matching matrix attaining `maxMatchingScore s`. -/
theorem exists_matchingScore_eq_maxMatchingScore (s : GraphSimilarity G₁ G₂) :
    ∃ YStar, IsMatchingFeasible YStar ∧ matchingScore s YStar = maxMatchingScore s := by
  obtain ⟨YStar, hopt⟩ := exists_isMatchingOptimal s
  exact ⟨YStar, (isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore s YStar).mp hopt⟩

end MatchingOptimization

end AttributedGraph

end Papers.arxiv_2104_06186
