module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samvel Kh. Darbinyan, Gregory Z. Gutin, "On
   d-panconnected tournaments with large semidegrees", arXiv:2112.08807 (v1),
   https://arxiv.org/abs/2112.08807, DOI: https://doi.org/10.1016/j.disc.2022.112931. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Panconnectivity
public import PaperLib.Combinatorics.Digraph.TournamentRegularity

/-!
# Definitions, Neighborhoods, Subtournament Regularity, and Path Surgery

This module supplies the internal vocabulary and APIs used across the formalization of
Darbinyan and Gutin's paper *On $d$-panconnected tournaments with large semidegrees*
(`arXiv:2112.08807v1`, `main.tex`) under standard Lean axioms:

1. **Restricted neighborhoods and dominance**: `DominatesSet`, `outNeighborFinset`,
   `inNeighborFinset`, `twoStepOutFinset`, `twoStepInFinset`, their `@[simp]`/`_def`
   specifications, converse reversal duality, and finite degree partition identities inside
   tournaments.
2. **Induced subtournament regularity helpers**: `IsRegularOn`, plus lifting finite-tournament
   semidegree dichotomies and regular semidegree formulas to arbitrary nonempty `Finset V` vertex
   subsets.
3. **Indexed directed paths and block surgery**: characterizing simple `(u, v)`-paths of length
   `r` in `D` and in `D.induce Sᶜ` via injective maps `x : ℕ → V` on `[0, r]`, `pathSlice`,
   `pathBlockLen`, `pathBlockHead`, `pathBlockLast`, and the multi-block surgery builder
   `hasDirectedPathOfLength_induce_compl_of_blocks`.

## Main declarations

- `Papers.arxiv_2112_08807.DominatesSet`, `Papers.arxiv_2112_08807.outNeighborFinset`,
  `Papers.arxiv_2112_08807.inNeighborFinset`, `Papers.arxiv_2112_08807.twoStepOutFinset`,
  `Papers.arxiv_2112_08807.twoStepInFinset`, `Papers.arxiv_2112_08807.IsRegularOn`
- `Papers.arxiv_2112_08807.exists_two_mul_inDegreeIn_ge`,
  `Papers.arxiv_2112_08807.exists_two_mul_outDegreeIn_le`,
  `Papers.arxiv_2112_08807.exists_two_mul_outDegreeIn_ge`,
  `Papers.arxiv_2112_08807.exists_two_mul_inDegreeIn_strict_of_not_regular`,
  `Papers.arxiv_2112_08807.exists_two_mul_outDegreeIn_strict_of_not_regular`,
  `Papers.arxiv_2112_08807.regular_induce_finset_degree`,
  `Papers.arxiv_2112_08807.regular_induce_finset_of_forall_two_mul_lt`
- `Papers.arxiv_2112_08807.hasDirectedPathOfLength_induce_compl_iff`,
  `Papers.arxiv_2112_08807.hasDirectedPathOfLength_iff_indexed`,
  `Papers.arxiv_2112_08807.pathSlice`, `Papers.arxiv_2112_08807.pathBlockLen`,
  `Papers.arxiv_2112_08807.pathBlockHead`, `Papers.arxiv_2112_08807.pathBlockLast`,
  `Papers.arxiv_2112_08807.hasDirectedPathOfLength_induce_compl_of_blocks`

## Source correspondence

- `main.tex` (Section 2, Section 3 Preliminaries, L187–233).

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Restricted Neighborhoods, Dominance, and Degree Splitting -/

section NeighborhoodsAndDominance
variable {V : Type*}

/-- `DominatesSet D B C` means every vertex in `B` dominates every vertex in `C` (`B → C`). -/
def DominatesSet (D : Digraph V) (B C : Finset V) : Prop :=
  ∀ b ∈ B, ∀ c ∈ C, D.Adj b c

/-- Definitional unfolding of `DominatesSet`. -/
lemma dominatesSet_def (D : Digraph V) (B C : Finset V) :
    DominatesSet D B C = (∀ b ∈ B, ∀ c ∈ C, D.Adj b c) := by rfl

/-- Characterization of `DominatesSet`. -/
@[grind =] theorem dominatesSet_iff {D : Digraph V} {B C : Finset V} :
    DominatesSet D B C ↔ ∀ b ∈ B, ∀ c ∈ C, D.Adj b c := by rfl

/-- Converse duality reverses set dominance: `DominatesSet D.reverse B C ↔ DominatesSet D C B`. -/
@[simp] theorem dominatesSet_reverse_iff {D : Digraph V} {B C : Finset V} :
    DominatesSet D.reverse B C ↔ DominatesSet D C B := by
  simp only [dominatesSet_iff, reverse_adj]
  exact ⟨fun h c hc b hb ↦ h b hb c hc, fun h b hb c hc ↦ h c hc b hb⟩

/-- Out-neighborhood `N⁺(x, B)` of `x` within `B : Finset V`. -/
noncomputable def outNeighborFinset (D : Digraph V) (x : V) (B : Finset V) : Finset V :=
  @Finset.filter V (D.Adj x) (Classical.decPred _) B

/-- Definitional unfolding of `outNeighborFinset`. -/
lemma outNeighborFinset_def (D : Digraph V) (x : V) (B : Finset V) :
    outNeighborFinset D x B = @Finset.filter V (D.Adj x) (Classical.decPred _) B := by rfl

/-- Membership in `outNeighborFinset D x B`. -/
@[simp, grind =] theorem mem_outNeighborFinset {D : Digraph V} {x y : V} {B : Finset V} :
    y ∈ outNeighborFinset D x B ↔ y ∈ B ∧ D.Adj x y := by
  classical
  rw [outNeighborFinset_def]
  simp only [Finset.mem_filter]

/-- `outNeighborFinset D x B` is a subset of `B`. -/
theorem outNeighborFinset_subset (D : Digraph V) (x : V) (B : Finset V) :
    outNeighborFinset D x B ⊆ B := fun _ h ↦ (mem_outNeighborFinset.mp h).1

/-- In-neighborhood `N⁻(x, B)` of `x` within `B : Finset V`. -/
noncomputable def inNeighborFinset (D : Digraph V) (x : V) (B : Finset V) : Finset V :=
  @Finset.filter V (fun y ↦ D.Adj y x) (Classical.decPred _) B

/-- Definitional unfolding of `inNeighborFinset`. -/
lemma inNeighborFinset_def (D : Digraph V) (x : V) (B : Finset V) :
    inNeighborFinset D x B = @Finset.filter V (fun y ↦ D.Adj y x) (Classical.decPred _) B := by
  rfl

/-- Membership in `inNeighborFinset D x B`. -/
@[simp, grind =] theorem mem_inNeighborFinset {D : Digraph V} {x y : V} {B : Finset V} :
    y ∈ inNeighborFinset D x B ↔ y ∈ B ∧ D.Adj y x := by
  classical
  rw [inNeighborFinset_def]
  simp only [Finset.mem_filter]

/-- `inNeighborFinset D x B` is a subset of `B`. -/
theorem inNeighborFinset_subset (D : Digraph V) (x : V) (B : Finset V) :
    inNeighborFinset D x B ⊆ B := fun _ h ↦ (mem_inNeighborFinset.mp h).1

/-- Converse duality swaps `outNeighborFinset` and `inNeighborFinset`. -/
@[simp] theorem outNeighborFinset_reverse (D : Digraph V) (x : V) (B : Finset V) :
    outNeighborFinset D.reverse x B = inNeighborFinset D x B := by
  ext y; simp

/-- Converse duality swaps `inNeighborFinset` and `outNeighborFinset`. -/
@[simp] theorem inNeighborFinset_reverse (D : Digraph V) (x : V) (B : Finset V) :
    inNeighborFinset D.reverse x B = outNeighborFinset D x B := by
  ext y; simp

/-- Two-step out-neighborhood `N⁺²(x, B)` of vertices `z ∈ B \ ({x} ∪ N⁺(x, B))` dominated by
some `y ∈ N⁺(x, B)`. -/
noncomputable def twoStepOutFinset (D : Digraph V) (x : V) (B : Finset V) : Finset V :=
  @Finset.filter V (fun z ↦ z ≠ x ∧ ¬ D.Adj x z ∧ ∃ y ∈ B, D.Adj x y ∧ D.Adj y z)
    (Classical.decPred _) B

/-- Definitional unfolding of `twoStepOutFinset`. -/
lemma twoStepOutFinset_def (D : Digraph V) (x : V) (B : Finset V) :
    twoStepOutFinset D x B =
      @Finset.filter V (fun z ↦ z ≠ x ∧ ¬ D.Adj x z ∧ ∃ y ∈ B, D.Adj x y ∧ D.Adj y z)
        (Classical.decPred _) B := by rfl

/-- Membership in `twoStepOutFinset D x B`. -/
@[simp, grind =] theorem mem_twoStepOutFinset {D : Digraph V} {x z : V} {B : Finset V} :
    z ∈ twoStepOutFinset D x B ↔
      z ∈ B ∧ z ≠ x ∧ ¬ D.Adj x z ∧ ∃ y ∈ B, D.Adj x y ∧ D.Adj y z := by
  classical
  rw [twoStepOutFinset_def]
  simp only [Finset.mem_filter]

/-- `twoStepOutFinset D x B` is a subset of `B`. -/
theorem twoStepOutFinset_subset (D : Digraph V) (x : V) (B : Finset V) :
    twoStepOutFinset D x B ⊆ B := fun _ h ↦ (mem_twoStepOutFinset.mp h).1

/-- Two-step in-neighborhood `N⁻²(x, B)` of vertices `z ∈ B \ ({x} ∪ N⁻(x, B))` dominating some
`y ∈ N⁻(x, B)`. -/
noncomputable def twoStepInFinset (D : Digraph V) (x : V) (B : Finset V) : Finset V :=
  @Finset.filter V (fun z ↦ z ≠ x ∧ ¬ D.Adj z x ∧ ∃ y ∈ B, D.Adj y x ∧ D.Adj z y)
    (Classical.decPred _) B

/-- Definitional unfolding of `twoStepInFinset`. -/
lemma twoStepInFinset_def (D : Digraph V) (x : V) (B : Finset V) :
    twoStepInFinset D x B =
      @Finset.filter V (fun z ↦ z ≠ x ∧ ¬ D.Adj z x ∧ ∃ y ∈ B, D.Adj y x ∧ D.Adj z y)
        (Classical.decPred _) B := by rfl

/-- Membership in `twoStepInFinset D x B`. -/
@[simp, grind =] theorem mem_twoStepInFinset {D : Digraph V} {x z : V} {B : Finset V} :
    z ∈ twoStepInFinset D x B ↔
      z ∈ B ∧ z ≠ x ∧ ¬ D.Adj z x ∧ ∃ y ∈ B, D.Adj y x ∧ D.Adj z y := by
  classical
  rw [twoStepInFinset_def]
  simp only [Finset.mem_filter]

/-- `twoStepInFinset D x B` is a subset of `B`. -/
theorem twoStepInFinset_subset (D : Digraph V) (x : V) (B : Finset V) :
    twoStepInFinset D x B ⊆ B := fun _ h ↦ (mem_twoStepInFinset.mp h).1

/-- Converse duality swaps `twoStepOutFinset` and `twoStepInFinset`. -/
@[simp] theorem twoStepOutFinset_reverse (D : Digraph V) (x : V) (B : Finset V) :
    twoStepOutFinset D.reverse x B = twoStepInFinset D x B := by
  ext z; simp [reverse_adj]

/-- Converse duality swaps `twoStepInFinset` and `twoStepOutFinset`. -/
@[simp] theorem twoStepInFinset_reverse (D : Digraph V) (x : V) (B : Finset V) :
    twoStepInFinset D.reverse x B = twoStepOutFinset D x B := by
  ext z; simp [reverse_adj]

/-- `outNeighborFinset D x B` and `twoStepOutFinset D x B` are disjoint. -/
theorem disjoint_outNeighborFinset_twoStepOutFinset (D : Digraph V) (x : V) (B : Finset V) :
    Disjoint (outNeighborFinset D x B) (twoStepOutFinset D x B) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  exact (mem_twoStepOutFinset.mp hz2).2.2.1 (mem_outNeighborFinset.mp hz1).2

/-- `inNeighborFinset D x B` and `twoStepInFinset D x B` are disjoint. -/
theorem disjoint_inNeighborFinset_twoStepInFinset (D : Digraph V) (x : V) (B : Finset V) :
    Disjoint (inNeighborFinset D x B) (twoStepInFinset D x B) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  exact (mem_twoStepInFinset.mp hz2).2.2.1 (mem_inNeighborFinset.mp hz1).2

/-- Relative outdegree of `x` into `univ` equals `D.outDegree x`. -/
theorem card_outNeighborFinset_univ [Fintype V] (D : Digraph V) (x : V) :
    #(outNeighborFinset D x Finset.univ) = D.outDegree x := by
  classical
  rw [outDegree_eq_card_filter]
  exact congrArg Finset.card (by ext y; simp)

/-- Relative indegree of `x` from `univ` equals `D.inDegree x`. -/
theorem card_inNeighborFinset_univ [Fintype V] (D : Digraph V) (x : V) :
    #(inNeighborFinset D x Finset.univ) = D.inDegree x := by
  classical
  rw [inDegree_eq_card_filter]
  exact congrArg Finset.card (by ext y; simp)

/-- Monotonicity of `outNeighborFinset` under subset inclusion. -/
theorem outNeighborFinset_subset_outNeighborFinset {D : Digraph V} {x : V} {B C : Finset V}
    (hBC : B ⊆ C) : outNeighborFinset D x B ⊆ outNeighborFinset D x C := fun _ hy ↦
  let ⟨hyB, hxy⟩ := mem_outNeighborFinset.mp hy
  mem_outNeighborFinset.mpr ⟨hBC hyB, hxy⟩

/-- Monotonicity of `inNeighborFinset` under subset inclusion. -/
theorem inNeighborFinset_subset_inNeighborFinset {D : Digraph V} {x : V} {B C : Finset V}
    (hBC : B ⊆ C) : inNeighborFinset D x B ⊆ inNeighborFinset D x C := fun _ hy ↦
  let ⟨hyB, hyx⟩ := mem_inNeighborFinset.mp hy
  mem_inNeighborFinset.mpr ⟨hBC hyB, hyx⟩

/-- Relative outdegree additivity over disjoint subsets. -/
theorem card_outNeighborFinset_union {D : Digraph V} [DecidableEq V] {x : V} {B C : Finset V}
    (hdisj : Disjoint B C) :
    #(outNeighborFinset D x (B ∪ C)) =
      #(outNeighborFinset D x B) + #(outNeighborFinset D x C) := by
  classical
  rw [← Finset.card_union_of_disjoint
    (hdisj.mono (outNeighborFinset_subset D x B) (outNeighborFinset_subset D x C))]
  congr 1; ext y
  simp only [mem_outNeighborFinset, mem_union]
  tauto

/-- Relative indegree additivity over disjoint subsets. -/
theorem card_inNeighborFinset_union {D : Digraph V} [DecidableEq V] {x : V} {B C : Finset V}
    (hdisj : Disjoint B C) :
    #(inNeighborFinset D x (B ∪ C)) =
      #(inNeighborFinset D x B) + #(inNeighborFinset D x C) := by
  simpa [outNeighborFinset_reverse] using
    card_outNeighborFinset_union (D := D.reverse) (x := x) hdisj

/-- Disjoint sum of relative outdegrees into `B` and `C` is at most `D.outDegree x`. -/
theorem card_outNeighborFinset_add_le_outDegree [Fintype V] {D : Digraph V}
    {x : V} {B C : Finset V} (hdisj : Disjoint B C) :
    #(outNeighborFinset D x B) + #(outNeighborFinset D x C) ≤ D.outDegree x := by
  classical
  rw [← card_outNeighborFinset_union hdisj, ← card_outNeighborFinset_univ D x]
  exact Finset.card_le_card (outNeighborFinset_subset_outNeighborFinset (Finset.subset_univ _))

/-- Disjoint sum of relative indegrees from `B` and `C` is at most `D.inDegree x`. -/
theorem card_inNeighborFinset_add_le_inDegree [Fintype V] {D : Digraph V}
    {x : V} {B C : Finset V} (hdisj : Disjoint B C) :
    #(inNeighborFinset D x B) + #(inNeighborFinset D x C) ≤ D.inDegree x := by
  simpa [outNeighborFinset_reverse, outDegree_reverse] using
    card_outNeighborFinset_add_le_outDegree (D := D.reverse) hdisj

/-- In a tournament, every `y ∈ B \ {x}` lies in either `N⁺(x, B)` or `N⁻(x, B)`. -/
theorem card_outNeighborFinset_add_card_inNeighborFinset {D : Digraph V}
    [DecidableEq V] (hT : D.IsTournament) (x : V) (B : Finset V) :
    #(outNeighborFinset D x B) + #(inNeighborFinset D x B) = #(B.erase x) := by
  classical
  have hdisj : Disjoint (outNeighborFinset D x B) (inNeighborFinset D x B) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hT.isOriented.not_adj_symm (mem_outNeighborFinset.mp hy1).2
      (mem_inNeighborFinset.mp hy2).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext y
  simp only [mem_union, mem_outNeighborFinset, mem_inNeighborFinset, mem_erase]
  constructor
  · rintro (⟨hyB, hxy⟩ | ⟨hyB, hyx⟩)
    · exact ⟨(hT.isLoopless.ne_of_adj hxy).symm, hyB⟩
    · exact ⟨hT.isLoopless.ne_of_adj hyx, hyB⟩
  · rintro ⟨hne, hyB⟩
    rcases hT.adj_or_adj hne.symm with hxy | hyx
    exacts [.inl ⟨hyB, hxy⟩, .inr ⟨hyB, hyx⟩]

/-- Any `A ⊆ B` such that `x` dominates `A` satisfies `#A ≤ #(outNeighborFinset D x B)`. -/
theorem card_le_outNeighborFinset_of_dominates {D : Digraph V} {x : V} {A B : Finset V}
    (hAB : A ⊆ B) (hdom : ∀ a ∈ A, D.Adj x a) : #A ≤ #(outNeighborFinset D x B) :=
  Finset.card_le_card fun _ ha ↦ mem_outNeighborFinset.mpr ⟨hAB ha, hdom _ ha⟩

/-- Any `A ⊆ B` dominating `x` satisfies `#A ≤ #(inNeighborFinset D x B)`. -/
theorem card_le_inNeighborFinset_of_dominates {D : Digraph V} {x : V} {A B : Finset V}
    (hAB : A ⊆ B) (hdom : ∀ a ∈ A, D.Adj a x) : #A ≤ #(inNeighborFinset D x B) :=
  Finset.card_le_card fun _ ha ↦ mem_inNeighborFinset.mpr ⟨hAB ha, hdom _ ha⟩

/-- Lower bound on outdegree into `V \ S` in a regular tournament of order `2n + 1`. -/
theorem sub_card_le_outNeighborFinset_sdiff [Fintype V] [DecidableEq V]
    {D : Digraph V} (hreg : D.IsRegularTournament) {n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    {S : Finset V} (x : V) :
    n - #S ≤ #(outNeighborFinset D x (Finset.univ \ S)) := by
  classical
  have : Nonempty V := ⟨x⟩
  have hnx : D.outDegree x = n := by
    obtain ⟨n', hc', hd'⟩ := hreg.exists_card_eq_two_mul_add_one
    have hn : n' = n := by omega
    subst hn; exact (hd' x).2
  have hsub : outNeighborFinset D x Finset.univ ⊆
      outNeighborFinset D x (Finset.univ \ S) ∪ S := by
    intro y hy
    simp only [mem_outNeighborFinset, mem_univ, true_and, mem_union, mem_sdiff] at hy ⊢
    by_cases hyS : y ∈ S
    · exact .inr hyS
    · exact .inl ⟨hyS, hy⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [card_outNeighborFinset_univ D x, hnx] at hc
  omega

/-- Lower bound on indegree from `V \ S` in a regular tournament of order `2n + 1`. -/
theorem sub_card_le_inNeighborFinset_sdiff [Fintype V] [DecidableEq V]
    {D : Digraph V} (hreg : D.IsRegularTournament) {n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    {S : Finset V} (x : V) :
    n - #S ≤ #(inNeighborFinset D x (Finset.univ \ S)) := by
  classical
  simpa [outNeighborFinset_reverse] using
    sub_card_le_outNeighborFinset_sdiff (isRegularTournament_reverse_iff.mpr hreg) hcard x

/-- For `u ∈ N⁺(x, B)` with `x ∉ B`, every out-neighbor of `u` in `B` lies either in
`N⁺(u, N⁺(x, B))` or in `N⁺²(x, B)`. -/
theorem card_outNeighborFinset_le_twoStepOut {D : Digraph V}
    {x u : V} {B : Finset V} (hxB : x ∉ B) (hu : u ∈ outNeighborFinset D x B) :
    #(outNeighborFinset D u B) ≤
      #(outNeighborFinset D u (outNeighborFinset D x B)) + #(twoStepOutFinset D x B) := by
  classical
  obtain ⟨huB, hxu⟩ := mem_outNeighborFinset.mp hu
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro z hz
  obtain ⟨hzB, huz⟩ := mem_outNeighborFinset.mp hz
  by_cases hxz : D.Adj x z
  · exact mem_union.mpr (.inl (mem_outNeighborFinset.mpr
      ⟨mem_outNeighborFinset.mpr ⟨hzB, hxz⟩, huz⟩))
  · exact mem_union.mpr (.inr (mem_twoStepOutFinset.mpr
      ⟨hzB, fun hzx ↦ hxB (hzx ▸ hzB), hxz, u, huB, hxu, huz⟩))

/-- Converse-dual bound for `twoStepInFinset`. -/
theorem card_inNeighborFinset_le_twoStepIn {D : Digraph V}
    {x u : V} {B : Finset V} (hxB : x ∉ B) (hu : u ∈ inNeighborFinset D x B) :
    #(inNeighborFinset D u B) ≤
      #(inNeighborFinset D u (inNeighborFinset D x B)) + #(twoStepInFinset D x B) := by
  simpa [outNeighborFinset_reverse, twoStepOutFinset_reverse] using
    card_outNeighborFinset_le_twoStepOut (D := D.reverse) hxB
      (by simpa [outNeighborFinset_reverse] using hu)

end NeighborhoodsAndDominance

/-! ### Section 2: Induced Subtournament Regularity on Finite Subsets -/

section SubtournamentRegularity
variable {V : Type*}

/-- Predicate asserting that the subdigraph of `D` induced on `S : Set V` is a regular
tournament. -/
noncomputable def IsRegularOn [Fintype V] (D : Digraph V) (S : Set V) : Prop :=
  let _ := Classical.decPred (· ∈ S)
  (D.induce S).IsRegularTournament

/-- Definitional unfolding of `IsRegularOn`. -/
lemma isRegularOn_def [Fintype V] (D : Digraph V) (S : Set V) :
    IsRegularOn D S = @IsRegularTournament S
      (@Subtype.fintype V (· ∈ S) (Classical.decPred _) inferInstance) (D.induce S) := by rfl

/-- Characterization of `IsRegularOn` with any `DecidablePred` instance. -/
@[simp, grind =] theorem isRegularOn_iff [Fintype V] {D : Digraph V} {S : Set V}
    [DecidablePred (· ∈ S)] :
    IsRegularOn D S ↔ (D.induce S).IsRegularTournament := by
  classical
  dsimp [IsRegularOn]
  convert Iff.rfl

/-- Arc reversal preserves and reflects `IsRegularOn`. -/
@[simp] theorem isRegularOn_reverse_iff [Fintype V] {D : Digraph V} {S : Set V} :
    IsRegularOn D.reverse S ↔ IsRegularOn D S := by
  classical
  simp only [IsRegularOn, ← reverse_induce]
  exact isRegularTournament_reverse_iff (D := D.induce S)

/-- Digraph isomorphisms transport `IsRegularOn`. -/
theorem iso_isRegularOn_iff {W : Type*} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) : IsRegularOn E (φ '' S) ↔ IsRegularOn D S := by
  classical
  let φS : (D.induce S).Iso (E.induce (φ '' S)) :=
    { toFun := fun u ↦ ⟨φ u.1, Set.mem_image_of_mem φ u.2⟩
      invFun := fun u ↦ ⟨φ.symm u.1, by
        rcases u.2 with ⟨v, hv, hveq⟩
        have h : φ.symm u.1 = v := by rw [← hveq]; exact φ.symm_apply_apply v
        exact h ▸ hv⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun u ↦ Subtype.ext (φ.apply_symm_apply u.1)
      map_rel_iff' := fun {a b} ↦ by simp [φ.map_rel_iff] }
  dsimp only [IsRegularOn]
  convert φS.isRegularTournament_iff

private theorem card_induce_inDegree_eq {D : Digraph V} (U : Finset V) (u : U) :
    (D.induce (U : Set V)).inDegree u = #(inNeighborFinset D u.1 U) := by
  classical
  rw [inDegree_eq_card_filter]
  refine Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ by
      simp only [mem_filter, mem_univ, true_and, induce_adj] at hv
      exact mem_inNeighborFinset.mpr ⟨Finset.mem_coe.mp v.2, hv⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ by
      obtain ⟨hwU, hwu⟩ := mem_inNeighborFinset.mp hw
      exact ⟨⟨w, Finset.mem_coe.mpr hwU⟩,
        by simp only [mem_filter, mem_univ, true_and, induce_adj]; exact hwu, rfl⟩)

private theorem card_induce_outDegree_eq {D : Digraph V} (U : Finset V) (u : U) :
    (D.induce (U : Set V)).outDegree u = #(outNeighborFinset D u.1 U) := by
  classical
  rw [outDegree_eq_card_filter]
  refine Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ by
      simp only [mem_filter, mem_univ, true_and, induce_adj] at hv
      exact mem_outNeighborFinset.mpr ⟨Finset.mem_coe.mp v.2, hv⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ by
      obtain ⟨hwU, huw⟩ := mem_outNeighborFinset.mp hw
      exact ⟨⟨w, Finset.mem_coe.mpr hwU⟩,
        by simp only [mem_filter, mem_univ, true_and, induce_adj]; exact huw, rfl⟩)

private lemma card_coe_finset {U : Finset V} [Fintype (U : Set V)] :
    Fintype.card (U : Set V) = #U := by
  classical
  convert Fintype.card_coe U

/-- In any tournament `D` and nonempty finite subset `U`, some `u ∈ U` satisfies
`#U - 1 ≤ 2 * #(inNeighborFinset D u U)`. -/
theorem exists_two_mul_inDegreeIn_ge {D : Digraph V} (hT : D.IsTournament)
    {U : Finset V} (hU : U.Nonempty) :
    ∃ u ∈ U, #U - 1 ≤ 2 * #(inNeighborFinset D u U) := by
  classical
  rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hU) with h1 | h2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1.symm
    exact ⟨u, Finset.mem_singleton_self u, by simp⟩
  · have hc : Fintype.card (U : Set V) = #U := card_coe_finset
    have hcard2 : 2 ≤ Fintype.card (U : Set V) := by omega
    obtain ⟨_, y, _, _, hy⟩ := (hT.induce (U : Set V)).exists_two_mul_inDegree_le_and_ge hcard2
    rw [hc, card_induce_inDegree_eq] at hy
    exact ⟨y.1, Finset.mem_coe.mp y.2, hy⟩

/-- In any tournament `D` and nonempty finite subset `U`, some `u ∈ U` satisfies
`2 * #(outNeighborFinset D u U) ≤ #U - 1`. -/
theorem exists_two_mul_outDegreeIn_le {D : Digraph V} (hT : D.IsTournament)
    {U : Finset V} (hU : U.Nonempty) :
    ∃ u ∈ U, 2 * #(outNeighborFinset D u U) ≤ #U - 1 := by
  classical
  rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hU) with h1 | h2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1.symm
    have hemp : outNeighborFinset D u {u} = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false, mem_outNeighborFinset, Finset.mem_singleton]
      rintro ⟨rfl, hadj⟩
      exact hT.isLoopless.not_adj_self _ hadj
    exact ⟨u, Finset.mem_singleton_self u, by simp [hemp]⟩
  · have hc : Fintype.card (U : Set V) = #U := card_coe_finset
    have hcard2 : 2 ≤ Fintype.card (U : Set V) := by omega
    obtain ⟨u, _, _, hu, _⟩ := (hT.induce (U : Set V)).exists_two_mul_outDegree_le_and_ge hcard2
    rw [hc, card_induce_outDegree_eq] at hu
    exact ⟨u.1, Finset.mem_coe.mp u.2, hu⟩

/-- In any tournament `D` and nonempty finite subset `U`, some `u ∈ U` satisfies
`#U - 1 ≤ 2 * #(outNeighborFinset D u U)`. -/
theorem exists_two_mul_outDegreeIn_ge {D : Digraph V} (hT : D.IsTournament)
    {U : Finset V} (hU : U.Nonempty) :
    ∃ u ∈ U, #U - 1 ≤ 2 * #(outNeighborFinset D u U) := by
  classical
  rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hU) with h1 | h2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1.symm
    exact ⟨u, Finset.mem_singleton_self u, by simp⟩
  · have hc : Fintype.card (U : Set V) = #U := card_coe_finset
    have hcard2 : 2 ≤ Fintype.card (U : Set V) := by omega
    obtain ⟨_, v, _, _, hv⟩ := (hT.induce (U : Set V)).exists_two_mul_outDegree_le_and_ge hcard2
    rw [hc, card_induce_outDegree_eq] at hv
    exact ⟨v.1, Finset.mem_coe.mp v.2, hv⟩

/-- If `D.induce U` is not regular inside a tournament `D`, some `u ∈ U` satisfies
`#U ≤ 2 * #(inNeighborFinset D u U)`. -/
theorem exists_two_mul_inDegreeIn_strict_of_not_regular {D : Digraph V}
    (hT : D.IsTournament) {U : Finset V} (hnreg : ¬ (D.induce (U : Set V)).IsRegularTournament) :
    ∃ u ∈ U, #U ≤ 2 * #(inNeighborFinset D u U) := by
  classical
  have hc : Fintype.card (U : Set V) = #U := card_coe_finset
  obtain ⟨_, y, _, _, hy⟩ :=
    (hT.induce (U : Set V)).exists_two_mul_inDegree_strict_of_not_regular hnreg
  rw [hc, card_induce_inDegree_eq] at hy
  exact ⟨y.1, Finset.mem_coe.mp y.2, hy⟩

/-- If `D.induce U` is not regular inside a tournament `D`, some `u ∈ U` satisfies
`#U ≤ 2 * #(outNeighborFinset D u U)`. -/
theorem exists_two_mul_outDegreeIn_strict_of_not_regular {D : Digraph V}
    (hT : D.IsTournament) {U : Finset V} (hnreg : ¬ (D.induce (U : Set V)).IsRegularTournament) :
    ∃ u ∈ U, #U ≤ 2 * #(outNeighborFinset D u U) := by
  simpa [inNeighborFinset_reverse] using
    exists_two_mul_inDegreeIn_strict_of_not_regular (isTournament_reverse_iff.mpr hT)
      (by simpa [← reverse_induce, isRegularTournament_reverse_iff] using hnreg)

/-- If `D.induce U` is a regular tournament on a nonempty finite set `U`, then `#U` is odd and
every `u ∈ U` satisfies `2 * d⁺(u, U) = 2 * d⁻(u, U) = #U - 1`. -/
theorem regular_induce_finset_degree {D : Digraph V} {U : Finset V}
    (hU : U.Nonempty) (hreg : (D.induce (U : Set V)).IsRegularTournament) :
    Odd #U ∧ ∀ u ∈ U, 2 * #(inNeighborFinset D u U) = #U - 1 ∧
      2 * #(outNeighborFinset D u U) = #U - 1 := by
  classical
  have : Nonempty (U : Set V) := ⟨⟨hU.choose, Finset.mem_coe.mpr hU.choose_spec⟩⟩
  have hc : Fintype.card (U : Set V) = #U := card_coe_finset
  obtain ⟨m, hm, hdeg⟩ := hreg.exists_card_eq_two_mul_add_one
  rw [hc] at hm
  refine ⟨hm ▸ ⟨m, rfl⟩, fun u hu ↦ ?_⟩
  have hdu := hdeg ⟨u, Finset.mem_coe.mpr hu⟩
  rw [card_induce_inDegree_eq, card_induce_outDegree_eq] at hdu
  dsimp only at hdu
  omega

/-- In a tournament `D`, if every `u ∈ U` satisfies `2 * #(inNeighborFinset D u U) < #U`, then
`D.induce U` is a regular tournament. -/
theorem regular_induce_finset_of_forall_two_mul_lt {D : Digraph V}
    (hT : D.IsTournament) {U : Finset V}
    (hin : ∀ u ∈ U, 2 * #(inNeighborFinset D u U) < #U) :
    (D.induce (U : Set V)).IsRegularTournament := by
  classical
  have hc : Fintype.card (U : Set V) = #U := card_coe_finset
  refine (hT.induce (U : Set V)).isRegularTournament_of_forall_two_mul_inDegree_lt fun u ↦ ?_
  rw [hc, card_induce_inDegree_eq]
  exact hin u.1 (Finset.mem_coe.mp u.2)

end SubtournamentRegularity

/-! ### Section 3: Indexed Directed Paths and Multi-Block Surgery -/

section IndexedPathAndSurgery
variable {V : Type*}

/-- Contiguous slice `[x a, x (a + 1), ..., x b]` of an indexed sequence `x : ℕ → V`. -/
def pathSlice (x : ℕ → V) (a b : ℕ) : List V :=
  (List.range (b + 1 - a)).map fun k ↦ x (a + k)

/-- Definitional unfolding of `pathSlice`. -/
lemma pathSlice_def (x : ℕ → V) (a b : ℕ) :
    pathSlice x a b = (List.range (b + 1 - a)).map fun k ↦ x (a + k) := by rfl

/-- Length of `pathSlice x a b`. -/
@[simp] theorem length_pathSlice (x : ℕ → V) (a b : ℕ) :
    (pathSlice x a b).length = b + 1 - a := by
  simp [pathSlice]

/-- `pathSlice x a b` is nonempty when `a ≤ b`. -/
theorem pathSlice_ne_nil {x : ℕ → V} {a b : ℕ} (hab : a ≤ b) :
    pathSlice x a b ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_pathSlice x a b, List.length_nil] at this
  omega

/-- Membership in `pathSlice x a b`. -/
theorem mem_pathSlice_iff {x : ℕ → V} {a b : ℕ} (hab : a ≤ b) {w : V} :
    w ∈ pathSlice x a b ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ x i = w := by
  simp only [pathSlice, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨a + k, Nat.le_add_right a k, by omega, rfl⟩
  · rintro ⟨i, hai, hib, rfl⟩
    exact ⟨i - a, by omega, by congr 1; omega⟩

/-- First element of `pathSlice x a b` when `a ≤ b`. -/
theorem head?_pathSlice {x : ℕ → V} {a b : ℕ} (hab : a ≤ b) :
    (pathSlice x a b).head? = some (x a) := by
  have hlen : 0 < b + 1 - a := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  simp [pathSlice, hk, List.range_succ_eq_map]

/-- Last element of `pathSlice x a b` when `a ≤ b`. -/
theorem getLast?_pathSlice {x : ℕ → V} {a b : ℕ} (hab : a ≤ b) :
    (pathSlice x a b).getLast? = some (x b) := by
  have hlen : b + 1 - a = (b - a) + 1 := by omega
  rw [pathSlice, hlen, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
  congr 2; omega

private lemma isChain_pathSlice {D : Digraph V} {x : ℕ → V} {r : ℕ}
    (hadj : ∀ i < r, D.Adj (x i) (x (i + 1))) :
    ∀ k a, a + k ≤ r → ((List.range (k + 1)).map fun j ↦ x (a + j)).IsChain D.Adj
  | 0, a, _ => by simp
  | k + 1, a, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hrest : ((List.range (k + 1)).map fun j ↦ x ((a + 1) + j)).IsChain D.Adj :=
      isChain_pathSlice hadj k (a + 1) (by omega)
    have hrest' : (List.map ((fun j ↦ x (a + j)) ∘ Nat.succ) (List.range (k + 1))).IsChain
        D.Adj := by
      have hfn : ((fun j ↦ x (a + j)) ∘ Nat.succ) = fun j ↦ x ((a + 1) + j) := by
        funext j
        dsimp only [Function.comp_apply, Nat.succ_eq_add_one]
        congr 1
        omega
      rwa [hfn]
    rw [List.isChain_cons]
    refine ⟨fun y hy ↦ ?_, hrest'⟩
    have hy' : y = x (a + 1) := by
      rcases k with _ | k'
      · simp only [zero_add, List.range_one, List.map_singleton, List.head?_singleton,
          Option.mem_some_iff] at hy
        exact hy.symm
      · simp only [List.range_succ_eq_map, List.map_cons, Function.comp_apply,
          Nat.succ_eq_add_one, List.head?_cons, Option.mem_some_iff] at hy
        exact hy.symm
    rw [hy']
    exact hadj a (by omega)

/-- `pathSlice x a b` is a simple directed path from `x a` to `x b` when `a ≤ b ≤ r`. -/
theorem isDirectedPathFromTo_pathSlice {D : Digraph V} {x : ℕ → V} {r a b : ℕ}
    (hab : a ≤ b) (hbr : b ≤ r) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, D.Adj (x i) (x (i + 1))) :
    D.IsDirectedPathFromTo (pathSlice x a b) (x a) (x b) := by
  have hne := pathSlice_ne_nil (x := x) hab
  have hnd : (pathSlice x a b).Nodup := by
    rw [pathSlice]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj heq
    simp at hi hj
    have h_eq := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq
    omega
  have hch : (pathSlice x a b).IsChain D.Adj := by
    have hlen : b + 1 - a = (b - a) + 1 := by omega
    rw [pathSlice, hlen]
    exact isChain_pathSlice hadj (b - a) a (by omega)
  exact ⟨⟨hne, hnd, hch⟩, head?_pathSlice hab, getLast?_pathSlice hab⟩

/-- Concatenating two vertex-disjoint directed paths joined by an arc `(a, b)`. -/
theorem append_adj {D : Digraph V} {P₁ P₂ : List V} {u a b v : V}
    (h₁ : D.IsDirectedPathFromTo P₁ u a) (h₂ : D.IsDirectedPathFromTo P₂ b v)
    (hab : D.Adj a b) (hdisj : List.Disjoint P₁ P₂) :
    D.IsDirectedPathFromTo (P₁ ++ P₂) u v := by
  refine ⟨⟨by simp [h₁.isDirectedPath.ne_nil],
    List.nodup_append.mpr ⟨h₁.isDirectedPath.nodup, h₂.isDirectedPath.nodup,
      List.disjoint_iff_ne.mp hdisj⟩, ?_⟩,
    by rw [List.head?_append_of_ne_nil _ h₁.isDirectedPath.ne_nil, h₁.head?_eq],
    by rw [List.getLast?_append_of_ne_nil _ h₂.isDirectedPath.ne_nil, h₂.getLast?_eq]⟩
  rw [List.isChain_append]
  refine ⟨h₁.isDirectedPath.isChain, h₂.isDirectedPath.isChain, fun x hx y hy ↦ ?_⟩
  have hxa : a = x := by simpa [h₁.getLast?_eq] using hx
  have hyb : b = y := by simpa [h₂.head?_eq] using hy
  rw [← hxa, ← hyb]
  exact hab

private lemma map_val_pmap_subtype {P : V → Prop} :
    ∀ (l : List V) (hl : ∀ w ∈ l, P w),
      (l.pmap (fun w hw ↦ (⟨w, hw⟩ : {w : V // P w})) hl).map Subtype.val = l
  | [], _ => rfl
  | a :: t, hl => by
    simp only [List.pmap, List.map_cons]
    exact congrArg (a :: ·) (map_val_pmap_subtype t fun w hw ↦ hl w (List.mem_cons_of_mem a hw))

/-- Extracting an indexed `(u, v)`-path map `x : ℕ → V` from a simple path in `D.induce Sᶜ`. -/
theorem hasDirectedPathOfLength_induce_compl_iff {D : Digraph V} {S : Set V}
    {u v : V} (hu : u ∉ S) (hv : v ∉ S) {r : ℕ} :
    (D.induce Sᶜ).HasDirectedPathOfLength ⟨u, hu⟩ ⟨v, hv⟩ r ↔
      ∃ x : ℕ → V, x 0 = u ∧ x r = v ∧ (∀ i ≤ r, x i ∉ S) ∧
        Set.InjOn x (Set.Icc 0 r) ∧ ∀ i < r, D.Adj (x i) (x (i + 1)) := by
  classical
  constructor
  · rintro ⟨P, hP, hlen⟩
    let Q : List V := P.map Subtype.val
    have hQ : D.IsDirectedPathFromTo Q u v := hP.map_subtypeVal
    have hQlen : Q.length = r + 1 := (List.length_map _).trans hlen
    let x : ℕ → V := fun i ↦ if hi : i < Q.length then Q[i] else v
    have hmem : ∀ i ≤ r, x i ∈ Q := fun i hi ↦ by
      have hi' : i < Q.length := by omega
      simp [x, hi', List.getElem_mem hi']
    have hxS : ∀ i ≤ r, x i ∉ S := fun i hi ↦ by
      have hq := hmem i hi
      rcases List.mem_map.mp hq with ⟨w, _, hweq⟩
      rw [← hweq]
      exact w.2
    have hx0 : x 0 = u := by
      have h0 : 0 < Q.length := by omega
      simp only [x, h0, ↓reduceDIte]
      have h1 : Q.head? = some u := hQ.head?_eq
      rcases Q with _ | ⟨a, t⟩ <;> simp_all
    have hxr : x r = v := by
      have hr : r < Q.length := by omega
      have hne : Q ≠ [] := hQ.isDirectedPath.ne_nil
      have hr1 : Q.length - 1 = r := by omega
      have hlast : Q.getLast? = some Q[r] := by
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
        simp [hr1]
      simp only [x, hr, ↓reduceDIte]
      exact Option.some.inj (hlast.symm.trans hQ.getLast?_eq)
    have hxinj : Set.InjOn x (Set.Icc 0 r) := by
      intro i hi j hj heq
      have hi' : i < Q.length := by simp only [Set.mem_Icc] at hi; omega
      have hj' : j < Q.length := by simp only [Set.mem_Icc] at hj; omega
      simp only [x, hi', hj', ↓reduceDIte] at heq
      exact (hQ.isDirectedPath.nodup.getElem_inj_iff).mp heq
    have hxadj : ∀ i < r, D.Adj (x i) (x (i + 1)) := by
      intro i hi
      have hi1 : i + 1 < Q.length := by omega
      have hi0 : i < Q.length := by omega
      simp only [x, hi0, hi1, ↓reduceDIte]
      exact (List.isChain_iff_getElem.mp hQ.isDirectedPath.isChain) i (by omega)
    exact ⟨x, hx0, hxr, hxS, hxinj, hxadj⟩
  · rintro ⟨x, hx0, hxr, hxS, hxinj, hxadj⟩
    let Q : List {w : V // w ∈ Sᶜ} := (pathSlice x 0 r).pmap (fun w hw ↦ ⟨w, hw⟩) fun w hw ↦ by
      obtain ⟨i, _, hir, rfl⟩ := (mem_pathSlice_iff (Nat.zero_le r)).mp hw
      exact hxS i hir
    have hmap : Q.map Subtype.val = pathSlice x 0 r :=
      map_val_pmap_subtype (pathSlice x 0 r) _
    refine ⟨Q, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro hnil
      have h0 : Q.length = 0 := by simp [hnil]
      rw [← List.length_map (f := Subtype.val), hmap, length_pathSlice] at h0
      omega
    · have hnd : (pathSlice x 0 r).Nodup :=
        (isDirectedPathFromTo_pathSlice (Nat.zero_le r) le_rfl hxinj hxadj).isDirectedPath.nodup
      exact List.Nodup.of_map Subtype.val (hmap.symm ▸ hnd)
    · have hch :=
        (isDirectedPathFromTo_pathSlice (Nat.zero_le r) le_rfl hxinj hxadj).isDirectedPath.isChain
      rw [← hmap, List.isChain_map] at hch
      exact hch.imp fun _ _ h ↦ induce_adj.mpr h
    · have hhead : Q.head?.map Subtype.val = (Q.map Subtype.val).head? := List.head?_map.symm
      rw [hmap, head?_pathSlice (Nat.zero_le r), hx0] at hhead
      cases hq : Q.head? with
      | none => simp [hq] at hhead
      | some a =>
        simp only [hq, Option.map_some, Option.some.injEq] at hhead
        exact congrArg some (Subtype.ext hhead)
    · have hlast : Q.getLast?.map Subtype.val = (Q.map Subtype.val).getLast? :=
        List.getLast?_map.symm
      rw [hmap, getLast?_pathSlice (Nat.zero_le r), hxr] at hlast
      cases hq : Q.getLast? with
      | none => simp [hq] at hlast
      | some a =>
        simp only [hq, Option.map_some, Option.some.injEq] at hlast
        exact congrArg some (Subtype.ext hlast)
    · simp only [Q, List.length_pmap, length_pathSlice]
      omega

/-- Indexed characterization of `D.HasDirectedPathOfLength u v r` in the ambient digraph `D`. -/
theorem hasDirectedPathOfLength_iff_indexed {D : Digraph V} {u v : V} {r : ℕ} :
    D.HasDirectedPathOfLength u v r ↔
      ∃ x : ℕ → V, x 0 = u ∧ x r = v ∧ Set.InjOn x (Set.Icc 0 r) ∧
        ∀ i < r, D.Adj (x i) (x (i + 1)) := by
  have hu : u ∉ (∅ : Set V) := fun h ↦ h
  have hv : v ∉ (∅ : Set V) := fun h ↦ h
  constructor
  · rintro ⟨P, hP, hlen⟩
    have hind : (D.induce (∅ : Set V)ᶜ).HasDirectedPathOfLength ⟨u, hu⟩ ⟨v, hv⟩ r := by
      refine ⟨P.map fun w ↦ ⟨w, fun h ↦ h⟩,
        ⟨⟨fun hnil ↦ hP.isDirectedPath.ne_nil (List.map_eq_nil_iff.mp hnil),
          hP.isDirectedPath.nodup.map fun _ _ heq ↦ congrArg Subtype.val heq, ?_⟩, ?_, ?_⟩,
        (List.length_map _).trans hlen⟩
      · rw [List.isChain_map]
        exact hP.isDirectedPath.isChain.imp fun _ _ hadj ↦ induce_adj.mpr hadj
      · rw [List.head?_map, hP.head?_eq]; rfl
      · rw [List.getLast?_map, hP.getLast?_eq]; rfl
    obtain ⟨x, hx0, hxr, _, hxinj, hxadj⟩ :=
      (hasDirectedPathOfLength_induce_compl_iff hu hv).mp hind
    exact ⟨x, hx0, hxr, hxinj, hxadj⟩
  · rintro ⟨x, hx0, hxr, hxinj, hxadj⟩
    exact ((hasDirectedPathOfLength_induce_compl_iff hu hv).mpr
      ⟨x, hx0, hxr, fun _ _ h ↦ h, hxinj, hxadj⟩).map_subtypeVal

/-- Reversing an indexed path `x` along `i ↦ r - i` yields an indexed path in `D.reverse`. -/
theorem reverse_path_props {D : Digraph V} {x : ℕ → V} {r : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, D.Adj (x i) (x (i + 1))) :
    Set.InjOn (fun i ↦ x (r - i)) (Set.Icc 0 r) ∧
      ∀ i < r, D.reverse.Adj (x (r - i)) (x (r - (i + 1))) := by
  refine ⟨fun i hi j hj heq ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hinj ⟨Nat.zero_le _, by simp only [Set.mem_Icc] at hi; omega⟩
      ⟨Nat.zero_le _, by simp only [Set.mem_Icc] at hj; omega⟩ heq
    simp only [Set.mem_Icc] at hi hj
    omega
  · change D.Adj (x (r - (i + 1))) (x (r - i))
    have heq : r - i = r - (i + 1) + 1 := by omega
    rw [heq]; exact hadj (r - (i + 1)) (by omega)

/-- Vertex count of a path surgery block: `b + 1 - a` for a slice `.inl (a, b)` and `1` for an
outside vertex `.inr w`. -/
@[expose] def pathBlockLen (blk : (ℕ × ℕ) ⊕ V) : ℕ := match blk with
  | .inl (a, b) => b + 1 - a
  | .inr _ => 1

/-- Definitional unfolding of `pathBlockLen`. -/
lemma pathBlockLen_def (blk : (ℕ × ℕ) ⊕ V) :
    pathBlockLen blk = match blk with | .inl (a, b) => b + 1 - a | .inr _ => 1 := rfl

/-- Evaluation of `pathBlockLen` on a slice block. -/
@[simp] theorem pathBlockLen_inl (a b : ℕ) :
    pathBlockLen (.inl (a, b) : (ℕ × ℕ) ⊕ V) = b + 1 - a := rfl

/-- Evaluation of `pathBlockLen` on an external vertex block. -/
@[simp] theorem pathBlockLen_inr (w : V) : pathBlockLen (.inr w : (ℕ × ℕ) ⊕ V) = 1 := rfl

/-- Starting vertex of a path surgery block relative to `x : ℕ → V`. -/
@[expose] def pathBlockHead (x : ℕ → V) (blk : (ℕ × ℕ) ⊕ V) : V := match blk with
  | .inl (a, _) => x a
  | .inr w => w

/-- Definitional unfolding of `pathBlockHead`. -/
lemma pathBlockHead_def (x : ℕ → V) (blk : (ℕ × ℕ) ⊕ V) :
    pathBlockHead x blk = match blk with | .inl (a, _) => x a | .inr w => w := rfl

/-- Evaluation of `pathBlockHead` on a slice block. -/
@[simp] theorem pathBlockHead_inl (x : ℕ → V) (a b : ℕ) :
    pathBlockHead x (.inl (a, b)) = x a := rfl

/-- Evaluation of `pathBlockHead` on an external vertex block. -/
@[simp] theorem pathBlockHead_inr (x : ℕ → V) (w : V) :
    pathBlockHead x (.inr w) = w := rfl

/-- Ending vertex of a path surgery block relative to `x : ℕ → V`. -/
@[expose] def pathBlockLast (x : ℕ → V) (blk : (ℕ × ℕ) ⊕ V) : V := match blk with
  | .inl (_, b) => x b
  | .inr w => w

/-- Definitional unfolding of `pathBlockLast`. -/
lemma pathBlockLast_def (x : ℕ → V) (blk : (ℕ × ℕ) ⊕ V) :
    pathBlockLast x blk = match blk with | .inl (_, b) => x b | .inr w => w := rfl

/-- Evaluation of `pathBlockLast` on a slice block. -/
@[simp] theorem pathBlockLast_inl (x : ℕ → V) (a b : ℕ) :
    pathBlockLast x (.inl (a, b)) = x b := rfl

/-- Evaluation of `pathBlockLast` on an external vertex block. -/
@[simp] theorem pathBlockLast_inr (x : ℕ → V) (w : V) :
    pathBlockLast x (.inr w) = w := rfl

private def pathBlockList (x : ℕ → V) (blk : (ℕ × ℕ) ⊕ V) : List V := match blk with
  | .inl (a, b) => pathSlice x a b
  | .inr w => [w]

private lemma pathBlockDisjoint {x : ℕ → V} {r : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r))
    {b₁ b₂ : (ℕ × ℕ) ⊕ V}
    (hv₁ : match b₁ with | .inl (a, b) => a ≤ b ∧ b ≤ r | .inr _ => True)
    (hv₂ : match b₂ with | .inl (a, b) => a ≤ b ∧ b ≤ r | .inr _ => True)
    (hdisj : match b₁, b₂ with
      | .inl (a₁, c₁), .inl (a₂, c₂) => c₁ < a₂ ∨ c₂ < a₁
      | .inl _, .inr w => ∀ i ≤ r, w ≠ x i
      | .inr w, .inl _ => ∀ i ≤ r, w ≠ x i
      | .inr w₁, .inr w₂ => w₁ ≠ w₂) :
    List.Disjoint (pathBlockList x b₁) (pathBlockList x b₂) := by
  intro y hy₁ hy₂
  cases b₁ with
  | inl p₁ =>
    cases b₂ with
    | inl p₂ =>
      obtain ⟨i, hi₁, hi₂, rfl⟩ := (mem_pathSlice_iff hv₁.1).mp hy₁
      obtain ⟨j, hj₁, hj₂, heq⟩ := (mem_pathSlice_iff hv₂.1).mp hy₂
      have hij : i = j := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq.symm
      omega
    | inr w =>
      obtain ⟨i, _, hir, rfl⟩ := (mem_pathSlice_iff hv₁.1).mp hy₁
      simp only [pathBlockList, List.mem_singleton] at hy₂
      exact hdisj i (by omega) hy₂.symm
  | inr w =>
    cases b₂ with
    | inl p₂ =>
      obtain ⟨i, _, hir, rfl⟩ := (mem_pathSlice_iff hv₂.1).mp hy₂
      simp only [pathBlockList, List.mem_singleton] at hy₁
      exact hdisj i (by omega) hy₁.symm
    | inr w₂ =>
      simp only [pathBlockList, List.mem_singleton] at hy₁ hy₂
      exact hdisj (hy₁ ▸ hy₂)

/-- Multi-block `Q`-path builder: given a sequence of disjoint forward index slices of `x` and
external vertices `w ∉ V(P) ∪ S` linked by directed arcs in `D`, if their total vertex count is
`r + 2` then `D.induce Sᶜ` has an `(x 0, x r)`-path of length `r + 1`. -/
theorem hasDirectedPathOfLength_induce_compl_of_blocks {D : Digraph V} {S : Set V}
    {x : ℕ → V} {r : ℕ} (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, D.Adj (x i) (x (i + 1)))
    (blocks : List ((ℕ × ℕ) ⊕ V)) (hne : blocks ≠ [])
    (hvalid : ∀ b ∈ blocks, match b with
      | .inl (a, c) => a ≤ c ∧ c ≤ r
      | .inr w => w ∉ S ∧ ∀ i ≤ r, w ≠ x i)
    (hdisj : blocks.Pairwise fun b₁ b₂ ↦ match b₁, b₂ with
      | .inl (a₁, c₁), .inl (a₂, c₂) => c₁ < a₂ ∨ c₂ < a₁
      | .inr w₁, .inr w₂ => w₁ ≠ w₂
      | _, _ => True)
    (hhead : pathBlockHead x (blocks.head hne) = x 0)
    (hlast : pathBlockLast x (blocks.getLast hne) = x r)
    (hchain : blocks.IsChain fun b₁ b₂ ↦ D.Adj (pathBlockLast x b₁) (pathBlockHead x b₂))
    (hlen : (blocks.map pathBlockLen).sum = r + 2) :
    (D.induce Sᶜ).HasDirectedPathOfLength ⟨x 0, hxS 0 (Nat.zero_le _)⟩
      ⟨x r, hxS r le_rfl⟩ (r + 1) := by
  classical
  have hbuild : ∀ (bs : List ((ℕ × ℕ) ⊕ V)) (hbs : bs ≠ []),
      (∀ b ∈ bs, match b with
        | .inl (a, c) => a ≤ c ∧ c ≤ r | .inr w => w ∉ S ∧ ∀ i ≤ r, w ≠ x i) →
      (bs.Pairwise fun b₁ b₂ ↦ match b₁, b₂ with
        | .inl (a₁, c₁), .inl (a₂, c₂) => c₁ < a₂ ∨ c₂ < a₁
        | .inr w₁, .inr w₂ => w₁ ≠ w₂
        | _, _ => True) →
      (bs.IsChain fun b₁ b₂ ↦ D.Adj (pathBlockLast x b₁) (pathBlockHead x b₂)) →
      let Q := (bs.map (pathBlockList x)).flatten
      D.IsDirectedPathFromTo Q (pathBlockHead x (bs.head hbs))
        (pathBlockLast x (bs.getLast hbs)) ∧
        Q.length = (bs.map pathBlockLen).sum ∧ (∀ w ∈ Q, w ∉ S) := by
    intro bs
    induction bs with
    | nil => intro h; exact absurd rfl h
    | cons b₁ bs ih =>
      intro _ hv hp hc
      cases bs with
      | nil =>
        have hb₁ := hv b₁ List.mem_cons_self
        cases b₁ with
        | inl p =>
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.head_cons, List.getLast_singleton, List.sum_cons, List.sum_nil,
            add_zero, pathBlockList, pathBlockHead, pathBlockLast, pathBlockLen]
          refine ⟨isDirectedPathFromTo_pathSlice hb₁.1 hb₁.2 hinj hadj,
            length_pathSlice x p.1 p.2, fun w hw ↦ ?_⟩
          obtain ⟨i, _, hir, rfl⟩ := (mem_pathSlice_iff hb₁.1).mp hw
          exact hxS i (by omega)
        | inr w =>
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.head_cons, List.getLast_singleton, List.sum_cons, List.sum_nil,
            add_zero, pathBlockList, pathBlockHead, pathBlockLast, pathBlockLen]
          exact ⟨⟨D.isDirectedPath_singleton w, rfl, rfl⟩, rfl, fun y hy ↦ by
            simp only [List.mem_singleton] at hy; exact hy ▸ hb₁.1⟩
      | cons b₂ bs' =>
        have hbs_ne : b₂ :: bs' ≠ [] := List.cons_ne_nil _ _
        have hv₁ := hv b₁ List.mem_cons_self
        have hv_rest : ∀ b ∈ b₂ :: bs', match b with
            | .inl (a, c) => a ≤ c ∧ c ≤ r | .inr w => w ∉ S ∧ ∀ i ≤ r, w ≠ x i :=
          fun b hb ↦ hv b (List.mem_cons_of_mem b₁ hb)
        obtain ⟨hP₂, hlen₂, hS₂⟩ := ih hbs_ne hv_rest (List.Pairwise.of_cons hp)
          (List.IsChain.of_cons hc)
        have hb₁_path : D.IsDirectedPathFromTo (pathBlockList x b₁) (pathBlockHead x b₁)
              (pathBlockLast x b₁) ∧
            (pathBlockList x b₁).length = pathBlockLen b₁ ∧
            ∀ w ∈ pathBlockList x b₁, w ∉ S := by
          cases b₁ with
          | inl p =>
            refine ⟨isDirectedPathFromTo_pathSlice hv₁.1 hv₁.2 hinj hadj,
              length_pathSlice x p.1 p.2, fun w hw ↦ ?_⟩
            obtain ⟨i, _, hir, rfl⟩ := (mem_pathSlice_iff hv₁.1).mp hw
            exact hxS i (by omega)
          | inr w =>
            exact ⟨⟨D.isDirectedPath_singleton w, rfl, rfl⟩, rfl, fun y hy ↦ by
              simp only [pathBlockList, List.mem_singleton] at hy; exact hy ▸ hv₁.1⟩
        have hadj₁₂ : D.Adj (pathBlockLast x b₁) (pathBlockHead x b₂) :=
          (List.isChain_cons_cons.mp hc).1
        have hdisj₁₂ :
            List.Disjoint (pathBlockList x b₁) (((b₂ :: bs').map (pathBlockList x)).flatten) := by
          intro y hy₁ hy₂
          rw [List.mem_flatten] at hy₂
          rcases hy₂ with ⟨L, hL, hyL⟩
          rcases List.mem_map.mp hL with ⟨b', hb', rfl⟩
          have hpair := (List.pairwise_cons.mp hp).1 b' hb'
          have hvb' := hv_rest b' hb'
          have hblk : List.Disjoint (pathBlockList x b₁) (pathBlockList x b') := by
            refine pathBlockDisjoint hinj ?_ ?_ ?_
            · cases b₁ with | inl _ => exact hv₁ | inr _ => trivial
            · cases b' with | inl _ => exact hvb' | inr _ => trivial
            · cases b₁ with
              | inl _ =>
                cases b' with
                | inl _ => exact hpair
                | inr _ => exact hvb'.2
              | inr _ =>
                cases b' with
                | inl _ => exact hv₁.2
                | inr _ => exact hpair
          exact hblk hy₁ hyL
        have hP_comb := append_adj hb₁_path.1 hP₂ hadj₁₂ hdisj₁₂
        have hlen_tail :
            (pathBlockList x b₂ ++ ((bs'.map (pathBlockList x)).flatten)).length =
              pathBlockLen b₂ + (bs'.map pathBlockLen).sum := by
          simpa [List.map_cons, List.flatten_cons, List.sum_cons] using hlen₂
        simp only [List.map_cons, List.flatten_cons, List.head_cons,
          List.getLast_cons hbs_ne, List.sum_cons]
        refine ⟨hP_comb, ?_, fun w hw ↦ ?_⟩
        · rw [List.length_append, hb₁_path.2.1, hlen_tail]
        · rcases List.mem_append.mp hw with h | h
          · exact hb₁_path.2.2 w h
          · exact hS₂ w h
  obtain ⟨hQ, hQlen, hQS⟩ := hbuild blocks hne hvalid hdisj hchain
  rw [hhead, hlast] at hQ
  rw [hlen] at hQlen
  let Q := (blocks.map (pathBlockList x)).flatten
  let Q' : List {w : V // w ∈ Sᶜ} := Q.pmap (fun w hw ↦ ⟨w, hw⟩) fun w hw ↦ hQS w hw
  have hQmap : Q'.map Subtype.val = Q := map_val_pmap_subtype Q _
  refine ⟨Q', ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro hnil
    have h0 : Q'.length = 0 := by simp [hnil]
    rw [← List.length_map (f := Subtype.val), hQmap, hQlen] at h0
    omega
  · exact List.Nodup.of_map Subtype.val (hQmap.symm ▸ hQ.isDirectedPath.nodup)
  · have hch : Q.IsChain D.Adj := hQ.isDirectedPath.isChain
    rw [← hQmap, List.isChain_map] at hch
    exact hch.imp fun _ _ h ↦ induce_adj.mpr h
  · have hmap : Q'.head?.map Subtype.val = Q.head? :=
      List.head?_map.symm.trans (congrArg List.head? hQmap)
    rw [hQ.head?_eq] at hmap
    cases hq : Q'.head? with
    | none => simp [hq] at hmap
    | some a =>
      simp only [hq, Option.map_some, Option.some.injEq] at hmap
      exact congrArg some (Subtype.ext hmap)
  · have hmap : Q'.getLast?.map Subtype.val = Q.getLast? :=
      List.getLast?_map.symm.trans (congrArg List.getLast? hQmap)
    rw [hQ.getLast?_eq] at hmap
    cases hq : Q'.getLast? with
    | none => simp [hq] at hmap
    | some a =>
      simp only [hq, Option.map_some, Option.some.injEq] at hmap
      exact congrArg some (Subtype.ext hmap)
  · simp only [Q', List.length_pmap]
    exact hQlen

end IndexedPathAndSurgery

end Papers.arxiv_2112_08807
