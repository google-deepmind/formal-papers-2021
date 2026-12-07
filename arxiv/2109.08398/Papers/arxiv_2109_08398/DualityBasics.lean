module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SeparationSystem.Basic
public import PaperLib.Combinatorics.SeparationSystem.SetSeparation
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Duality of Set Partitions and Set Separations (`arXiv:2109.08398v2`, Section 3)

Formalizes Section 3 (`SetPartitions`, Subsections 3.1–3.3) of Diestel, Elbracht, Erde, and
Teegen (*Duality and tangles of set separations*, `arXiv:2109.08398v2`):

- **Subsection 3.1 (`example`)**: For a bipartite graph `G : SimpleGraph (X ⊕ Y)` (i.e.,
  `G ≤ completeBipartiteGraph X Y`), the oriented vertex-neighborhood partitions
  `leftNeighborPartition G x : SetPartition Y` (corresponding to `x⃗ = (←x, →x)`) and
  `rightNeighborPartition G y : SetPartition X` (corresponding to `y⃗ = (←y, →y)`), the
  duality equivalence `(*)` relating `x ∈ (rightNeighborPartition G y).snd` and
  `y ∈ (leftNeighborPartition G x).snd`, and the induced involution-closed separation systems
  `leftDualPartitions G` (`→X`) and `rightDualPartitions G` (`→Y`), together with injective
  unoriented-separation identifications.
- **Subsection 3.2 (`DualityNaive`)**: Given a family of default-oriented partitions
  `S : ι → SetPartition V`, the dual partition `dualElementPartition S v : SetPartition ι`
  for each `v ∈ V`, the induced involution-closed subsystem `dualPartitionSystem S`, the duality
  equivalences `(**)`, and the witnessing bipartite graph
  `partitionDualityGraph S : SimpleGraph (V ⊕ ι)`.
- **Subsection 3.3 (`Duality of set separations`)**: Given a family of default-oriented set
  separations `S : ι → SetSeparation V`, the dual separation `dualElementSep S v :
  SetSeparation ι` for each `v ∈ V`, the induced involution-closed subsystem `dualSepSystem S`,
  the duality equivalences `(***)`, and the non-injectivity observation `S s ↦ (S s).snd`.

## Main declarations

- `Papers.arxiv_2109_08398.leftNeighbors`, `Papers.arxiv_2109_08398.rightNeighbors`,
  `Papers.arxiv_2109_08398.leftNeighborPartition`,
  `Papers.arxiv_2109_08398.rightNeighborPartition`,
  `Papers.arxiv_2109_08398.mem_rightNeighborPartition_iff_mem_leftNeighborPartition` (`(*)`),
  `Papers.arxiv_2109_08398.leftDualPartitions`,
  `Papers.arxiv_2109_08398.rightDualPartitions`,
  `Papers.arxiv_2109_08398.isRevClosed_leftDualPartitions`,
  `Papers.arxiv_2109_08398.isRevClosed_rightDualPartitions`.
- `Papers.arxiv_2109_08398.dualElementPartition`,
  `Papers.arxiv_2109_08398.dualPartitionSystem`,
  `Papers.arxiv_2109_08398.isRevClosed_dualPartitionSystem`,
  `Papers.arxiv_2109_08398.mem_partition_iff_mem_dual` (`(**)`),
  `Papers.arxiv_2109_08398.partitionDualityGraph`,
  `Papers.arxiv_2109_08398.partitionDualityGraph_le_completeBipartite`.
- `Papers.arxiv_2109_08398.dualElementSep`, `Papers.arxiv_2109_08398.dualSepSystem`,
  `Papers.arxiv_2109_08398.isRevClosed_dualSepSystem`,
  `Papers.arxiv_2109_08398.mem_sep_iff_mem_dual` (`(***)`).

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 3):
  - Subsection 3.1 (``, formula `(*)`): `leftNeighborPartition`,
    `rightNeighborPartition`, `mem_rightNeighborPartition_iff_mem_leftNeighborPartition`,
    `leftDualPartitions`, `rightDualPartitions`.
  - Subsection 3.2 (``, formula `(**)`): `dualElementPartition`,
    `dualPartitionSystem`, `mem_partition_iff_mem_dual`, `partitionDualityGraph`.
  - Subsection 3.3 (formula `(***)`): `dualElementSep`, `dualSepSystem`,
    `mem_sep_iff_mem_dual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_08398

open Combinatorics

/-! ### 1. Bipartite Graph Duality for Set Partitions (Section 3.1) -/

section BipartiteDual

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Neighborhood of `x : X` in `Y` across the bipartite graph `G`. -/
def leftNeighbors (x : X) : Set Y :=
  {y : Y | G.Adj (.inl x) (.inr y)}

/-- Definitional expansion of `leftNeighbors`. -/
theorem leftNeighbors_def (x : X) :
    leftNeighbors G x = {y : Y | G.Adj (.inl x) (.inr y)} := rfl

@[simp, grind =]
theorem mem_leftNeighbors_iff {x : X} {y : Y} :
    y ∈ leftNeighbors G x ↔ G.Adj (.inl x) (.inr y) := Iff.rfl

/-- Neighborhood of `y : Y` in `X` across the bipartite graph `G`. -/
def rightNeighbors (y : Y) : Set X :=
  {x : X | G.Adj (.inl x) (.inr y)}

/-- Definitional expansion of `rightNeighbors`. -/
theorem rightNeighbors_def (y : Y) :
    rightNeighbors G y = {x : X | G.Adj (.inl x) (.inr y)} := rfl

@[simp, grind =]
theorem mem_rightNeighbors_iff {x : X} {y : Y} :
    x ∈ rightNeighbors G y ↔ G.Adj (.inl x) (.inr y) := Iff.rfl

/-- Graph symmetry identifies `rightNeighbors` of `G` with `leftNeighbors` of the swapped
bipartite graph `G.comap Equiv.sumComm`. -/
theorem rightNeighbors_eq_leftNeighbors_swap (y : Y) :
    rightNeighbors G y = leftNeighbors (G.comap (Equiv.sumComm Y X)) y := by
  ext x
  simp [SimpleGraph.comap_adj, G.adj_comm]

/-- When `G ≤ completeBipartiteGraph X Y`, `leftNeighbors G x` maps bijectively onto
`G.neighborSet (.inl x)` via `Sum.inr`. -/
theorem image_inr_leftNeighbors (hG : G ≤ completeBipartiteGraph X Y) (x : X) :
    Sum.inr '' leftNeighbors G x = G.neighborSet (.inl x) := by
  ext v
  rcases v with x' | y
  · simp only [Set.mem_image, mem_leftNeighbors_iff, SimpleGraph.mem_neighborSet]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro ⟨_, _, h⟩; cases h
    · have hc := hG hadj; simp at hc
  · simp [SimpleGraph.mem_neighborSet]

/-- When `G ≤ completeBipartiteGraph X Y`, `rightNeighbors G y` maps bijectively onto
`G.neighborSet (.inr y)` via `Sum.inl`. -/
theorem image_inl_rightNeighbors (hG : G ≤ completeBipartiteGraph X Y) (y : Y) :
    Sum.inl '' rightNeighbors G y = G.neighborSet (.inr y) := by
  ext v
  rcases v with x | y'
  · simp [SimpleGraph.mem_neighborSet, G.adj_comm]
  · simp only [Set.mem_image, mem_rightNeighbors_iff, SimpleGraph.mem_neighborSet]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro ⟨_, _, h⟩; cases h
    · have hc := hG hadj; simp at hc

/-- The oriented partition `(leftNeighborsᶜ, leftNeighbors)` of `Y` associated with `x : X`,
corresponding to `x⃗ = (←x, →x)`. -/
def leftNeighborPartition (x : X) : SetPartition Y :=
  SetPartition.ofSubset (leftNeighbors G x)ᶜ

/-- Definitional expansion of `leftNeighborPartition`. -/
theorem leftNeighborPartition_def (x : X) :
    leftNeighborPartition G x = SetPartition.ofSubset (leftNeighbors G x)ᶜ := rfl

@[simp, grind =]
theorem leftNeighborPartition_fst (x : X) :
    (leftNeighborPartition G x).fst = (leftNeighbors G x)ᶜ := rfl

@[simp, grind =]
theorem leftNeighborPartition_snd (x : X) :
    (leftNeighborPartition G x).snd = leftNeighbors G x := compl_compl _

/-- The oriented partition `(rightNeighborsᶜ, rightNeighbors)` of `X` associated with `y : Y`,
corresponding to `y⃗ = (←y, →y)`. -/
def rightNeighborPartition (y : Y) : SetPartition X :=
  SetPartition.ofSubset (rightNeighbors G y)ᶜ

/-- Definitional expansion of `rightNeighborPartition`. -/
theorem rightNeighborPartition_def (y : Y) :
    rightNeighborPartition G y = SetPartition.ofSubset (rightNeighbors G y)ᶜ := rfl

@[simp, grind =]
theorem rightNeighborPartition_fst (y : Y) :
    (rightNeighborPartition G y).fst = (rightNeighbors G y)ᶜ := rfl

@[simp, grind =]
theorem rightNeighborPartition_snd (y : Y) :
    (rightNeighborPartition G y).snd = rightNeighbors G y := compl_compl _

/-- Section 3.1, identity `(*)`: `x ∈ →y ↔ y ∈ →x`. -/
theorem mem_rightNeighborPartition_iff_mem_leftNeighborPartition (x : X) (y : Y) :
    x ∈ (rightNeighborPartition G y).snd ↔ y ∈ (leftNeighborPartition G x).snd := by
  simp only [rightNeighborPartition_snd, leftNeighborPartition_snd,
    mem_rightNeighbors_iff, mem_leftNeighbors_iff]

/-- Complement form of `(*)`: `x ∈ ←y ↔ y ∈ ←x`. -/
theorem mem_rightNeighborPartition_fst_iff_mem_leftNeighborPartition_fst (x : X) (y : Y) :
    x ∈ (rightNeighborPartition G y).fst ↔ y ∈ (leftNeighborPartition G x).fst := by
  simp only [rightNeighborPartition_fst, leftNeighborPartition_fst, Set.mem_compl_iff,
    mem_rightNeighbors_iff, mem_leftNeighbors_iff]

/-- The separation system `X⃗ = {x⃗ | x ∈ X} ∪ {←x | x ∈ X}` of oriented partitions of `Y`. -/
def leftDualPartitions : Set (SetPartition Y) :=
  Set.range (leftNeighborPartition G) ∪
    Set.range (fun x ↦ SeparationOrder.rev (leftNeighborPartition G x))

/-- The separation system `Y⃗ = {y⃗ | y ∈ Y} ∪ {←y | y ∈ Y}` of oriented partitions of `X`. -/
def rightDualPartitions : Set (SetPartition X) :=
  Set.range (rightNeighborPartition G) ∪
    Set.range (fun y ↦ SeparationOrder.rev (rightNeighborPartition G y))

/-- `leftDualPartitions G` is involution-closed (`IsRevClosed`). -/
theorem isRevClosed_leftDualPartitions : IsRevClosed (leftDualPartitions G) := by
  rintro p (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact Or.inr ⟨x, rfl⟩
  · exact Or.inl ⟨x, (SeparationOrder.rev_rev (leftNeighborPartition G x)).symm⟩

/-- `rightDualPartitions G` is involution-closed (`IsRevClosed`). -/
theorem isRevClosed_rightDualPartitions : IsRevClosed (rightDualPartitions G) := by
  rintro p (⟨y, rfl⟩ | ⟨y, rfl⟩)
  · exact Or.inr ⟨y, rfl⟩
  · exact Or.inl ⟨y, (SeparationOrder.rev_rev (rightNeighborPartition G y)).symm⟩

/-- Injectivity of unoriented identification `x ↦ {x⃗, ←x}` holds iff no distinct `x₁, x₂`
have `leftNeighbors G x₁ = leftNeighbors G x₂` or `leftNeighbors G x₁ = (leftNeighbors G x₂)ᶜ`. -/
theorem unoriented_leftNeighborPartition_injective_iff :
    Function.Injective (fun x : X ↦ SeparationOrder.unoriented (leftNeighborPartition G x)) ↔
      ∀ x₁ x₂ : X, (leftNeighbors G x₁ = leftNeighbors G x₂ ∨
        leftNeighbors G x₁ = (leftNeighbors G x₂)ᶜ) → x₁ = x₂ := by
  constructor
  · intro hinj x₁ x₂ h
    apply hinj
    rw [SeparationOrder.unoriented_eq_iff]
    rcases h with h | h
    · left; ext y <;> simp [h]
    · right; ext y <;> simp [h]
  · intro h x₁ x₂ heq
    rw [SeparationOrder.unoriented_eq_iff] at heq
    apply h x₁ x₂
    rcases heq with heq | heq
    · left
      have hsnd := congrArg SetPartition.snd heq
      simpa only [leftNeighborPartition_snd] using hsnd
    · right
      have hsnd := congrArg SetPartition.snd heq
      simpa only [leftNeighborPartition_snd, SetPartition.rev_snd, leftNeighborPartition_fst]
        using hsnd

end BipartiteDual

/-! ### 2. Dualising a System of Set Partitions (Section 3.2) -/

section DualPartitions

variable {V ι : Type*} (S : ι → SetPartition V)

/-- Given a family of default-oriented bipartitions `S : ι → SetPartition V`, the dual
bipartition of `ι` associated with `v ∈ V`: `({s | v ∈ s*}, {s | v ∈ s})`. -/
def dualElementPartition (v : V) : SetPartition ι where
  fst := {s : ι | v ∈ (S s).fst}
  snd := {s : ι | v ∈ (S s).snd}
  disjoint := Set.disjoint_iff.mpr fun s ⟨h1, h2⟩ ↦ Set.disjoint_left.mp (S s).disjoint h1 h2
  union_eq := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (S s).toSetSeparation.mem_fst_or_snd v

/-- Definitional expansion of `dualElementPartition`. -/
theorem dualElementPartition_def (v : V) :
    dualElementPartition S v = ⟨{s : ι | v ∈ (S s).fst}, {s : ι | v ∈ (S s).snd},
      Set.disjoint_iff.mpr fun s ⟨h1, h2⟩ ↦ Set.disjoint_left.mp (S s).disjoint h1 h2,
      (dualElementPartition S v).union_eq⟩ := rfl

@[simp, grind =]
theorem dualElementPartition_fst (v : V) :
    (dualElementPartition S v).fst = {s : ι | v ∈ (S s).fst} := rfl

@[simp, grind =]
theorem dualElementPartition_snd (v : V) :
    (dualElementPartition S v).snd = {s : ι | v ∈ (S s).snd} := rfl

/-- Section 3.2, equivalences `(**)`: `v ∈ s⃗ ↔ s ∈ v⃗` and `v ∈ ←s ↔ s ∈ ←v`. -/
theorem mem_partition_iff_mem_dual (v : V) (s : ι) :
    (v ∈ (S s).snd ↔ s ∈ (dualElementPartition S v).snd) ∧
      (v ∈ (S s).fst ↔ s ∈ (dualElementPartition S v).fst) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The dual separation system `V⃗ = {v⃗ | v ∈ V} ∪ {←v | v ∈ V}` of partitions of `ι`. -/
def dualPartitionSystem : Set (SetPartition ι) :=
  Set.range (dualElementPartition S) ∪
    Set.range (fun v ↦ SeparationOrder.rev (dualElementPartition S v))

/-- `dualPartitionSystem S` is involution-closed (`IsRevClosed`). -/
theorem isRevClosed_dualPartitionSystem : IsRevClosed (dualPartitionSystem S) := by
  rintro p (⟨v, rfl⟩ | ⟨v, rfl⟩)
  · exact Or.inr ⟨v, rfl⟩
  · exact Or.inl ⟨v, (SeparationOrder.rev_rev (dualElementPartition S v)).symm⟩

/-- The canonical bipartite graph on `V ⊕ ι` witnessing the duality between `S` and
`dualPartitionSystem S`: `v` is adjacent to `s` iff `v ∈ (S s).snd`. -/
def partitionDualityGraph : SimpleGraph (V ⊕ ι) where
  Adj a b := match a, b with
    | .inl v, .inr s => v ∈ (S s).snd
    | .inr s, .inl v => v ∈ (S s).snd
    | _, _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h ↦ by cases a <;> exact h⟩

/-- `partitionDualityGraph S` is a bipartite subgraph of `completeBipartiteGraph V ι`. -/
theorem partitionDualityGraph_le_completeBipartite :
    partitionDualityGraph S ≤ completeBipartiteGraph V ι := by
  rintro (v | s) (v' | s') h <;> simp [partitionDualityGraph] at h ⊢

/-- Under `partitionDualityGraph S`, the left neighbor partition of `v : V` recovers
`dualElementPartition S v`, and the right neighbor partition of `s : ι` recovers `S s`. -/
theorem left_right_neighborPartition_eq_dual (v : V) (s : ι) :
    leftNeighborPartition (partitionDualityGraph S) v = dualElementPartition S v ∧
      rightNeighborPartition (partitionDualityGraph S) s = S s := by
  constructor
  · ext t
    · simp [leftNeighborPartition, leftNeighbors, partitionDualityGraph, (S t).fst_eq_compl]
    · simp [leftNeighborPartition, leftNeighbors, partitionDualityGraph]
  · ext u
    · simp [rightNeighborPartition, rightNeighbors, partitionDualityGraph, (S s).fst_eq_compl]
    · simp [rightNeighborPartition, rightNeighbors, partitionDualityGraph]

end DualPartitions

/-! ### 3. Dualising a System of General Set Separations (Section 3.3) -/

section DualSeparations

variable {V ι : Type*} (S : ι → SetSeparation V)

/-- Given a family of default-oriented set separations `S : ι → SetSeparation V`, the dual
separation `(C_v, D_v)` of `ι` associated with `v ∈ V`, where `C_v = {s | v ∈ s*}` and
`D_v = {s | v ∈ s}`. -/
def dualElementSep (v : V) : SetSeparation ι where
  fst := {s : ι | v ∈ (S s).fst}
  snd := {s : ι | v ∈ (S s).snd}
  union_eq := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (S s).mem_fst_or_snd v

/-- Definitional expansion of `dualElementSep`. -/
theorem dualElementSep_def (v : V) :
    dualElementSep S v = ⟨{s : ι | v ∈ (S s).fst}, {s : ι | v ∈ (S s).snd},
      (dualElementSep S v).union_eq⟩ := rfl

@[simp, grind =]
theorem dualElementSep_fst (v : V) :
    (dualElementSep S v).fst = {s : ι | v ∈ (S s).fst} := rfl

@[simp, grind =]
theorem dualElementSep_snd (v : V) :
    (dualElementSep S v).snd = {s : ι | v ∈ (S s).snd} := rfl

/-- Section 3.3, equivalences `(***)`: `v ∈ s⃗ ↔ s ∈ v⃗` and `v ∈ ←s ↔ s ∈ ←v`. -/
theorem mem_sep_iff_mem_dual (v : V) (s : ι) :
    (v ∈ (S s).snd ↔ s ∈ (dualElementSep S v).snd) ∧
      (v ∈ (S s).fst ↔ s ∈ (dualElementSep S v).fst) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The dual separation system `V⃗ = {v⃗ | v ∈ V} ∪ {←v | v ∈ V}` of set separations of `ι`. -/
def dualSepSystem : Set (SetSeparation ι) :=
  Set.range (dualElementSep S) ∪
    Set.range (fun v ↦ SeparationOrder.rev (dualElementSep S v))

/-- `dualSepSystem S` is involution-closed (`IsRevClosed`). -/
theorem isRevClosed_dualSepSystem : IsRevClosed (dualSepSystem S) := by
  rintro p (⟨v, rfl⟩ | ⟨v, rfl⟩)
  · exact Or.inr ⟨v, rfl⟩
  · exact Or.inl ⟨v, (SeparationOrder.rev_rev (dualElementSep S v)).symm⟩

/-- For general set separations (unlike partitions), knowing the second side `s.snd` does not
uniquely determine `s`, witnessed by `(∅, univ)` and `(univ, univ)` on `Unit`. -/
theorem sep_snd_not_injective_unit :
    SetSeparation.emptyUniv Unit ≠ SetSeparation.univPair Unit ∧
      (SetSeparation.emptyUniv Unit).snd = (SetSeparation.univPair Unit).snd := by
  refine ⟨?_, rfl⟩
  intro h
  have hfst : (∅ : Set Unit) = Set.univ := congrArg SetSeparation.fst h
  have hmem : () ∈ (∅ : Set Unit) := hfst.symm ▸ Set.mem_univ ()
  exact hmem

end DualSeparations

end Papers.arxiv_2109_08398
