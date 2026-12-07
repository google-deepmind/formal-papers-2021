module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Algebra
   of Data Reconciliation", arXiv:2110.06313 (v3), https://arxiv.org/abs/2110.06313. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_06313.NodeTree
public import «Papers».arxiv_2110_06313.Defs
public import «Papers».arxiv_2110_06313.Rewriting
public import «Papers».arxiv_2110_06313.SimpleSeqBasics
public import «Papers».arxiv_2110_06313.OrderChains
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Simple Command Sets and Active-Node Decomposition

This module formalizes simple sets (`IsSimpleSet`), subtrees (`IsSubtree`), set leaders
(`IsSetLeader`), and the active-node decomposition proposition of Section 5
(``) of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under
standard Lean axioms.

## Main declarations

* `IsSubtree`, `IsSimpleSet`, `simpleSetNodeD`, `simpleSetNodeE`, `simpleSetNodeF`,
  `simpleSetNodeStar`, `IsSetLeader`, `simpleSetSubtreeRoots`, `simpleSetSubtreeComp`.
* `simpleSet_node_partition`, `simpleSet_prop_a`, `simpleSet_prop_b`, `simpleSet_prop_c`,
  `simpleSet_prop_d`, `simpleSet_prop_e`.

## Source correspondence

* Section 5 definitions (`subtree`, `simple set`, `leader`): `IsSubtree`, `IsSimpleSet`,
  `IsSetLeader`.
* Section 5 unlabelled Proposition (`reconciliation-v2.tex`, lines 1054–1069):
  `simpleSet_node_partition`, `simpleSet_prop_a`, `simpleSet_prop_b`, `simpleSet_prop_c`,
  `simpleSet_prop_d`, `simpleSet_prop_e`.

## Formalization Notes

In the unlabelled simple-set proposition, the source text partitions active nodes into
`N_D ∪ N_E ∪ N_*`, omitting `N_F` (transient file commands `⟨n, F, F'⟩`); see
`Papers.arxiv_2110_06313.Errata` for a concrete counterexample. Here we include `N_F`
(`simpleSetNodeF`) explicitly in the four-way partition and in parts (d) and (e).
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section SimpleSets

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- A finite set of nodes `U` is a subtree rooted at `r ∈ U` if every node in `U` is below `r`
(`T.le r t`) and `U` is convex along ancestor chains (`r ≤ m ≤ t → m ∈ U`). -/
def IsSubtree (T : NodeStructure N) (U : Set N) (r : N) : Prop :=
  r ∈ U ∧ U.Finite ∧ (∀ t ∈ U, T.le r t) ∧ (∀ t ∈ U, ∀ m : N, T.le r m → T.le m t → m ∈ U)

theorem isSubtree_def (T : NodeStructure N) (U : Set N) (r : N) :
    IsSubtree T U r =
      (r ∈ U ∧ U.Finite ∧ (∀ t ∈ U, T.le r t) ∧
        (∀ t ∈ U, ∀ m : N, T.le r m → T.le m t → m ∈ U)) := by
  unfold IsSubtree; rfl

@[simp]
theorem isSubtree_iff {T : NodeStructure N} {U : Set N} {r : N} :
    IsSubtree T U r ↔
      r ∈ U ∧ U.Finite ∧ (∀ t ∈ U, T.le r t) ∧
        (∀ t ∈ U, ∀ m : N, T.le r m → T.le m t → m ∈ U) := by
  unfold IsSubtree; rfl

/-- A set of commands `S` is simple if all commands in `S` act on distinct nodes and any two
distinct commands in `S` are either independent (`Indep`) or connected by an `OrderChain` in `S`. -/
def IsSimpleSet (T : NodeStructure N) (S : Set (Command N D F E)) : Prop :=
  (∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → σ.node = τ.node → σ = τ) ∧
    (∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → σ ≠ τ →
      Indep T σ τ ∨ ∃ l : List (Command N D F E),
        (∀ ω ∈ l, ω ∈ S) ∧ OrderChain T l ∧
          ((l.head? = some σ ∧ l.getLast? = some τ) ∨
            (l.head? = some τ ∧ l.getLast? = some σ)))

theorem isSimpleSet_def (T : NodeStructure N) (S : Set (Command N D F E)) :
    IsSimpleSet T S =
      ((∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → σ.node = τ.node → σ = τ) ∧
        (∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → σ ≠ τ →
          Indep T σ τ ∨ ∃ l : List (Command N D F E),
            (∀ ω ∈ l, ω ∈ S) ∧ OrderChain T l ∧
              ((l.head? = some σ ∧ l.getLast? = some τ) ∨
                (l.head? = some τ ∧ l.getLast? = some σ)))) := by
  unfold IsSimpleSet; rfl

@[simp]
theorem isSimpleSet_iff {T : NodeStructure N} {S : Set (Command N D F E)} :
    IsSimpleSet T S ↔
      (∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → σ.node = τ.node → σ = τ) ∧
        (∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → σ ≠ τ →
          Indep T σ τ ∨ ∃ l : List (Command N D F E),
            (∀ ω ∈ l, ω ∈ S) ∧ OrderChain T l ∧
              ((l.head? = some σ ∧ l.getLast? = some τ) ∨
                (l.head? = some τ ∧ l.getLast? = some σ))) := by
  unfold IsSimpleSet; rfl

/-- Active nodes of `S` whose command is transient of directory type (`D → D`). -/
def simpleSetNodeD (S : Set (Command N D F E)) : Set N :=
  { n | ∃ σ ∈ S, σ.node = n ∧ σ.inType = .dir ∧ σ.outType = .dir }

theorem simpleSetNodeD_def (S : Set (Command N D F E)) :
    simpleSetNodeD S = { n | ∃ σ ∈ S, σ.node = n ∧ σ.inType = .dir ∧ σ.outType = .dir } := by
  unfold simpleSetNodeD; rfl

theorem mem_simpleSetNodeD_iff {S : Set (Command N D F E)} {n : N} :
    n ∈ simpleSetNodeD S ↔ ∃ σ ∈ S, σ.node = n ∧ σ.inType = .dir ∧ σ.outType = .dir := by
  unfold simpleSetNodeD; rfl

/-- Active nodes of `S` whose command is transient of empty type (`E → E`). -/
def simpleSetNodeE (S : Set (Command N D F E)) : Set N :=
  { n | ∃ σ ∈ S, σ.node = n ∧ σ.inType = .empty ∧ σ.outType = .empty }

theorem simpleSetNodeE_def (S : Set (Command N D F E)) :
    simpleSetNodeE S = { n | ∃ σ ∈ S, σ.node = n ∧ σ.inType = .empty ∧ σ.outType = .empty } := by
  unfold simpleSetNodeE; rfl

theorem mem_simpleSetNodeE_iff {S : Set (Command N D F E)} {n : N} :
    n ∈ simpleSetNodeE S ↔ ∃ σ ∈ S, σ.node = n ∧ σ.inType = .empty ∧ σ.outType = .empty := by
  unfold simpleSetNodeE; rfl

/-- Active nodes of `S` whose command is transient of file type (`F → F`). -/
def simpleSetNodeF (S : Set (Command N D F E)) : Set N :=
  { n | ∃ σ ∈ S, σ.node = n ∧ σ.inType = .file ∧ σ.outType = .file }

theorem simpleSetNodeF_def (S : Set (Command N D F E)) :
    simpleSetNodeF S = { n | ∃ σ ∈ S, σ.node = n ∧ σ.inType = .file ∧ σ.outType = .file } := by
  unfold simpleSetNodeF; rfl

theorem mem_simpleSetNodeF_iff {S : Set (Command N D F E)} {n : N} :
    n ∈ simpleSetNodeF S ↔ ∃ σ ∈ S, σ.node = n ∧ σ.inType = .file ∧ σ.outType = .file := by
  unfold simpleSetNodeF; rfl

/-- Active nodes of `S` whose command is structural (`inType ≠ outType`). -/
def simpleSetNodeStar (S : Set (Command N D F E)) : Set N :=
  { n | ∃ σ ∈ S, σ.node = n ∧ σ.IsStructural }

theorem simpleSetNodeStar_def (S : Set (Command N D F E)) :
    simpleSetNodeStar S = { n | ∃ σ ∈ S, σ.node = n ∧ σ.IsStructural } := by
  unfold simpleSetNodeStar; rfl

theorem mem_simpleSetNodeStar_iff {S : Set (Command N D F E)} {n : N} :
    n ∈ simpleSetNodeStar S ↔ ∃ σ ∈ S, σ.node = n ∧ σ.IsStructural := by
  unfold simpleSetNodeStar; rfl

/-- A command `σ ∈ S` is a set leader if no `τ ∈ S` satisfies `τ ≪ σ`. -/
def IsSetLeader (T : NodeStructure N) (S : Set (Command N D F E))
    (σ : Command N D F E) : Prop :=
  σ ∈ S ∧ ∀ τ ∈ S, ¬ OrderRel T τ σ

theorem isSetLeader_def (T : NodeStructure N) (S : Set (Command N D F E))
    (σ : Command N D F E) :
    IsSetLeader T S σ = (σ ∈ S ∧ ∀ τ ∈ S, ¬ OrderRel T τ σ) := by
  unfold IsSetLeader; rfl

theorem isSetLeader_iff {T : NodeStructure N} {S : Set (Command N D F E)}
    {σ : Command N D F E} :
    IsSetLeader T S σ ↔ σ ∈ S ∧ ∀ τ ∈ S, ¬ OrderRel T τ σ := by
  unfold IsSetLeader; rfl

/-- Minimal elements of `simpleSetNodeStar S` under ancestor order `T.lt` (subtree roots). -/
def simpleSetSubtreeRoots (T : NodeStructure N) (S : Set (Command N D F E)) : Set N :=
  { r ∈ simpleSetNodeStar S | ∀ u ∈ simpleSetNodeStar S, ¬ T.lt u r }

theorem simpleSetSubtreeRoots_def (T : NodeStructure N) (S : Set (Command N D F E)) :
    simpleSetSubtreeRoots T S =
      { r ∈ simpleSetNodeStar S | ∀ u ∈ simpleSetNodeStar S, ¬ T.lt u r } := by
  unfold simpleSetSubtreeRoots; rfl

theorem mem_simpleSetSubtreeRoots_iff {T : NodeStructure N} {S : Set (Command N D F E)} {r : N} :
    r ∈ simpleSetSubtreeRoots T S ↔
      r ∈ simpleSetNodeStar S ∧ ∀ u ∈ simpleSetNodeStar S, ¬ T.lt u r := by
  unfold simpleSetSubtreeRoots; rfl

/-- Subtree component of `simpleSetNodeStar S` rooted at `r`. -/
def simpleSetSubtreeComp (T : NodeStructure N) (S : Set (Command N D F E)) (r : N) : Set N :=
  { t ∈ simpleSetNodeStar S | T.le r t }

theorem simpleSetSubtreeComp_def (T : NodeStructure N) (S : Set (Command N D F E)) (r : N) :
    simpleSetSubtreeComp T S r = { t ∈ simpleSetNodeStar S | T.le r t } := by
  unfold simpleSetSubtreeComp; rfl

theorem mem_simpleSetSubtreeComp_iff {T : NodeStructure N} {S : Set (Command N D F E)} {r t : N} :
    t ∈ simpleSetSubtreeComp T S r ↔ t ∈ simpleSetNodeStar S ∧ T.le r t := by
  unfold simpleSetSubtreeComp; rfl

private theorem OrderChain.length_ge_two_of_ne
    {l : List (Command N D F E)} {σ τ : Command N D F E}
    (hne : σ ≠ τ)
    (hends : (l.head? = some σ ∧ l.getLast? = some τ) ∨ (l.head? = some τ ∧ l.getLast? = some σ)) :
    2 ≤ l.length := by
  cases l with
  | nil => rcases hends with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  | cons a l' =>
    cases l' with
    | nil =>
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
        exact absurd (h1.symm.trans h2) hne
      · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
        exact absurd (h2.symm.trans h1) hne
    | cons b l'' => simp

theorem simpleSet_node_partition {T : NodeStructure N} {S : Set (Command N D F E)}
    (hS : IsSimpleSet T S) :
    simpleSetNodeD S ∪ simpleSetNodeE S ∪ simpleSetNodeF S ∪ simpleSetNodeStar S =
      Command.node '' S ∧
    Disjoint (simpleSetNodeD S) (simpleSetNodeE S) ∧
    Disjoint (simpleSetNodeD S) (simpleSetNodeF S) ∧
    Disjoint (simpleSetNodeD S) (simpleSetNodeStar S) ∧
    Disjoint (simpleSetNodeE S) (simpleSetNodeF S) ∧
    Disjoint (simpleSetNodeE S) (simpleSetNodeStar S) ∧
    Disjoint (simpleSetNodeF S) (simpleSetNodeStar S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_union, simpleSetNodeD, simpleSetNodeE, simpleSetNodeF, simpleSetNodeStar,
      Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro (((⟨σ, hσ, rfl, _⟩ | ⟨σ, hσ, rfl, _⟩) | ⟨σ, hσ, rfl, _⟩) | ⟨σ, hσ, rfl, _⟩) <;>
        exact ⟨σ, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      by_cases hstr : σ.IsStructural
      · exact Or.inr ⟨σ, hσ, rfl, hstr⟩
      · have htr : σ.inType = σ.outType := by
          by_contra hne; exact hstr (Command.isStructural_iff.mpr hne)
        cases hi : σ.inType with
        | dir => exact Or.inl (Or.inl (Or.inl ⟨σ, hσ, rfl, hi, htr.symm.trans hi⟩))
        | empty => exact Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl, hi, htr.symm.trans hi⟩))
        | file => exact Or.inl (Or.inr ⟨σ, hσ, rfl, hi, htr.symm.trans hi⟩)
  · rw [Set.disjoint_left]; rintro n ⟨σ, hσ, rfl, h1, _⟩ ⟨τ, hτ, hn, h2, _⟩
    obtain rfl := hS.1 hσ hτ hn.symm; rw [h1] at h2; cases h2
  · rw [Set.disjoint_left]; rintro n ⟨σ, hσ, rfl, h1, _⟩ ⟨τ, hτ, hn, h2, _⟩
    obtain rfl := hS.1 hσ hτ hn.symm; rw [h1] at h2; cases h2
  · rw [Set.disjoint_left]; rintro n ⟨σ, hσ, rfl, h1, h2⟩ ⟨τ, hτ, hn, hstr⟩
    obtain rfl := hS.1 hσ hτ hn.symm; exact Command.isStructural_iff.mp hstr (h1.trans h2.symm)
  · rw [Set.disjoint_left]; rintro n ⟨σ, hσ, rfl, h1, _⟩ ⟨τ, hτ, hn, h2, _⟩
    obtain rfl := hS.1 hσ hτ hn.symm; rw [h1] at h2; cases h2
  · rw [Set.disjoint_left]; rintro n ⟨σ, hσ, rfl, h1, h2⟩ ⟨τ, hτ, hn, hstr⟩
    obtain rfl := hS.1 hσ hτ hn.symm; exact Command.isStructural_iff.mp hstr (h1.trans h2.symm)
  · rw [Set.disjoint_left]; rintro n ⟨σ, hσ, rfl, h1, h2⟩ ⟨τ, hτ, hn, hstr⟩
    obtain rfl := hS.1 hσ hτ hn.symm; exact Command.isStructural_iff.mp hstr (h1.trans h2.symm)

/-- Simple-set proposition (a): no node in `N_D` is below any node in `N_E ∪ N_F ∪ N_*`. -/
theorem simpleSet_prop_a {T : NodeStructure N} {S : Set (Command N D F E)}
    (hS : IsSimpleSet T S) {d x : N} (hd : d ∈ simpleSetNodeD S)
    (hx : x ∈ simpleSetNodeE S ∪ simpleSetNodeF S ∪ simpleSetNodeStar S) :
    ¬ T.lt x d := by
  intro hlt
  obtain ⟨σd, hσd, rfl, hdi, hdo⟩ := hd
  have hpart := simpleSet_node_partition hS
  have hx_mem : x ∈ Command.node '' S := by
    rw [← hpart.1]; rcases hx with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  obtain ⟨σx, hσx, rfl⟩ := hx_mem
  have hne : σd ≠ σx := fun h ↦ T.lt_irrefl _ (congrArg Command.node h ▸ hlt)
  rcases hS.2 hσd hσx hne with hind | ⟨l, _, hchain, hends⟩
  · rcases (indep_iff.mp hind).2 with hinc | ⟨hlt', _⟩ | ⟨_, ⟨hxi, hxo⟩ | ⟨h1, _⟩⟩
    · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt)
    · exact T.lt_asymm hlt hlt'
    · rcases hx with (⟨τ, hτ, hn, h1, _⟩ | ⟨τ, hτ, hn, h1, _⟩) | ⟨τ, hτ, hn, hstr⟩
      · obtain rfl := hS.1 hσx hτ hn.symm; rw [hxi] at h1; cases h1
      · obtain rfl := hS.1 hσx hτ hn.symm; rw [hxi] at h1; cases h1
      · obtain rfl := hS.1 hσx hτ hn.symm
        exact Command.isStructural_iff.mp hstr (hxi.trans hxo.symm)
    · rw [h1] at hdi; cases hdi
  · have hσd_mem : σd ∈ l := hends.elim (fun h ↦ List.mem_of_head? h.1)
      (fun h ↦ List.mem_of_getLast? h.2)
    exact Command.isStructural_iff.mp
      (hchain.isStructural_of_mem (OrderChain.length_ge_two_of_ne hne hends) hσd_mem)
      (hdi.trans hdo.symm)

/-- Simple-set proposition (b): no node in `N_E` is above any node in `N_D ∪ N_F ∪ N_*`. -/
theorem simpleSet_prop_b {T : NodeStructure N} {S : Set (Command N D F E)}
    (hS : IsSimpleSet T S) {e x : N} (he : e ∈ simpleSetNodeE S)
    (hx : x ∈ simpleSetNodeD S ∪ simpleSetNodeF S ∪ simpleSetNodeStar S) :
    ¬ T.lt e x := by
  intro hlt
  obtain ⟨σe, hσe, rfl, hei, heo⟩ := he
  have hpart := simpleSet_node_partition hS
  have hx_mem : x ∈ Command.node '' S := by
    rw [← hpart.1]; rcases hx with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  obtain ⟨σx, hσx, rfl⟩ := hx_mem
  have hne : σe ≠ σx := fun h ↦ T.lt_irrefl _ (congrArg Command.node h ▸ hlt)
  rcases hS.2 hσe hσx hne with hind | ⟨l, _, hchain, hends⟩
  · rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨h1, _⟩ | ⟨hxi, hxo⟩⟩ | ⟨hlt', _⟩
    · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
    · rw [h1] at hei; cases hei
    · rcases hx with (⟨τ, hτ, hn, h1, _⟩ | ⟨τ, hτ, hn, h1, _⟩) | ⟨τ, hτ, hn, hstr⟩
      · obtain rfl := hS.1 hσx hτ hn.symm; rw [hxi] at h1; cases h1
      · obtain rfl := hS.1 hσx hτ hn.symm; rw [hxi] at h1; cases h1
      · obtain rfl := hS.1 hσx hτ hn.symm
        exact Command.isStructural_iff.mp hstr (hxi.trans hxo.symm)
    · exact T.lt_asymm hlt hlt'
  · have hσe_mem : σe ∈ l := hends.elim (fun h ↦ List.mem_of_head? h.1)
      (fun h ↦ List.mem_of_getLast? h.2)
    exact Command.isStructural_iff.mp
      (hchain.isStructural_of_mem (OrderChain.length_ge_two_of_ne hne hends) hσe_mem)
      (hei.trans heo.symm)

private theorem simpleSetNodeStar_convex {T : NodeStructure N} {S : Set (Command N D F E)}
    (hS : IsSimpleSet T S) {a b m : N}
    (ha : a ∈ simpleSetNodeStar S) (hb : b ∈ simpleSetNodeStar S)
    (ham : T.le a m) (hmb : T.le m b) : m ∈ simpleSetNodeStar S := by
  rcases T.le_iff_eq_or_lt.mp ham with rfl | hlt1
  · exact ha
  · rcases T.le_iff_eq_or_lt.mp hmb with rfl | hlt2
    · exact hb
    · obtain ⟨σa, hσa, rfl, hastr⟩ := ha
      obtain ⟨σb, hσb, rfl, hbstr⟩ := hb
      have hne : σa ≠ σb := fun h ↦ T.lt_irrefl _ (congrArg Command.node h ▸ T.lt_trans hlt1 hlt2)
      rcases hS.2 hσa hσb hne with hind | ⟨l, hlS, hchain, hends⟩
      · exfalso
        rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hlt', _⟩
        · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (T.lt_trans hlt1 hlt2))
        · exact Command.isStructural_iff.mp hastr (h1.trans h2.symm)
        · exact Command.isStructural_iff.mp hbstr (h1.trans h2.symm)
        · exact T.lt_asymm (T.lt_trans hlt1 hlt2) hlt'
      · have hl2 := OrderChain.length_ge_two_of_ne hne hends
        rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
        · obtain ⟨ω, hωl, rfl⟩ := hchain.nodes_between hh hl (Or.inl ⟨hlt1, hlt2⟩)
          exact ⟨ω, hlS ω hωl, rfl, hchain.isStructural_of_mem hl2 hωl⟩
        · obtain ⟨ω, hωl, rfl⟩ := hchain.nodes_between hh hl (Or.inr ⟨hlt1, hlt2⟩)
          exact ⟨ω, hlS ω hωl, rfl, hchain.isStructural_of_mem hl2 hωl⟩

private theorem simpleSet_prop_c_aux {T : NodeStructure N} {S : Set (Command N D F E)}
    (hS : IsSimpleSet T S) :
    (∀ r ∈ simpleSetSubtreeRoots T S,
      r ∈ simpleSetSubtreeComp T S r ∧
        (∀ t ∈ simpleSetSubtreeComp T S r, T.le r t) ∧
        (∀ t ∈ simpleSetSubtreeComp T S r, ∀ m : N, T.le r m → T.le m t →
          m ∈ simpleSetSubtreeComp T S r)) ∧
      (∀ r₁ ∈ simpleSetSubtreeRoots T S, ∀ r₂ ∈ simpleSetSubtreeRoots T S,
        r₁ ≠ r₂ → T.IndepNodes r₁ r₂) ∧
      (∀ r₁ ∈ simpleSetSubtreeRoots T S, ∀ r₂ ∈ simpleSetSubtreeRoots T S,
        r₁ ≠ r₂ → Disjoint (simpleSetSubtreeComp T S r₁) (simpleSetSubtreeComp T S r₂)) ∧
      ((⋃ r ∈ simpleSetSubtreeRoots T S, simpleSetSubtreeComp T S r) = simpleSetNodeStar S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    refine ⟨⟨hr.1, T.le_refl r⟩, fun t ht ↦ ht.2, fun t ht m hrm hmt ↦ ?_⟩
    exact ⟨simpleSetNodeStar_convex hS hr.1 ht.1 hrm hmt, hrm⟩
  · intro r₁ hr₁ r₂ hr₂ hne
    rw [T.indepNodes_iff]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · rcases T.le_iff_eq_or_lt.mp hle with heq | hlt
      · exact hne heq
      · exact hr₂.2 r₁ hr₁.1 hlt
    · rcases T.le_iff_eq_or_lt.mp hle with heq | hlt
      · exact hne heq.symm
      · exact hr₁.2 r₂ hr₂.1 hlt
  · intro r₁ hr₁ r₂ hr₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases T.comparable_of_le_of_le ht₁.2 ht₂.2 with hle | hle
    · rcases T.le_iff_eq_or_lt.mp hle with rfl | hlt
      · exact hne rfl
      · exact hr₂.2 r₁ hr₁.1 hlt
    · rcases T.le_iff_eq_or_lt.mp hle with rfl | hlt
      · exact hne rfl
      · exact hr₁.2 r₂ hr₂.1 hlt
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨r, _, hx⟩; exact hx.1
    · intro hx
      induction x using T.wf_lt.induction with
      | h x ih =>
        by_cases hmin : ∀ u ∈ simpleSetNodeStar S, ¬ T.lt u x
        · exact ⟨x, ⟨hx, hmin⟩, hx, T.le_refl x⟩
        · push Not at hmin
          obtain ⟨u, hu, hlt⟩ := hmin
          obtain ⟨r, hr, hru⟩ := ih u hlt hu
          exact ⟨r, hr, hx, T.le_trans hru.2 (T.le_of_lt hlt)⟩

/-- Simple-set proposition (c): for a finite simple set `S`, `N_*` is a disjoint union of
finite subtrees (`IsSubtree`) whose roots are pairwise incomparable (`T.IndepNodes`). -/
theorem simpleSet_prop_c {T : NodeStructure N} {S : Set (Command N D F E)}
    (hS : IsSimpleSet T S) (hfin : S.Finite) :
    (∀ r ∈ simpleSetSubtreeRoots T S, IsSubtree T (simpleSetSubtreeComp T S r) r) ∧
      (∀ r₁ ∈ simpleSetSubtreeRoots T S, ∀ r₂ ∈ simpleSetSubtreeRoots T S,
        r₁ ≠ r₂ → T.IndepNodes r₁ r₂) ∧
      (∀ r₁ ∈ simpleSetSubtreeRoots T S, ∀ r₂ ∈ simpleSetSubtreeRoots T S,
        r₁ ≠ r₂ → Disjoint (simpleSetSubtreeComp T S r₁) (simpleSetSubtreeComp T S r₂)) ∧
      ((⋃ r ∈ simpleSetSubtreeRoots T S, simpleSetSubtreeComp T S r) = simpleSetNodeStar S) := by
  have haux := simpleSet_prop_c_aux hS
  refine ⟨fun r hr ↦ ?_, haux.2.1, haux.2.2.1, haux.2.2.2⟩
  obtain ⟨hr_mem, hle, hconv⟩ := haux.1 r hr
  have hcomp_fin : (simpleSetSubtreeComp T S r).Finite :=
    (hfin.image Command.node).subset fun n hn ↦ by
      obtain ⟨σ, hσ, rfl, _⟩ := hn.1
      exact ⟨σ, hσ, rfl⟩
  exact ⟨hr_mem, hcomp_fin, hle, hconv⟩

/-- Simple-set proposition (d): `σ ≪ τ` in `S` holds only on parent-child nodes in the same
subtree of `N_*`; conversely, commands on parent-child nodes in the same subtree of `N_*` are
`≪`-comparable, and all commands in a subtree of `N_*` have the same direction (`IsUp` or
`IsDown`). -/
theorem simpleSet_prop_d {T : NodeStructure N} {S : Set (Command N D F E)}
    (hS : IsSimpleSet T S) :
    (∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → OrderRel T σ τ →
      (T.parent σ.node = some τ.node ∨ T.parent τ.node = some σ.node) ∧
        ∃ r ∈ simpleSetSubtreeRoots T S,
          σ.node ∈ simpleSetSubtreeComp T S r ∧ τ.node ∈ simpleSetSubtreeComp T S r) ∧
    (∀ r ∈ simpleSetSubtreeRoots T S,
      ∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S →
        σ.node ∈ simpleSetSubtreeComp T S r → τ.node ∈ simpleSetSubtreeComp T S r →
        (T.parent σ.node = some τ.node ∨ T.parent τ.node = some σ.node) →
        OrderRel T σ τ ∨ OrderRel T τ σ) ∧
    (∀ r ∈ simpleSetSubtreeRoots T S,
      (∀ σ ∈ S, σ.node ∈ simpleSetSubtreeComp T S r → σ.IsUp) ∨
        (∀ σ ∈ S, σ.node ∈ simpleSetSubtreeComp T S r → σ.IsDown)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ hσ hτ hord
    have hp : T.parent σ.node = some τ.node ∨ T.parent τ.node = some σ.node :=
      hord.same_direction.elim (fun x ↦ Or.inl x.2.2) (fun x ↦ Or.inr x.2.2)
    have hσ_star : σ.node ∈ simpleSetNodeStar S := ⟨σ, hσ, rfl, hord.isStructural_left⟩
    have hτ_star : τ.node ∈ simpleSetNodeStar S := ⟨τ, hτ, rfl, hord.isStructural_right⟩
    have hcov := (simpleSet_prop_c_aux hS).2.2.2
    have hσ_u : σ.node ∈ (⋃ r ∈ simpleSetSubtreeRoots T S, simpleSetSubtreeComp T S r) := by
      rw [hcov]; exact hσ_star
    simp only [Set.mem_iUnion, exists_prop] at hσ_u
    obtain ⟨r, hr, hσ_comp⟩ := hσ_u
    refine ⟨hp, r, hr, hσ_comp, hτ_star, ?_⟩
    rcases hp with hp1 | hp2
    · exact (T.le_iff_eq_or_lt.mp hσ_comp.2).elim
        (fun h ↦ absurd (h ▸ T.lt_of_parent hp1) (hr.2 τ.node hτ_star))
        (fun hlt ↦ T.le_parent_of_lt hlt hp1)
    · exact T.le_trans hσ_comp.2 (T.le_of_parent hp2)
  · intro r _ σ τ hσ hτ hσc hτc hp
    have hne_node : σ.node ≠ τ.node := hp.elim
      (fun h heq ↦ T.lt_irrefl _ (heq ▸ T.lt_of_parent h))
      (fun h heq ↦ T.lt_irrefl _ (heq ▸ T.lt_of_parent h))
    have hne : σ ≠ τ := fun h ↦ hne_node (congrArg Command.node h)
    obtain ⟨σ', hσ'S, hσ'n, hσ'str⟩ := hσc.1
    obtain ⟨τ', hτ'S, hτ'n, hτ'str⟩ := hτc.1
    obtain rfl := hS.1 hσ hσ'S hσ'n.symm
    obtain rfl := hS.1 hτ hτ'S hτ'n.symm
    have hnind : ¬ Indep T σ τ := by
      intro hind
      rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rcases hp with hp1 | hp2
        · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_parent hp1)
        · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_parent hp2)
      · exact Command.isStructural_iff.mp hσ'str (h1.trans h2.symm)
      · exact Command.isStructural_iff.mp hτ'str (h1.trans h2.symm)
      · exact Command.isStructural_iff.mp hτ'str (h1.trans h2.symm)
      · exact Command.isStructural_iff.mp hσ'str (h1.trans h2.symm)
    rcases hS.2 hσ hτ hne with hind | ⟨l, _, hchain, hends⟩
    · exact absurd hind hnind
    · have hl2 := OrderChain.length_ge_two_of_ne hne hends
      have hdir_match : ∀ {a b : Command N D F E},
          OrderChain T l → l.head? = some a → l.getLast? = some b →
          (T.parent a.node = some b.node ∨ T.parent b.node = some a.node) →
          OrderRel T a b := by
        intro a b hc hh hl hab
        cases l with
        | nil => simp at hl2
        | cons x l' =>
          cases l' with
          | nil => simp at hl2
          | cons y l'' =>
            simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
            rw [orderChain_iff, List.isChain_cons_cons] at hc
            cases l'' with
            | nil =>
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
              subst hl; exact hc.1
            | cons z l''' =>
              exfalso
              have htr := OrderChain.transGen_of_ends
                (orderChain_iff.mpr hc.2) (by simp) rfl (by simpa using hl)
              rcases hc.1.same_direction with ⟨_, hyd, hp1⟩ | ⟨_, hyu, hp1⟩
              · rcases transGen_orderRel_dir htr with ⟨_, _, hlt_by⟩ | ⟨hyu, _, _⟩
                · have hlt_ba := T.lt_trans hlt_by (T.lt_of_parent hp1)
                  rcases hab with hp2 | hp2
                  · exact T.lt_irrefl y.node (Option.some.inj (hp1.symm.trans hp2) ▸ hlt_by)
                  · exact T.lt_asymm hlt_ba (T.lt_of_parent hp2)
                · exact Command.not_isUp_and_isDown y ⟨hyu, hyd⟩
              · rcases transGen_orderRel_dir htr with ⟨hyd, _, _⟩ | ⟨_, _, hlt_yb⟩
                · exact Command.not_isUp_and_isDown y ⟨hyu, hyd⟩
                · have hlt_ab := T.lt_trans (T.lt_of_parent hp1) hlt_yb
                  rcases hab with hp2 | hp2
                  · exact T.lt_asymm hlt_ab (T.lt_of_parent hp2)
                  · exact T.lt_irrefl _
                      (T.lt_of_lt_of_le (T.lt_of_parent hp1) (T.le_parent_of_lt hlt_yb hp2))
      rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
      · exact Or.inl (hdir_match hchain hh hl hp)
      · exact Or.inr (hdir_match hchain hh hl hp.symm)
  · intro r hr
    obtain ⟨σr, hσrS, hσrn, hσrstr⟩ := hr.1
    have hdir : ∀ {σ : Command N D F E}, σ ∈ S → σ.node ∈ simpleSetSubtreeComp T S r →
        (σr.IsUp → σ.IsUp) ∧ (σr.IsDown → σ.IsDown) := by
      intro σ hσ hσc
      rcases T.le_iff_eq_or_lt.mp hσc.2 with heq | hlt
      · obtain rfl := hS.1 hσrS hσ (hσrn.trans heq)
        exact ⟨id, id⟩
      · have hne : σr ≠ σ := fun h ↦ T.lt_irrefl _ (congrArg Command.node h ▸ (hσrn.symm ▸ hlt))
        obtain ⟨σ', hσ'S, hσ'n, hσ'str⟩ := hσc.1
        obtain rfl := hS.1 hσ hσ'S hσ'n.symm
        rcases hS.2 hσrS hσ hne with hind | ⟨l, _, hchain, hends⟩
        · exfalso
          rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hlt', _⟩
          · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (hσrn.symm ▸ hlt))
          · exact Command.isStructural_iff.mp hσrstr (h1.trans h2.symm)
          · exact Command.isStructural_iff.mp hσ'str (h1.trans h2.symm)
          · exact T.lt_asymm (hσrn.symm ▸ hlt) hlt'
        · have hl2 := OrderChain.length_ge_two_of_ne hne hends
          rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
          · rcases transGen_orderRel_dir (hchain.transGen_of_ends hl2 hh hl) with
              ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
            · exact ⟨fun hu ↦ absurd ⟨hu, h1⟩ (Command.not_isUp_and_isDown σr), fun _ ↦ h2⟩
            · exact ⟨fun _ ↦ h2, fun hd ↦ absurd ⟨h1, hd⟩ (Command.not_isUp_and_isDown σr)⟩
          · rcases transGen_orderRel_dir (hchain.transGen_of_ends hl2 hh hl) with
              ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
            · exact ⟨fun hu ↦ absurd ⟨hu, h2⟩ (Command.not_isUp_and_isDown σr), fun _ ↦ h1⟩
            · exact ⟨fun _ ↦ h1, fun hd ↦ absurd ⟨h2, hd⟩ (Command.not_isUp_and_isDown σr)⟩
    rcases Command.isStructural_iff_isUp_or_isDown.mp hσrstr with hu | hd
    · exact Or.inl fun σ hσ hσc ↦ (hdir hσ hσc).1 hu
    · exact Or.inr fun σ hσ hσc ↦ (hdir hσ hσc).2 hd

/-- Simple-set proposition (e): the leaders (`IsSetLeader`) of `S` are precisely the commands on
`N_D ∪ N_E ∪ N_F`, on roots of up-subtrees of `N_*`, and on leaves of down-subtrees of `N_*`. -/
theorem simpleSet_prop_e {T : NodeStructure N} {S : Set (Command N D F E)}
    (hS : IsSimpleSet T S) {σ : Command N D F E} (hσ : σ ∈ S) :
    IsSetLeader T S σ ↔
      σ.node ∈ simpleSetNodeD S ∪ simpleSetNodeE S ∪ simpleSetNodeF S ∨
        ∃ r ∈ simpleSetSubtreeRoots T S, σ.node ∈ simpleSetSubtreeComp T S r ∧
          ((σ.IsUp ∧ σ.node = r) ∨
            (σ.IsDown ∧ ∀ c ∈ simpleSetSubtreeComp T S r, T.parent c ≠ some σ.node)) := by
  have hpart := simpleSet_node_partition hS
  have hmem_part : σ.node ∈ simpleSetNodeD S ∪ simpleSetNodeE S ∪ simpleSetNodeF S ∪
      simpleSetNodeStar S := by
    rw [hpart.1]; exact ⟨σ, hσ, rfl⟩
  rcases hmem_part with htr_node | hstar_node
  · refine ⟨fun _ ↦ Or.inl htr_node, fun _ ↦ ⟨hσ, fun τ _ hord ↦ ?_⟩⟩
    have htr : σ.inType = σ.outType := by
      rcases htr_node with (⟨a, ha, hn, h1, h2⟩ | ⟨a, ha, hn, h1, h2⟩) | ⟨a, ha, hn, h1, h2⟩ <;>
        (obtain rfl := hS.1 hσ ha hn.symm; exact h1.trans h2.symm)
    exact Command.isStructural_iff.mp hord.isStructural_right htr
  · have haux := simpleSet_prop_c_aux hS
    have hcov := haux.2.2.2
    have hσ_u : σ.node ∈ (⋃ r ∈ simpleSetSubtreeRoots T S, simpleSetSubtreeComp T S r) := by
      rw [hcov]; exact hstar_node
    simp only [Set.mem_iUnion, exists_prop] at hσ_u
    obtain ⟨r, hr, hσc⟩ := hσ_u
    have hnot_tr : σ.node ∉ simpleSetNodeD S ∪ simpleSetNodeE S ∪ simpleSetNodeF S := by
      intro htr
      rcases htr with (h | h) | h
      · exact Set.disjoint_left.mp hpart.2.2.2.1 h hstar_node
      · exact Set.disjoint_left.mp hpart.2.2.2.2.2.1 h hstar_node
      · exact Set.disjoint_left.mp hpart.2.2.2.2.2.2 h hstar_node
    have hstr : σ.IsStructural := by
      obtain ⟨σ', hσ'S, hσ'n, hσ'str⟩ := hstar_node
      obtain rfl := hS.1 hσ hσ'S hσ'n.symm; exact hσ'str
    constructor
    · intro hlead
      right
      refine ⟨r, hr, hσc, ?_⟩
      rcases Command.isStructural_iff_isUp_or_isDown.mp hstr with hu | hd
      · left; refine ⟨hu, ?_⟩
        by_contra hne_r
        have hlt : T.lt r σ.node :=
          (T.le_iff_eq_or_lt.mp hσc.2).elim (fun h ↦ absurd h.symm hne_r) id
        have hp_ne : T.parent σ.node ≠ none := fun hnone ↦
          hne_r ((T.isRoot_iff_minimal σ.node).mp (T.isRoot_iff.mpr hnone) r (T.le_of_lt hlt)).symm
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp_ne
        have hp_comp : p ∈ simpleSetSubtreeComp T S r :=
          (haux.1 r hr).2.2 σ.node hσc p
            (T.le_parent_of_lt hlt hp) (T.le_of_parent hp)
        obtain ⟨τ, hτS, hτn, _⟩ := hp_comp.1
        rcases (simpleSet_prop_d hS).2.1 r hr hτS hσ (hτn.symm ▸ hp_comp) hσc
          (Or.inr (hτn.symm ▸ hp)) with hτσ | hστ
        · exact hlead.2 τ hτS hτσ
        · rcases hστ.same_direction with ⟨hσd, _, _⟩ | ⟨_, _, hp'⟩
          · exact Command.not_isUp_and_isDown σ ⟨hu, hσd⟩
          · rw [hτn] at hp'
            exact T.lt_irrefl p (T.lt_trans (T.lt_of_parent hp) (T.lt_of_parent hp'))
      · right; refine ⟨hd, fun c hc hpc ↦ ?_⟩
        obtain ⟨τ, hτS, hτn, _⟩ := hc.1
        rcases (simpleSet_prop_d hS).2.1 r hr hτS hσ (hτn.symm ▸ hc) hσc
          (Or.inl (hτn.symm ▸ hpc)) with hτσ | hστ
        · exact hlead.2 τ hτS hτσ
        · rcases hστ.same_direction with ⟨_, _, hp'⟩ | ⟨hσu, _, _⟩
          · rw [hτn] at hp'
            exact T.lt_irrefl σ.node (T.lt_trans (T.lt_of_parent hpc) (T.lt_of_parent hp'))
          · exact Command.not_isUp_and_isDown σ ⟨hσu, hd⟩
    · rintro (htr | ⟨r', hr', hσc', hcase⟩)
      · exact absurd htr hnot_tr
      · obtain rfl : r' = r := by
          by_contra hne
          exact Set.disjoint_left.mp (haux.2.2.1 r' hr' r hr hne) hσc' hσc
        refine ⟨hσ, fun τ hτS hord ↦ ?_⟩
        rcases hcase with ⟨hu, rfl⟩ | ⟨hd, hleaf⟩
        · rcases hord.same_direction with ⟨_, hσd, _⟩ | ⟨_, _, hp⟩
          · exact Command.not_isUp_and_isDown σ ⟨hu, hσd⟩
          · exact hr.2 τ.node ⟨τ, hτS, rfl, hord.isStructural_left⟩ (T.lt_of_parent hp)
        · rcases hord.same_direction with ⟨_, _, hp⟩ | ⟨_, hσu, _⟩
          · exact hleaf τ.node
              ⟨⟨τ, hτS, rfl, hord.isStructural_left⟩, T.le_trans hσc.2 (T.le_of_parent hp)⟩ hp
          · exact Command.not_isUp_and_isDown σ ⟨hσu, hd⟩

end SimpleSets

end

end Papers.arxiv_2110_06313
