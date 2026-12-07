module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, Ignacio M. Pelayo, "Metric dimension on sparse graphs and its applications to zero
   forcing sets", arXiv:2111.07845, https://arxiv.org/abs/2111.07845. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.CycleRankConjecture
public import Papers.arxiv_2111_07845.LowerBoundDefs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Papers.arxiv_2111_07845.CactusZeroForcing
import Papers.arxiv_2111_07845.LowerBoundEdge
import Papers.arxiv_2111_07845.TreeBasis
import Papers.arxiv_2111_07845.TreeZeroForcing
import Papers.arxiv_2111_07845.ZeroForcingCycles

/-!
# Spanning-Tree Monotonicity of `lowerBoundL`, Open Questions, and Tightness Witness `G_2`

Proves spanning-tree monotonicity `lowerBoundL G ≤ lowerBoundL T` for any `T ≤ G` with `T.IsTree`,
states the open questions `QuestionDimLeLowerBoundAddTwoCycleRank` and
`QuestionDimLeSpanningTreeAddCycleRank` (`arXiv:2111.07845v2`), proves that
`QuestionDimLeSpanningTreeAddCycleRank` implies `SimpleGraph.CycleRankConjecture`, and evaluates
all graph parameters on the 9-vertex bouquet cactus `c4BouquetTwoGraph` (`G_2`) and its spanning
tree `c4BouquetTwoSpanningTree` under standard Lean axioms.

## Main declarations

* `lowerBoundL_le_of_isTree_le`, `lowerBoundL_le_metricDim_of_isTree_le`,
  `lowerBoundL_le_spanningTree`, `lowerBoundL_le_spanningTree_metricDim`,
  `metricDim_le_of_isTree_le_of_le_lowerBoundL_add`,
  `metricDim_le_spanningTree_add_of_le_lowerBoundL_add`.
* `QuestionDimLeLowerBoundAddTwoCycleRank`, `QuestionDimLeSpanningTreeAddCycleRank`,
  `questionDimLeSpanningTreeAddCycleRank_imp_cycleRankConjecture`.
* `c4BouquetTwoGraph`, `c4BouquetTwoGraph_connected`, `c4BouquetTwoGraph_isCactus`,
  `c4BouquetTwoGraph_cyclomaticNumber`, `c4BouquetTwoGraph_lowerBoundL`,
  `c4BouquetTwoGraph_metricDim`, `c4BouquetTwoGraph_zeroForcingNumber`,
  `c4BouquetTwoSpanningTree`, `c4BouquetTwoSpanningTree_metricDim`,
  `c4BouquetTwoGraph_tightness_witness`.

## Source correspondence

* `main.tex` lines 142, 379–381 (`arXiv:2111.07845v2`): `lowerBoundL_le_of_isTree_le`,
  `lowerBoundL_le_spanningTree`, `lowerBoundL_le_spanningTree_metricDim`.
* Question `` (`main.tex` lines 157–159):
  `QuestionDimLeLowerBoundAddTwoCycleRank`.
* Question `` (`main.tex` lines 166–168):
  `QuestionDimLeSpanningTreeAddCycleRank`,
  `questionDimLeSpanningTreeAddCycleRank_imp_cycleRankConjecture`.
* Tightness witness `G_2` (`main.tex` lines 155, 163, 199, Figure ``):
  `c4BouquetTwoGraph`, `c4BouquetTwoSpanningTree`, and `c4BouquetTwoGraph_tightness_witness`.

## Formalization Notes

None (`[Nontrivial V]` guards `lowerBoundL_le_spanningTree_metricDim` against `P_1`).
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Spanning-Tree Monotonicity of `lowerBoundL` -/

section SpanningTreeMonotonicity

variable {V : Type*}

private lemma connected_of_connected_le {G H : SimpleGraph V} (hG : G.Connected) (hGH : G ≤ H) :
    H.Connected :=
  let _ : Nonempty V := hG.nonempty; ⟨fun u v ↦ (hG.preconnected u v).mono hGH⟩

private lemma not_isBridge_of_connected_deleteEdge {H : SimpleGraph V} {e : Sym2 V}
    (hconn : (H.deleteEdges {e}).Connected) : ¬ H.IsBridge e := by
  induction e using Sym2.ind with | _ u v => exact fun hbr ↦ (isBridge_iff.mp hbr) (hconn u v)

private lemma not_isAcyclic_of_mem_edgeSet_not_isBridge {H : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ H.edgeSet) (hnb : ¬ H.IsBridge e) : ¬ H.IsAcyclic := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : H.Adj u v := he
    obtain ⟨r, hr⟩ := (not_not.mp (isBridge_iff.not.mp hnb)).exists_isPath
    let rH : H.Walk u v := r.mapLe (deleteEdges_le _)
    have he_not : s(u, v) ∉ rH.edges := fun hm ↦ by
      have hs := r.edges_subset_edgeSet (Walk.edges_mapLe_eq_edges _ _ ▸ hm)
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hs; exact hs.2 rfl
    exact fun hAcyc ↦ hAcyc _ ((Walk.cons_isCycle_iff rH.reverse hadj).mpr
      ⟨(hr.mapLe _).reverse, by simpa [Walk.edges_reverse] using he_not⟩)

private lemma lowerBoundL_congr [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) : lowerBoundL G = lowerBoundL H :=
  iso_lowerBoundL_eq ⟨Equiv.refl V, fun {a b} ↦ by simp [h]⟩

/-- Removing non-bridge edges down to any spanning tree `T ≤ G` never decreases `lowerBoundL`:
`lowerBoundL G ≤ lowerBoundL T`. -/
theorem lowerBoundL_le_of_isTree_le [Fintype V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hTG : T ≤ G) (hT : T.IsTree) :
    lowerBoundL G ≤ lowerBoundL T := by
  have hrec : ∀ (n : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      T ≤ H → (H.edgeSet \ T.edgeSet).ncard = n → lowerBoundL H ≤ lowerBoundL T := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro H _ hTH hcard
      by_cases hne : (H.edgeSet \ T.edgeSet).Nonempty
      · obtain ⟨e, heH, heT⟩ := hne
        have hTH' : T ≤ H.deleteEdges {e} := fun u v hadj ↦
          deleteEdges_adj.mpr ⟨hTH hadj, fun heq ↦ heT (heq ▸ hadj)⟩
        have hconnH : H.Connected := connected_of_connected_le hT.connected hTH
        have hnb : ¬ H.IsBridge e :=
          not_isBridge_of_connected_deleteEdge (connected_of_connected_le hT.connected hTH')
        have hcyc : ¬ H.IsAcyclic := not_isAcyclic_of_mem_edgeSet_not_isBridge heH hnb
        let _ : DecidableRel (H.deleteEdges {e}).Adj := Classical.decRel _
        have hstep := lowerBoundL_le_deleteEdge hconnH hcyc heH hnb
        have hss : (H.deleteEdges {e}).edgeSet \ T.edgeSet ⊂ H.edgeSet \ T.edgeSet := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · rw [edgeSet_deleteEdges] at hx; exact ⟨hx.1.1, hx.2⟩
          · have hmem : e ∈ (H.deleteEdges {e}).edgeSet \ T.edgeSet := heq.symm ▸ ⟨heH, heT⟩
            rw [edgeSet_deleteEdges] at hmem; exact hmem.1.2 (Set.mem_singleton e)
        have hlt : ((H.deleteEdges {e}).edgeSet \ T.edgeSet).ncard < n :=
          hcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _)
        exact hstep.trans (ih _ hlt (H.deleteEdges {e}) hTH' rfl)
      · have hsub : H.edgeSet ⊆ T.edgeSet := fun e he ↦ by_contra fun heT ↦ hne ⟨e, he, heT⟩
        exact (lowerBoundL_congr (le_antisymm (edgeSet_subset_edgeSet.mp hsub) hTH)).le
  exact hrec (G.edgeSet \ T.edgeSet).ncard G hTG rfl

/-- On a nontrivial finite vertex type, `lowerBoundL G ≤ T.metricDim` for every spanning tree
`T ≤ G`. -/
theorem lowerBoundL_le_metricDim_of_isTree_le [Fintype V] [Nontrivial V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] (hTG : T ≤ G) (hT : T.IsTree) : lowerBoundL G ≤ T.metricDim := by
  let _ : DecidableRel T.Adj := Classical.decRel _
  rw [isTree_metricDim_eq_lowerBoundL hT]; exact lowerBoundL_le_of_isTree_le hTG hT

/-- Bundled `SimpleGraph.SpanningTree` form of `lowerBoundL` monotonicity:
`lowerBoundL G ≤ lowerBoundL T.toSimpleGraph`. -/
theorem lowerBoundL_le_spanningTree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : G.SpanningTree) [DecidableRel T.toSimpleGraph.Adj] :
    lowerBoundL G ≤ lowerBoundL T.toSimpleGraph :=
  lowerBoundL_le_of_isTree_le T.le T.isTree

/-- On a nontrivial finite vertex type, `lowerBoundL G ≤ T.toSimpleGraph.metricDim` for every
bundled spanning tree `T : G.SpanningTree`. -/
theorem lowerBoundL_le_spanningTree_metricDim [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (T : G.SpanningTree) : lowerBoundL G ≤ T.toSimpleGraph.metricDim :=
  lowerBoundL_le_metricDim_of_isTree_le T.le T.isTree

/-- Any additive upper bound `G.metricDim ≤ lowerBoundL G + k` transfers unconditionally (without
requiring `[Nontrivial V]`) to `G.metricDim ≤ T.metricDim + k` for every spanning tree `T ≤ G`. -/
theorem metricDim_le_of_isTree_le_of_le_lowerBoundL_add [Fintype V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hbound : G.metricDim ≤ lowerBoundL G + k)
    (hTG : T ≤ G) (hT : T.IsTree) : G.metricDim ≤ T.metricDim + k := by
  by_cases hnt : Nontrivial V
  · have hle := lowerBoundL_le_metricDim_of_isTree_le hTG hT; omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hgen : G.IsMetricGenerator ((∅ : Finset V) : Set V) := fun x y hxy ↦
      (hxy (Subsingleton.elim x y)).elim
    exact ((metricDim_le_of_isMetricGenerator hgen).trans_eq Finset.card_empty).trans
      (Nat.zero_le _)

/-- Bundled `SimpleGraph.SpanningTree` transfer from `G.metricDim ≤ lowerBoundL G + k` to
`G.metricDim ≤ T.toSimpleGraph.metricDim + k`. -/
theorem metricDim_le_spanningTree_add_of_le_lowerBoundL_add [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hbound : G.metricDim ≤ lowerBoundL G + k)
    (T : G.SpanningTree) : G.metricDim ≤ T.toSimpleGraph.metricDim + k :=
  metricDim_le_of_isTree_le_of_le_lowerBoundL_add hbound T.le T.isTree

end SpanningTreeMonotonicity

/-! ### 2. Open Questions and Implications -/

section OpenQuestions

/-- Open question asking whether every finite connected simple graph `G` satisfies
`G.metricDim ≤ lowerBoundL G + 2 * G.cyclomaticNumber`. -/
def QuestionDimLeLowerBoundAddTwoCycleRank : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → G.metricDim ≤ lowerBoundL G + 2 * G.cyclomaticNumber

/-- Definitional expansion of `QuestionDimLeLowerBoundAddTwoCycleRank`. -/
theorem questionDimLeLowerBoundAddTwoCycleRank_def :
    QuestionDimLeLowerBoundAddTwoCycleRank =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → G.metricDim ≤ lowerBoundL G + 2 * G.cyclomaticNumber) := by rfl

/-- Logical characterization of `QuestionDimLeLowerBoundAddTwoCycleRank`. -/
@[simp]
theorem questionDimLeLowerBoundAddTwoCycleRank_iff :
    QuestionDimLeLowerBoundAddTwoCycleRank ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → G.metricDim ≤ lowerBoundL G + 2 * G.cyclomaticNumber := by rfl

/-- Universe-polymorphic specialization of `QuestionDimLeLowerBoundAddTwoCycleRank` to any finite
connected simple graph `G` on `[Fintype V]`. -/
theorem QuestionDimLeLowerBoundAddTwoCycleRank.bound
    (hq : QuestionDimLeLowerBoundAddTwoCycleRank) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    G.metricDim ≤ lowerBoundL G + 2 * G.cyclomaticNumber := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let φ : G' ≃g G := ⟨e.symm, fun {a b} ↦ Iff.rfl⟩
  let _ : DecidableRel G'.Adj := Classical.decRel _
  have hbound := questionDimLeLowerBoundAddTwoCycleRank_iff.mp hq (Fintype.card V) G'
    (φ.connected_iff.mpr hG)
  rwa [φ.metricDim_eq, iso_lowerBoundL_eq φ, φ.cyclomaticNumber_eq] at hbound

/-- Equivalence between `QuestionDimLeLowerBoundAddTwoCycleRank` (formulated over `Fin n`) and the
universally quantified inequality over arbitrary finite vertex types `V : Type u`. -/
theorem questionDimLeLowerBoundAddTwoCycleRank_iff_forall_fintype.{u} :
    QuestionDimLeLowerBoundAddTwoCycleRank ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → G.metricDim ≤ lowerBoundL G + 2 * G.cyclomaticNumber := by
  refine ⟨fun h {V} _ G _ hG ↦ h.bound G hG,
    fun h ↦ questionDimLeLowerBoundAddTwoCycleRank_iff.mpr fun n G _ hG ↦ ?_⟩
  classical
  let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
  let φ : G' ≃g G := ⟨Equiv.ulift, fun {a b} ↦ Iff.rfl⟩
  let _ : DecidableRel G'.Adj := Classical.decRel _
  have hbound := h G' (φ.connected_iff.mpr hG)
  rwa [φ.metricDim_eq, iso_lowerBoundL_eq φ, φ.cyclomaticNumber_eq] at hbound

/-- Open question asking whether for every finite simple graph `G` and every spanning tree
`T : G.SpanningTree`, `G.metricDim ≤ T.toSimpleGraph.metricDim + G.cyclomaticNumber`. -/
def QuestionDimLeSpanningTreeAddCycleRank : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (T : G.SpanningTree),
    G.metricDim ≤ T.toSimpleGraph.metricDim + G.cyclomaticNumber

/-- Definitional expansion of `QuestionDimLeSpanningTreeAddCycleRank`. -/
theorem questionDimLeSpanningTreeAddCycleRank_def :
    QuestionDimLeSpanningTreeAddCycleRank =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (T : G.SpanningTree),
        G.metricDim ≤ T.toSimpleGraph.metricDim + G.cyclomaticNumber) := by rfl

/-- Logical characterization of `QuestionDimLeSpanningTreeAddCycleRank`. -/
@[simp]
theorem questionDimLeSpanningTreeAddCycleRank_iff :
    QuestionDimLeSpanningTreeAddCycleRank ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (T : G.SpanningTree),
        G.metricDim ≤ T.toSimpleGraph.metricDim + G.cyclomaticNumber := by rfl

private lemma iso_isTree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.IsTree ↔ H.IsTree :=
  ⟨fun ⟨hc, ha⟩ ↦ ⟨φ.connected_iff.mp hc, fun _ c hcw ↦ ha (c.map φ.symm.toHom)
      (hcw.map φ.symm.injective)⟩,
   fun ⟨hc, ha⟩ ↦ ⟨φ.connected_iff.mpr hc, fun _ c hcv ↦ ha (c.map φ.toHom)
      (hcv.map φ.injective)⟩⟩

/-- Universe-polymorphic specialization of `QuestionDimLeSpanningTreeAddCycleRank` to any bundled
spanning tree `T : G.SpanningTree` on an arbitrary finite vertex type `V`. -/
theorem QuestionDimLeSpanningTreeAddCycleRank.bound
    (hq : QuestionDimLeSpanningTreeAddCycleRank) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (T : G.SpanningTree) :
    G.metricDim ≤ T.toSimpleGraph.metricDim + G.cyclomaticNumber := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.toSimpleGraph.comap e.symm
  let φ : G' ≃g G := ⟨e.symm, fun {a b} ↦ Iff.rfl⟩
  let ψ : T' ≃g T.toSimpleGraph := ⟨e.symm, fun {a b} ↦ Iff.rfl⟩
  let _ : Fintype G'.edgeSet := Fintype.ofFinite G'.edgeSet
  have hbound := questionDimLeSpanningTreeAddCycleRank_iff.mp hq (Fintype.card V) G'
    ⟨T', fun _ _ h ↦ T.le h, (iso_isTree_iff ψ).mpr T.isTree⟩
  rwa [φ.metricDim_eq, ψ.metricDim_eq, φ.cyclomaticNumber_eq] at hbound

/-- Unbundled spanning-tree specialization of `QuestionDimLeSpanningTreeAddCycleRank` to `T ≤ G`
with `T.IsTree`. -/
theorem QuestionDimLeSpanningTreeAddCycleRank.bound_of_isTree_le
    (hq : QuestionDimLeSpanningTreeAddCycleRank) {V : Type*} [Fintype V]
    {G T : SimpleGraph V} [Fintype G.edgeSet] (hTG : T ≤ G) (hT : T.IsTree) :
    G.metricDim ≤ T.metricDim + G.cyclomaticNumber :=
  hq.bound G ⟨T, hTG, hT⟩

/-- Equivalence between `QuestionDimLeSpanningTreeAddCycleRank` (formulated over `Fin n`) and the
universally quantified inequality over bundled spanning trees on `V : Type u`. -/
theorem questionDimLeSpanningTreeAddCycleRank_iff_forall_fintype.{u} :
    QuestionDimLeSpanningTreeAddCycleRank ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (T : G.SpanningTree),
        G.metricDim ≤ T.toSimpleGraph.metricDim + G.cyclomaticNumber := by
  refine ⟨fun h {V} _ G _ T ↦ h.bound G T,
    fun h ↦ questionDimLeSpanningTreeAddCycleRank_iff.mpr fun n G _ T ↦ ?_⟩
  classical
  let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
  let T' : SimpleGraph (ULift.{u} (Fin n)) := T.toSimpleGraph.comap Equiv.ulift
  let φ : G' ≃g G := ⟨Equiv.ulift, fun {a b} ↦ Iff.rfl⟩
  let ψ : T' ≃g T.toSimpleGraph := ⟨Equiv.ulift, fun {a b} ↦ Iff.rfl⟩
  let _ : Fintype G'.edgeSet := Fintype.ofFinite G'.edgeSet
  have hbound := h G' ⟨T', fun _ _ hT ↦ T.le hT, (iso_isTree_iff ψ).mpr T.isTree⟩
  rwa [φ.metricDim_eq, ψ.metricDim_eq, φ.cyclomaticNumber_eq] at hbound

/-- Equivalence between `QuestionDimLeSpanningTreeAddCycleRank` and the unbundled spanning-tree
inequality `T ≤ G → T.IsTree → G.metricDim ≤ T.metricDim + G.cyclomaticNumber` on `V : Type u`. -/
theorem questionDimLeSpanningTreeAddCycleRank_iff_forall_isTree_le.{u} :
    QuestionDimLeSpanningTreeAddCycleRank ↔
      ∀ {V : Type u} [Fintype V] {G T : SimpleGraph V} [Fintype G.edgeSet],
        T ≤ G → T.IsTree → G.metricDim ≤ T.metricDim + G.cyclomaticNumber := by
  rw [questionDimLeSpanningTreeAddCycleRank_iff_forall_fintype.{u}]
  exact ⟨fun h {V} _ {G T} _ hTG hT ↦ h G ⟨T, hTG, hT⟩, fun h {V} _ G _ T ↦ h T.le T.isTree⟩

/-- An affirmative answer to `QuestionDimLeSpanningTreeAddCycleRank` implies the Eroh–Kang–Yi
`SimpleGraph.CycleRankConjecture`: every finite connected simple graph `G` admits a spanning tree
`T ≤ G` with `T.zeroForcingNumber ≤ G.zeroForcingNumber`, and `T.metricDim ≤ T.zeroForcingNumber`
on every finite tree `T`. -/
theorem questionDimLeSpanningTreeAddCycleRank_imp_cycleRankConjecture
    (hq : QuestionDimLeSpanningTreeAddCycleRank) : SimpleGraph.CycleRankConjecture := by
  rw [cycleRankConjecture_iff]; intro n G _ hG
  obtain ⟨T, hTG, hTtree, hTZ⟩ := exists_spanningTree_zeroForcingNumber_le hG
  have hdim := hq.bound_of_isTree_le hTG hTtree
  have htree := isTree_metricDim_le_zeroForcingNumber hTtree
  omega

end OpenQuestions

/-! ### 3. Tightness Witness `c4BouquetTwoGraph` (`G_2`, `c = 2`) -/

section TightnessWitness

/-- The 9-vertex cactus graph `c4BouquetTwoGraph` on `Fin 9` obtained by gluing two 4-cycles
`1 - 3 - 4 - 5 - 1` and `1 - 6 - 7 - 8 - 1` onto the central vertex `1` of the 3-vertex path
`0 - 1 - 2`. -/
def c4BouquetTwoGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    (match u.val, v.val with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 1 | 1, 5 => true
      | 1, 6 | 6, 1 | 6, 7 | 7, 6 | 7, 8 | 8, 7 | 8, 1 | 1, 8 => true
      | _, _ => false) = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Decidable adjacency relation on `c4BouquetTwoGraph`. -/
instance instDecidableRelC4BouquetTwoGraphAdj : DecidableRel c4BouquetTwoGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable <|
    (match u.val, v.val with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 1 | 1, 5 => true
      | 1, 6 | 6, 1 | 6, 7 | 7, 6 | 7, 8 | 8, 7 | 8, 1 | 1, 8 => true
      | _, _ => false) = true

/-- Explicit unordered-edge characterization of adjacency in `c4BouquetTwoGraph`. -/
@[simp]
theorem c4BouquetTwoGraph_adj_iff {u v : Fin 9} :
    c4BouquetTwoGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(4, 5), s(5, 1),
        s(1, 6), s(6, 7), s(7, 8), s(8, 1)} : Finset (Sym2 (Fin 9))) := by
  fin_cases u <;> fin_cases v <;> decide

/-- `c4BouquetTwoGraph` is connected. -/
theorem c4BouquetTwoGraph_connected : c4BouquetTwoGraph.Connected := by
  have hstep : ∀ u : Fin 9, u = 1 ∨ c4BouquetTwoGraph.Adj u 1 ∨
      ∃ w : Fin 9, c4BouquetTwoGraph.Adj u w ∧ c4BouquetTwoGraph.Adj w 1 := by decide
  have h1 : ∀ u : Fin 9, c4BouquetTwoGraph.Reachable u 1 := fun u ↦
    (hstep u).elim (fun h ↦ h ▸ .rfl)
      (·.elim Adj.reachable fun ⟨_, hw1, hw2⟩ ↦ hw1.reachable.trans hw2.reachable)
  exact { preconnected := fun u v ↦ (h1 u).trans (h1 v).symm, nonempty := ⟨1⟩ }

/-- `c4BouquetTwoGraph` has cyclomatic number `2`. -/
theorem c4BouquetTwoGraph_cyclomaticNumber : c4BouquetTwoGraph.cyclomaticNumber = 2 := by
  rw [c4BouquetTwoGraph_connected.cyclomaticNumber_eq]
  have hcard : c4BouquetTwoGraph.edgeFinset.card = 10 := by decide
  rw [hcard, Fintype.card_fin]

private lemma c4_cycle_step {γ : c4BouquetTwoGraph.SimpleCycle} {v a : Fin 9}
    (h : s(v, a) ∈ γ.edges) :
    ∃ b : Fin 9, b ≠ a ∧ c4BouquetTwoGraph.Adj v b ∧ s(v, b) ∈ γ.edges := by
  have h2 : 1 < (γ.edges.filter fun e ↦ v ∈ e).card := by
    rw [γ.card_edges_incident_of_mem ⟨s(v, a), h, Sym2.mem_mk_left v a⟩]; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h2
  obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₁).2
  obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₂).2
  by_cases hw₁ : w₁ = a
  · exact ⟨w₂, fun h' ↦ hne (by simp [hw₁, h']),
      γ.edges_subset_edgeSet (Finset.mem_filter.mp he₂).1, (Finset.mem_filter.mp he₂).1⟩
  · exact ⟨w₁, hw₁, γ.edges_subset_edgeSet (Finset.mem_filter.mp he₁).1,
      (Finset.mem_filter.mp he₁).1⟩

private lemma c4_cycle_forced {γ : c4BouquetTwoGraph.SimpleCycle} {v a c : Fin 9}
    (huniq : ∀ b : Fin 9, b ≠ a → c4BouquetTwoGraph.Adj v b → b = c)
    (h : s(v, a) ∈ γ.edges) : s(v, c) ∈ γ.edges :=
  let ⟨b, hba, hadj, hb⟩ := c4_cycle_step h; huniq b hba hadj ▸ hb

private lemma c4_petal_subset {γ : c4BouquetTwoGraph.SimpleCycle} {a b c : Fin 9}
    (ha1 : ∀ w, w ≠ 1 → c4BouquetTwoGraph.Adj a w → w = b)
    (hab : ∀ w, w ≠ b → c4BouquetTwoGraph.Adj a w → w = 1)
    (hba : ∀ w, w ≠ a → c4BouquetTwoGraph.Adj b w → w = c)
    (hbc : ∀ w, w ≠ c → c4BouquetTwoGraph.Adj b w → w = a)
    (hcb : ∀ w, w ≠ b → c4BouquetTwoGraph.Adj c w → w = 1)
    (hc1 : ∀ w, w ≠ 1 → c4BouquetTwoGraph.Adj c w → w = b)
    {e : Sym2 (Fin 9)} (heP : e ∈ ({s(1, a), s(a, b), s(b, c), s(c, 1)} : Finset (Sym2 (Fin 9))))
    (heγ : e ∈ γ.edges) :
    ({s(1, a), s(a, b), s(b, c), s(c, 1)} : Finset (Sym2 (Fin 9))) ⊆ γ.edges := by
  have h1a_ab : s(1, a) ∈ γ.edges ↔ s(a, b) ∈ γ.edges :=
    ⟨fun h ↦ c4_cycle_forced ha1 (Sym2.eq_swap ▸ h), fun h ↦ Sym2.eq_swap ▸ c4_cycle_forced hab h⟩
  have hab_bc : s(a, b) ∈ γ.edges ↔ s(b, c) ∈ γ.edges :=
    ⟨fun h ↦ c4_cycle_forced hba (Sym2.eq_swap ▸ h), fun h ↦ Sym2.eq_swap ▸ c4_cycle_forced hbc h⟩
  have hbc_c1 : s(b, c) ∈ γ.edges ↔ s(c, 1) ∈ γ.edges :=
    ⟨fun h ↦ c4_cycle_forced hcb (Sym2.eq_swap ▸ h), fun h ↦ Sym2.eq_swap ▸ c4_cycle_forced hc1 h⟩
  have h1a : s(1, a) ∈ γ.edges := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at heP
    rcases heP with rfl | rfl | rfl | rfl
    · exact heγ
    · exact h1a_ab.mpr heγ
    · exact h1a_ab.mpr (hab_bc.mpr heγ)
    · exact h1a_ab.mpr (hab_bc.mpr (hbc_c1.mpr heγ))
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact h1a
  · exact h1a_ab.mp h1a
  · exact hab_bc.mp (h1a_ab.mp h1a)
  · exact hbc_c1.mp (hab_bc.mp (h1a_ab.mp h1a))

private lemma c4BouquetTwoGraph_simpleCycle_edges_eq (γ : c4BouquetTwoGraph.SimpleCycle) :
    γ.edges = {s(1, 3), s(3, 4), s(4, 5), s(5, 1)} ∨
      γ.edges = {s(1, 6), s(6, 7), s(7, 8), s(8, 1)} := by
  let E₁ : Finset (Sym2 (Fin 9)) := {s(1, 3), s(3, 4), s(4, 5), s(5, 1)}
  let E₂ : Finset (Sym2 (Fin 9)) := {s(1, 6), s(6, 7), s(7, 8), s(8, 1)}
  have hd0 : ∀ b : Fin 9, c4BouquetTwoGraph.Adj 0 b → b = 1 := by decide
  have hd2 : ∀ b : Fin 9, c4BouquetTwoGraph.Adj 2 b → b = 1 := by decide
  have hn01 : s(0, 1) ∉ γ.edges := fun h ↦
    let ⟨b, hb1, hadj, _⟩ := c4_cycle_step h; hb1 (hd0 b hadj)
  have hn12 : s(1, 2) ∉ γ.edges := fun h ↦
    let ⟨b, hb1, hadj, _⟩ := c4_cycle_step (Sym2.eq_swap ▸ h); hb1 (hd2 b hadj)
  have hE₁ : ∀ {e}, e ∈ E₁ → e ∈ γ.edges → E₁ ⊆ γ.edges :=
    c4_petal_subset (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hE₂ : ∀ {e}, e ∈ E₂ → e ∈ γ.edges → E₂ ⊆ γ.edges :=
    c4_petal_subset (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot_both : ¬ (E₁ ⊆ γ.edges ∧ E₂ ⊆ γ.edges) := by
    rintro ⟨hs1, hs2⟩
    have h2 : (γ.edges.filter fun e ↦ (1 : Fin 9) ∈ e).card = 2 :=
      γ.card_edges_incident_of_mem ⟨s(1, 3), hs1 (by decide), Sym2.mem_mk_left 1 3⟩
    have hsub4 : ({s(1, 3), s(5, 1), s(1, 6), s(8, 1)} : Finset (Sym2 (Fin 9))) ⊆
        γ.edges.filter (fun e ↦ (1 : Fin 9) ∈ e) := fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hs1 (by decide), Sym2.mem_mk_left 1 3⟩
      · exact Finset.mem_filter.mpr ⟨hs1 (by decide), Sym2.mem_mk_right 5 1⟩
      · exact Finset.mem_filter.mpr ⟨hs2 (by decide), Sym2.mem_mk_left 1 6⟩
      · exact Finset.mem_filter.mpr ⟨hs2 (by decide), Sym2.mem_mk_right 8 1⟩
    have hcard4 : ({s(1, 3), s(5, 1), s(1, 6), s(8, 1)} : Finset (Sym2 (Fin 9))).card = 4 := by
      decide
    have hle := Finset.card_le_card hsub4; omega
  have hadj_part : ∀ a b : Fin 9, c4BouquetTwoGraph.Adj a b →
      s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) ∈ E₁ ∨ s(a, b) ∈ E₂ := by decide
  have hpart : ∀ {e}, e ∈ γ.edges → e ∈ E₁ ∨ e ∈ E₂ := fun {e} he ↦ by
    have hs := γ.edges_subset_edgeSet he
    induction e using Sym2.ind with | _ a b =>
      exact (hadj_part a b hs).elim (fun h ↦ (hn01 (h ▸ he)).elim)
        (·.elim (fun h ↦ (hn12 (h ▸ he)).elim) id)
  have hpos : 0 < γ.edges.card := by
    have := γ.three_le_length; rw [SimpleCycle.length_def] at this; omega
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
  rcases hpart he₀ with he₀1 | he₀2
  · have hs1 := hE₁ he₀1 he₀
    exact Or.inl <| Finset.Subset.antisymm
      (fun e he ↦ (hpart he).elim id fun he2 ↦ (hnot_both ⟨hs1, hE₂ he2 he⟩).elim) hs1
  · have hs2 := hE₂ he₀2 he₀
    exact Or.inr <| Finset.Subset.antisymm
      (fun e he ↦ (hpart he).elim (fun he1 ↦ (hnot_both ⟨hE₁ he1 he, hs2⟩).elim) id) hs2

/-- `c4BouquetTwoGraph` is a cactus graph. -/
theorem c4BouquetTwoGraph_isCactus : c4BouquetTwoGraph.IsCactus := by
  refine isCactus_iff_connected_and_hasEdgeDisjointCycles.mpr
    ⟨c4BouquetTwoGraph_connected, hasEdgeDisjointCycles_iff.mpr fun γ₁ γ₂ e he₁ he₂ ↦ ?_⟩
  apply SimpleCycle.ext
  have hdisj : Disjoint ({s(1, 3), s(3, 4), s(4, 5), s(5, 1)} : Finset (Sym2 (Fin 9)))
      {s(1, 6), s(6, 7), s(7, 8), s(8, 1)} := by decide
  rcases c4BouquetTwoGraph_simpleCycle_edges_eq γ₁ with h₁ | h₁ <;>
    rcases c4BouquetTwoGraph_simpleCycle_edges_eq γ₂ with h₂ | h₂
  · exact h₁.trans h₂.symm
  · exact (Finset.disjoint_left.mp hdisj (h₁ ▸ he₁) (h₂ ▸ he₂)).elim
  · exact (Finset.disjoint_left.mp hdisj (h₂ ▸ he₂) (h₁ ▸ he₁)).elim
  · exact h₁.trans h₂.symm

private lemma lowerBoundL_eq_of_unique_major {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} (hnp : ¬ IsPathGraph G) (hv₀ : 3 ≤ G.degree v₀)
    (hall : ∀ w : V, w ≠ v₀ → G.degree w ≤ 2)
    (hpos : 0 < (Finset.univ.filter fun u : V ↦ G.degree u = 1).card) :
    lowerBoundL G = (Finset.univ.filter fun u : V ↦ G.degree u = 1).card - 1 := by
  let _ : DecidablePred (IsExteriorMajorVertex G) := Classical.decPred _
  have hmaj : ∀ w : V, IsMajorVertex G w ↔ w = v₀ := fun w ↦ by
    rw [isMajorVertex_iff]
    exact ⟨fun h3 ↦ by_contra fun hne ↦ by have := hall w hne; omega, fun h ↦ h ▸ hv₀⟩
  have hterm : ∀ u : V, IsTerminalOf G u v₀ ↔ G.degree u = 1 := fun u ↦ by
    have hu_deg : G.IsTerminalVertex u ↔ G.degree u = 1 := isTerminalVertex_iff_degree_eq_one
    refine ⟨fun h ↦ hu_deg.mp (isTerminalOf_iff.mp h).1, fun h1 ↦ isTerminalOf_iff.mpr
      ⟨hu_deg.mpr h1, isMajorVertex_iff.mpr hv₀, fun w hw hne ↦ (hne ((hmaj w).mp hw)).elim⟩⟩
  have hter_deg : terminalDegree G v₀ = (Finset.univ.filter fun u : V ↦ G.degree u = 1).card := by
    rw [terminalDegree_def, show ({u : V | IsTerminalOf G u v₀} : Set V) =
        ((Finset.univ.filter fun u : V ↦ G.degree u = 1 : Finset V) : Set V) by
      ext u; exact (hterm u).trans ⟨fun h ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, h⟩), fun h ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2⟩,
      Set.ncard_coe_finset]
  have hext : Finset.univ.filter (IsExteriorMajorVertex G) = {v₀} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      isExteriorMajorVertex_iff, hmaj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rwa [h, hter_deg]⟩⟩
  rw [lowerBoundL_eq_sum_sub_one hnp, hext, Finset.sum_singleton, hter_deg]

/-- `lowerBoundL c4BouquetTwoGraph = 1`. -/
theorem c4BouquetTwoGraph_lowerBoundL : lowerBoundL c4BouquetTwoGraph = 1 := by
  have hnp : ¬ IsPathGraph c4BouquetTwoGraph := fun hp ↦ by
    have h0 := hp.isTree.cyclomaticNumber_eq_zero; rw [c4BouquetTwoGraph_cyclomaticNumber] at h0
    omega
  have hdeg1 : 3 ≤ c4BouquetTwoGraph.degree 1 := by decide
  have hall : ∀ w : Fin 9, w ≠ 1 → c4BouquetTwoGraph.degree w ≤ 2 := by decide
  have hleaves :
      (Finset.univ.filter fun u : Fin 9 ↦ c4BouquetTwoGraph.degree u = 1).card = 2 := by decide
  rw [lowerBoundL_eq_of_unique_major hnp hdeg1 hall (by omega), hleaves]

private def c4Petal : Fin 9 → ℕ
  | 1 => 0 | 0 => 1 | 2 => 2 | 3 | 4 | 5 => 3 | 6 | 7 | 8 => 4

private def c4CenterDist : Fin 9 → ℕ
  | 1 => 0 | 4 | 7 => 2 | _ => 1

private def c4BouquetTwoDist (u v : Fin 9) : ℕ :=
  if u = v then 0
  else if c4Petal u ≠ c4Petal v then c4CenterDist u + c4CenterDist v
  else if u = 4 ∨ v = 4 ∨ u = 7 ∨ v = 7 then 1 else 2

private def c4NextStep (u v : Fin 9) : Fin 9 :=
  if c4BouquetTwoGraph.Adj u v then v
  else if u = 1 then (if v = 4 then 3 else if v = 7 then 6 else v)
  else if u = 4 then 3 else if u = 7 then 6 else 1

private lemma dist_c4BouquetTwoGraph (u v : Fin 9) :
    c4BouquetTwoGraph.dist u v = c4BouquetTwoDist u v := by
  have hrefl : ∀ x : Fin 9, c4BouquetTwoDist x x = 0 := by decide
  have hadj_lip : ∀ {x y : Fin 9}, c4BouquetTwoGraph.Adj x y →
      ∀ z : Fin 9, c4BouquetTwoDist x z ≤ c4BouquetTwoDist y z + 1 := by
    intro x y hxy z; revert x y hxy; fin_cases z <;> decide
  have hwalk_lb : ∀ {a b : Fin 9} (p : c4BouquetTwoGraph.Walk a b),
      c4BouquetTwoDist a b ≤ p.length := by
    intro a b p; induction p with
    | nil => simp [hrefl]
    | @cons _ _ w' hxy _ ih => have := hadj_lip hxy w'; rw [Walk.length_cons]; omega
  obtain ⟨p, _, hplen⟩ := c4BouquetTwoGraph_connected.exists_path_of_dist u v
  have hstep : ∀ a b : Fin 9, a = b ∨ (c4BouquetTwoGraph.Adj a (c4NextStep a b) ∧
      c4BouquetTwoDist (c4NextStep a b) b + 1 = c4BouquetTwoDist a b) := by decide
  have hub_rec : ∀ (k : ℕ) (a b : Fin 9), c4BouquetTwoDist a b = k →
      c4BouquetTwoGraph.dist a b ≤ k := by
    intro k; induction k with
    | zero => intro a b h0; rcases hstep a b with rfl | ⟨_, _⟩ <;> [simp; omega]
    | succ k ih =>
      intro a b hk; rcases hstep a b with rfl | ⟨hadj, hs⟩
      · simp
      · have h1 := dist_eq_one_iff_adj.mpr hadj
        have h2 := ih (c4NextStep a b) b (by omega)
        have h3 := c4BouquetTwoGraph_connected.dist_triangle
          (u := a) (v := c4NextStep a b) (w := b)
        omega
  exact le_antisymm (hub_rec _ u v rfl) (hplen ▸ hwalk_lb p)

private lemma notMem_of_card_inter_le_one {S B : Finset (Fin 9)} (hle : (S ∩ B).card ≤ 1)
    {a b : Fin 9} (hab : a ≠ b) (haB : a ∈ B) (hbB : b ∈ B) (haS : a ∈ S) : b ∉ S := fun hbS ↦ by
  have hsub : ({a, b} : Finset (Fin 9)) ⊆ S ∩ B := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ Finset.mem_inter.mpr ⟨haS, haB⟩)
      fun h ↦ Finset.mem_singleton.mp h ▸ Finset.mem_inter.mpr ⟨hbS, hbB⟩
  have := (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub); omega

private lemma c4_block_info {S B : Finset (Fin 9)} {a b : Fin 9} (hab : a ≠ b)
    (haB : a ∈ B) (hbB : b ∈ B)
    (htw : ∀ s : Fin 9, s ≠ a → s ≠ b → c4BouquetTwoDist s a = c4BouquetTwoDist s b)
    (hga : ∀ s : Fin 9, s ∉ B ∨ s = b → c4BouquetTwoDist s a = c4CenterDist s + 1)
    (hgb : ∀ s : Fin 9, s ∉ B ∨ s = a → c4BouquetTwoDist s b = c4CenterDist s + 1)
    (hres : ∀ {x y : Fin 9}, x ≠ y → ∃ s ∈ S, c4BouquetTwoDist s x ≠ c4BouquetTwoDist s y) :
    1 ≤ (S ∩ B).card ∧ ((S ∩ B).card ≤ 1 →
      ∃ u ∈ B, ∀ s ∈ S, c4BouquetTwoDist s u = c4CenterDist s + 1) := by
  have hmem : a ∈ S ∨ b ∈ S := by
    by_contra hnot; push Not at hnot; obtain ⟨s, hs, hne⟩ := hres hab
    exact hne (htw s (fun h ↦ hnot.1 (h ▸ hs)) (fun h ↦ hnot.2 (h ▸ hs)))
  refine ⟨Finset.card_pos.mpr (hmem.elim (fun ha ↦ ⟨a, Finset.mem_inter.mpr ⟨ha, haB⟩⟩)
      fun hb ↦ ⟨b, Finset.mem_inter.mpr ⟨hb, hbB⟩⟩), fun hle ↦ ?_⟩
  rcases hmem with ha | hb
  · refine ⟨b, hbB, fun s hs ↦ hgb s ?_⟩
    exact if hsB : s ∈ B then Or.inr (by_contra fun hsa ↦
      notMem_of_card_inter_le_one hle (Ne.symm hsa) haB hsB ha hs) else Or.inl hsB
  · refine ⟨a, haB, fun s hs ↦ hga s ?_⟩
    exact if hsB : s ∈ B then Or.inr (by_contra fun hsb ↦
      notMem_of_card_inter_le_one hle (Ne.symm hsb) hbB hsB hb hs) else Or.inl hsB

/-- `c4BouquetTwoGraph` has metric dimension `5` (`= lowerBoundL + 2 * cyclomaticNumber`). -/
theorem c4BouquetTwoGraph_metricDim : c4BouquetTwoGraph.metricDim = 5 := by
  refine le_antisymm ?_ ?_
  · let S₀ : Finset (Fin 9) := {0, 3, 5, 6, 8}
    have hcard : S₀.card = 5 := by decide
    have hgen : c4BouquetTwoGraph.IsMetricGenerator (S₀ : Set (Fin 9)) := by
      rw [c4BouquetTwoGraph_connected.isMetricGenerator_iff_dist]
      have hinj : ∀ x y : Fin 9, x ≠ y →
          c4BouquetTwoDist 0 x ≠ c4BouquetTwoDist 0 y ∨
          c4BouquetTwoDist 3 x ≠ c4BouquetTwoDist 3 y ∨
          c4BouquetTwoDist 5 x ≠ c4BouquetTwoDist 5 y ∨
          c4BouquetTwoDist 6 x ≠ c4BouquetTwoDist 6 y ∨
          c4BouquetTwoDist 8 x ≠ c4BouquetTwoDist 8 y := by decide
      intro x y hxy; simp_rw [dist_c4BouquetTwoGraph]
      rcases hinj x y hxy with h | h | h | h | h
      · exact ⟨0, by simp [S₀], h⟩
      · exact ⟨3, by simp [S₀], h⟩
      · exact ⟨5, by simp [S₀], h⟩
      · exact ⟨6, by simp [S₀], h⟩
      · exact ⟨8, by simp [S₀], h⟩
    exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hcard
  · obtain ⟨S, hScard, hSgen⟩ := c4BouquetTwoGraph.exists_finset_card_eq_metricDim
    rw [← hScard]
    have hres : ∀ {x y : Fin 9}, x ≠ y →
        ∃ s ∈ S, c4BouquetTwoDist s x ≠ c4BouquetTwoDist s y := fun hxy ↦ by
      obtain ⟨s, hs, hne⟩ :=
        (c4BouquetTwoGraph_connected.isMetricGenerator_iff_dist _).mp hSgen hxy
      exact ⟨s, hs, by simpa [dist_c4BouquetTwoGraph] using hne⟩
    let P₀₂ : Finset (Fin 9) := {0, 2}
    let B₁ : Finset (Fin 9) := {3, 4, 5}
    let B₂ : Finset (Fin 9) := {6, 7, 8}
    obtain ⟨hc0, hw0⟩ := c4_block_info (S := S) (B := P₀₂) (a := 0) (b := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hres
    obtain ⟨hc1, hw1⟩ := c4_block_info (S := S) (B := B₁) (a := 3) (b := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hres
    obtain ⟨hc2, hw2⟩ := c4_block_info (S := S) (B := B₂) (a := 6) (b := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hres
    have hno_two : ∀ {A C : Finset (Fin 9)}, Disjoint A C →
        (∃ u ∈ A, ∀ s ∈ S, c4BouquetTwoDist s u = c4CenterDist s + 1) →
        (∃ v ∈ C, ∀ s ∈ S, c4BouquetTwoDist s v = c4CenterDist s + 1) → False := by
      rintro A C hAC ⟨u, huA, hu⟩ ⟨v, hvC, hv⟩
      obtain ⟨s, hs, hne⟩ := hres fun h : u = v ↦ Finset.disjoint_left.mp hAC (h ▸ huA) hvC
      exact hne ((hu s hs).trans (hv s hs).symm)
    have hd01 : Disjoint P₀₂ B₁ := by decide
    have hd02 : Disjoint P₀₂ B₂ := by decide
    have hd12 : Disjoint B₁ B₂ := by decide
    have hsum_le : (S ∩ P₀₂).card + (S ∩ B₁).card + (S ∩ B₂).card ≤ S.card := by
      have hd_a : Disjoint (S ∩ P₀₂) (S ∩ B₁) := hd01.mono inf_le_right inf_le_right
      have hd_b : Disjoint ((S ∩ P₀₂) ∪ (S ∩ B₁)) (S ∩ B₂) := Finset.disjoint_union_left.mpr
        ⟨hd02.mono inf_le_right inf_le_right, hd12.mono inf_le_right inf_le_right⟩
      have hsub : ((S ∩ P₀₂) ∪ (S ∩ B₁)) ∪ (S ∩ B₂) ⊆ S :=
        Finset.union_subset
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_union_of_disjoint hd_b, Finset.card_union_of_disjoint hd_a] at hle
    by_contra hlt
    have hcases : ((S ∩ P₀₂).card ≤ 1 ∧ (S ∩ B₁).card ≤ 1) ∨
        ((S ∩ P₀₂).card ≤ 1 ∧ (S ∩ B₂).card ≤ 1) ∨
        ((S ∩ B₁).card ≤ 1 ∧ (S ∩ B₂).card ≤ 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · exact hno_two hd01 (hw0 h0) (hw1 h1)
    · exact hno_two hd02 (hw0 h0) (hw2 h2)
    · exact hno_two hd12 (hw1 h1) (hw2 h2)

/-- `c4BouquetTwoGraph` has zero forcing number `3`
(`metricDim = 5 = 3 + 2 = zeroForcingNumber + cyclomaticNumber`). -/
theorem c4BouquetTwoGraph_zeroForcingNumber : c4BouquetTwoGraph.zeroForcingNumber = 3 := by
  refine le_antisymm ?_ ?_
  · let B₀ : Finset (Fin 9) := {0, 3, 6}
    let B : Set (Fin 9) := (B₀ : Set (Fin 9))
    have hBcard : B.ncard = 3 := by rw [Set.ncard_coe_finset]; decide
    have hzf : c4BouquetTwoGraph.IsZeroForcingSet B := by
      rw [isZeroForcingSet_iff]
      have hforce : ∀ (u v : Fin 9) (N : Finset (Fin 9)),
          u ∈ c4BouquetTwoGraph.zeroForcingClosure B → c4BouquetTwoGraph.Adj u v →
          (∀ w : Fin 9, c4BouquetTwoGraph.Adj u w → w = v ∨ w ∈ N) →
          (N : Set (Fin 9)) ⊆ c4BouquetTwoGraph.zeroForcingClosure B →
          v ∈ c4BouquetTwoGraph.zeroForcingClosure B := by
        intro u v N hu hadj hN hNsub
        by_cases hv : v ∈ c4BouquetTwoGraph.zeroForcingClosure B
        · exact hv
        · rw [← c4BouquetTwoGraph.zeroForcingStep_zeroForcingClosure B]
          exact Or.inr ⟨u, hu, hv, hadj, fun w hw hwnot ↦
            (hN w hw).resolve_right fun hm ↦ hwnot (hNsub hm)⟩
      have hmemB : ∀ {x : Fin 9}, x ∈ B₀ → x ∈ c4BouquetTwoGraph.zeroForcingClosure B :=
        fun hx ↦ c4BouquetTwoGraph.subset_zeroForcingClosure B hx
      have h0 := hmemB (by decide : (0 : Fin 9) ∈ B₀)
      have h3 := hmemB (by decide : (3 : Fin 9) ∈ B₀)
      have h6 := hmemB (by decide : (6 : Fin 9) ∈ B₀)
      have h1 := hforce 0 1 ∅ h0 (by decide) (by decide) (by simp)
      have h4 := hforce 3 4 {1} h3 (by decide) (by decide) (by simp [h1])
      have h7 := hforce 6 7 {1} h6 (by decide) (by decide) (by simp [h1])
      have h5 := hforce 4 5 {3} h4 (by decide) (by decide) (by simp [h3])
      have h8 := hforce 7 8 {6} h7 (by decide) (by decide) (by simp [h6])
      have h2 := hforce 1 2 {0, 3, 5, 6, 8} h1 (by decide) (by decide) fun z hz ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      ext x; simp only [Set.mem_univ, iff_true]; fin_cases x <;> assumption
    exact (c4BouquetTwoGraph.zeroForcingNumber_le_of_isZeroForcingSet hzf).trans_eq hBcard
  · have hcac := isCactus_metricDim_le_zeroForcingNumber_add_cyclomaticNumber
      c4BouquetTwoGraph_isCactus
    rw [c4BouquetTwoGraph_metricDim, c4BouquetTwoGraph_cyclomaticNumber] at hcac; omega

private def c4TreeAdj (u v : Fin 9) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 3, 4 | 4, 3 | 4, 5 | 5, 4 => true
  | 1, 6 | 6, 1 | 6, 7 | 7, 6 | 7, 8 | 8, 7 => true
  | _, _ => false

private def c4BouquetTwoTreeGraph : SimpleGraph (Fin 9) where
  Adj u v := c4TreeAdj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private instance instDecidableRelC4BouquetTwoTreeGraphAdj :
    DecidableRel c4BouquetTwoTreeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (c4TreeAdj u v = true))

private def c4TreeParent : Fin 9 → Fin 9
  | 4 => 3 | 5 => 4 | 7 => 6 | 8 => 7 | _ => 1

private lemma c4BouquetTwoTreeGraph_isTree : c4BouquetTwoTreeGraph.IsTree := by
  have hp_adj : ∀ u : Fin 9, u = 1 ∨ c4BouquetTwoTreeGraph.Adj u (c4TreeParent u) := by decide
  have hp_step : ∀ u : Fin 9, c4BouquetTwoTreeGraph.Reachable (c4TreeParent u) 1 →
      c4BouquetTwoTreeGraph.Reachable u 1 := fun u hr ↦
    (hp_adj u).elim (fun h ↦ h ▸ .rfl) fun hadj ↦ hadj.reachable.trans hr
  have hp3 : ∀ u : Fin 9, c4TreeParent (c4TreeParent (c4TreeParent u)) = 1 := by decide
  have h1 : ∀ u : Fin 9, c4BouquetTwoTreeGraph.Reachable u 1 := fun u ↦
    hp_step u (hp_step _ (hp_step _ (hp3 u ▸ .rfl)))
  have hconn : c4BouquetTwoTreeGraph.Connected :=
    { preconnected := fun u v ↦ (h1 u).trans (h1 v).symm, nonempty := ⟨1⟩ }
  have hcyc : c4BouquetTwoTreeGraph.cyclomaticNumber = 0 := by
    rw [hconn.cyclomaticNumber_eq]
    have hcard : c4BouquetTwoTreeGraph.edgeFinset.card = 8 := by decide
    rw [hcard, Fintype.card_fin]
  exact ⟨hconn, cyclomaticNumber_eq_zero_iff_isAcyclic.mp hcyc⟩

/-- Bundled spanning tree of `c4BouquetTwoGraph` obtained by deleting one edge incident to `1`
from each 4-cycle (`s(5, 1)` and `s(8, 1)`), yielding a spider tree with 4 pendant branches at
`1`. -/
def c4BouquetTwoSpanningTree : c4BouquetTwoGraph.SpanningTree where
  toSimpleGraph := c4BouquetTwoTreeGraph
  le := by
    have hle : ∀ u v : Fin 9, c4BouquetTwoTreeGraph.Adj u v → c4BouquetTwoGraph.Adj u v := by
      decide
    exact fun u v h ↦ hle u v h
  isTree := c4BouquetTwoTreeGraph_isTree

/-- The spanning tree `c4BouquetTwoSpanningTree` of `c4BouquetTwoGraph` has metric dimension `3`,
witnessing `c4BouquetTwoGraph.metricDim = c4BouquetTwoSpanningTree.toSimpleGraph.metricDim +
c4BouquetTwoGraph.cyclomaticNumber` (`5 = 3 + 2`). -/
theorem c4BouquetTwoSpanningTree_metricDim :
    c4BouquetTwoSpanningTree.toSimpleGraph.metricDim = 3 := by
  have hst_eq : c4BouquetTwoSpanningTree.toSimpleGraph = c4BouquetTwoTreeGraph := rfl
  rw [hst_eq, isTree_metricDim_eq_lowerBoundL c4BouquetTwoTreeGraph_isTree]
  have hdeg1 : 3 ≤ c4BouquetTwoTreeGraph.degree 1 := by decide
  have hnp : ¬ IsPathGraph c4BouquetTwoTreeGraph := fun hp ↦ by
    have hle2 := ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic
      c4BouquetTwoTreeGraph_isTree.isAcyclic).mp hp).2 1
    omega
  have hall : ∀ w : Fin 9, w ≠ 1 → c4BouquetTwoTreeGraph.degree w ≤ 2 := by decide
  have hleaves :
      (Finset.univ.filter fun u : Fin 9 ↦ c4BouquetTwoTreeGraph.degree u = 1).card = 4 := by
    decide
  rw [lowerBoundL_eq_of_unique_major hnp hdeg1 hall (by omega), hleaves]

/-- Combined tightness witness on `c4BouquetTwoGraph`: simultaneous equality in
`metricDim = lowerBoundL + 2 * cyclomaticNumber`, `metricDim = T.metricDim + cyclomaticNumber`,
and `metricDim = zeroForcingNumber + cyclomaticNumber` on a 2-cycle cactus. -/
theorem c4BouquetTwoGraph_tightness_witness :
    c4BouquetTwoGraph.Connected ∧
      c4BouquetTwoGraph.IsCactus ∧
      c4BouquetTwoGraph.cyclomaticNumber = 2 ∧
      lowerBoundL c4BouquetTwoGraph = 1 ∧
      c4BouquetTwoGraph.metricDim = 5 ∧
      c4BouquetTwoGraph.zeroForcingNumber = 3 ∧
      c4BouquetTwoGraph.metricDim =
        lowerBoundL c4BouquetTwoGraph + 2 * c4BouquetTwoGraph.cyclomaticNumber ∧
      c4BouquetTwoGraph.metricDim =
        c4BouquetTwoSpanningTree.toSimpleGraph.metricDim + c4BouquetTwoGraph.cyclomaticNumber ∧
      c4BouquetTwoGraph.metricDim =
        c4BouquetTwoGraph.zeroForcingNumber + c4BouquetTwoGraph.cyclomaticNumber :=
  ⟨c4BouquetTwoGraph_connected, c4BouquetTwoGraph_isCactus, c4BouquetTwoGraph_cyclomaticNumber,
    c4BouquetTwoGraph_lowerBoundL, c4BouquetTwoGraph_metricDim,
    c4BouquetTwoGraph_zeroForcingNumber,
    by rw [c4BouquetTwoGraph_metricDim, c4BouquetTwoGraph_lowerBoundL,
      c4BouquetTwoGraph_cyclomaticNumber],
    by rw [c4BouquetTwoGraph_metricDim, c4BouquetTwoSpanningTree_metricDim,
      c4BouquetTwoGraph_cyclomaticNumber],
    by rw [c4BouquetTwoGraph_metricDim, c4BouquetTwoGraph_zeroForcingNumber,
      c4BouquetTwoGraph_cyclomaticNumber]⟩

end TightnessWitness

end Papers.arxiv_2111_07845
