module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hany Ibrahim, "Characterisations for split
   graphs and unbalanced split graphs" (source metadata: "Characterizations for split graphs and
   unbalanced split graphs"), arXiv:2107.10660v2, https://arxiv.org/abs/2107.10660. Original paper
   copyright (c) 2021 Hany Ibrahim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Papers.arxiv_2107_10660.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Contraction Lemmas and $C_4$ Characterization for Split Graphs

Induced-subgraph preservation under single-edge contractions, induced-contraction functoriality,
contractions of cycles and complete graphs, and the complete $C_4$ edge-contraction
characterization from Hany Ibrahim's edge-contraction characterization of split graphs
(`arXiv:2107.10660v2`).

## Main declarations

- **Induced-subgraph contraction helpers and functoriality**:
  `Papers.arxiv_2107_10660.contractionIsoOfSubsetNeighbors`,
  `Papers.arxiv_2107_10660.contraction_iso_of_subset_neighbors`,
  `Papers.arxiv_2107_10660.contractionIsoOfNotMem`,
  `Papers.arxiv_2107_10660.contraction_iso_of_notMem`,
  `Papers.arxiv_2107_10660.exists_contractEdge_iso_of_not_isDominatingSet`,
  `Papers.arxiv_2107_10660.exists_contractEdge_iso_of_not_isDominatingSet_of_nonempty`,
  `Papers.arxiv_2107_10660.counterexample_not_isDominatingSet_top_fin_one`,
  `Papers.arxiv_2107_10660.contractEdgeInduceSubsetIso`,
  `Papers.arxiv_2107_10660.contractEdge_induce_subset_iso`,
  `Papers.arxiv_2107_10660.contractEdgeCongrIso`,
  `Papers.arxiv_2107_10660.contractEdge_cycleGraph_iso`,
  `Papers.arxiv_2107_10660.exists_contractEdge_embedding_cycleGraph_four_of_cycleGraph_five`,
  `Papers.arxiv_2107_10660.contractEdge_completeGraph_iso`.
- **Claims for the $C_4$ characterization**:
  `Papers.arxiv_2107_10660.claim1_c4`,
  `Papers.arxiv_2107_10660.claim2_c4`,
  `Papers.arxiv_2107_10660.claim3_c4`,
  `Papers.arxiv_2107_10660.claim4_c4_ncard`,
  `Papers.arxiv_2107_10660.claim4_c4`,
  `Papers.arxiv_2107_10660.claim5_c4`,
  `Papers.arxiv_2107_10660.claim6_c4`,
  `Papers.arxiv_2107_10660.claim8_c4`,
  `Papers.arxiv_2107_10660.claim9_c4`,
  `Papers.arxiv_2107_10660.claim10_c4`.
- **Main $C_4$ contraction characterization**:
  `Papers.arxiv_2107_10660.cycleFour_contraction_characterisation`.

## Source correspondence

- Proposition 2 (`splitGraphs.tex:59-61`):
  `contractionIsoOfSubsetNeighbors`, `contraction_iso_of_subset_neighbors`.
- Proposition 3 (`splitGraphs.tex:63-65`):
  `contractionIsoOfNotMem`, `contraction_iso_of_notMem`.
- Proposition 4 (`splitGraphs.tex:67-69`):
  `exists_contractEdge_iso_of_not_isDominatingSet`,
  `exists_contractEdge_iso_of_not_isDominatingSet_of_nonempty`,
  `counterexample_not_isDominatingSet_top_fin_one`.
- Proposition 5 (`splitGraphs.tex:74-75`):
  `contractEdge_cycleGraph_iso`,
  `exists_contractEdge_embedding_cycleGraph_four_of_cycleGraph_five`.
- Proposition 6 (`splitGraphs.tex:77-78`):
  `contractEdge_completeGraph_iso`.
- Claims 7.1–7.9 in the proof of Lemma 7 (`splitGraphs.tex:213-260`):
  `claim1_c4`, `claim2_c4`, `claim3_c4`, `claim4_c4_ncard`, `claim4_c4`, `claim5_c4`, `claim6_c4`,
  `claim8_c4`, `claim9_c4`, `claim10_c4`.
- Lemma 7 (`splitGraphs.tex:205-268`): `cycleFour_contraction_characterisation`.

## Formalization notes

In Proposition 4 (`splitGraphs.tex:67-69`), on $K_1$ (`|V| = 1`) with
$C = \emptyset$, $C$ is not dominating yet $E(K_1) = \emptyset$
(`counterexample_not_isDominatingSet_top_fin_one`); both `[Nontrivial V]`
(`exists_contractEdge_iso_of_not_isDominatingSet`) and `C.Nonempty`
(`exists_contractEdge_iso_of_not_isDominatingSet_of_nonempty`) exclude this degenerate case. In
Claim 7.7 of Lemma 7 (`splitGraphs.tex:240-246`), the statement writes $|V(G) \setminus C| = 3$
while its proof applies to any three distinct outside vertices
($\{u, v, w\} \subseteq V(G) \setminus C$), as needed when $|V(G) \setminus C| \ge 3$;
`claim8_c4` formalizes this general three-vertex form.
-/

public section

namespace Papers.arxiv_2107_10660

open SimpleGraph

/-! ### 1. Induced-Subgraph Contraction Helpers and Cycle/Clique Contractions -/

section ContractionPropositions

/-- If `v ∉ C` and every neighbor of `v` in `C` other than `u` is also adjacent to `u`, then the
contraction projection `contractProj s(u, v)` induces a graph isomorphism between `G.induce C` and
`(G.contractEdge s(u, v)).induce (contractProj s(u, v) '' C)`. -/
@[expose] noncomputable def contractionIsoOfSubsetNeighbors {V : Type*} {G : SimpleGraph V}
    {C : Set V} {u v : V} (hv : v ∉ C)
    (hsub : (G.neighborSet v ∩ C) \ {u} ⊆ G.neighborSet u ∩ C) :
    G.induce C ≃g (G.contractEdge s(u, v)).induce (contractProj s(u, v) '' C) where
  toEquiv := Equiv.Set.imageOfInjOn (contractProj s(u, v)) C (contractProj_injOn_of_notMem hv)
  map_rel_iff' {x y} := by
    change (G.contractEdge s(u, v)).Adj (contractProj s(u, v) x.1) (contractProj s(u, v) y.1) ↔
      G.Adj x.1 y.1
    rw [contractEdge_adj_iff]
    have hinj := contractProj_injOn_of_notMem (u := u) hv
    have hrep : ∀ {z : V} {w : C}, contractProj s(u, v) z = contractProj s(u, v) w.1 →
        z = w.1 ∨ (z = v ∧ w.1 = u) := fun {z w} hzw ↦ by
      rcases contractProj_eq_iff.mp hzw with rfl | hpair
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, hwv⟩ | ⟨rfl, hwu⟩
        · exact absurd (hwv ▸ w.2) hv
        · exact Or.inr ⟨rfl, hwu⟩
    refine ⟨?_, fun hxy ↦ ⟨fun heq ↦ hxy.ne (hinj x.2 y.2 heq), x.1, y.1, hxy, rfl, rfl⟩⟩
    rintro ⟨hne, x', y', hx'y', hx', hy'⟩
    have hx_ne_y : x.1 ≠ y.1 := fun h ↦ hne (congrArg (contractProj s(u, v)) h)
    rcases hrep hx' with rfl | ⟨hx'_eq, hx_eq⟩ <;> rcases hrep hy' with rfl | ⟨hy'_eq, hy_eq⟩
    · exact hx'y'
    · rw [hy'_eq] at hx'y'
      exact hy_eq ▸ (hsub ⟨⟨hx'y'.symm, x.2⟩, fun hxu ↦ hx_ne_y (hxu.trans hy_eq.symm)⟩).1.symm
    · rw [hx'_eq] at hx'y'
      exact hx_eq ▸ (hsub ⟨⟨hx'y', y.2⟩, fun hyu ↦ hx_ne_y (hx_eq.trans hyu.symm)⟩).1
    · rw [hx'_eq, hy'_eq] at hx'y'; exact absurd hx'y' (G.loopless.irrefl v)

@[simp]
lemma coe_contractionIsoOfSubsetNeighbors_apply {V : Type*} {G : SimpleGraph V}
    {C : Set V} {u v : V} (hv : v ∉ C)
    (hsub : (G.neighborSet v ∩ C) \ {u} ⊆ G.neighborSet u ∩ C) (x : C) :
    (contractionIsoOfSubsetNeighbors (G := G) hv hsub x : Quotient (edgeSetoid s(u, v))) =
      contractProj s(u, v) x.1 := rfl

/-- Propositional existence form of `contractionIsoOfSubsetNeighbors`. -/
theorem contraction_iso_of_subset_neighbors {V : Type*} {G : SimpleGraph V}
    {C : Set V} {u v : V} (hv : v ∉ C)
    (hsub : (G.neighborSet v ∩ C) \ {u} ⊆ G.neighborSet u ∩ C) :
    Nonempty (G.induce C ≃g (G.contractEdge s(u, v)).induce (contractProj s(u, v) '' C)) :=
  ⟨contractionIsoOfSubsetNeighbors hv hsub⟩

/-- If `u ∉ C` and `v ∉ C`, then contracting `s(u, v)` preserves the induced subgraph on `C`:
`G.induce C` is isomorphic to `(G.contractEdge s(u, v)).induce (contractProj s(u, v) '' C)`. -/
@[expose] noncomputable def contractionIsoOfNotMem {V : Type*} {G : SimpleGraph V}
    {C : Set V} {u v : V} (hu : u ∉ C) (hv : v ∉ C) :
    G.induce C ≃g (G.contractEdge s(u, v)).induce (contractProj s(u, v) '' C) where
  toEquiv := Equiv.Set.imageOfInjOn (contractProj s(u, v)) C (contractProj_injOn_of_notMem hv)
  map_rel_iff' {x y} := by
    change (G.contractEdge s(u, v)).Adj (contractProj s(u, v) x.1) (contractProj s(u, v) y.1) ↔
      G.Adj x.1 y.1
    rw [contractEdge_adj_iff]
    have hinj := contractProj_injOn_of_notMem (u := u) hv
    have hrep : ∀ {z : V} {w : C}, contractProj s(u, v) z = contractProj s(u, v) w.1 → z = w.1 :=
      fun {z w} hzw ↦ (contractProj_eq_iff.mp hzw).elim id fun hpair ↦
        (Sym2.eq_iff.mp hpair).elim (fun ⟨_, hwv⟩ ↦ absurd (hwv ▸ w.2) hv)
          fun ⟨_, hwu⟩ ↦ absurd (hwu ▸ w.2) hu
    refine ⟨fun ⟨_, x', y', hx'y', hx', hy'⟩ ↦ ?_,
      fun hxy ↦ ⟨fun heq ↦ hxy.ne (hinj x.2 y.2 heq), x.1, y.1, hxy, rfl, rfl⟩⟩
    rwa [hrep hx', hrep hy'] at hx'y'

@[simp]
lemma coe_contractionIsoOfNotMem_apply {V : Type*} {G : SimpleGraph V}
    {C : Set V} {u v : V} (hu : u ∉ C) (hv : v ∉ C) (x : C) :
    (contractionIsoOfNotMem (G := G) hu hv x : Quotient (edgeSetoid s(u, v))) =
      contractProj s(u, v) x.1 := rfl

/-- Propositional existence form of `contractionIsoOfNotMem`. -/
theorem contraction_iso_of_notMem {V : Type*} {G : SimpleGraph V}
    {C : Set V} {u v : V} (hu : u ∉ C) (hv : v ∉ C) :
    Nonempty (G.induce C ≃g (G.contractEdge s(u, v)).induce (contractProj s(u, v) '' C)) :=
  ⟨contractionIsoOfNotMem hu hv⟩

/-- In a connected graph `G` on a nontrivial vertex type `V`, if `C` is not a dominating set of
`G`, then there exists an edge `e ∈ G.edgeSet` whose contraction preserves `G.induce C` up to
isomorphism. -/
theorem exists_contractEdge_iso_of_not_isDominatingSet {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hV : Nontrivial V) {C : Set V} (hndom : ¬ G.IsDominatingSet C) :
    ∃ e ∈ G.edgeSet, Nonempty (G.induce C ≃g (G.contractEdge e).induce (contractProj e '' C)) := by
  rw [G.isDominatingSet_iff] at hndom; push Not at hndom
  obtain ⟨v, hvC, hvnadj⟩ := hndom
  obtain ⟨z, hzv⟩ := @exists_ne V hV v
  obtain ⟨p⟩ := hconn.preconnected v z
  cases p with
  | nil => exact absurd rfl hzv
  | @cons _ u _ huv _ =>
    exact ⟨s(u, v), G.mem_edgeSet.mpr huv.symm,
      contraction_iso_of_notMem (fun hu ↦ hvnadj u hu huv) hvC⟩

/-- In a connected graph `G`, if a nonempty vertex set `C` is not a dominating set of `G`, then
there exists an edge `e ∈ G.edgeSet` whose contraction preserves `G.induce C` up to
isomorphism. -/
theorem exists_contractEdge_iso_of_not_isDominatingSet_of_nonempty {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {C : Set V} (hC : C.Nonempty) (hndom : ¬ G.IsDominatingSet C) :
    ∃ e ∈ G.edgeSet, Nonempty (G.induce C ≃g (G.contractEdge e).induce (contractProj e '' C)) := by
  obtain ⟨c₀, hc₀⟩ := hC
  have hv_ex : ∃ v, v ∉ C := by
    by_contra! hall
    exact hndom (G.isDominatingSet_iff C |>.mpr fun v hv ↦ absurd (hall v) hv)
  obtain ⟨v, hvC⟩ := hv_ex
  exact exists_contractEdge_iso_of_not_isDominatingSet hconn ⟨⟨v, c₀, fun h ↦ hvC (h ▸ hc₀)⟩⟩ hndom

/-- Single-vertex counterexample showing `[Nontrivial V]` or `C.Nonempty` is required in
`exists_contractEdge_iso_of_not_isDominatingSet`: `(⊤ : SimpleGraph (Fin 1))` ($K_1$) is connected
and `(∅ : Set (Fin 1))` is not a dominating set, yet `(⊤ : SimpleGraph (Fin 1)).edgeSet` is
empty. -/
theorem counterexample_not_isDominatingSet_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      ¬ (⊤ : SimpleGraph (Fin 1)).IsDominatingSet (∅ : Set (Fin 1)) ∧
      ¬ ∃ e ∈ (⊤ : SimpleGraph (Fin 1)).edgeSet,
        Nonempty (((⊤ : SimpleGraph (Fin 1)).induce (∅ : Set (Fin 1))) ≃g
          (((⊤ : SimpleGraph (Fin 1)).contractEdge e).induce
            (contractProj e '' (∅ : Set (Fin 1))))) := by
  refine ⟨⟨fun u v ↦ Subsingleton.elim u v ▸ .refl u⟩, ?_, ?_⟩
  · rw [isDominatingSet_empty_iff]
    exact not_isEmpty_of_nonempty (Fin 1)
  · rintro ⟨e, he, _⟩
    induction e with | h u v =>
    exact ((⊤ : SimpleGraph (Fin 1)).mem_edgeSet.mp he).ne (Subsingleton.elim u v)

/-- Induced-subgraph contraction functoriality: for `u, v ∈ S`, the subgraph of
`G.contractEdge s(u, v)` induced by `contractProj s(u, v) '' S` is isomorphic to
`(G.induce S).contractEdge s(⟨u, hu⟩, ⟨v, hv⟩)`. -/
@[expose] noncomputable def contractEdgeInduceSubsetIso {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.contractEdge s(u, v)).induce (contractProj s(u, v) '' S) ≃g
      (G.induce S).contractEdge s(⟨u, hu⟩, ⟨v, hv⟩) := by
  let e : Sym2 V := s(u, v); let eS : Sym2 S := s(⟨u, hu⟩, ⟨v, hv⟩)
  have hproj_iff : ∀ x y : S, contractProj e x.1 = contractProj e y.1 ↔
      contractProj eS x = contractProj eS y := fun x y ↦ by
    rw [contractProj_eq_iff, contractProj_eq_iff, Subtype.ext_iff, Sym2.eq_iff, Sym2.eq_iff,
      Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  let ψ : Quotient (edgeSetoid eS) → (contractProj e '' S) :=
    Quotient.lift (fun x : S ↦ ⟨contractProj e x.1, ⟨x.1, x.2, rfl⟩⟩) fun x y hxy ↦
      Subtype.ext ((hproj_iff x y).mpr (Quotient.sound hxy))
  have hψ_inj : Function.Injective ψ := fun c₁ c₂ hc ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    exact (hproj_iff x y).mp (congrArg Subtype.val hc)
  have hψ_surj : Function.Surjective ψ := fun ⟨_, ⟨z, hz, rfl⟩⟩ ↦ ⟨contractProj eS ⟨z, hz⟩, rfl⟩
  refine ({ toEquiv := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, map_rel_iff' := ?_ } :
    (G.induce S).contractEdge eS ≃g (G.contractEdge e).induce (contractProj e '' S)).symm
  intro c₁ c₂
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
  change (G.contractEdge e).Adj (contractProj e x.1) (contractProj e y.1) ↔
    ((G.induce S).contractEdge eS).Adj (contractProj eS x) (contractProj eS y)
  rw [contractEdge_adj_iff, contractEdge_adj_iff]
  refine ⟨fun ⟨hne, x', y', hx'y', hx', hy'⟩ ↦ ?_, fun ⟨hne, x', y', hx'y', hx', hy'⟩ ↦
    ⟨fun h ↦ hne ((hproj_iff x y).mp h), x'.1, y'.1, hx'y',
      (hproj_iff x' x).mpr hx', (hproj_iff y' y).mpr hy'⟩⟩
  have hmem : ∀ {z : V} {w : S}, contractProj e z = contractProj e w.1 → z ∈ S := fun {z w} hzw ↦ by
    rcases contractProj_eq_iff.mp hzw with rfl | hpair
    · exact w.2
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  exact ⟨fun h ↦ hne ((hproj_iff x y).mpr h), ⟨x', hmem hx'⟩, ⟨y', hmem hy'⟩, hx'y',
    (hproj_iff ⟨x', hmem hx'⟩ x).mp hx', (hproj_iff ⟨y', hmem hy'⟩ y).mp hy'⟩

/-- Propositional existence form of `contractEdgeInduceSubsetIso`. -/
theorem contractEdge_induce_subset_iso {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    Nonempty ((G.contractEdge s(u, v)).induce (contractProj s(u, v) '' S) ≃g
      (G.induce S).contractEdge s(⟨u, hu⟩, ⟨v, hv⟩)) :=
  ⟨contractEdgeInduceSubsetIso hu hv⟩

/-- A graph isomorphism `φ : G ≃g H` induces a canonical isomorphism between single-edge
contractions `G.contractEdge s(u, v) ≃g H.contractEdge s(φ u, φ v)`. -/
@[expose] def contractEdgeCongrIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) :
    G.contractEdge s(u, v) ≃g H.contractEdge s(φ u, φ v) where
  toFun := Quotient.lift (fun x ↦ contractProj s(φ u, φ v) (φ x)) fun x y hxy ↦
    contractProj_eq_iff.mpr <| hxy.elim (fun h ↦ Or.inl (congrArg φ h)) fun hpair ↦
      Or.inr (by simpa using congrArg (Sym2.map φ) hpair)
  invFun := Quotient.lift (fun y ↦ contractProj s(u, v) (φ.symm y)) fun x y hxy ↦
    contractProj_eq_iff.mpr <| hxy.elim (fun h ↦ Or.inl (congrArg φ.symm h)) fun hpair ↦ by
      have hmap := congrArg (Sym2.map φ.symm) hpair
      simp only [Sym2.map_mk, φ.symm_apply_apply] at hmap
      exact Or.inr hmap
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact congrArg (contractProj s(u, v)) (φ.symm_apply_apply x)
  right_inv c := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    exact congrArg (contractProj s(φ u, φ v)) (φ.apply_symm_apply y)
  map_rel_iff' {c₁ c₂} := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    change (H.contractEdge s(φ u, φ v)).Adj
        (contractProj s(φ u, φ v) (φ x)) (contractProj s(φ u, φ v) (φ y)) ↔
      (G.contractEdge s(u, v)).Adj (contractProj s(u, v) x) (contractProj s(u, v) y)
    have heq_iff : ∀ a b : V,
        contractProj s(φ u, φ v) (φ a) = contractProj s(φ u, φ v) (φ b) ↔
          contractProj s(u, v) a = contractProj s(u, v) b := fun a b ↦ by
      rw [contractProj_eq_iff, contractProj_eq_iff, φ.injective.eq_iff,
        Sym2.eq_iff, Sym2.eq_iff, φ.injective.eq_iff, φ.injective.eq_iff,
        φ.injective.eq_iff, φ.injective.eq_iff]
    rw [contractEdge_adj_iff, contractEdge_adj_iff]
    exact ⟨fun ⟨hne, x', y', hx'y', hx', hy'⟩ ↦
        ⟨fun h ↦ hne ((heq_iff x y).mpr h), φ.symm x', φ.symm y', φ.symm.map_adj_iff.mpr hx'y',
          (heq_iff (φ.symm x') x).mp (by simpa [φ.apply_symm_apply] using hx'),
          (heq_iff (φ.symm y') y).mp (by simpa [φ.apply_symm_apply] using hy')⟩,
      fun ⟨hne, x', y', hx'y', hx', hy'⟩ ↦
        ⟨fun h ↦ hne ((heq_iff x y).mp h), φ x', φ y', φ.map_adj_iff.mpr hx'y',
          (heq_iff x' x).mpr hx', (heq_iff y' y).mpr hy'⟩⟩

private lemma cycleGraph_adj_val_of_lt {N : ℕ} (hN : 3 ≤ N) {j k : Fin N} (hjk : j.val < k.val) :
    (cycleGraph N).Adj j k ↔ k.val = j.val + 1 ∨ (j.val = 0 ∧ k.val = N - 1) := by
  rw [cycleGraph_adj']
  have hkj : (k - j).val = k.val - j.val := Fin.sub_val_of_le (le_of_lt hjk)
  have hjk_sub : (j - k).val = N - k.val + j.val := by
    have := Fin.coe_sub_iff_lt.mpr hjk
    omega
  rw [hkj, hjk_sub]
  omega

private noncomputable def contractEdgeLastCycleIso (m : ℕ) :
    (cycleGraph (m + 4)).contractEdge s(⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩) ≃g
      cycleGraph (m + 3) := by
  let u : Fin (m + 4) := ⟨m + 2, by omega⟩
  let v : Fin (m + 4) := ⟨m + 3, by omega⟩
  have hu_val : u.val = m + 2 := rfl
  have hv_val : v.val = m + 3 := rfl
  let emb : Fin (m + 3) → Quotient (edgeSetoid s(u, v)) :=
    fun k ↦ contractProj s(u, v) ⟨k.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun j k hjk ↦ by
    rcases contractProj_eq_iff.mp hjk with h | hpair
    · exact Fin.ext (Fin.mk.inj h)
    · rcases Sym2.eq_iff.mp hpair with ⟨_, hkv⟩ | ⟨hjv, _⟩
      · have := Fin.mk.inj hkv; omega
      · have := Fin.mk.inj hjv; omega
  have hemb_surj : Function.Surjective emb := fun c ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    by_cases hx : x.val < m + 3
    · exact ⟨⟨x.val, hx⟩, rfl⟩
    · rw [show x = v from Fin.ext (by rw [hv_val]; omega)]
      exact ⟨⟨m + 2, by omega⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
  have hrep : ∀ {z : Fin (m + 4)} {k : Fin (m + 3)},
      contractProj s(u, v) z = emb k →
        z = ⟨k.val, by omega⟩ ∨ (k.val = m + 2 ∧ (z = u ∨ z = v)) := fun {z k} hzk ↦ by
    rcases contractProj_eq_iff.mp hzk with rfl | hpair
    · exact Or.inl rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, hkv⟩ | ⟨rfl, hku⟩
      · have := Fin.mk.inj hkv; omega
      · exact Or.inr ⟨Fin.mk.inj hku, Or.inr rfl⟩
  suffices hadj_iff : ∀ j k : Fin (m + 3),
      ((cycleGraph (m + 4)).contractEdge s(u, v)).Adj (emb j) (emb k) ↔
        (cycleGraph (m + 3)).Adj j k by
    let iso : cycleGraph (m + 3) ≃g (cycleGraph (m + 4)).contractEdge s(u, v) :=
      { toEquiv := Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩
        map_rel_iff' := fun {j k} ↦ hadj_iff j k }
    exact iso.symm
  have hlt : ∀ j k : Fin (m + 3), j.val < k.val →
      (((cycleGraph (m + 4)).contractEdge s(u, v)).Adj (emb j) (emb k) ↔
        (cycleGraph (m + 3)).Adj j k) := fun j k hjk ↦ by
    rw [cycleGraph_adj_val_of_lt (by omega) hjk, contractEdge_adj_iff]
    have hne : emb j ≠ emb k := hemb_inj.ne (Fin.ne_of_lt hjk)
    refine ⟨?_, ?_⟩
    · rintro ⟨_, x, y, hxy, hx, hy⟩
      have hx_eq : x = ⟨j.val, by omega⟩ := (hrep hx).elim id fun ⟨_, _⟩ ↦ by omega
      rw [hx_eq] at hxy
      rcases hrep hy with rfl | ⟨hk_eq, rfl | rfl⟩
      · have hxy' := (cycleGraph_adj_val_of_lt (by omega)
          (show (⟨j.val, by omega⟩ : Fin (m + 4)).val < (⟨k.val, by omega⟩ : Fin (m + 4)).val
            from hjk)).mp hxy
        dsimp only at hxy'; omega
      · have hxy' := (cycleGraph_adj_val_of_lt (by omega)
          (show (⟨j.val, by omega⟩ : Fin (m + 4)).val < u.val by
            change j.val < u.val; rw [hu_val]; omega)).mp hxy
        rw [hu_val] at hxy'; dsimp only at hxy'; omega
      · have hxy' := (cycleGraph_adj_val_of_lt (by omega)
          (show (⟨j.val, by omega⟩ : Fin (m + 4)).val < v.val by
            change j.val < v.val; rw [hv_val]; omega)).mp hxy
        rw [hv_val] at hxy'; dsimp only at hxy'; omega
    · rintro (hsucc | ⟨hj0, hklast⟩)
      · refine ⟨hne, ⟨j.val, by omega⟩, ⟨k.val, by omega⟩, ?_, rfl, rfl⟩
        exact (cycleGraph_adj_val_of_lt (by omega) (by dsimp; omega)).mpr (Or.inl hsucc)
      · refine ⟨hne, ⟨j.val, by omega⟩, v, ?_, rfl, ?_⟩
        · exact (cycleGraph_adj_val_of_lt (by omega)
            (by change j.val < v.val; rw [hv_val]; omega)).mpr (Or.inr ⟨hj0, hv_val⟩)
        · have hk_eq : (⟨k.val, by omega⟩ : Fin (m + 4)) = u :=
            Fin.ext (by change k.val = u.val; rw [hu_val]; omega)
          change contractProj s(u, v) v = contractProj s(u, v) ⟨k.val, by omega⟩
          rw [hk_eq]
          exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  intro j k
  rcases lt_trichotomy j.val k.val with h | h | h
  · exact hlt j k h
  · rw [Fin.ext h]; simp
  · rw [((cycleGraph (m + 4)).contractEdge s(u, v)).adj_comm, (cycleGraph (m + 3)).adj_comm]
    exact hlt k j h

private def cycleGraphShiftIso (n : ℕ) [NeZero n] (d : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun x := x + d
  invFun y := y - d
  left_inv x := add_sub_cancel_right x d
  right_inv y := sub_add_cancel y d
  map_rel_iff' {x y} := by
    change (cycleGraph n).Adj (x + d) (y + d) ↔ (cycleGraph n).Adj x y
    rw [cycleGraph_adj', cycleGraph_adj', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- If `G` is isomorphic to `cycleGraph n` with `4 ≤ n`, then for every edge `e ∈ G.edgeSet`,
`G.contractEdge e` is isomorphic to `cycleGraph (n - 1)`. -/
theorem contractEdge_cycleGraph_iso {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    (hiso : Nonempty (G ≃g cycleGraph n)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nonempty (G.contractEdge e ≃g cycleGraph (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have : NeZero (m + 4) := ⟨by omega⟩
  obtain ⟨φ⟩ := hiso
  induction e with | h x y =>
  have hxy : G.Adj x y := G.mem_edgeSet.mp he
  have hφxy : (cycleGraph (m + 4)).Adj (φ x) (φ y) := φ.map_adj_iff.mpr hxy
  have hconsec : ∀ a : Fin (m + 4),
      Nonempty ((cycleGraph (m + 4)).contractEdge s(a, a + 1) ≃g cycleGraph (m + 3)) := by
    intro a
    let u : Fin (m + 4) := ⟨m + 2, by omega⟩
    let v : Fin (m + 4) := ⟨m + 3, by omega⟩
    let σ := cycleGraphShiftIso (m + 4) (u - a)
    have hσa : σ a = u := add_sub_cancel a u
    have hσa1 : σ (a + 1) = v := by
      have h1 : (a + 1) + (u - a) = u + 1 := by abel
      have hu1 : u + 1 = v :=
        Fin.ext (by
          change (m + 2 + 1) % (m + 4) = m + 3
          exact Nat.mod_eq_of_lt (by omega))
      exact h1.trans hu1
    have hpair : s(σ a, σ (a + 1)) = s(u, v) := by rw [hσa, hσa1]
    let iso₁ : (cycleGraph (m + 4)).contractEdge s(a, a + 1) ≃g
        (cycleGraph (m + 4)).contractEdge s(u, v) :=
      hpair ▸ contractEdgeCongrIso σ a (a + 1)
    exact ⟨iso₁.trans (contractEdgeLastCycleIso m)⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hφxy with h1 | h2
  · obtain ⟨isoC⟩ := hconsec (φ x)
    have hpair : s(φ x, φ y) = s(φ x, φ x + 1) := by rw [h1]
    exact ⟨(contractEdgeCongrIso φ x y).trans (hpair ▸ isoC)⟩
  · obtain ⟨isoC⟩ := hconsec (φ y)
    have hpair : s(φ x, φ y) = s(φ y, φ y + 1) := by rw [h2, Sym2.eq_swap]
    exact ⟨(contractEdgeCongrIso φ x y).trans (hpair ▸ isoC)⟩

private lemma iso_induce_range {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) : Nonempty (H ≃g G.induce (Set.range f)) :=
  ⟨{ toEquiv := Equiv.ofInjective f f.injective, map_rel_iff' := f.map_adj_iff }⟩

/-- If `G` contains an induced `cycleGraph 5`, then there exists an edge `e ∈ G.edgeSet` such that
`G.contractEdge e` contains an induced `cycleGraph 4`. -/
theorem exists_contractEdge_embedding_cycleGraph_four_of_cycleGraph_five {V : Type*}
    {G : SimpleGraph V} (hC5 : Nonempty (cycleGraph 5 ↪g G)) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  obtain ⟨f⟩ := hC5
  let S : Set V := Set.range f
  have hu : f 0 ∈ S := ⟨0, rfl⟩
  have hv : f 1 ∈ S := ⟨1, rfl⟩
  have hadj01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
  obtain ⟨isoS⟩ := iso_induce_range f
  have heS : s((⟨f 0, hu⟩ : S), ⟨f 1, hv⟩) ∈ (G.induce S).edgeSet :=
    (G.induce S).mem_edgeSet.mpr hadj01
  obtain ⟨isoC4⟩ := contractEdge_cycleGraph_iso (n := 5) (by decide) ⟨isoS.symm⟩ heS
  let emb : cycleGraph 4 ↪g G.contractEdge s(f 0, f 1) :=
    (Embedding.induce (contractProj s(f 0, f 1) '' S)).comp
      ((contractEdgeInduceSubsetIso hu hv).symm.toEmbedding.comp isoC4.symm.toEmbedding)
  exact ⟨s(f 0, f 1), G.mem_edgeSet.mpr hadj01, ⟨emb⟩⟩

/-- If `G` is isomorphic to the complete graph on `n` vertices with `2 ≤ n`, then for every edge
`e ∈ G.edgeSet`, `G.contractEdge e` is isomorphic to the complete graph on `n - 1` vertices. -/
theorem contractEdge_completeGraph_iso {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (hiso : Nonempty (G ≃g (⊤ : SimpleGraph (Fin n)))) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nonempty (G.contractEdge e ≃g (⊤ : SimpleGraph (Fin (n - 1)))) := by
  obtain ⟨φ⟩ := hiso
  induction e with | h u v =>
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  have htop_adj : (⊤ : SimpleGraph (Fin n)).Adj (φ u) (φ v) := φ.map_adj_iff.mpr hadj
  have hcard1 := htop_adj.natCard_quotient_edgeSetoid_add_one
  rw [Nat.card_fin] at hcard1
  have hcard : Nat.card (Quotient (edgeSetoid s(φ u, φ v))) = n - 1 := by
    have : 1 ≤ n := Nat.one_le_of_lt hn; omega
  let eqv : Quotient (edgeSetoid s(φ u, φ v)) ≃ Fin (n - 1) :=
    (Finite.equivFin (Quotient (edgeSetoid s(φ u, φ v)))).trans (Equiv.cast (congrArg Fin hcard))
  let isoTop : (⊤ : SimpleGraph (Fin n)).contractEdge s(φ u, φ v) ≃g
      (⊤ : SimpleGraph (Fin (n - 1))) :=
    { toEquiv := eqv
      map_rel_iff' := fun {c₁ c₂} ↦ by
        rw [top_adj, eqv.injective.ne_iff, contractEdge_adj_iff]
        refine ⟨fun hne ↦ ⟨hne, ?_⟩, fun ⟨hne, _⟩ ↦ hne⟩
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
        exact ⟨x, y, fun hxy ↦ hne (congrArg _ hxy), rfl, rfl⟩ }
  exact ⟨(contractEdgeCongrIso φ u v).trans isoTop⟩

end ContractionPropositions

/-! ### 2. $C_4$ Contraction Characterization -/

section CycleFourCharacterisation

private lemma embedding_of_contraction_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {e : Sym2 V}
    (iso : G.induce (Set.range f) ≃g (G.contractEdge e).induce (contractProj e '' Set.range f)) :
    Nonempty (H ↪g G.contractEdge e) := by
  obtain ⟨isoRange⟩ := iso_induce_range f
  exact ⟨(Embedding.induce (contractProj e '' Set.range f)).comp
    (iso.toEmbedding.comp isoRange.toEmbedding)⟩

/-- For `f : cycleGraph 4 ↪g G`, if two adjacent vertices lie outside `Set.range f`, then
contracting the edge between them preserves an induced `cycleGraph 4`. -/
theorem claim1_c4 {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (hadj : G.Adj u v) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) :=
  ⟨s(u, v), G.mem_edgeSet.mpr hadj,
    embedding_of_contraction_iso f (contractionIsoOfNotMem hu hv)⟩

/-- For `f : cycleGraph 4 ↪g G`, if `G` is connected and `Set.range f` is not a dominating set of
`G`, then some single-edge contraction of `G` contains an induced `cycleGraph 4`. -/
theorem claim2_c4 {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hconn : G.Connected) (hndom : ¬ G.IsDominatingSet (Set.range f)) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  obtain ⟨e, he, ⟨iso⟩⟩ :=
    exists_contractEdge_iso_of_not_isDominatingSet_of_nonempty (C := Set.range f)
      hconn ⟨f 0, 0, rfl⟩ hndom
  exact ⟨e, he, embedding_of_contraction_iso f iso⟩

private lemma fin4_adj_succ (i : Fin 4) : (cycleGraph 4).Adj i (i + 1) := by fin_cases i <;> decide
private lemma fin4_adj_23 (i : Fin 4) : (cycleGraph 4).Adj (i + 2) (i + 3) := by
  fin_cases i <;> decide
private lemma fin4_adj_30 (i : Fin 4) : (cycleGraph 4).Adj (i + 3) i := by fin_cases i <;> decide
private lemma fin4_not_adj_02 (i : Fin 4) : ¬ (cycleGraph 4).Adj i (i + 2) := by
  fin_cases i <;> decide
private lemma fin4_not_adj_13 (i : Fin 4) : ¬ (cycleGraph 4).Adj (i + 1) (i + 3) := by
  fin_cases i <;> decide
private lemma fin4_ne_add_two (i : Fin 4) : i ≠ i + 2 := by fin_cases i <;> decide
private lemma fin4_ne_13 (i : Fin 4) : i + 1 ≠ i + 3 := by fin_cases i <;> decide

private lemma ncard_range_cycleFour {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G) :
    (Set.range f).ncard = 4 := by
  rw [Set.ncard_range_of_injective f.injective, Nat.card_fin]

private lemma eq_adj_pair_or_diag_pair_of_ncard_eq_two {V : Type*} {G : SimpleGraph V}
    (f : cycleGraph 4 ↪g G) {S : Set V} (hS : S ⊆ Set.range f) (hcard : S.ncard = 2) :
    (∃ i : Fin 4, S = {f i, f (i + 1)}) ∨ (∃ i : Fin 4, S = {f i, f (i + 2)}) := by
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hcard
  obtain ⟨a, rfl⟩ := hS (Set.mem_insert x {y})
  obtain ⟨b, rfl⟩ := hS (Set.mem_insert_of_mem (f a) rfl)
  have hab : a ≠ b := fun h ↦ hxy (congrArg f h)
  have hcases : b = a + 1 ∨ a = b + 1 ∨ b = a + 2 := by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | decide
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inl ⟨b, Set.pair_comm (f (b + 1)) (f b)⟩
  · exact Or.inr ⟨a, rfl⟩

/-- For `f : cycleGraph 4 ↪g G`, if a vertex `v ∉ Set.range f` has `1` neighbor in `Set.range f`,
exactly two adjacent neighbors `{f i, f (i + 1)}` in `Set.range f`, or `3` neighbors in
`Set.range f`, then some single-edge contraction of `G` contains an induced `cycleGraph 4`. -/
theorem claim3_c4 {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    {v : V} (hv : v ∉ Set.range f)
    (hN : (G.neighborSet v ∩ Set.range f).ncard = 1 ∨
      (∃ i : Fin 4, G.neighborSet v ∩ Set.range f = {f i, f (i + 1)}) ∨
      (G.neighborSet v ∩ Set.range f).ncard = 3) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  let C : Set V := Set.range f
  have hC_fin : C.Finite := Set.finite_range f
  rcases hN with h1 | ⟨i, h2⟩ | h3
  · obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp h1
    have hu_mem : u ∈ G.neighborSet v ∩ C := hu_eq ▸ Set.mem_singleton u
    have hsub : (G.neighborSet v ∩ C) \ {u} ⊆ G.neighborSet u ∩ C := by
      rw [hu_eq, Set.sdiff_self]; exact Set.empty_subset _
    exact ⟨s(u, v), G.mem_edgeSet.mpr hu_mem.1.symm,
      embedding_of_contraction_iso f (contractionIsoOfSubsetNeighbors hv hsub)⟩
  · have hfi_mem : f i ∈ G.neighborSet v ∩ C := h2 ▸ Set.mem_insert (f i) {f (i + 1)}
    have hadj_i : G.Adj (f i) (f (i + 1)) := f.map_adj_iff.mpr (fin4_adj_succ i)
    have hsub : (G.neighborSet v ∩ C) \ {f i} ⊆ G.neighborSet (f i) ∩ C := by
      intro w ⟨hw, hwne⟩; rw [h2] at hw
      rcases hw with rfl | rfl
      · exact absurd rfl hwne
      · exact ⟨hadj_i, ⟨i + 1, rfl⟩⟩
    exact ⟨s(f i, v), G.mem_edgeSet.mpr hfi_mem.1.symm,
      embedding_of_contraction_iso f (contractionIsoOfSubsetNeighbors hv hsub)⟩
  · have hdiff_card : (C \ (G.neighborSet v ∩ C)).ncard = 1 := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset
        (s := G.neighborSet v ∩ C) (t := C) Set.inter_subset_right hC_fin
      have hC4 : C.ncard = 4 := ncard_range_cycleFour f
      change (G.neighborSet v ∩ C).ncard = 3 at h3; omega
    obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hw_mem : w ∈ C \ (G.neighborSet v ∩ C) := hw_eq ▸ Set.mem_singleton w
    obtain ⟨j, rfl⟩ := hw_mem.1
    let u := f (j + 2)
    have hu_ne_fj : u ≠ f j := f.injective.ne (fin4_ne_add_two j).symm
    have hu_in_N : u ∈ G.neighborSet v ∩ C := by
      by_contra hnot
      exact hu_ne_fj (Set.mem_singleton_iff.mp (hw_eq ▸ ⟨⟨j + 2, rfl⟩, hnot⟩))
    have hsub : (G.neighborSet v ∩ C) \ {u} ⊆ G.neighborSet u ∩ C := by
      rintro z ⟨⟨hzv, k, rfl⟩, hzne⟩
      have hkj : k ≠ j := fun h ↦ hw_mem.2 (h ▸ ⟨hzv, ⟨k, rfl⟩⟩)
      have hkj2 : k ≠ j + 2 := fun h ↦ hzne (congrArg f h)
      have hadj_jk : (cycleGraph 4).Adj (j + 2) k := by
        fin_cases j <;> fin_cases k <;>
          first | exact absurd rfl hkj | exact absurd rfl hkj2 | decide
      exact ⟨f.map_adj_iff.mpr hadj_jk, ⟨k, rfl⟩⟩
    exact ⟨s(u, v), G.mem_edgeSet.mpr hu_in_N.1.symm,
      embedding_of_contraction_iso f (contractionIsoOfSubsetNeighbors hv hsub)⟩

/-- For `f : cycleGraph 4 ↪g G` on a finite vertex type `V`, if `(Set.range f)ᶜ` is an independent
set and every vertex outside `Set.range f` has neighborhood `{p, r}` in `Set.range f` for two fixed
nonadjacent vertices `p, r ∈ Set.range f`, then `G` is isomorphic to
`completeBipartiteGraph (Fin 2) (Fin ((Set.range f)ᶜ.ncard + 2))`. -/
theorem claim4_c4_ncard {V : Type*} [Finite V] {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hindep : G.IsIndepSet (Set.range f)ᶜ)
    {p r : V} (hp : p ∈ Set.range f) (hr : r ∈ Set.range f) (hne : p ≠ r) (hnadj : ¬ G.Adj p r)
    (hN : ∀ v, v ∉ Set.range f → G.neighborSet v ∩ Set.range f = {p, r}) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin ((Set.range f)ᶜ.ncard + 2))) := by
  classical
  obtain ⟨i, rfl⟩ := hp; obtain ⟨j, rfl⟩ := hr
  have hij : i ≠ j := fun h ↦ hne (congrArg f h)
  have hnij : ¬ (cycleGraph 4).Adj i j := mt f.map_adj_iff.mpr hnadj
  have hj_eq : j = i + 2 := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact absurd (by decide) hnij | rfl
  subst hj_eq
  let C : Set V := Set.range f
  let L : Set V := {f i, f (i + 2)}
  let D : Set V := {f (i + 1), f (i + 3)}
  let R : Set V := D ∪ Cᶜ
  have hnotL_of_D : ∀ {x : V}, x ∈ D → x ∉ L := by
    rintro _ (rfl | rfl) (h | h) <;> exact absurd (f.injective h) (by fin_cases i <;> decide)
  have hC_eq : C = L ∪ D := by
    ext x
    simp only [C, L, D, Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> exact ⟨_, rfl⟩⟩
    subst hk
    have hk_cases : k = i ∨ k = i + 2 ∨ k = i + 1 ∨ k = i + 3 := by
      fin_cases i <;> fin_cases k <;> decide
    rcases hk_cases with rfl | rfl | rfl | rfl
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have hdisj_LR : Disjoint L R :=
    Disjoint.union_right (Set.disjoint_left.mpr fun _ hxL hxD ↦ hnotL_of_D hxD hxL)
      (Set.disjoint_left.mpr fun _ hxL hx ↦ by rcases hxL with rfl | rfl <;> exact hx ⟨_, rfl⟩)
  have hmem_R_iff : ∀ {x : V}, x ∈ R ↔ x ∉ L := fun {x} ↦
    ⟨fun hx hxL ↦ Set.disjoint_left.mp hdisj_LR hxL hx, fun hxL ↦
      if hxC : x ∈ C then Or.inl ((hC_eq ▸ hxC : x ∈ L ∪ D).resolve_left hxL) else Or.inr hxC⟩
  have hdisj_DCc : Disjoint D Cᶜ := by
    rw [Set.disjoint_left]
    rintro _ (rfl | rfl) hx <;> exact hx ⟨_, rfl⟩
  have hR_card : Nat.card R = Cᶜ.ncard + 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq hdisj_DCc,
      Set.ncard_pair (f.injective.ne (fin4_ne_13 i)), Nat.add_comm]
  let eL : Fin 2 ≃ L :=
    { toFun := fun | 0 => ⟨f i, Or.inl rfl⟩ | 1 => ⟨f (i + 2), Or.inr rfl⟩
      invFun := fun x ↦ if x.1 = f i then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hne.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hne.symm] }
  let eR : R ≃ Fin (Cᶜ.ncard + 2) :=
    (Finite.equivFin R).trans (Equiv.cast (congrArg Fin hR_card))
  let φ : V ≃ Fin 2 ⊕ Fin (Cᶜ.ncard + 2) :=
    { toFun := fun x ↦
        if hx : x ∈ L then .inl (eL.symm ⟨x, hx⟩) else .inr (eR ⟨x, hmem_R_iff.mpr hx⟩)
      invFun := fun | .inl a => (eL a).1 | .inr b => (eR.symm b).1
      left_inv := fun x ↦ by by_cases hx : x ∈ L <;> simp [hx]
      right_inv := fun s ↦ by
        rcases s with a | b
        · simp [(eL a).2]
        · simp [hmem_R_iff.mp (eR.symm b).2] }
  have hL_indep : G.IsIndepSet L := by
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    exacts [absurd rfl hxy, hnadj, fun h ↦ hnadj h.symm, absurd rfl hxy]
  have hR_indep : G.IsIndepSet R := by
    have hD_indep : G.IsIndepSet D := by
      rintro x (rfl | rfl) y (rfl | rfl) hxy
      exacts [absurd rfl hxy, mt f.map_adj_iff.mp (fin4_not_adj_13 i),
        fun h ↦ mt f.map_adj_iff.mp (fin4_not_adj_13 i) h.symm, absurd rfl hxy]
    have hDCc_nadj : ∀ {d z : V}, d ∈ D → z ∉ C → ¬ G.Adj d z := by
      intro d z hdD hzCc hadj
      obtain ⟨k, rfl⟩ : ∃ k, f k = d := by rcases hdD with rfl | rfl <;> exact ⟨_, rfl⟩
      have hmem : f k ∈ L := by
        have : f k ∈ G.neighborSet z ∩ C := ⟨hadj.symm, ⟨k, rfl⟩⟩
        rwa [hN z hzCc] at this
      exact hnotL_of_D hdD hmem
    intro x hx y hy hxy hadj
    rcases hx with hxD | hxCc <;> rcases hy with hyD | hyCc
    · exact hD_indep hxD hyD hxy hadj
    · exact hDCc_nadj hxD hyCc hadj
    · exact hDCc_nadj hyD hxCc hadj.symm
    · exact hindep hxCc hyCc hxy hadj
  have hLR_adj : ∀ x ∈ L, ∀ y ∈ R, G.Adj x y := by
    intro x hx y hy
    rcases hy with (rfl | rfl) | hyCc
    · rcases hx with rfl | rfl <;> exact f.map_adj_iff.mpr (by fin_cases i <;> decide)
    · rcases hx with rfl | rfl <;> exact f.map_adj_iff.mpr (by fin_cases i <;> decide)
    · have hx_in : x ∈ G.neighborSet y ∩ C := by rwa [hN y hyCc]
      exact hx_in.1.symm
  refine ⟨{ toEquiv := φ, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
  · simp only [φ, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, completeBipartiteGraph_adj]
    exact ⟨by simp, fun hadj ↦ False.elim (hL_indep hx hy hadj.ne hadj)⟩
  · simp only [φ, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, completeBipartiteGraph_adj]
    exact ⟨fun _ ↦ hLR_adj x hx y (hmem_R_iff.mpr hy), fun _ ↦ by simp⟩
  · simp only [φ, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, completeBipartiteGraph_adj]
    exact ⟨fun _ ↦ (hLR_adj y hy x (hmem_R_iff.mpr hx)).symm, fun _ ↦ by simp⟩
  · simp only [φ, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, completeBipartiteGraph_adj]
    exact ⟨by simp,
      fun hadj ↦ False.elim (hR_indep (hmem_R_iff.mpr hx) (hmem_R_iff.mpr hy) hadj.ne hadj)⟩

/-- For `f : cycleGraph 4 ↪g G` on a finite vertex type `V`, if `(Set.range f)ᶜ` is an independent
set and every vertex outside `Set.range f` has the exact same two nonadjacent neighbors `{p, r}` in
`Set.range f`, then `G` is isomorphic to `completeBipartiteGraph (Fin 2) (Fin l)` for some
`l ≥ 2`. -/
theorem claim4_c4 {V : Type*} [Finite V] {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hindep : G.IsIndepSet (Set.range f)ᶜ)
    {p r : V} (hp : p ∈ Set.range f) (hr : r ∈ Set.range f) (hne : p ≠ r) (hnadj : ¬ G.Adj p r)
    (hN : ∀ v, v ∉ Set.range f → G.neighborSet v ∩ Set.range f = {p, r}) :
    ∃ l ≥ 2, Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin l)) :=
  ⟨(Set.range f)ᶜ.ncard + 2, Nat.le_add_left 2 _,
    claim4_c4_ncard f hindep hp hr hne hnadj hN⟩

/-- For `f : cycleGraph 4 ↪g G`, if `(Set.range f)ᶜ` has cardinality `1` and the unique vertex
outside `Set.range f` is adjacent to all vertices of `Set.range f`, then `G` is isomorphic to
`wheelFourGraph` ($W_4$). -/
theorem claim5_c4 {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hcard : (Set.range f)ᶜ.ncard = 1)
    (hadj : ∀ v, v ∉ Set.range f → Set.range f ⊆ G.neighborSet v) :
    Nonempty (G ≃g wheelFourGraph) := by
  classical
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
  have hw_notMem : w ∉ Set.range f := fun h ↦
    (hw.symm ▸ Set.mem_singleton w : w ∈ (Set.range f)ᶜ) h
  let φ : Fin 1 ⊕ Fin 4 → V | .inl _ => w | .inr i => f i
  have hφ_inj : Function.Injective φ := by
    rintro (a | i) (b | j) heq
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd heq.symm fun h ↦ hw_notMem ⟨j, h⟩
    · exact absurd heq fun h ↦ hw_notMem ⟨i, h⟩
    · exact congrArg Sum.inr (f.injective heq)
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    by_cases hx : x ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx; exact ⟨.inr i, rfl⟩
    · have hx_mem : x ∈ (Set.range f)ᶜ := hx
      rw [hw, Set.mem_singleton_iff] at hx_mem
      exact ⟨.inl 0, hx_mem.symm⟩
  let iso : wheelFourGraph ≃g G :=
    { toEquiv := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (φ x) (φ y) ↔ wheelFourGraph.Adj x y
        rcases x with a | i <;> rcases y with b | j
        · exact iff_of_false (G.loopless.irrefl w) (by simp)
        · exact iff_of_true (hadj w hw_notMem ⟨j, rfl⟩) (by simp)
        · exact iff_of_true (hadj w hw_notMem ⟨i, rfl⟩).symm (by simp)
        · simp [φ, wheelFourGraph_adj, f.map_adj_iff] }
  exact ⟨iso.symm⟩

/-- For `f : cycleGraph 4 ↪g G`, if `(Set.range f)ᶜ` is an independent set of cardinality `2` and
both outside vertices are adjacent to all vertices of `Set.range f`, then `G` is isomorphic to
`twoJoinCycleFourGraph` ($E_2 \vee C_4$). -/
theorem claim6_c4 {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    (hcard : (Set.range f)ᶜ.ncard = 2) (hindep : G.IsIndepSet (Set.range f)ᶜ)
    (hadj : ∀ v, v ∉ Set.range f → Set.range f ⊆ G.neighborSet v) :
    Nonempty (G ≃g twoJoinCycleFourGraph) := by
  classical
  obtain ⟨w₀, w₁, hwne, hw⟩ := Set.ncard_eq_two.mp hcard
  have hw₀ : w₀ ∉ Set.range f := fun h ↦
    (hw.symm ▸ Set.mem_insert w₀ {w₁} : w₀ ∈ (Set.range f)ᶜ) h
  have hw₁ : w₁ ∉ Set.range f := fun h ↦
    (hw.symm ▸ Set.mem_insert_of_mem w₀ rfl : w₁ ∈ (Set.range f)ᶜ) h
  have hnadj_w : ¬ G.Adj w₀ w₁ := hindep hw₀ hw₁ hwne
  let φ : Fin 2 ⊕ Fin 4 → V | .inl 0 => w₀ | .inl 1 => w₁ | .inr i => f i
  have hφ_inj : Function.Injective φ := by
    rintro (a | i) (b | j) heq
    · fin_cases a <;> fin_cases b <;> dsimp only [φ] at heq <;>
        first | rfl | exact absurd heq hwne | exact absurd heq.symm hwne
    · fin_cases a <;> dsimp only [φ] at heq <;>
        [exact absurd heq.symm fun h ↦ hw₀ ⟨j, h⟩; exact absurd heq.symm fun h ↦ hw₁ ⟨j, h⟩]
    · fin_cases b <;> dsimp only [φ] at heq <;>
        [exact absurd heq fun h ↦ hw₀ ⟨i, h⟩; exact absurd heq fun h ↦ hw₁ ⟨i, h⟩]
    · exact congrArg Sum.inr (f.injective heq)
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    by_cases hx : x ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx; exact ⟨.inr i, rfl⟩
    · have hx_mem : x ∈ (Set.range f)ᶜ := hx
      rw [hw] at hx_mem
      rcases hx_mem with rfl | rfl
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inl 1, rfl⟩
  let iso : twoJoinCycleFourGraph ≃g G :=
    { toEquiv := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (φ x) (φ y) ↔ twoJoinCycleFourGraph.Adj x y
        rcases x with a | i <;> rcases y with b | j
        · fin_cases a <;> fin_cases b <;> dsimp only [φ]
          exacts [iff_of_false (G.loopless.irrefl w₀) (by simp), iff_of_false hnadj_w (by simp),
            iff_of_false (fun h ↦ hnadj_w h.symm) (by simp),
            iff_of_false (G.loopless.irrefl w₁) (by simp)]
        · fin_cases a <;> dsimp only [φ]
          exacts [iff_of_true (hadj w₀ hw₀ ⟨j, rfl⟩) (by simp),
            iff_of_true (hadj w₁ hw₁ ⟨j, rfl⟩) (by simp)]
        · fin_cases b <;> dsimp only [φ]
          exacts [iff_of_true (hadj w₀ hw₀ ⟨i, rfl⟩).symm (by simp),
            iff_of_true (hadj w₁ hw₁ ⟨i, rfl⟩).symm (by simp)]
        · simp [φ, twoJoinCycleFourGraph_adj, f.map_adj_iff] }
  exact ⟨iso.symm⟩

/-- For `f : cycleGraph 4 ↪g G`, if three pairwise distinct vertices `u, v, w` outside `Set.range f`
are each adjacent to all four vertices of `Set.range f`, then some single-edge contraction of `G`
contains an induced `cycleGraph 4`. -/
theorem claim8_c4 {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    {u v w : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (hw : w ∉ Set.range f)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huC : Set.range f ⊆ G.neighborSet u)
    (hvC : Set.range f ⊆ G.neighborSet v)
    (hwC : Set.range f ⊆ G.neighborSet w) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  by_cases hadj_vw : G.Adj v w
  · exact claim1_c4 f hv hw hadj_vw
  · let g : cycleGraph 4 ↪g G :=
      cycleFourEmbeddingOfEdges (v₀ := f 0) (v₁ := v) (v₂ := f 2) (v₃ := w)
        (f.injective.ne (by decide)) hvw
        (hvC ⟨0, rfl⟩).symm (hvC ⟨2, rfl⟩) (hwC ⟨2, rfl⟩).symm (hwC ⟨0, rfl⟩)
        (mt f.map_adj_iff.mp (by decide)) hadj_vw
    have hu_g : u ∉ Set.range g := by
      rintro ⟨k, hk⟩; fin_cases k
      exacts [hu ⟨0, (rfl : g 0 = f 0).symm.trans hk⟩, huv ((rfl : g 1 = v).symm.trans hk).symm,
        hu ⟨2, (rfl : g 2 = f 2).symm.trans hk⟩, huw ((rfl : g 3 = w).symm.trans hk).symm]
    have hf1_g : f 1 ∉ Set.range g := by
      rintro ⟨k, hk⟩; fin_cases k
      exacts [absurd (f.injective ((rfl : g 0 = f 0).symm.trans hk)) (by decide),
        hv ⟨1, hk.symm.trans (rfl : g 1 = v)⟩,
        absurd (f.injective ((rfl : g 2 = f 2).symm.trans hk)) (by decide),
        hw ⟨1, hk.symm.trans (rfl : g 3 = w)⟩]
    exact claim1_c4 g hu_g hf1_g (huC ⟨1, rfl⟩)

private lemma exists_contractEdge_of_diag_neighbors_and_adj_succ {V : Type*} {G : SimpleGraph V}
    (f : cycleGraph 4 ↪g G) {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f)
    (huv : u ≠ v) (i : Fin 4) (hvN : G.neighborSet v ∩ Set.range f = {f i, f (i + 2)})
    (hu_adj : G.Adj u (f (i + 1))) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  have hmem_fi : f i ∈ G.neighborSet v ∩ Set.range f := hvN ▸ Set.mem_insert (f i) {f (i + 2)}
  have hmem_fi2 : f (i + 2) ∈ G.neighborSet v ∩ Set.range f :=
    hvN ▸ Set.mem_insert_of_mem (f i) rfl
  have hnv_fi3 : ¬ G.Adj v (f (i + 3)) := by
    intro hadj
    have hmem : f (i + 3) ∈ G.neighborSet v ∩ Set.range f := ⟨hadj, ⟨i + 3, rfl⟩⟩
    rw [hvN] at hmem
    rcases hmem with h | h <;> exact absurd (f.injective h) (by fin_cases i <;> decide)
  let g : cycleGraph 4 ↪g G :=
    cycleFourEmbeddingOfEdges (v₀ := f i) (v₁ := v) (v₂ := f (i + 2)) (v₃ := f (i + 3))
      (f.injective.ne (fin4_ne_add_two i)) (fun h ↦ hv ⟨i + 3, h.symm⟩)
      hmem_fi.1.symm hmem_fi2.1
      (f.map_adj_iff.mpr (fin4_adj_23 i)) (f.map_adj_iff.mpr (fin4_adj_30 i))
      (mt f.map_adj_iff.mp (fin4_not_adj_02 i)) hnv_fi3
  have hu_g : u ∉ Set.range g := by
    rintro ⟨k, hk⟩
    fin_cases k
    exacts [hu ⟨i, (rfl : g 0 = f i).symm.trans hk⟩, huv ((rfl : g 1 = v).symm.trans hk).symm,
      hu ⟨i + 2, (rfl : g 2 = f (i + 2)).symm.trans hk⟩,
      hu ⟨i + 3, (rfl : g 3 = f (i + 3)).symm.trans hk⟩]
  have hf1_g : f (i + 1) ∉ Set.range g := by
    rintro ⟨k, hk⟩; fin_cases k
    exacts [absurd (f.injective ((rfl : g 0 = f i).symm.trans hk)) (by fin_cases i <;> decide),
      hv ⟨i + 1, hk.symm.trans (rfl : g 1 = v)⟩,
      absurd (f.injective ((rfl : g 2 = f (i + 2)).symm.trans hk)) (by fin_cases i <;> decide),
      absurd (f.injective ((rfl : g 3 = f (i + 3)).symm.trans hk)) (by fin_cases i <;> decide)]
  exact claim1_c4 g hu_g hf1_g hu_adj

/-- For `f : cycleGraph 4 ↪g G`, if two vertices `u, v ∉ Set.range f` each have `2` neighbors in
`Set.range f` and their neighborhoods in `Set.range f` are disjoint, then some single-edge
contraction of `G` contains an induced `cycleGraph 4`. -/
theorem claim9_c4 {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f)
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 2)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 2)
    (hdisj : Disjoint (G.neighborSet u ∩ Set.range f) (G.neighborSet v ∩ Set.range f)) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  rcases eq_adj_pair_or_diag_pair_of_ncard_eq_two f Set.inter_subset_right hv_card with
    h_adj | ⟨i, hvN⟩
  · exact claim3_c4 f hv (Or.inr (Or.inl h_adj))
  · have huv : u ≠ v := by
      rintro rfl
      have hempty := Set.disjoint_iff_inter_eq_empty.mp hdisj
      rw [Set.inter_self] at hempty; rw [hempty, Set.ncard_empty] at hu_card; omega
    have hsub : G.neighborSet u ∩ Set.range f ⊆ {f (i + 1), f (i + 3)} := by
      rintro x ⟨hxu, k, rfl⟩
      have hnot : f k ∉ ({f i, f (i + 2)} : Set V) :=
        hvN ▸ Set.disjoint_left.mp hdisj ⟨hxu, ⟨k, rfl⟩⟩
      have hk_ne_i : k ≠ i := fun h ↦ hnot (Or.inl (congrArg f h))
      have hk_ne_i2 : k ≠ i + 2 := fun h ↦ hnot (Or.inr (congrArg f h))
      have hk_cases : k = i + 1 ∨ k = i + 3 := by
        fin_cases i <;> fin_cases k <;>
          first | exact absurd rfl hk_ne_i | exact absurd rfl hk_ne_i2 | decide
      exact hk_cases.imp (congrArg f) (congrArg f)
    have hpair_card : ({f (i + 1), f (i + 3)} : Set V).ncard = 2 :=
      Set.ncard_pair (f.injective.ne (fin4_ne_13 i))
    have huN : G.neighborSet u ∩ Set.range f = {f (i + 1), f (i + 3)} :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hu_card, hpair_card])
    have hu_mem : f (i + 1) ∈ G.neighborSet u ∩ Set.range f :=
      huN ▸ Set.mem_insert (f (i + 1)) {f (i + 3)}
    exact exists_contractEdge_of_diag_neighbors_and_adj_succ f hu hv huv i hvN hu_mem.1

/-- For `f : cycleGraph 4 ↪g G`, if two vertices `u, v ∉ Set.range f` satisfy
`(G.neighborSet v ∩ Set.range f).ncard = 2` and `(G.neighborSet u ∩ Set.range f).ncard = 4`, then
some single-edge contraction of `G` contains an induced `cycleGraph 4`. -/
theorem claim10_c4 {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G)
    {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 2)
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 4) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  rcases eq_adj_pair_or_diag_pair_of_ncard_eq_two f Set.inter_subset_right hv_card with
    h_adj | ⟨i, hvN⟩
  · exact claim3_c4 f hv (Or.inr (Or.inl h_adj))
  · have huv : u ≠ v := fun h ↦ by rw [h, hv_card] at hu_card; omega
    have huN : G.neighborSet u ∩ Set.range f = Set.range f :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right
        (by rw [hu_card, ncard_range_cycleFour f])
    have hu_mem : f (i + 1) ∈ G.neighborSet u ∩ Set.range f :=
      huN.symm ▸ ⟨i + 1, rfl⟩
    exact exists_contractEdge_of_diag_neighbors_and_adj_succ f hu hv huv i hvN hu_mem.1

/-- Let `G` be a finite connected simple graph containing an induced `cycleGraph 4`. Then `G` is
isomorphic to `completeBipartiteGraph (Fin 2) (Fin l)` for some `l ≥ 2`, `wheelFourGraph` ($W_4$),
or `twoJoinCycleFourGraph` ($E_2 \vee C_4$), or there exists an edge `e ∈ G.edgeSet` such that
`G.contractEdge e` contains an induced `cycleGraph 4`. -/
theorem cycleFour_contraction_characterisation {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hC4 : Nonempty (cycleGraph 4 ↪g G)) :
    (∃ l ≥ 2, Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin l))) ∨
      Nonempty (G ≃g wheelFourGraph) ∨
      Nonempty (G ≃g twoJoinCycleFourGraph) ∨
      ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  obtain ⟨f⟩ := hC4
  let C : Set V := Set.range f
  by_cases hindep : G.IsIndepSet Cᶜ
  · by_cases hdom : G.IsDominatingSet C
    · by_cases hex3 : ∃ v, v ∉ C ∧
          ((G.neighborSet v ∩ C).ncard = 1 ∨
            (∃ i : Fin 4, G.neighborSet v ∩ C = {f i, f (i + 1)}) ∨
            (G.neighborSet v ∩ C).ncard = 3)
      · obtain ⟨v, hv, hv3⟩ := hex3
        exact Or.inr (Or.inr (Or.inr (claim3_c4 f hv hv3)))
      · push Not at hex3
        have htwo_or_four : ∀ v, v ∉ C →
            (G.neighborSet v ∩ C).ncard = 2 ∨ (G.neighborSet v ∩ C).ncard = 4 := by
          intro v hv
          obtain ⟨c, hc, hvc⟩ := (G.isDominatingSet_iff C).mp hdom v hv
          have hpos : 0 < (G.neighborSet v ∩ C).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hvc, hc⟩
          have hle : (G.neighborSet v ∩ C).ncard ≤ 4 :=
            ncard_range_cycleFour f ▸ Set.ncard_le_ncard Set.inter_subset_right
          have ⟨hn1, _, hn3⟩ := hex3 v hv
          omega
        by_cases hex4 : ∃ u, u ∉ C ∧ (G.neighborSet u ∩ C).ncard = 4
        · obtain ⟨u₀, hu₀, hu₀4⟩ := hex4
          by_cases hex2 : ∃ v, v ∉ C ∧ (G.neighborSet v ∩ C).ncard = 2
          · obtain ⟨v, hv, hv2⟩ := hex2
            exact Or.inr (Or.inr (Or.inr (claim10_c4 f hu₀ hv hv2 hu₀4)))
          · push Not at hex2
            have hall_adj : ∀ v, v ∉ C → C ⊆ G.neighborSet v := by
              intro v hv
              have h4 : (G.neighborSet v ∩ C).ncard = 4 :=
                (htwo_or_four v hv).resolve_left (hex2 v hv)
              have heq := Set.eq_of_subset_of_ncard_le
                (Set.inter_subset_right : G.neighborSet v ∩ C ⊆ C)
                (by rw [h4]; exact (ncard_range_cycleFour f).le)
              exact fun x hx ↦ (heq.symm ▸ hx).1
            have hpos_Cc : 1 ≤ Cᶜ.ncard :=
              (Set.ncard_pos (Set.toFinite Cᶜ)).mpr ⟨u₀, hu₀⟩
            by_cases hc1 : Cᶜ.ncard = 1
            · exact Or.inr (Or.inl (claim5_c4 f hc1 hall_adj))
            · by_cases hc2 : Cᶜ.ncard = 2
              · exact Or.inr (Or.inr (Or.inl (claim6_c4 f hc2 hindep hall_adj)))
              · have hge3 : 3 ≤ Nat.card (Cᶜ : Set V) := by rw [Nat.card_coe_set_eq]; omega
                let eCc := (Finite.equivFin (Cᶜ : Set V)).symm
                let x₀ := eCc ⟨0, by omega⟩; let x₁ := eCc ⟨1, by omega⟩
                let x₂ := eCc ⟨2, by omega⟩
                have h01 : x₀.1 ≠ x₁.1 := Subtype.coe_ne_coe.mpr
                  (eCc.injective.ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)))
                have h02 : x₀.1 ≠ x₂.1 := Subtype.coe_ne_coe.mpr
                  (eCc.injective.ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by decide)))
                have h12 : x₁.1 ≠ x₂.1 := Subtype.coe_ne_coe.mpr
                  (eCc.injective.ne (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)))
                exact Or.inr (Or.inr (Or.inr (claim8_c4 f x₀.2 x₁.2 x₂.2 h01 h02 h12
                  (hall_adj x₀.1 x₀.2) (hall_adj x₁.1 x₁.2) (hall_adj x₂.1 x₂.2))))
        · push Not at hex4
          have hall_diag : ∀ v, v ∉ C →
              G.neighborSet v ∩ C = {f 0, f 2} ∨ G.neighborSet v ∩ C = {f 1, f 3} := by
            intro v hv
            have h2 : (G.neighborSet v ∩ C).ncard = 2 :=
              (htwo_or_four v hv).resolve_right (hex4 v hv)
            rcases eq_adj_pair_or_diag_pair_of_ncard_eq_two f Set.inter_subset_right h2 with
              ⟨i, hi⟩ | ⟨i, hi⟩
            · exact absurd hi ((hex3 v hv).2.1 i)
            · fin_cases i
              exacts [Or.inl hi, Or.inr hi, Or.inl (hi.trans (Set.pair_comm (f 2) (f 0))),
                Or.inr (hi.trans (Set.pair_comm (f 3) (f 1)))]
          by_cases hall02 : ∀ v, v ∉ C → G.neighborSet v ∩ C = {f 0, f 2}
          · exact Or.inl (claim4_c4 f hindep ⟨0, rfl⟩ ⟨2, rfl⟩
              (f.injective.ne (by decide)) (mt f.map_adj_iff.mp (by decide)) hall02)
          · push Not at hall02
            obtain ⟨v₀, hv₀, hv₀_ne⟩ := hall02
            have hv₀_eq : G.neighborSet v₀ ∩ C = {f 1, f 3} :=
              (hall_diag v₀ hv₀).resolve_left hv₀_ne
            by_cases hall13 : ∀ v, v ∉ C → G.neighborSet v ∩ C = {f 1, f 3}
            · exact Or.inl (claim4_c4 f hindep ⟨1, rfl⟩ ⟨3, rfl⟩
                (f.injective.ne (by decide)) (mt f.map_adj_iff.mp (by decide)) hall13)
            · push Not at hall13
              obtain ⟨u₀, hu₀, hu₀_ne⟩ := hall13
              have hu₀_eq : G.neighborSet u₀ ∩ C = {f 0, f 2} :=
                (hall_diag u₀ hu₀).resolve_right hu₀_ne
              have hu₀_card : (G.neighborSet u₀ ∩ C).ncard = 2 :=
                (htwo_or_four u₀ hu₀).resolve_right (hex4 u₀ hu₀)
              have hv₀_card : (G.neighborSet v₀ ∩ C).ncard = 2 :=
                (htwo_or_four v₀ hv₀).resolve_right (hex4 v₀ hv₀)
              have hdisj : Disjoint (G.neighborSet u₀ ∩ C) (G.neighborSet v₀ ∩ C) := by
                rw [hu₀_eq, hv₀_eq, Set.disjoint_left]
                rintro _ (rfl | rfl) (h | h) <;> exact absurd (f.injective h) (by decide)
              exact Or.inr (Or.inr (Or.inr (claim9_c4 f hu₀ hv₀ hu₀_card hv₀_card hdisj)))
    · exact Or.inr (Or.inr (Or.inr (claim2_c4 f hconn hdom)))
  · rw [IsIndepSet, Set.Pairwise] at hindep; push Not at hindep
    obtain ⟨u, hu, v, hv, _, hadj⟩ := hindep
    exact Or.inr (Or.inr (Or.inr (claim1_c4 f hu hv hadj)))

end CycleFourCharacterisation

end Papers.arxiv_2107_10660
