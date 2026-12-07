module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamar Chidiac, Winfried Hochstättler,
   "Independent Hyperplanes in Oriented Paving Matroids", arXiv:2101.12290v1,
   https://arxiv.org/abs/2101.12290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2101_12290.Defs

import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Delete


/-!
# Cycle Matroid `M(K_4)` Hyperplane Spectrum (`arXiv:2101.12290v1` §4)

This module formalizes the canonical graphic matroid `k4Matroid` of $K_4$ from Section 4
of Lamar Chidiac and Winfried Hochstättler's *Independent Hyperplanes
in Oriented Paving Matroids* (`arXiv:2101.12290v1`), classifying its hyperplanes into `4` multiple
hyperplanes (triangles `k4Triangle v`) and `3` independent hyperplanes (perfect matchings
`k4Matching e`) and proving that each edge lies in `2` multiple hyperplanes and `1` simple
hyperplane.

## Axioms

All results in this module are proved purely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

In `Independent_hyperplanes_in_oriented_paving_matroids.tex`,
Section 4 (lines 310–311):

- `k4Matroid`, `k4Triangle`, `k4Matching`, `k4Matroid_ground_ncard`, `k4Matroid_rank`,
  `k4Matroid_isRegular`, `k4Matroid_isOrientable`, `k4Matroid_indep_iff`, `k4Matroid_simple`,
  `k4Matroid_isPaving`, `k4Matroid_isHyperplane_iff`, `k4Matroid_isMultipleHyperplane_iff`,
  `k4Matroid_isIndepHyperplane_iff`, `k4Matroid_isSimpleHyperplane_iff`,
  `k4Matroid_multipleHyperplane_ncard`, `k4Matroid_indepHyperplane_ncard`,
  `k4Matroid_multipleHyperplane_through_ncard`, `k4Matroid_simpleHyperplane_through_ncard`.
-/

public section

open Set Matroid

namespace Papers.arxiv_2101_12290

/-! ### Cycle Matroid `M(K_4)` Hyperplane Classification -/

section K4MatroidStructure

/-- Canonical cycle matroid `M(K_4)` of the complete graph `K_4` on `4` vertices. -/
noncomputable def k4Matroid : Matroid (Sym2 (Fin 4)) :=
  (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid

/-- Unfolded definition of `k4Matroid`. -/
theorem k4Matroid_def :
    k4Matroid = (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by rfl

/-- Ground set of `k4Matroid`: all non-diagonal unordered pairs `{u, v}` (`u ≠ v`) in `Fin 4`. -/
@[simp]
theorem k4Matroid_ground :
    k4Matroid.E = {e : Sym2 (Fin 4) | ¬ e.IsDiag} := by
  rw [k4Matroid_def, Graph.cycleMatroid_ground]
  ext e; induction e with | _ u v =>
  simp [Graph.ofSimpleGraph, SimpleGraph.completeGraph_eq_top]

/-- Finiteness of `k4Matroid`. -/
instance instFiniteK4Matroid : k4Matroid.Finite := ⟨Set.toFinite _⟩

/-- The `3`-edge triangle of `K_4` opposite to vertex `v : Fin 4`. -/
def k4Triangle (v : Fin 4) : Set (Sym2 (Fin 4)) :=
  {e ∈ k4Matroid.E | v ∉ e}

/-- Unfolded definition of `k4Triangle`. -/
theorem k4Triangle_def (v : Fin 4) : k4Triangle v = {e ∈ k4Matroid.E | v ∉ e} := by rfl

/-- Membership characterization for `k4Triangle`. -/
@[simp]
theorem mem_k4Triangle_iff (v : Fin 4) (e : Sym2 (Fin 4)) :
    e ∈ k4Triangle v ↔ e ∈ k4Matroid.E ∧ v ∉ e := by rfl

/-- The `2`-edge perfect matching of `K_4` consisting of `e` and its vertex-disjoint opposite
edge. -/
def k4Matching (e : Sym2 (Fin 4)) : Set (Sym2 (Fin 4)) :=
  {f : Sym2 (Fin 4) | f = e ∨ (f ∈ k4Matroid.E ∧ ∀ v : Fin 4, ¬ (v ∈ e ∧ v ∈ f))}

/-- Unfolded definition of `k4Matching`. -/
theorem k4Matching_def (e : Sym2 (Fin 4)) :
    k4Matching e =
      {f : Sym2 (Fin 4) | f = e ∨ (f ∈ k4Matroid.E ∧ ∀ v : Fin 4, ¬ (v ∈ e ∧ v ∈ f))} := by rfl

/-- Membership characterization for `k4Matching`. -/
@[simp]
theorem mem_k4Matching_iff (e f : Sym2 (Fin 4)) :
    f ∈ k4Matching e ↔ f = e ∨ (f ∈ k4Matroid.E ∧ ∀ v : Fin 4, ¬ (v ∈ e ∧ v ∈ f)) := by rfl

private def k4EdgesFinset : Finset (Sym2 (Fin 4)) :=
  Finset.univ.filter fun e ↦ ¬ e.IsDiag

private lemma mem_k4EdgesFinset_iff (e : Sym2 (Fin 4)) :
    e ∈ k4EdgesFinset ↔ e ∈ k4Matroid.E := by
  simp [k4EdgesFinset, k4Matroid_ground]

private lemma k4EdgesFinset_coe : (k4EdgesFinset : Set (Sym2 (Fin 4))) = k4Matroid.E := by
  ext e; exact mem_k4EdgesFinset_iff e

private def k4TriangleFinset (v : Fin 4) : Finset (Sym2 (Fin 4)) :=
  k4EdgesFinset.filter fun e ↦ v ∉ e

private lemma k4TriangleFinset_coe (v : Fin 4) :
    (k4TriangleFinset v : Set (Sym2 (Fin 4))) = k4Triangle v := by
  ext e; simp [k4TriangleFinset, mem_k4EdgesFinset_iff]

/-- `k4Matroid` has `6` elements. -/
theorem k4Matroid_ground_ncard : k4Matroid.E.ncard = 6 := by
  rw [← k4EdgesFinset_coe, ncard_coe_finset]
  decide

/-- `k4Matroid` has rank `3`. -/
theorem k4Matroid_rank : k4Matroid.rank = 3 := by
  let K4 := SimpleGraph.completeGraph (Fin 4)
  let G4 := Graph.ofSimpleGraph K4
  have hrank := G4.cycleMatroid_rank_eq
  have hV : G4.vertexSet.ncard = 4 := by
    have hVuniv : G4.vertexSet = Set.univ := rfl
    rw [hVuniv, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcomp : G4.componentCount = 1 := by
    rw [Graph.componentCount_ofSimpleGraph]
    have hconn : K4.Connected := ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (by simp [K4, huv])⟩
    have _ : Subsingleton K4.ConnectedComponent := ⟨fun c₁ c₂ ↦ c₁.ind fun u ↦ c₂.ind fun v ↦
      SimpleGraph.ConnectedComponent.eq.mpr (hconn u v)⟩
    exact Nat.card_unique
  rw [← k4Matroid_def] at hrank
  omega

/-- `k4Matroid` is regular. -/
theorem k4Matroid_isRegular : k4Matroid.IsRegular := by
  rw [k4Matroid_def]
  exact Matroid.cycleMatroid_isRegular _

/-- `k4Matroid` is orientable (as every finite graphic/regular matroid is representable over `ℝ`).
-/
theorem k4Matroid_isOrientable : k4Matroid.IsOrientable :=
  (k4Matroid_isRegular.isRepresentableOver ℝ).isOrientable

private lemma k4_triangle_card : ∀ v : Fin 4, (k4TriangleFinset v).card = 3 := by decide

private lemma k4_triangle_verts :
    ∀ v : Fin 4, ∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      s(a, b) ∈ k4TriangleFinset v ∧ s(b, c) ∈ k4TriangleFinset v ∧
        s(c, a) ∈ k4TriangleFinset v := by decide

private lemma k4_three_distinct_triangle :
    ∀ u b c : Fin 4, u ≠ b → b ≠ c → u ≠ c →
      ∃ v : Fin 4, k4TriangleFinset v ⊆
        ({s(u, b), s(b, c), s(c, u)} : Finset (Sym2 (Fin 4))) := by
  decide

/-- Exact independence characterization for `k4Matroid`: `I` is independent iff `I ⊆ k4Matroid.E`,
`I.ncard ≤ 3`, and `I` contains no triangle `k4Triangle v`. -/
theorem k4Matroid_indep_iff {I : Set (Sym2 (Fin 4))} :
    k4Matroid.Indep I ↔
      I ⊆ k4Matroid.E ∧ I.ncard ≤ 3 ∧ ∀ v : Fin 4, ¬ (k4Triangle v ⊆ I) := by
  let K4 := SimpleGraph.completeGraph (Fin 4)
  let G4 := Graph.ofSimpleGraph K4
  have hG4E : G4.edgeSet = k4Matroid.E := by rw [k4Matroid_def, Graph.cycleMatroid_ground]
  constructor
  · intro hI
    refine ⟨hI.subset_ground, ?_, fun v hvI ↦ ?_⟩
    · have hle := hI.rk_eq_ncard ▸ k4Matroid.rk_le_rank I; rwa [k4Matroid_rank] at hle
    · have htri : k4Matroid.Indep (k4Triangle v) := hI.subset hvI
      rw [k4Matroid_def, Graph.cycleMatroid_indep_iff] at htri
      have hres : G4.restrict (k4Triangle v) =
          Graph.ofSimpleGraph (K4.deleteEdges (k4Matroid.E \ k4Triangle v)) := by
        rw [← Graph.ofSimpleGraph_deleteEdges,
          ← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, hG4E,
          sdiff_sdiff_cancel_left
            (fun x (hx : x ∈ k4Triangle v) ↦ ((mem_k4Triangle_iff v x).mp hx).1)]
      have hacyc : (K4.deleteEdges (k4Matroid.E \ k4Triangle v)).IsAcyclic :=
        Graph.isForest_ofSimpleGraph_iff.mp (hres ▸ htri.2)
      obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3⟩ := k4_triangle_verts v
      have hadj : ∀ {x y : Fin 4}, x ≠ y → s(x, y) ∈ k4TriangleFinset v →
          (K4.deleteEdges (k4Matroid.E \ k4Triangle v)).Adj x y := fun hne hs ↦
        SimpleGraph.deleteEdges_adj.mpr
          ⟨by simp [K4, hne], fun hsdiff ↦ hsdiff.2 ((k4TriangleFinset_coe v).subset hs)⟩
      let p := SimpleGraph.Walk.cons (hadj hab h1)
        (SimpleGraph.Walk.cons (hadj hbc h2)
          (SimpleGraph.Walk.cons (hadj hac.symm h3) SimpleGraph.Walk.nil))
      have hp : p.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨⟨?_⟩, by simp [p], ?_⟩
        · simp [p, hab, hbc, hac, hab.symm, hac.symm]
        · simp [p, hbc, hab.symm, hac.symm]
      exact hacyc p hp
  · rintro ⟨hIE, hcard, hno_tri⟩
    rw [k4Matroid_def, Graph.cycleMatroid_indep_iff, hG4E]
    refine ⟨hIE, ?_⟩
    have hres : G4.restrict I = Graph.ofSimpleGraph (K4.deleteEdges (k4Matroid.E \ I)) := by
      rw [← Graph.ofSimpleGraph_deleteEdges, ← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, hG4E,
        sdiff_sdiff_cancel_left hIE]
    rw [hres, Graph.isForest_ofSimpleGraph_iff]
    intro u p hp
    have hp3 : 3 ≤ p.length :=
      (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hp).2
    have hnodup_sup : p.support.tail.Nodup := ((SimpleGraph.Walk.isCycle_def p).mp hp).2.2
    have hlen_sup : p.support.tail.length ≤ 4 := by simpa using hnodup_sup.length_le_card
    have hlen_eq : p.support.tail.length = p.length := by
      rw [List.length_tail, p.length_support]; simp
    have hp4 : p.length ≤ 4 := hlen_eq ▸ hlen_sup
    have hpedges : (p.edges.toFinset : Set (Sym2 (Fin 4))) ⊆ I := by
      intro e he
      rw [Finset.mem_coe, List.mem_toFinset] at he
      have heE := p.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_deleteEdges, ← Graph.edgeSet_ofSimpleGraph K4] at heE
      by_contra heI
      exact heE.2 ⟨hG4E ▸ heE.1, heI⟩
    have hcard_edges : (p.edges.toFinset : Set (Sym2 (Fin 4))).ncard = p.length := by
      rw [ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
        SimpleGraph.Walk.length_edges]
    rcases Nat.lt_or_eq_of_le hp4 with hlt4 | h4
    · have hp3_eq : p.length = 3 := by omega
      cases p with
      | nil => simp at hp3_eq
      | @cons _ b _ h1 p1 =>
        cases p1 with
        | nil => simp at hp3_eq
        | @cons _ c _ h2 p2 =>
          cases p2 with
          | nil => simp at hp3_eq
          | @cons _ d _ h3 p3 =>
            cases p3 with
            | cons _ _ => simp at hp3_eq
            | nil =>
              have hnodup : ([b, c, u] : List (Fin 4)).Nodup := by simpa using hnodup_sup
              have hbc : b ≠ c := by simp_all
              have hbu : b ≠ u := by simp_all
              have hcu : c ≠ u := by simp_all
              obtain ⟨v, hv⟩ := k4_three_distinct_triangle u b c hbu.symm hbc hcu.symm
              refine hno_tri v ((k4TriangleFinset_coe v).symm.subset.trans fun e he ↦ ?_)
              apply hpedges
              rw [Finset.mem_coe, List.mem_toFinset]
              simpa [SimpleGraph.Walk.edges_cons] using hv he
    · have hle := ncard_le_ncard hpedges (Set.toFinite I)
      rw [hcard_edges, h4] at hle; omega

/-- `k4Matroid` is simple. -/
theorem k4Matroid_simple : k4Matroid.Simple := by
  refine ⟨fun I hIE hle ↦ k4Matroid_indep_iff.mpr ⟨hIE, ?_, fun v hv ↦ ?_⟩⟩
  · have hIcard : I.ncard ≤ 2 := by
      rw [← (Set.toFinite I).cast_ncard_eq] at hle; exact_mod_cast hle
    omega
  · have htricard : (k4Triangle v).ncard = 3 := by
      rw [← k4TriangleFinset_coe, ncard_coe_finset, k4_triangle_card v]
    have hIcard : I.ncard ≤ 2 := by
      rw [← (Set.toFinite I).cast_ncard_eq] at hle; exact_mod_cast hle
    have := ncard_le_ncard hv (Set.toFinite I); omega

/-- `k4Matroid` is a paving matroid. -/
theorem k4Matroid_isPaving : k4Matroid.IsPaving :=
  k4Matroid_simple.isPaving_of_rank_le_three k4Matroid_rank.le

private lemma k4_indep_triple_of_not_triangle {a b f : Sym2 (Fin 4)}
    (ha : a ∈ k4Matroid.E) (hb : b ∈ k4Matroid.E) (hf : f ∈ k4Matroid.E)
    (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f)
    (hnot : ∀ w : Fin 4, ¬ (k4TriangleFinset w ⊆ {a, b, f})) :
    k4Matroid.Indep ({a, b, f} : Set (Sym2 (Fin 4))) ∧
      ({a, b, f} : Set (Sym2 (Fin 4))).ncard = 3 := by
  have hcard : ({a, b, f} : Set (Sym2 (Fin 4))).ncard = 3 := by
    rw [ncard_insert_of_notMem (fun h ↦ by
        rcases mem_insert_iff.mp h with h | h
        · exact hab h
        · exact haf (mem_singleton_iff.mp h)) (Set.toFinite _),
      ncard_insert_of_notMem (fun h ↦ hbf (mem_singleton_iff.mp h)) (Set.toFinite _),
      ncard_singleton]
  refine ⟨k4Matroid_indep_iff.mpr ⟨fun x hx ↦ ?_, hcard.le, fun w hw ↦ hnot w fun x hx ↦ ?_⟩,
    hcard⟩
  · rcases hx with rfl | rfl | rfl <;> assumption
  · simpa using hw ((k4TriangleFinset_coe w).subset hx)

private lemma k4_triangle_extend_rk_three {v : Fin 4} {f : Sym2 (Fin 4)}
    (hfE : f ∈ k4Matroid.E) (hfv : v ∈ f) {H : Set (Sym2 (Fin 4))}
    (hTH : k4Triangle v ⊆ H) (hfH : f ∈ H) : 3 ≤ k4Matroid.rk H := by
  have hdec : ∀ u : Fin 4, ∀ g ∈ k4EdgesFinset, u ∈ g →
      ∃ a b : Sym2 (Fin 4), a ∈ k4TriangleFinset u ∧ b ∈ k4TriangleFinset u ∧
        a ≠ b ∧ ∀ w : Fin 4, ¬ (k4TriangleFinset w ⊆ {a, b, g}) := by decide
  obtain ⟨a, b, ha, hb, hab, hnot⟩ := hdec v f ((mem_k4EdgesFinset_iff _).mpr hfE) hfv
  have haT : a ∈ k4Triangle v := (k4TriangleFinset_coe v).subset ha
  have hbT : b ∈ k4Triangle v := (k4TriangleFinset_coe v).subset hb
  obtain ⟨hind, hcard⟩ := k4_indep_triple_of_not_triangle haT.1 hbT.1 hfE hab
    (fun h ↦ haT.2 (h ▸ hfv)) (fun h ↦ hbT.2 (h ▸ hfv)) hnot
  rw [← hcard, ← hind.rk_eq_ncard]
  refine k4Matroid.rk_mono fun x hx ↦ ?_
  rcases hx with rfl | rfl | rfl
  · exact hTH haT
  · exact hTH hbT
  · exact hfH

private lemma k4_matching_extend_rk_three {e₁ e₂ f : Sym2 (Fin 4)}
    (he₁ : e₁ ∈ k4Matroid.E) (he₂ : e₂ ∈ k4Matroid.E) (hf : f ∈ k4Matroid.E)
    (hdisj : ∀ v : Fin 4, ¬ (v ∈ e₁ ∧ v ∈ e₂))
    (hne₁ : f ≠ e₁) (hne₂ : f ≠ e₂) {H : Set (Sym2 (Fin 4))}
    (he₁H : e₁ ∈ H) (he₂H : e₂ ∈ H) (hfH : f ∈ H) : 3 ≤ k4Matroid.rk H := by
  have he₁₂ : e₁ ≠ e₂ := by
    intro h; subst h; induction e₁ with | _ a b =>
    exact hdisj a ⟨Sym2.mem_mk_left a b, Sym2.mem_mk_left a b⟩
  have hbad : ∀ a b : Sym2 (Fin 4), a ∈ k4EdgesFinset → b ∈ k4EdgesFinset →
      (∀ w : Fin 4, ¬ (w ∈ a ∧ w ∈ b)) → ∀ w : Fin 4,
      ¬ (a ∈ k4TriangleFinset w ∧ b ∈ k4TriangleFinset w) := by decide
  have hnot : ∀ w : Fin 4, ¬ (k4TriangleFinset w ⊆ {e₁, e₂, f}) := by
    intro w hw
    have hnotboth := hbad e₁ e₂ ((mem_k4EdgesFinset_iff _).mpr he₁)
      ((mem_k4EdgesFinset_iff _).mpr he₂) hdisj w
    have htri := k4_triangle_card w
    by_cases he₁T : e₁ ∈ k4TriangleFinset w
    · have he₂nT : e₂ ∉ k4TriangleFinset w := fun h ↦ hnotboth ⟨he₁T, h⟩
      have hsub : k4TriangleFinset w ⊆ ({e₁, f} : Finset (Sym2 (Fin 4))) := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hw hx) with rfl | hx2
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hx2 with rfl | hx3
          · exact absurd hx he₂nT
          · exact Finset.mem_insert_of_mem hx3
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); simp [htri] at hle
    · have hsub : k4TriangleFinset w ⊆ ({e₂, f} : Finset (Sym2 (Fin 4))) := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hw hx) with rfl | hx2
        · exact absurd hx he₁T
        · rcases Finset.mem_insert.mp hx2 with rfl | hx3
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hx3
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); simp [htri] at hle
  obtain ⟨hind, hcard⟩ :=
    k4_indep_triple_of_not_triangle he₁ he₂ hf he₁₂ hne₁.symm hne₂.symm hnot
  rw [← hcard, ← hind.rk_eq_ncard]
  refine k4Matroid.rk_mono fun x hx ↦ ?_
  rcases hx with rfl | rfl | rfl <;> assumption

private lemma k4_disjoint_pair_of_mem_matching {e : Sym2 (Fin 4)} (he : e ∈ k4Matroid.E) :
    ∃ opp ∈ k4Matroid.E, opp ≠ e ∧ (∀ v : Fin 4, ¬ (v ∈ e ∧ v ∈ opp)) ∧
      k4Matching e = {e, opp} := by
  have hdec : ∀ x ∈ k4EdgesFinset, ∃ y ∈ k4EdgesFinset, y ≠ x ∧
      (∀ v : Fin 4, ¬ (v ∈ x ∧ v ∈ y)) ∧
      ∀ z ∈ k4EdgesFinset, z ≠ x → (∀ v : Fin 4, ¬ (v ∈ x ∧ v ∈ z)) → z = y := by decide
  obtain ⟨opp, hopp, hne, hdisj, huniq⟩ := hdec e ((mem_k4EdgesFinset_iff e).mpr he)
  refine ⟨opp, (mem_k4EdgesFinset_iff opp).mp hopp, hne, hdisj, ?_⟩
  ext z; simp only [mem_k4Matching_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨hzE, hzdisj⟩)
    · exact Or.inl rfl
    · by_cases hzx : z = e
      · exact Or.inl hzx
      · exact Or.inr (huniq z ((mem_k4EdgesFinset_iff z).mpr hzE) hzx hzdisj)
  · rintro (rfl | hzo)
    · exact Or.inl rfl
    · rw [hzo]; exact Or.inr ⟨(mem_k4EdgesFinset_iff opp).mp hopp, hdisj⟩

private lemma k4_triangle_isMultipleHyperplane (v : Fin 4) :
    IsMultipleHyperplane k4Matroid (k4Triangle v) := by
  have hcard3 : (k4Triangle v).ncard = 3 := by
    rw [← k4TriangleFinset_coe, ncard_coe_finset, k4_triangle_card v]
  have hsubE : k4Triangle v ⊆ k4Matroid.E := fun _ h ↦ h.1
  have hrk_ge : 2 ≤ k4Matroid.rk (k4Triangle v) := by
    have hdec : ∀ u : Fin 4, ∃ a b : Sym2 (Fin 4), a ∈ k4TriangleFinset u ∧
        b ∈ k4TriangleFinset u ∧ a ≠ b := by decide
    obtain ⟨a, b, ha, hb, hab⟩ := hdec v
    have hind : k4Matroid.Indep ({a, b} : Set (Sym2 (Fin 4))) :=
      k4Matroid_simple.indep_of_encard_le_two
        (pair_subset (hsubE ((k4TriangleFinset_coe v).subset ha))
          (hsubE ((k4TriangleFinset_coe v).subset hb)))
        ((encard_insert_le {b} a).trans (by rw [encard_singleton, one_add_one_eq_two]))
    rw [← ncard_pair hab, ← hind.rk_eq_ncard]
    exact k4Matroid.rk_mono (pair_subset ((k4TriangleFinset_coe v).subset ha)
      ((k4TriangleFinset_coe v).subset hb))
  have hrk_le : k4Matroid.rk (k4Triangle v) ≤ 2 := by
    by_contra! hgt
    obtain ⟨I, hI⟩ := k4Matroid.exists_isBasis (k4Triangle v) hsubE
    have hIcard : I.ncard = k4Matroid.rk (k4Triangle v) := hI.rk_eq_ncard.symm
    have hIeq : I = k4Triangle v := eq_of_subset_of_ncard_le hI.subset (by omega) (Set.toFinite _)
    exact (k4Matroid_indep_iff.mp (hIeq ▸ hI.indep)).2.2 v Subset.rfl
  have hrk2 : k4Matroid.rk (k4Triangle v) = 2 := by omega
  have hflat : k4Matroid.IsFlat (k4Triangle v) := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun f hf ↦ ?_) (k4Matroid.subset_closure _ hsubE)
    by_contra hfnot
    have hfE : f ∈ k4Matroid.E := k4Matroid.mem_ground_of_mem_closure hf
    have hfv : v ∈ f := by_contra fun hvn ↦ hfnot ⟨hfE, hvn⟩
    have hrk3 := k4_triangle_extend_rk_three hfE hfv (subset_insert f _) (mem_insert f _)
    have hrk_ins := (k4Matroid.mem_closure_iff_rk_insert_eq
      (k4Matroid.isRkFinite_set _) hfE).mp hf
    omega
  have hH : k4Matroid.IsHyperplane (k4Triangle v) :=
    Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflat, by rw [hrk2, k4Matroid_rank]⟩
  rw [isMultipleHyperplane_iff]
  refine ⟨hH, fun hS ↦ ?_⟩
  rw [isSimpleHyperplane_iff] at hS
  rcases hS with ⟨_, e, he, hflat_sdiff⟩
  have he' : e ∈ k4Triangle v := he
  have hsdiff_card : (k4Triangle v \ {e}).ncard = 2 := by
    rw [ncard_sdiff_singleton_of_mem he', hcard3]
  have hsdiff_ind : k4Matroid.Indep (k4Triangle v \ {e}) :=
    k4Matroid_simple.indep_of_encard_le_two (sdiff_subset.trans hsubE)
      (by rw [← (Set.toFinite _).cast_ncard_eq, hsdiff_card]; norm_num)
  have hrk_ins : k4Matroid.rk (insert e (k4Triangle v \ {e})) =
      k4Matroid.rk (k4Triangle v \ {e}) := by
    rw [insert_sdiff_self_of_mem he', hrk2, hsdiff_ind.rk_eq_ncard, hsdiff_card]
  have hecl := (k4Matroid.mem_closure_iff_rk_insert_eq
    (k4Matroid.isRkFinite_set _) (hsubE he')).mpr hrk_ins
  rw [hflat_sdiff.closure] at hecl
  exact hecl.2 rfl

private lemma k4_matching_isIndepHyperplane {e : Sym2 (Fin 4)} (he : e ∈ k4Matroid.E) :
    IsIndepHyperplane k4Matroid (k4Matching e) := by
  obtain ⟨opp, hopp, hne, hdisj, hMeq⟩ := k4_disjoint_pair_of_mem_matching he
  have hind : k4Matroid.Indep (k4Matching e) := by
    rw [hMeq]
    exact k4Matroid_simple.indep_of_encard_le_two (pair_subset he hopp)
      ((encard_insert_le {opp} e).trans (by rw [encard_singleton, one_add_one_eq_two]))
  have hrk2 : k4Matroid.rk (k4Matching e) = 2 := by
    rw [hind.rk_eq_ncard, hMeq, ncard_pair hne.symm]
  have hflat : k4Matroid.IsFlat (k4Matching e) := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun f hf ↦ ?_) (k4Matroid.subset_closure _ hind.subset_ground)
    by_contra hfnot
    have hfE : f ∈ k4Matroid.E := k4Matroid.mem_ground_of_mem_closure hf
    have hfe : f ≠ e := fun h ↦ hfnot (by rw [hMeq, h]; exact mem_insert e {opp})
    have hfopp : f ≠ opp :=
      fun h ↦ hfnot (by rw [hMeq, h]; exact mem_insert_of_mem e (mem_singleton opp))
    have heM : e ∈ insert f (k4Matching e) := by
      rw [hMeq]; exact mem_insert_of_mem f (mem_insert e _)
    have hoppM : opp ∈ insert f (k4Matching e) := by
      rw [hMeq]; exact mem_insert_of_mem f (mem_insert_of_mem e (mem_singleton opp))
    have hrk3 :=
      k4_matching_extend_rk_three he hopp hfE hdisj hfe hfopp heM hoppM (mem_insert f _)
    have hrk_ins := (k4Matroid.mem_closure_iff_rk_insert_eq
      (k4Matroid.isRkFinite_set _) hfE).mp hf
    omega
  exact isIndepHyperplane_iff.mpr
    ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflat, by rw [hrk2, k4Matroid_rank]⟩, hind⟩

/-- Exact classification of all hyperplanes of `k4Matroid`: each hyperplane is either one of the
`4` triangles `k4Triangle v` or one of the `3` perfect matchings `k4Matching e`. -/
theorem k4Matroid_isHyperplane_iff {H : Set (Sym2 (Fin 4))} :
    k4Matroid.IsHyperplane H ↔
      (∃ v : Fin 4, H = k4Triangle v) ∨ (∃ e ∈ k4Matroid.E, H = k4Matching e) := by
  constructor
  · intro hH
    obtain ⟨hflat, hrk⟩ := Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH
    rw [k4Matroid_rank] at hrk
    have hrk2 : k4Matroid.rk H = 2 := by omega
    obtain ⟨I, hI⟩ := k4Matroid.exists_isBasis H hH.subset_ground
    have hIcard : I.ncard = 2 := by rw [← hI.rk_eq_ncard, hrk2]
    obtain ⟨e₁, e₂, he₁₂, hIeq⟩ := ncard_eq_two.mp hIcard
    subst hIeq
    have he₁ : e₁ ∈ k4Matroid.E := hH.subset_ground (hI.subset (mem_insert e₁ {e₂}))
    have he₂ : e₂ ∈ k4Matroid.E :=
      hH.subset_ground (hI.subset (mem_insert_of_mem e₁ (mem_singleton e₂)))
    by_cases hdisj : ∀ v : Fin 4, ¬ (v ∈ e₁ ∧ v ∈ e₂)
    · right
      obtain ⟨opp, hopp, hne, hdisj', hMeq⟩ := k4_disjoint_pair_of_mem_matching he₁
      have he₂opp : e₂ = opp := by
        have hdec : ∀ a b : Sym2 (Fin 4), a ∈ k4EdgesFinset → b ∈ k4EdgesFinset →
            a ≠ b → (∀ v : Fin 4, ¬ (v ∈ a ∧ v ∈ b)) →
            ∀ c ∈ k4EdgesFinset, c ≠ a → (∀ v : Fin 4, ¬ (v ∈ a ∧ v ∈ c)) → c = b := by decide
        exact hdec e₁ opp ((mem_k4EdgesFinset_iff _).mpr he₁)
          ((mem_k4EdgesFinset_iff _).mpr hopp) hne.symm hdisj'
          e₂ ((mem_k4EdgesFinset_iff _).mpr he₂) he₁₂.symm hdisj
      rw [he₂opp] at hI
      refine ⟨e₁, he₁, Subset.antisymm (fun f hf ↦ ?_) (hMeq ▸ hI.subset)⟩
      by_contra hfnot
      have hfE : f ∈ k4Matroid.E := hH.subset_ground hf
      have hfe₁ : f ≠ e₁ := fun h ↦ hfnot (by rw [hMeq, h]; exact mem_insert e₁ {opp})
      have hfopp : f ≠ opp :=
        fun h ↦ hfnot (by rw [hMeq, h]; exact mem_insert_of_mem e₁ (mem_singleton opp))
      have hrk3 := k4_matching_extend_rk_three he₁ hopp hfE hdisj' hfe₁ hfopp
        (hI.subset (mem_insert e₁ {opp}))
        (hI.subset (mem_insert_of_mem e₁ (mem_singleton opp))) hf
      omega
    · left
      push Not at hdisj
      have huniq : ∀ a b : Sym2 (Fin 4), a ∈ k4EdgesFinset → b ∈ k4EdgesFinset → a ≠ b →
          (∃ v : Fin 4, v ∈ a ∧ v ∈ b) →
          ∃ v : Fin 4, a ∈ k4TriangleFinset v ∧ b ∈ k4TriangleFinset v := by decide
      obtain ⟨v, hav, hbv⟩ := huniq e₁ e₂ ((mem_k4EdgesFinset_iff _).mpr he₁)
        ((mem_k4EdgesFinset_iff _).mpr he₂) he₁₂ hdisj
      have hTsub : k4Triangle v ⊆ H := by
        have hT2 : k4Triangle v ⊆ k4Matroid.closure ({e₁, e₂} : Set (Sym2 (Fin 4))) := by
          have hdec : ∀ u : Fin 4, ∀ a b : Sym2 (Fin 4), a ∈ k4TriangleFinset u →
              b ∈ k4TriangleFinset u → a ≠ b →
              ∀ c ∈ k4TriangleFinset u, c = a ∨ c = b ∨ k4TriangleFinset u = {a, b, c} := by
            decide
          intro c hc
          rcases hdec v e₁ e₂ hav hbv he₁₂ c ((k4TriangleFinset_coe v).symm.subset hc) with
            rfl | rfl | hTeq
          · exact k4Matroid.subset_closure _ (pair_subset he₁ he₂) (mem_insert c {e₂})
          · exact k4Matroid.subset_closure _ (pair_subset he₁ he₂)
              (mem_insert_of_mem e₁ (mem_singleton c))
          · have hrk_T : k4Matroid.rk (k4Triangle v) = 2 := by
              have := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp
                (k4_triangle_isMultipleHyperplane v).isHyperplane).2
              rw [k4Matroid_rank] at this; omega
            have hsub_ins : insert c ({e₁, e₂} : Set (Sym2 (Fin 4))) = k4Triangle v := by
              rw [← k4TriangleFinset_coe, hTeq]
              ext x; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
                mem_singleton_iff]; tauto
            have hrk_e₁₂ : k4Matroid.rk ({e₁, e₂} : Set (Sym2 (Fin 4))) = 2 := by
              rw [hI.indep.rk_eq_ncard, ncard_pair he₁₂]
            exact (k4Matroid.mem_closure_iff_rk_insert_eq
              (k4Matroid.isRkFinite_set _) hc.1).mpr (by rw [hsub_ins, hrk_T, hrk_e₁₂])
        exact hT2.trans ((k4Matroid.closure_subset_closure hI.subset).trans_eq hflat.closure)
      refine ⟨v, Subset.antisymm (fun f hf ↦ ?_) hTsub⟩
      by_contra hfnT
      have hfE : f ∈ k4Matroid.E := hH.subset_ground hf
      have hfv : v ∈ f := by_contra fun h ↦ hfnT ⟨hfE, h⟩
      have hrk3 := k4_triangle_extend_rk_three hfE hfv hTsub hf
      omega
  · rintro (⟨v, rfl⟩ | ⟨e, he, rfl⟩)
    · exact (k4_triangle_isMultipleHyperplane v).isHyperplane
    · exact (k4_matching_isIndepHyperplane he).isHyperplane

/-- Exact characterization of multiple hyperplanes of `k4Matroid`. -/
theorem k4Matroid_isMultipleHyperplane_iff {H : Set (Sym2 (Fin 4))} :
    IsMultipleHyperplane k4Matroid H ↔ ∃ v : Fin 4, H = k4Triangle v := by
  refine ⟨fun hM ↦ ?_, fun ⟨v, h⟩ ↦ h ▸ k4_triangle_isMultipleHyperplane v⟩
  rcases k4Matroid_isHyperplane_iff.mp hM.isHyperplane with htri | ⟨e, he, rfl⟩
  · exact htri
  · have hrk : 2 ≤ k4Matroid.rank := by rw [k4Matroid_rank]; decide
    exact absurd ((k4_matching_isIndepHyperplane he).isSimpleHyperplane_of_two_le_rank hrk)
      ((isMultipleHyperplane_iff.mp hM).2)

/-- Exact characterization of independent hyperplanes of `k4Matroid`. -/
theorem k4Matroid_isIndepHyperplane_iff {H : Set (Sym2 (Fin 4))} :
    IsIndepHyperplane k4Matroid H ↔ ∃ e ∈ k4Matroid.E, H = k4Matching e := by
  refine ⟨fun hI ↦ ?_, fun ⟨e, he, h⟩ ↦ h ▸ k4_matching_isIndepHyperplane he⟩
  rcases k4Matroid_isHyperplane_iff.mp hI.isHyperplane with ⟨v, rfl⟩ | hmatch
  · have hrk : 2 ≤ k4Matroid.rank := by rw [k4Matroid_rank]; decide
    exact absurd (hI.isSimpleHyperplane_of_two_le_rank hrk)
      ((isMultipleHyperplane_iff.mp (k4_triangle_isMultipleHyperplane v)).2)
  · exact hmatch

/-- In `k4Matroid`, every simple hyperplane is independent. -/
theorem k4Matroid_isSimpleHyperplane_iff {H : Set (Sym2 (Fin 4))} :
    IsSimpleHyperplane k4Matroid H ↔ IsIndepHyperplane k4Matroid H := by
  refine ⟨fun hS ↦ ?_, fun hI ↦ ?_⟩
  · rcases k4Matroid_isHyperplane_iff.mp hS.isHyperplane with ⟨v, rfl⟩ | hmatch
    · exact absurd hS ((isMultipleHyperplane_iff.mp (k4_triangle_isMultipleHyperplane v)).2)
    · exact k4Matroid_isIndepHyperplane_iff.mpr hmatch
  · have hrk : 2 ≤ k4Matroid.rank := by rw [k4Matroid_rank]; decide
    exact hI.isSimpleHyperplane_of_two_le_rank hrk

private lemma k4Triangle_injective : Function.Injective k4Triangle := by
  intro u v hEq
  have hdec : ∀ x y : Fin 4, k4TriangleFinset x = k4TriangleFinset y → x = y := by decide
  refine hdec u v (Finset.coe_injective ?_)
  rw [k4TriangleFinset_coe, k4TriangleFinset_coe, hEq]

/-- `k4Matroid` has `4` multiple hyperplanes. -/
theorem k4Matroid_multipleHyperplane_ncard :
    {H : Set (Sym2 (Fin 4)) | IsMultipleHyperplane k4Matroid H}.ncard = 4 := by
  have heq : {H : Set (Sym2 (Fin 4)) | IsMultipleHyperplane k4Matroid H} =
      Set.range k4Triangle := by
    ext H; rw [mem_ofPred_eq, k4Matroid_isMultipleHyperplane_iff, Set.mem_range]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
  rw [heq, ncard_range_of_injective k4Triangle_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `k4Matroid` has `3` independent hyperplanes. -/
theorem k4Matroid_indepHyperplane_ncard :
    {H : Set (Sym2 (Fin 4)) | IsIndepHyperplane k4Matroid H}.ncard = 3 := by
  let coeSet : Finset (Sym2 (Fin 4)) → Set (Sym2 (Fin 4)) := fun s ↦ (s : Set (Sym2 (Fin 4)))
  let mkPair : Sym2 (Fin 4) → Finset (Sym2 (Fin 4)) := fun e ↦
    k4EdgesFinset.filter fun f ↦ f = e ∨ ∀ v : Fin 4, ¬ (v ∈ e ∧ v ∈ f)
  let pairs : Finset (Finset (Sym2 (Fin 4))) := k4EdgesFinset.image mkPair
  have hmk : ∀ {e : Sym2 (Fin 4)}, e ∈ k4Matroid.E → coeSet (mkPair e) = k4Matching e := by
    intro e he; ext f
    simp only [coeSet, mkPair, Finset.mem_coe, Finset.mem_filter, mem_k4EdgesFinset_iff,
      mem_k4Matching_iff]
    exact ⟨fun ⟨hfE, h⟩ ↦ h.elim Or.inl fun hd ↦ Or.inr ⟨hfE, hd⟩,
      fun h ↦ h.elim (fun hfe ↦ ⟨hfe ▸ he, Or.inl hfe⟩) fun ⟨hfE, hd⟩ ↦ ⟨hfE, Or.inr hd⟩⟩
  have hcard : pairs.card = 3 := by decide
  have him : {H : Set (Sym2 (Fin 4)) | IsIndepHyperplane k4Matroid H} =
      coeSet '' (pairs : Set (Finset (Sym2 (Fin 4)))) := by
    ext H; rw [mem_ofPred_eq, k4Matroid_isIndepHyperplane_iff, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨mkPair e, Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ ((mem_k4EdgesFinset_iff _).mpr he)), hmk he⟩
    · rintro ⟨P, hP, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at hP
      obtain ⟨e, he, rfl⟩ := hP
      exact ⟨e, (mem_k4EdgesFinset_iff _).mp he, hmk ((mem_k4EdgesFinset_iff _).mp he)⟩
  rw [him, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset, hcard]

/-- Every edge `e ∈ k4Matroid.E` belongs to exactly `2` multiple hyperplanes of `k4Matroid`. -/
theorem k4Matroid_multipleHyperplane_through_ncard {e : Sym2 (Fin 4)} (he : e ∈ k4Matroid.E) :
    {H : Set (Sym2 (Fin 4)) | IsMultipleHyperplane k4Matroid H ∧ e ∈ H}.ncard = 2 := by
  let V : Finset (Fin 4) := Finset.univ.filter fun v ↦ v ∉ e
  have hVcard : V.card = 2 := by
    have hdec : ∀ x ∈ k4EdgesFinset, (Finset.univ.filter fun v : Fin 4 ↦ v ∉ x).card = 2 := by
      decide
    exact hdec e ((mem_k4EdgesFinset_iff _).mpr he)
  have him : {H : Set (Sym2 (Fin 4)) | IsMultipleHyperplane k4Matroid H ∧ e ∈ H} =
      k4Triangle '' (V : Set (Fin 4)) := by
    ext H
    simp only [mem_ofPred_eq, k4Matroid_isMultipleHyperplane_iff, mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, V]
    exact ⟨fun ⟨⟨v, h⟩, heT⟩ ↦ ⟨v, (h ▸ heT).2, h.symm⟩,
      fun ⟨v, hvn, h⟩ ↦ ⟨⟨v, h.symm⟩, h ▸ ⟨he, hvn⟩⟩⟩
  rw [him, ncard_image_of_injective _ k4Triangle_injective, ncard_coe_finset, hVcard]

/-- Every edge `e ∈ k4Matroid.E` belongs to exactly `1` simple hyperplane of `k4Matroid`. -/
theorem k4Matroid_simpleHyperplane_through_ncard {e : Sym2 (Fin 4)} (he : e ∈ k4Matroid.E) :
    {H : Set (Sym2 (Fin 4)) | IsSimpleHyperplane k4Matroid H ∧ e ∈ H}.ncard = 1 := by
  have heq : {H : Set (Sym2 (Fin 4)) | IsSimpleHyperplane k4Matroid H ∧ e ∈ H} =
      {k4Matching e} := by
    ext H
    rw [mem_ofPred_eq, k4Matroid_isSimpleHyperplane_iff, k4Matroid_isIndepHyperplane_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hef⟩
      obtain ⟨opp, hopp, hne, hdisj, hMeq⟩ := k4_disjoint_pair_of_mem_matching hf
      rw [hMeq] at hef
      rcases hef with hfe | hoppe
      · rw [hfe]
      · obtain ⟨opp', hopp', hne', hdisj', hMeq'⟩ := k4_disjoint_pair_of_mem_matching he
        have hsymm : opp' = f := by
          have hdec : ∀ a b : Sym2 (Fin 4), a ∈ k4EdgesFinset → b ∈ k4EdgesFinset → a ≠ b →
              (∀ v : Fin 4, ¬ (v ∈ a ∧ v ∈ b)) →
              ∀ c ∈ k4EdgesFinset, c ≠ b → (∀ v : Fin 4, ¬ (v ∈ b ∧ v ∈ c)) → c = a := by
            decide
          exact hdec f opp ((mem_k4EdgesFinset_iff _).mpr hf)
            ((mem_k4EdgesFinset_iff _).mpr hopp) hne.symm hdisj opp'
            ((mem_k4EdgesFinset_iff _).mpr hopp') (hoppe ▸ hne')
            (fun v hv ↦ hdisj' v ⟨hoppe ▸ hv.1, hv.2⟩)
        rw [hMeq, hMeq', hoppe, hsymm, pair_comm]
    · rintro rfl; exact ⟨⟨e, he, rfl⟩, Or.inl rfl⟩
  rw [heq, ncard_singleton]

end K4MatroidStructure

end Papers.arxiv_2101_12290
