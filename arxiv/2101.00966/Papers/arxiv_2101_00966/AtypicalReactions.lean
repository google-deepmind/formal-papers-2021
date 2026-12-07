module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00966.CombinatorialFoam

import PaperLib.Combinatorics.RibbonGraph.Contraction
import Mathlib.Combinatorics.SimpleGraph.Trails
import TauCeti.GroupTheory.Perm.SwapFactors

import all Papers.arxiv_2101_00966.CombinatorialFoam

/-!
# Typical and Atypical Reactions, Isthmus Lemmas, and Appendix A (`arXiv:2101.00966v2`, Appendix A)

Formalizes the combinatorial bridge/isthmus lemmas, the 13-configuration / 12-reaction
enumeration of Figure 12, the side-sum conservation law, and the isthmus-neighbor left-loop
update of Appendix A (`manuscript.tex:470-472`, `1347-1448`, `nonrups.eps`):

1. **Combinatorial isthmus and cubic bridge lemmas**: `isBridge_iff_sameFace_symm` (an edge is a
   graph bridge iff its two darts lie in the same face of `M`), `two_bridges_force_third` (two
   incident bridges at a cubic vertex force the third incident edge to be a bridge),
   `card_incident_bridges_of_not_isBridge_le_two`, and `two_boundary_vertices_not_bridge` (an edge
   with both endpoints on `𝒢.outer` is never a bridge).
2. **Figure 12 enumeration (13 configurations, 12 reactions)**: `ConfigKind` (`13` constructors),
   `ReactionType` (`12` constructors), `AtypicalConfig`, `boundaryCount`, `reactantSides`,
   `productSides`, surjectivity of `ConfigKind.reaction` onto `ReactionType` with the sole
   collision `twoIsthmusNeighbor1`/`twoIsthmusNeighbor2`, universal side-sum conservation
   `(productSides c).sum - (reactantSides c).sum = (boundaryCount c : ℤ) - 6`, and sharp
   `≥ 3` product side-count sufficiency `HasSufficientSides`.
3. **Isthmus neighbor left-loop transformation**: `isthmusNbrF1`, `isthmusNbrF2`, `isthmusNbrF3`,
   `isthmusNbrF1'`, `isthmusNbrF23'`, exact length laws `f₁'.length = f₁.length - 1` and
   `f₂₃'.length = f₂.length + f₃.length - 5`, and `IsLeftPath` preservation under smoothed corner
   left-turn transport.

## Source correspondence

* `manuscript.tex:470-472`: `isBridge_iff_sameFace_symm`.
* `manuscript.tex:1403-1415`: `two_bridges_force_third`,
  `card_incident_bridges_of_not_isBridge_le_two`, `two_boundary_vertices_not_bridge`.
* `manuscript.tex:1354-1428` (`nonrups.eps`): `ConfigKind`, `ReactionType`, `AtypicalConfig`,
  `boundaryCount`, `reactantSides`, `productSides`, `sideSum_diff_eq`, `HasSufficientSides`.
* `manuscript.tex:1432-1448`: `isthmusNbrF1`, `isthmusNbrF2`, `isthmusNbrF3`, `isthmusNbrF1'`,
  `isthmusNbrF23'`, `length_isthmusNbrF1'`, `length_isthmusNbrF23'`,
  `isLeftPath_isthmusNbrF1'`, `isLeftPath_isthmusNbrF23'`.

## Formalization notes

* `manuscript.tex:1361-1362`: the caption of Figure 12 writes "$k$-gon" for the $j$-gon inside the
  left arc of length $L$ in the isthmus and isthmus+wall diagrams; the reaction formulas use $j$
  and $L$ consistently.
* `manuscript.tex:1444`: the updated vertex-neighbor loop is printed as $f_2' = [v_1, v_2, A_2]$, a
  label slip for $f_1'$.
-/

public section

namespace Papers.arxiv_2101_00966

open Equiv Equiv.Perm SimpleGraph TauCeti

/-! ### 1. Combinatorial Isthmus and Cubic Bridge Lemmas -/

section IsthmusAndBridges

private lemma zpow_conj_eq {G : Type*} [Group G] (g a : G) (k : ℤ) :
    (g * a * g⁻¹) ^ k = g * a ^ k * g⁻¹ :=
  (map_zpow (MulAut.conj g) a k).symm

/-- An edge `s(d.fst, d.snd)` of a finite connected planar map `(G, M)` is a bridge iff its two
opposite darts `d` and `d.symm` lie in the same facial cycle of `M` (`manuscript.tex:470-472`). -/
theorem isBridge_iff_sameFace_symm {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (M : PlanarMap G) (d : G.Dart) :
    G.IsBridge s(d.fst, d.snd) ↔ M.SameFace d d.symm := by
  constructor
  · intro hbr
    by_contra hns
    exact (SimpleGraph.isBridge_iff.mp hbr)
      ((connected_deleteEdges_of_not_sameFace hG M hns).preconnected d.fst d.snd)
  · intro hsame
    have _ : Fintype V := Fintype.ofFinite V
    have _ : Finite G.Dart := M.finite_dart
    have _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    classical
    by_contra hnb
    let α' : Perm G.Dart := G.dartSymmPerm * Equiv.swap d d.symm
    have hcomm : α' = Equiv.swap d d.symm * G.dartSymmPerm := by
      apply Equiv.ext; intro x
      by_cases hx1 : x = d
      · subst hx1; simp [α', dartSymmPerm_apply]
      · by_cases hx2 : x = d.symm
        · subst hx2; simp [α', dartSymmPerm_apply]
        · have hs1 : x.symm ≠ d := fun h ↦ hx2 (by simpa using congrArg Dart.symm h)
          have hs2 : x.symm ≠ d.symm := fun h ↦ hx1 (by simpa using congrArg Dart.symm h)
          change G.dartSymmPerm (Equiv.swap d d.symm x) = Equiv.swap d d.symm (G.dartSymmPerm x)
          rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, dartSymmPerm_apply,
            Equiv.swap_apply_of_ne_of_ne hs1 hs2]
    have hne : d ≠ d.symm := (G.dartSymmPerm_ne_self d).symm
    have horb_α : orbitCount α' = orbitCount G.dartSymmPerm + 1 := by
      rw [hcomm]
      exact orbitCount_swap_mul_of_sameCycle hne ⟨1, rfl⟩
    have hface_sc : (G.dartSymmPerm * M.rot).SameCycle d d.symm := by
      obtain ⟨k, hk⟩ := hsame
      have hconj : G.dartSymmPerm * M.rot = G.dartSymmPerm * M.facePerm * G.dartSymmPerm⁻¹ := by
        rw [PlanarMap.facePerm_def]
        have hinv : G.dartSymmPerm⁻¹ = G.dartSymmPerm := Equiv.ext fun _ ↦ rfl
        have hsq : G.dartSymmPerm * G.dartSymmPerm = 1 := Equiv.ext G.involutive_dartSymmPerm
        calc G.dartSymmPerm * M.rot
            = G.dartSymmPerm * M.rot * (G.dartSymmPerm * G.dartSymmPerm) := by rw [hsq, mul_one]
          _ = G.dartSymmPerm * (M.rot * G.dartSymmPerm) * G.dartSymmPerm⁻¹ := by rw [hinv]; group
      refine SameCycle.symm ⟨k, ?_⟩
      rw [hconj, zpow_conj_eq, Perm.mul_apply, Perm.mul_apply, show G.dartSymmPerm⁻¹ d.symm = d from
        Dart.symm_symm d, hk]
      exact Dart.symm_symm d
    have horb_f : orbitCount (α' * M.rot) = orbitCount (G.dartSymmPerm * M.rot) + 1 := by
      rw [hcomm, mul_assoc]
      exact orbitCount_swap_mul_of_sameCycle hne hface_sc
    have heuler4 : dartEulerChar M.rot α' = 4 := by
      have h2 := M.dartEulerChar_eq_two
      rw [dartEulerChar_eq_sum_sub_card] at h2 ⊢
      rw [horb_α, horb_f]; omega
    let K := Subgroup.closure ({M.rot, α'} : Set (Perm G.Dart))
    have hconnH : (G.deleteEdges {s(d.fst, d.snd)}).Connected :=
      hG.preconnected.connected_deleteEdges_of_not_isBridge hnb
    have hrot_orb : ∀ a b : G.Dart, a.fst = b.fst → ∃ g : K, g • a = b := by
      intro a b hab
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq a b hab
      exact ⟨⟨M.rot ^ k, zpow_mem (Subgroup.subset_closure (by simp)) k⟩, hk⟩
    have hα'_edge : ∀ {u v : V} (hadj : (G.deleteEdges {s(d.fst, d.snd)}).Adj u v),
        α' ⟨(u, v), hadj.1⟩ = ⟨(v, u), hadj.1.symm⟩ := by
      intro u v hadj
      have hne_e : s(u, v) ≠ s(d.fst, d.snd) := (deleteEdges_adj.mp hadj).2
      let e : G.Dart := ⟨(u, v), hadj.1⟩
      have hed1 : e ≠ d := fun h ↦ hne_e (congrArg (fun x : G.Dart ↦ s(x.fst, x.snd)) h)
      have hed2 : e ≠ d.symm := fun h ↦
        hne_e ((congrArg (fun x : G.Dart ↦ s(x.fst, x.snd)) h).trans Sym2.eq_swap)
      change G.dartSymmPerm (Equiv.swap d d.symm e) = e.symm
      rw [Equiv.swap_apply_of_ne_of_ne hed1 hed2]; rfl
    have hwalk_orb : ∀ {u v : V} (p : (G.deleteEdges {s(d.fst, d.snd)}).Walk u v)
        (dx dy : G.Dart), dx.fst = u → dy.fst = v → ∃ g : K, g • dx = dy := by
      intro u v p; induction p with
      | @nil u => exact fun dx dy hdx hdy ↦ hrot_orb dx dy (hdx.trans hdy.symm)
      | @cons u c v hadj q ih =>
        intro dx dy hdx hdy
        let e : G.Dart := ⟨(u, c), hadj.1⟩
        obtain ⟨g₁, hg₁⟩ := hrot_orb dx e hdx
        let g₂ : K := ⟨α', Subgroup.subset_closure (by simp)⟩
        obtain ⟨g₃, hg₃⟩ := ih e.symm dy rfl hdy
        refine ⟨g₃ * g₂ * g₁, ?_⟩
        rw [mul_smul, mul_smul, hg₁, show g₂ • e = e.symm from hα'_edge hadj, hg₃]
    have hpre : ∀ a b : G.Dart, ∃ g : K, g • a = b := fun a b ↦
      let ⟨p⟩ := hconnH.preconnected a.fst b.fst; hwalk_orb p a b rfl rfl
    have h1 : Nat.card (MulAction.orbitRel.Quotient K G.Dart) = 1 := by
      have _ : Subsingleton (MulAction.orbitRel.Quotient K G.Dart) := ⟨fun q₁ q₂ ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        obtain ⟨g, hg⟩ := hpre b a; exact Quotient.sound ⟨g, hg⟩⟩
      have _ : Nonempty (MulAction.orbitRel.Quotient K G.Dart) := ⟨Quotient.mk _ d⟩
      exact Nat.card_unique
    have hbound := dartEulerChar_le_two_mul_orbits M.rot α'
    rw [heuler4, h1] at hbound; omega

private lemma exists_other_edge_in_cycle_of_isCycle {V : Type*} {G : SimpleGraph V}
    {u v w : V} {c : G.Walk u u} (hc : c.IsCycle) (hmem : s(v, w) ∈ c.edges) :
    ∃ x : V, x ≠ w ∧ G.Adj v x ∧ s(v, x) ∈ c.edges := by
  classical
  have heven : Even (c.edges.countP fun e ↦ v ∈ e) :=
    (hc.isTrail.even_countP_edges_iff v).mpr fun hne ↦ (hne rfl).elim
  have hpos : 0 < c.edges.countP fun e ↦ v ∈ e :=
    List.countP_pos_iff.mpr ⟨s(v, w), hmem, by simp⟩
  have htwo : 2 ≤ c.edges.countP fun e ↦ v ∈ e := by rcases heven with ⟨m, hm⟩; omega
  let L : List (Sym2 V) := c.edges.filter fun e ↦ decide (v ∈ e)
  have hLlen : 2 ≤ L.length := by simpa [L, List.countP_eq_length_filter] using htwo
  have hLnd : L.Nodup := hc.isTrail.edges_nodup.filter _
  obtain ⟨e', he', hne⟩ : ∃ e' ∈ L, e' ≠ s(v, w) := by
    rcases L with _ | ⟨e₁, _ | ⟨e₂, t⟩⟩
    · simp at hLlen
    · simp at hLlen
    · by_cases h1 : e₁ = s(v, w)
      · exact ⟨e₂, by simp, fun h2 ↦ (List.nodup_cons.mp hLnd).1 (by simp [h1, h2])⟩
      · exact ⟨e₁, by simp, h1⟩
  rw [List.mem_filter] at he'
  have he'_edge : e' ∈ G.edgeSet := c.edges_subset_edgeSet he'.1
  have he'_v : v ∈ e' := by simpa using he'.2
  induction e' using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp he'_v with rfl | rfl
  · exact ⟨b, fun hbw ↦ hne (by rw [hbw]), he'_edge, he'.1⟩
  · exact ⟨a, fun haw ↦ hne (by rw [haw, Sym2.eq_swap]), he'_edge.symm,
      by rw [Sym2.eq_swap]; exact he'.1⟩

/-- In any cubic graph `G`, if two distinct incident edges `s(v, w₁)` and `s(v, w₂)` at `v` are
bridges, then the third incident edge `s(v, w₃)` is also a bridge (`manuscript.tex:1404-1406`). -/
theorem two_bridges_force_third {V : Type*} {G : SimpleGraph V} (hG : G.IsCubic)
    {v w₁ w₂ w₃ : V} (hadj1 : G.Adj v w₁) (hadj2 : G.Adj v w₂) (hadj3 : G.Adj v w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hb1 : G.IsBridge s(v, w₁)) (hb2 : G.IsBridge s(v, w₂)) :
    G.IsBridge s(v, w₃) := by
  by_contra hnb
  have hreach : (G.deleteEdges {s(v, w₃)}).Reachable v w₃ :=
    not_not.mp (SimpleGraph.isBridge_iff.not.mp hnb)
  obtain ⟨u, c, hc, hmem⟩ :=
    SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨hadj3, hreach⟩
  obtain ⟨x, hxw, hadjx, hmemx⟩ := exists_other_edge_in_cycle_of_isCycle hc hmem
  have _ : G.LocallyFinite := hG.choose
  have hreg : G.IsRegularOfDegree 3 := isCubic_iff.mp hG
  classical
  let T : Finset V := {w₁, w₂, w₃}
  have hTcard : T.card = 3 := by simp [T, h12, h13, h23]
  have hTsub : T ⊆ G.neighborFinset v := fun y hy ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset]; rcases hy with rfl | rfl | rfl <;> assumption
  have hTeq : T = G.neighborFinset v := Finset.eq_of_subset_of_card_le hTsub
    (by rw [hTcard, card_neighborFinset_eq_degree]; exact (hreg v).le)
  have hx_mem : x ∈ T := by rw [hTeq, mem_neighborFinset]; exact hadjx
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with rfl | rfl | rfl
  · exact hb1.notMem_edges_of_isCycle hc hmemx
  · exact hb2.notMem_edges_of_isCycle hc hmemx
  · exact hxw rfl

/-- At any vertex `v` incident to a non-bridge edge `s(v, w₀)` in a cubic graph `G`, at most one
neighbor `w` forms a bridge `s(v, w)`. -/
theorem card_incident_bridges_at_vertex_le_one {V : Type*} {G : SimpleGraph V} (hG : G.IsCubic)
    [G.LocallyFinite] {v w₀ : V} (hadj0 : G.Adj v w₀) (hnb0 : ¬ G.IsBridge s(v, w₀)) :
    have _ := Classical.propDecidable
    ((G.neighborFinset v).filter fun w ↦ G.IsBridge s(v, w)).card ≤ 1 := by
  classical
  by_contra hlt
  have hgt : 1 < ((G.neighborFinset v).filter fun w ↦ G.IsBridge s(v, w)).card := by omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_filter, mem_neighborFinset] at hw₁ hw₂
  have h10 : w₁ ≠ w₀ := fun h ↦ hnb0 (h ▸ hw₁.2)
  have h20 : w₂ ≠ w₀ := fun h ↦ hnb0 (h ▸ hw₂.2)
  exact hnb0 (two_bridges_force_third hG hw₁.1 hw₂.1 hadj0 hne h10 h20 hw₁.2 hw₂.2)

/-- Around the endpoints of a non-bridge edge `s(u₀, v₀)` in a finite cubic graph `G`, at most
two other incident edges are bridges (`manuscript.tex:1403-1404`). -/
theorem card_incident_bridges_of_not_isBridge_le_two {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsCubic) {u₀ v₀ : V}
    (hadj : G.Adj u₀ v₀) (hnb : ¬ G.IsBridge s(u₀, v₀)) :
    have _ := Classical.propDecidable
    (G.edgeFinset.filter fun e ↦ e ≠ s(u₀, v₀) ∧ (u₀ ∈ e ∨ v₀ ∈ e) ∧ G.IsBridge e).card ≤ 2 := by
  classical
  have _ : G.LocallyFinite := hG.choose
  let B (x : V) : Finset (Sym2 V) :=
    ((G.neighborFinset x).filter fun w ↦ G.IsBridge s(x, w)).image fun w ↦ s(x, w)
  have hmemB : ∀ {x a b : V}, x ∈ s(a, b) → G.Adj a b → G.IsBridge s(a, b) →
      s(a, b) ∈ B x := by
    intro x a b hx hedge hbr
    rcases Sym2.mem_iff.mp hx with hxa | hxb
    · subst hxa
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G x b).mpr hedge, hbr⟩, rfl⟩
    · subst hxb
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G x a).mpr hedge.symm, by rwa [Sym2.eq_swap] at hbr⟩, Sym2.eq_swap⟩
  have hsub :
      G.edgeFinset.filter (fun e ↦ e ≠ s(u₀, v₀) ∧ (u₀ ∈ e ∨ v₀ ∈ e) ∧ G.IsBridge e) ⊆
        B u₀ ∪ B v₀ := by
    intro e he
    rw [Finset.mem_filter, mem_edgeFinset] at he
    rcases he with ⟨hedge, -, hu_or_v, hbr⟩
    induction e using Sym2.ind with | _ a b =>
    rcases hu_or_v with hu | hv
    · exact Finset.mem_union_left _ (hmemB hu hedge hbr)
    · exact Finset.mem_union_right _ (hmemB hv hedge hbr)
  have h1 : (B u₀).card ≤ 1 := Finset.card_image_le.trans
    (card_incident_bridges_at_vertex_le_one hG hadj hnb)
  have h2 : (B v₀).card ≤ 1 := Finset.card_image_le.trans
    (card_incident_bridges_at_vertex_le_one hG hadj.symm (by rwa [Sym2.eq_swap]))
  have hle : (G.edgeFinset.filter fun e ↦
      e ≠ s(u₀, v₀) ∧ (u₀ ∈ e ∨ v₀ ∈ e) ∧ G.IsBridge e).card ≤ 2 := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le (B u₀) (B v₀))
    omega
  convert hle

/-- At a non-bridge dart `d` in a cubic planar map `(G, M)`, the two other edges at `d.fst` cannot
both be bridges (`manuscript.tex:1404-1406`). -/
theorem not_both_bridges_at_fst_of_not_isBridge {V : Type*} {G : SimpleGraph V} (hG : G.IsCubic)
    (M : PlanarMap G) {d : G.Dart} (hnb : ¬ G.IsBridge s(d.fst, d.snd)) :
    ¬ (G.IsBridge s(d.fst, u1OfDart M d) ∧ G.IsBridge s(d.fst, u2OfDart M d)) := by
  rintro ⟨hb1, hb2⟩
  exact hnb (two_bridges_force_third hG (adj_u1OfDart M d) (adj_u2OfDart M d) d.adj
    (u1OfDart_ne_u2OfDart hG M d) (u1OfDart_ne_snd hG M d) (u2OfDart_ne_snd hG M d) hb1 hb2)

/-- At a non-bridge dart `d` in a cubic planar map `(G, M)`, the two other edges at `d.snd` cannot
both be bridges (`manuscript.tex:1404-1406`). -/
theorem not_both_bridges_at_snd_of_not_isBridge {V : Type*} {G : SimpleGraph V} (hG : G.IsCubic)
    (M : PlanarMap G) {d : G.Dart} (hnb : ¬ G.IsBridge s(d.fst, d.snd)) :
    ¬ (G.IsBridge s(d.snd, v1OfDart M d) ∧ G.IsBridge s(d.snd, v2OfDart M d)) := by
  rintro ⟨hb1, hb2⟩
  exact hnb (by
    rw [Sym2.eq_swap]
    exact two_bridges_force_third hG (adj_v1OfDart M d) (adj_v2OfDart M d) d.adj.symm
      (v1OfDart_ne_v2OfDart hG M d) (v1OfDart_ne_fst hG M d) (v2OfDart_ne_fst hG M d) hb1 hb2)

/-- Any edge of a `CombinatorialFoam` with both endpoints on the outer boundary cycle `𝒢.outer`
cannot be a bridge (`manuscript.tex:1414-1415`), because `𝒢.outer` splits into two edge-disjoint
paths between `d.fst` and `d.snd`. -/
theorem two_boundary_vertices_not_bridge (𝒢 : CombinatorialFoam) (d : 𝒢.G.Dart)
    (h1 : 𝒢.isBoundaryVertex d.fst) (h2 : 𝒢.isBoundaryVertex d.snd) :
    ¬ 𝒢.G.IsBridge s(d.fst, d.snd) := by
  obtain ⟨P₁, P₂, -, -, -, -, -, hdisjE⟩ := 𝒢.outerCycle.split_at h1 h2 d.adj.ne
  intro hbr
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges] at hbr
  exact hdisjE s(d.fst, d.snd) (hbr P₁) (hbr P₂)

end IsthmusAndBridges

/-! ### 2. Appendix A Figure 12 Enumeration (13 Configurations, 12 Reactions) -/

section Figure12Enumeration

/-- The 13 local edge-rupture configurations catalogued in Appendix A, Figure 12
(`manuscript.tex:1354-1420`, `nonrups.eps`). -/
inductive ConfigKind : Type
  | typical | typicalWall | typicalTwoWall | halo
  | isthmusNeighbor | isthmusNeighborWall | twoIsthmusNeighbor1 | twoIsthmusNeighbor2
  | isthmus | isthmusWall | threeIsthmus | threeIsthmusWall | fiveIsthmus
  deriving DecidableEq, Repr

/-- Equivalence between `ConfigKind` and `Fin 13`. -/
def configKindEquivFin : ConfigKind ≃ Fin 13 where
  toFun
    | .typical => 0 | .typicalWall => 1 | .typicalTwoWall => 2 | .halo => 3
    | .isthmusNeighbor => 4 | .isthmusNeighborWall => 5 | .twoIsthmusNeighbor1 => 6
    | .twoIsthmusNeighbor2 => 7 | .isthmus => 8 | .isthmusWall => 9
    | .threeIsthmus => 10 | .threeIsthmusWall => 11 | .fiveIsthmus => 12
  invFun
    | ⟨0, _⟩ => .typical | ⟨1, _⟩ => .typicalWall | ⟨2, _⟩ => .typicalTwoWall
    | ⟨3, _⟩ => .halo | ⟨4, _⟩ => .isthmusNeighbor | ⟨5, _⟩ => .isthmusNeighborWall
    | ⟨6, _⟩ => .twoIsthmusNeighbor1 | ⟨7, _⟩ => .twoIsthmusNeighbor2
    | ⟨8, _⟩ => .isthmus | ⟨9, _⟩ => .isthmusWall | ⟨10, _⟩ => .threeIsthmus
    | ⟨11, _⟩ => .threeIsthmusWall | ⟨12, _⟩ => .fiveIsthmus
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ConfigKind :=
  Fintype.ofEquiv (Fin 13) configKindEquivFin.symm

/-- There are exactly `13` local configurations in Figure 12. -/
theorem card_configKind : Fintype.card ConfigKind = 13 := by
  rw [Fintype.card_congr configKindEquivFin, Fintype.card_fin]

/-- The 12 distinct reaction types produced by the 13 configurations of Figure 12
(`manuscript.tex:1371-1373`, `nonrups.eps`). -/
inductive ReactionType : Type
  | typical | typicalWall | typicalTwoWall | halo
  | isthmusNeighbor | isthmusNeighborWall | twoIsthmusNeighbor
  | isthmus | isthmusWall | threeIsthmus | threeIsthmusWall | fiveIsthmus
  deriving DecidableEq, Repr

/-- Equivalence between `ReactionType` and `Fin 12`. -/
def reactionTypeEquivFin : ReactionType ≃ Fin 12 where
  toFun
    | .typical => 0 | .typicalWall => 1 | .typicalTwoWall => 2 | .halo => 3
    | .isthmusNeighbor => 4 | .isthmusNeighborWall => 5 | .twoIsthmusNeighbor => 6
    | .isthmus => 7 | .isthmusWall => 8 | .threeIsthmus => 9
    | .threeIsthmusWall => 10 | .fiveIsthmus => 11
  invFun
    | ⟨0, _⟩ => .typical | ⟨1, _⟩ => .typicalWall | ⟨2, _⟩ => .typicalTwoWall
    | ⟨3, _⟩ => .halo | ⟨4, _⟩ => .isthmusNeighbor | ⟨5, _⟩ => .isthmusNeighborWall
    | ⟨6, _⟩ => .twoIsthmusNeighbor | ⟨7, _⟩ => .isthmus | ⟨8, _⟩ => .isthmusWall
    | ⟨9, _⟩ => .threeIsthmus | ⟨10, _⟩ => .threeIsthmusWall | ⟨11, _⟩ => .fiveIsthmus
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ReactionType :=
  Fintype.ofEquiv (Fin 12) reactionTypeEquivFin.symm

/-- There are exactly `12` distinct reaction formulas in Figure 12. -/
theorem card_reactionType : Fintype.card ReactionType = 12 := by
  rw [Fintype.card_congr reactionTypeEquivFin, Fintype.card_fin]

/-- Local edge configuration in Figure 12 together with its integer-valued cell/arc side counts
(`i, j, k, l, L, L₁, L₂ : ℕ`). -/
inductive AtypicalConfig : Type
  | typical (i j k l : ℕ)
  | typicalWall (i j k : ℕ)
  | typicalTwoWall (i j : ℕ)
  | halo (i j k : ℕ)
  | isthmusNeighbor (i j k : ℕ)
  | isthmusNeighborWall (i j : ℕ)
  | twoIsthmusNeighbor1 (i j : ℕ)
  | twoIsthmusNeighbor2 (i j : ℕ)
  | isthmus (i j k L : ℕ)
  | isthmusWall (i j L : ℕ)
  | threeIsthmus (i j L₁ L₂ : ℕ)
  | threeIsthmusWall (i L₁ L₂ : ℕ)
  | fiveIsthmus (i L₁ L₂ : ℕ)
  deriving DecidableEq, Repr

/-- Discrete configuration kind (`1..13`) of an `AtypicalConfig`. -/
def configKind : AtypicalConfig → ConfigKind
  | .typical _ _ _ _ => .typical | .typicalWall _ _ _ => .typicalWall
  | .typicalTwoWall _ _ => .typicalTwoWall | .halo _ _ _ => .halo
  | .isthmusNeighbor _ _ _ => .isthmusNeighbor
  | .isthmusNeighborWall _ _ => .isthmusNeighborWall
  | .twoIsthmusNeighbor1 _ _ => .twoIsthmusNeighbor1
  | .twoIsthmusNeighbor2 _ _ => .twoIsthmusNeighbor2
  | .isthmus _ _ _ _ => .isthmus | .isthmusWall _ _ _ => .isthmusWall
  | .threeIsthmus _ _ _ _ => .threeIsthmus | .threeIsthmusWall _ _ _ => .threeIsthmusWall
  | .fiveIsthmus _ _ _ => .fiveIsthmus

/-- Number of vertices of the rupturing edge `e` lying on the boundary `∂S` (`b ∈ {0, 1, 2}`). -/
def boundaryCount : AtypicalConfig → ℕ
  | .typical _ _ _ _ => 0 | .typicalWall _ _ _ => 1 | .typicalTwoWall _ _ => 2
  | .halo _ _ _ => 0 | .isthmusNeighbor _ _ _ => 0 | .isthmusNeighborWall _ _ => 1
  | .twoIsthmusNeighbor1 _ _ => 0 | .twoIsthmusNeighbor2 _ _ => 0
  | .isthmus _ _ _ _ => 0 | .isthmusWall _ _ _ => 1
  | .threeIsthmus _ _ _ _ => 0 | .threeIsthmusWall _ _ _ => 1 | .fiveIsthmus _ _ _ => 0

/-- Every configuration in Figure 12 has `0`, `1`, or `2` boundary vertices on `e`. -/
theorem boundaryCount_le_two (c : AtypicalConfig) : boundaryCount c ≤ 2 := by
  cases c <;> simp [boundaryCount]

/-- Side counts of reactant cells (LHS of the reaction in Figure 12). -/
def reactantSides : AtypicalConfig → List ℤ
  | .typical i j k l => [i, j, k, l]
  | .typicalWall i j k => [i, j, k]
  | .typicalTwoWall i j => [i, j]
  | .halo i j k => [i, j, k]
  | .isthmusNeighbor i j k => [i, j, k]
  | .isthmusNeighborWall i j => [i, j]
  | .twoIsthmusNeighbor1 i j => [i, j]
  | .twoIsthmusNeighbor2 i j => [i, j]
  | .isthmus i j k _ => [i, j, k]
  | .isthmusWall i j _ => [i, j]
  | .threeIsthmus i j _ _ => [i, j]
  | .threeIsthmusWall i _ _ => [i]
  | .fiveIsthmus i _ _ => [i]

/-- Side counts of product cells (RHS of the reaction in Figure 12). -/
def productSides : AtypicalConfig → List ℤ
  | .typical i j k l => [(i : ℤ) + j - 4, (k : ℤ) - 1, (l : ℤ) - 1]
  | .typicalWall i j k => [(i : ℤ) + j - 4, (k : ℤ) - 1]
  | .typicalTwoWall i j => [(i : ℤ) + j - 4]
  | .halo i j k => [(i : ℤ) + j - 4, (k : ℤ) - 2]
  | .isthmusNeighbor i j k => [(i : ℤ) + j - 5, (k : ℤ) - 1]
  | .isthmusNeighborWall i j => [(i : ℤ) + j - 5]
  | .twoIsthmusNeighbor1 i j => [(i : ℤ) + j - 6]
  | .twoIsthmusNeighbor2 i j => [(i : ℤ) + j - 6]
  | .isthmus i j k L => [(i : ℤ) - L - 3, (L : ℤ) - 1, (j : ℤ) - 1, (k : ℤ) - 1]
  | .isthmusWall i j L => [(i : ℤ) - L - 3, (L : ℤ) - 1, (j : ℤ) - 1]
  | .threeIsthmus i j L₁ L₂ => [(L₁ : ℤ) + L₂ + 2, (i : ℤ) - L₁ - L₂ - 7, (j : ℤ) - 1]
  | .threeIsthmusWall i L₁ L₂ => [(L₁ : ℤ) + L₂ + 2, (i : ℤ) - L₁ - L₂ - 7]
  | .fiveIsthmus i L₁ L₂ => [(L₁ : ℤ) + L₂ + 2, (i : ℤ) - L₁ - L₂ - 8]

/-- Canonical reaction type assigned to each of the 13 configuration kinds. -/
def ConfigKind.reaction : ConfigKind → ReactionType
  | .typical => .typical | .typicalWall => .typicalWall
  | .typicalTwoWall => .typicalTwoWall | .halo => .halo
  | .isthmusNeighbor => .isthmusNeighbor | .isthmusNeighborWall => .isthmusNeighborWall
  | .twoIsthmusNeighbor1 => .twoIsthmusNeighbor | .twoIsthmusNeighbor2 => .twoIsthmusNeighbor
  | .isthmus => .isthmus | .isthmusWall => .isthmusWall
  | .threeIsthmus => .threeIsthmus | .threeIsthmusWall => .threeIsthmusWall
  | .fiveIsthmus => .fiveIsthmus

/-- Canonical reaction type of an `AtypicalConfig`. -/
def reactionType (c : AtypicalConfig) : ReactionType :=
  (configKind c).reaction

theorem reactionType_def (c : AtypicalConfig) :
    reactionType c = (configKind c).reaction := by rfl

/-- All 12 canonical reaction types arise from the 13 configurations (`13` onto `12`). -/
theorem ConfigKind.reaction_surjective : Function.Surjective ConfigKind.reaction := by
  intro r
  cases r <;> first
    | exact ⟨.typical, rfl⟩ | exact ⟨.typicalWall, rfl⟩ | exact ⟨.typicalTwoWall, rfl⟩
    | exact ⟨.halo, rfl⟩ | exact ⟨.isthmusNeighbor, rfl⟩ | exact ⟨.isthmusNeighborWall, rfl⟩
    | exact ⟨.twoIsthmusNeighbor1, rfl⟩ | exact ⟨.isthmus, rfl⟩ | exact ⟨.isthmusWall, rfl⟩
    | exact ⟨.threeIsthmus, rfl⟩ | exact ⟨.threeIsthmusWall, rfl⟩ | exact ⟨.fiveIsthmus, rfl⟩

/-- `twoIsthmusNeighbor1` and `twoIsthmusNeighbor2` produce the exact same reaction
`C_i + C_j ⇀ C_{i+j-6}` (`manuscript.tex:1408-1409`). -/
theorem twoIsthmusNeighbor_same_reaction (i j : ℕ) :
    reactionType (.twoIsthmusNeighbor1 i j) = reactionType (.twoIsthmusNeighbor2 i j) ∧
    reactantSides (.twoIsthmusNeighbor1 i j) = reactantSides (.twoIsthmusNeighbor2 i j) ∧
    productSides (.twoIsthmusNeighbor1 i j) = productSides (.twoIsthmusNeighbor2 i j) ∧
    boundaryCount (.twoIsthmusNeighbor1 i j) = boundaryCount (.twoIsthmusNeighbor2 i j) := by
  simp [reactionType, configKind, ConfigKind.reaction, reactantSides, productSides, boundaryCount]

/-- Two configuration kinds share the same `ReactionType` iff they are equal or form the pair
`{twoIsthmusNeighbor1, twoIsthmusNeighbor2}`. -/
theorem configKind_reaction_eq_iff (k₁ k₂ : ConfigKind) :
    k₁.reaction = k₂.reaction ↔
      k₁ = k₂ ∨
      (k₁ = .twoIsthmusNeighbor1 ∧ k₂ = .twoIsthmusNeighbor2) ∨
      (k₁ = .twoIsthmusNeighbor2 ∧ k₂ = .twoIsthmusNeighbor1) := by
  cases k₁ <;> cases k₂ <;> decide

/-- Instantiate a `ConfigKind` with explicit side-count parameters `(i, j, k, l, L, L₁, L₂)`. -/
def configOfSides (kind : ConfigKind) (i j k l L L₁ L₂ : ℕ) : AtypicalConfig :=
  match kind with
  | .typical => .typical i j k l | .typicalWall => .typicalWall i j k
  | .typicalTwoWall => .typicalTwoWall i j | .halo => .halo i j k
  | .isthmusNeighbor => .isthmusNeighbor i j k | .isthmusNeighborWall => .isthmusNeighborWall i j
  | .twoIsthmusNeighbor1 => .twoIsthmusNeighbor1 i j
  | .twoIsthmusNeighbor2 => .twoIsthmusNeighbor2 i j
  | .isthmus => .isthmus i j k L | .isthmusWall => .isthmusWall i j L
  | .threeIsthmus => .threeIsthmus i j L₁ L₂ | .threeIsthmusWall => .threeIsthmusWall i L₁ L₂
  | .fiveIsthmus => .fiveIsthmus i L₁ L₂

/-- Two configuration kinds produce identical reactant and product multisets for all side-count
assignments iff they map to the same `ReactionType` (so the 12 reactions are pairwise distinct as
parametric cell reactions). -/
theorem reaction_eq_iff_same_multiset_rule (k₁ k₂ : ConfigKind) :
    k₁.reaction = k₂.reaction ↔
      ∀ i j k l L L₁ L₂ : ℕ,
        Multiset.ofList (reactantSides (configOfSides k₁ i j k l L L₁ L₂)) =
          Multiset.ofList (reactantSides (configOfSides k₂ i j k l L L₁ L₂)) ∧
        Multiset.ofList (productSides (configOfSides k₁ i j k l L L₁ L₂)) =
          Multiset.ofList (productSides (configOfSides k₂ i j k l L L₁ L₂)) := by
  constructor
  · intro h i j k l L L₁ L₂
    rw [configKind_reaction_eq_iff] at h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [configOfSides, reactantSides, productSides]
  · intro h
    have h0 := h 20 21 22 23 4 3 5
    revert h0
    cases k₁ <;> cases k₂ <;> decide

/-- **Side-sum conservation law (`manuscript.tex:1426-1427`)**: across all 13 reactions of
Figure 12, the change in total number of cell sides equals `boundaryCount c - 6`. -/
theorem sideSum_diff_eq (c : AtypicalConfig) :
    (productSides c).sum - (reactantSides c).sum = (boundaryCount c : ℤ) - 6 := by
  cases c <;> simp [productSides, reactantSides, boundaryCount] <;> ring

/-- Whether the rupturing edge `e` itself is an isthmus (`isthmus`, `isthmusWall`, `threeIsthmus`,
`threeIsthmusWall`, `fiveIsthmus`). -/
def isIsthmusConfig : AtypicalConfig → Bool
  | .isthmus _ _ _ _ | .isthmusWall _ _ _ | .threeIsthmus _ _ _ _
  | .threeIsthmusWall _ _ _ | .fiveIsthmus _ _ _ => true
  | _ => false

/-- Non-isthmus configurations decrease cell count by `1`, whereas isthmus configurations create an
island cell and increase cell count by `1` (`manuscript.tex:1423-1425`). -/
theorem cellCount_diff_eq (c : AtypicalConfig) :
    ((productSides c).length : ℤ) - (reactantSides c).length =
      if isIsthmusConfig c then 1 else -1 := by
  cases c <;> simp [productSides, reactantSides, isIsthmusConfig]

/-- Exact sharp arithmetic conditions on `(i, j, k, l, L, L₁, L₂)` ensuring that every reactant
and every product cell has at least `3` sides (`manuscript.tex:1376-1378`). -/
def HasSufficientSides : AtypicalConfig → Prop
  | .typical i j k l => 3 ≤ i ∧ 3 ≤ j ∧ 7 ≤ i + j ∧ 4 ≤ k ∧ 4 ≤ l
  | .typicalWall i j k => 3 ≤ i ∧ 3 ≤ j ∧ 7 ≤ i + j ∧ 4 ≤ k
  | .typicalTwoWall i j => 3 ≤ i ∧ 3 ≤ j ∧ 7 ≤ i + j
  | .halo i j k => 3 ≤ i ∧ 3 ≤ j ∧ 7 ≤ i + j ∧ 5 ≤ k
  | .isthmusNeighbor i j k => 3 ≤ i ∧ 3 ≤ j ∧ 8 ≤ i + j ∧ 4 ≤ k
  | .isthmusNeighborWall i j => 3 ≤ i ∧ 3 ≤ j ∧ 8 ≤ i + j
  | .twoIsthmusNeighbor1 i j => 3 ≤ i ∧ 3 ≤ j ∧ 9 ≤ i + j
  | .twoIsthmusNeighbor2 i j => 3 ≤ i ∧ 3 ≤ j ∧ 9 ≤ i + j
  | .isthmus i j k L => 4 ≤ L ∧ L + 6 ≤ i ∧ 4 ≤ j ∧ 4 ≤ k
  | .isthmusWall i j L => 4 ≤ L ∧ L + 6 ≤ i ∧ 4 ≤ j
  | .threeIsthmus i j L₁ L₂ => 1 ≤ L₁ + L₂ ∧ L₁ + L₂ + 10 ≤ i ∧ 4 ≤ j
  | .threeIsthmusWall i L₁ L₂ => 1 ≤ L₁ + L₂ ∧ L₁ + L₂ + 10 ≤ i
  | .fiveIsthmus i L₁ L₂ => 1 ≤ L₁ + L₂ ∧ L₁ + L₂ + 11 ≤ i

/-- `HasSufficientSides c` holds iff every reactant and every product side count is `≥ 3`. -/
theorem hasSufficientSides_iff_all_ge_three (c : AtypicalConfig) :
    HasSufficientSides c ↔
      (∀ r ∈ reactantSides c, 3 ≤ r) ∧ (∀ p ∈ productSides c, 3 ≤ p) := by
  cases c <;>
    simp only [HasSufficientSides, reactantSides, productSides, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
    omega

/-- Under `HasSufficientSides c`, all reactant and product side counts are nonnegative. -/
theorem nonneg_of_hasSufficientSides {c : AtypicalConfig} (hc : HasSufficientSides c) :
    (∀ r ∈ reactantSides c, 0 ≤ r) ∧ (∀ p ∈ productSides c, 0 ≤ p) := by
  obtain ⟨hr, hp⟩ := (hasSufficientSides_iff_all_ge_three c).mp hc
  exact ⟨fun r h ↦ le_trans (by decide) (hr r h), fun p h ↦ le_trans (by decide) (hp p h)⟩

/-- Every one of the 13 configurations admits a well-formed instantiation with all reactants and
products having at least `3` sides. -/
theorem exists_hasSufficientSides (kind : ConfigKind) :
    ∃ c : AtypicalConfig, configKind c = kind ∧ HasSufficientSides c := by
  refine ⟨configOfSides kind 20 21 22 23 4 3 5, ?_, ?_⟩ <;>
    cases kind <;> simp [configOfSides, configKind, HasSufficientSides]

end Figure12Enumeration

/-! ### 3. Isthmus Neighbor Left-Loop Example (`manuscript.tex:1432-1448`) -/

section IsthmusNeighborLeftLoop

variable {V : Type*}

/-- Pre-rupture vertex neighbor `f₁ = [v₁, v₀, v₂] ++ A₂` (`manuscript.tex:1437`). -/
def isthmusNbrF1 (v₁ v₀ v₂ : V) (A₂ : List V) : List V := [v₁, v₀, v₂] ++ A₂

theorem isthmusNbrF1_def (v₁ v₀ v₂ : V) (A₂ : List V) :
    isthmusNbrF1 v₁ v₀ v₂ A₂ = [v₁, v₀, v₂] ++ A₂ := by rfl

/-- Pre-rupture edge neighbor `f₂ = [v₂, v₀, u₀, u₂] ++ A₁` (`manuscript.tex:1438`). -/
def isthmusNbrF2 (v₂ v₀ u₀ u₂ : V) (A₁ : List V) : List V := [v₂, v₀, u₀, u₂] ++ A₁

theorem isthmusNbrF2_def (v₂ v₀ u₀ u₂ : V) (A₁ : List V) :
    isthmusNbrF2 v₂ v₀ u₀ u₂ A₁ = [v₂, v₀, u₀, u₂] ++ A₁ := by rfl

/-- Pre-rupture edge/isthmus neighbor `f₃ = [u₁, u₀, v₀, v₁] ++ A₃ ++ [u₂, u₀, u₁] ++ A₄`
(`manuscript.tex:1439`). -/
def isthmusNbrF3 (u₁ u₀ v₀ v₁ u₂ : V) (A₃ A₄ : List V) : List V :=
  [u₁, u₀, v₀, v₁] ++ A₃ ++ [u₂, u₀, u₁] ++ A₄

theorem isthmusNbrF3_def (u₁ u₀ v₀ v₁ u₂ : V) (A₃ A₄ : List V) :
    isthmusNbrF3 u₁ u₀ v₀ v₁ u₂ A₃ A₄ =
      [u₁, u₀, v₀, v₁] ++ A₃ ++ [u₂, u₀, u₁] ++ A₄ := by rfl

/-- Post-rupture vertex neighbor `f₁' = [v₁, v₂] ++ A₂` (`manuscript.tex:1444`). -/
def isthmusNbrF1' (v₁ v₂ : V) (A₂ : List V) : List V := [v₁, v₂] ++ A₂

theorem isthmusNbrF1'_def (v₁ v₂ : V) (A₂ : List V) :
    isthmusNbrF1' v₁ v₂ A₂ = [v₁, v₂] ++ A₂ := by rfl

/-- Post-rupture merged cell `f'_{2,3} = [u₁, u₂] ++ A₁ ++ [v₂, v₁] ++ A₃ ++ [u₂, u₁] ++ A₄`
(`manuscript.tex:1447`). -/
def isthmusNbrF23' (u₁ u₂ v₂ v₁ : V) (A₁ A₃ A₄ : List V) : List V :=
  [u₁, u₂] ++ A₁ ++ [v₂, v₁] ++ A₃ ++ [u₂, u₁] ++ A₄

theorem isthmusNbrF23'_def (u₁ u₂ v₂ v₁ : V) (A₁ A₃ A₄ : List V) :
    isthmusNbrF23' u₁ u₂ v₂ v₁ A₁ A₃ A₄ =
      [u₁, u₂] ++ A₁ ++ [v₂, v₁] ++ A₃ ++ [u₂, u₁] ++ A₄ := by rfl

/-- Side-count change for the vertex neighbor: `f₁'.length = f₁.length - 1`. -/
theorem length_isthmusNbrF1' (v₁ v₀ v₂ : V) (A₂ : List V) :
    (isthmusNbrF1' v₁ v₂ A₂).length = (isthmusNbrF1 v₁ v₀ v₂ A₂).length - 1 := by
  simp [isthmusNbrF1', isthmusNbrF1]

/-- Side-count change for the merged edge neighbor:
`f'_{2,3}.length = f₂.length + f₃.length - 5`. -/
theorem length_isthmusNbrF23' (u₁ u₀ v₀ v₁ u₂ v₂ : V) (A₁ A₃ A₄ : List V) :
    (isthmusNbrF23' u₁ u₂ v₂ v₁ A₁ A₃ A₄).length =
      (isthmusNbrF2 v₂ v₀ u₀ u₂ A₁).length +
        (isthmusNbrF3 u₁ u₀ v₀ v₁ u₂ A₃ A₄).length - 5 := by
  simp [isthmusNbrF23', isthmusNbrF2, isthmusNbrF3]
  omega

private lemma isLeftPath_of_append_left {G : SimpleGraph V} {M : PlanarMap G}
    {L₁ L₂ : List V} (h : IsLeftPath M (L₁ ++ L₂)) (h1 : 2 ≤ L₁.length) :
    IsLeftPath M L₁ := by
  refine ⟨h1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hstep := h.2.1 i (by simp; omega)
    simpa only [List.getElem_append_left (by omega : i < L₁.length),
      List.getElem_append_left hi] using hstep
  · have hturn := h.2.2 i (by simp; omega)
    simpa only [List.getElem_append_left (by omega : i < L₁.length),
      List.getElem_append_left (by omega : i + 1 < L₁.length),
      List.getElem_append_left hi] using hturn

private lemma isLeftPath_of_append_right {G : SimpleGraph V} {M : PlanarMap G}
    {L₁ L₂ : List V} (h : IsLeftPath M (L₁ ++ L₂)) (h2 : 2 ≤ L₂.length) :
    IsLeftPath M L₂ := by
  refine ⟨h2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hstep := h.2.1 (L₁.length + i) (by simp; omega)
    simpa only [List.getElem_append_right (Nat.le_add_right _ _),
      show L₁.length + i + 1 = L₁.length + (i + 1) by omega,
      Nat.add_sub_cancel_left] using hstep
  · have hturn := h.2.2 (L₁.length + i) (by simp; omega)
    simpa only [List.getElem_append_right (Nat.le_add_right _ _),
      show L₁.length + i + 1 = L₁.length + (i + 1) by omega,
      show L₁.length + i + 2 = L₁.length + (i + 2) by omega,
      Nat.add_sub_cancel_left] using hturn

private lemma isLeftPath_pair {G : SimpleGraph V} {M : PlanarMap G} {a b : V} :
    IsLeftPath M [a, b] ↔ G.Adj a b :=
  ⟨fun h ↦ h.2.1 0 (by simp), fun hadj ↦ ⟨by simp,
    fun i hi ↦ by have : i = 0 := by simp at hi; omega
                  subst this; simpa,
    fun i hi ↦ by simp at hi⟩⟩

private lemma isLeftPath_cons₂ {G : SimpleGraph V} {M : PlanarMap G}
    {a b c : V} {t : List V} :
    IsLeftPath M (a :: b :: c :: t) ↔ IsLeftTurn M a b c ∧ IsLeftPath M (b :: c :: t) :=
  ⟨fun h ↦ ⟨h.2.2 0 (by simp), by simp,
      fun i hi ↦ h.2.1 (i + 1) (by simpa using hi),
      fun i hi ↦ h.2.2 (i + 1) (by simpa using hi)⟩,
    fun ⟨hturn, htail⟩ ↦ ⟨by simp,
      fun i hi ↦ match i with
        | 0 => hturn.adj₁ | j + 1 => htail.2.1 j (by simpa using hi),
      fun i hi ↦ match i with
        | 0 => hturn | j + 1 => htail.2.2 j (by simpa using hi)⟩⟩

private lemma isLeftPath_append_overlap {G : SimpleGraph V} {M : PlanarMap G}
    {p : List V} {a b : V} {q : List V}
    (h1 : IsLeftPath M (p ++ [a, b])) (h2 : IsLeftPath M ([a, b] ++ q)) :
    IsLeftPath M (p ++ [a, b] ++ q) := by
  rw [List.append_assoc]
  induction p with
  | nil => exact h2
  | cons x xs ih =>
    cases xs with
    | nil => exact isLeftPath_cons₂.mpr ⟨(isLeftPath_cons₂.mp h1).1, h2⟩
    | cons y ys =>
      rcases ys with _ | ⟨z, zs⟩ <;>
        (have hsp := isLeftPath_cons₂.mp h1; exact isLeftPath_cons₂.mpr ⟨hsp.1, ih hsp.2⟩)

private lemma isLeftPath_map_inside {G G' : SimpleGraph V} {M : PlanarMap G} {M' : PlanarMap G'}
    (S : Set V)
    (hadj_pres : ∀ {x y : V}, x ∉ S → y ∉ S → G.Adj x y → G'.Adj x y)
    (hturn_pres : ∀ {x y z : V},
      x ∉ S → y ∉ S → z ∉ S → IsLeftTurn M x y z → IsLeftTurn M' x y z)
    {L : List V} (hL : IsLeftPath M L) (hS : ∀ v ∈ L, v ∉ S) :
    IsLeftPath M' L := by
  rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have := hL.1; simp at this
  · have := hL.1; simp at this
  · induction t generalizing a b with
    | nil =>
      exact isLeftPath_pair.mpr (hadj_pres (hS a (by simp)) (hS b (by simp))
        (isLeftPath_pair.mp hL))
    | cons c cs ih =>
      have hsp := isLeftPath_cons₂.mp hL
      refine isLeftPath_cons₂.mpr ⟨hturn_pres (hS a (by simp)) (hS b (by simp))
        (hS c (by simp)) hsp.1, ih b c hsp.2 fun v hv ↦ hS v (by simp [hv])⟩

private lemma isLeftPath_replace_prefix {G G' : SimpleGraph V} {M : PlanarMap G}
    {M' : PlanarMap G'} (S : Set V)
    (hadj_pres : ∀ {x y : V}, x ∉ S → y ∉ S → G.Adj x y → G'.Adj x y)
    (hturn_pres : ∀ {x y z : V},
      x ∉ S → y ∉ S → z ∉ S → IsLeftTurn M x y z → IsLeftTurn M' x y z)
    {a₀ x₀ b a' : V} {A : List V}
    (hcorner : ∀ {c : V}, c ∉ S → IsLeftTurn M x₀ b c → IsLeftTurn M' a' b c)
    (hpath : IsLeftPath M ([a₀, x₀, b] ++ A)) (hadj' : G'.Adj a' b)
    (hb : b ∉ S) (hA : ∀ v ∈ A, v ∉ S) :
    IsLeftPath M' ([a', b] ++ A) := by
  cases A with
  | nil => exact isLeftPath_pair.mpr hadj'
  | cons c cs =>
    have h2 := isLeftPath_cons₂.mp (isLeftPath_cons₂.mp hpath).2
    have htail : IsLeftPath M' (b :: c :: cs) :=
      isLeftPath_map_inside S hadj_pres hturn_pres h2.2 fun v hv ↦
        (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hb) (hA v)
    exact isLeftPath_cons₂.mpr ⟨hcorner (hA c (by simp)) h2.1, htail⟩

private lemma list_concat_of_ne_nil {α : Type*} :
    ∀ l : List α, l ≠ [] → ∃ init x, l = init ++ [x]
  | [], h => (h rfl).elim
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: t, _ =>
    let ⟨init, x, hx⟩ := list_concat_of_ne_nil (b :: t) (List.cons_ne_nil b t)
    ⟨a :: init, x, by rw [hx]; rfl⟩

private lemma isLeftPath_replace_ends {G G' : SimpleGraph V} {M : PlanarMap G}
    {M' : PlanarMap G'} (S : Set V)
    (hadj_pres : ∀ {x y : V}, x ∉ S → y ∉ S → G.Adj x y → G'.Adj x y)
    (hturn_pres : ∀ {x y z : V},
      x ∉ S → y ∉ S → z ∉ S → IsLeftTurn M x y z → IsLeftTurn M' x y z)
    {x₀ a b y₀ a' b' : V} {A : List V}
    (hleft : ∀ {c : V}, c ∉ S → IsLeftTurn M x₀ a c → IsLeftTurn M' a' a c)
    (hright : ∀ {c : V}, c ∉ S → IsLeftTurn M c b y₀ → IsLeftTurn M' c b b')
    (hpath : IsLeftPath M ([x₀, a] ++ A ++ [b, y₀]))
    (hadj_r : G'.Adj b b')
    (ha : a ∉ S) (hb : b ∉ S) (hA : ∀ v ∈ A, v ∉ S) :
    IsLeftPath M' ([a', a] ++ A ++ [b, b']) := by
  cases A with
  | nil =>
    have h1 := isLeftPath_cons₂.mp hpath
    have h2 := isLeftPath_cons₂.mp h1.2
    exact isLeftPath_cons₂.mpr ⟨hleft hb h1.1,
      isLeftPath_cons₂.mpr ⟨hright ha h2.1, isLeftPath_pair.mpr hadj_r⟩⟩
  | cons c cs =>
    have hpath' : IsLeftPath M ([x₀] ++ ((a :: c :: (cs ++ [b])) ++ [y₀])) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hpath
    have hmidM : IsLeftPath M (a :: c :: (cs ++ [b])) :=
      isLeftPath_of_append_left (isLeftPath_of_append_right hpath' (by simp)) (by simp)
    have hmidM' : IsLeftPath M' (a :: c :: (cs ++ [b])) := by
      refine isLeftPath_map_inside S hadj_pres hturn_pres hmidM fun v hv ↦ ?_
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | hvc | hv | rfl
      · exact ha
      · exact hvc ▸ hA c (by simp)
      · exact hA v (by simp [hv])
      · exact hb
    have hp_left : IsLeftPath M' ([a', a] ++ (c :: cs) ++ [b]) := by
      have hp := isLeftPath_cons₂.mpr
        ⟨hleft (hA c (by simp)) (isLeftPath_cons₂.mp hpath).1, hmidM'⟩
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hp
    obtain ⟨init, x, hAeq⟩ := list_concat_of_ne_nil (c :: cs) (List.cons_ne_nil c cs)
    have hx : x ∉ S := hA x (by rw [hAeq]; simp)
    have htailM : IsLeftPath M [x, b, y₀] := by
      have h' : IsLeftPath M (([x₀, a] ++ init) ++ [x, b, y₀]) := by
        simpa only [hAeq, List.cons_append, List.nil_append, List.append_assoc] using hpath
      exact isLeftPath_of_append_right h' (by simp)
    have htailM' : IsLeftPath M' ([x, b] ++ [b']) :=
      isLeftPath_cons₂.mpr ⟨hright hx (isLeftPath_cons₂.mp htailM).1,
        isLeftPath_pair.mpr hadj_r⟩
    have hp_left' : IsLeftPath M' (([a', a] ++ init) ++ [x, b]) := by
      simpa only [hAeq, List.cons_append, List.nil_append, List.append_assoc] using hp_left
    simpa only [hAeq, List.cons_append, List.nil_append, List.append_assoc] using
      isLeftPath_append_overlap hp_left' htailM'

/-- Under smoothed corner left-turn preservation at `v₂` when removing `{u₀, v₀}`, the updated
vertex neighbor `f₁' = [v₁, v₂] ++ A₂` remains a valid `IsLeftPath` (`manuscript.tex:1444`). -/
theorem isLeftPath_isthmusNbrF1' {G G' : SimpleGraph V} {M : PlanarMap G} {M' : PlanarMap G'}
    {u₀ v₀ v₁ v₂ : V} {A₂ : List V}
    (hf₁ : IsLeftPath M (isthmusNbrF1 v₁ v₀ v₂ A₂)) (hadj_v : G'.Adj v₁ v₂)
    (hv₂ : v₂ ∉ ({u₀, v₀} : Set V)) (hA₂ : ∀ x ∈ A₂, x ∉ ({u₀, v₀} : Set V))
    (hadj_pres : ∀ {x y : V},
      x ∉ ({u₀, v₀} : Set V) → y ∉ ({u₀, v₀} : Set V) → G.Adj x y → G'.Adj x y)
    (hturn_pres : ∀ {x y z : V},
      x ∉ ({u₀, v₀} : Set V) → y ∉ ({u₀, v₀} : Set V) → z ∉ ({u₀, v₀} : Set V) →
      IsLeftTurn M x y z → IsLeftTurn M' x y z)
    (hturn_v2 : ∀ {c : V},
      c ∉ ({u₀, v₀} : Set V) → IsLeftTurn M v₀ v₂ c → IsLeftTurn M' v₁ v₂ c) :
    IsLeftPath M' (isthmusNbrF1' v₁ v₂ A₂) :=
  isLeftPath_replace_prefix ({u₀, v₀} : Set V) hadj_pres hturn_pres hturn_v2 hf₁ hadj_v hv₂ hA₂

/-- Under smoothed corner left-turn preservation at `u₁, u₂, v₁, v₂` when removing `{u₀, v₀}`,
the merged cell `f'_{2,3} = [u₁, u₂] ++ A₁ ++ [v₂, v₁] ++ A₃ ++ [u₂, u₁] ++ A₄` remains a valid
`IsLeftPath` (`manuscript.tex:1447`). -/
theorem isLeftPath_isthmusNbrF23' {G G' : SimpleGraph V} {M : PlanarMap G} {M' : PlanarMap G'}
    {u₀ v₀ u₁ u₂ v₁ v₂ : V} {A₁ A₃ A₄ : List V}
    (hf₂_cyc : IsLeftPath M (isthmusNbrF2 v₂ v₀ u₀ u₂ A₁ ++ [v₂, v₀]))
    (hf₃ : IsLeftPath M (isthmusNbrF3 u₁ u₀ v₀ v₁ u₂ A₃ A₄))
    (hadj_u : G'.Adj u₁ u₂) (hadj_v : G'.Adj v₂ v₁)
    (hu₁ : u₁ ∉ ({u₀, v₀} : Set V)) (hu₂ : u₂ ∉ ({u₀, v₀} : Set V))
    (hv₁ : v₁ ∉ ({u₀, v₀} : Set V)) (hv₂ : v₂ ∉ ({u₀, v₀} : Set V))
    (hA₁ : ∀ x ∈ A₁, x ∉ ({u₀, v₀} : Set V))
    (hA₃ : ∀ x ∈ A₃, x ∉ ({u₀, v₀} : Set V))
    (hA₄ : ∀ x ∈ A₄, x ∉ ({u₀, v₀} : Set V))
    (hadj_pres : ∀ {x y : V},
      x ∉ ({u₀, v₀} : Set V) → y ∉ ({u₀, v₀} : Set V) → G.Adj x y → G'.Adj x y)
    (hturn_pres : ∀ {x y z : V},
      x ∉ ({u₀, v₀} : Set V) → y ∉ ({u₀, v₀} : Set V) → z ∉ ({u₀, v₀} : Set V) →
      IsLeftTurn M x y z → IsLeftTurn M' x y z)
    (hturn_u2_start : ∀ {c : V},
      c ∉ ({u₀, v₀} : Set V) → IsLeftTurn M u₀ u₂ c → IsLeftTurn M' u₁ u₂ c)
    (hturn_v2_end : ∀ {c : V},
      c ∉ ({u₀, v₀} : Set V) → IsLeftTurn M c v₂ v₀ → IsLeftTurn M' c v₂ v₁)
    (hturn_v1_start : ∀ {c : V},
      c ∉ ({u₀, v₀} : Set V) → IsLeftTurn M v₀ v₁ c → IsLeftTurn M' v₂ v₁ c)
    (hturn_u2_end : ∀ {c : V},
      c ∉ ({u₀, v₀} : Set V) → IsLeftTurn M c u₂ u₀ → IsLeftTurn M' c u₂ u₁)
    (hturn_u1_start : ∀ {c : V},
      c ∉ ({u₀, v₀} : Set V) → IsLeftTurn M u₀ u₁ c → IsLeftTurn M' u₂ u₁ c) :
    IsLeftPath M' (isthmusNbrF23' u₁ u₂ v₂ v₁ A₁ A₃ A₄) := by
  let S : Set V := {u₀, v₀}
  have hf2_seg : IsLeftPath M ([u₀, u₂] ++ A₁ ++ [v₂, v₀]) := by
    have h' : IsLeftPath M ([v₂, v₀] ++ ([u₀, u₂] ++ A₁ ++ [v₂, v₀])) := by
      simpa only [isthmusNbrF2, List.cons_append, List.nil_append,
        List.append_assoc] using hf₂_cyc
    exact isLeftPath_of_append_right h' (by simp)
  have hf3_mid : IsLeftPath M ([v₀, v₁] ++ A₃ ++ [u₂, u₀]) := by
    have h' : IsLeftPath M (([u₁, u₀] ++ ([v₀, v₁] ++ A₃ ++ [u₂, u₀])) ++ ([u₁] ++ A₄)) := by
      simpa only [isthmusNbrF3, List.cons_append, List.nil_append,
        List.append_assoc] using hf₃
    exact isLeftPath_of_append_right (isLeftPath_of_append_left h' (by simp)) (by simp)
  have hf3_tail : IsLeftPath M ([u₂, u₀, u₁] ++ A₄) := by
    have h' : IsLeftPath M (([u₁, u₀, v₀, v₁] ++ A₃) ++ ([u₂, u₀, u₁] ++ A₄)) := by
      simpa only [isthmusNbrF3, List.cons_append, List.nil_append,
        List.append_assoc] using hf₃
    exact isLeftPath_of_append_right h' (by simp)
  have hp1 : IsLeftPath M' ([u₁, u₂] ++ A₁ ++ [v₂, v₁]) :=
    isLeftPath_replace_ends S hadj_pres hturn_pres hturn_u2_start hturn_v2_end hf2_seg
      hadj_v hu₂ hv₂ hA₁
  have hp2 : IsLeftPath M' ([v₂, v₁] ++ A₃ ++ [u₂, u₁]) :=
    isLeftPath_replace_ends S hadj_pres hturn_pres hturn_v1_start hturn_u2_end hf3_mid
      hadj_u.symm hv₁ hu₂ hA₃
  have hp3 : IsLeftPath M' ([u₂, u₁] ++ A₄) :=
    isLeftPath_replace_prefix S hadj_pres hturn_pres hturn_u1_start hf3_tail hadj_u.symm hu₁ hA₄
  have hp23 := isLeftPath_append_overlap hp2 hp3
  have hp123 := isLeftPath_append_overlap hp1 (by simpa only [List.append_assoc] using hp23)
  simpa only [isthmusNbrF23', List.append_assoc] using hp123

end IsthmusNeighborLeftLoop

end Papers.arxiv_2101_00966
