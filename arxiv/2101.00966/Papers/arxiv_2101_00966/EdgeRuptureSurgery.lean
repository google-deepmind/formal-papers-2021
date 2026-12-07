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
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarSurgery

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Edge-Rupture Surgery (`arXiv:2101.00966v2`, §2.3, Def. 7, Lemmas 2–3)

Formalizes the graph and rotation-system surgery for rupturing a rupturable edge `e = {u₀, v₀}`
of a combinatorial foam `𝒢 : CombinatorialFoam`, proving:

1. **Non-isthmus and boundary structure (`conlem`, `manuscript.tex:705-714`)**: both darts of a
   rupturable edge lie in distinct inner faces (`¬ 𝒢.M.SameFace d d.symm`), `e` is not on the
   outer cycle, `graph` is connected and cubic, and any boundary vertex `u₀` (or `v₀`) on
   `outer` is flanked by `u₂ → u₀ → u₁` (resp. `v₁ → v₀ → v₂`).
2. **Rotation and face-permutation surgery**: explicit bijection `dartEquiv` between
   `graph.Dart` and surviving darts `SurvDart`, conjugation of `rot`, exact 6-swap + 1-merge
   factorization of `facePerm`, Euler's dart formula yielding `planarMap : PlanarMap graph`,
   and the exact orbit correspondence relating `planarMap.SameFace` to `𝒢.M.SameFace`.

## Source correspondence

- `manuscript.tex:647-670` (Definition 7 `rupdef2`): `RuptureSite`, `graph`, `rotPerm`,
  `planarMap`.
- `manuscript.tex:705-714` (Lemma 3 `conlem`): `rupturable_not_sameFace`, `graph_connected`.
-/

public section

namespace Papers.arxiv_2101_00966

open Equiv Function Set SimpleGraph TauCeti

private lemma rot_apply_inv {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) (x : G.Dart) :
    M.rot (M.rot⁻¹ x) = x :=
  M.rot.apply_symm_apply x

private lemma rot_inv_fst {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) (x : G.Dart) :
    (M.rot⁻¹ x).fst = x.fst := by
  rw [← M.rot_fst (M.rot⁻¹ x), rot_apply_inv]

/-! ### 1. Structural Properties of Rupturable Edges and Outer Cycle -/

section RupturableStructure

/-- Any typical edge `e = s(d.fst, d.snd)` has exactly two edge neighbors, both inner faces, and
its two darts lie in distinct faces (`¬ 𝒢.M.SameFace d d.symm`). -/
theorem IsTypicalEdge.edgeNeighbors_two {𝒢 : CombinatorialFoam} {d : 𝒢.G.Dart}
    (htyp : IsTypicalEdge 𝒢 s(d.fst, d.snd)) :
    (edgeNeighbors 𝒢 s(d.fst, d.snd)).card = 2 ∧
    Quotient.mk _ d ∈ 𝒢.innerFaces ∧
    Quotient.mk _ d.symm ∈ 𝒢.innerFaces ∧
    ¬ 𝒢.M.SameFace d d.symm := by
  classical
  let e := s(d.fst, d.snd)
  have hcard2 : (edgeNeighbors 𝒢 e).card = 2 := by
    dsimp only [e]
    rw [isTypicalEdge_def, isTypicalInteriorEdge_def, isTypicalBoundaryEdge_def] at htyp
    rcases htyp with ⟨_, _, _, _, h4⟩ | ⟨_, _, hcases⟩
    · exact ((lemma_one_neighbors 𝒢 (d := d)).2.2.2 h4).1
    · rcases hcases with ⟨_, h2, _, _⟩ | ⟨_, _, h2, _⟩ <;> exact h2
  have hedge_sub : edgeNeighbors 𝒢 e ⊆ {Quotient.mk _ d, Quotient.mk _ d.symm} := by
    intro f hf
    rw [mem_edgeNeighbors_iff] at hf
    rcases hf.2 with ⟨d', hd', rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Sym2.eq_iff.mp hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (congrArg (Quotient.mk _) (Dart.ext _ _ (Prod.ext h1 h2)))
    · exact Or.inr (congrArg (Quotient.mk _) (Dart.ext _ _ (Prod.ext h1 h2)))
  have hne : Quotient.mk (Equiv.Perm.SameCycle.setoid 𝒢.M.facePerm) d ≠
      Quotient.mk _ d.symm := by
    intro heq
    have hcard1 : (edgeNeighbors 𝒢 e).card ≤ 1 := by
      refine (Finset.card_le_card hedge_sub).trans ?_
      rw [heq, Finset.pair_eq_singleton, Finset.card_singleton]
    omega
  have hmem_pair : {Quotient.mk _ d, Quotient.mk _ d.symm} = edgeNeighbors 𝒢 e :=
    (Finset.eq_of_subset_of_card_le hedge_sub (by
      rw [Finset.card_pair hne]; exact hcard2.ge)).symm
  have hd_in : Quotient.mk _ d ∈ edgeNeighbors 𝒢 e := by
    rw [← hmem_pair]; simp
  have hds_in : Quotient.mk _ d.symm ∈ edgeNeighbors 𝒢 e := by
    rw [← hmem_pair]; simp
  rw [mem_edgeNeighbors_iff] at hd_in hds_in
  exact ⟨hcard2, hd_in.1, hds_in.1, fun hsf ↦ hne (Quotient.sound hsf)⟩

/-- Neither dart of a rupturable edge lies on the outer cycle. -/
theorem IsRupturable.notMem_cycleEdgeSet_outer {𝒢 : CombinatorialFoam} {d : 𝒢.G.Dart}
    (hrup : IsRupturable 𝒢 s(d.fst, d.snd)) :
    s(d.fst, d.snd) ∉ ChenYuPlanar.cycleEdgeSet 𝒢.outer := by
  have ⟨_, hd_in, hds_in, _⟩ := ((isRupturable_def _ _).mp hrup).1.edgeNeighbors_two
  rw [CombinatorialFoam.mem_innerFaces_iff] at hd_in hds_in
  intro hmem
  obtain ⟨i, hi, heq⟩ := hmem
  let hci := cycleDart 𝒢.outerCycle ⟨i, hi⟩
  have heq' : s(hci.fst, hci.snd) = s(d.fst, d.snd) := by
    simpa only [hci, cycleDart_def] using heq.symm
  have houter : Quotient.mk _ hci = 𝒢.outerFace :=
    (𝒢.eq_outerFace_iff hci).mpr ⟨⟨i, hi⟩, rfl⟩
  rcases Sym2.eq_iff.mp heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : hci = d := Dart.ext _ _ (Prod.ext h1 h2)
    rw [this] at houter; exact hd_in houter
  · have : hci = d.symm := Dart.ext _ _ (Prod.ext h1 h2)
    rw [this] at houter; exact hds_in houter

/-- Both darts of a rupturable edge lie in distinct faces (`conlem`). -/
theorem rupturable_not_sameFace {𝒢 : CombinatorialFoam} {d : 𝒢.G.Dart}
    (hrup : IsRupturable 𝒢 s(d.fst, d.snd)) : ¬ 𝒢.M.SameFace d d.symm :=
  ((isRupturable_def _ _).mp hrup).1.edgeNeighbors_two.2.2.2

/-- If `v ∈ 𝒢.outer` and dart `e₀` at `v` is not on the outer face (neither `e₀` nor `e₀.symm`),
then `𝒢.outer` passes through `u₂ → v → u₁` where `u₂ = (M.rot e₀).snd` and
`u₁ = (M.rot⁻¹ e₀).snd`. -/
theorem outer_neighbors_of_dart {𝒢 : CombinatorialFoam} {e₀ : 𝒢.G.Dart}
    (hv : e₀.fst ∈ 𝒢.outer) (hno1 : Quotient.mk _ e₀ ≠ 𝒢.outerFace)
    (hno2 : Quotient.mk _ e₀.symm ≠ 𝒢.outerFace) :
    ∃ (i j : Fin 𝒢.outer.length),
      (i.1 + 1) % 𝒢.outer.length = j.1 ∧
      cycleDart 𝒢.outerCycle i =
        ⟨(u2OfDart 𝒢.M e₀, e₀.fst), (adj_u2OfDart 𝒢.M e₀).symm⟩ ∧
      cycleDart 𝒢.outerCycle j = 𝒢.M.rot⁻¹ e₀ := by
  obtain ⟨ν, poly, hvalid⟩ := 𝒢.realizable
  rw [List.mem_iff_getElem] at hv
  obtain ⟨j0, hj0, hget⟩ := hv
  let j : Fin 𝒢.outer.length := ⟨j0, hj0⟩
  have hlen : 0 < 𝒢.outer.length := 𝒢.outerCycle.length_pos
  let i : Fin 𝒢.outer.length := ⟨(j0 + (𝒢.outer.length - 1)) % 𝒢.outer.length,
    Nat.mod_lt _ hlen⟩
  have hij : (i.1 + 1) % 𝒢.outer.length = j.1 := by
    dsimp only [i, j]
    rw [Nat.mod_add_mod]
    have heq : j0 + (𝒢.outer.length - 1) + 1 = j0 + 𝒢.outer.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
  have hfp_eq : 𝒢.M.facePerm (cycleDart 𝒢.outerCycle i) = cycleDart 𝒢.outerCycle j := by
    have hij' : (⟨(i.1 + 1) % 𝒢.outer.length, Nat.mod_lt _ hlen⟩ : Fin 𝒢.outer.length) = j :=
      Fin.ext hij
    simpa only [hij'] using hvalid.outer_facePerm i
  have hci_snd : (cycleDart 𝒢.outerCycle i).snd = e₀.fst := by
    rw [← 𝒢.M.facePerm_fst, hfp_eq, cycleDart_def]
    exact hget
  have hcj_ne1 : cycleDart 𝒢.outerCycle j ≠ e₀ := fun heq ↦
    hno1 (heq ▸ (𝒢.eq_outerFace_iff _).mpr ⟨j, rfl⟩)
  have hcis_ne1 : (cycleDart 𝒢.outerCycle i).symm ≠ e₀ := fun heq ↦ by
    have hci_eq : cycleDart 𝒢.outerCycle i = e₀.symm := by simpa using congrArg Dart.symm heq
    exact hno2 (hci_eq ▸ (𝒢.eq_outerFace_iff _).mpr ⟨i, rfl⟩)
  have hrot_eq : 𝒢.M.rot (cycleDart 𝒢.outerCycle i).symm = cycleDart 𝒢.outerCycle j := by
    rwa [← PlanarMap.facePerm_apply]
  have hcis_eq : (cycleDart 𝒢.outerCycle i).symm = 𝒢.M.rot e₀ := by
    rcases rot_orbit_of_cubic 𝒢.cubic 𝒢.M (d := e₀)
        (d' := (cycleDart 𝒢.outerCycle i).symm) hci_snd with h | h | h
    · exact (hcis_ne1 h).elim
    · exact h
    · rw [h, rot_apply_inv] at hrot_eq
      exact (hcj_ne1 hrot_eq.symm).elim
  have hcj_eq : cycleDart 𝒢.outerCycle j = 𝒢.M.rot⁻¹ e₀ := by
    rw [← hrot_eq, hcis_eq, rot_sq_eq_inv_of_cubic 𝒢.cubic 𝒢.M e₀]
  refine ⟨i, j, hij, ?_, hcj_eq⟩
  have hci_eq : cycleDart 𝒢.outerCycle i = (𝒢.M.rot e₀).symm := by
    simpa using congrArg Dart.symm hcis_eq
  rw [hci_eq]
  apply Dart.ext
  exact Prod.ext (u2OfDart_def 𝒢.M e₀).symm (𝒢.M.rot_fst e₀)

end RupturableStructure

/-! ### 2. Rupture Graph, Surviving Vertices, and Dart Bijection -/

section RuptureSurgeryCore

/-- Package containing a `CombinatorialFoam`, a rupturable edge `e`, and a chosen dart `d` with
`s(d.fst, d.snd) = e`. -/
structure RuptureSite where
  /-- Ambient combinatorial foam being ruptured. -/
  𝒢 : CombinatorialFoam
  /-- Oriented dart `u₀ → v₀` representing the rupturable edge `s(d.fst, d.snd)`. -/
  d : 𝒢.G.Dart
  rupturable : IsRupturable 𝒢 s(d.fst, d.snd)

namespace RuptureSite

variable (S : RuptureSite)

/-- Surviving vertex subset `{w : S.𝒢.verts | w ≠ u₀ ∧ w ≠ v₀}`. -/
abbrev VertSet : Set S.𝒢.verts := {w : S.𝒢.verts | w ≠ S.d.fst ∧ w ≠ S.d.snd}

/-- Surviving vertex `Finset ℕ` (`S.𝒢.verts.erase u₀.1 |>.erase v₀.1`). -/
abbrev vertsFinset : Finset ℕ := (S.𝒢.verts.erase S.d.fst.1).erase S.d.snd.1

theorem u1_mem_vertSet : u1OfDart S.𝒢.M S.d ∈ S.VertSet :=
  ⟨(adj_u1OfDart S.𝒢.M S.d).ne.symm, u1OfDart_ne_snd S.𝒢.cubic S.𝒢.M S.d⟩

theorem u2_mem_vertSet : u2OfDart S.𝒢.M S.d ∈ S.VertSet :=
  ⟨(adj_u2OfDart S.𝒢.M S.d).ne.symm, u2OfDart_ne_snd S.𝒢.cubic S.𝒢.M S.d⟩

theorem v1_mem_vertSet : v1OfDart S.𝒢.M S.d ∈ S.VertSet :=
  ⟨v1OfDart_ne_fst S.𝒢.cubic S.𝒢.M S.d, (adj_v1OfDart S.𝒢.M S.d).ne.symm⟩

theorem v2_mem_vertSet : v2OfDart S.𝒢.M S.d ∈ S.VertSet :=
  ⟨v2OfDart_ne_fst S.𝒢.cubic S.𝒢.M S.d, (adj_v2OfDart S.𝒢.M S.d).ne.symm⟩

/-- Neighbor `u₁` of `u₀` viewed in `S.VertSet`. -/
def u1' : S.VertSet := ⟨u1OfDart S.𝒢.M S.d, S.u1_mem_vertSet⟩
/-- Neighbor `u₂` of `u₀` viewed in `S.VertSet`. -/
def u2' : S.VertSet := ⟨u2OfDart S.𝒢.M S.d, S.u2_mem_vertSet⟩
/-- Neighbor `v₁` of `v₀` viewed in `S.VertSet`. -/
def v1' : S.VertSet := ⟨v1OfDart S.𝒢.M S.d, S.v1_mem_vertSet⟩
/-- Neighbor `v₂` of `v₀` viewed in `S.VertSet`. -/
def v2' : S.VertSet := ⟨v2OfDart S.𝒢.M S.d, S.v2_mem_vertSet⟩

@[simp] theorem u1'_val : S.u1'.1 = u1OfDart S.𝒢.M S.d := by rfl
@[simp] theorem u2'_val : S.u2'.1 = u2OfDart S.𝒢.M S.d := by rfl
@[simp] theorem v1'_val : S.v1'.1 = v1OfDart S.𝒢.M S.d := by rfl
@[simp] theorem v2'_val : S.v2'.1 = v2OfDart S.𝒢.M S.d := by rfl

theorem u1'_ne_u2' : S.u1' ≠ S.u2' := fun h ↦
  u1OfDart_ne_u2OfDart S.𝒢.cubic S.𝒢.M S.d (congrArg Subtype.val h)

theorem v1'_ne_v2' : S.v1' ≠ S.v2' := fun h ↦
  v1OfDart_ne_v2OfDart S.𝒢.cubic S.𝒢.M S.d (congrArg Subtype.val h)

theorem not_adj_u1_u2 : ¬ S.𝒢.G.Adj S.u1'.1 S.u2'.1 :=
  (((isRupturable_def _ _).mp S.rupturable).2.2.2 S.d rfl).1

theorem not_adj_v1_v2 : ¬ S.𝒢.G.Adj S.v1'.1 S.v2'.1 :=
  (((isRupturable_def _ _).mp S.rupturable).2.2.2 S.d rfl).2.1

theorem sym2_u_ne_sym2_v : s(S.u1'.1, S.u2'.1) ≠ s(S.v1'.1, S.v2'.1) :=
  (((isRupturable_def _ _).mp S.rupturable).2.2.2 S.d rfl).2.2.1

theorem sym2_u'_ne_sym2_v' : s(S.u1', S.u2') ≠ s(S.v1', S.v2') := fun h ↦
  S.sym2_u_ne_sym2_v (by simpa only [Sym2.map_mk] using congrArg (Sym2.map Subtype.val) h)

theorem outer_length_ge_three : 3 ≤ S.𝒢.outer.length := by
  classical
  have h := (((isRupturable_def _ _).mp S.rupturable).2.2.2 S.d rfl).2.2.2
  omega

theorem outer_length_ge_four_of_fst (h : S.d.fst ∈ S.𝒢.outer) : 4 ≤ S.𝒢.outer.length := by
  classical
  have hbd : S.𝒢.isBoundaryVertex S.d.fst := (S.𝒢.isBoundaryVertex_def _).mpr h
  have hlen := (((isRupturable_def _ _).mp S.rupturable).2.2.2 S.d rfl).2.2.2
  simp only [hbd, ↓reduceIte] at hlen
  split_ifs at hlen <;> omega

theorem outer_length_ge_four_of_snd (h : S.d.snd ∈ S.𝒢.outer) : 4 ≤ S.𝒢.outer.length := by
  classical
  have hbd : S.𝒢.isBoundaryVertex S.d.snd := (S.𝒢.isBoundaryVertex_def _).mpr h
  have hlen := (((isRupturable_def _ _).mp S.rupturable).2.2.2 S.d rfl).2.2.2
  simp only [hbd, ↓reduceIte] at hlen
  split_ifs at hlen <;> omega

theorem outer_length_ge_five_of_both (h1 : S.d.fst ∈ S.𝒢.outer) (h2 : S.d.snd ∈ S.𝒢.outer) :
    5 ≤ S.𝒢.outer.length := by
  classical
  have hbd1 : S.𝒢.isBoundaryVertex S.d.fst := (S.𝒢.isBoundaryVertex_def _).mpr h1
  have hbd2 : S.𝒢.isBoundaryVertex S.d.snd := (S.𝒢.isBoundaryVertex_def _).mpr h2
  have hlen := (((isRupturable_def _ _).mp S.rupturable).2.2.2 S.d rfl).2.2.2
  simp only [hbd1, hbd2, ↓reduceIte] at hlen
  omega

/-- Post-rupture graph `G'` on `S.VertSet` (`(G.induce V') + {u₁, u₂} + {v₁, v₂}`). -/
def graph : SimpleGraph S.VertSet :=
  ChenYuPlanar.addEdge (ChenYuPlanar.addEdge (S.𝒢.G.induce S.VertSet) S.u1' S.u2') S.v1' S.v2'

theorem graph_adj_iff {a b : S.VertSet} :
    S.graph.Adj a b ↔
      S.𝒢.G.Adj a.1 b.1 ∨ (s(a, b) = s(S.u1', S.u2') ∧ a ≠ b) ∨
        (s(a, b) = s(S.v1', S.v2') ∧ a ≠ b) := by
  simp only [graph, ChenYuPlanar.addEdge_adj, SimpleGraph.induce_adj]
  tauto

/-- Equivalence between `S.VertSet` and the vertex `Finset` `S.vertsFinset`. -/
def vertEquivFinset : S.VertSet ≃ S.vertsFinset where
  toFun x := ⟨x.1.1, by
    dsimp only [vertsFinset]
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun h ↦ x.2.2 (Subtype.ext h), fun h ↦ x.2.1 (Subtype.ext h), x.1.2⟩⟩
  invFun y := ⟨⟨y.1, by
    have hy := y.2
    dsimp only [vertsFinset] at hy
    rw [Finset.mem_erase, Finset.mem_erase] at hy
    exact hy.2.2⟩, by
    have hy := y.2
    dsimp only [vertsFinset] at hy
    rw [Finset.mem_erase, Finset.mem_erase] at hy
    exact ⟨fun h ↦ hy.2.1 (congrArg Subtype.val h), fun h ↦ hy.1 (congrArg Subtype.val h)⟩⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl

/-- Surviving darts of `S.𝒢.G` (`y.fst ∉ {u₀, v₀}`). -/
abbrev SurvDart : Type _ := {y : S.𝒢.G.Dart // y.fst ≠ S.d.fst ∧ y.fst ≠ S.d.snd}

private lemma adj_of_snd_eq_u0 {w : S.𝒢.verts} (hw : w ≠ S.d.snd) (hadj : S.𝒢.G.Adj w S.d.fst) :
    w = S.u1'.1 ∨ w = S.u2'.1 := by
  let x : S.𝒢.G.Dart := ⟨(S.d.fst, w), hadj.symm⟩
  rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M (d := S.d) (d' := x) rfl with h | h | h
  · exact (hw (congrArg (fun z : S.𝒢.G.Dart ↦ z.snd) h)).elim
  · exact Or.inr ((congrArg (fun z : S.𝒢.G.Dart ↦ z.snd) h).trans
      ((u2OfDart_def S.𝒢.M S.d).symm.trans S.u2'_val.symm))
  · exact Or.inl ((congrArg (fun z : S.𝒢.G.Dart ↦ z.snd) h).trans
      ((u1OfDart_def S.𝒢.M S.d).symm.trans S.u1'_val.symm))

private lemma adj_of_snd_eq_v0 {w : S.𝒢.verts} (hw : w ≠ S.d.fst) (hadj : S.𝒢.G.Adj w S.d.snd) :
    w = S.v1'.1 ∨ w = S.v2'.1 := by
  let x : S.𝒢.G.Dart := ⟨(S.d.snd, w), hadj.symm⟩
  rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M (d := S.d.symm) (d' := x) rfl with h | h | h
  · exact (hw (congrArg (fun z : S.𝒢.G.Dart ↦ z.snd) h)).elim
  · exact Or.inl ((congrArg (fun z : S.𝒢.G.Dart ↦ z.snd) h).trans
      ((v1OfDart_def S.𝒢.M S.d).symm.trans S.v1'_val.symm))
  · exact Or.inr ((congrArg (fun z : S.𝒢.G.Dart ↦ z.snd) h).trans
      ((v2OfDart_def S.𝒢.M S.d).symm.trans S.v2'_val.symm))

private lemma adj_u1'_u0 : S.𝒢.G.Adj S.u1'.1 S.d.fst := (adj_u1OfDart S.𝒢.M S.d).symm
private lemma adj_u2'_u0 : S.𝒢.G.Adj S.u2'.1 S.d.fst := (adj_u2OfDart S.𝒢.M S.d).symm
private lemma adj_v1'_v0 : S.𝒢.G.Adj S.v1'.1 S.d.snd := (adj_v1OfDart S.𝒢.M S.d).symm
private lemma adj_v2'_v0 : S.𝒢.G.Adj S.v2'.1 S.d.snd := (adj_v2OfDart S.𝒢.M S.d).symm

/-- Surviving dart `u₁ → u₀` of `S.𝒢.G`. -/
def yu1 : S.SurvDart := ⟨⟨(S.u1'.1, S.d.fst), S.adj_u1'_u0⟩, S.u1'.2⟩
/-- Surviving dart `u₂ → u₀` of `S.𝒢.G`. -/
def yu2 : S.SurvDart := ⟨⟨(S.u2'.1, S.d.fst), S.adj_u2'_u0⟩, S.u2'.2⟩
/-- Surviving dart `v₁ → v₀` of `S.𝒢.G`. -/
def yv1 : S.SurvDart := ⟨⟨(S.v1'.1, S.d.snd), S.adj_v1'_v0⟩, S.v1'.2⟩
/-- Surviving dart `v₂ → v₀` of `S.𝒢.G`. -/
def yv2 : S.SurvDart := ⟨⟨(S.v2'.1, S.d.snd), S.adj_v2'_v0⟩, S.v2'.2⟩

private lemma yu1_fst : S.yu1.1.fst = S.u1'.1 := rfl
private lemma yu1_snd : S.yu1.1.snd = S.d.fst := rfl
private lemma yu2_fst : S.yu2.1.fst = S.u2'.1 := rfl
private lemma yu2_snd : S.yu2.1.snd = S.d.fst := rfl
private lemma yv1_fst : S.yv1.1.fst = S.v1'.1 := rfl
private lemma yv1_snd : S.yv1.1.snd = S.d.snd := rfl
private lemma yv2_fst : S.yv2.1.fst = S.v2'.1 := rfl
private lemma yv2_snd : S.yv2.1.snd = S.d.snd := rfl

/-- Canonical injection from `S.graph.Dart` to `S.SurvDart`, mapping the 4 new smoothed darts to
the 4 darts entering `{u₀, v₀}` from `{u₁, u₂, v₁, v₂}`. -/
def inDart (x : S.graph.Dart) : S.SurvDart :=
  if h1 : x.fst = S.u1' ∧ x.snd = S.u2' then S.yu1
  else if h2 : x.fst = S.u2' ∧ x.snd = S.u1' then S.yu2
  else if h3 : x.fst = S.v1' ∧ x.snd = S.v2' then S.yv1
  else if h4 : x.fst = S.v2' ∧ x.snd = S.v1' then S.yv2
  else
    ⟨⟨(x.fst.1, x.snd.1), by
      rcases S.graph_adj_iff.mp x.adj with hadj | ⟨heq, _⟩ | ⟨heq, _⟩
      · exact hadj
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h1 ⟨ha, hb⟩
        · exact h2 ⟨ha, hb⟩
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h3 ⟨ha, hb⟩
        · exact h4 ⟨ha, hb⟩⟩, x.fst.2⟩

/-- Inverse bijection from `S.SurvDart` to `S.graph.Dart`. -/
def outDart (y : S.SurvDart) : S.graph.Dart :=
  if h1 : y.1.fst = S.u1'.1 ∧ y.1.snd = S.d.fst then
    ⟨(S.u1', S.u2'), S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, S.u1'_ne_u2'⟩))⟩
  else if h2 : y.1.fst = S.u2'.1 ∧ y.1.snd = S.d.fst then
    ⟨(S.u2', S.u1'), S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))⟩
  else if h3 : y.1.fst = S.v1'.1 ∧ y.1.snd = S.d.snd then
    ⟨(S.v1', S.v2'), S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))⟩
  else if h4 : y.1.fst = S.v2'.1 ∧ y.1.snd = S.d.snd then
    ⟨(S.v2', S.v1'), S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨Sym2.eq_swap, S.v1'_ne_v2'.symm⟩))⟩
  else
    have hsnd_ne : y.1.snd ≠ S.d.fst ∧ y.1.snd ≠ S.d.snd := by
      rcases y with ⟨z, hz⟩
      dsimp only at h1 h2 h3 h4 ⊢
      refine ⟨fun hu0 ↦ ?_, fun hv0 ↦ ?_⟩
      · rcases S.adj_of_snd_eq_u0 hz.2 (hu0 ▸ z.adj) with hw1 | hw2
        · exact h1 ⟨hw1, hu0⟩
        · exact h2 ⟨hw2, hu0⟩
      · rcases S.adj_of_snd_eq_v0 hz.1 (hv0 ▸ z.adj) with hw1 | hw2
        · exact h3 ⟨hw1, hv0⟩
        · exact h4 ⟨hw2, hv0⟩
    ⟨(⟨y.1.fst, y.2⟩, ⟨y.1.snd, hsnd_ne⟩), S.graph_adj_iff.mpr (Or.inl y.1.adj)⟩

theorem inDart_u1_u2 (h : S.graph.Adj S.u1' S.u2') :
    S.inDart ⟨(S.u1', S.u2'), h⟩ = S.yu1 := by
  dsimp only [inDart]
  rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]

theorem inDart_u2_u1 (h : S.graph.Adj S.u2' S.u1') :
    S.inDart ⟨(S.u2', S.u1'), h⟩ = S.yu2 := by
  dsimp only [inDart]
  rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ S.u1'_ne_u2' h1.1.symm),
    dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]

theorem inDart_v1_v2 (h : S.graph.Adj S.v1' S.v2') :
    S.inDart ⟨(S.v1', S.v2'), h⟩ = S.yv1 := by
  dsimp only [inDart]
  rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦
      S.sym2_u'_ne_sym2_v' (by rw [← h1.1, ← h1.2])),
    dite_eq_right_of_eq_false (eq_false fun h2 ↦
      S.sym2_u'_ne_sym2_v' (by rw [← h2.1, ← h2.2, Sym2.eq_swap])),
    dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]

theorem inDart_v2_v1 (h : S.graph.Adj S.v2' S.v1') :
    S.inDart ⟨(S.v2', S.v1'), h⟩ = S.yv2 := by
  dsimp only [inDart]
  rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦
      S.sym2_u'_ne_sym2_v' (by rw [← h1.1, ← h1.2, Sym2.eq_swap])),
    dite_eq_right_of_eq_false (eq_false fun h2 ↦
      S.sym2_u'_ne_sym2_v' (by rw [← h2.1, ← h2.2])),
    dite_eq_right_of_eq_false (eq_false fun h3 ↦ S.v1'_ne_v2' h3.1.symm),
    dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]

theorem inDart_of_adj {x : S.graph.Dart} (hG : S.𝒢.G.Adj x.fst.1 x.snd.1) :
    (S.inDart x).1 = ⟨(x.fst.1, x.snd.1), hG⟩ := by
  dsimp only [inDart]
  split_ifs with h1 h2 h3 h4
  · exact (S.not_adj_u1_u2 (h1.1 ▸ h1.2 ▸ hG)).elim
  · exact (S.not_adj_u1_u2 (h2.1 ▸ h2.2 ▸ hG).symm).elim
  · exact (S.not_adj_v1_v2 (h3.1 ▸ h3.2 ▸ hG)).elim
  · exact (S.not_adj_v1_v2 (h4.1 ▸ h4.2 ▸ hG).symm).elim
  · rfl

theorem outDart_yu1 :
    S.outDart S.yu1 =
      ⟨(S.u1', S.u2'), S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, S.u1'_ne_u2'⟩))⟩ := by
  dsimp only [outDart]
  rw [dite_eq_left_of_eq_true (eq_true ⟨S.yu1_fst, S.yu1_snd⟩)]

theorem outDart_yu2 :
    S.outDart S.yu2 =
      ⟨(S.u2', S.u1'),
        S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))⟩ := by
  dsimp only [outDart]
  rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ S.u1'_ne_u2' (Subtype.ext h1.1.symm)),
    dite_eq_left_of_eq_true (eq_true ⟨S.yu2_fst, S.yu2_snd⟩)]

theorem outDart_yv1 :
    S.outDart S.yv1 =
      ⟨(S.v1', S.v2'), S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))⟩ := by
  dsimp only [outDart]
  rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ S.d.adj.ne h1.2.symm),
    dite_eq_right_of_eq_false (eq_false fun h2 ↦ S.d.adj.ne h2.2.symm),
    dite_eq_left_of_eq_true (eq_true ⟨S.yv1_fst, S.yv1_snd⟩)]

theorem outDart_yv2 :
    S.outDart S.yv2 =
      ⟨(S.v2', S.v1'),
        S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨Sym2.eq_swap, S.v1'_ne_v2'.symm⟩))⟩ := by
  dsimp only [outDart]
  rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ S.d.adj.ne h1.2.symm),
    dite_eq_right_of_eq_false (eq_false fun h2 ↦ S.d.adj.ne h2.2.symm),
    dite_eq_right_of_eq_false (eq_false fun h3 ↦ S.v1'_ne_v2' (Subtype.ext h3.1.symm)),
    dite_eq_left_of_eq_true (eq_true ⟨S.yv2_fst, S.yv2_snd⟩)]

theorem outDart_of_snd_ne {y : S.SurvDart} (hu : y.1.snd ≠ S.d.fst) (hv : y.1.snd ≠ S.d.snd) :
    S.outDart y =
      ⟨(⟨y.1.fst, y.2⟩, ⟨y.1.snd, ⟨hu, hv⟩⟩), S.graph_adj_iff.mpr (Or.inl y.1.adj)⟩ := by
  dsimp only [outDart]
  split_ifs with h1 h2 h3 h4
  · exact (hu h1.2).elim
  · exact (hu h2.2).elim
  · exact (hv h3.2).elim
  · exact (hv h4.2).elim
  · rfl

theorem inDart_fst (x : S.graph.Dart) : (S.inDart x).1.fst = x.fst.1 := by
  dsimp only [inDart]
  split_ifs with h1 h2 h3 h4
  · rw [S.yu1_fst]; exact congrArg Subtype.val h1.1.symm
  · rw [S.yu2_fst]; exact congrArg Subtype.val h2.1.symm
  · rw [S.yv1_fst]; exact congrArg Subtype.val h3.1.symm
  · rw [S.yv2_fst]; exact congrArg Subtype.val h4.1.symm
  · rfl

theorem outDart_fst (y : S.SurvDart) : (S.outDart y).fst.1 = y.1.fst := by
  dsimp only [outDart]
  split_ifs with h1 h2 h3 h4
  · exact h1.1.symm
  · exact h2.1.symm
  · exact h3.1.symm
  · exact h4.1.symm
  · rfl

private lemma inDart_outDart (y : S.SurvDart) : S.inDart (S.outDart y) = y := by
  by_cases h1 : y.1.fst = S.u1'.1 ∧ y.1.snd = S.d.fst
  · have hy : y = S.yu1 := Subtype.ext (Dart.ext _ _ (Prod.ext h1.1 h1.2))
    rw [hy, S.outDart_yu1, S.inDart_u1_u2]
  · by_cases h2 : y.1.fst = S.u2'.1 ∧ y.1.snd = S.d.fst
    · have hy : y = S.yu2 := Subtype.ext (Dart.ext _ _ (Prod.ext h2.1 h2.2))
      rw [hy, S.outDart_yu2, S.inDart_u2_u1]
    · by_cases h3 : y.1.fst = S.v1'.1 ∧ y.1.snd = S.d.snd
      · have hy : y = S.yv1 := Subtype.ext (Dart.ext _ _ (Prod.ext h3.1 h3.2))
        rw [hy, S.outDart_yv1, S.inDart_v1_v2]
      · by_cases h4 : y.1.fst = S.v2'.1 ∧ y.1.snd = S.d.snd
        · have hy : y = S.yv2 := Subtype.ext (Dart.ext _ _ (Prod.ext h4.1 h4.2))
          rw [hy, S.outDart_yv2, S.inDart_v2_v1]
        · have hsnd_ne : y.1.snd ≠ S.d.fst ∧ y.1.snd ≠ S.d.snd := by
            rcases y with ⟨z, hz⟩
            dsimp only at h1 h2 h3 h4 ⊢
            refine ⟨fun hu0 ↦ ?_, fun hv0 ↦ ?_⟩
            · rcases S.adj_of_snd_eq_u0 hz.2 (hu0 ▸ z.adj) with hw1 | hw2
              · exact h1 ⟨hw1, hu0⟩
              · exact h2 ⟨hw2, hu0⟩
            · rcases S.adj_of_snd_eq_v0 hz.1 (hv0 ▸ z.adj) with hw1 | hw2
              · exact h3 ⟨hw1, hv0⟩
              · exact h4 ⟨hw2, hv0⟩
          rw [S.outDart_of_snd_ne hsnd_ne.1 hsnd_ne.2]
          exact Subtype.ext (S.inDart_of_adj y.1.adj)

private lemma outDart_inDart (x : S.graph.Dart) : S.outDart (S.inDart x) = x := by
  rcases S.graph_adj_iff.mp x.adj with hG | ⟨heq, -⟩ | ⟨heq, -⟩
  · apply Dart.ext
    have hin := S.inDart_of_adj hG
    have hfst : (S.inDart x).1.fst = x.fst.1 := congrArg (fun d ↦ d.fst) hin
    have hsnd : (S.inDart x).1.snd = x.snd.1 := congrArg (fun d ↦ d.snd) hin
    have hu : (S.inDart x).1.snd ≠ S.d.fst := hsnd ▸ x.snd.2.1
    have hv : (S.inDart x).1.snd ≠ S.d.snd := hsnd ▸ x.snd.2.2
    rw [S.outDart_of_snd_ne hu hv]
    exact Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd)
  · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x = S.outDart S.yu1 := by
        apply Dart.ext; rw [S.outDart_yu1]; exact Prod.ext h1 h2
      rw [hx, S.inDart_outDart]
    · have hx : x = S.outDart S.yu2 := by
        apply Dart.ext; rw [S.outDart_yu2]; exact Prod.ext h1 h2
      rw [hx, S.inDart_outDart]
  · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x = S.outDart S.yv1 := by
        apply Dart.ext; rw [S.outDart_yv1]; exact Prod.ext h1 h2
      rw [hx, S.inDart_outDart]
    · have hx : x = S.outDart S.yv2 := by
        apply Dart.ext; rw [S.outDart_yv2]; exact Prod.ext h1 h2
      rw [hx, S.inDart_outDart]

/-- Bijection `S.graph.Dart ≃ S.SurvDart` preserving dart tails. -/
def dartEquiv : S.graph.Dart ≃ S.SurvDart where
  toFun := S.inDart
  invFun := S.outDart
  left_inv := S.outDart_inDart
  right_inv := S.inDart_outDart

@[simp]
theorem dartEquiv_apply (x : S.graph.Dart) : S.dartEquiv x = S.inDart x := by rfl

@[simp]
theorem dartEquiv_symm_apply (y : S.SurvDart) : S.dartEquiv.symm y = S.outDart y := by rfl

/-! ### 3. Connectivity (`conlem`) and Cubicity of `S.graph` -/

private def proj (w : S.𝒢.verts) : S.VertSet :=
  if h1 : w = S.d.fst then S.u1'
  else if h2 : w = S.d.snd then S.v1'
  else ⟨w, ⟨h1, h2⟩⟩

private lemma proj_val (w : S.VertSet) : S.proj w.1 = w := by
  dsimp only [proj]
  rw [dite_eq_right_of_eq_false (eq_false w.2.1),
    dite_eq_right_of_eq_false (eq_false w.2.2)]

private lemma proj_fst : S.proj S.d.fst = S.u1' := by
  dsimp only [proj]; rw [dite_eq_left_of_eq_true (eq_true rfl)]

private lemma proj_snd : S.proj S.d.snd = S.v1' := by
  dsimp only [proj]
  rw [dite_eq_right_of_eq_false (eq_false S.d.adj.ne.symm),
    dite_eq_left_of_eq_true (eq_true rfl)]

private lemma graph_reachable_proj_of_deleteEdges_adj {a b : S.𝒢.verts}
    (hab : (S.𝒢.G.deleteEdges {s(S.d.fst, S.d.snd)}).Adj a b) :
    S.graph.Reachable (S.proj a) (S.proj b) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
  rcases hab with ⟨hadj, hne_e⟩
  have helper_u : ∀ (p : S.𝒢.verts), p ≠ S.d.snd → S.𝒢.G.Adj p S.d.fst →
      S.graph.Reachable (S.proj p) S.u1' := fun p hp hadj_p ↦ by
    rcases S.adj_of_snd_eq_u0 hp hadj_p with rfl | rfl
    · rw [S.proj_val S.u1']
    · rw [S.proj_val S.u2']
      exact (S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))).reachable
  have helper_v : ∀ (p : S.𝒢.verts), p ≠ S.d.fst → S.𝒢.G.Adj p S.d.snd →
      S.graph.Reachable (S.proj p) S.v1' := fun p hp hadj_p ↦ by
    rcases S.adj_of_snd_eq_v0 hp hadj_p with rfl | rfl
    · rw [S.proj_val S.v1']
    · rw [S.proj_val S.v2']
      exact (S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨Sym2.eq_swap, S.v1'_ne_v2'.symm⟩))).reachable
  by_cases ha1 : a = S.d.fst
  · have hb2 : b ≠ S.d.snd := fun hb ↦ hne_e (by rw [ha1, hb])
    rw [ha1, S.proj_fst]
    exact (helper_u b hb2 (ha1 ▸ hadj.symm)).symm
  · by_cases ha2 : a = S.d.snd
    · have hb1 : b ≠ S.d.fst := fun hb ↦ hne_e (by rw [ha2, hb, Sym2.eq_swap])
      rw [ha2, S.proj_snd]
      exact (helper_v b hb1 (ha2 ▸ hadj.symm)).symm
    · by_cases hb1 : b = S.d.fst
      · rw [hb1, S.proj_fst]
        exact helper_u a ha2 (hb1 ▸ hadj)
      · by_cases hb2 : b = S.d.snd
        · rw [hb2, S.proj_snd]
          exact helper_v a ha1 (hb2 ▸ hadj)
        · rw [S.proj_val ⟨a, ⟨ha1, ha2⟩⟩, S.proj_val ⟨b, ⟨hb1, hb2⟩⟩]
          exact (S.graph_adj_iff.mpr (Or.inl hadj)).reachable

/-- **Lemma 3 (`conlem`, `manuscript.tex:705-714`)**: after rupturing `e = {u₀, v₀}` and smoothing
`u₀` and `v₀`, the graph `S.graph` remains connected. -/
theorem graph_connected : S.graph.Connected := by
  have hH := connected_deleteEdges_of_not_sameFace S.𝒢.connected S.𝒢.M
    (rupturable_not_sameFace S.rupturable)
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨S.u1'⟩ }
  obtain ⟨w⟩ := hH.preconnected a.1 b.1
  have hwalk : ∀ {x y : S.𝒢.verts} (_ : (S.𝒢.G.deleteEdges {s(S.d.fst, S.d.snd)}).Walk x y),
      S.graph.Reachable (S.proj x) (S.proj y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (S.graph_reachable_proj_of_deleteEdges_adj hadj).trans ih
  simpa only [S.proj_val] using hwalk w

/-- `S.graph` is trivalent (`IsCubic`). -/
theorem graph_isCubic : S.graph.IsCubic := by
  classical
  rw [SimpleGraph.isCubic_iff_encard]
  intro a
  have hreg := SimpleGraph.isCubic_iff_encard.mp S.𝒢.cubic a.1
  let e1 : S.graph.neighborSet a ≃ {x : S.graph.Dart // x.fst = a} :=
    (S.graph.dartFstEquivNeighborSet a).symm
  let e2 : {x : S.graph.Dart // x.fst = a} ≃ {y : S.SurvDart // y.1.fst = a.1} :=
    Equiv.subtypeEquiv S.dartEquiv fun x ↦ by
      rw [S.dartEquiv_apply, S.inDart_fst, Subtype.ext_iff]
  let e3 : {y : S.SurvDart // y.1.fst = a.1} ≃ {z : S.𝒢.G.Dart // z.fst = a.1} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, hz ▸ a.2⟩, hz⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e4 : {z : S.𝒢.G.Dart // z.fst = a.1} ≃ S.𝒢.G.neighborSet a.1 :=
    S.𝒢.G.dartFstEquivNeighborSet a.1
  let e : S.graph.neighborSet a ≃ S.𝒢.G.neighborSet a.1 := ((e1.trans e2).trans e3).trans e4
  have _ : Finite (S.𝒢.G.neighborSet a.1) := Subtype.finite
  have _ : Fintype (S.𝒢.G.neighborSet a.1) := Fintype.ofFinite _
  have _ : Fintype (S.graph.neighborSet a) := Fintype.ofEquiv _ e.symm
  rw [Set.encard_congr e, hreg]

/-! ### 4. Rotation System, 6-Swap + 1-Merge Factorization, and `PlanarMap` -/

private def survRotFun (y : S.SurvDart) : S.SurvDart :=
  ⟨S.𝒢.M.rot y.1, by rw [S.𝒢.M.rot_fst]; exact y.2⟩

private def survRotInvFun (y : S.SurvDart) : S.SurvDart :=
  ⟨S.𝒢.M.rot⁻¹ y.1, by rw [rot_inv_fst S.𝒢.M]; exact y.2⟩

/-- Surviving vertex-rotation permutation on `S.SurvDart`. -/
def survRot : Equiv.Perm S.SurvDart where
  toFun := S.survRotFun
  invFun := S.survRotInvFun
  left_inv y := Subtype.ext (S.𝒢.M.rot.symm_apply_apply y.1)
  right_inv y := Subtype.ext (S.𝒢.M.rot.apply_symm_apply y.1)

/-- Post-rupture vertex-rotation permutation `rot` on `S.graph.Dart`. -/
def rotPerm : Equiv.Perm S.graph.Dart :=
  S.dartEquiv.symm.permCongr S.survRot

theorem rotPerm_def : S.rotPerm = S.dartEquiv.symm.permCongr S.survRot := by rfl

theorem rotPerm_fst (x : S.graph.Dart) : (S.rotPerm x).fst = x.fst := by
  apply Subtype.ext
  rw [rotPerm, Equiv.permCongr_apply, S.dartEquiv_symm_apply, S.outDart_fst]
  change (S.𝒢.M.rot (S.inDart x).1).fst = x.fst.1
  rw [S.𝒢.M.rot_fst, S.inDart_fst]

private lemma survRot_zpow_val (k : ℤ) (y : S.SurvDart) :
    ((S.survRot ^ k) y).1 = (S.𝒢.M.rot ^ k) y.1 := by
  induction k using Int.induction_on generalizing y with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one, Equiv.Perm.mul_apply]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one, Equiv.Perm.mul_apply]
    rfl

theorem rotPerm_sameCycle (x₁ x₂ : S.graph.Dart) (h : x₁.fst = x₂.fst) :
    S.rotPerm.SameCycle x₁ x₂ := by
  have hfst : (S.inDart x₁).1.fst = (S.inDart x₂).1.fst := by
    rw [S.inDart_fst, S.inDart_fst, h]
  obtain ⟨k, hk⟩ := S.𝒢.M.sameCycle_of_fst_eq (S.inDart x₁).1 (S.inDart x₂).1 hfst
  refine ⟨k, ?_⟩
  have hz : S.rotPerm ^ k = S.dartEquiv.symm.permCongr (S.survRot ^ k) :=
    (map_zpow S.dartEquiv.symm.permCongrHom S.survRot k).symm
  rw [hz, Equiv.permCongr_apply, Equiv.symm_symm, S.dartEquiv_apply]
  apply S.dartEquiv.injective
  rw [S.dartEquiv.apply_symm_apply, S.dartEquiv_apply]
  exact Subtype.ext ((S.survRot_zpow_val k (S.dartEquiv x₁)).trans hk)

/-- The six non-surviving darts of `S.𝒢.G` incident to `{u₀, v₀}`. -/
private def duv : S.𝒢.G.Dart := S.d
private def du2 : S.𝒢.G.Dart := S.𝒢.M.rot S.d
private def du1 : S.𝒢.G.Dart := S.𝒢.M.rot⁻¹ S.d
private def dvu : S.𝒢.G.Dart := S.d.symm
private def dv1 : S.𝒢.G.Dart := S.𝒢.M.rot S.d.symm
private def dv2 : S.𝒢.G.Dart := S.𝒢.M.rot⁻¹ S.d.symm

private def tenDarts : Fin 10 → S.𝒢.G.Dart
  | 0 => S.duv | 1 => S.du2 | 2 => S.du1
  | 3 => S.dvu | 4 => S.dv1 | 5 => S.dv2
  | 6 => S.yu1.1 | 7 => S.yu2.1 | 8 => S.yv1.1 | 9 => S.yv2.1

private lemma tenDarts_0 : S.tenDarts 0 = S.duv := rfl
private lemma tenDarts_1 : S.tenDarts 1 = S.du2 := rfl
private lemma tenDarts_2 : S.tenDarts 2 = S.du1 := rfl
private lemma tenDarts_3 : S.tenDarts 3 = S.dvu := rfl
private lemma tenDarts_4 : S.tenDarts 4 = S.dv1 := rfl
private lemma tenDarts_5 : S.tenDarts 5 = S.dv2 := rfl
private lemma tenDarts_6 : S.tenDarts 6 = S.yu1.1 := rfl
private lemma tenDarts_7 : S.tenDarts 7 = S.yu2.1 := rfl
private lemma tenDarts_8 : S.tenDarts 8 = S.yv1.1 := rfl
private lemma tenDarts_9 : S.tenDarts 9 = S.yv2.1 := rfl

private def tenBucket : ℕ → Fin 4
  | 0 | 1 | 2 => 0
  | 3 | 4 | 5 => 1
  | 6 | 7 => 2
  | _ => 3

private noncomputable def dartBucket (z : S.𝒢.G.Dart) : Fin 4 :=
  have _ := Classical.propDecidable
  if z.fst = S.d.fst then 0
  else if z.fst = S.d.snd then 1
  else if z.snd = S.d.fst then 2
  else 3

private lemma dartBucket_tenDarts (k : Fin 10) : S.dartBucket (S.tenDarts k) = tenBucket k.1 := by
  have hne_uv : S.d.fst ≠ S.d.snd := S.d.adj.ne
  have hdu1 : S.du1.fst = S.d.fst := rot_inv_fst S.𝒢.M S.d
  have hdv2 : S.dv2.fst = S.d.snd := rot_inv_fst S.𝒢.M S.d.symm
  rcases k with ⟨k, hk⟩
  interval_cases k
  · change S.dartBucket S.duv = 0; dsimp only [dartBucket]; simp [duv]
  · change S.dartBucket S.du2 = 0; dsimp only [dartBucket]; simp [du2, S.𝒢.M.rot_fst]
  · change S.dartBucket S.du1 = 0; dsimp only [dartBucket]; simp [hdu1]
  · change S.dartBucket S.dvu = 1; dsimp only [dartBucket]; simp [dvu, hne_uv.symm]
  · change S.dartBucket S.dv1 = 1; dsimp only [dartBucket]; simp [dv1, S.𝒢.M.rot_fst, hne_uv.symm]
  · change S.dartBucket S.dv2 = 1; dsimp only [dartBucket]; simp [hdv2, hne_uv.symm]
  · change S.dartBucket S.yu1.1 = 2
    dsimp only [dartBucket]; simp [S.yu1.2.1, S.yu1.2.2, S.yu1_snd]
  · change S.dartBucket S.yu2.1 = 2
    dsimp only [dartBucket]; simp [S.yu2.2.1, S.yu2.2.2, S.yu2_snd]
  · change S.dartBucket S.yv1.1 = 3
    dsimp only [dartBucket]; simp [S.yv1.2.1, S.yv1.2.2, S.yv1_snd, hne_uv.symm]
  · change S.dartBucket S.yv2.1 = 3
    dsimp only [dartBucket]; simp [S.yv2.2.1, S.yv2.2.2, S.yv2_snd, hne_uv.symm]

private lemma tenDarts_inj : Function.Injective S.tenDarts := by
  have hdu02 : S.duv ≠ S.du2 := (rot_ne_self_of_cubic S.𝒢.cubic S.𝒢.M S.d).symm
  have hdu01 : S.duv ≠ S.du1 := fun h ↦
    rot_ne_self_of_cubic S.𝒢.cubic S.𝒢.M S.d
      (by simpa [duv, du1] using congrArg S.𝒢.M.rot h)
  have hdu21 : S.du2 ≠ S.du1 := fun h ↦ by
    have hsq : S.𝒢.M.rot (S.𝒢.M.rot S.d) = S.d := by
      simpa [du2, du1] using congrArg S.𝒢.M.rot h
    have hrot2 : S.𝒢.M.rot (S.𝒢.M.rot S.d) = S.𝒢.M.rot⁻¹ S.d :=
      rot_sq_eq_inv_of_cubic S.𝒢.cubic S.𝒢.M S.d
    rw [hsq] at hrot2
    exact rot_ne_self_of_cubic S.𝒢.cubic S.𝒢.M S.d
      (by simpa using congrArg S.𝒢.M.rot hrot2)
  have hdv01 : S.dvu ≠ S.dv1 := (rot_ne_self_of_cubic S.𝒢.cubic S.𝒢.M S.d.symm).symm
  have hdv02 : S.dvu ≠ S.dv2 := fun h ↦
    rot_ne_self_of_cubic S.𝒢.cubic S.𝒢.M S.d.symm
      (by simpa [dvu, dv2] using congrArg S.𝒢.M.rot h)
  have hdv12 : S.dv1 ≠ S.dv2 := fun h ↦ by
    have hsq : S.𝒢.M.rot (S.𝒢.M.rot S.d.symm) = S.d.symm := by
      simpa [dv1, dv2] using congrArg S.𝒢.M.rot h
    have hrot2 : S.𝒢.M.rot (S.𝒢.M.rot S.d.symm) = S.𝒢.M.rot⁻¹ S.d.symm :=
      rot_sq_eq_inv_of_cubic S.𝒢.cubic S.𝒢.M S.d.symm
    rw [hsq] at hrot2
    exact rot_ne_self_of_cubic S.𝒢.cubic S.𝒢.M S.d.symm
      (by simpa using congrArg S.𝒢.M.rot hrot2)
  have hy_u : S.yu1.1 ≠ S.yu2.1 := fun h ↦
    S.u1'_ne_u2' (Subtype.ext (by
      simpa only [S.yu1_fst, S.yu2_fst] using congrArg (fun d : S.𝒢.G.Dart ↦ d.fst) h))
  have hy_v : S.yv1.1 ≠ S.yv2.1 := fun h ↦
    S.v1'_ne_v2' (Subtype.ext (by
      simpa only [S.yv1_fst, S.yv2_fst] using congrArg (fun d : S.𝒢.G.Dart ↦ d.fst) h))
  intro i j h
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  have hb : tenBucket i = tenBucket j := by
    have h1 := S.dartBucket_tenDarts ⟨i, hi⟩
    have h2 := S.dartBucket_tenDarts ⟨j, hj⟩
    rw [h] at h1
    exact h1.symm.trans h2
  interval_cases i <;> interval_cases j <;> simp only [Fin.mk.injEq]
  all_goals first
    | exact absurd hb (by decide)
    | exact absurd h hdu02
    | exact absurd h.symm hdu02
    | exact absurd h hdu01
    | exact absurd h.symm hdu01
    | exact absurd h hdu21
    | exact absurd h.symm hdu21
    | exact absurd h hdv01
    | exact absurd h.symm hdv01
    | exact absurd h hdv02
    | exact absurd h.symm hdv02
    | exact absurd h hdv12
    | exact absurd h.symm hdv12
    | exact absurd h hy_u
    | exact absurd h.symm hy_u
    | exact absurd h hy_v
    | exact absurd h.symm hy_v

private lemma tenDarts_ne {i j : Fin 10} (hij : i ≠ j) : S.tenDarts i ≠ S.tenDarts j :=
  S.tenDarts_inj.ne hij

private def nonSurvFun : Fin 6 → S.𝒢.G.Dart := fun k ↦ S.tenDarts ⟨k.1, by omega⟩

private lemma nonSurvFun_inj : Function.Injective S.nonSurvFun := fun _ _ h ↦
  Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) (S.tenDarts_inj h))

private lemma nonSurvFun_mem (z : S.𝒢.G.Dart) (hz : z.fst = S.d.fst ∨ z.fst = S.d.snd) :
    ∃ k : Fin 6, S.nonSurvFun k = z := by
  rcases hz with h | h
  · rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M h with h1 | h1 | h1
    · exact ⟨0, h1.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h1.symm⟩
  · rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M (d := S.d.symm) h with h1 | h1 | h1
    · exact ⟨3, h1.symm⟩
    · exact ⟨4, h1.symm⟩
    · exact ⟨5, h1.symm⟩

private lemma nonSurvFun_fst (k : Fin 6) :
    (S.nonSurvFun k).fst = S.d.fst ∨ (S.nonSurvFun k).fst = S.d.snd := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (S.𝒢.M.rot_fst S.d)
  · exact Or.inl (rot_inv_fst S.𝒢.M S.d)
  · exact Or.inr rfl
  · exact Or.inr (S.𝒢.M.rot_fst S.d.symm)
  · exact Or.inr (rot_inv_fst S.𝒢.M S.d.symm)

private noncomputable def dartSumEquiv : S.graph.Dart ⊕ Fin 6 ≃ S.𝒢.G.Dart :=
  let _ := Classical.decEq S.𝒢.G.Dart
  { toFun := Sum.elim (fun x ↦ (S.inDart x).1) S.nonSurvFun
    invFun := fun z ↦
      if hz : z.fst ≠ S.d.fst ∧ z.fst ≠ S.d.snd then Sum.inl (S.outDart ⟨z, hz⟩)
      else Sum.inr (Classical.choose (S.nonSurvFun_mem z (by tauto)))
    left_inv := fun s ↦ by
      cases s with
      | inl x =>
        rw [Sum.elim_inl]
        have hx := (S.inDart x).2
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hx)]
        exact congrArg Sum.inl (S.outDart_inDart x)
      | inr k =>
        rw [Sum.elim_inr]
        have hnot : ¬ ((S.nonSurvFun k).fst ≠ S.d.fst ∧ (S.nonSurvFun k).fst ≠ S.d.snd) := by
          rcases S.nonSurvFun_fst k with h | h <;> simp [h]
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        exact congrArg Sum.inr (S.nonSurvFun_inj (Classical.choose_spec
          (S.nonSurvFun_mem (S.nonSurvFun k) (S.nonSurvFun_fst k))))
    right_inv := fun z ↦ by
      dsimp only
      split_ifs with hz
      · exact congrArg Subtype.val (S.inDart_outDart ⟨z, hz⟩)
      · exact Classical.choose_spec (S.nonSurvFun_mem z (by tauto)) }

private lemma dartSumEquiv_symm_inDart (x : S.graph.Dart) :
    S.dartSumEquiv.symm (S.inDart x).1 = Sum.inl x :=
  S.dartSumEquiv.symm_apply_eq.mpr rfl

private noncomputable def dswap (i j : Fin 10) : Equiv.Perm S.𝒢.G.Dart :=
  let _ := Classical.decEq S.𝒢.G.Dart
  Equiv.swap (S.tenDarts i) (S.tenDarts j)

private lemma dswap_left (i j : Fin 10) : S.dswap i j (S.tenDarts i) = S.tenDarts j := by
  let _ := Classical.decEq S.𝒢.G.Dart; exact Equiv.swap_apply_left _ _

private lemma dswap_right (i j : Fin 10) : S.dswap i j (S.tenDarts j) = S.tenDarts i := by
  let _ := Classical.decEq S.𝒢.G.Dart; exact Equiv.swap_apply_right _ _

private lemma dswap_ne {i j k : Fin 10} (h1 : k ≠ i) (h2 : k ≠ j) :
    S.dswap i j (S.tenDarts k) = S.tenDarts k := by
  let _ := Classical.decEq S.𝒢.G.Dart
  exact Equiv.swap_apply_of_ne_of_ne (S.tenDarts_ne h1) (S.tenDarts_ne h2)

private lemma dswap_of_ne {i j : Fin 10} {z : S.𝒢.G.Dart}
    (h1 : z ≠ S.tenDarts i) (h2 : z ≠ S.tenDarts j) : S.dswap i j z = z := by
  let _ := Classical.decEq S.𝒢.G.Dart; exact Equiv.swap_apply_of_ne_of_ne h1 h2

private noncomputable def fp1 : Equiv.Perm S.𝒢.G.Dart := S.𝒢.M.facePerm * S.dswap 7 2
private noncomputable def fp2 : Equiv.Perm S.𝒢.G.Dart := S.fp1 * S.dswap 8 5
private noncomputable def fp3 : Equiv.Perm S.𝒢.G.Dart := S.fp2 * S.dswap 6 0
private noncomputable def fp4 : Equiv.Perm S.𝒢.G.Dart := S.fp3 * S.dswap 6 4
private noncomputable def fp5 : Equiv.Perm S.𝒢.G.Dart := S.fp4 * S.dswap 9 3
private noncomputable def fp6 : Equiv.Perm S.𝒢.G.Dart := S.fp5 * S.dswap 9 1
private noncomputable def fp7 : Equiv.Perm S.𝒢.G.Dart := S.fp6 * S.dswap 6 9

private lemma facePerm_ten_6 : S.𝒢.M.facePerm (S.tenDarts 6) = S.tenDarts 0 := by
  rw [tenDarts_6, tenDarts_0, PlanarMap.facePerm_apply]
  have hs : S.yu1.1.symm = S.du1 := by
    apply Dart.ext; refine Prod.ext ?_ ?_
    · change S.yu1.1.snd = S.du1.fst; rw [S.yu1_snd, du1, rot_inv_fst S.𝒢.M]
    · change S.yu1.1.fst = S.du1.snd; rw [S.yu1_fst, S.u1'_val, u1OfDart_def]; rfl
  rw [hs, du1, rot_apply_inv]; rfl

private lemma facePerm_ten_7 : S.𝒢.M.facePerm (S.tenDarts 7) = S.tenDarts 2 := by
  rw [tenDarts_7, tenDarts_2, PlanarMap.facePerm_apply]
  have hs : S.yu2.1.symm = S.du2 := by
    apply Dart.ext; refine Prod.ext ?_ ?_
    · change S.yu2.1.snd = S.du2.fst; rw [S.yu2_snd, du2, S.𝒢.M.rot_fst]
    · change S.yu2.1.fst = S.du2.snd; rw [S.yu2_fst, S.u2'_val, u2OfDart_def]; rfl
  rw [hs, du2, rot_sq_eq_inv_of_cubic S.𝒢.cubic S.𝒢.M S.d]; rfl

private lemma facePerm_ten_8 : S.𝒢.M.facePerm (S.tenDarts 8) = S.tenDarts 5 := by
  rw [tenDarts_8, tenDarts_5, PlanarMap.facePerm_apply]
  have hs : S.yv1.1.symm = S.dv1 := by
    apply Dart.ext; refine Prod.ext ?_ ?_
    · change S.yv1.1.snd = S.dv1.fst; rw [S.yv1_snd, dv1, S.𝒢.M.rot_fst]; rfl
    · change S.yv1.1.fst = S.dv1.snd; rw [S.yv1_fst, S.v1'_val, v1OfDart_def]; rfl
  rw [hs, dv1, rot_sq_eq_inv_of_cubic S.𝒢.cubic S.𝒢.M S.d.symm]; rfl

private lemma facePerm_ten_9 : S.𝒢.M.facePerm (S.tenDarts 9) = S.tenDarts 3 := by
  rw [tenDarts_9, tenDarts_3, PlanarMap.facePerm_apply]
  have hs : S.yv2.1.symm = S.dv2 := by
    apply Dart.ext; refine Prod.ext ?_ ?_
    · change S.yv2.1.snd = S.dv2.fst; rw [S.yv2_snd, dv2, rot_inv_fst S.𝒢.M]; rfl
    · change S.yv2.1.fst = S.dv2.snd; rw [S.yv2_fst, S.v2'_val, v2OfDart_def]; rfl
  rw [hs, dv2, rot_apply_inv]; rfl

private lemma facePerm_ten_0 : S.𝒢.M.facePerm (S.tenDarts 0) = S.tenDarts 4 := rfl

private lemma facePerm_ten_3 : S.𝒢.M.facePerm (S.tenDarts 3) = S.tenDarts 1 := by
  rw [tenDarts_3, tenDarts_1, PlanarMap.facePerm_apply, dvu, Dart.symm_symm]; rfl

private lemma du2_symm_eq_yu2 : S.du2.symm = S.yu2.1 := by
  apply Dart.ext; refine Prod.ext ?_ ?_
  · change S.du2.snd = S.yu2.1.fst; rw [S.yu2_fst, S.u2'_val, u2OfDart_def]; rfl
  · change S.du2.fst = S.yu2.1.snd; rw [S.yu2_snd, du2, S.𝒢.M.rot_fst]

private lemma du1_symm_eq_yu1 : S.du1.symm = S.yu1.1 := by
  apply Dart.ext; refine Prod.ext ?_ ?_
  · change S.du1.snd = S.yu1.1.fst; rw [S.yu1_fst, S.u1'_val, u1OfDart_def]; rfl
  · change S.du1.fst = S.yu1.1.snd; rw [S.yu1_snd, du1, rot_inv_fst S.𝒢.M]

private lemma dv2_symm_eq_yv2 : S.dv2.symm = S.yv2.1 := by
  apply Dart.ext; refine Prod.ext ?_ ?_
  · change S.dv2.snd = S.yv2.1.fst; rw [S.yv2_fst, S.v2'_val, v2OfDart_def]; rfl
  · change S.dv2.fst = S.yv2.1.snd; rw [S.yv2_snd, dv2, rot_inv_fst S.𝒢.M]; rfl

private lemma dv1_symm_eq_yv1 : S.dv1.symm = S.yv1.1 := by
  apply Dart.ext; refine Prod.ext ?_ ?_
  · change S.dv1.snd = S.yv1.1.fst; rw [S.yv1_fst, S.v1'_val, v1OfDart_def]; rfl
  · change S.dv1.fst = S.yv1.1.snd; rw [S.yv1_snd, dv1, S.𝒢.M.rot_fst]; rfl

private lemma facePerm_ten_1 : S.𝒢.M.facePerm (S.tenDarts 1) = S.𝒢.M.rot S.yu2.1 := by
  rw [tenDarts_1, PlanarMap.facePerm_apply, S.du2_symm_eq_yu2]

private lemma facePerm_ten_2 : S.𝒢.M.facePerm (S.tenDarts 2) = S.𝒢.M.rot S.yu1.1 := by
  rw [tenDarts_2, PlanarMap.facePerm_apply, S.du1_symm_eq_yu1]

private lemma facePerm_ten_4 : S.𝒢.M.facePerm (S.tenDarts 4) = S.𝒢.M.rot S.yv1.1 := by
  rw [tenDarts_4, PlanarMap.facePerm_apply, S.dv1_symm_eq_yv1]

private lemma facePerm_ten_5 : S.𝒢.M.facePerm (S.tenDarts 5) = S.𝒢.M.rot S.yv2.1 := by
  rw [tenDarts_5, PlanarMap.facePerm_apply, S.dv2_symm_eq_yv2]

private lemma sameCycle_of_mul_swap {α : Type*} [DecidableEq α] {τ : Equiv.Perm α} {a b : α}
    (hab : τ.SameCycle a b) {x y : α} (hxy : (τ * Equiv.swap a b).SameCycle x y) :
    τ.SameCycle x y := by
  refine hxy.of_forall_sameCycle_apply fun z ↦ ?_
  rw [Equiv.Perm.mul_apply]
  by_cases hza : z = a
  · subst hza; rw [Equiv.swap_apply_left]; exact hab.trans ⟨1, by simp⟩
  · by_cases hzb : z = b
    · subst hzb; rw [Equiv.swap_apply_right]; exact hab.symm.trans ⟨1, by simp⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]; exact ⟨1, by simp⟩

private lemma fp1_ten8 : S.fp1 (S.tenDarts 8) = S.tenDarts 5 := by
  rw [fp1, Equiv.Perm.mul_apply, S.dswap_ne (by decide) (by decide), S.facePerm_ten_8]

private lemma fp2_ten6 : S.fp2 (S.tenDarts 6) = S.tenDarts 0 := by
  rw [fp2, fp1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide), S.facePerm_ten_6]

private lemma fp3_ten6 : S.fp3 (S.tenDarts 6) = S.tenDarts 4 := by
  rw [fp3, fp2, fp1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    S.dswap_left, S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.facePerm_ten_0]

private lemma fp4_ten9 : S.fp4 (S.tenDarts 9) = S.tenDarts 3 := by
  rw [fp4, fp3, fp2, fp1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide), S.facePerm_ten_9]

private lemma fp5_ten9 : S.fp5 (S.tenDarts 9) = S.tenDarts 1 := by
  rw [fp5, fp4, fp3, fp2, fp1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, S.dswap_left, S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.facePerm_ten_3]

private lemma orbitCount_fp6 :
    TauCeti.orbitCount S.fp6 = TauCeti.orbitCount S.𝒢.M.facePerm + 6 ∧
    (∀ x y : S.𝒢.G.Dart, S.fp6.SameCycle x y → S.𝒢.M.facePerm.SameCycle x y) := by
  let _ := Classical.decEq S.𝒢.G.Dart
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have hsc0 : S.𝒢.M.facePerm.SameCycle (S.tenDarts 7) (S.tenDarts 2) :=
    ⟨1, by rw [zpow_one, S.facePerm_ten_7]⟩
  have h1 : TauCeti.orbitCount S.fp1 = TauCeti.orbitCount S.𝒢.M.facePerm + 1 :=
    TauCeti.orbitCount_mul_swap_of_sameCycle (S.tenDarts_ne (by decide : (7 : Fin 10) ≠ 2)) hsc0
  have hsc1 : S.fp1.SameCycle (S.tenDarts 8) (S.tenDarts 5) :=
    ⟨1, by rw [zpow_one, S.fp1_ten8]⟩
  have h2 : TauCeti.orbitCount S.fp2 = TauCeti.orbitCount S.fp1 + 1 :=
    TauCeti.orbitCount_mul_swap_of_sameCycle (S.tenDarts_ne (by decide : (8 : Fin 10) ≠ 5)) hsc1
  have hsc2 : S.fp2.SameCycle (S.tenDarts 6) (S.tenDarts 0) :=
    ⟨1, by rw [zpow_one, S.fp2_ten6]⟩
  have h3 : TauCeti.orbitCount S.fp3 = TauCeti.orbitCount S.fp2 + 1 :=
    TauCeti.orbitCount_mul_swap_of_sameCycle (S.tenDarts_ne (by decide : (6 : Fin 10) ≠ 0)) hsc2
  have hsc3 : S.fp3.SameCycle (S.tenDarts 6) (S.tenDarts 4) :=
    ⟨1, by rw [zpow_one, S.fp3_ten6]⟩
  have h4 : TauCeti.orbitCount S.fp4 = TauCeti.orbitCount S.fp3 + 1 :=
    TauCeti.orbitCount_mul_swap_of_sameCycle (S.tenDarts_ne (by decide : (6 : Fin 10) ≠ 4)) hsc3
  have hsc4 : S.fp4.SameCycle (S.tenDarts 9) (S.tenDarts 3) :=
    ⟨1, by rw [zpow_one, S.fp4_ten9]⟩
  have h5 : TauCeti.orbitCount S.fp5 = TauCeti.orbitCount S.fp4 + 1 :=
    TauCeti.orbitCount_mul_swap_of_sameCycle (S.tenDarts_ne (by decide : (9 : Fin 10) ≠ 3)) hsc4
  have hsc5 : S.fp5.SameCycle (S.tenDarts 9) (S.tenDarts 1) :=
    ⟨1, by rw [zpow_one, S.fp5_ten9]⟩
  have h6 : TauCeti.orbitCount S.fp6 = TauCeti.orbitCount S.fp5 + 1 :=
    TauCeti.orbitCount_mul_swap_of_sameCycle (S.tenDarts_ne (by decide : (9 : Fin 10) ≠ 1)) hsc5
  refine ⟨by omega, fun x y hxy ↦ ?_⟩
  exact sameCycle_of_mul_swap hsc0 (sameCycle_of_mul_swap hsc1 (sameCycle_of_mul_swap hsc2
    (sameCycle_of_mul_swap hsc3 (sameCycle_of_mul_swap hsc4
      (sameCycle_of_mul_swap hsc5 hxy)))))

private lemma orbitCount_fp7 :
    TauCeti.orbitCount S.fp7 + 1 = TauCeti.orbitCount S.𝒢.M.facePerm + 6 := by
  let _ := Classical.decEq S.𝒢.G.Dart
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  obtain ⟨hcnt, hsub⟩ := S.orbitCount_fp6
  have hnot : ¬ S.fp6.SameCycle (S.tenDarts 6) (S.tenDarts 9) := fun h ↦ by
    have h0 := hsub _ _ h
    have h1 : S.𝒢.M.facePerm.SameCycle S.d (S.tenDarts 6) :=
      Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, S.facePerm_ten_6, tenDarts_0, duv]⟩
    have h2 : S.𝒢.M.facePerm.SameCycle (S.tenDarts 9) S.d.symm :=
      ⟨1, by rw [zpow_one, S.facePerm_ten_9, tenDarts_3, dvu]⟩
    exact rupturable_not_sameFace S.rupturable ((h1.trans h0).trans h2)
  have hm : TauCeti.orbitCount S.fp7 + 1 = TauCeti.orbitCount S.fp6 :=
    TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hnot
  omega

private lemma fp7_fixes_nonSurv (k : Fin 6) :
    S.fp7 (S.nonSurvFun k) = S.nonSurvFun k := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · change S.fp7 (S.tenDarts 0) = S.tenDarts 0
    dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
    simp only [Equiv.Perm.mul_apply]
    rw [S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_right, S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.facePerm_ten_6]
  · change S.fp7 (S.tenDarts 1) = S.tenDarts 1
    dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
    simp only [Equiv.Perm.mul_apply]
    rw [S.dswap_ne (by decide) (by decide), S.dswap_right, S.dswap_left,
      S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.facePerm_ten_3]
  · change S.fp7 (S.tenDarts 2) = S.tenDarts 2
    dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
    simp only [Equiv.Perm.mul_apply]
    rw [S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_right, S.facePerm_ten_7]
  · change S.fp7 (S.tenDarts 3) = S.tenDarts 3
    dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
    simp only [Equiv.Perm.mul_apply]
    rw [S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_right, S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.facePerm_ten_9]
  · change S.fp7 (S.tenDarts 4) = S.tenDarts 4
    dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
    simp only [Equiv.Perm.mul_apply]
    rw [S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_ne (by decide) (by decide), S.dswap_right, S.dswap_left,
      S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.facePerm_ten_0]
  · change S.fp7 (S.tenDarts 5) = S.tenDarts 5
    dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
    simp only [Equiv.Perm.mul_apply]
    rw [S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
      S.dswap_ne (by decide) (by decide), S.dswap_right,
      S.dswap_ne (by decide) (by decide), S.facePerm_ten_8]

private lemma fp7_yu1 : S.fp7 S.yu1.1 = S.𝒢.M.rot S.yu2.1 := by
  rw [← tenDarts_6]; dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
  simp only [Equiv.Perm.mul_apply]
  rw [S.dswap_left, S.dswap_left, S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide), S.facePerm_ten_1]

private lemma fp7_yu2 : S.fp7 S.yu2.1 = S.𝒢.M.rot S.yu1.1 := by
  rw [← tenDarts_7]; dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
  simp only [Equiv.Perm.mul_apply]
  rw [S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_left, S.facePerm_ten_2]

private lemma fp7_yv1 : S.fp7 S.yv1.1 = S.𝒢.M.rot S.yv2.1 := by
  rw [← tenDarts_8]; dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
  simp only [Equiv.Perm.mul_apply]
  rw [S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.dswap_left,
    S.dswap_ne (by decide) (by decide), S.facePerm_ten_5]

private lemma fp7_yv2 : S.fp7 S.yv2.1 = S.𝒢.M.rot S.yv1.1 := by
  rw [← tenDarts_9]; dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
  simp only [Equiv.Perm.mul_apply]
  rw [S.dswap_right, S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_left, S.dswap_ne (by decide) (by decide), S.dswap_ne (by decide) (by decide),
    S.dswap_ne (by decide) (by decide), S.facePerm_ten_4]

private lemma ne_tenDarts_of_fst_snd (z : S.𝒢.G.Dart)
    (hf1 : z.fst ≠ S.d.fst) (hf2 : z.fst ≠ S.d.snd)
    (hs1 : z.snd ≠ S.d.fst) (hs2 : z.snd ≠ S.d.snd) (i : Fin 10) :
    z ≠ S.tenDarts i := by
  intro h; subst h
  fin_cases i
  · exact hf1 rfl
  · exact hf1 (S.𝒢.M.rot_fst S.d)
  · exact hf1 (rot_inv_fst S.𝒢.M S.d)
  · exact hf2 rfl
  · exact hf2 (S.𝒢.M.rot_fst S.d.symm)
  · exact hf2 (rot_inv_fst S.𝒢.M S.d.symm)
  · exact hs1 S.yu1_snd
  · exact hs1 S.yu2_snd
  · exact hs2 S.yv1_snd
  · exact hs2 S.yv2_snd

private lemma fp7_inDart (x : S.graph.Dart) :
    S.fp7 (S.inDart x).1 = (S.inDart ((S.rotPerm * S.graph.dartSymmPerm) x)).1 := by
  have hrhs : (S.inDart ((S.rotPerm * S.graph.dartSymmPerm) x)).1 =
      S.𝒢.M.rot (S.inDart x.symm).1 := by
    rw [Equiv.Perm.mul_apply, S.graph.dartSymmPerm_apply, rotPerm, Equiv.permCongr_apply,
      Equiv.symm_symm, S.dartEquiv_symm_apply, S.dartEquiv_apply]
    exact congrArg Subtype.val (S.inDart_outDart (S.survRot (S.inDart x.symm)))
  rw [hrhs]
  by_cases h1 : x.fst = S.u1' ∧ x.snd = S.u2'
  · have hx : x = ⟨(S.u1', S.u2'), S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, S.u1'_ne_u2'⟩))⟩ :=
      Dart.ext _ _ (Prod.ext h1.1 h1.2)
    have hxs : x.symm = ⟨(S.u2', S.u1'),
        S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))⟩ :=
      Dart.ext _ _ (Prod.ext h1.2 h1.1)
    rw [hxs, hx, S.inDart_u1_u2, S.inDart_u2_u1, S.fp7_yu1]
  · by_cases h2 : x.fst = S.u2' ∧ x.snd = S.u1'
    · have hx : x = ⟨(S.u2', S.u1'),
          S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))⟩ :=
        Dart.ext _ _ (Prod.ext h2.1 h2.2)
      have hxs : x.symm =
          ⟨(S.u1', S.u2'), S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, S.u1'_ne_u2'⟩))⟩ :=
        Dart.ext _ _ (Prod.ext h2.2 h2.1)
      rw [hxs, hx, S.inDart_u2_u1, S.inDart_u1_u2, S.fp7_yu2]
    · by_cases h3 : x.fst = S.v1' ∧ x.snd = S.v2'
      · have hx : x =
            ⟨(S.v1', S.v2'), S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))⟩ :=
          Dart.ext _ _ (Prod.ext h3.1 h3.2)
        have hxs : x.symm = ⟨(S.v2', S.v1'),
            S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨Sym2.eq_swap, S.v1'_ne_v2'.symm⟩))⟩ :=
          Dart.ext _ _ (Prod.ext h3.2 h3.1)
        rw [hxs, hx, S.inDart_v1_v2, S.inDart_v2_v1, S.fp7_yv1]
      · by_cases h4 : x.fst = S.v2' ∧ x.snd = S.v1'
        · have hx : x = ⟨(S.v2', S.v1'),
              S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨Sym2.eq_swap, S.v1'_ne_v2'.symm⟩))⟩ :=
            Dart.ext _ _ (Prod.ext h4.1 h4.2)
          have hxs : x.symm =
              ⟨(S.v1', S.v2'), S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))⟩ :=
            Dart.ext _ _ (Prod.ext h4.2 h4.1)
          rw [hxs, hx, S.inDart_v2_v1, S.inDart_v1_v2, S.fp7_yv2]
        · have hG : S.𝒢.G.Adj x.fst.1 x.snd.1 := by
            rcases S.graph_adj_iff.mp x.adj with hadj | ⟨heq, -⟩ | ⟨heq, -⟩
            · exact hadj
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact h1 ⟨ha, hb⟩
              · exact h2 ⟨ha, hb⟩
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact h3 ⟨ha, hb⟩
              · exact h4 ⟨ha, hb⟩
          have hin : (S.inDart x).1 = ⟨(x.fst.1, x.snd.1), hG⟩ := S.inDart_of_adj hG
          have hins : (S.inDart x.symm).1 = (S.inDart x).1.symm := by
            rw [S.inDart_of_adj hG.symm, hin]; rfl
          rw [hins]
          have hnt := S.ne_tenDarts_of_fst_snd (S.inDart x).1
            (by rw [hin]; exact x.fst.2.1) (by rw [hin]; exact x.fst.2.2)
            (by rw [hin]; exact x.snd.2.1) (by rw [hin]; exact x.snd.2.2)
          dsimp only [fp7, fp6, fp5, fp4, fp3, fp2, fp1]
          simp only [Equiv.Perm.mul_apply]
          rw [S.dswap_of_ne (hnt 6) (hnt 9), S.dswap_of_ne (hnt 9) (hnt 1),
            S.dswap_of_ne (hnt 9) (hnt 3), S.dswap_of_ne (hnt 6) (hnt 4),
            S.dswap_of_ne (hnt 6) (hnt 0), S.dswap_of_ne (hnt 8) (hnt 5),
            S.dswap_of_ne (hnt 7) (hnt 2), PlanarMap.facePerm_apply]

private lemma permCongr_facePerm :
    S.dartSumEquiv.permCongr
        ((S.rotPerm * S.graph.dartSymmPerm).sumCongr (1 : Equiv.Perm (Fin 6))) = S.fp7 := by
  apply Equiv.ext; intro z
  obtain ⟨s, rfl⟩ := S.dartSumEquiv.surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  cases s with
  | inl x =>
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, dartSumEquiv, Equiv.coe_fn_mk,
      Sum.elim_inl]
    exact (S.fp7_inDart x).symm
  | inr k =>
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply, dartSumEquiv,
      Equiv.coe_fn_mk, Sum.elim_inr]
    exact (S.fp7_fixes_nonSurv k).symm

theorem orbitCount_facePermRaw_add_one :
    TauCeti.orbitCount (S.rotPerm * S.graph.dartSymmPerm) + 1 =
      TauCeti.orbitCount S.𝒢.M.facePerm := by
  classical
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Finite S.graph.Dart := Finite.of_injective _ S.dartEquiv.injective
  have h1 : TauCeti.orbitCount S.fp7 =
      TauCeti.orbitCount (S.rotPerm * S.graph.dartSymmPerm) + 6 := by
    rw [← S.permCongr_facePerm, Equiv.orbitCount_permCongr, SimpleGraph.orbitCount_sumCongr,
      TauCeti.orbitCount_one, Nat.card_fin]
  have h2 := S.orbitCount_fp7
  omega

theorem orbitCount_rotPerm_add_two :
    TauCeti.orbitCount S.rotPerm + 2 = TauCeti.orbitCount S.𝒢.M.rot := by
  have _ : Fintype S.𝒢.verts := Finset.fintypeCoeSort S.𝒢.verts
  have _ : Fintype S.VertSet := Fintype.ofEquiv _ S.vertEquivFinset.symm
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Finite S.graph.Dart := Finite.of_injective _ S.dartEquiv.injective
  have hnoiso_G : ∀ v : S.𝒢.verts, ∃ w : S.𝒢.verts, S.𝒢.G.Adj v w := fun v ↦ by
    have hreg := SimpleGraph.isCubic_iff_encard.mp S.𝒢.cubic v
    have hne : (S.𝒢.G.neighborSet v).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp; simp [hemp] at hreg
    exact hne
  have hnoiso_G' : ∀ a : S.VertSet, ∃ b : S.VertSet, S.graph.Adj a b := fun a ↦ by
    have hreg := SimpleGraph.isCubic_iff_encard.mp S.graph_isCubic a
    have hne : (S.graph.neighborSet a).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp; simp [hemp] at hreg
    exact hne
  have hV' : TauCeti.orbitCount S.rotPerm = Fintype.card S.VertSet := by
    have hfst_zpow : ∀ (k : ℤ) (x : S.graph.Dart), ((S.rotPerm ^ k) x).fst = x.fst := by
      intro k
      refine Int.induction_on k (fun x ↦ by simp) ?_ ?_
      · intro n ih x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, S.rotPerm_fst]
      · intro n ih x
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
        simpa using (S.rotPerm_fst (S.rotPerm⁻¹ x)).symm
    let φ : Quotient (Equiv.Perm.SameCycle.setoid S.rotPerm) → S.VertSet :=
      Quotient.lift (fun x : S.graph.Dart ↦ x.fst) fun x₁ x₂ ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow]
    have hinj : Function.Injective φ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ x₁ =>
      induction q₂ using Quotient.inductionOn with | _ x₂ =>
      exact Quotient.sound (S.rotPerm_sameCycle x₁ x₂ h)
    have hsurj : Function.Surjective φ := fun a ↦ by
      obtain ⟨b, hab⟩ := hnoiso_G' a
      exact ⟨Quotient.mk _ ⟨(a, b), hab⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card]
  have hV : TauCeti.orbitCount S.𝒢.M.rot = Fintype.card S.𝒢.verts :=
    S.𝒢.M.orbitCount_rot_eq_card hnoiso_G
  have hcard_eq : Fintype.card S.VertSet + 2 = Fintype.card S.𝒢.verts := by
    rw [Fintype.card_congr S.vertEquivFinset, Fintype.card_coe, Fintype.card_coe]
    have hne : S.d.snd.1 ≠ S.d.fst.1 := fun h ↦ S.d.adj.ne (Subtype.ext h.symm)
    have hmem2 : S.d.snd.1 ∈ S.𝒢.verts.erase S.d.fst.1 :=
      Finset.mem_erase.mpr ⟨hne, S.d.snd.2⟩
    rw [vertsFinset, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem S.d.fst.2]
    have h2 : 2 ≤ S.𝒢.verts.card := by
      have hsub : {S.d.fst.1, S.d.snd.1} ⊆ S.𝒢.verts := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact S.d.fst.2
        · exact (Finset.mem_singleton.mp hz) ▸ S.d.snd.2
      calc 2 = ({S.d.fst.1, S.d.snd.1} : Finset ℕ).card := (Finset.card_pair hne.symm).symm
        _ ≤ S.𝒢.verts.card := Finset.card_le_card hsub
    omega
  omega

/-- Post-rupture genus-zero combinatorial planar map on `S.graph`. -/
noncomputable def planarMap : PlanarMap S.graph where
  rot := S.rotPerm
  rot_fst := S.rotPerm_fst
  sameCycle_of_fst_eq := S.rotPerm_sameCycle
  euler_eq_two := by
    have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
    have _ : Finite S.graph.Dart := Finite.of_injective _ S.dartEquiv.injective
    have hD : Nat.card S.graph.Dart + 6 = Nat.card S.𝒢.G.Dart := by
      rw [← Nat.card_congr S.dartSumEquiv, Nat.card_sum, Nat.card_fin]
    have hE1 := (S.graph.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
    have hE2 := (S.𝒢.G.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
    have hV := S.orbitCount_rotPerm_add_two
    have hF := S.orbitCount_facePermRaw_add_one
    have heul := S.𝒢.M.euler_eq_two
    rw [PlanarMap.facePerm_def, TauCeti.orbitCount_mul_comm S.rotPerm,
      TauCeti.orbitCount_mul_comm S.𝒢.M.rot] at hF
    omega

@[simp]
theorem planarMap_rot : S.planarMap.rot = S.rotPerm := by rfl

theorem planarMap_facePerm : S.planarMap.facePerm = S.rotPerm * S.graph.dartSymmPerm := by rfl

private theorem sameFace_planarMap_iff (x₁ x₂ : S.graph.Dart) :
    S.planarMap.SameFace x₁ x₂ ↔ S.fp7.SameCycle (S.inDart x₁).1 (S.inDart x₂).1 := by
  have hconj : S.fp7 = S.dartSumEquiv.permCongr
      (S.planarMap.facePerm.sumCongr (1 : Equiv.Perm (Fin 6))) := by
    rw [S.planarMap_facePerm, S.permCongr_facePerm]
  have hx1 : (S.inDart x₁).1 = S.dartSumEquiv (Sum.inl x₁) := rfl
  have hx2 : (S.inDart x₂).1 = S.dartSumEquiv (Sum.inl x₂) := rfl
  change S.planarMap.facePerm.SameCycle x₁ x₂ ↔ _
  rw [hconj, hx1, hx2, Equiv.Perm.sameCycle_permCongr, SimpleGraph.sameCycle_sumCongr_inl]

end RuptureSite

section SwapSameCycleLemmas

private lemma sameCycle_mul_swap_of_apply_eq {α : Type*} [Finite α] [DecidableEq α]
    {τ : Equiv.Perm α} {a b : α} (hab : a ≠ b) (hτ : τ a = b)
    {x y : α} (hx : x ≠ b) (hy : y ≠ b) :
    (τ * Equiv.swap a b).SameCycle x y ↔ τ.SameCycle x y := by
  constructor
  · intro hxy
    refine hxy.of_forall_sameCycle_apply fun z ↦ ?_
    rw [Equiv.Perm.mul_apply]
    by_cases hza : z = a
    · subst hza; rw [Equiv.swap_apply_left]
      exact ⟨2, by rw [show (2 : ℤ) = (1 : ℤ) + 1 by rfl, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, hτ]⟩
    · by_cases hzb : z = b
      · subst hzb; rw [Equiv.swap_apply_right, hτ]
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]; exact ⟨1, by simp⟩
  · intro hxy
    obtain ⟨m, hm⟩ := hxy.exists_nat_pow_eq
    suffices ∀ k : ℕ, ∀ u : α, u ≠ b → (τ ^ k) u = y →
        (τ * Equiv.swap a b).SameCycle u y from this m x hx hm
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u hu hpow
      rcases k with _ | k'
      · simp only [pow_zero, Equiv.Perm.one_apply] at hpow
        subst hpow; exact Equiv.Perm.SameCycle.refl _ _
      · by_cases htau : τ u = b
        · have hua : u = a := τ.injective (htau.trans hτ.symm)
          rw [hua] at hpow
          rcases k' with _ | k''
          · simp only [zero_add, pow_one] at hpow; exact (hy (hpow.symm.trans hτ)).elim
          · have hstep : (τ * Equiv.swap a b) a = τ b := by
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
            have hne_tb : τ b ≠ b := fun h ↦ hab (τ.injective (hτ.trans h.symm))
            have hpow' : (τ ^ k'') (τ b) = y := by
              have h1 : (τ ^ (k'' + 2)) a = (τ ^ k'') (τ (τ a)) := by
                rw [pow_add, Equiv.Perm.mul_apply, pow_two, Equiv.Perm.mul_apply]
              simpa [hτ] using h1.symm.trans hpow
            have ih' := ih k'' (by omega) (τ b) hne_tb hpow'
            rw [hua]
            exact Equiv.Perm.SameCycle.trans ⟨1, by rw [zpow_one]; exact hstep⟩ ih'
        · have hua : u ≠ a := fun h ↦ htau (h ▸ hτ)
          have hstep : (τ * Equiv.swap a b) u = τ u := by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hua hu]
          have hpow' : (τ ^ k') (τ u) = y := by
            simpa [pow_succ, Equiv.Perm.mul_apply] using hpow
          have ih' := ih k' (by omega) (τ u) htau hpow'
          exact Equiv.Perm.SameCycle.trans ⟨1, by rw [zpow_one]; exact hstep⟩ ih'

private lemma sameCycle_mul_swap_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {τ : Equiv.Perm α} {a b : α} (hnot : ¬ τ.SameCycle a b) {x y : α} :
    (τ * Equiv.swap a b).SameCycle x y ↔
      τ.SameCycle x y ∨ ((τ.SameCycle x a ∨ τ.SameCycle x b) ∧
        (τ.SameCycle y a ∨ τ.SameCycle y b)) := by
  rw [Equiv.mul_swap_eq_swap_mul]
  have hnot' : ¬ τ.SameCycle (τ a) (τ b) := fun h ↦
    hnot (τ.sameCycle_apply_left.mp (τ.sameCycle_apply_right.mp h))
  have hab : (Equiv.swap (τ a) (τ b) * τ).SameCycle (τ a) (τ b) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (τ.injective.mem_periodicPts (τ b)) hnot'
  constructor
  · intro h
    rcases h.sameCycle_or_of_swap_mul with hxy | ⟨hx, hy⟩
    · exact Or.inl hxy
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hx with hx | hx
        · exact Or.inl (τ.sameCycle_apply_right.mp hx)
        · exact Or.inr (τ.sameCycle_apply_right.mp hx)
      · rcases hy with hy | hy
        · exact Or.inl (τ.sameCycle_apply_right.mp hy)
        · exact Or.inr (τ.sameCycle_apply_right.mp hy)
  · rintro (hxy | ⟨hx, hy⟩)
    · exact hab.swap_mul_of_sameCycle hxy
    · have hsc : ∀ z : α, τ.SameCycle z a ∨ τ.SameCycle z b →
          (Equiv.swap (τ a) (τ b) * τ).SameCycle z (τ a) := fun z hz ↦ by
        rcases hz with hza | hzb
        · exact hab.swap_mul_of_sameCycle (τ.sameCycle_apply_right.mpr hza)
        · exact (hab.swap_mul_of_sameCycle (τ.sameCycle_apply_right.mpr hzb)).trans hab.symm
      exact (hsc x hx).trans (hsc y hy).symm

namespace RuptureSite

private theorem fp6_sameCycle_iff_of_surv {S : RuptureSite} {z₁ z₂ : S.𝒢.G.Dart}
    (hz₁ : z₁.fst ≠ S.d.fst ∧ z₁.fst ≠ S.d.snd)
    (hz₂ : z₂.fst ≠ S.d.fst ∧ z₂.fst ≠ S.d.snd) :
    S.fp6.SameCycle z₁ z₂ ↔ S.𝒢.M.SameFace z₁ z₂ := by
  let _ := Classical.decEq S.𝒢.G.Dart
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have hnot_ns : ∀ (z : S.𝒢.G.Dart) (_ : z.fst ≠ S.d.fst ∧ z.fst ≠ S.d.snd) (k : Fin 6),
      z ≠ S.nonSurvFun k := fun z hz k heq ↦ by
    rcases S.nonSurvFun_fst k with h | h
    · exact hz.1 (heq ▸ h)
    · exact hz.2 (heq ▸ h)
  have hz1_ns := hnot_ns z₁ hz₁
  have hz2_ns := hnot_ns z₂ hz₂
  change S.fp6.SameCycle z₁ z₂ ↔ S.𝒢.M.facePerm.SameCycle z₁ z₂
  rw [fp6, dswap, sameCycle_mul_swap_of_apply_eq (S.tenDarts_ne (by decide : (9 : Fin 10) ≠ 1))
        S.fp5_ten9 (hz1_ns 1) (hz2_ns 1),
    fp5, dswap, sameCycle_mul_swap_of_apply_eq (S.tenDarts_ne (by decide : (9 : Fin 10) ≠ 3))
        S.fp4_ten9 (hz1_ns 3) (hz2_ns 3),
    fp4, dswap, sameCycle_mul_swap_of_apply_eq (S.tenDarts_ne (by decide : (6 : Fin 10) ≠ 4))
        S.fp3_ten6 (hz1_ns 4) (hz2_ns 4),
    fp3, dswap, sameCycle_mul_swap_of_apply_eq (S.tenDarts_ne (by decide : (6 : Fin 10) ≠ 0))
        S.fp2_ten6 (hz1_ns 0) (hz2_ns 0),
    fp2, dswap, sameCycle_mul_swap_of_apply_eq (S.tenDarts_ne (by decide : (8 : Fin 10) ≠ 5))
        S.fp1_ten8 (hz1_ns 5) (hz2_ns 5),
    fp1, dswap, sameCycle_mul_swap_of_apply_eq (S.tenDarts_ne (by decide : (7 : Fin 10) ≠ 2))
        S.facePerm_ten_7 (hz1_ns 2) (hz2_ns 2)]

theorem sameFace_planarMap_iff_orig (S : RuptureSite) (x₁ x₂ : S.graph.Dart) :
    S.planarMap.SameFace x₁ x₂ ↔
      S.𝒢.M.SameFace (S.inDart x₁).1 (S.inDart x₂).1 ∨
        ((S.𝒢.M.SameFace (S.inDart x₁).1 S.d ∨ S.𝒢.M.SameFace (S.inDart x₁).1 S.d.symm) ∧
         (S.𝒢.M.SameFace (S.inDart x₂).1 S.d ∨ S.𝒢.M.SameFace (S.inDart x₂).1 S.d.symm)) := by
  let _ := Classical.decEq S.𝒢.G.Dart
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  rw [S.sameFace_planarMap_iff x₁ x₂]
  have hnot : ¬ S.fp6.SameCycle (S.tenDarts 6) (S.tenDarts 9) := by
    rw [tenDarts_6, tenDarts_9, S.fp6_sameCycle_iff_of_surv S.yu1.2 S.yv2.2]
    intro h
    have h1 : S.𝒢.M.SameFace S.d S.yu1.1 :=
      S.𝒢.M.sameFace_symm ⟨1, by rw [zpow_one, ← tenDarts_6, S.facePerm_ten_6, tenDarts_0, duv]⟩
    have h2 : S.𝒢.M.SameFace S.yv2.1 S.d.symm :=
      ⟨1, by rw [zpow_one, ← tenDarts_9, S.facePerm_ten_9, tenDarts_3, dvu]⟩
    exact rupturable_not_sameFace S.rupturable ((h1.trans h).trans h2)
  dsimp only [fp7, dswap]
  rw [sameCycle_mul_swap_of_not_sameCycle hnot, tenDarts_6, tenDarts_9,
    S.fp6_sameCycle_iff_of_surv (S.inDart x₁).2 (S.inDart x₂).2,
    S.fp6_sameCycle_iff_of_surv (S.inDart x₁).2 S.yu1.2,
    S.fp6_sameCycle_iff_of_surv (S.inDart x₁).2 S.yv2.2,
    S.fp6_sameCycle_iff_of_surv (S.inDart x₂).2 S.yu1.2,
    S.fp6_sameCycle_iff_of_surv (S.inDart x₂).2 S.yv2.2]
  have h1 : S.𝒢.M.SameFace S.yu1.1 S.d :=
    ⟨1, by rw [zpow_one, ← tenDarts_6, S.facePerm_ten_6, tenDarts_0, duv]⟩
  have h2 : S.𝒢.M.SameFace S.yv2.1 S.d.symm :=
    ⟨1, by rw [zpow_one, ← tenDarts_9, S.facePerm_ten_9, tenDarts_3, dvu]⟩
  have heq : ∀ z : S.𝒢.G.Dart,
      (S.𝒢.M.SameFace z S.yu1.1 ↔ S.𝒢.M.SameFace z S.d) ∧
      (S.𝒢.M.SameFace z S.yv2.1 ↔ S.𝒢.M.SameFace z S.d.symm) := fun z ↦
    ⟨⟨fun h ↦ h.trans h1, fun h ↦ h.trans h1.symm⟩,
     ⟨fun h ↦ h.trans h2, fun h ↦ h.trans h2.symm⟩⟩
  simp only [(heq _).1, (heq _).2]

end RuptureSite

end SwapSameCycleLemmas

end RuptureSurgeryCore

end Papers.arxiv_2101_00966
