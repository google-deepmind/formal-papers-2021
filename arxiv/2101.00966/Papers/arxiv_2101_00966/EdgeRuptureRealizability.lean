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

public import Papers.arxiv_2101_00966.EdgeRuptureEmbedding

import PaperLib.Topology.Path.Arc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import all Papers.arxiv_2101_00966.EdgeRuptureSurgery

/-!
# Topological Realizability of Edge Rupture (`arXiv:2101.00966v2`, §2.3, Theorem 1)

Completes the geometric realizability proof for the post-rupture planar map on `S.VertSet`
(clockwise rotation order, outer face cycle `S.outerVertList`, and clockwise outer shoelace sign)
and transports the full `IsSimpleFoamEmbedding` witness along `S.vertEquivFinset` onto
`S.vertsFinset : Finset ℕ`.

## Main declarations

* `RuptureSite.realizable_on_vertSet`: `IsSimpleFoamEmbedding` on `S.VertSet`.
* `isSimpleFoamEmbedding_ofIso`: isomorphism transport of `IsSimpleFoamEmbedding`.
* `RuptureSite.ruptureGraph`, `RuptureSite.ruptureGraphIso`, `RuptureSite.rupturePlanarMap`,
  `RuptureSite.ruptureOuter`, `RuptureSite.rupture_realizable`: realizable post-rupture map on
  `S.vertsFinset : Finset ℕ`.

## Source correspondence

- `manuscript.tex:647-670` (Definition 7 `rupdef2`): `ruptureGraph`, `rupturePlanarMap`,
  `ruptureOuter`.
- `manuscript.tex:721-733` (Theorem 1 `closelemma`): `realizable_on_vertSet`, `rupture_realizable`.
-/

public section

namespace Papers.arxiv_2101_00966

open Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

namespace RuptureSite

variable (S : RuptureSite)

private lemma list_getElem_eq_of_eq {α : Type*} {L : List α} {i j : ℕ}
    {hi : i < L.length} {hj : j < L.length} (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma list_getElem_congr {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂)
    {i : ℕ} {h1 : i < L₁.length} (h2 : i < L₂.length) : L₁[i]'h1 = L₂[i]'h2 := by
  subst hL; rfl

private lemma cycleDart_fst {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (i : Fin C.length) :
    (cycleDart hC i).fst = C[i.1] := by
  rw [cycleDart_def]

private lemma cycleDart_snd {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (i : Fin C.length) :
    (cycleDart hC i).snd = C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos) := by
  rw [cycleDart_def]

private lemma site_initVec {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly) (x : S.graph.Dart) :
    initVec (S.sitePoly poly) x = initVec poly (S.inDart x).1 := by
  by_cases h1 : x.fst = S.u1' ∧ x.snd = S.u2'
  · have hx : x = ⟨(S.u1', S.u2'), S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, S.u1'_ne_u2'⟩))⟩ :=
      Dart.ext _ _ (Prod.ext h1.1 h1.2)
    subst hx
    let h := S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, S.u1'_ne_u2'⟩))
    have hpts : (S.sitePoly poly h).pts =
        (poly (adj_u1OfDart S.𝒢.M S.d).symm).pts ++
          (poly (adj_u2OfDart S.𝒢.M S.d)).pts.tail := by
      rw [S.sitePoly_u1_u2 poly h, polyAppend_pts]
    have hlen := (poly (adj_u1OfDart S.𝒢.M S.d).symm).two_le_length
    have hlenS := (S.sitePoly poly h).two_le_length
    have h0 : (S.sitePoly poly h).pts[0]'(by omega) =
        (poly (adj_u1OfDart S.𝒢.M S.d).symm).pts[0]'(by omega) :=
      (list_getElem_congr hpts (by simp; omega)).trans (List.getElem_append_left (by omega))
    have h1' : (S.sitePoly poly h).pts[1]'(by omega) =
        (poly (adj_u1OfDart S.𝒢.M S.d).symm).pts[1]'(by omega) :=
      (list_getElem_congr hpts (by simp; omega)).trans (List.getElem_append_left (by omega))
    have hin : (S.inDart ⟨(S.u1', S.u2'), h⟩).1 =
        ⟨(u1OfDart S.𝒢.M S.d, S.d.fst), (adj_u1OfDart S.𝒢.M S.d).symm⟩ := by
      rw [S.inDart_u1_u2]; apply Dart.ext; exact Prod.ext (S.yu1_fst.trans S.u1'_val) S.yu1_snd
    rw [hin, initVec_def, initVec_def, h0, h1']
  · by_cases h2 : x.fst = S.u2' ∧ x.snd = S.u1'
    · have hx : x = ⟨(S.u2', S.u1'),
          S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))⟩ :=
        Dart.ext _ _ (Prod.ext h2.1 h2.2)
      subst hx
      let h := S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))
      have hpts : (S.sitePoly poly h).pts =
          (poly (adj_u2OfDart S.𝒢.M S.d).symm).pts ++
            (poly (adj_u1OfDart S.𝒢.M S.d)).pts.tail := by
        rw [S.sitePoly_pts_u2_u1 hvalid h, polyAppend_pts]
      have hlen := (poly (adj_u2OfDart S.𝒢.M S.d).symm).two_le_length
      have hlenS := (S.sitePoly poly h).two_le_length
      have h0 : (S.sitePoly poly h).pts[0]'(by omega) =
          (poly (adj_u2OfDart S.𝒢.M S.d).symm).pts[0]'(by omega) :=
        (list_getElem_congr hpts (by simp; omega)).trans (List.getElem_append_left (by omega))
      have h1' : (S.sitePoly poly h).pts[1]'(by omega) =
          (poly (adj_u2OfDart S.𝒢.M S.d).symm).pts[1]'(by omega) :=
        (list_getElem_congr hpts (by simp; omega)).trans (List.getElem_append_left (by omega))
      have hin : (S.inDart ⟨(S.u2', S.u1'), h⟩).1 =
          ⟨(u2OfDart S.𝒢.M S.d, S.d.fst), (adj_u2OfDart S.𝒢.M S.d).symm⟩ := by
        rw [S.inDart_u2_u1]; apply Dart.ext; exact Prod.ext (S.yu2_fst.trans S.u2'_val) S.yu2_snd
      rw [hin, initVec_def, initVec_def, h0, h1']
    · by_cases h3 : x.fst = S.v1' ∧ x.snd = S.v2'
      · have hx : x = ⟨(S.v1', S.v2'),
            S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))⟩ :=
          Dart.ext _ _ (Prod.ext h3.1 h3.2)
        subst hx
        let h := S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))
        have hpts : (S.sitePoly poly h).pts =
            (poly (adj_v1OfDart S.𝒢.M S.d).symm).pts ++
              (poly (adj_v2OfDart S.𝒢.M S.d)).pts.tail := by
          rw [S.sitePoly_v1_v2 poly h, polyAppend_pts]
        have hlen := (poly (adj_v1OfDart S.𝒢.M S.d).symm).two_le_length
        have hlenS := (S.sitePoly poly h).two_le_length
        have h0 : (S.sitePoly poly h).pts[0]'(by omega) =
            (poly (adj_v1OfDart S.𝒢.M S.d).symm).pts[0]'(by omega) :=
          (list_getElem_congr hpts (by simp; omega)).trans (List.getElem_append_left (by omega))
        have h1' : (S.sitePoly poly h).pts[1]'(by omega) =
            (poly (adj_v1OfDart S.𝒢.M S.d).symm).pts[1]'(by omega) :=
          (list_getElem_congr hpts (by simp; omega)).trans (List.getElem_append_left (by omega))
        have hin : (S.inDart ⟨(S.v1', S.v2'), h⟩).1 =
            ⟨(v1OfDart S.𝒢.M S.d, S.d.snd), (adj_v1OfDart S.𝒢.M S.d).symm⟩ := by
          rw [S.inDart_v1_v2]; apply Dart.ext; exact Prod.ext (S.yv1_fst.trans S.v1'_val) S.yv1_snd
        rw [hin, initVec_def, initVec_def, h0, h1']
      · by_cases h4 : x.fst = S.v2' ∧ x.snd = S.v1'
        · have hx : x = ⟨(S.v2', S.v1'),
              S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨Sym2.eq_swap, S.v1'_ne_v2'.symm⟩))⟩ :=
            Dart.ext _ _ (Prod.ext h4.1 h4.2)
          subst hx
          let h := S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨Sym2.eq_swap, S.v1'_ne_v2'.symm⟩))
          have hpts : (S.sitePoly poly h).pts =
              (poly (adj_v2OfDart S.𝒢.M S.d).symm).pts ++
                (poly (adj_v1OfDart S.𝒢.M S.d)).pts.tail := by
            rw [S.sitePoly_pts_v2_v1 hvalid h, polyAppend_pts]
          have hlen := (poly (adj_v2OfDart S.𝒢.M S.d).symm).two_le_length
          have hlenS := (S.sitePoly poly h).two_le_length
          have h0 : (S.sitePoly poly h).pts[0]'(by omega) =
              (poly (adj_v2OfDart S.𝒢.M S.d).symm).pts[0]'(by omega) :=
            (list_getElem_congr hpts (by simp; omega)).trans (List.getElem_append_left (by omega))
          have h1' : (S.sitePoly poly h).pts[1]'(by omega) =
              (poly (adj_v2OfDart S.𝒢.M S.d).symm).pts[1]'(by omega) :=
            (list_getElem_congr hpts (by simp; omega)).trans (List.getElem_append_left (by omega))
          have hin : (S.inDart ⟨(S.v2', S.v1'), h⟩).1 =
              ⟨(v2OfDart S.𝒢.M S.d, S.d.snd), (adj_v2OfDart S.𝒢.M S.d).symm⟩ := by
            rw [S.inDart_v2_v1]
            apply Dart.ext; exact Prod.ext (S.yv2_fst.trans S.v2'_val) S.yv2_snd
          rw [hin, initVec_def, initVec_def, h0, h1']
        · have hG : S.𝒢.G.Adj x.fst.1 x.snd.1 := by
            rcases S.graph_adj_iff.mp x.adj with hadj | ⟨heq, _⟩ | ⟨heq, _⟩
            · exact hadj
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact h1 ⟨ha, hb⟩
              · exact h2 ⟨ha, hb⟩
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact h3 ⟨ha, hb⟩
              · exact h4 ⟨ha, hb⟩
          have hin : (S.inDart x).1 = ⟨(x.fst.1, x.snd.1), hG⟩ := S.inDart_of_adj hG
          have hpts : (S.sitePoly poly x.adj).pts = (poly hG).pts :=
            congrArg PolygonalPath.pts (S.sitePoly_old poly x.adj hG)
          have hlen := (poly hG).two_le_length
          have h0 : (S.sitePoly poly x.adj).pts[0]'
                (by have := (S.sitePoly poly x.adj).two_le_length; omega) =
              (poly hG).pts[0]'(by omega) := list_getElem_congr hpts (by omega)
          have h1' : (S.sitePoly poly x.adj).pts[1]'
                (by have := (S.sitePoly poly x.adj).two_le_length; omega) =
              (poly hG).pts[1]'(by omega) := list_getElem_congr hpts (by omega)
          rw [hin, initVec_def, initVec_def, h0, h1']

private lemma inDart_planarMap_facePerm (x : S.graph.Dart) :
    (S.inDart (S.planarMap.facePerm x)).1 = S.𝒢.M.rot (S.inDart x.symm).1 := by
  rw [PlanarMap.facePerm_apply, S.planarMap_rot, S.rotPerm_def, Equiv.permCongr_apply,
    Equiv.symm_symm, S.dartEquiv_symm_apply, S.inDart_outDart]
  rfl

private lemma inDart_cycleDart (idx : Fin S.outerVertList.length) :
    ∃ k : Fin S.𝒢.outer.length,
      S.𝒢.outer[k.1] = S.outerVertList[idx.1].1 ∧
      (S.inDart (cycleDart S.outerVertList_isSimpleCycle idx)).1 =
        cycleDart S.𝒢.outerCycle k ∧
      (S.inDart (S.planarMap.facePerm (cycleDart S.outerVertList_isSimpleCycle idx))).1 =
        cycleDart S.𝒢.outerCycle
          ⟨(k.1 + (if S.𝒢.outer[(k.1 + 1) % S.𝒢.outer.length]'(Nat.mod_lt _
              S.𝒢.outerCycle.length_pos) = S.d.fst ∨
            S.𝒢.outer[(k.1 + 1) % S.𝒢.outer.length]'(Nat.mod_lt _
              S.𝒢.outerCycle.length_pos) = S.d.snd then 2 else 1)) % S.𝒢.outer.length,
            Nat.mod_lt _ S.𝒢.outerCycle.length_pos⟩ := by
  obtain ⟨ν, poly, hvalid⟩ := S.𝒢.realizable
  rcases S.outerVertList_step_cases idx with ⟨k, hka, h1 | h2 | h3⟩
  · have hk1_ne : ¬ (S.𝒢.outer[(k.1 + 1) % S.𝒢.outer.length]'
        (Nat.mod_lt _ S.𝒢.outerCycle.length_pos) = S.d.fst ∨
        S.𝒢.outer[(k.1 + 1) % S.𝒢.outer.length]'
        (Nat.mod_lt _ S.𝒢.outerCycle.length_pos) = S.d.snd) := by
      rw [h1.1]
      let b := S.outerVertList[(idx.1 + 1) % S.outerVertList.length]'
        (Nat.mod_lt _ (by have := S.three_le_outerVertList_length; omega))
      exact not_or.mpr ⟨b.2.1, b.2.2⟩
    have hcd_fst : (cycleDart S.outerVertList_isSimpleCycle idx).fst = S.outerVertList[idx.1] :=
      cycleDart_fst _ idx
    have hcd_snd : (cycleDart S.outerVertList_isSimpleCycle idx).snd =
        S.outerVertList[(idx.1 + 1) % S.outerVertList.length]'
          (Nat.mod_lt _ S.outerVertList_isSimpleCycle.length_pos) := cycleDart_snd _ idx
    have hG : S.𝒢.G.Adj (cycleDart S.outerVertList_isSimpleCycle idx).fst.1
        (cycleDart S.outerVertList_isSimpleCycle idx).snd.1 := by
      rw [hcd_fst, hcd_snd]; exact h1.2
    refine ⟨k, hka, ?_, ?_⟩
    · rw [S.inDart_of_adj hG]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · change (cycleDart S.outerVertList_isSimpleCycle idx).fst.1 =
            (cycleDart S.𝒢.outerCycle k).fst
        rw [hcd_fst, cycleDart_fst, hka]
      · change (cycleDart S.outerVertList_isSimpleCycle idx).snd.1 =
            (cycleDart S.𝒢.outerCycle k).snd
        rw [hcd_snd, cycleDart_snd, h1.1]
    · rw [S.inDart_planarMap_facePerm]
      have hGs : S.𝒢.G.Adj (cycleDart S.outerVertList_isSimpleCycle idx).symm.fst.1
          (cycleDart S.outerVertList_isSimpleCycle idx).symm.snd.1 := hG.symm
      have hins : (S.inDart (cycleDart S.outerVertList_isSimpleCycle idx).symm).1 =
          (cycleDart S.𝒢.outerCycle k).symm := by
        rw [S.inDart_of_adj hGs]
        apply Dart.ext; refine Prod.ext ?_ ?_
        · change (cycleDart S.outerVertList_isSimpleCycle idx).snd.1 =
              (cycleDart S.𝒢.outerCycle k).snd
          rw [hcd_snd, cycleDart_snd, h1.1]
        · change (cycleDart S.outerVertList_isSimpleCycle idx).fst.1 =
              (cycleDart S.𝒢.outerCycle k).fst
          rw [hcd_fst, cycleDart_fst, hka]
      rw [hins, ← PlanarMap.facePerm_apply, hvalid.outer_facePerm k]
      simp [hk1_ne]
  · rcases h2 with ⟨hk1, ha, hb, hk2⟩
    have hcd : cycleDart S.outerVertList_isSimpleCycle idx =
        ⟨(S.u2', S.u1'),
          S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))⟩ := by
      apply Dart.ext; refine Prod.ext ?_ ?_
      · exact (cycleDart_fst _ idx).trans ha
      · exact (cycleDart_snd _ idx).trans hb
    have hys : (S.inDart (cycleDart S.outerVertList_isSimpleCycle idx).symm).1 =
        (cycleDart S.𝒢.outerCycle ⟨(k.1 + 1) % S.𝒢.outer.length,
          Nat.mod_lt _ S.𝒢.outerCycle.length_pos⟩).symm := by
      rw [hcd, Dart.symm_mk]
      change (S.inDart ⟨(S.u1', S.u2'), _⟩).1 = _
      rw [S.inDart_u1_u2]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · change S.yu1.1.fst =
            (cycleDart S.𝒢.outerCycle ⟨(k.1 + 1) % S.𝒢.outer.length, _⟩).snd
        rw [S.yu1_fst, cycleDart_snd]
        have hmod : ((k.1 + 1) % S.𝒢.outer.length + 1) % S.𝒢.outer.length =
            (k.1 + 2) % S.𝒢.outer.length := Nat.mod_add_mod _ _ _
        rw [list_getElem_eq_of_eq (hj := Nat.mod_lt _ S.𝒢.outerCycle.length_pos) hmod, hk2, ← hb]
      · change S.yu1.1.snd =
            (cycleDart S.𝒢.outerCycle ⟨(k.1 + 1) % S.𝒢.outer.length, _⟩).fst
        rw [S.yu1_snd, cycleDart_fst, hk1]
    refine ⟨k, hka, ?_, ?_⟩
    · rw [hcd, S.inDart_u2_u1]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · rw [S.yu2_fst, cycleDart_fst, hka, ha]
      · rw [S.yu2_snd, cycleDart_snd, hk1]
    · rw [S.inDart_planarMap_facePerm, hys, ← PlanarMap.facePerm_apply, hvalid.outer_facePerm]
      simp only [hk1, true_or, ↓reduceIte]
      congr 1; apply Fin.ext; simp [Nat.mod_add_mod]
  · rcases h3 with ⟨hk1, ha, hb, hk2⟩
    have hcd : cycleDart S.outerVertList_isSimpleCycle idx =
        ⟨(S.v1', S.v2'), S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))⟩ := by
      apply Dart.ext; refine Prod.ext ?_ ?_
      · exact (cycleDart_fst _ idx).trans ha
      · exact (cycleDart_snd _ idx).trans hb
    have hys : (S.inDart (cycleDart S.outerVertList_isSimpleCycle idx).symm).1 =
        (cycleDart S.𝒢.outerCycle ⟨(k.1 + 1) % S.𝒢.outer.length,
          Nat.mod_lt _ S.𝒢.outerCycle.length_pos⟩).symm := by
      rw [hcd, Dart.symm_mk]
      change (S.inDart ⟨(S.v2', S.v1'), _⟩).1 = _
      rw [S.inDart_v2_v1]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · change S.yv2.1.fst =
            (cycleDart S.𝒢.outerCycle ⟨(k.1 + 1) % S.𝒢.outer.length, _⟩).snd
        rw [S.yv2_fst, cycleDart_snd]
        have hmod : ((k.1 + 1) % S.𝒢.outer.length + 1) % S.𝒢.outer.length =
            (k.1 + 2) % S.𝒢.outer.length := Nat.mod_add_mod _ _ _
        rw [list_getElem_eq_of_eq (hj := Nat.mod_lt _ S.𝒢.outerCycle.length_pos) hmod, hk2, ← hb]
      · change S.yv2.1.snd =
            (cycleDart S.𝒢.outerCycle ⟨(k.1 + 1) % S.𝒢.outer.length, _⟩).fst
        rw [S.yv2_snd, cycleDart_fst, hk1]
    refine ⟨k, hka, ?_, ?_⟩
    · rw [hcd, S.inDart_v1_v2]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · rw [S.yv1_fst, cycleDart_fst, hka, ha]
      · rw [S.yv1_snd, cycleDart_snd, hk1]
    · rw [S.inDart_planarMap_facePerm, hys, ← PlanarMap.facePerm_apply, hvalid.outer_facePerm]
      simp only [hk1, or_true, ↓reduceIte]
      congr 1; apply Fin.ext; simp [Nat.mod_add_mod]

private lemma outerVertList_facePerm (idx : Fin S.outerVertList.length) :
    S.planarMap.facePerm (cycleDart S.outerVertList_isSimpleCycle idx) =
      cycleDart S.outerVertList_isSimpleCycle
        ⟨(idx.1 + 1) % S.outerVertList.length,
          Nat.mod_lt _ S.outerVertList_isSimpleCycle.length_pos⟩ := by
  let idx1 : Fin S.outerVertList.length :=
    ⟨(idx.1 + 1) % S.outerVertList.length, Nat.mod_lt _ S.outerVertList_isSimpleCycle.length_pos⟩
  obtain ⟨k, _, _, hfp⟩ := S.inDart_cycleDart idx
  obtain ⟨k', hk', hcd', -⟩ := S.inDart_cycleDart idx1
  have hk_val : S.𝒢.outer[(k.1 + (if S.𝒢.outer[(k.1 + 1) % S.𝒢.outer.length]'
      (Nat.mod_lt _ S.𝒢.outerCycle.length_pos) = S.d.fst ∨
      S.𝒢.outer[(k.1 + 1) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) = S.d.snd
      then 2 else 1)) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) =
      S.outerVertList[idx1.1].1 := by
    have hf1 := congrArg (fun d : S.𝒢.G.Dart ↦ d.fst) hfp
    rw [S.inDart_fst] at hf1
    have hfst_fp : (S.planarMap.facePerm (cycleDart S.outerVertList_isSimpleCycle idx)).fst =
        S.outerVertList[idx1.1] := by
      rw [S.planarMap.facePerm_fst, cycleDart_snd]
    rw [hfst_fp] at hf1
    exact (cycleDart_fst _ _).symm.trans hf1.symm
  have hk_eq : k' = ⟨(k.1 + (if S.𝒢.outer[(k.1 + 1) % S.𝒢.outer.length]'
      (Nat.mod_lt _ S.𝒢.outerCycle.length_pos) = S.d.fst ∨
      S.𝒢.outer[(k.1 + 1) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) = S.d.snd
      then 2 else 1)) % S.𝒢.outer.length, Nat.mod_lt _ S.𝒢.outerCycle.length_pos⟩ :=
    Fin.ext ((List.Nodup.getElem_inj_iff S.𝒢.outerCycle.1).mp (hk'.trans hk_val.symm))
  apply S.dartEquiv.injective
  apply Subtype.ext
  rw [S.dartEquiv_apply, S.dartEquiv_apply, hfp, ← hk_eq, hcd']

private lemma outerVertList_cycleShoelace {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly) :
    cycleShoelace S.outerVertList_isSimpleCycle (S.sitePoly poly) =
      cycleShoelace S.𝒢.outerCycle poly := by
  classical
  have hpoly_sl : ∀ {u₁ u₂ v₁ v₂ : S.𝒢.verts} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (h₁ : S.𝒢.G.Adj u₁ v₁) (h₂ : S.𝒢.G.Adj u₂ v₂),
      listShoelace (poly h₁).pts = listShoelace (poly h₂).pts := fun hu hv _ _ ↦ by
    subst hu hv; rfl
  have hsp_pts : ∀ {a₁ a₂ b₁ b₂ : S.VertSet} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (h₁ : S.graph.Adj a₁ b₁) (h₂ : S.graph.Adj a₂ b₂),
      (S.sitePoly poly h₁).pts = (S.sitePoly poly h₂).pts := fun ha hb _ _ ↦ by
    subst ha hb; rfl
  let len := S.𝒢.outer.length
  let len' := S.outerVertList.length
  have hlen : 0 < len := S.𝒢.outerCycle.length_pos
  have hlen' : 0 < len' := S.outerVertList_isSimpleCycle.length_pos
  let f : Fin len → ℝ := fun k ↦ listShoelace (poly (cycleDart S.𝒢.outerCycle k).adj).pts
  let g : Fin len' → ℝ := fun idx ↦
    listShoelace (S.sitePoly poly (cycleDart S.outerVertList_isSimpleCycle idx).adj).pts
  let idxOfVert : S.VertSet → Fin len' := fun w ↦
    if h : w ∈ S.outerVertList then ⟨S.outerVertList.idxOf w, List.idxOf_lt_length_iff.mpr h⟩
    else ⟨0, hlen'⟩
  have hidxOfVert : ∀ {w : S.VertSet} (hw : w ∈ S.outerVertList),
      S.outerVertList[(idxOfVert w).1] = w := fun {w} hw ↦ by
    have hval : (idxOfVert w).1 = S.outerVertList.idxOf w := by
      dsimp only [idxOfVert]; rw [dite_eq_left_of_eq_true (eq_true hw)]
    exact (list_getElem_eq_of_eq (hj := List.idxOf_lt_length_iff.mpr hw) hval).trans
      (List.getElem_idxOf _)
  let φ : Fin len → Fin len' := fun k ↦
    if h : S.𝒢.outer[k.1] ≠ S.d.fst ∧ S.𝒢.outer[k.1] ≠ S.d.snd then
      idxOfVert ⟨S.𝒢.outer[k.1], h⟩
    else
      let kp : Fin len := ⟨(k.1 + (len - 1)) % len, Nat.mod_lt _ hlen⟩
      have hkp_not : S.𝒢.outer[kp.1] ≠ S.d.fst ∧ S.𝒢.outer[kp.1] ≠ S.d.snd := by
        have hk_ns : S.𝒢.outer[k.1] = S.d.fst ∨ S.𝒢.outer[k.1] = S.d.snd := by tauto
        have hadj := S.𝒢.outerCycle.2.2 kp.1 kp.2
        have hkp1 : (kp.1 + 1) % len = k.1 := by
          dsimp [kp]; rw [Nat.mod_add_mod, show k.1 + (len - 1) + 1 = k.1 + len by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
        rw [list_getElem_eq_of_eq (hj := k.2) hkp1] at hadj
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · rcases hk_ns with h0 | h0
          · exact hadj.ne (h1.trans h0.symm)
          · exact S.rupturable.notMem_cycleEdgeSet_outer
              ⟨kp.1, kp.2, by rw [list_getElem_eq_of_eq (hj := k.2) hkp1, h1, h0]⟩
        · rcases hk_ns with h0 | h0
          · exact S.rupturable.notMem_cycleEdgeSet_outer
              ⟨kp.1, kp.2, by rw [list_getElem_eq_of_eq (hj := k.2) hkp1, h2, h0, Sym2.eq_swap]⟩
          · exact hadj.ne (h2.trans h0.symm)
      idxOfVert ⟨S.𝒢.outer[kp.1], hkp_not⟩
  have hfib : ∀ idx : Fin len', ∑ k ∈ Finset.univ.filter (fun k ↦ φ k = idx), f k = g idx := by
    intro idx
    have hpair_filt : ∀ (k0 : Fin len) (hk0 : S.𝒢.outer[k0.1] = S.outerVertList[idx.1].1)
        (hnot : ¬ (S.𝒢.outer[(k0.1 + 1) % len]'(Nat.mod_lt _ hlen) ≠ S.d.fst ∧
          S.𝒢.outer[(k0.1 + 1) % len]'(Nat.mod_lt _ hlen) ≠ S.d.snd)),
        let k1 : Fin len := ⟨(k0.1 + 1) % len, Nat.mod_lt _ hlen⟩
        Finset.univ.filter (fun k ↦ φ k = idx) = {k0, k1} ∧ k0 ≠ k1 := by
      intro k0 hk0 hnot k1
      have hne01 : k0 ≠ k1 := fun h ↦ by
        have h1 : k0.1 = (k0.1 + 1) % S.𝒢.outer.length := congrArg Fin.val h
        have hk0_lt : k0.1 < S.𝒢.outer.length := k0.2
        have h3 : 3 ≤ S.𝒢.outer.length := S.outer_length_ge_three
        by_cases hwrap : k0.1 + 1 = S.𝒢.outer.length
        · rw [hwrap, Nat.mod_self] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      refine ⟨?_, hne01⟩
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hφ
        dsimp only [φ] at hφ
        split_ifs at hφ with hk_s
        · have hk_mem : (⟨S.𝒢.outer[k.1], hk_s⟩ : S.VertSet) ∈ S.outerVertList :=
            (S.mem_outerVertList_iff _).mpr (List.getElem_mem k.2)
          have heq : (⟨S.𝒢.outer[k.1], hk_s⟩ : S.VertSet) = S.outerVertList[idx.1] :=
            (hidxOfVert hk_mem).symm.trans (congrArg (fun x : Fin len' ↦ S.outerVertList[x.1]) hφ)
          exact Or.inl (Fin.ext ((List.Nodup.getElem_inj_iff S.𝒢.outerCycle.1).mp
            ((congrArg Subtype.val heq).trans hk0.symm)))
        · let kp : Fin len := ⟨(k.1 + (len - 1)) % len, Nat.mod_lt _ hlen⟩
          have hkp_eq : S.𝒢.outer[kp.1] = S.outerVertList[idx.1].1 := by
            have heq := congrArg (fun x : Fin len' ↦ S.outerVertList[x.1].1) hφ
            rw [hidxOfVert ((S.mem_outerVertList_iff _).mpr (List.getElem_mem kp.2))] at heq
            exact heq
          have hkpk0 : kp = k0 :=
            Fin.ext ((List.Nodup.getElem_inj_iff S.𝒢.outerCycle.1).mp (hkp_eq.trans hk0.symm))
          refine Or.inr (Fin.ext ?_)
          have hkp1 : (k0.1 + 1) % len = k.1 := by
            rw [← hkpk0]; dsimp [kp]; rw [Nat.mod_add_mod,
              show k.1 + (len - 1) + 1 = k.1 + len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt k.2]
          exact hkp1.symm
      · rintro (hk_eq | hk_eq)
        · subst k
          dsimp only [φ]
          have hks : S.𝒢.outer[k0.1] ≠ S.d.fst ∧ S.𝒢.outer[k0.1] ≠ S.d.snd := by
            rw [hk0]; exact S.outerVertList[idx.1].2
          rw [dite_eq_left_of_eq_true (eq_true hks)]
          exact Fin.ext ((List.Nodup.getElem_inj_iff S.outerVertList_nodup (hj := idx.2)).mp
            ((hidxOfVert ((S.mem_outerVertList_iff _).mpr (List.getElem_mem k0.2))).trans
              (Subtype.ext hk0)))
        · subst k
          dsimp only [φ]
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          have hkp_eq : (k1.1 + (len - 1)) % len = k0.1 := by
            dsimp [k1]; rw [Nat.mod_add_mod, show k0.1 + 1 + (len - 1) = k0.1 + len by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k0.2]
          have hkp_v : S.𝒢.outer[(k1.1 + (len - 1)) % len] ≠ S.d.fst ∧
              S.𝒢.outer[(k1.1 + (len - 1)) % len] ≠ S.d.snd := by
            rw [list_getElem_eq_of_eq (hj := k0.2) hkp_eq, hk0]
            exact S.outerVertList[idx.1].2
          have hkp_mem : (⟨S.𝒢.outer[(k1.1 + (len - 1)) % len], hkp_v⟩ : S.VertSet) ∈
              S.outerVertList := (S.mem_outerVertList_iff _).mpr (List.getElem_mem _)
          exact Fin.ext ((List.Nodup.getElem_inj_iff S.outerVertList_nodup (hj := idx.2)).mp
            ((hidxOfVert hkp_mem).trans
              (Subtype.ext ((list_getElem_eq_of_eq (hj := k0.2) hkp_eq).trans hk0))))
    rcases S.outerVertList_step_cases idx with ⟨k0, hk0, h1 | h2 | h3⟩
    · have hfilt : Finset.univ.filter (fun k ↦ φ k = idx) = {k0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hφ
          dsimp only [φ] at hφ
          split_ifs at hφ with hk_s
          · have hk_mem : (⟨S.𝒢.outer[k.1], hk_s⟩ : S.VertSet) ∈ S.outerVertList :=
              (S.mem_outerVertList_iff _).mpr (List.getElem_mem k.2)
            have heq : (⟨S.𝒢.outer[k.1], hk_s⟩ : S.VertSet) = S.outerVertList[idx.1] :=
              (hidxOfVert hk_mem).symm.trans
                (congrArg (fun x : Fin len' ↦ S.outerVertList[x.1]) hφ)
            exact Fin.ext ((List.Nodup.getElem_inj_iff S.𝒢.outerCycle.1).mp
              ((congrArg Subtype.val heq).trans hk0.symm))
          · exfalso
            let kp : Fin len := ⟨(k.1 + (len - 1)) % len, Nat.mod_lt _ hlen⟩
            have hkp_eq : S.𝒢.outer[kp.1] = S.outerVertList[idx.1].1 := by
              have heq := congrArg (fun x : Fin len' ↦ S.outerVertList[x.1].1) hφ
              rw [hidxOfVert ((S.mem_outerVertList_iff _).mpr (List.getElem_mem kp.2))] at heq
              exact heq
            have hkpk0 : kp = k0 :=
              Fin.ext ((List.Nodup.getElem_inj_iff S.𝒢.outerCycle.1).mp (hkp_eq.trans hk0.symm))
            have hkp1 : (k0.1 + 1) % len = k.1 := by
              rw [← hkpk0]; dsimp [kp]; rw [Nat.mod_add_mod,
                show k.1 + (len - 1) + 1 = k.1 + len by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt k.2]
            have hsurv := S.outerVertList[(idx.1 + 1) % len']'
              (Nat.mod_lt _ (by have := S.three_le_outerVertList_length; omega)) |>.2
            rw [← h1.1, list_getElem_eq_of_eq (hj := k.2) hkp1] at hsurv
            exact hk_s hsurv
        · intro hk_eq
          subst k
          dsimp only [φ]
          have hks : S.𝒢.outer[k0.1] ≠ S.d.fst ∧ S.𝒢.outer[k0.1] ≠ S.d.snd := by
            rw [hk0]; exact S.outerVertList[idx.1].2
          rw [dite_eq_left_of_eq_true (eq_true hks)]
          exact Fin.ext ((List.Nodup.getElem_inj_iff S.outerVertList_nodup (hj := idx.2)).mp
            ((hidxOfVert ((S.mem_outerVertList_iff _).mpr (List.getElem_mem k0.2))).trans
              (Subtype.ext hk0)))
      rw [hfilt, Finset.sum_singleton]
      dsimp only [f, g]
      have hadj_orig : S.𝒢.G.Adj (cycleDart S.outerVertList_isSimpleCycle idx).fst.1
          (cycleDart S.outerVertList_isSimpleCycle idx).snd.1 := by
        rw [cycleDart_fst, cycleDart_snd]; exact h1.2
      rw [S.sitePoly_old poly _ hadj_orig]
      exact hpoly_sl ((cycleDart_fst _ k0).trans
          (hk0.trans (congrArg Subtype.val (cycleDart_fst _ idx).symm)))
        ((cycleDart_snd _ k0).trans
          (h1.1.trans (congrArg Subtype.val (cycleDart_snd _ idx).symm))) _ _
    · rcases h2 with ⟨hk1, ha, hb, hk2⟩
      let k1 : Fin len := ⟨(k0.1 + 1) % len, Nat.mod_lt _ hlen⟩
      obtain ⟨hfilt, hne01⟩ := hpair_filt k0 hk0 (fun h ↦ h.1 hk1)
      rw [hfilt, Finset.sum_pair hne01]
      dsimp only [f, g]
      have hadj_u : S.graph.Adj S.u2' S.u1' :=
        S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))
      have hpts_eq : (S.sitePoly poly (cycleDart S.outerVertList_isSimpleCycle idx).adj).pts =
          (polyAppend (poly (adj_u2OfDart S.𝒢.M S.d).symm)
            (poly (adj_u1OfDart S.𝒢.M S.d))).pts := by
        rw [hsp_pts ((cycleDart_fst _ idx).trans ha) ((cycleDart_snd _ idx).trans hb) _ hadj_u,
          S.sitePoly_pts_u2_u1 hvalid hadj_u]
      rw [hpts_eq, listShoelace_polyAppend (by rw [hvalid.poly_finish, hvalid.poly_start])]
      congr 1
      · refine hpoly_sl ((cycleDart_fst _ k0).trans (hk0.trans (congrArg Subtype.val ha)) |>.trans
          S.u2'_val) ((cycleDart_snd _ k0).trans hk1) _ _
      · have hmod : (k1.1 + 1) % len = (k0.1 + 2) % len := by
          dsimp [k1]; exact Nat.mod_add_mod _ _ _
        refine hpoly_sl ((cycleDart_fst _ k1).trans hk1)
          ((cycleDart_snd _ k1).trans (list_getElem_eq_of_eq (hj := Nat.mod_lt _ hlen) hmod)
            |>.trans (hk2.trans ((congrArg Subtype.val hb).trans S.u1'_val))) _ _
    · rcases h3 with ⟨hk1, ha, hb, hk2⟩
      let k1 : Fin len := ⟨(k0.1 + 1) % len, Nat.mod_lt _ hlen⟩
      obtain ⟨hfilt, hne01⟩ := hpair_filt k0 hk0 (fun h ↦ h.2 hk1)
      rw [hfilt, Finset.sum_pair hne01]
      dsimp only [f, g]
      have hadj_v : S.graph.Adj S.v1' S.v2' :=
        S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))
      have hpts_eq : (S.sitePoly poly (cycleDart S.outerVertList_isSimpleCycle idx).adj).pts =
          (polyAppend (poly (adj_v1OfDart S.𝒢.M S.d).symm)
            (poly (adj_v2OfDart S.𝒢.M S.d))).pts := by
        rw [hsp_pts ((cycleDart_fst _ idx).trans ha) ((cycleDart_snd _ idx).trans hb) _ hadj_v,
          S.sitePoly_v1_v2 poly hadj_v]
      rw [hpts_eq, listShoelace_polyAppend (by rw [hvalid.poly_finish, hvalid.poly_start])]
      congr 1
      · refine hpoly_sl ((cycleDart_fst _ k0).trans (hk0.trans (congrArg Subtype.val ha)) |>.trans
          S.v1'_val) ((cycleDart_snd _ k0).trans hk1) _ _
      · have hmod : (k1.1 + 1) % len = (k0.1 + 2) % len := by
          dsimp [k1]; exact Nat.mod_add_mod _ _ _
        refine hpoly_sl ((cycleDart_fst _ k1).trans hk1)
          ((cycleDart_snd _ k1).trans (list_getElem_eq_of_eq (hj := Nat.mod_lt _ hlen) hmod)
            |>.trans (hk2.trans ((congrArg Subtype.val hb).trans S.v2'_val))) _ _
  rw [cycleShoelace_def, cycleShoelace_def]
  change ∑ idx : Fin len', g idx = ∑ k : Fin len, f k
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun k _ ↦ Finset.mem_univ (φ k)) f]
  exact (Finset.sum_congr rfl fun idx _ ↦ hfib idx).symm

/-- Realizability of the post-rupture map `(S.graph, S.planarMap, S.outerVertList)` on
`S.VertSet` as a `SimpleFoam` embedding. -/
theorem realizable_on_vertSet :
    ∃ (ν' : S.VertSet → ℂ) (poly' : ∀ ⦃a b : S.VertSet⦄, S.graph.Adj a b → PolygonalPath),
      IsSimpleFoamEmbedding S.graph S.planarMap S.outerVertList ν' poly' := by
  obtain ⟨ν, poly, hvalid⟩ := S.𝒢.realizable
  have hv_us : ∀ w : S.𝒢.verts, ν w ∈ unitSquare := fun w ↦ by
    rw [← filledHull_unitSquareBoundary_eq, ← hvalid.outerCurve_eq]
    exact hvalid.outerDrawing.vertex_mem_filledHull w
  have he_us : ∀ {a b : S.𝒢.verts} (hab : S.𝒢.G.Adj a b), (poly hab).trace ⊆ unitSquare :=
    fun hab ↦ by
      rw [← filledHull_unitSquareBoundary_eq, ← hvalid.outerCurve_eq,
        ← range_polyEdgePath poly hvalid.poly_start hvalid.poly_finish hab]
      exact hvalid.outerDrawing.edge_subset_filledHull hab
  refine ⟨ν ∘ Subtype.val, S.sitePoly poly, S.sitePoly_start hvalid, S.sitePoly_finish hvalid,
    S.sitePoly_simple hvalid, S.sitePoly_symm hvalid, ?_, S.site_cycleCurve_eq hvalid, ?_,
    S.outerVertList_facePerm, ?_⟩
  · refine ⟨S.site_isPlanarDrawing hvalid, S.outerVertList_isSimpleCycle,
      fun x ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [S.site_cycleCurve_eq hvalid, filledHull_unitSquareBoundary_eq]
      exact hv_us x.1
    · rw [S.site_cycleCurve_eq hvalid, filledHull_unitSquareBoundary_eq, range_polyEdgePath]
      rcases S.graph_adj_iff.mp hab with hG | ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [S.sitePoly_old poly hab hG]
        exact he_us hG
      · rw [S.sitePoly_trace_u hvalid hab heq]
        exact union_subset (he_us _) (he_us _)
      · rw [S.sitePoly_trace_v hvalid hab heq]
        exact union_subset (he_us _) (he_us _)
  · intro x x' hfst hx1 hx2
    rw [S.site_initVec hvalid x, S.site_initVec hvalid x']
    have hrot_in : (S.inDart (S.planarMap.rot x)).1 = S.𝒢.M.rot (S.inDart x).1 := by
      rw [S.planarMap_rot, S.rotPerm_def, Equiv.permCongr_apply, Equiv.symm_symm,
        S.dartEquiv_symm_apply, S.inDart_outDart]
      rfl
    have hne1 : (S.inDart x').1 ≠ (S.inDart x).1 := fun h ↦
      hx1 (S.dartEquiv.injective (Subtype.ext (by simpa only [S.dartEquiv_apply] using h)))
    have hne2 : (S.inDart x').1 ≠ S.𝒢.M.rot (S.inDart x).1 := fun h ↦
      hx2 (S.dartEquiv.injective (Subtype.ext (by
        simpa only [S.dartEquiv_apply] using h.trans hrot_in.symm)))
    rw [S.site_initVec hvalid (S.planarMap.rot x), hrot_in]
    exact hvalid.rot_cw (by rw [S.inDart_fst, S.inDart_fst, hfst]) hne1 hne2
  · rw [S.outerVertList_cycleShoelace hvalid]
    exact hvalid.outer_clockwise

end RuptureSite

/-! ### 4. Graph Isomorphism Transport onto `S.vertsFinset : Finset ℕ` -/

section IsoTransport

/-- Transport an `IsSimpleFoamEmbedding` along a graph isomorphism `e : G ≃g H`. -/
theorem isSimpleFoamEmbedding_ofIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {M : PlanarMap G} {outer : List V} {ν : V → ℂ}
    {poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding G M outer ν poly) :
    IsSimpleFoamEmbedding H (M.ofIso e) (outer.map e) (ν ∘ e.symm)
      (fun _ _ huv ↦ poly (e.symm.map_rel_iff.mpr huv)) := by
  let poly' : ∀ ⦃u v : W⦄, H.Adj u v → PolygonalPath :=
    fun _ _ huv ↦ poly (e.symm.map_rel_iff.mpr huv)
  have hst : ∀ ⦃u v : W⦄ (h : H.Adj u v), (poly' h).start = (ν ∘ e.symm) u :=
    fun _ _ _ ↦ hvalid.poly_start _
  have hfin : ∀ ⦃u v : W⦄ (h : H.Adj u v), (poly' h).finish = (ν ∘ e.symm) v :=
    fun _ _ _ ↦ hvalid.poly_finish _
  have hsimp : ∀ ⦃u v : W⦄ (h : H.Adj u v), (poly' h).IsSimple :=
    fun _ _ _ ↦ hvalid.poly_simple _
  have hsymm : ∀ ⦃u v : W⦄ (h : H.Adj u v), (poly' h.symm).pts = (poly' h).pts.reverse :=
    fun _ _ _ ↦ hvalid.poly_symm _
  let γ := polyEdgePath poly hvalid.poly_start hvalid.poly_finish
  let γ' := polyEdgePath poly' hst hfin
  have hcyc : ChenYuPlanar.IsSimpleCycle H (outer.map e) := by
    rcases hvalid.outerDrawing.cycle with ⟨hnd, hlen, hadj⟩
    refine ⟨hnd.map e.injective, by simpa using hlen, fun i hi ↦ ?_⟩
    have hi' : i < outer.length := by simpa using hi
    have hmod : (i + 1) % (outer.map e).length = (i + 1) % outer.length := by simp
    rw [List.getElem_map, List.getElem_map,
      RuptureSite.list_getElem_eq_of_eq (hj := Nat.mod_lt _ (by omega)) hmod]
    exact e.map_rel_iff.mpr (hadj i hi')
  have hr_eq : ∀ ⦃u v : W⦄ (h : H.Adj u v),
      range (γ' h) = range (γ (e.symm.map_rel_iff.mpr h)) := fun _ _ h ↦ by
    rw [range_polyEdgePath, range_polyEdgePath]
  have hr_range : ∀ {a₁ a₂ b₁ b₂ : V} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂), range (γ h₁) = range (γ h₂) := fun ha hb _ _ ↦ by
    subst ha hb; rfl
  have hdraw : H.IsPlanarDrawing (ν ∘ e.symm) γ' := by
    have hd0 := hvalid.outerDrawing.drawing
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨hd0.injective_vertex.comp e.symm.injective,
      fun u v h ↦ injective_polyEdgePath _ _ _ hsimp h,
      fun u v h ↦ by rw [hr_eq h.symm, hr_eq h]; exact hd0.range_symm _,
      fun u v h w hw ↦ ?_, fun u v u' v' h h' hne ↦ ?_⟩
    · have hioo : γ' h '' Ioo (0 : I) 1 =
          γ (e.symm.map_rel_iff.mpr h) '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
            (injective_polyEdgePath _ _ _ hsimp h),
          ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hd0.injective_arc _), hr_eq h]
        rfl
      rw [hioo] at hw
      exact hd0.vertex_notMem_image_Ioo _ (e.symm w) hw
    · have hioo1 : γ' h '' Ioo (0 : I) 1 =
          γ (e.symm.map_rel_iff.mpr h) '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
            (injective_polyEdgePath _ _ _ hsimp h),
          ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hd0.injective_arc _), hr_eq h]
        rfl
      have hioo2 : γ' h' '' Ioo (0 : I) 1 =
          γ (e.symm.map_rel_iff.mpr h') '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
            (injective_polyEdgePath _ _ _ hsimp h'),
          ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hd0.injective_arc _), hr_eq h']
        rfl
      rw [hioo1, hioo2]
      refine hd0.disjoint_image_Ioo _ _ fun heq ↦ hne ?_
      have heq' := congrArg (Sym2.map e) heq
      simpa only [Sym2.map_mk, RelIso.apply_symm_apply] using heq'
  have hcurve : ChenYuPlanar.cycleCurve (ν ∘ e.symm) γ' (outer.map e) = unitSquareBoundary := by
    rw [← hvalid.outerCurve_eq]
    ext z
    simp only [ChenYuPlanar.mem_cycleCurve_iff]
    constructor
    · rintro ⟨a, b, hab, ⟨i, hi, heq⟩, hz⟩
      have hi' : i < outer.length := by simpa using hi
      have hmod : (i + 1) % (outer.map e).length = (i + 1) % outer.length := by simp
      rw [List.getElem_map, List.getElem_map,
        RuptureSite.list_getElem_eq_of_eq (hj := Nat.mod_lt _ hvalid.outerDrawing.cycle.length_pos)
          hmod] at heq
      have heq' : s(e.symm a, e.symm b) =
          s(outer[i], outer[(i + 1) % outer.length]'
            (Nat.mod_lt _ hvalid.outerDrawing.cycle.length_pos)) := by
        simpa only [Sym2.map_mk, RelIso.symm_apply_apply] using congrArg (Sym2.map e.symm) heq
      refine ⟨e.symm a, e.symm b, e.symm.map_rel_iff.mpr hab, ⟨i, hi', heq'⟩, ?_⟩
      rwa [← hr_eq hab]
    · rintro ⟨a, b, hab, ⟨i, hi, heq⟩, hz⟩
      have hi' : i < (outer.map e).length := by simpa using hi
      have hmod : (i + 1) % (outer.map e).length = (i + 1) % outer.length := by simp
      have heq' : s(e a, e b) =
          s((outer.map e)[i], (outer.map e)[(i + 1) % (outer.map e).length]'
            (Nat.mod_lt _ (by simpa using hvalid.outerDrawing.cycle.length_pos))) := by
        have hlt := Nat.mod_lt (i + 1) hvalid.outerDrawing.cycle.length_pos
        rw [List.getElem_map, List.getElem_map, RuptureSite.list_getElem_eq_of_eq (hj := hlt) hmod]
        simpa only [Sym2.map_mk] using congrArg (Sym2.map e) heq
      have hab' : H.Adj (e a) (e b) := e.map_rel_iff.mpr hab
      refine ⟨e a, e b, hab', ⟨i, hi', heq'⟩, ?_⟩
      rw [hr_eq hab', hr_range (e.symm_apply_apply a) (e.symm_apply_apply b) _ hab]
      exact hz
  refine ⟨hst, hfin, hsimp, hsymm, ⟨hdraw, hcyc, fun x ↦ ?_, fun u v hab ↦ ?_⟩, hcurve,
    fun d d' hfst hne1 hne2 ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [hcurve, filledHull_unitSquareBoundary_eq, ← filledHull_unitSquareBoundary_eq,
      ← hvalid.outerCurve_eq]
    exact hvalid.outerDrawing.vertex_mem_filledHull (e.symm x)
  · rw [hcurve, filledHull_unitSquareBoundary_eq, ← filledHull_unitSquareBoundary_eq,
      ← hvalid.outerCurve_eq, hr_eq hab]
    exact hvalid.outerDrawing.edge_subset_filledHull _
  · obtain ⟨x, rfl⟩ := (PlanarMap.dartEquivOfIso e).surjective d
    obtain ⟨x', rfl⟩ := (PlanarMap.dartEquivOfIso e).surjective d'
    have hxfst : x'.fst = x.fst :=
      e.injective ((PlanarMap.dartEquivOfIso_fst e x').symm.trans
        (hfst.trans (PlanarMap.dartEquivOfIso_fst e x)))
    have hxne1 : x' ≠ x := fun h ↦ hne1 (congrArg (PlanarMap.dartEquivOfIso e) h)
    have hrot_d : (M.ofIso e).rot (PlanarMap.dartEquivOfIso e x) =
        PlanarMap.dartEquivOfIso e (M.rot x) := by
      have h1 := PlanarMap.ofIso_facePerm e M x.symm
      rw [← PlanarMap.dartEquivOfIso_symm, PlanarMap.facePerm_apply, PlanarMap.facePerm_apply,
        Dart.symm_symm, Dart.symm_symm] at h1
      exact h1
    have hxne2 : x' ≠ M.rot x := fun h ↦
      hne2 ((congrArg (PlanarMap.dartEquivOfIso e) h).trans hrot_d.symm)
    have hpoly : ∀ {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂), (poly h₁).pts = (poly h₂).pts := fun hu hv _ _ ↦ by
      subst hu hv; rfl
    have hiv : ∀ d0 : G.Dart,
        initVec poly' (PlanarMap.dartEquivOfIso e d0) = initVec poly d0 := fun d0 ↦ by
      rw [initVec_def, initVec_def]
      have hp := hpoly
        (by rw [PlanarMap.dartEquivOfIso_fst]; exact e.symm_apply_apply _)
        (by rw [PlanarMap.dartEquivOfIso_snd]; exact e.symm_apply_apply _)
        (e.symm.map_rel_iff.mpr (PlanarMap.dartEquivOfIso e d0).adj) d0.adj
      change (poly (e.symm.map_rel_iff.mpr (PlanarMap.dartEquivOfIso e d0).adj)).pts[1]'_ -
          (poly (e.symm.map_rel_iff.mpr (PlanarMap.dartEquivOfIso e d0).adj)).pts[0]'_ =
        (poly d0.adj).pts[1]'_ - (poly d0.adj).pts[0]'_
      simp_rw [hp]
    rw [hiv x, hiv x', hrot_d, hiv (M.rot x)]
    exact hvalid.rot_cw hxfst hxne1 hxne2
  · have hmod : (i.1 + 1) % (outer.map e).length = (i.1 + 1) % outer.length := by simp
    have hlt := Nat.mod_lt (i.1 + 1) hvalid.outerDrawing.cycle.length_pos
    have hcd : cycleDart hcyc i =
        PlanarMap.dartEquivOfIso e
          (cycleDart hvalid.outerDrawing.cycle ⟨i.1, by simpa using i.2⟩) := by
      apply Dart.ext; refine Prod.ext ?_ ?_
      · rw [RuptureSite.cycleDart_fst, PlanarMap.dartEquivOfIso_fst, RuptureSite.cycleDart_fst,
          List.getElem_map]
      · rw [RuptureSite.cycleDart_snd, PlanarMap.dartEquivOfIso_snd, RuptureSite.cycleDart_snd,
          List.getElem_map, RuptureSite.list_getElem_eq_of_eq (hj := hlt) hmod]
    have hcd1 : cycleDart hcyc
        ⟨(i.1 + 1) % (outer.map e).length, Nat.mod_lt _ hcyc.length_pos⟩ =
        PlanarMap.dartEquivOfIso e (cycleDart hvalid.outerDrawing.cycle
          ⟨(i.1 + 1) % outer.length, hlt⟩) := by
      apply Dart.ext; refine Prod.ext ?_ ?_
      · rw [RuptureSite.cycleDart_fst, PlanarMap.dartEquivOfIso_fst, RuptureSite.cycleDart_fst,
          List.getElem_map, RuptureSite.list_getElem_eq_of_eq (hj := hlt) hmod]
      · rw [RuptureSite.cycleDart_snd, PlanarMap.dartEquivOfIso_snd, RuptureSite.cycleDart_snd,
          List.getElem_map]
        have hmod2 : ((i.1 + 1) % (outer.map e).length + 1) % (outer.map e).length =
            ((i.1 + 1) % outer.length + 1) % outer.length := by simp
        rw [RuptureSite.list_getElem_eq_of_eq
          (hj := Nat.mod_lt _ hvalid.outerDrawing.cycle.length_pos) hmod2]
    rw [hcd, PlanarMap.ofIso_facePerm, hvalid.outer_facePerm, ← hcd1]
  · have hcw := hvalid.outer_clockwise
    rw [cycleShoelace_def] at hcw
    let eq : Fin (outer.map e).length ≃ Fin outer.length :=
      Fin.castOrderIso (List.length_map e) |>.toEquiv
    have hpoly : ∀ {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
        listShoelace (poly h₁).pts = listShoelace (poly h₂).pts := fun hu hv _ _ ↦ by
      subst hu hv; rfl
    have hsum : (∑ i : Fin (outer.map e).length,
        listShoelace (poly' (cycleDart hcyc i).adj).pts) =
        ∑ j : Fin outer.length,
          listShoelace (poly (cycleDart hvalid.outerDrawing.cycle j).adj).pts := by
      refine Fintype.sum_equiv eq _ _ fun i ↦ ?_
      have hmod : (i.1 + 1) % (outer.map e).length = (i.1 + 1) % outer.length := by simp
      refine hpoly ?_ ?_ _ _
      · rw [RuptureSite.cycleDart_fst, List.getElem_map, e.symm_apply_apply,
          RuptureSite.cycleDart_fst]
        rfl
      · rw [RuptureSite.cycleDart_snd, List.getElem_map, e.symm_apply_apply,
          RuptureSite.cycleDart_snd]
        exact RuptureSite.list_getElem_eq_of_eq
          (hj := Nat.mod_lt _ hvalid.outerDrawing.cycle.length_pos) hmod
    rw [cycleShoelace_def, hsum]
    exact hcw

end IsoTransport

namespace RuptureSite

variable (S : RuptureSite)

/-- Post-rupture simple graph transported onto `S.vertsFinset : Finset ℕ`. -/
def ruptureGraph : SimpleGraph S.vertsFinset :=
  S.graph.comap S.vertEquivFinset.symm

/-- Graph isomorphism `S.graph ≃g S.ruptureGraph` induced by `S.vertEquivFinset`. -/
def ruptureGraphIso : S.graph ≃g S.ruptureGraph where
  toEquiv := S.vertEquivFinset
  map_rel_iff' := by
    intro a b
    change S.graph.Adj (S.vertEquivFinset.symm (S.vertEquivFinset a))
      (S.vertEquivFinset.symm (S.vertEquivFinset b)) ↔ S.graph.Adj a b
    simp

/-- Post-rupture combinatorial planar map on `S.ruptureGraph`. -/
noncomputable def rupturePlanarMap : PlanarMap S.ruptureGraph :=
  S.planarMap.ofIso S.ruptureGraphIso

/-- Post-rupture outer boundary cycle on `S.vertsFinset`. -/
def ruptureOuter : List S.vertsFinset :=
  S.outerVertList.map S.ruptureGraphIso

theorem ruptureGraph_connected : S.ruptureGraph.Connected :=
  S.ruptureGraphIso.connected_iff.mp S.graph_connected

theorem ruptureGraph_isCubic : S.ruptureGraph.IsCubic := by
  classical
  rw [SimpleGraph.isCubic_iff_encard]
  intro v
  have hreg := SimpleGraph.isCubic_iff_encard.mp S.graph_isCubic (S.ruptureGraphIso.symm v)
  let eqv : S.ruptureGraph.neighborSet v ≃ S.graph.neighborSet (S.ruptureGraphIso.symm v) :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨S.ruptureGraphIso.symm w, by
        rw [mem_neighborSet] at hw ⊢
        exact S.ruptureGraphIso.symm.map_rel_iff.mpr hw⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨S.ruptureGraphIso u, by
        rw [mem_neighborSet] at hu ⊢
        rw [← S.ruptureGraphIso.apply_symm_apply v]
        exact S.ruptureGraphIso.map_rel_iff.mpr hu⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (S.ruptureGraphIso.apply_symm_apply w)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (S.ruptureGraphIso.symm_apply_apply u) }
  rw [Set.encard_congr eqv, hreg]

theorem rupture_realizable :
    ∃ (ν : S.vertsFinset → ℂ)
      (poly : ∀ ⦃u v : S.vertsFinset⦄, S.ruptureGraph.Adj u v → PolygonalPath),
      IsSimpleFoamEmbedding S.ruptureGraph S.rupturePlanarMap S.ruptureOuter ν poly := by
  obtain ⟨ν, poly, hvalid⟩ := S.realizable_on_vertSet
  exact ⟨ν ∘ S.ruptureGraphIso.symm, _, isSimpleFoamEmbedding_ofIso S.ruptureGraphIso hvalid⟩

end RuptureSite

end Papers.arxiv_2101_00966
