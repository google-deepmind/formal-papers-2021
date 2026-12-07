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

public import Papers.arxiv_2101_00966.EdgeRuptureOuter

import PaperLib.Topology.Path.Arc

/-!
# Post-Rupture Polygonal Planar Drawing (`arXiv:2101.00966v2`, §2.3)

Constructs the polygonal edge assignment `RuptureSite.sitePoly` for the post-rupture graph
`S.graph` from a pre-rupture `IsSimpleFoamEmbedding`, proves that it induces a planar drawing
`S.graph.IsPlanarDrawing` and traces the exact same outer cycle `unitSquareBoundary` on
`S.outerVertList`.

## Main declarations

* `RuptureSite.sitePoly`: polygonal edge paths on `S.graph`, concatenating `(u₂, u₀, u₁)` and
  `(v₁, v₀, v₂)`.
* `RuptureSite.site_isPlanarDrawing`: topological planar drawing on `S.VertSet`.
* `RuptureSite.site_cycleCurve_eq`: outer curve equality `cycleCurve ... S.outerVertList = ∂S`.

## Source correspondence

- `manuscript.tex:647-670` (Definition 7 `rupdef2`): edge smoothing geometric paths.
- `manuscript.tex:721-733` (Theorem 1 `closelemma`): topological embedding preservation.
-/

public section

namespace Papers.arxiv_2101_00966

open Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

private lemma polygonalPath_ext_pts {P Q : PolygonalPath} (h : P.pts = Q.pts) : P = Q := by
  cases P; cases Q; simp only [PolygonalPath.mk.injEq]; exact h

private lemma list_getElem_eq_of_eq {α : Type*} {L : List α} {i j : ℕ}
    {hi : i < L.length} {hj : j < L.length} (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

namespace RuptureSite

variable (S : RuptureSite)

/-- Post-rupture polygonal edge path assignment on `S.graph`, concatenating `(u₁, u₀, u₂)` and
`(v₁, v₀, v₂)` on the two smoothed edges. -/
noncomputable def sitePoly
    (poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath)
    ⦃a b : S.VertSet⦄ (hab : S.graph.Adj a b) : PolygonalPath :=
  if h1 : a = S.u1' ∧ b = S.u2' then
    polyAppend (poly (adj_u1OfDart S.𝒢.M S.d).symm) (poly (adj_u2OfDart S.𝒢.M S.d))
  else if h2 : a = S.u2' ∧ b = S.u1' then
    polyReverse
      (polyAppend (poly (adj_u1OfDart S.𝒢.M S.d).symm) (poly (adj_u2OfDart S.𝒢.M S.d)))
  else if h3 : a = S.v1' ∧ b = S.v2' then
    polyAppend (poly (adj_v1OfDart S.𝒢.M S.d).symm) (poly (adj_v2OfDart S.𝒢.M S.d))
  else if h4 : a = S.v2' ∧ b = S.v1' then
    polyReverse
      (polyAppend (poly (adj_v1OfDart S.𝒢.M S.d).symm) (poly (adj_v2OfDart S.𝒢.M S.d)))
  else
    poly (by
      rcases S.graph_adj_iff.mp hab with hadj | ⟨heq, _⟩ | ⟨heq, _⟩
      · exact hadj
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h1 ⟨ha, hb⟩
        · exact h2 ⟨ha, hb⟩
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h3 ⟨ha, hb⟩
        · exact h4 ⟨ha, hb⟩)

theorem sitePoly_u1_u2 (poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath)
    (hab : S.graph.Adj S.u1' S.u2') :
    S.sitePoly poly hab =
      polyAppend (poly (adj_u1OfDart S.𝒢.M S.d).symm) (poly (adj_u2OfDart S.𝒢.M S.d)) := by
  dsimp only [sitePoly]
  rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]

theorem sitePoly_u2_u1 (poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath)
    (hab : S.graph.Adj S.u2' S.u1') :
    S.sitePoly poly hab =
      polyReverse
        (polyAppend (poly (adj_u1OfDart S.𝒢.M S.d).symm) (poly (adj_u2OfDart S.𝒢.M S.d))) := by
  dsimp only [sitePoly]
  rw [dite_eq_right_of_eq_false (eq_false fun h ↦ S.u1'_ne_u2' h.1.symm),
    dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]

theorem sitePoly_v1_v2 (poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath)
    (hab : S.graph.Adj S.v1' S.v2') :
    S.sitePoly poly hab =
      polyAppend (poly (adj_v1OfDart S.𝒢.M S.d).symm) (poly (adj_v2OfDart S.𝒢.M S.d)) := by
  dsimp only [sitePoly]
  rw [dite_eq_right_of_eq_false (eq_false fun h ↦
      S.sym2_u'_ne_sym2_v' (by rw [← h.1, ← h.2])),
    dite_eq_right_of_eq_false (eq_false fun h ↦
      S.sym2_u'_ne_sym2_v' (by rw [← h.1, ← h.2, Sym2.eq_swap])),
    dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]

theorem sitePoly_v2_v1 (poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath)
    (hab : S.graph.Adj S.v2' S.v1') :
    S.sitePoly poly hab =
      polyReverse
        (polyAppend (poly (adj_v1OfDart S.𝒢.M S.d).symm) (poly (adj_v2OfDart S.𝒢.M S.d))) := by
  dsimp only [sitePoly]
  rw [dite_eq_right_of_eq_false (eq_false fun h ↦
      S.sym2_u'_ne_sym2_v' (by rw [← h.1, ← h.2, Sym2.eq_swap])),
    dite_eq_right_of_eq_false (eq_false fun h ↦
      S.sym2_u'_ne_sym2_v' (by rw [← h.1, ← h.2])),
    dite_eq_right_of_eq_false (eq_false fun h ↦ S.v1'_ne_v2' h.1.symm),
    dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]

theorem sitePoly_old (poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath)
    {a b : S.VertSet} (hab : S.graph.Adj a b) (hG : S.𝒢.G.Adj a.1 b.1) :
    S.sitePoly poly hab = poly hG := by
  dsimp only [sitePoly]
  split_ifs with h1 h2 h3 h4
  · exact (S.not_adj_u1_u2 (h1.1 ▸ h1.2 ▸ hG)).elim
  · exact (S.not_adj_u1_u2 (h2.1 ▸ h2.2 ▸ hG).symm).elim
  · exact (S.not_adj_v1_v2 (h3.1 ▸ h3.2 ▸ hG)).elim
  · exact (S.not_adj_v1_v2 (h4.1 ▸ h4.2 ▸ hG).symm).elim
  · rfl

theorem sitePoly_pts_u2_u1 {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    (hab : S.graph.Adj S.u2' S.u1') :
    (S.sitePoly poly hab).pts =
      (polyAppend (poly (adj_u2OfDart S.𝒢.M S.d).symm)
        (poly (adj_u1OfDart S.𝒢.M S.d))).pts := by
  rw [S.sitePoly_u2_u1 poly hab, polyReverse_polyAppend
    (by rw [hvalid.poly_finish, hvalid.poly_start])]
  simp only [polyAppend_pts, polyReverse_pts, ← hvalid.poly_symm]

theorem sitePoly_pts_v2_v1 {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    (hab : S.graph.Adj S.v2' S.v1') :
    (S.sitePoly poly hab).pts =
      (polyAppend (poly (adj_v2OfDart S.𝒢.M S.d).symm)
        (poly (adj_v1OfDart S.𝒢.M S.d))).pts := by
  rw [S.sitePoly_v2_v1 poly hab, polyReverse_polyAppend
    (by rw [hvalid.poly_finish, hvalid.poly_start])]
  simp only [polyAppend_pts, polyReverse_pts, ← hvalid.poly_symm]

theorem sitePoly_start {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    ⦃a b : S.VertSet⦄ (hab : S.graph.Adj a b) :
    (S.sitePoly poly hab).start = ν a.1 := by
  dsimp only [sitePoly]
  split_ifs with h1 h2 h3 h4
  · rw [start_polyAppend, hvalid.poly_start, h1.1, S.u1'_val]
  · rw [start_polyReverse, finish_polyAppend, hvalid.poly_finish, h2.1, S.u2'_val]
  · rw [start_polyAppend, hvalid.poly_start, h3.1, S.v1'_val]
  · rw [start_polyReverse, finish_polyAppend, hvalid.poly_finish, h4.1, S.v2'_val]
  · exact hvalid.poly_start _

theorem sitePoly_finish {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    ⦃a b : S.VertSet⦄ (hab : S.graph.Adj a b) :
    (S.sitePoly poly hab).finish = ν b.1 := by
  dsimp only [sitePoly]
  split_ifs with h1 h2 h3 h4
  · rw [finish_polyAppend, hvalid.poly_finish, h1.2, S.u2'_val]
  · rw [finish_polyReverse, start_polyAppend, hvalid.poly_start, h2.2, S.u1'_val]
  · rw [finish_polyAppend, hvalid.poly_finish, h3.2, S.v2'_val]
  · rw [finish_polyReverse, start_polyAppend, hvalid.poly_start, h4.2, S.v1'_val]
  · exact hvalid.poly_finish _

theorem sitePoly_simple {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    ⦃a b : S.VertSet⦄ (hab : S.graph.Adj a b) :
    (S.sitePoly poly hab).IsSimple := by
  have hdraw := hvalid.outerDrawing.drawing
  have hu : (poly (adj_u1OfDart S.𝒢.M S.d).symm).trace ∩ (poly (adj_u2OfDart S.𝒢.M S.d)).trace =
      {(poly (adj_u1OfDart S.𝒢.M S.d).symm).finish} := by
    rw [← range_polyEdgePath poly hvalid.poly_start hvalid.poly_finish,
      ← range_polyEdgePath poly hvalid.poly_start hvalid.poly_finish,
      hvalid.poly_finish]
    exact hdraw.range_inter_eq_singleton _ _ (u1OfDart_ne_u2OfDart S.𝒢.cubic S.𝒢.M S.d)
  have hv : (poly (adj_v1OfDart S.𝒢.M S.d).symm).trace ∩ (poly (adj_v2OfDart S.𝒢.M S.d)).trace =
      {(poly (adj_v1OfDart S.𝒢.M S.d).symm).finish} := by
    rw [← range_polyEdgePath poly hvalid.poly_start hvalid.poly_finish,
      ← range_polyEdgePath poly hvalid.poly_start hvalid.poly_finish,
      hvalid.poly_finish]
    exact hdraw.range_inter_eq_singleton _ _ (v1OfDart_ne_v2OfDart S.𝒢.cubic S.𝒢.M S.d)
  have hsu : (polyAppend (poly (adj_u1OfDart S.𝒢.M S.d).symm)
      (poly (adj_u2OfDart S.𝒢.M S.d))).IsSimple :=
    isSimple_polyAppend (hvalid.poly_simple _) (hvalid.poly_simple _)
      (by rw [hvalid.poly_finish, hvalid.poly_start]) hu
  have hsv : (polyAppend (poly (adj_v1OfDart S.𝒢.M S.d).symm)
      (poly (adj_v2OfDart S.𝒢.M S.d))).IsSimple :=
    isSimple_polyAppend (hvalid.poly_simple _) (hvalid.poly_simple _)
      (by rw [hvalid.poly_finish, hvalid.poly_start]) hv
  dsimp only [sitePoly]
  split_ifs
  · exact hsu
  · exact isSimple_polyReverse hsu
  · exact hsv
  · exact isSimple_polyReverse hsv
  · exact hvalid.poly_simple _

theorem sitePoly_symm {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    ⦃a b : S.VertSet⦄ (hab : S.graph.Adj a b) :
    (S.sitePoly poly hab.symm).pts = (S.sitePoly poly hab).pts.reverse := by
  by_cases h12 : s(a, b) = s(S.u1', S.u2')
  · rcases Sym2.eq_iff.mp h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [S.sitePoly_u2_u1 poly hab.symm, S.sitePoly_u1_u2 poly hab, polyReverse_pts]
    · rw [S.sitePoly_u1_u2 poly hab.symm, S.sitePoly_u2_u1 poly hab, polyReverse_pts,
        List.reverse_reverse]
  · by_cases h34 : s(a, b) = s(S.v1', S.v2')
    · rcases Sym2.eq_iff.mp h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [S.sitePoly_v2_v1 poly hab.symm, S.sitePoly_v1_v2 poly hab, polyReverse_pts]
      · rw [S.sitePoly_v1_v2 poly hab.symm, S.sitePoly_v2_v1 poly hab, polyReverse_pts,
          List.reverse_reverse]
    · have hG : S.𝒢.G.Adj a.1 b.1 := by
        rcases S.graph_adj_iff.mp hab with hadj | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact hadj
        · exact (h12 heq).elim
        · exact (h34 heq).elim
      rw [S.sitePoly_old poly hab.symm hG.symm, S.sitePoly_old poly hab hG, hvalid.poly_symm]

theorem sitePoly_trace_u {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    {a b : S.VertSet} (hab : S.graph.Adj a b) (heq : s(a, b) = s(S.u1', S.u2')) :
    (S.sitePoly poly hab).trace =
      (poly (adj_u1OfDart S.𝒢.M S.d).symm).trace ∪ (poly (adj_u2OfDart S.𝒢.M S.d)).trace := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.sitePoly_u1_u2 poly hab, trace_polyAppend (by rw [hvalid.poly_finish, hvalid.poly_start])]
  · rw [S.sitePoly_u2_u1 poly hab, trace_polyReverse,
      trace_polyAppend (by rw [hvalid.poly_finish, hvalid.poly_start])]

theorem sitePoly_trace_v {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    {a b : S.VertSet} (hab : S.graph.Adj a b) (heq : s(a, b) = s(S.v1', S.v2')) :
    (S.sitePoly poly hab).trace =
      (poly (adj_v1OfDart S.𝒢.M S.d).symm).trace ∪ (poly (adj_v2OfDart S.𝒢.M S.d)).trace := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.sitePoly_v1_v2 poly hab, trace_polyAppend (by rw [hvalid.poly_finish, hvalid.poly_start])]
  · rw [S.sitePoly_v2_v1 poly hab, trace_polyReverse,
      trace_polyAppend (by rw [hvalid.poly_finish, hvalid.poly_start])]

private lemma image_Ioo_eq_of_range_eq {x y x' y' : ℂ} {p : _root_.Path x y}
    {q : _root_.Path x' y'} (hp : Injective p) (hq : Injective q)
    (hx : x = x') (hy : y = y') (hr : range p = range q) :
    p '' Ioo (0 : I) 1 = q '' Ioo (0 : I) 1 := by
  subst hx; subst hy
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hp,
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hq, hr]

private lemma image_Ioo_eq_of_symm_range_eq {x y x' y' : ℂ} {p : _root_.Path x y}
    {q : _root_.Path x' y'} (hp : Injective p) (hq : Injective q)
    (hx : x = y') (hy : y = x') (hr : range p = range q) :
    p '' Ioo (0 : I) 1 = q '' Ioo (0 : I) 1 := by
  subst hx; subst hy
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hp,
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hq, hr, pair_comm]

private lemma siteEdge_image_Ioo {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly)
    ⦃a b : S.VertSet⦄ (hab : S.graph.Adj a b) :
    let γ' := polyEdgePath (S.sitePoly poly) (S.sitePoly_start hvalid) (S.sitePoly_finish hvalid)
    let γ := polyEdgePath poly hvalid.poly_start hvalid.poly_finish
    (∀ hG : S.𝒢.G.Adj a.1 b.1, γ' hab '' Ioo (0 : I) 1 = γ hG '' Ioo (0 : I) 1) ∧
    (s(a, b) = s(S.u1', S.u2') →
      γ' hab '' Ioo (0 : I) 1 =
        (γ (adj_u1OfDart S.𝒢.M S.d).symm '' Ioo (0 : I) 1) ∪ {ν S.d.fst} ∪
          (γ (adj_u2OfDart S.𝒢.M S.d) '' Ioo (0 : I) 1)) ∧
    (s(a, b) = s(S.v1', S.v2') →
      γ' hab '' Ioo (0 : I) 1 =
        (γ (adj_v1OfDart S.𝒢.M S.d).symm '' Ioo (0 : I) 1) ∪ {ν S.d.snd} ∪
          (γ (adj_v2OfDart S.𝒢.M S.d) '' Ioo (0 : I) 1)) := by
  intro γ' γ
  have hdraw := hvalid.outerDrawing.drawing
  have hp_inj := injective_polyEdgePath (S.sitePoly poly) (S.sitePoly_start hvalid)
    (S.sitePoly_finish hvalid) (S.sitePoly_simple hvalid) hab
  refine ⟨fun hG ↦ image_Ioo_eq_of_range_eq hp_inj (hdraw.injective_arc hG) rfl rfl (by
      rw [range_polyEdgePath, range_polyEdgePath, S.sitePoly_old poly hab hG]),
    fun heq ↦ ?_, fun heq ↦ ?_⟩
  · let hq : _root_.Path (ν (u1OfDart S.𝒢.M S.d)) (ν (u2OfDart S.𝒢.M S.d)) :=
      (polyEdgePath poly hvalid.poly_start hvalid.poly_finish
        (adj_u1OfDart S.𝒢.M S.d).symm).trans
      (polyEdgePath poly hvalid.poly_start hvalid.poly_finish (adj_u2OfDart S.𝒢.M S.d))
    have hq_inj : Injective hq :=
      hdraw.injective_trans_of_ne _ _ (u1OfDart_ne_u2OfDart S.𝒢.cubic S.𝒢.M S.d)
    have hr : range (γ' hab) = range hq := by
      dsimp only [hq]
      rw [range_polyEdgePath, S.sitePoly_trace_u hvalid hab heq, _root_.Path.trans_range,
        range_polyEdgePath, range_polyEdgePath]
    have hioo : γ' hab '' Ioo (0 : I) 1 = hq '' Ioo (0 : I) 1 := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact image_Ioo_eq_of_range_eq hp_inj hq_inj (congrArg ν S.u1'_val)
          (congrArg ν S.u2'_val) hr
      · exact image_Ioo_eq_of_symm_range_eq hp_inj hq_inj (congrArg ν S.u2'_val)
          (congrArg ν S.u1'_val) hr
    exact hioo.trans (hdraw.image_Ioo_trans_of_ne _ _ (u1OfDart_ne_u2OfDart S.𝒢.cubic S.𝒢.M S.d))
  · let hq : _root_.Path (ν (v1OfDart S.𝒢.M S.d)) (ν (v2OfDart S.𝒢.M S.d)) :=
      (polyEdgePath poly hvalid.poly_start hvalid.poly_finish
        (adj_v1OfDart S.𝒢.M S.d).symm).trans
      (polyEdgePath poly hvalid.poly_start hvalid.poly_finish (adj_v2OfDart S.𝒢.M S.d))
    have hq_inj : Injective hq :=
      hdraw.injective_trans_of_ne _ _ (v1OfDart_ne_v2OfDart S.𝒢.cubic S.𝒢.M S.d)
    have hr : range (γ' hab) = range hq := by
      dsimp only [hq]
      rw [range_polyEdgePath, S.sitePoly_trace_v hvalid hab heq, _root_.Path.trans_range,
        range_polyEdgePath, range_polyEdgePath]
    have hioo : γ' hab '' Ioo (0 : I) 1 = hq '' Ioo (0 : I) 1 := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact image_Ioo_eq_of_range_eq hp_inj hq_inj (congrArg ν S.v1'_val)
          (congrArg ν S.v2'_val) hr
      · exact image_Ioo_eq_of_symm_range_eq hp_inj hq_inj (congrArg ν S.v2'_val)
          (congrArg ν S.v1'_val) hr
    exact hioo.trans (hdraw.image_Ioo_trans_of_ne _ _ (v1OfDart_ne_v2OfDart S.𝒢.cubic S.𝒢.M S.d))

theorem site_isPlanarDrawing {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly) :
    S.graph.IsPlanarDrawing (ν ∘ Subtype.val)
      (polyEdgePath (S.sitePoly poly) (S.sitePoly_start hvalid) (S.sitePoly_finish hvalid)) := by
  have hdraw := hvalid.outerDrawing.drawing
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨hdraw.injective_vertex.comp Subtype.val_injective,
    fun a b hab ↦ injective_polyEdgePath _ _ _ (S.sitePoly_simple hvalid) hab,
    fun a b hab ↦ by
      rw [range_polyEdgePath, range_polyEdgePath, ← trace_polyReverse (S.sitePoly poly hab)]
      congr 1; apply polygonalPath_ext_pts; rw [polyReverse_pts, S.sitePoly_symm hvalid hab],
    ?_, ?_⟩
  · intro a b hab w hw
    rcases S.graph_adj_iff.mp hab with hG | ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [(S.siteEdge_image_Ioo hvalid hab).1 hG] at hw
      exact hdraw.vertex_notMem_image_Ioo hG w.1 hw
    · rw [(S.siteEdge_image_Ioo hvalid hab).2.1 heq] at hw
      rcases hw with (h1 | h2) | h3
      · exact hdraw.vertex_notMem_image_Ioo _ w.1 h1
      · exact w.2.1 (hdraw.injective_vertex (mem_singleton_iff.mp h2))
      · exact hdraw.vertex_notMem_image_Ioo _ w.1 h3
    · rw [(S.siteEdge_image_Ioo hvalid hab).2.2 heq] at hw
      rcases hw with (h1 | h2) | h3
      · exact hdraw.vertex_notMem_image_Ioo _ w.1 h1
      · exact w.2.2 (hdraw.injective_vertex (mem_singleton_iff.mp h2))
      · exact hdraw.vertex_notMem_image_Ioo _ w.1 h3
  · intro a b c d hab hcd hne
    have hne_u_old : ∀ {x y : S.VertSet}, S.𝒢.G.Adj x.1 y.1 →
        s(x.1, y.1) ≠ s(S.u1'.1, S.d.fst) ∧ s(x.1, y.1) ≠ s(S.d.fst, S.u2'.1) := by
      intro x y _
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact y.2.1 h2
        · exact x.2.1 h1
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact x.2.1 h1
        · exact y.2.1 h2
    have hne_v_old : ∀ {x y : S.VertSet}, S.𝒢.G.Adj x.1 y.1 →
        s(x.1, y.1) ≠ s(S.v1'.1, S.d.snd) ∧ s(x.1, y.1) ≠ s(S.d.snd, S.v2'.1) := by
      intro x y _
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact y.2.2 h2
        · exact x.2.2 h1
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact x.2.2 h1
        · exact y.2.2 h2
    have hne1 : s(u1OfDart S.𝒢.M S.d, S.d.fst) ≠ s(v1OfDart S.𝒢.M S.d, S.d.snd) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact S.d.adj.ne h2
      · exact S.u1'.2.2 (S.u1'_val.trans h1)
    have hne2 : s(u1OfDart S.𝒢.M S.d, S.d.fst) ≠ s(S.d.snd, v2OfDart S.𝒢.M S.d) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact S.u1'.2.2 (S.u1'_val.trans h1)
      · exact S.d.adj.ne h2
    have hne3 : s(S.d.fst, u2OfDart S.𝒢.M S.d) ≠ s(v1OfDart S.𝒢.M S.d, S.d.snd) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact S.v1'.2.1 (S.v1'_val.trans h1.symm)
      · exact S.d.adj.ne h1
    have hne4 : s(S.d.fst, u2OfDart S.𝒢.M S.d) ≠ s(S.d.snd, v2OfDart S.𝒢.M S.d) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact S.d.adj.ne h1
      · exact S.u2'.2.2 (S.u2'_val.trans h2)
    have hdisj_uv : Disjoint
        ((polyEdgePath poly hvalid.poly_start hvalid.poly_finish
            (adj_u1OfDart S.𝒢.M S.d).symm '' Ioo (0 : I) 1) ∪ {ν S.d.fst} ∪
          (polyEdgePath poly hvalid.poly_start hvalid.poly_finish
            (adj_u2OfDart S.𝒢.M S.d) '' Ioo (0 : I) 1))
        ((polyEdgePath poly hvalid.poly_start hvalid.poly_finish
            (adj_v1OfDart S.𝒢.M S.d).symm '' Ioo (0 : I) 1) ∪ {ν S.d.snd} ∪
          (polyEdgePath poly hvalid.poly_start hvalid.poly_finish
            (adj_v2OfDart S.𝒢.M S.d) '' Ioo (0 : I) 1)) := by
      have hdL1 : Disjoint
          (polyEdgePath poly hvalid.poly_start hvalid.poly_finish
              (adj_u1OfDart S.𝒢.M S.d).symm '' Ioo (0 : I) 1 ∪ {ν S.d.fst})
          (polyEdgePath poly hvalid.poly_start hvalid.poly_finish
              (adj_v1OfDart S.𝒢.M S.d).symm '' Ioo (0 : I) 1 ∪ {ν S.d.snd} ∪
            polyEdgePath poly hvalid.poly_start hvalid.poly_finish
              (adj_v2OfDart S.𝒢.M S.d) '' Ioo (0 : I) 1) := by
        refine Disjoint.union_left ?_ ?_
        · exact ((hdraw.disjoint_image_Ioo _ _ hne1).union_right
            (disjoint_singleton_right.mpr (hdraw.vertex_notMem_image_Ioo _ _))).union_right
            (hdraw.disjoint_image_Ioo _ _ hne2)
        · exact ((disjoint_singleton_left.mpr (hdraw.vertex_notMem_image_Ioo _ _)).union_right
            (disjoint_singleton.mpr (hdraw.injective_vertex.ne S.d.adj.ne))).union_right
            (disjoint_singleton_left.mpr (hdraw.vertex_notMem_image_Ioo _ _))
      refine Disjoint.union_left hdL1 ?_
      exact ((hdraw.disjoint_image_Ioo _ _ hne3).union_right
        (disjoint_singleton_right.mpr (hdraw.vertex_notMem_image_Ioo _ _))).union_right
        (hdraw.disjoint_image_Ioo _ _ hne4)
    rcases S.graph_adj_iff.mp hab with hG1 | ⟨heq1, _⟩ | ⟨heq1, _⟩
    · rw [(S.siteEdge_image_Ioo hvalid hab).1 hG1]
      rcases S.graph_adj_iff.mp hcd with hG2 | ⟨heq2, _⟩ | ⟨heq2, _⟩
      · rw [(S.siteEdge_image_Ioo hvalid hcd).1 hG2]
        refine hdraw.disjoint_image_Ioo hG1 hG2 fun h ↦ hne ?_
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Subtype.ext h1, Subtype.ext h2]
        · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
      · rw [(S.siteEdge_image_Ioo hvalid hcd).2.1 heq2]
        have ⟨hn1, hn2⟩ := hne_u_old hG1
        rw [S.u1'_val] at hn1; rw [S.u2'_val] at hn2
        exact ((hdraw.disjoint_image_Ioo hG1 _ hn1).union_right
          (disjoint_singleton_right.mpr (hdraw.vertex_notMem_image_Ioo hG1 _))).union_right
          (hdraw.disjoint_image_Ioo hG1 _ hn2)
      · rw [(S.siteEdge_image_Ioo hvalid hcd).2.2 heq2]
        have ⟨hn1, hn2⟩ := hne_v_old hG1
        rw [S.v1'_val] at hn1; rw [S.v2'_val] at hn2
        exact ((hdraw.disjoint_image_Ioo hG1 _ hn1).union_right
          (disjoint_singleton_right.mpr (hdraw.vertex_notMem_image_Ioo hG1 _))).union_right
          (hdraw.disjoint_image_Ioo hG1 _ hn2)
    · rw [(S.siteEdge_image_Ioo hvalid hab).2.1 heq1]
      rcases S.graph_adj_iff.mp hcd with hG2 | ⟨heq2, _⟩ | ⟨heq2, _⟩
      · rw [(S.siteEdge_image_Ioo hvalid hcd).1 hG2]
        have ⟨hn1, hn2⟩ := hne_u_old hG2
        rw [S.u1'_val] at hn1; rw [S.u2'_val] at hn2
        exact ((hdraw.disjoint_image_Ioo _ hG2 hn1.symm).union_left
          (disjoint_singleton_left.mpr (hdraw.vertex_notMem_image_Ioo hG2 _))).union_left
          (hdraw.disjoint_image_Ioo _ hG2 hn2.symm)
      · exact (hne (heq1.trans heq2.symm)).elim
      · rw [(S.siteEdge_image_Ioo hvalid hcd).2.2 heq2]
        exact hdisj_uv
    · rw [(S.siteEdge_image_Ioo hvalid hab).2.2 heq1]
      rcases S.graph_adj_iff.mp hcd with hG2 | ⟨heq2, _⟩ | ⟨heq2, _⟩
      · rw [(S.siteEdge_image_Ioo hvalid hcd).1 hG2]
        have ⟨hn1, hn2⟩ := hne_v_old hG2
        rw [S.v1'_val] at hn1; rw [S.v2'_val] at hn2
        exact ((hdraw.disjoint_image_Ioo _ hG2 hn1.symm).union_left
          (disjoint_singleton_left.mpr (hdraw.vertex_notMem_image_Ioo hG2 _))).union_left
          (hdraw.disjoint_image_Ioo _ hG2 hn2.symm)
      · rw [(S.siteEdge_image_Ioo hvalid hcd).2.1 heq2]
        exact hdisj_uv.symm
      · exact (hne (heq1.trans heq2.symm)).elim

private lemma d_not_outerFace : Quotient.mk _ S.d ≠ S.𝒢.outerFace := by
  intro heq
  have hmem := S.rupturable.notMem_cycleEdgeSet_outer
  obtain ⟨i, hi⟩ := (S.𝒢.eq_outerFace_iff S.d).mp heq
  have hcd := congrArg (fun x : S.𝒢.G.Dart ↦ s(x.fst, x.snd)) hi
  rw [cycleDart_def] at hcd
  dsimp only at hcd
  exact hmem ⟨i.1, i.2, hcd⟩

private lemma d_symm_not_outerFace : Quotient.mk _ S.d.symm ≠ S.𝒢.outerFace := by
  intro heq
  have hmem := S.rupturable.notMem_cycleEdgeSet_outer
  obtain ⟨i, hi⟩ := (S.𝒢.eq_outerFace_iff S.d.symm).mp heq
  have hcd := congrArg (fun x : S.𝒢.G.Dart ↦ s(x.fst, x.snd)) hi
  rw [cycleDart_def] at hcd
  change s(S.d.snd, S.d.fst) = s(S.𝒢.outer[i.1], S.𝒢.outer[(i.1 + 1) % S.𝒢.outer.length]'
    (Nat.mod_lt _ S.𝒢.outerCycle.length_pos)) at hcd
  exact hmem ⟨i.1, i.2, Sym2.eq_swap.trans hcd⟩

private lemma outer_step_u0 (hu : S.d.fst ∈ S.𝒢.outer) :
    ∃ (i j : Fin S.𝒢.outer.length), (i.1 + 1) % S.𝒢.outer.length = j.1 ∧
      S.𝒢.outer[i.1] = S.u2'.1 ∧ S.𝒢.outer[j.1] = S.d.fst ∧
      S.𝒢.outer[(j.1 + 1) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) =
        S.u1'.1 := by
  obtain ⟨i, j, hij, hci, hcj⟩ :=
    outer_neighbors_of_dart hu S.d_not_outerFace S.d_symm_not_outerFace
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) hci
    simpa only [cycleDart_def, S.u2'_val] using h
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) hcj
    rw [cycleDart_def] at h
    simpa only [show (S.𝒢.M.rot⁻¹ S.d).fst = S.d.fst from
      by simpa using (S.𝒢.M.rot_fst (S.𝒢.M.rot⁻¹ S.d)).symm] using h
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) hcj
    simpa only [cycleDart_def, S.u1'_val, u1OfDart_def] using h

private lemma outer_step_v0 (hv : S.d.snd ∈ S.𝒢.outer) :
    ∃ (i j : Fin S.𝒢.outer.length), (i.1 + 1) % S.𝒢.outer.length = j.1 ∧
      S.𝒢.outer[i.1] = S.v1'.1 ∧ S.𝒢.outer[j.1] = S.d.snd ∧
      S.𝒢.outer[(j.1 + 1) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) =
        S.v2'.1 := by
  obtain ⟨i, j, hij, hci, hcj⟩ :=
    outer_neighbors_of_dart (e₀ := S.d.symm) hv S.d_symm_not_outerFace
      (by simpa only [Dart.symm_symm] using S.d_not_outerFace)
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) hci
    simpa only [cycleDart_def, S.v1'_val, v1OfDart_def, u2OfDart_def] using h
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) hcj
    rw [cycleDart_def] at h
    simpa only [show (S.𝒢.M.rot⁻¹ S.d.symm).fst = S.d.snd from
      by simpa using (S.𝒢.M.rot_fst (S.𝒢.M.rot⁻¹ S.d.symm)).symm] using h
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) hcj
    simpa only [cycleDart_def, S.v2'_val, v2OfDart_def] using h

theorem site_cycleCurve_eq {ν : S.𝒢.verts → ℂ}
    {poly : ∀ ⦃u v : S.𝒢.verts⦄, S.𝒢.G.Adj u v → PolygonalPath}
    (hvalid : IsSimpleFoamEmbedding S.𝒢.G S.𝒢.M S.𝒢.outer ν poly) :
    ChenYuPlanar.cycleCurve (ν ∘ Subtype.val)
        (polyEdgePath (S.sitePoly poly) (S.sitePoly_start hvalid) (S.sitePoly_finish hvalid))
        S.outerVertList = unitSquareBoundary := by
  rw [← hvalid.outerCurve_eq]
  have htrace_symm : ∀ {u v : S.𝒢.verts} (h : S.𝒢.G.Adj u v),
      (poly h.symm).trace = (poly h).trace := fun h ↦ by
    rw [← trace_polyReverse (poly h)]; congr 1; apply polygonalPath_ext_pts
    rw [polyReverse_pts, hvalid.poly_symm]
  have trace_eq_of_adj : ∀ {a₁ b₁ a₂ b₂ : S.𝒢.verts}
      (h₁ : S.𝒢.G.Adj a₁ b₁) (h₂ : S.𝒢.G.Adj a₂ b₂),
      a₁ = a₂ → b₁ = b₂ → (poly h₁).trace = (poly h₂).trace := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ rfl rfl; rfl
  ext z
  simp only [ChenYuPlanar.mem_cycleCurve_iff]
  constructor
  · rintro ⟨a, b, hab, ⟨idx, hidx, heq⟩, hz⟩
    rw [range_polyEdgePath] at hz
    rcases S.outerVertList_step_cases ⟨idx, hidx⟩ with ⟨k, hka, h1 | h2 | h3⟩
    · have hadj_k : S.𝒢.G.Adj a.1 b.1 := by
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact h1.2
        · rw [ha, hb]; exact h1.2.symm
      have he_k : s(a.1, b.1) ∈ ChenYuPlanar.cycleEdgeSet S.𝒢.outer := by
        refine ⟨k.1, k.2, ?_⟩
        rw [hka, h1.1]
        simpa only [Sym2.map_mk] using congrArg (Sym2.map Subtype.val) heq
      rw [S.sitePoly_old poly hab hadj_k] at hz
      exact ⟨a.1, b.1, hadj_k, he_k, (range_polyEdgePath _ _ _ hadj_k).symm ▸ hz⟩
    · rcases h2 with ⟨hk1, ha, hb, hk2⟩
      have heq' : s(a, b) = s(S.u1', S.u2') := by rw [heq, ha, hb, Sym2.eq_swap]
      rw [S.sitePoly_trace_u hvalid hab heq'] at hz
      rcases hz with hz1 | hz2
      · refine ⟨S.d.fst, u1OfDart S.𝒢.M S.d, adj_u1OfDart S.𝒢.M S.d,
          ⟨(k.1 + 1) % S.𝒢.outer.length, Nat.mod_lt _ S.𝒢.outerCycle.length_pos, ?_⟩,
          (range_polyEdgePath _ _ _ _).symm ▸ (htrace_symm _ ▸ hz1)⟩
        have hk12 : ((k.1 + 1) % S.𝒢.outer.length + 1) % S.𝒢.outer.length =
            (k.1 + 2) % S.𝒢.outer.length := Nat.mod_add_mod _ _ _
        simp only [hk1]
        have hstep : S.𝒢.outer[((k.1 + 1) % S.𝒢.outer.length + 1) % S.𝒢.outer.length]'(Nat.mod_lt _
            S.𝒢.outerCycle.length_pos) = u1OfDart S.𝒢.M S.d := by
          rw [list_getElem_eq_of_eq (hj := Nat.mod_lt _ S.𝒢.outerCycle.length_pos) hk12, hk2]
          exact (congrArg Subtype.val (by simpa using hb)).trans S.u1'_val
        rw [hstep]
      · refine ⟨u2OfDart S.𝒢.M S.d, S.d.fst, (adj_u2OfDart S.𝒢.M S.d).symm,
          ⟨k.1, k.2, ?_⟩, (range_polyEdgePath _ _ _ _).symm ▸ (htrace_symm _ ▸ hz2)⟩
        rw [hka, hk1, ha, S.u2'_val, Sym2.eq_swap]
    · rcases h3 with ⟨hk1, ha, hb, hk2⟩
      have heq' : s(a, b) = s(S.v1', S.v2') := by rw [heq, ha, hb]
      rw [S.sitePoly_trace_v hvalid hab heq'] at hz
      rcases hz with hz1 | hz2
      · refine ⟨v1OfDart S.𝒢.M S.d, S.d.snd, (adj_v1OfDart S.𝒢.M S.d).symm,
          ⟨k.1, k.2, ?_⟩, (range_polyEdgePath _ _ _ _).symm ▸ hz1⟩
        rw [hka, hk1, ha, S.v1'_val]
      · refine ⟨S.d.snd, v2OfDart S.𝒢.M S.d, adj_v2OfDart S.𝒢.M S.d,
          ⟨(k.1 + 1) % S.𝒢.outer.length, Nat.mod_lt _ S.𝒢.outerCycle.length_pos, ?_⟩,
          (range_polyEdgePath _ _ _ _).symm ▸ hz2⟩
        have hk12 : ((k.1 + 1) % S.𝒢.outer.length + 1) % S.𝒢.outer.length =
            (k.1 + 2) % S.𝒢.outer.length := Nat.mod_add_mod _ _ _
        simp only [hk1]
        have hstep : S.𝒢.outer[((k.1 + 1) % S.𝒢.outer.length + 1) % S.𝒢.outer.length]'(Nat.mod_lt _
            S.𝒢.outerCycle.length_pos) = v2OfDart S.𝒢.M S.d := by
          rw [list_getElem_eq_of_eq (hj := Nat.mod_lt _ S.𝒢.outerCycle.length_pos) hk12, hk2]
          exact (congrArg Subtype.val (by simpa using hb)).trans S.v2'_val
        rw [hstep]
  · rintro ⟨u, v, huv, ⟨k, hk, heq⟩, hz⟩
    let k1 := (k + 1) % S.𝒢.outer.length
    have hk1 : k1 < S.𝒢.outer.length := Nat.mod_lt _ S.𝒢.outerCycle.length_pos
    let x := S.𝒢.outer[k]
    let y := S.𝒢.outer[k1]
    have hxy : S.𝒢.G.Adj x y := S.𝒢.outerCycle.2.2 k hk
    have hzx : z ∈ (poly hxy).trace := by
      rw [range_polyEdgePath] at hz
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · exact htrace_symm hxy ▸ hz
    have find_idx : ∀ (w : S.VertSet), w.1 ∈ S.𝒢.outer →
        ∃ idx : Fin S.outerVertList.length, S.outerVertList[idx.1] = w := fun w hw ↦ by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((S.mem_outerVertList_iff w).mpr hw)
      exact ⟨⟨i, hi⟩, he⟩
    by_cases hx_s : x ≠ S.d.fst ∧ x ≠ S.d.snd
    · let x' : S.VertSet := ⟨x, hx_s⟩
      obtain ⟨idx, hidx⟩ := find_idx x' (List.getElem_mem hk)
      rcases S.outerVertList_step_cases idx with ⟨k', hk', h1 | h2 | h3⟩
      · have hk_eq : k' = ⟨k, hk⟩ := Fin.ext ((List.Nodup.getElem_inj_iff
          S.𝒢.outerCycle.1).mp (hk'.trans (congrArg Subtype.val hidx)))
        subst hk_eq
        let b := S.outerVertList[(idx.1 + 1) % S.outerVertList.length]'
          (Nat.mod_lt _ (by have := S.three_le_outerVertList_length; omega))
        have hadj : S.𝒢.G.Adj x'.1 b.1 := by simpa only [hidx] using h1.2
        have hab' : S.graph.Adj x' b := S.graph_adj_iff.mpr (Or.inl hadj)
        refine ⟨x', b, hab', ⟨idx.1, idx.2, by rw [hidx]⟩, ?_⟩
        rw [range_polyEdgePath, S.sitePoly_old poly hab' hadj]
        have hbx : b.1 = y := h1.1.symm
        exact (trace_eq_of_adj hxy hadj rfl hbx.symm) ▸ hzx
      · rcases h2 with ⟨hk1', hu2, hu1, _⟩
        have hk_eq : k' = ⟨k, hk⟩ := Fin.ext ((List.Nodup.getElem_inj_iff
          S.𝒢.outerCycle.1).mp (hk'.trans (congrArg Subtype.val hidx)))
        subst hk_eq
        have hab' : S.graph.Adj S.u2' S.u1' :=
          S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))
        refine ⟨S.u2', S.u1', hab', ⟨idx.1, idx.2, by rw [← hu2, ← hu1]⟩, ?_⟩
        rw [range_polyEdgePath, S.sitePoly_trace_u hvalid hab' Sym2.eq_swap]
        have hxeq : x = u2OfDart S.𝒢.M S.d := (congrArg Subtype.val (hidx.symm.trans hu2)).trans
          S.u2'_val
        have hyeq : y = S.d.fst := hk1'
        refine Or.inr (htrace_symm (adj_u2OfDart S.𝒢.M S.d) ▸
          (trace_eq_of_adj hxy (adj_u2OfDart S.𝒢.M S.d).symm hxeq hyeq ▸ hzx))
      · rcases h3 with ⟨hk1', hv1, hv2, _⟩
        have hk_eq : k' = ⟨k, hk⟩ := Fin.ext ((List.Nodup.getElem_inj_iff
          S.𝒢.outerCycle.1).mp (hk'.trans (congrArg Subtype.val hidx)))
        subst hk_eq
        have hab' : S.graph.Adj S.v1' S.v2' :=
          S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))
        refine ⟨S.v1', S.v2', hab', ⟨idx.1, idx.2, by rw [← hv1, ← hv2]⟩, ?_⟩
        rw [range_polyEdgePath, S.sitePoly_trace_v hvalid hab' rfl]
        have hxeq : x = v1OfDart S.𝒢.M S.d := (congrArg Subtype.val (hidx.symm.trans hv1)).trans
          S.v1'_val
        have hyeq : y = S.d.snd := hk1'
        exact Or.inl (trace_eq_of_adj hxy (adj_v1OfDart S.𝒢.M S.d).symm hxeq hyeq ▸ hzx)
    · have hx_not : x = S.d.fst ∨ x = S.d.snd := by tauto
      rcases hx_not with hxu | hxv
      · obtain ⟨iu, ju, hiju, hiu, hju, hju1⟩ := S.outer_step_u0 (hxu ▸ List.getElem_mem hk)
        have hju_eq : ju = ⟨k, hk⟩ := Fin.ext ((List.Nodup.getElem_inj_iff
          S.𝒢.outerCycle.1).mp (hju.trans hxu.symm))
        subst hju_eq
        obtain ⟨idx, hidx⟩ := find_idx S.u2' (hiu ▸ List.getElem_mem iu.2)
        rcases S.outerVertList_step_cases idx with ⟨k', hk', h1 | h2 | h3⟩
        · have hk'_eq : k' = iu := Fin.ext ((List.Nodup.getElem_inj_iff
            S.𝒢.outerCycle.1).mp ((hk'.trans (congrArg Subtype.val hidx)).trans hiu.symm))
          subst hk'_eq
          have hb_mem := h1.1
          rw [list_getElem_eq_of_eq (hj := hk) hiju, hju] at hb_mem
          have hcontra := (S.outerVertList[(idx.1 + 1) % S.outerVertList.length]'
            (Nat.mod_lt _ (by have := S.three_le_outerVertList_length; omega))).2.1
          exact (hcontra hb_mem.symm).elim
        · rcases h2 with ⟨_, hu2, hu1, _⟩
          have hk'_eq : k' = iu := Fin.ext ((List.Nodup.getElem_inj_iff
            S.𝒢.outerCycle.1).mp ((hk'.trans (congrArg Subtype.val hidx)).trans hiu.symm))
          subst hk'_eq
          have hab' : S.graph.Adj S.u2' S.u1' :=
            S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))
          refine ⟨S.u2', S.u1', hab', ⟨idx.1, idx.2, by rw [hidx, hu1]⟩, ?_⟩
          rw [range_polyEdgePath, S.sitePoly_trace_u hvalid hab' Sym2.eq_swap]
          have hxeq : x = S.d.fst := hxu
          have hyeq : y = u1OfDart S.𝒢.M S.d := (show y = S.u1'.1 from hju1).trans S.u1'_val
          refine Or.inl (htrace_symm (adj_u1OfDart S.𝒢.M S.d) ▸
            (trace_eq_of_adj hxy (adj_u1OfDart S.𝒢.M S.d) hxeq hyeq ▸ hzx))
        · rcases h3 with ⟨hk1', _, _, _⟩
          have hk'_eq : k' = iu := Fin.ext ((List.Nodup.getElem_inj_iff
            S.𝒢.outerCycle.1).mp ((hk'.trans (congrArg Subtype.val hidx)).trans hiu.symm))
          subst hk'_eq
          rw [list_getElem_eq_of_eq (hj := hk) hiju, hju] at hk1'
          exact (S.d.adj.ne hk1').elim
      · obtain ⟨iv, jv, hijv, hiv, hjv, hjv1⟩ := S.outer_step_v0 (hxv ▸ List.getElem_mem hk)
        have hjv_eq : jv = ⟨k, hk⟩ := Fin.ext ((List.Nodup.getElem_inj_iff
          S.𝒢.outerCycle.1).mp (hjv.trans hxv.symm))
        subst hjv_eq
        obtain ⟨idx, hidx⟩ := find_idx S.v1' (hiv ▸ List.getElem_mem iv.2)
        rcases S.outerVertList_step_cases idx with ⟨k', hk', h1 | h2 | h3⟩
        · have hk'_eq : k' = iv := Fin.ext ((List.Nodup.getElem_inj_iff
            S.𝒢.outerCycle.1).mp ((hk'.trans (congrArg Subtype.val hidx)).trans hiv.symm))
          subst hk'_eq
          have hb_mem := h1.1
          rw [list_getElem_eq_of_eq (hj := hk) hijv, hjv] at hb_mem
          have hcontra := (S.outerVertList[(idx.1 + 1) % S.outerVertList.length]'
            (Nat.mod_lt _ (by have := S.three_le_outerVertList_length; omega))).2.2
          exact (hcontra hb_mem.symm).elim
        · rcases h2 with ⟨hk1', _, _, _⟩
          have hk'_eq : k' = iv := Fin.ext ((List.Nodup.getElem_inj_iff
            S.𝒢.outerCycle.1).mp ((hk'.trans (congrArg Subtype.val hidx)).trans hiv.symm))
          subst hk'_eq
          rw [list_getElem_eq_of_eq (hj := hk) hijv, hjv] at hk1'
          exact (S.d.adj.ne hk1'.symm).elim
        · rcases h3 with ⟨_, hv1, hv2, _⟩
          have hk'_eq : k' = iv := Fin.ext ((List.Nodup.getElem_inj_iff
            S.𝒢.outerCycle.1).mp ((hk'.trans (congrArg Subtype.val hidx)).trans hiv.symm))
          subst hk'_eq
          have hab' : S.graph.Adj S.v1' S.v2' :=
            S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))
          refine ⟨S.v1', S.v2', hab', ⟨idx.1, idx.2, by rw [hidx, hv2]⟩, ?_⟩
          rw [range_polyEdgePath, S.sitePoly_trace_v hvalid hab' rfl]
          have hxeq : x = S.d.snd := hxv
          have hyeq : y = v2OfDart S.𝒢.M S.d := (show y = S.v2'.1 from hjv1).trans S.v2'_val
          exact Or.inr (trace_eq_of_adj hxy (adj_v2OfDart S.𝒢.M S.d) hxeq hyeq ▸ hzx)

end RuptureSite

end Papers.arxiv_2101_00966
