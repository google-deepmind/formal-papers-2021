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
public import Papers.arxiv_2101_00966.TenVertGeom

import Mathlib.Algebra.BigOperators.Fin
import all Papers.arxiv_2101_00966.CombinatorialFoam
import all Papers.arxiv_2101_00966.SimpleFoam

/-!
# Reusable 10-Vertex Cubic Planar Foam Specification (`arXiv:2101.00966v2`)

Builds certified `SimpleFoam` and `CombinatorialFoam` instances on `10` vertices, `15` edges, and
`7` faces (`6` inner faces + `[0, 1, 2]` bent onto `unitSquareBoundary`) from decidable finite
combinatorial and integer-coordinate tables.
-/

public section

namespace Papers.arxiv_2101_00966

open Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

/-- Decidable certificate specifying a 10-vertex, 15-edge, 7-face cubic planar foam in
`[0, 1]^2` with outer boundary cycle `[0, 1, 2]` (where `{1, 2}` follows `bentPoly12`). -/
structure TenVertSpec where
  /-- Boolean adjacency table on `Fin 10`. -/
  adjFin : Fin 10 → Fin 10 → Bool
  /-- Cyclic neighbor list of length `3` per vertex. -/
  nbrFin : Fin 10 → Fin 3 → Fin 10
  /-- Integer lattice coordinates `(12 * x, 12 * y)` for each vertex. -/
  coordFin : Fin 10 → ℕ × ℕ
  /-- Enumeration of the `15` undirected edges. -/
  edgePair : Fin 15 → Fin 10 × Fin 10
  /-- Edge index lookup from endpoints. -/
  edgeIdx : Fin 10 → Fin 10 → Fin 15
  /-- Enumeration of the `30` directed darts. -/
  dartPair : Fin 30 → Fin 10 × Fin 10
  /-- Dart index lookup from endpoints. -/
  dartIdx : Fin 10 → Fin 10 → Fin 30
  /-- Face permutation on `Fin 30`. -/
  face30 : Fin 30 → Fin 30
  /-- Inverse face permutation on `Fin 30`. -/
  face30Inv : Fin 30 → Fin 30
  /-- Face identifier (`0..6`, with `0` as outer face) of each dart. -/
  faceOf : Fin 30 → Fin 7
  /-- Representative dart for each of the `7` faces. -/
  faceRep : Fin 7 → Fin 30
  /-- Representative outgoing dart for each of the `10` vertices. -/
  vertRep : Fin 10 → Fin 30
  /-- Spanning-tree parent pointer rooted at `0` for connectivity. -/
  parent : Fin 10 → Fin 10
  /-- Spanning-tree depth bound for connectivity induction. -/
  depth : Fin 10 → Fin 10
  adj_symm : ∀ a b : Fin 10, adjFin a b = adjFin b a
  adj_irrefl : ∀ a : Fin 10, adjFin a a = false
  adj_outer : adjFin 0 1 = true ∧ adjFin 1 2 = true ∧ adjFin 2 0 = true
  nbr_adj : ∀ a : Fin 10, ∀ j : Fin 3, adjFin a (nbrFin a j) = true
  nbr_inj : ∀ a b : Fin 10, adjFin a b = true →
    nbrFin a (if b == nbrFin a 0 then 0 else if b == nbrFin a 1 then 1 else 2) = b
  idx_nbr : ∀ a : Fin 10, ∀ j : Fin 3,
    (if nbrFin a j == nbrFin a 0 then (0 : Fin 3)
      else if nbrFin a j == nbrFin a 1 then 1 else 2) = j
  hparent : ∀ i : Fin 10, i ≠ 0 → adjFin (parent i) i = true ∧ (depth (parent i)).1 < (depth i).1
  coord_outer : coordFin 0 = (0, 0) ∧ coordFin 1 = (0, 12) ∧ coordFin 2 = (12, 0)
  coord_bound : ∀ i : Fin 10, (coordFin i).1 + (coordFin i).2 ≤ 12
  coord_inj : ∀ i j : Fin 10, coordFin i = coordFin j → i = j
  edge_symm : ∀ a b : Fin 10, adjFin a b = true →
    s(a, b) = s((edgePair (edgeIdx a b)).1, (edgePair (edgeIdx a b)).2)
  edge_pair_adj : ∀ k : Fin 15, adjFin (edgePair k).1 (edgePair k).2 = true
  pt_not_on_straight : ∀ (w : Fin 10) (k : Fin 15),
    s((edgePair k).1, (edgePair k).2) ≠ s(1, 2) →
      ptNotOnSeg (coordFin w) (coordFin (edgePair k).1) (coordFin (edgePair k).2) = true
  seg_sep_straight : ∀ i j : Fin 15, i ≠ j →
    s((edgePair i).1, (edgePair i).2) ≠ s(1, 2) →
    s((edgePair j).1, (edgePair j).2) ≠ s(1, 2) →
      segSep (coordFin (edgePair i).1) (coordFin (edgePair i).2)
        (coordFin (edgePair j).1) (coordFin (edgePair j).2) = true
  dart_adj : ∀ k : Fin 30, adjFin (dartPair k).1 (dartPair k).2 = true
  pair_idx : ∀ a b : Fin 10, adjFin a b = true → dartPair (dartIdx a b) = (a, b)
  idx_pair : ∀ k : Fin 30, dartIdx (dartPair k).1 (dartPair k).2 = k
  face_left : ∀ k : Fin 30, face30Inv (face30 k) = k
  face_right : ∀ k : Fin 30, face30 (face30Inv k) = k
  rot_fst : ∀ k : Fin 30, (dartPair (face30 (dartIdx (dartPair k).2 (dartPair k).1))).1 =
    (dartPair k).1
  rot_cyc : ∀ k : Fin 30,
    let rotF := fun x : Fin 30 ↦ face30 (dartIdx (dartPair x).2 (dartPair x).1)
    (List.finRange 3).any (fun n ↦ rotF^[n.1] (vertRep (dartPair k).1) == k) = true
  rot_rep_fst : ∀ u : Fin 10, (dartPair (vertRep u)).1 = u
  face_inv : ∀ k : Fin 30, faceOf (face30 k) = faceOf k
  face_cyc : ∀ k : Fin 30,
    (List.finRange 10).any (fun n ↦ face30^[n.1] (faceRep (faceOf k)) == k) = true
  face_rep_of : ∀ a : Fin 7, faceOf (faceRep a) = a
  outer_face_eq : face30 (dartIdx 0 1) = dartIdx 1 2 ∧
    face30 (dartIdx 1 2) = dartIdx 2 0 ∧ face30 (dartIdx 2 0) = dartIdx 0 1 ∧
    faceOf (dartIdx 0 1) = 0
  angle_cw : ∀ k : Fin 30,
    let symmF := fun x : Fin 30 ↦ dartIdx (dartPair x).2 (dartPair x).1
    let rotF := fun x : Fin 30 ↦ face30 (symmF x)
    let rotInvF := fun x : Fin 30 ↦ symmF (face30Inv x)
    let dirF := fun x : Fin 30 ↦
      let (a, b) := dartPair x
      if a.1 = 1 ∧ b.1 = 2 then ((12 : ℤ), 0)
      else if a.1 = 2 ∧ b.1 = 1 then (0, 12)
      else ((coordFin b).1 - (coordFin a).1, (coordFin b).2 - (coordFin a).2)
    let a := dirF k
    let b := dirF (rotInvF k)
    let c := dirF (rotF k)
    a ≠ (0, 0) ∧ b ≠ (0, 0) ∧ c ≠ (0, 0) ∧
      angleLess (a.1 * b.1 + a.2 * b.2, a.1 * b.2 - a.2 * b.1)
        (a.1 * c.1 + a.2 * c.2, a.1 * c.2 - a.2 * c.1) = true

namespace TenVertSpec

private def verts : Finset ℕ := Finset.range 10

private def vertEquiv : verts ≃ Fin 10 where
  toFun v := ⟨v.1, Finset.mem_range.mp v.2⟩
  invFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl

private abbrev tv0 (i : Fin 10) : verts := ⟨i.1, Finset.mem_range.mpr i.2⟩

private def graph (S : TenVertSpec) : SimpleGraph verts where
  Adj u v := S.adjFin (vertEquiv u) (vertEquiv v) = true
  symm := ⟨fun a b h ↦ (S.adj_symm (vertEquiv a) (vertEquiv b)).symm.trans h⟩
  loopless := ⟨fun u h ↦ Bool.false_ne_true ((S.adj_irrefl (vertEquiv u)).symm.trans h)⟩

private lemma graph_connected (S : TenVertSpec) : S.graph.Connected where
  preconnected u v := by
    have reach0 : ∀ d : ℕ, ∀ i : Fin 10, (S.depth i).1 ≤ d →
        S.graph.Reachable (tv0 0) (tv0 i) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        by_cases h0 : i = 0
        · subst h0; exact .refl _
        · have hp := S.hparent i h0; omega
      | succ d ih =>
        intro i hi
        by_cases h0 : i = 0
        · subst h0; exact .refl _
        · have hp := S.hparent i h0
          exact (ih (S.parent i) (by omega)).trans (SimpleGraph.Adj.reachable hp.1)
    exact (reach0 10 (vertEquiv u) (by omega)).symm.trans
      (reach0 10 (vertEquiv v) (by omega))
  nonempty := ⟨tv0 0⟩

private def nbrIdx (S : TenVertSpec) (a b : Fin 10) : Fin 3 :=
  if b == S.nbrFin a 0 then 0 else if b == S.nbrFin a 1 then 1 else 2

private lemma graph_isCubic (S : TenVertSpec) : S.graph.IsCubic := by
  rw [SimpleGraph.isCubic_iff_encard]; intro v
  let e : S.graph.neighborSet v ≃ Fin 3 :=
    { toFun := fun ⟨u, _⟩ ↦ S.nbrIdx (vertEquiv v) (vertEquiv u)
      invFun := fun j ↦ ⟨tv0 (S.nbrFin (vertEquiv v) j), S.nbr_adj (vertEquiv v) j⟩
      left_inv := fun ⟨_, hu⟩ ↦ Subtype.ext (vertEquiv.injective (S.nbr_inj _ _ hu))
      right_inv := fun j ↦ S.idx_nbr (vertEquiv v) j }
  have _ : Fintype (S.graph.neighborSet v) := Fintype.ofEquiv (Fin 3) e.symm
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Fintype.card_congr e, Fintype.card_fin]
  rfl

private noncomputable def nu (S : TenVertSpec) (v : verts) : ℂ :=
  ((1 / 12 : ℝ) : ℂ) * zOfInt ((S.coordFin (vertEquiv v)).1, (S.coordFin (vertEquiv v)).2)

private lemma nu_re_im (S : TenVertSpec) (v : verts) :
    12 * (S.nu v).re = ((S.coordFin (vertEquiv v)).1 : ℝ) ∧
    12 * (S.nu v).im = ((S.coordFin (vertEquiv v)).2 : ℝ) := by
  simp only [nu, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zOfInt_re, zOfInt_im, Int.cast_natCast]
  constructor <;> ring

private lemma nu_inj (S : TenVertSpec) : Injective S.nu := fun u v huv ↦ by
  have hu := S.nu_re_im u; have hv := S.nu_re_im v
  exact vertEquiv.injective (S.coord_inj _ _ (Prod.ext
    (Nat.cast_injective (by rw [← hu.1, ← hv.1, huv]))
    (Nat.cast_injective (by rw [← hu.2, ← hv.2, huv]))))

private lemma nu_0 (S : TenVertSpec) : S.nu (tv0 0) = 0 := by
  have h := S.coord_outer.1
  have hv : vertEquiv (tv0 0) = 0 := rfl
  apply Complex.ext <;> simp [nu, hv, h]

private lemma nu_1 (S : TenVertSpec) : S.nu (tv0 1) = Complex.I := by
  have h := S.coord_outer.2.1
  have hv : vertEquiv (tv0 1) = 1 := rfl
  apply Complex.ext <;> simp [nu, hv, h]

private lemma nu_2 (S : TenVertSpec) : S.nu (tv0 2) = 1 := by
  have h := S.coord_outer.2.2
  have hv : vertEquiv (tv0 2) = 2 := rfl
  apply Complex.ext <;> simp [nu, hv, h]

private lemma nu_sum_le_one (S : TenVertSpec) (v : verts) : (S.nu v).re + (S.nu v).im ≤ 1 := by
  have h := S.nu_re_im v
  have hb : ((S.coordFin (vertEquiv v)).1 : ℝ) + ((S.coordFin (vertEquiv v)).2 : ℝ) ≤ 12 := by
    exact_mod_cast S.coord_bound (vertEquiv v)
  linarith

private lemma nu_mem_unitSquare (S : TenVertSpec) (v : verts) : S.nu v ∈ unitSquare := by
  have h := S.nu_re_im v
  have hb := S.nu_sum_le_one v
  have hr0 : 0 ≤ (S.nu v).re := by
    have : (0 : ℝ) ≤ ((S.coordFin (vertEquiv v)).1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hi0 : 0 ≤ (S.nu v).im := by
    have : (0 : ℝ) ≤ ((S.coordFin (vertEquiv v)).2 : ℝ) := Nat.cast_nonneg _
    linarith
  rw [TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc, Set.mem_Icc]
  exact ⟨⟨hr0, by linarith⟩, ⟨hi0, by linarith⟩⟩

private noncomputable def poly (S : TenVertSpec) :
    ∀ ⦃u v : verts⦄, S.graph.Adj u v → PolygonalPath :=
  fun u v _ ↦
    if vertEquiv u = 1 ∧ vertEquiv v = 2 then bentPoly12
    else if vertEquiv u = 2 ∧ vertEquiv v = 1 then polyReverse bentPoly12
    else PolygonalPath.ofPair (S.nu u) (S.nu v)

private lemma poly_start (S : TenVertSpec) ⦃u v : verts⦄ (h : S.graph.Adj u v) :
    (S.poly h).start = S.nu u := by
  dsimp [poly]
  split_ifs with h12 h21
  · rw [bentPoly12_start, show u = tv0 1 from vertEquiv.injective h12.1, S.nu_1]
  · rw [start_polyReverse, bentPoly12_finish, show u = tv0 2 from vertEquiv.injective h21.1, S.nu_2]
  · rfl

private lemma poly_finish (S : TenVertSpec) ⦃u v : verts⦄ (h : S.graph.Adj u v) :
    (S.poly h).finish = S.nu v := by
  dsimp [poly]
  split_ifs with h12 h21
  · rw [bentPoly12_finish, show v = tv0 2 from vertEquiv.injective h12.2, S.nu_2]
  · rw [finish_polyReverse, bentPoly12_start, show v = tv0 1 from vertEquiv.injective h21.2, S.nu_1]
  · rfl

private lemma poly_simple (S : TenVertSpec) ⦃u v : verts⦄ (h : S.graph.Adj u v) :
    (S.poly h).IsSimple := by
  dsimp [poly]
  split_ifs
  · exact bentPoly12_isSimple
  · exact isSimple_polyReverse bentPoly12_isSimple
  · exact PolygonalPath.isSimple_ofPair (fun heq ↦ h.ne (S.nu_inj heq))

private lemma poly_symm (S : TenVertSpec) ⦃u v : verts⦄ (h : S.graph.Adj u v) :
    (S.poly h.symm).pts = (S.poly h).pts.reverse := by
  dsimp [poly]
  by_cases h12 : vertEquiv u = 1 ∧ vertEquiv v = 2
  · rw [h12.1, h12.2]; simp [polyReverse_pts]
  · by_cases h21 : vertEquiv u = 2 ∧ vertEquiv v = 1
    · rw [h21.1, h21.2]; simp [polyReverse_pts]
    · have h1' : ¬ (vertEquiv v = 1 ∧ vertEquiv u = 2) := fun ⟨a, b⟩ ↦ h21 ⟨b, a⟩
      have h2' : ¬ (vertEquiv v = 2 ∧ vertEquiv u = 1) := fun ⟨a, b⟩ ↦ h12 ⟨b, a⟩
      simp only [h12, h21, h1', h2', ↓reduceIte]
      rfl

private lemma poly_trace_straight (S : TenVertSpec) ⦃u v : verts⦄ (h : S.graph.Adj u v)
    (hne : s(vertEquiv u, vertEquiv v) ≠ s(1, 2)) :
    (S.poly h).trace = segment ℝ (S.nu u) (S.nu v) := by
  have h12 : ¬ (vertEquiv u = 1 ∧ vertEquiv v = 2) := fun ⟨hu, hv⟩ ↦ hne (by rw [hu, hv])
  have h21 : ¬ (vertEquiv u = 2 ∧ vertEquiv v = 1) := fun ⟨hu, hv⟩ ↦
    hne (by rw [hu, hv, Sym2.eq_swap])
  dsimp [poly]; simp only [h12, h21, ↓reduceIte, PolygonalPath.trace_ofPair]

private lemma image_Ioo_straight (S : TenVertSpec) ⦃u v : verts⦄ (h : S.graph.Adj u v)
    (hne : s(vertEquiv u, vertEquiv v) ≠ s(1, 2)) {z : ℂ}
    (hz : z ∈ polyEdgePath S.poly S.poly_start S.poly_finish h '' Ioo (0 : I) 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (1 - s) • zOfInt ((S.coordFin (vertEquiv u)).1, (S.coordFin (vertEquiv u)).2) +
        s • zOfInt ((S.coordFin (vertEquiv v)).1, (S.coordFin (vertEquiv v)).2) = (12 : ℂ) * z ∧
      z.re + z.im ≤ 1 := by
  rcases hz with ⟨t, ht, htz⟩
  let γ := polyEdgePath S.poly S.poly_start S.poly_finish h
  have hinj := injective_polyEdgePath S.poly S.poly_start S.poly_finish S.poly_simple h
  have hz_seg : z ∈ segment ℝ (S.nu u) (S.nu v) := by
    rw [← S.poly_trace_straight h hne, ← range_polyEdgePath S.poly S.poly_start S.poly_finish h]
    exact ⟨t, htz⟩
  rw [segment_eq_image] at hz_seg
  rcases hz_seg with ⟨s, hs, hsz⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
    ht.1.ne' (hinj <| by rw [htz, ← hsz, ← h0, γ.source]; simp)
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1 ↦
    ht.2.ne (hinj <| by rw [htz, ← hsz, h1, γ.target]; simp)
  have hu := S.nu_sum_le_one u
  have hv := S.nu_sum_le_one v
  have hsum : z.re + z.im ≤ 1 := by
    rw [← hsz]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    nlinarith
  refine ⟨s, hs0, hs1, ?_, hsum⟩
  dsimp [nu] at hsz
  rw [← hsz]
  simp only [Complex.real_smul]
  push_cast
  ring

private lemma image_Ioo_bent (S : TenVertSpec) ⦃u v : verts⦄ (h : S.graph.Adj u v)
    (heq : s(vertEquiv u, vertEquiv v) = s(1, 2)) {z : ℂ}
    (hz : z ∈ polyEdgePath S.poly S.poly_start S.poly_finish h '' Ioo (0 : I) 1) :
    1 < z.re + z.im := by
  rcases hz with ⟨t, ht, htz⟩
  let γ := polyEdgePath S.poly S.poly_start S.poly_finish h
  have hinj := injective_polyEdgePath S.poly S.poly_start S.poly_finish S.poly_simple h
  have hzne_u : z ≠ S.nu u := fun he ↦ ht.1.ne' (hinj <| by rw [htz, he, γ.source])
  have hzne_v : z ≠ S.nu v := fun he ↦ ht.2.ne (hinj <| by rw [htz, he, γ.target])
  have htrace : (S.poly h).trace = bentPoly12.trace := by
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · dsimp [poly]; simp [hu, hv]
    · have h12 : ¬ (vertEquiv u = 1 ∧ vertEquiv v = 2) := fun ⟨h1, _⟩ ↦ by
        rw [hu] at h1; exact absurd h1 (by decide)
      dsimp [poly]; simp [hu, hv, trace_polyReverse]
  have hz_b : z ∈ bentPoly12.trace := by
    rw [← htrace, ← range_polyEdgePath S.poly S.poly_start S.poly_finish h]
    exact ⟨t, htz⟩
  have hneI : z ≠ Complex.I := by
    rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨_, hv⟩
    · rwa [show u = tv0 1 from vertEquiv.injective hu, S.nu_1] at hzne_u
    · rwa [show v = tv0 1 from vertEquiv.injective hv, S.nu_1] at hzne_v
  have hne1 : z ≠ 1 := by
    rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨hu, _⟩
    · rwa [show v = tv0 2 from vertEquiv.injective hv, S.nu_2] at hzne_v
    · rwa [show u = tv0 2 from vertEquiv.injective hu, S.nu_2] at hzne_u
  exact bentPoly12_open_sum_gt_one hz_b hneI hne1

private lemma polygonalPath_ext_pts {P Q : PolygonalPath} (h : P.pts = Q.pts) : P = Q := by
  cases P; cases Q; simp only [PolygonalPath.mk.injEq]; exact h

private lemma graph_isPlanarDrawing (S : TenVertSpec) :
    S.graph.IsPlanarDrawing S.nu (polyEdgePath S.poly S.poly_start S.poly_finish) := by
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨S.nu_inj,
    fun _ _ h ↦ injective_polyEdgePath S.poly S.poly_start S.poly_finish S.poly_simple h,
    fun u v h ↦ by
      have hrev : S.poly h.symm = polyReverse (S.poly h) := polygonalPath_ext_pts (S.poly_symm h)
      rw [range_polyEdgePath, range_polyEdgePath, hrev, trace_polyReverse],
    ?_, ?_⟩
  · intro u v h w hw
    by_cases he : s(vertEquiv u, vertEquiv v) = s(1, 2)
    · exact absurd (S.image_Ioo_bent h he hw) (not_lt_of_ge (S.nu_sum_le_one w))
    · obtain ⟨s, hs0, hs1, hz12, _⟩ := S.image_Ioo_straight h he hw
      let idx := S.edgeIdx (vertEquiv u) (vertEquiv v)
      have hedge := S.edge_symm _ _ h
      have hne12 : s((S.edgePair idx).1, (S.edgePair idx).2) ≠ s(1, 2) := by
        rw [← hedge]; exact he
      have hpt := S.pt_not_on_straight (vertEquiv w) idx hne12
      have hzw : (12 : ℂ) * S.nu w = zOfInt ((S.coordFin (vertEquiv w)).1,
          (S.coordFin (vertEquiv w)).2) := by
        dsimp [nu]; push_cast; ring
      rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact not_mem_open_seg_of_ptNotOnSeg hpt hs0 hs1
          (by rw [← h1, ← h2]; exact hz12) hzw
      · refine not_mem_open_seg_of_ptNotOnSeg hpt (s := 1 - s) (by linarith) (by linarith) ?_ hzw
        rw [← h1, ← h2, ← hz12]
        simp only [Complex.real_smul]; push_cast; ring
  · intro u v u' v' h h' hne
    rw [Set.disjoint_left]; intro z hz1 hz2
    by_cases he1 : s(vertEquiv u, vertEquiv v) = s(1, 2)
    · by_cases he2 : s(vertEquiv u', vertEquiv v') = s(1, 2)
      · exact hne (Sym2.map.injective vertEquiv.injective (he1.trans he2.symm))
      · obtain ⟨_, _, _, _, hsum⟩ := S.image_Ioo_straight h' he2 hz2
        exact absurd (S.image_Ioo_bent h he1 hz1) (not_lt_of_ge hsum)
    · by_cases he2 : s(vertEquiv u', vertEquiv v') = s(1, 2)
      · obtain ⟨_, _, _, _, hsum⟩ := S.image_Ioo_straight h he1 hz1
        exact absurd (S.image_Ioo_bent h' he2 hz2) (not_lt_of_ge hsum)
      · obtain ⟨s₁, hs₁0, hs₁1, hz₁, _⟩ := S.image_Ioo_straight h he1 hz1
        obtain ⟨s₂, hs₂0, hs₂1, hz₂, _⟩ := S.image_Ioo_straight h' he2 hz2
        let i1 := S.edgeIdx (vertEquiv u) (vertEquiv v)
        let i2 := S.edgeIdx (vertEquiv u') (vertEquiv v')
        have hed1 := S.edge_symm _ _ h
        have hed2 := S.edge_symm _ _ h'
        have hi_ne : i1 ≠ i2 := fun heq ↦ by
          dsimp only [i1, i2] at heq
          exact hne (Sym2.map.injective vertEquiv.injective (hed1.trans (heq ▸ hed2.symm)))
        have hsep := S.seg_sep_straight i1 i2 hi_ne
          (by rw [← hed1]; exact he1) (by rw [← hed2]; exact he2)
        rcases Sym2.eq_iff.mp hed1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
          rcases Sym2.eq_iff.mp hed2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact disjoint_open_seg_of_segSep hsep hs₁0 hs₁1 hs₂0 hs₂1 (z := (12 : ℂ) * z)
            (by rw [← ha1, ← hb1]; exact hz₁) (by rw [← ha2, ← hb2]; exact hz₂)
        · exact disjoint_open_seg_of_segSep hsep hs₁0 hs₁1 (t := 1 - s₂)
            (by linarith) (by linarith) (z := (12 : ℂ) * z)
            (by rw [← ha1, ← hb1]; exact hz₁)
            (by rw [← ha2, ← hb2, ← hz₂]; simp only [Complex.real_smul]; push_cast; ring)
        · exact disjoint_open_seg_of_segSep hsep (s := 1 - s₁)
            (by linarith) (by linarith) hs₂0 hs₂1 (z := (12 : ℂ) * z)
            (by rw [← ha1, ← hb1, ← hz₁]; simp only [Complex.real_smul]; push_cast; ring)
            (by rw [← ha2, ← hb2]; exact hz₂)
        · exact disjoint_open_seg_of_segSep hsep (s := 1 - s₁) (t := 1 - s₂)
            (by linarith) (by linarith) (by linarith) (by linarith) (z := (12 : ℂ) * z)
            (by rw [← ha1, ← hb1, ← hz₁]; simp only [Complex.real_smul]; push_cast; ring)
            (by rw [← ha2, ← hb2, ← hz₂]; simp only [Complex.real_smul]; push_cast; ring)

private def outerList : List verts := [tv0 0, tv0 1, tv0 2]

private lemma outer_isSimpleCycle (S : TenVertSpec) :
    ChenYuPlanar.IsSimpleCycle S.graph outerList := by
  refine ⟨by simp [outerList, Subtype.ext_iff], by simp [outerList], fun i hi ↦ ?_⟩
  simp only [outerList, List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact S.adj_outer.1
  · exact S.adj_outer.2.1
  · exact S.adj_outer.2.2

private lemma outer_cycleCurve_eq (S : TenVertSpec) :
    ChenYuPlanar.cycleCurve S.nu (polyEdgePath S.poly S.poly_start S.poly_finish) outerList =
      unitSquareBoundary := by
  apply Subset.antisymm
  · intro z hz
    rw [ChenYuPlanar.mem_cycleCurve_iff] at hz
    rcases hz with ⟨u, v, huv, ⟨i, hi, heq⟩, hz⟩
    rw [range_polyEdgePath] at hz
    have hlen : outerList.length = 3 := rfl
    have hi3 : i < 3 := hlen ▸ hi
    have hsub : (S.poly huv).trace ⊆ unitSquareBoundary := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have he01 : s(vertEquiv u, vertEquiv v) = s(0, 1) := congrArg (Sym2.map vertEquiv) heq
        have hne : s(vertEquiv u, vertEquiv v) ≠ s(1, 2) := by rw [he01]; decide
        rw [S.poly_trace_straight huv hne]
        rcases Sym2.eq_iff.mp he01 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [show u = tv0 0 from vertEquiv.injective hu,
            show v = tv0 1 from vertEquiv.injective hv, S.nu_0, S.nu_1]
          intro w hw; rw [segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩
          rw [mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc,
            Set.mem_Icc]
          simpa [Complex.real_smul] using ⟨ht.1, ht.2⟩
        · rw [show u = tv0 1 from vertEquiv.injective hu,
            show v = tv0 0 from vertEquiv.injective hv, S.nu_0, S.nu_1, segment_symm]
          intro w hw; rw [segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩
          rw [mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc,
            Set.mem_Icc]
          simpa [Complex.real_smul] using ⟨ht.1, ht.2⟩
      · have he12 : s(vertEquiv u, vertEquiv v) = s(1, 2) := congrArg (Sym2.map vertEquiv) heq
        have ht_eq : (S.poly huv).trace = bentPoly12.trace := by
          rcases Sym2.eq_iff.mp he12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · dsimp [poly]; simp [h1, h2]
          · have _ : ¬ (vertEquiv u = 1 ∧ vertEquiv v = 2) := fun ⟨ha, _⟩ ↦ by
              rw [h1] at ha; exact absurd ha (by decide)
            dsimp [poly]; simp [h1, h2, trace_polyReverse]
        rw [ht_eq, bentPoly12_trace]
        intro w hw; rcases hw with hw | hw <;> rw [segment_eq_image] at hw <;>
          rcases hw with ⟨t, ht, rfl⟩ <;>
          rw [mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc,
            Set.mem_Icc]
        · simpa [Complex.real_smul] using ⟨ht.1, ht.2⟩
        · simpa [Complex.real_smul] using ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · have he20 : s(vertEquiv u, vertEquiv v) = s(2, 0) := congrArg (Sym2.map vertEquiv) heq
        have hne : s(vertEquiv u, vertEquiv v) ≠ s(1, 2) := by rw [he20]; decide
        rw [S.poly_trace_straight huv hne]
        rcases Sym2.eq_iff.mp he20 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [show u = tv0 2 from vertEquiv.injective hu,
            show v = tv0 0 from vertEquiv.injective hv, S.nu_2, S.nu_0]
          intro w hw; rw [segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩
          rw [mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc,
            Set.mem_Icc]
          simpa [Complex.real_smul] using ⟨by linarith [ht.2], by linarith [ht.1]⟩
        · rw [show u = tv0 0 from vertEquiv.injective hu,
            show v = tv0 2 from vertEquiv.injective hv, S.nu_2, S.nu_0, segment_symm]
          intro w hw; rw [segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩
          rw [mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc,
            Set.mem_Icc]
          simpa [Complex.real_smul] using ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact hsub hz
  · intro z hz
    rw [mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff] at hz
    rcases hz with ⟨⟨⟨h0r, hr1⟩, ⟨h0i, hi1⟩⟩, hside⟩
    have hadj01 : S.graph.Adj (tv0 0) (tv0 1) := S.adj_outer.1
    have hadj12 : S.graph.Adj (tv0 1) (tv0 2) := S.adj_outer.2.1
    have hadj20 : S.graph.Adj (tv0 2) (tv0 0) := S.adj_outer.2.2
    have mem_straight (a b : Fin 10) (i : Fin 3)
        (heq : s(tv0 a, tv0 b) =
          s(outerList[i.1], outerList[(i.1 + 1) % 3]'(Nat.mod_lt _ (by decide))))
        (hadj : S.graph.Adj (tv0 a) (tv0 b)) (hne : s(a, b) ≠ s(1, 2))
        (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (htz : (1 - t) • S.nu (tv0 a) + t • S.nu (tv0 b) = z) :
        z ∈ ChenYuPlanar.cycleCurve S.nu (polyEdgePath S.poly S.poly_start S.poly_finish)
          outerList :=
      ChenYuPlanar.mem_cycleCurve_iff.mpr ⟨tv0 a, tv0 b, hadj, ⟨i.1, i.2, heq⟩, by
        rw [range_polyEdgePath S.poly S.poly_start S.poly_finish hadj,
          S.poly_trace_straight hadj hne, segment_eq_image]
        exact ⟨t, ht, htz⟩⟩
    have mem_bent (hzb : z ∈ bentPoly12.trace) :
        z ∈ ChenYuPlanar.cycleCurve S.nu (polyEdgePath S.poly S.poly_start S.poly_finish)
          outerList := by
      refine ChenYuPlanar.mem_cycleCurve_iff.mpr ⟨tv0 1, tv0 2, hadj12, ⟨1, by decide, rfl⟩, ?_⟩
      rw [range_polyEdgePath S.poly S.poly_start S.poly_finish hadj12]
      have hp : S.poly hadj12 = bentPoly12 := by dsimp [poly]; simp [vertEquiv]
      rwa [hp]
    rcases hside with h | h | h | h
    · exact mem_straight 0 1 0 rfl hadj01 (by decide) z.im ⟨h0i, hi1⟩
        (Complex.ext (by simp [S.nu_0, S.nu_1, Complex.real_smul, h])
          (by simp [S.nu_0, S.nu_1, Complex.real_smul]))
    · apply mem_bent
      rw [bentPoly12_trace]; refine Or.inr ?_; rw [segment_eq_image]
      exact ⟨1 - z.im, ⟨by linarith, by linarith⟩,
        Complex.ext (by simp [Complex.real_smul, h]) (by simp [Complex.real_smul])⟩
    · exact mem_straight 2 0 2 rfl hadj20 (by decide) (1 - z.re)
        ⟨by linarith, by linarith⟩
        (Complex.ext (by simp [S.nu_2, S.nu_0, Complex.real_smul])
          (by simp [S.nu_2, S.nu_0, Complex.real_smul, h]))
    · apply mem_bent
      rw [bentPoly12_trace]; refine Or.inl ?_; rw [segment_eq_image]
      exact ⟨z.re, ⟨h0r, hr1⟩,
        Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul, h])⟩

private lemma outer_isOuterCycleDrawing (S : TenVertSpec) :
    ChenYuPlanar.IsOuterCycleDrawing S.graph S.nu
      (polyEdgePath S.poly S.poly_start S.poly_finish) outerList where
  drawing := S.graph_isPlanarDrawing
  cycle := S.outer_isSimpleCycle
  vertex_mem_filledHull x := by
    rw [S.outer_cycleCurve_eq, filledHull_unitSquareBoundary_eq]; exact S.nu_mem_unitSquare x
  edge_subset_filledHull u v huv := by
    rw [S.outer_cycleCurve_eq, filledHull_unitSquareBoundary_eq, range_polyEdgePath]
    by_cases h12 : s(vertEquiv u, vertEquiv v) = s(1, 2)
    · rcases Sym2.eq_iff.mp h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hp : S.poly huv = bentPoly12 := by dsimp [poly]; simp [ha, hb]
        rw [hp]; exact bentPoly12_subset_unitSquare
      · have hp : S.poly huv = polyReverse bentPoly12 := by
          dsimp [poly]; simp [ha, hb]
        rw [hp, trace_polyReverse]; exact bentPoly12_subset_unitSquare
    · rw [S.poly_trace_straight huv h12]
      intro z hz; rw [segment_eq_image] at hz; rcases hz with ⟨s, hs, rfl⟩
      have hu := S.nu_mem_unitSquare u; have hv := S.nu_mem_unitSquare v
      rw [TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc, Set.mem_Icc] at hu hv ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      exact ⟨⟨by nlinarith [hu.1.1, hv.1.1, hs.1, hs.2],
          by nlinarith [hu.1.2, hv.1.2, hs.1, hs.2]⟩,
        ⟨by nlinarith [hu.2.1, hv.2.1, hs.1, hs.2],
          by nlinarith [hu.2.2, hv.2.2, hs.1, hs.2]⟩⟩

private def dartEquiv (S : TenVertSpec) : S.graph.Dart ≃ Fin 30 where
  toFun d := S.dartIdx (vertEquiv d.fst) (vertEquiv d.snd)
  invFun k := ⟨(tv0 (S.dartPair k).1, tv0 (S.dartPair k).2), S.dart_adj k⟩
  left_inv d := Dart.ext _ _ (by
    have hd := S.pair_idx _ _ d.adj
    exact Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) hd))
      (Subtype.ext (congrArg (fun p ↦ p.2.1) hd)))
  right_inv k := S.idx_pair k

private def facePerm30 (S : TenVertSpec) : Equiv.Perm (Fin 30) where
  toFun := S.face30
  invFun := S.face30Inv
  left_inv := S.face_left
  right_inv := S.face_right

/-- Dart-reversal involution on `Fin 30` induced by `S.dartPair` / `S.dartIdx`. -/
def symm30 (S : TenVertSpec) : Equiv.Perm (Fin 30) where
  toFun k := S.dartIdx (S.dartPair k).2 (S.dartPair k).1
  invFun k := S.dartIdx (S.dartPair k).2 (S.dartPair k).1
  left_inv k := by
    have h1 := S.dart_adj k
    have h2 := S.pair_idx _ _ ((S.adj_symm _ _).symm.trans h1)
    change S.dartIdx (S.dartPair (S.dartIdx (S.dartPair k).2 (S.dartPair k).1)).2
      (S.dartPair (S.dartIdx (S.dartPair k).2 (S.dartPair k).1)).1 = k
    rw [h2]; exact S.idx_pair k
  right_inv k := by
    have h1 := S.dart_adj k
    have h2 := S.pair_idx _ _ ((S.adj_symm _ _).symm.trans h1)
    change S.dartIdx (S.dartPair (S.dartIdx (S.dartPair k).2 (S.dartPair k).1)).2
      (S.dartPair (S.dartIdx (S.dartPair k).2 (S.dartPair k).1)).1 = k
    rw [h2]; exact S.idx_pair k

/-- Clockwise vertex rotation permutation on `Fin 30` (`facePerm30 * symm30`). -/
def rot30 (S : TenVertSpec) : Equiv.Perm (Fin 30) := S.facePerm30 * S.symm30

private def rotPerm (S : TenVertSpec) : Equiv.Perm S.graph.Dart :=
  S.dartEquiv.symm.permCongr S.rot30

private lemma sameCycle_of_iter_bool {α : Type*} [BEq α] [LawfulBEq α] (p : Equiv.Perm α)
    {n : ℕ} {r x : α} (h : (List.finRange n).any (fun i ↦ p^[i.1] r == x) = true) :
    p.SameCycle r x := by
  rw [List.any_eq_true] at h
  rcases h with ⟨⟨m, hm⟩, _, hmeq⟩
  rw [beq_iff_eq] at hmeq
  refine ⟨(m : ℤ), ?_⟩
  have hpow : ∀ k : ℕ, (p ^ (k : ℤ)) r = p^[k] r := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, ih,
        Function.iterate_succ_apply']
  exact (hpow m).trans hmeq

private lemma orbitCount_eq_of_rep30 {n : ℕ} (p : Equiv.Perm (Fin 30)) (f : Fin 30 → Fin n)
    (rep : Fin n → Fin 30) (hinv : ∀ k, f (p k) = f k)
    (hcyc : ∀ k, p.SameCycle (rep (f k)) k) (hrep : ∀ a, f (rep a) = a) :
    TauCeti.orbitCount p = n := by
  have zpow_inv : ∀ m : ℤ, ∀ x : Fin 30, f ((p ^ m) x) = f x := fun m ↦
    Int.induction_on m (fun _ ↦ rfl)
      (fun _ ih x ↦ by rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hinv])
      (fun _ ih x ↦ by rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; simpa using (hinv (p⁻¹ x)).symm)
  let φ : Quotient (Equiv.Perm.SameCycle.setoid p) → Fin n :=
    Quotient.lift f fun _ _ ⟨m, hm⟩ ↦ hm ▸ (zpow_inv m _).symm
  have hinj : Injective φ := fun q₁ q₂ h ↦ by
    induction q₁ using Quotient.inductionOn with | _ k₁ =>
    induction q₂ using Quotient.inductionOn with | _ k₂ =>
    apply Quotient.sound; have h1 := hcyc k₁; have h12 : f k₁ = f k₂ := h; rw [h12] at h1
    exact h1.symm.trans (hcyc k₂)
  rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ
    ⟨hinj, fun a ↦ ⟨Quotient.mk _ (rep a), hrep a⟩⟩), Nat.card_fin]

private lemma permCongr_sameCycle_iff_tv {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) (x y : β) :
    (e.permCongr p).SameCycle x y ↔ p.SameCycle (e.symm x) (e.symm y) := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩ <;>
    have hz : (e.permCongr p) ^ m = e.permCongr (p ^ m) := (map_zpow e.permCongrHom p m).symm
  · rw [hz, Equiv.permCongr_apply] at hm; exact e.apply_eq_iff_eq.mp (by simpa using hm)
  · rw [hz, Equiv.permCongr_apply, hm, e.apply_symm_apply]

private lemma dartSymmPerm_eq (S : TenVertSpec) :
    S.graph.dartSymmPerm = S.dartEquiv.symm.permCongr S.symm30 := by
  apply Equiv.ext; intro d; apply S.dartEquiv.injective
  rw [Equiv.permCongr_apply, S.dartEquiv.apply_symm_apply]
  change S.dartIdx (vertEquiv d.snd) (vertEquiv d.fst) =
    S.dartIdx (S.dartPair (S.dartIdx (vertEquiv d.fst) (vertEquiv d.snd))).2
      (S.dartPair (S.dartIdx (vertEquiv d.fst) (vertEquiv d.snd))).1
  rw [S.pair_idx _ _ d.adj]

private def planarMap (S : TenVertSpec) : PlanarMap S.graph where
  rot := S.rotPerm
  rot_fst d := by
    apply vertEquiv.injective
    change (S.dartPair (S.rot30 (S.dartEquiv d))).1 = vertEquiv d.fst
    rw [show (S.dartPair (S.rot30 (S.dartEquiv d))).1 = (S.dartPair (S.dartEquiv d)).1 from
      S.rot_fst (S.dartEquiv d)]
    exact congrArg Prod.fst (S.pair_idx _ _ d.adj)
  sameCycle_of_fst_eq d₁ d₂ h := by
    rw [rotPerm, permCongr_sameCycle_iff_tv, Equiv.symm_symm]
    have hfst (d : S.graph.Dart) : (S.dartPair (S.dartEquiv d)).1 = vertEquiv d.fst :=
      congrArg Prod.fst (S.pair_idx _ _ d.adj)
    have h1 := sameCycle_of_iter_bool S.rot30 (S.rot_cyc (S.dartEquiv d₁))
    rw [hfst d₁, h, ← hfst d₂] at h1
    exact h1.symm.trans (sameCycle_of_iter_bool S.rot30 (S.rot_cyc (S.dartEquiv d₂)))
  euler_eq_two := by
    have hcard : Nat.card S.graph.Dart = 30 := by rw [Nat.card_congr S.dartEquiv, Nat.card_fin]
    have hE : TauCeti.orbitCount S.graph.dartSymmPerm = 15 := by
      have hpm := S.graph.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
      rw [hcard] at hpm; omega
    have hV : TauCeti.orbitCount S.rotPerm = 10 := by
      rw [rotPerm, Equiv.orbitCount_permCongr]
      exact orbitCount_eq_of_rep30 S.rot30 (fun k ↦ (S.dartPair k).1) S.vertRep
        (fun k ↦ S.rot_fst k)
        (fun k ↦ sameCycle_of_iter_bool S.rot30 (S.rot_cyc k)) S.rot_rep_fst
    have hF : TauCeti.orbitCount (S.graph.dartSymmPerm * S.rotPerm) = 7 := by
      have hsq : S.symm30 * S.symm30 = 1 := Equiv.ext S.symm30.left_inv
      rw [TauCeti.orbitCount_mul_comm, S.dartSymmPerm_eq, rotPerm, ← Equiv.permCongr_mul,
        Equiv.orbitCount_permCongr, rot30, mul_assoc, hsq, mul_one]
      exact orbitCount_eq_of_rep30 S.facePerm30 S.faceOf S.faceRep S.face_inv
        (fun k ↦ sameCycle_of_iter_bool S.facePerm30 (S.face_cyc k)) S.face_rep_of
    rw [hV, hE, hF, hcard]; norm_num

private lemma initVec_congr {V : Type*} {G : SimpleGraph V}
    {poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath} {d : G.Dart} {Q : PolygonalPath}
    (h : poly d.adj = Q) :
    initVec poly d = Q.pts[1]'(by have := Q.two_le_length; omega) -
      Q.pts[0]'(by have := Q.two_le_length; omega) := by
  rw [initVec_def]; subst h; rfl

private lemma initVec_eq (S : TenVertSpec) (d : S.graph.Dart) :
    initVec S.poly d = ((1 / 12 : ℝ) : ℂ) * zOfInt (
      let (a, b) := S.dartPair (S.dartEquiv d)
      if a.1 = 1 ∧ b.1 = 2 then ((12 : ℤ), 0)
      else if a.1 = 2 ∧ b.1 = 1 then (0, 12)
      else ((S.coordFin b).1 - (S.coordFin a).1, (S.coordFin b).2 - (S.coordFin a).2)) := by
  let k := S.dartEquiv d
  have hd := S.dartEquiv.left_inv d
  have hfst : d.fst = tv0 (S.dartPair k).1 := congrArg (fun x : S.graph.Dart ↦ x.fst) hd.symm
  have hsnd : d.snd = tv0 (S.dartPair k).2 := congrArg (fun x : S.graph.Dart ↦ x.snd) hd.symm
  have ha1 : vertEquiv d.fst = (S.dartPair k).1 := by rw [hfst]; rfl
  have hb1 : vertEquiv d.snd = (S.dartPair k).2 := by rw [hsnd]; rfl
  have hk_eq : S.dartPair (S.dartEquiv d) = S.dartPair k := rfl
  rw [hk_eq]
  by_cases h12 : (S.dartPair k).1.1 = 1 ∧ (S.dartPair k).2.1 = 2
  · have ha : vertEquiv d.fst = 1 := ha1.trans (Fin.ext h12.1)
    have hb : vertEquiv d.snd = 2 := hb1.trans (Fin.ext h12.2)
    have hp : S.poly d.adj = bentPoly12 := by dsimp [poly]; simp [ha, hb]
    rw [initVec_congr hp]; apply Complex.ext <;> simp [h12, bentPoly12_pts]
  · by_cases h21 : (S.dartPair k).1.1 = 2 ∧ (S.dartPair k).2.1 = 1
    · have ha : vertEquiv d.fst = 2 := ha1.trans (Fin.ext h21.1)
      have hb : vertEquiv d.snd = 1 := hb1.trans (Fin.ext h21.2)
      have _ : ¬ (vertEquiv d.fst = 1 ∧ vertEquiv d.snd = 2) := fun ⟨a, _⟩ ↦ by
        rw [ha] at a; exact absurd a (by decide)
      have hp : S.poly d.adj = polyReverse bentPoly12 := by dsimp [poly]; simp [ha, hb]
      rw [initVec_congr hp]; apply Complex.ext <;> simp [h21, polyReverse_pts, bentPoly12_pts]
    · have hn1 : ¬ (vertEquiv d.fst = 1 ∧ vertEquiv d.snd = 2) := fun ⟨a, b⟩ ↦
        h12 ⟨by rw [← ha1, a]; rfl, by rw [← hb1, b]; rfl⟩
      have hn2 : ¬ (vertEquiv d.fst = 2 ∧ vertEquiv d.snd = 1) := fun ⟨a, b⟩ ↦
        h21 ⟨by rw [← ha1, a]; rfl, by rw [← hb1, b]; rfl⟩
      have hp : S.poly d.adj = PolygonalPath.ofPair (S.nu d.fst) (S.nu d.snd) := by
        dsimp [poly]; simp [hn1, hn2]
      rw [initVec_congr hp]
      have hu := S.nu_re_im d.fst; have hv := S.nu_re_im d.snd
      rw [ha1] at hu; rw [hb1] at hv
      simp only [h12, h21, ↓reduceIte]
      change S.nu d.snd - S.nu d.fst = _
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zOfInt_re, zero_mul, sub_zero]
        push_cast; linarith
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zOfInt_im, zero_mul, add_zero]
        push_cast; linarith

private lemma valid_embedding (S : TenVertSpec) :
    IsSimpleFoamEmbedding S.graph S.planarMap outerList S.nu S.poly where
  poly_start := S.poly_start
  poly_finish := S.poly_finish
  poly_simple := S.poly_simple
  poly_symm := S.poly_symm
  outerDrawing := S.outer_isOuterCycleDrawing
  outerCurve_eq := S.outer_cycleCurve_eq
  rot_cw := by
    intro d d' hfst hne1 hne2
    have hd' : d' = S.planarMap.rot⁻¹ d := by
      rcases rot_orbit_of_cubic S.graph_isCubic S.planarMap hfst with h | h | h <;>
        first | exact (hne1 h).elim | exact (hne2 h).elim | exact h
    subst hd'
    rw [S.initVec_eq d, S.initVec_eq (S.planarMap.rot⁻¹ d), S.initVec_eq (S.planarMap.rot d)]
    have hpos : (0 : ℝ) < 1 / 12 := by norm_num
    rw [PlanarPacking.ccwAngle_pos_smul hpos hpos, PlanarPacking.ccwAngle_pos_smul hpos hpos]
    have hrot : ∀ x : S.graph.Dart, S.dartEquiv (S.planarMap.rot x) = S.rot30 (S.dartEquiv x) := by
      intro x; change S.dartEquiv (S.rotPerm x) = _
      rw [rotPerm, Equiv.permCongr_apply, S.dartEquiv.apply_symm_apply]; rfl
    have hrotInv : S.dartEquiv (S.planarMap.rot⁻¹ d) = S.rot30⁻¹ (S.dartEquiv d) := by
      apply Equiv.Perm.eq_inv_iff_eq.mpr
      have hrl : S.planarMap.rot (S.planarMap.rot⁻¹ d) = d := S.planarMap.rot.apply_symm_apply d
      rw [← hrot (S.planarMap.rot⁻¹ d), hrl]
    rw [hrot d, hrotInv]
    have ha := S.angle_cw (S.dartEquiv d)
    have hinv_eq : S.rot30⁻¹ (S.dartEquiv d) = S.symm30 (S.face30Inv (S.dartEquiv d)) := by
      change (S.facePerm30 * S.symm30)⁻¹ _ = _
      rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
    rw [hinv_eq]
    exact ccwAngle_zOfInt_lt ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  outer_facePerm := by
    intro i
    apply S.dartEquiv.injective
    have hf : S.dartEquiv (S.planarMap.facePerm (cycleDart S.outer_isSimpleCycle i)) =
        S.face30 (S.dartEquiv (cycleDart S.outer_isSimpleCycle i)) := by
      rw [PlanarMap.facePerm_apply]
      change S.dartEquiv (S.rotPerm (cycleDart S.outer_isSimpleCycle i).symm) = _
      rw [rotPerm, Equiv.permCongr_apply, Equiv.symm_symm]
      have hsym : S.dartEquiv (cycleDart S.outer_isSimpleCycle i).symm =
          S.symm30 (S.dartEquiv (cycleDart S.outer_isSimpleCycle i)) := by
        rw [← S.graph.dartSymmPerm_apply, S.dartSymmPerm_eq, Equiv.permCongr_apply,
          S.dartEquiv.apply_symm_apply]; rfl
      rw [hsym, rot30, Equiv.Perm.mul_apply, S.dartEquiv.apply_symm_apply]
      exact congrArg S.face30 (S.symm30.left_inv _)
    rw [hf]
    rcases i with ⟨n, hn⟩
    simp only [outerList, List.length_cons, List.length_nil] at hn
    have hc : ∀ (m : ℕ) (hm : m < outerList.length) (a b : Fin 10),
        outerList[m] = tv0 a →
        outerList[(m + 1) % outerList.length]'(Nat.mod_lt _ (by decide)) = tv0 b →
        S.dartEquiv (cycleDart S.outer_isSimpleCycle ⟨m, hm⟩) = S.dartIdx a b := by
      intro m hm a b hma hmb
      change S.dartIdx (vertEquiv outerList[m])
        (vertEquiv (outerList[(m + 1) % outerList.length]'(Nat.mod_lt _ (by decide)))) =
        S.dartIdx a b
      rw [hma, hmb]; rfl
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · rw [hc 0 hn 0 1 rfl rfl, hc ((0 + 1) % outerList.length) _ 1 2 rfl rfl]
      exact S.outer_face_eq.1
    · rw [hc 1 hn 1 2 rfl rfl, hc ((1 + 1) % outerList.length) _ 2 0 rfl rfl]
      exact S.outer_face_eq.2.1
    · rw [hc 2 hn 2 0 rfl rfl, hc ((2 + 1) % outerList.length) _ 0 1 rfl rfl]
      exact S.outer_face_eq.2.2.1
  outer_clockwise := by
    change ∑ i : Fin 3,
      listShoelace (S.poly (cycleDart S.outer_isSimpleCycle ⟨i.1, i.2⟩).adj).pts < 0
    rw [Fin.sum_univ_three]
    have h0 : (S.poly (cycleDart S.outer_isSimpleCycle ⟨0, by decide⟩).adj).pts =
        [S.nu (tv0 0), S.nu (tv0 1)] := by
      have hc : (cycleDart S.outer_isSimpleCycle ⟨0, by decide⟩).fst = tv0 0 ∧
          (cycleDart S.outer_isSimpleCycle ⟨0, by decide⟩).snd = tv0 1 := by
        rw [cycleDart_def]; exact ⟨rfl, rfl⟩
      dsimp [poly]; rw [hc.1, hc.2]; simp [vertEquiv]
    have h1 : (S.poly (cycleDart S.outer_isSimpleCycle ⟨1, by decide⟩).adj).pts =
        bentPoly12.pts := by
      have hc : (cycleDart S.outer_isSimpleCycle ⟨1, by decide⟩).fst = tv0 1 ∧
          (cycleDart S.outer_isSimpleCycle ⟨1, by decide⟩).snd = tv0 2 := by
        rw [cycleDart_def]; exact ⟨rfl, rfl⟩
      dsimp [poly]; rw [hc.1, hc.2]; simp [vertEquiv]
    have h2 : (S.poly (cycleDart S.outer_isSimpleCycle ⟨2, by decide⟩).adj).pts =
        [S.nu (tv0 2), S.nu (tv0 0)] := by
      have hc : (cycleDart S.outer_isSimpleCycle ⟨2, by decide⟩).fst = tv0 2 ∧
          (cycleDart S.outer_isSimpleCycle ⟨2, by decide⟩).snd = tv0 0 := by
        rw [cycleDart_def]; exact ⟨rfl, rfl⟩
      dsimp [poly]; rw [hc.1, hc.2]; simp [vertEquiv]
    rw [h0, h1, h2, S.nu_0, S.nu_1, S.nu_2, bentPoly12_pts]
    simp only [listShoelace_cons_cons, listShoelace_singleton, TauCeti.cross2_apply, add_zero]
    norm_num

/-- Realize `S : TenVertSpec` as a `SimpleFoam`. -/
noncomputable def toSimpleFoam (S : TenVertSpec) : SimpleFoam where
  verts := verts
  G := S.graph
  connected := S.graph_connected
  cubic := S.graph_isCubic
  M := S.planarMap
  outer := outerList
  ν := S.nu
  poly := S.poly
  valid := S.valid_embedding

/-- Realize `S : TenVertSpec` as a `CombinatorialFoam`. -/
noncomputable def toCombinatorialFoam (S : TenVertSpec) : CombinatorialFoam :=
  S.toSimpleFoam.toCombinatorial

theorem symm30_apply (S : TenVertSpec) (k : Fin 30) :
    S.symm30 k = S.dartIdx (S.dartPair k).2 (S.dartPair k).1 := by rfl

theorem rot30_apply (S : TenVertSpec) (k : Fin 30) :
    S.rot30 k = S.face30 (S.symm30 k) := by rfl

theorem rot30_inv_eq (S : TenVertSpec) (k : Fin 30) :
    S.rot30⁻¹ k = S.symm30 (S.face30Inv k) := by
  change (S.facePerm30 * S.symm30)⁻¹ k = _
  rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl

theorem mem_toCombinatorialFoam_verts (S : TenVertSpec) {n : ℕ} (hn : n < 10) :
    n ∈ S.toCombinatorialFoam.verts :=
  Finset.mem_range.mpr hn

/-- Embed `i : Fin 10` as a vertex in `S.toCombinatorialFoam.verts`. -/
def tv (S : TenVertSpec) (i : Fin 10) : S.toCombinatorialFoam.verts :=
  ⟨i.1, S.mem_toCombinatorialFoam_verts i.2⟩

@[simp] theorem tv_val (S : TenVertSpec) (i : Fin 10) : (S.tv i).1 = i.1 := by rfl

theorem tv_inj (S : TenVertSpec) : Injective S.tv := fun _ _ h ↦
  Fin.ext (congrArg Subtype.val h)

theorem adj_tv (S : TenVertSpec) {a b : Fin 10} (h : S.adjFin a b = true) :
    S.toCombinatorialFoam.G.Adj (S.tv a) (S.tv b) := h

/-- Dart `k : Fin 30` in `S.toCombinatorialFoam.G`. -/
def sd (S : TenVertSpec) (k : Fin 30) : S.toCombinatorialFoam.G.Dart :=
  ⟨(S.tv (S.dartPair k).1, S.tv (S.dartPair k).2), S.adj_tv (S.dart_adj k)⟩

@[simp] theorem sd_fst (S : TenVertSpec) (k : Fin 30) :
    (S.sd k).fst = S.tv (S.dartPair k).1 := by rfl

@[simp] theorem sd_snd (S : TenVertSpec) (k : Fin 30) :
    (S.sd k).snd = S.tv (S.dartPair k).2 := by rfl

theorem outer_eq (S : TenVertSpec) :
    S.toCombinatorialFoam.outer = [S.tv 0, S.tv 1, S.tv 2] := by rfl

private abbrev sd0 (S : TenVertSpec) (k : Fin 30) : S.graph.Dart := S.dartEquiv.symm k

private lemma sd_eq_sd0 (S : TenVertSpec) (k : Fin 30) : S.sd k = S.sd0 k := rfl

/-- Face of dart `k : Fin 30` in `S.toCombinatorialFoam.M`. -/
noncomputable def sface (S : TenVertSpec) (k : Fin 30) :
    FaceId S.toCombinatorialFoam.M :=
  Quotient.mk _ (S.sd k)

private lemma sameFace_iff (S : TenVertSpec) (d₁ d₂ : S.graph.Dart) :
    S.planarMap.SameFace d₁ d₂ ↔
      S.faceOf (S.dartEquiv d₁) = S.faceOf (S.dartEquiv d₂) := by
  have hfp : S.planarMap.facePerm = S.dartEquiv.symm.permCongr S.facePerm30 := by
    apply Equiv.ext; intro d; apply S.dartEquiv.injective
    rw [Equiv.permCongr_apply, S.dartEquiv.apply_symm_apply, PlanarMap.facePerm_apply]
    change S.dartEquiv (S.rotPerm d.symm) = S.face30 (S.dartEquiv d)
    rw [rotPerm, Equiv.permCongr_apply, Equiv.symm_symm]
    have hsym : S.dartEquiv d.symm = S.symm30 (S.dartEquiv d) := by
      rw [← S.graph.dartSymmPerm_apply, S.dartSymmPerm_eq, Equiv.permCongr_apply,
        S.dartEquiv.apply_symm_apply]; rfl
    rw [hsym, rot30, Equiv.Perm.mul_apply, S.dartEquiv.apply_symm_apply]
    exact congrArg S.face30 (S.symm30.left_inv _)
  have hstep : ∀ x : Fin 30, S.faceOf (S.facePerm30 x) = S.faceOf x := fun x ↦ S.face_inv x
  have hz : ∀ m : ℤ, ∀ x : Fin 30, S.faceOf ((S.facePerm30 ^ m) x) = S.faceOf x := fun m ↦
    Int.induction_on m (fun _ ↦ rfl)
      (fun _ ih x ↦ by rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hstep])
      (fun _ ih x ↦ by
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
        simpa using (hstep (S.facePerm30⁻¹ x)).symm)
  change S.planarMap.facePerm.SameCycle d₁ d₂ ↔ _
  rw [hfp, permCongr_sameCycle_iff_tv, Equiv.symm_symm]
  constructor
  · rintro ⟨m, hm⟩; rw [← hm]; exact (hz m _).symm
  · intro hid
    have h1 := sameCycle_of_iter_bool S.facePerm30 (S.face_cyc (S.dartEquiv d₁))
    have h2 := sameCycle_of_iter_bool S.facePerm30 (S.face_cyc (S.dartEquiv d₂))
    rw [hid] at h1
    exact h1.symm.trans h2

theorem sface_eq_iff (S : TenVertSpec) {a b : Fin 30} :
    S.sface a = S.sface b ↔ S.faceOf a = S.faceOf b := by
  change Quotient.mk (Equiv.Perm.SameCycle.setoid S.planarMap.facePerm) (S.sd0 a) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid S.planarMap.facePerm) (S.sd0 b) ↔ _
  rw [Quotient.eq]
  change S.planarMap.SameFace (S.dartEquiv.symm a) (S.dartEquiv.symm b) ↔ _
  rw [S.sameFace_iff, S.dartEquiv.apply_symm_apply, S.dartEquiv.apply_symm_apply]

theorem sface_mem_innerFaces_iff (S : TenVertSpec) (k : Fin 30) :
    S.sface k ∈ S.toCombinatorialFoam.innerFaces ↔ S.faceOf k ≠ 0 := by
  have houter : S.toCombinatorialFoam.outerFace = S.sface (S.dartIdx 0 1) := by
    rw [CombinatorialFoam.outerFace_def, sface]
    apply congrArg (Quotient.mk _)
    apply Dart.ext
    have hp := S.pair_idx 0 1 S.adj_outer.1
    change (tv0 0, tv0 1) = (S.sd0 (S.dartIdx 0 1)).toProd
    exact Prod.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) hp.symm))
      (Subtype.ext (congrArg (fun x ↦ x.2.1) hp.symm))
  rw [CombinatorialFoam.mem_innerFaces_iff, ne_eq, houter, S.sface_eq_iff, S.outer_face_eq.2.2.2]

theorem sface_ne (S : TenVertSpec) {a b : Fin 30} (h : S.faceOf a ≠ S.faceOf b) :
    S.sface a ≠ S.sface b :=
  fun hq ↦ h (S.sface_eq_iff.mp hq)

theorem sfaceSize (S : TenVertSpec) (k : Fin 30) :
    faceSize S.toCombinatorialFoam.M (S.sface k) =
      (Finset.univ.filter fun j : Fin 30 ↦ S.faceOf j = S.faceOf k).card := by
  classical
  have _ : Finite S.graph.Dart := S.planarMap.finite_dart
  have _ : Fintype S.graph.Dart := Fintype.ofEquiv (Fin 30) S.dartEquiv.symm
  have hsz : faceSize S.toCombinatorialFoam.M (S.sface k) =
      faceSize S.planarMap (Quotient.mk (Equiv.Perm.SameCycle.setoid S.planarMap.facePerm)
        (S.sd0 k)) := rfl
  rw [hsz, faceSize_eq_card_sameFace]
  refine Finset.card_bij (fun d _ ↦ S.dartEquiv d) (fun d hd ↦ ?_)
    (fun _ _ _ _ h ↦ S.dartEquiv.injective h) (fun j hj ↦ ?_)
  · rw [Finset.mem_filter] at hd ⊢
    exact ⟨Finset.mem_univ _, ((S.sameFace_iff _ _).mp hd.2).symm.trans
      (congrArg S.faceOf (S.dartEquiv.apply_symm_apply k))⟩
  · rw [Finset.mem_filter] at hj
    refine ⟨S.dartEquiv.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (S.sameFace_iff _ _).mpr ?_⟩, S.dartEquiv.apply_symm_apply j⟩
    rw [S.dartEquiv.apply_symm_apply, S.dartEquiv.apply_symm_apply, hj.2]

theorem sd_symm (S : TenVertSpec) (k : Fin 30) : (S.sd k).symm = S.sd (S.symm30 k) :=
  S.dartEquiv.injective (by
    change S.dartEquiv (S.graph.dartSymmPerm (S.sd0 k)) = S.dartEquiv (S.sd0 (S.symm30 k))
    rw [S.dartSymmPerm_eq, Equiv.permCongr_apply, Equiv.symm_symm, S.dartEquiv.apply_symm_apply,
      S.dartEquiv.apply_symm_apply, S.dartEquiv.apply_symm_apply])

theorem sd_rot (S : TenVertSpec) (k : Fin 30) :
    S.toCombinatorialFoam.M.rot (S.sd k) = S.sd (S.rot30 k) :=
  S.dartEquiv.injective (by
    change S.dartEquiv (S.rotPerm (S.sd0 k)) = S.dartEquiv (S.sd0 (S.rot30 k))
    rw [rotPerm, Equiv.permCongr_apply, Equiv.symm_symm, S.dartEquiv.apply_symm_apply,
      S.dartEquiv.apply_symm_apply, S.dartEquiv.apply_symm_apply])

theorem sd_rotInv (S : TenVertSpec) (k : Fin 30) :
    S.toCombinatorialFoam.M.rot⁻¹ (S.sd k) = S.sd (S.rot30⁻¹ k) := by
  apply S.toCombinatorialFoam.M.rot.injective
  have hl : S.toCombinatorialFoam.M.rot (S.toCombinatorialFoam.M.rot⁻¹ (S.sd k)) = S.sd k :=
    S.toCombinatorialFoam.M.rot.apply_symm_apply (S.sd k)
  have hr : S.rot30 (S.rot30⁻¹ k) = k := S.rot30.apply_symm_apply k
  rw [hl, S.sd_rot, hr]

theorem isBoundaryVertex_iff (S : TenVertSpec) (i : Fin 10) :
    S.toCombinatorialFoam.isBoundaryVertex (S.tv i) ↔ i.1 < 3 := by
  change tv0 i ∈ outerList ↔ i.1 < 3
  fin_cases i <;> simp [outerList, Subtype.ext_iff]

theorem edgeNeighbors_pair (S : TenVertSpec) (k : Fin 30)
    (h1 : S.faceOf k ≠ 0) (h2 : S.faceOf (S.symm30 k) ≠ 0)
    [DecidableEq (FaceId S.toCombinatorialFoam.M)] :
    edgeNeighbors S.toCombinatorialFoam s((S.sd k).fst, (S.sd k).snd) =
      {S.sface k, S.sface (S.symm30 k)} := by
  have he1 : S.sface k ∈ edgeNeighbors S.toCombinatorialFoam s((S.sd k).fst, (S.sd k).snd) :=
    (mem_edgeNeighbors_iff _ _ _).mpr ⟨(S.sface_mem_innerFaces_iff k).mpr h1, S.sd k, rfl, rfl⟩
  have he2 : S.sface (S.symm30 k) ∈
      edgeNeighbors S.toCombinatorialFoam s((S.sd k).fst, (S.sd k).snd) :=
    (mem_edgeNeighbors_iff _ _ _).mpr
      ⟨(S.sface_mem_innerFaces_iff _).mpr h2, S.sd (S.symm30 k),
        by rw [← S.sd_symm k]; exact Sym2.eq_swap, rfl⟩
  refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      [exact he1; exact (Finset.mem_singleton.mp hx) ▸ he2])
  rw [mem_edgeNeighbors_iff] at hx
  rcases hx.2 with ⟨d', hd', rfl⟩
  rcases Sym2.eq_iff.mp hd' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [show d' = S.sd k from Dart.ext _ _ (Prod.ext ha hb)]; simp [sface]
  · rw [show d' = (S.sd k).symm from Dart.ext _ _ (Prod.ext ha hb), S.sd_symm]; simp [sface]

private lemma vertexNeighbor_eq (S : TenVertSpec) {d₀ d' : S.toCombinatorialFoam.G.Dart}
    (hfst : d'.symm.fst = d₀.fst) (hd'_fst : d'.fst ∉ s(d₀.fst, d₀.snd))
    (hfp : (S.toCombinatorialFoam.M.facePerm d').snd ∉ s(d₀.fst, d₀.snd)) :
    d' = (S.toCombinatorialFoam.M.rot d₀).symm := by
  rcases rot_orbit_of_cubic S.toCombinatorialFoam.cubic S.toCombinatorialFoam.M hfst with h | h | h
  · exact (hd'_fst (by
      rw [show d' = d₀.symm by simpa using congrArg Dart.symm h]; exact Sym2.mem_mk_right _ _)).elim
  · simpa using congrArg Dart.symm h
  · have hr : S.toCombinatorialFoam.M.rot d'.symm = d₀ := by
      simpa using congrArg S.toCombinatorialFoam.M.rot h
    exact (hfp (by
      change (S.toCombinatorialFoam.M.rot d'.symm).snd ∈ _; rw [hr]
      exact Sym2.mem_mk_right _ _)).elim

theorem vertexNeighbors_subset (S : TenVertSpec) (k : Fin 30)
    {f : FaceId S.toCombinatorialFoam.M}
    (hf : f ∈ vertexNeighbors S.toCombinatorialFoam s((S.sd k).fst, (S.sd k).snd)) :
    f = S.sface (S.symm30 (S.rot30 k)) ∨ f = S.sface (S.symm30 (S.rot30 (S.symm30 k))) := by
  rw [mem_vertexNeighbors_iff] at hf
  rcases hf.2 with ⟨d', hd'_snd, hd'_fst, hfp, rfl⟩
  rcases Sym2.mem_iff.mp hd'_snd with hfst | hsnd
  · rw [S.vertexNeighbor_eq hfst hd'_fst hfp, S.sd_rot, S.sd_symm]; left; rfl
  · rw [Sym2.eq_swap] at hd'_fst hfp
    rw [S.vertexNeighbor_eq (d₀ := (S.sd k).symm) hsnd hd'_fst hfp, S.sd_symm, S.sd_rot,
      S.sd_symm]; right; rfl

theorem mem_vertexNeighbors30 (S : TenVertSpec) (k j : Fin 30)
    (hj : S.faceOf j ≠ 0) (hsnd : (S.sd j).snd ∈ s((S.sd k).fst, (S.sd k).snd))
    (hfst1 : (S.dartPair j).1 ≠ (S.dartPair k).1)
    (hfst2 : (S.dartPair j).1 ≠ (S.dartPair k).2)
    (hfp1 : (S.dartPair (S.face30 j)).2 ≠ (S.dartPair k).1)
    (hfp2 : (S.dartPair (S.face30 j)).2 ≠ (S.dartPair k).2) :
    S.sface j ∈ vertexNeighbors S.toCombinatorialFoam s((S.sd k).fst, (S.sd k).snd) := by
  have hfp_snd : (S.toCombinatorialFoam.M.facePerm (S.sd j)).snd =
      S.tv (S.dartPair (S.face30 j)).2 := by
    rw [PlanarMap.facePerm_apply, S.sd_symm, S.sd_rot]
    have hsm : S.rot30 (S.symm30 j) = S.face30 j := by
      rw [rot30_apply]; exact congrArg S.face30 (S.symm30.left_inv j)
    rw [hsm, sd_snd]
  refine (mem_vertexNeighbors_iff _ _ _).mpr
    ⟨(S.sface_mem_innerFaces_iff j).mpr hj, S.sd j, hsnd, ?_, ?_, rfl⟩
  · intro hm; rw [sd_fst, sd_fst, sd_snd] at hm
    rcases Sym2.mem_iff.mp hm with h | h <;>
      [exact hfst1 (S.tv_inj h); exact hfst2 (S.tv_inj h)]
  · rw [hfp_snd, sd_fst, sd_snd]; intro hm
    rcases Sym2.mem_iff.mp hm with h | h <;>
      [exact hfp1 (S.tv_inj h); exact hfp2 (S.tv_inj h)]

end TenVertSpec

end Papers.arxiv_2101_00966
