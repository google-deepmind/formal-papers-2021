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

public import Papers.arxiv_2111_07845.ResolvingBasisDefs

import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ambient Terminal Bridge, Clean Terminal Bounds, and Spine Projection Lemmas

Establishes the attachment-set cardinalities on Type A, Type B, and Type C components, the ambient
terminal-vertex bridge `isTerminalOf_ambient_of_isCleanTerminal`, the cardinality bound and Type C
nonemptiness of `cleanTerminalBasis`, singleton metric generation on finite path graphs, and
characterizations of `compProj` on spine and terminal-branch vertices, from Sections 3.1–3.3 of
Bousquet, Deschamps, Parreau, and Pelayo (`arXiv:2111.07845v2`,
`main.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_07845.ncard_compAttachSet_of_typeAB`,
  `Papers.arxiv_2111_07845.ncard_compAttachSet_of_isTypeCComp`
* `Papers.arxiv_2111_07845.isTerminalOf_ambient_of_isCleanTerminal`,
  `Papers.arxiv_2111_07845.card_cleanTerminalBasis_le`,
  `Papers.arxiv_2111_07845.cleanTerminalBasis_nonempty_of_isTypeCComp`
* `Papers.arxiv_2111_07845.isMetricGenerator_singleton_of_isPathGraph_degree_eq_one`,
  `Papers.arxiv_2111_07845.compProj_eq_self_of_mem_spine`,
  `Papers.arxiv_2111_07845.compProj_eq_of_mem_terminalBranch`
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Attachment Counts, Ambient Terminal Bridge, and Clean Terminal Basis Bounds -/

section CleanTerminalProps

variable {V : Type*} [Fintype V]

/-- Canonical graph embedding `compGraph H ↪g G` given by `Subtype.val`. -/
abbrev compGraphEmb {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : compGraph H ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

/-- Distinct neighbors `c₁ ≠ c₂` of a vertex `v` in a tree `T` define disjoint branches
`T.bridgeReachSet c₁ v` and `T.bridgeReachSet c₂ v`. -/
theorem disjoint_bridgeReachSet_of_ne_neighbors {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {v c₁ c₂ : W} (hc₁ : T.Adj v c₁) (hc₂ : T.Adj v c₂) (hc₁₂ : c₁ ≠ c₂) :
    Disjoint (T.bridgeReachSet c₁ v) (T.bridgeReachSet c₂ v) := by
  classical
  have hbr₁ : T.IsBridge s(c₁, v) :=
    (isBridge_iff_forall_cycle_notMem hc₁.symm).mpr fun _ cy hcy ↦ (hT.isAcyclic cy hcy).elim
  have hbr₂ : T.IsBridge s(c₂, v) :=
    (isBridge_iff_forall_cycle_notMem hc₂.symm).mpr fun _ cy hcy ↦ (hT.isAcyclic cy hcy).elim
  have hc₂_vc₁ : c₂ ∈ T.bridgeReachSet v c₁ := by
    have hs_ne : s(v, c₂) ≠ s(v, c₁) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun ⟨_, h'⟩ ↦ hc₁₂ h'.symm) (fun ⟨h', _⟩ ↦ hc₁.ne h')
    exact (hc₂.mem_bridgeReachSet_iff hs_ne).mp (T.self_mem_bridgeReachSet v c₁)
  refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
  obtain ⟨q⟩ := mem_bridgeReachSet.mp hu₂
  let qT := (q.mapLe (deleteEdges_le _)).toPath
  have hv_not : v ∉ qT.1.support := fun hvs ↦
    hbr₂.notMem_bridgeReachSet (hbr₂.mem_bridgeReachSet_of_mem_support_of_isPath qT.2
      (T.self_mem_bridgeReachSet c₂ v) hu₂ hvs)
  have he₁_not : s(v, c₁) ∉ qT.1.edges := fun hed ↦
    hv_not (qT.1.mem_support_of_mem_edges hed (Sym2.mem_mk_left v c₁))
  exact Set.disjoint_left.mp hbr₁.disjoint_bridgeReachSet hu₁
    (mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hc₂_vc₁).trans
      (reachable_deleteEdges_iff_exists_walk.mpr ⟨qT.1, he₁_not⟩)))

/-- For any neighbor `c` of `v` in a tree `T` distinct from `(hT.uniquePath x v).penultimate`,
`x` lies on the `v`-side `T.bridgeReachSet v c` of the bridge `s(v, c)`. -/
theorem start_mem_bridgeReachSet_of_ne_penultimate {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {x v c : W} (hvc : T.Adj v c) (hcbad : c ≠ (hT.uniquePath x v).penultimate) :
    x ∈ T.bridgeReachSet v c := by
  classical
  by_cases hvx : v = x
  · rw [hvx]; exact T.self_mem_bridgeReachSet x c
  · let p := hT.uniquePath x v; have hp : p.IsPath := hT.uniquePath_isPath x v
    have hadj_vp : T.Adj v p.penultimate :=
      (p.adj_penultimate (Walk.not_nil_of_ne (Ne.symm hvx))).symm
    have hm : p.penultimate ∈ p.support := p.getVert_mem_support _
    have hv_not := Walk.endpoint_notMem_support_takeUntil hp hm hadj_vp.ne
    have he_not : s(v, c) ∉ (p.takeUntil p.penultimate hm).edges := fun hed ↦
      hv_not ((p.takeUntil _ hm).mem_support_of_mem_edges hed (Sym2.mem_mk_left v c))
    have he_ne : s(v, p.penultimate) ≠ s(v, c) := fun heq ↦
      (Sym2.eq_iff.mp heq).elim (fun ⟨_, h⟩ ↦ hcbad h.symm) (fun ⟨h, _⟩ ↦ hvc.ne h)
    exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨Walk.cons hadj_vp (p.takeUntil p.penultimate hm).reverse, by
        simp only [Walk.edges_cons, List.mem_cons, not_or, Walk.edges_reverse, List.mem_reverse]
        exact ⟨he_ne.symm, he_not⟩⟩)

/-- On a Type A or Type B component `H` with distinct attachment vertices `x ≠ y`,
`compAttachSet H = {x, y}`. -/
theorem compAttachSet_eq_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {x y : compVerts H} {α β : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hβ : β ∈ junctionSetM hG hc)
    (hxa : G.Adj x.1 α) (hyb : G.Adj y.1 β) : compAttachSet H = {x, y} := by
  classical
  have hcard : (compBoundaryEdges H).card = 2 := hAB.elim (·.1) (·.1)
  have hp_eq := eq_pair_compBoundaryPairs hcard (p₁ := (x.1, α)) (p₂ := (y.1, β))
    (mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa⟩)
    (mem_compBoundaryPairs_iff.mpr ⟨y.2, hβ, hyb⟩)
    (fun h ↦ hxy (Subtype.ext (congrArg Prod.fst h)))
  ext u; simp only [mem_compAttachSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨m, hmM, hum⟩ ↦ ?_, ?_⟩
  · have hup : (u.1, m) ∈ compBoundaryPairs H := mem_compBoundaryPairs_iff.mpr ⟨u.2, hmM, hum⟩
    rcases Finset.mem_insert.mp (hp_eq ▸ hup) with h1 | h2
    · exact Or.inl (Subtype.ext (congrArg Prod.fst h1))
    · exact Or.inr (Subtype.ext (congrArg Prod.fst (Finset.mem_singleton.mp h2)))
  · rintro (rfl | rfl)
    · exact ⟨α, hα, hxa⟩
    · exact ⟨β, hβ, hyb⟩

/-- On a Type A or Type B component `H`, `(compAttachSet H).ncard = 2`. -/
theorem ncard_compAttachSet_of_typeAB {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) : (compAttachSet H).ncard = 2 := by
  obtain ⟨x, y, α, β, hxy, hα, hβ, hxa, hyb, -⟩ := exists_attach_of_typeAB hAB
  rw [compAttachSet_eq_pair hAB hxy hα hβ hxa hyb, Set.ncard_pair hxy]

/-- On a Type C component `H`, `compAttachSet H = {typeCAttach hC}`. -/
theorem compAttachSet_eq_singleton_of_isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H) :
    compAttachSet H = {typeCAttach hC} := by
  ext u; exact ⟨eq_typeCAttach_of_mem_compAttachSet hC,
    fun h ↦ h.symm ▸ typeCAttach_mem_compAttachSet hC⟩

/-- On a Type C component `H`, `(compAttachSet H).ncard = 1`. -/
theorem ncard_compAttachSet_of_isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H) :
    (compAttachSet H).ncard = 1 := by
  rw [compAttachSet_eq_singleton_of_isTypeCComp hC, Set.ncard_singleton]

/-- Component degree is at most ambient degree at every vertex `u : compVerts H`. -/
theorem compGraph_degree_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (u : compVerts H) :
    (compGraph H).degree u ≤ G.degree u.1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have himg : Subtype.val '' (compGraph H).neighborSet u ⊆ G.neighborSet u.1 := by
    rintro _ ⟨w, huw, rfl⟩; exact huw
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
    (Set.ncard_le_ncard himg (Set.toFinite _))

/-- Ambient degree equals component degree for every vertex `u ∉ compAttachSet H`. -/
theorem degree_eq_compGraph_degree_of_notMem_compAttachSet {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {u : compVerts H}
    (hu : u ∉ compAttachSet H) : G.degree u.1 = (compGraph H).degree u := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have himg : Subtype.val '' (compGraph H).neighborSet u = G.neighborSet u.1 := by
    ext z; simp only [Set.mem_image, mem_neighborSet, compGraph_adj]
    refine ⟨fun ⟨w, huw, h⟩ ↦ h ▸ huw, fun huz ↦ ?_⟩
    by_cases hzH : z ∈ compVerts H
    · exact ⟨⟨z, hzH⟩, huz, rfl⟩
    · exact (hu (mem_compAttachSet_iff.mpr
        ⟨z, mem_junctionSetM_of_adj_compVerts u.2 hzH huz, huz⟩)).elim
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- A degree-2 internal path in `compGraph H` from a degree-1 vertex `u` to an ambient major
vertex `v.1` avoiding `compAttachSet H` outside `v` certifies `IsTerminalOf G u.1 v.1`. -/
theorem isTerminalOf_ambient_of_compGraph_degTwo_path {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {u v : compVerts H}
    (huv_ne : u ≠ v) (hu1 : (compGraph H).degree u = 1) (hv3 : 3 ≤ G.degree v.1)
    {p : (compGraph H).Walk u v} (hp : p.IsPath)
    (hdeg2 : ∀ w ∈ p.support, w ≠ u → w ≠ v → (compGraph H).degree w = 2)
    (hno_att : ∀ w ∈ p.support, w ≠ v → w ∉ compAttachSet H) :
    IsTerminalOf G u.1 v.1 := by
  have huG1 : G.degree u.1 = 1 :=
    (degree_eq_compGraph_degree_of_notMem_compAttachSet
      (hno_att u p.start_mem_support huv_ne)).trans hu1
  have hpG : (p.map (compGraphEmb H).toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]; exact hp.support_nodup.map (compGraphEmb H).injective
  refine (isTerminalOf_iff_exists_degTwo_path hG).mpr
    ⟨huG1, hv3, p.map (compGraphEmb H).toHom, hpG, fun z hz hzu hzv ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz; obtain ⟨w, hwp, rfl⟩ := hz
  have hwu : w ≠ u := fun h ↦ hzu (congrArg Subtype.val h)
  have hwv : w ≠ v := fun h ↦ hzv (congrArg Subtype.val h)
  exact (degree_eq_compGraph_degree_of_notMem_compAttachSet (hno_att w hwp hwv)).trans
    (hdeg2 w hwp hwu hwv)

/-- Every clean terminal vertex `u` of `v` in `compGraph H` is a terminal vertex of `v.1` in the
ambient graph `G`. -/
theorem isTerminalOf_ambient_of_isCleanTerminal {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {u v : compVerts H}
    (hclean : IsCleanTerminal H u v) : IsTerminalOf G u.1 v.1 := by
  obtain ⟨huv, hno_att⟩ := isCleanTerminal_iff.mp hclean
  obtain ⟨hp, hdeg2⟩ := terminalPath_spec (isTree_compGraph H).connected huv
  exact isTerminalOf_ambient_of_compGraph_degTwo_path (terminalPath_ne huv) huv.degree_eq_one
    (huv.isMajorVertex.three_le_degree.trans (compGraph_degree_le_degree v)) hp hdeg2 hno_att

/-- For every `v : compVerts H`, the number of clean terminal vertices of `v` in `H` is at most
`terminalDegree G v.1`. -/
theorem ncard_isCleanTerminal_le_terminalDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (v : compVerts H) :
    ({u : compVerts H | IsCleanTerminal H u v}).ncard ≤ terminalDegree G v.1 := by
  rw [terminalDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨u, hu, rfl⟩; exact isTerminalOf_ambient_of_isCleanTerminal hu

/-- Upper bound on `(cleanTerminalBasis H).card` in terms of ambient exterior major vertices inside
`compVerts H`. -/
theorem card_cleanTerminalBasis_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (cleanTerminalBasis H).card ≤
      ∑ w ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G),
        (terminalDegree G w - 1) := by
  classical
  rw [card_cleanTerminalBasis_eq]
  let MH := Finset.univ.filter (IsMajorVertex (compGraph H))
  have hle1 : ∑ v ∈ MH, (({u : compVerts H | IsCleanTerminal H u v}).ncard - 1) ≤
      ∑ v ∈ MH, (terminalDegree G v.1 - 1) :=
    Finset.sum_le_sum fun v _ ↦ Nat.sub_le_sub_right (ncard_isCleanTerminal_le_terminalDegree v) 1
  have hmap : ∑ v ∈ MH, (terminalDegree G v.1 - 1) =
      ∑ w ∈ MH.map ⟨Subtype.val, Subtype.val_injective⟩, (terminalDegree G w - 1) :=
    (Finset.sum_map MH ⟨Subtype.val, Subtype.val_injective⟩ (fun w ↦ terminalDegree G w - 1)).symm
  refine (hle1.trans_eq hmap).trans ?_
  refine Finset.sum_le_sum_of_ne_zero fun w hw hnez ↦ ?_
  obtain ⟨v, hvM, rfl⟩ := Finset.mem_map.mp hw
  have hv3 : 3 ≤ G.degree v.1 :=
    (Finset.mem_filter.mp hvM).2.three_le_degree.trans (compGraph_degree_le_degree v)
  have hpos : 0 < terminalDegree G v.1 := Nat.pos_of_ne_zero fun h0 ↦ hnez (by simp [h0])
  exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr v.2,
    isExteriorMajorVertex_iff.mpr ⟨isMajorVertex_iff.mpr hv3, hpos⟩⟩

/-- On any non-path Type C component `H`, `cleanTerminalBasis H` is nonempty. -/
theorem cleanTerminalBasis_nonempty_of_isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) (hnp : ¬ IsPathGraph (compGraph H)) :
    (cleanTerminalBasis H).Nonempty := by
  classical
  have hT := isTree_compGraph H
  obtain ⟨w₀, hw₀M, -⟩ := exists_major_two_le_terminalDegree hT hnp
  let MT := Finset.univ.filter (IsMajorVertex (compGraph H))
  obtain ⟨v, hvM, hvmax⟩ := MT.exists_max_image ((compGraph H).dist (typeCAttach hC))
    ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀M⟩⟩
  have hvmaj : IsMajorVertex (compGraph H) v := (Finset.mem_filter.mp hvM).2
  let bad := (hT.uniquePath (typeCAttach hC) v).penultimate
  have hrem : 2 ≤ ((compGraph H).neighborFinset v \ {bad}).card := by
    have hle := Finset.le_card_sdiff {bad} ((compGraph H).neighborFinset v)
    rw [Finset.card_singleton, card_neighborFinset_eq_degree] at hle
    have := hvmaj.three_le_degree; omega
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < ((compGraph H).neighborFinset v \ {bad}).card)
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hc₁ hc₂
  have hclean_in : ∀ c : compVerts H, (compGraph H).Adj v c → c ≠ bad →
      ∃ u ∈ (compGraph H).bridgeReachSet c v, IsCleanTerminal H u v := fun c hvc hcbad ↦ by
    have hbr : (compGraph H).IsBridge s(c, v) :=
      (isBridge_iff_forall_cycle_notMem hvc.symm).mpr fun _ cy hcy ↦ (hT.isAcyclic cy hcy).elim
    have hx_side := start_mem_bridgeReachSet_of_ne_penultimate hT hvc hcbad
    have hno_maj : ∀ w ∈ (compGraph H).bridgeReachSet c v, ¬ IsMajorVertex (compGraph H) w :=
      fun w hw hwm ↦ by
        have hle := hvmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwm⟩)
        have hd := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr) hx_side hw
        omega
    obtain ⟨u, hu_in, hu_deg1, hpath⟩ := exists_deg_one_path_in_branch hT hvc
    have huv : IsTerminalOf (compGraph H) u v :=
      (isTerminalOf_iff_exists_degTwo_path hT.connected).mpr
        ⟨hu_deg1, hvmaj.three_le_degree, hT.uniquePath u v, hT.uniquePath_isPath u v,
          fun y hy hyu hyv ↦ (hpath y hy hyv).2 hyu hno_maj⟩
    refine ⟨u, hu_in, isCleanTerminal_iff.mpr ⟨huv, fun w hw hwv hw_att ↦ ?_⟩⟩
    have htp_eq : terminalPath hT.connected huv = hT.uniquePath u v :=
      hT.uniquePath_eq_of_isPath (terminalPath_spec hT.connected huv).1
    have hw_in : w ∈ (compGraph H).bridgeReachSet c v := (hpath w (htp_eq ▸ hw) hwv).1
    exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet
      ((congrArg (· ∈ (compGraph H).bridgeReachSet c v)
        (eq_typeCAttach_of_mem_compAttachSet hC hw_att)).mp hw_in) hx_side
  obtain ⟨u₁, hu₁_in, hu₁_cl⟩ := hclean_in c₁ hc₁.1 hc₁.2
  obtain ⟨u₂, hu₂_in, hu₂_cl⟩ := hclean_in c₂ hc₂.1 hc₂.2
  have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ Set.disjoint_left.mp
    (disjoint_bridgeReachSet_of_ne_neighbors hT hc₁.1 hc₂.1 hc₁₂) hu₁_in (heq ▸ hu₂_in)
  have hnc2 : 2 ≤ ({u : compVerts H | IsCleanTerminal H u v}).ncard :=
    Nat.succ_le_of_lt ((Set.one_lt_ncard (Set.toFinite _)).mpr ⟨u₁, hu₁_cl, u₂, hu₂_cl, hu₁₂⟩)
  have hpos_v : 1 ≤ ({u : compVerts H | IsCleanTerminal H u v}).ncard - 1 := by omega
  refine Finset.card_pos.mp ?_
  rw [card_cleanTerminalBasis_eq]
  exact hpos_v.trans (Finset.single_le_sum
    (f := fun w ↦ ({u | IsCleanTerminal H u w}).ncard - 1) (fun _ _ ↦ Nat.zero_le _) hvM)

end CleanTerminalProps

/-! ### 2. Path Generators and Spine Projection Characterizations -/

section PathAndSpineProps

variable {V : Type*} [Fintype V]

/-- Every internal vertex along a path in a finite path graph `T` has degree `2`. -/
theorem degree_two_of_internal_on_pathGraph {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hP : IsPathGraph T) {a b y : W} {p : T.Walk a b} (hp : p.IsPath)
    (hy : y ∈ p.support) (hya : y ≠ a) (hyb : y ≠ b) : T.degree y = 2 := by
  classical
  obtain ⟨q₁, q₂, _, _, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hy
  have ha1 : T.Adj y q₁.penultimate := (q₁.adj_penultimate (Walk.not_nil_of_ne hya.symm)).symm
  have ha2 : T.Adj y q₂.snd := q₂.adj_snd (Walk.not_nil_of_ne hyb)
  have hne12 : q₁.penultimate ≠ q₂.snd := fun heq ↦
    (hp_eq ▸ hp).ne_of_mem_support_of_append (T.ne_of_adj ha1).symm
      (q₁.getVert_mem_support _) (heq ▸ q₂.getVert_mem_support 1) rfl
  have hge2 : 2 ≤ T.degree y := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have hle2 :=
    ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hP.isTree.isAcyclic).mp hP).2 y
  omega

/-- Every degree-1 endpoint `e` of a finite path graph `T` generates `T` metrically as `{e}`. -/
theorem isMetricGenerator_singleton_of_isPathGraph_degree_eq_one {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hP : IsPathGraph T) {e : W} (he : T.degree e = 1) :
    T.IsMetricGenerator ({e} : Set W) := by
  have hT := hP.isTree
  rw [hT.connected.isMetricGenerator_iff_dist]; intro a b hab
  refine ⟨e, Set.mem_singleton e, fun hdist ↦ hab ?_⟩
  have hlen_eq : (hT.uniquePath e a).length = (hT.uniquePath e b).length := by
    rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist, hdist]
  rcases path_prefix_or_passes_end_of_degTwo_path (hT.uniquePath_isPath e a) he
    (fun y hy ↦ degree_two_of_internal_on_pathGraph hP (hT.uniquePath_isPath e a) hy)
    (hT.uniquePath_isPath e b) with ⟨_, hbeq⟩ | ⟨hlt, _, _⟩
  · exact (hT.uniquePath e a).getVert_length.symm.trans (hlen_eq ▸ hbeq.symm)
  · omega

/-- Uniqueness characterization of `compProj`: any spine vertex `z` splitting tree distances from
`u` to all spine vertices equals `compProj hAB u`. -/
theorem compProj_eq_of_dist_add {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {u z x y : compVerts H} {α β : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hβ : β ∈ junctionSetM hG hc)
    (hxa : G.Adj x.1 α) (hyb : G.Adj y.1 β)
    (hz : z ∈ ((isTree_compGraph H).uniquePath x y).support)
    (hadd : ∀ w ∈ ((isTree_compGraph H).uniquePath x y).support,
      (compGraph H).dist u w = (compGraph H).dist u z + (compGraph H).dist z w) :
    compProj hAB u = z := by
  obtain ⟨hp_sp, hp_add⟩ := compProj_spec hAB u hxy hα hβ hxa hyb
  have h1 := hadd (compProj hAB u) hp_sp; have h2 := hp_add z hz
  have hcomm : (compGraph H).dist z (compProj hAB u) = (compGraph H).dist (compProj hAB u) z :=
    SimpleGraph.dist_comm
  exact ((isTree_compGraph H).connected _ _).dist_eq_zero_iff.mp (by omega)

/-- Every vertex `z` on the attachment spine `uniquePath x y` satisfies `compProj hAB z = z`. -/
theorem compProj_eq_self_of_mem_spine {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {z x y : compVerts H} {α β : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hβ : β ∈ junctionSetM hG hc)
    (hxa : G.Adj x.1 α) (hyb : G.Adj y.1 β)
    (hz : z ∈ ((isTree_compGraph H).uniquePath x y).support) : compProj hAB z = z :=
  compProj_eq_of_dist_add hAB hxy hα hβ hxa hyb hz fun _ _ ↦ by simp

/-- If `x` lies in the open terminal branch of `(t, v)` in `compGraph H` and the other attachment
vertex `y` does not, then `compProj hAB t = x`. -/
theorem compProj_eq_of_mem_terminalBranch {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {t v x y : compVerts H} {α β : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hβ : β ∈ junctionSetM hG hc)
    (hxa : G.Adj x.1 α) (hyb : G.Adj y.1 β) (htv : IsTerminalOf (compGraph H) t v)
    (hx_br : x ∈ (terminalPath (isTree_compGraph H).connected htv).support ∧ x ≠ v)
    (hy_not : ¬ (y ∈ (terminalPath (isTree_compGraph H).connected htv).support ∧ y ≠ v)) :
    compProj hAB t = x := by
  classical
  have hT := isTree_compGraph H
  let p := terminalPath hT.connected htv
  obtain ⟨hp, hdeg2⟩ := terminalPath_spec hT.connected htv
  let p₁ := p.takeUntil x hx_br.1; have hp₁ : p₁.IsPath := hp.takeUntil hx_br.1
  have hv_not₁ : v ∉ p₁.support := Walk.endpoint_notMem_support_takeUntil hp hx_br.1 hx_br.2.symm
  have hdeg₁ : ∀ z ∈ p₁.support, z ≠ t → z ≠ x → (compGraph H).degree z = 2 :=
    fun z hz hzt _ ↦ hdeg2 z (Walk.support_takeUntil_subset_support p hx_br.1 hz) hzt
      (fun hzv ↦ hv_not₁ (hzv ▸ hz))
  have hx_on_ty : x ∈ (hT.uniquePath t y).support := by
    rcases path_prefix_or_passes_end_of_degTwo_path hp₁ htv.degree_eq_one hdeg₁
        (hT.uniquePath_isPath t y) with ⟨_, hyeq⟩ | ⟨_, hxin, _⟩
    · have hy_p₁ : y ∈ p₁.support := hyeq ▸ p₁.getVert_mem_support _
      exact (hy_not ⟨Walk.support_takeUntil_subset_support p hx_br.1 hy_p₁,
        fun hyv ↦ hv_not₁ (hyv ▸ hy_p₁)⟩).elim
    · exact hxin
  have hty_eq := hT.uniquePath_append_of_mem_support hx_on_ty
  refine compProj_eq_of_dist_add hAB hxy hα hβ hxa hyb (Walk.start_mem_support _) fun w hw ↦ ?_
  have htw_path : ((hT.uniquePath t x).append (hT.uniquePath x w)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath t x).support_nodup,
      (hT.uniquePath_isPath x w).support_nodup.tail, fun q hq1 _ hq2 hqe ↦ ?_⟩
    subst hqe
    have hqx : q ≠ x := fun h ↦ (hT.uniquePath_isPath x w).start_notMem_tail_support (h ▸ hq2)
    have hq_mem : q ∈ (hT.uniquePath x y).support := by
      rw [← hT.uniquePath_append_of_mem_support hw]
      exact Walk.support_subset_support_append_left _ _ (List.mem_of_mem_tail hq2)
    have hq_tail : q ∈ (hT.uniquePath x y).support.tail := by
      cases hup : hT.uniquePath x y with
      | nil =>
        rw [hup, Walk.support_nil, List.mem_singleton] at hq_mem; exact (hqx hq_mem).elim
      | cons _ p' =>
        rw [hup, Walk.support_cons, List.mem_cons] at hq_mem
        simpa [Walk.support_cons] using hq_mem.resolve_left hqx
    have hnd_ty := (hT.uniquePath_isPath t y).support_nodup
    rw [← hty_eq, Walk.support_append] at hnd_ty
    exact (List.nodup_append.mp hnd_ty).2.2 q hq1 q hq_tail rfl
  have hlen := congrArg Walk.length (hT.uniquePath_eq_of_isPath htw_path)
  rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
    hT.uniquePath_length_eq_dist] at hlen
  exact hlen.symm

end PathAndSpineProps

end Papers.arxiv_2111_07845
