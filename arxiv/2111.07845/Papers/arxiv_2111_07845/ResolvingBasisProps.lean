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

public import Papers.arxiv_2111_07845.ResolvingBasisClean

import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Type A, B, and C Component Basis Properties and Global `compBasisUnion` Disjointness

Establishes the metric-generator, spine-projection, and cardinality properties of `compBasisSH`
across Type B (path, `IsTypeB1Star`, and `¬ IsTypeB1Star`), Type A, and Type C (non-path, interior
path, and endpoint-path) components, together with pairwise disjointness and cardinality additivity
of `compBasisUnion`, from Sections 3.1–3.3 of Bousquet, Deschamps, Parreau, and Pelayo
(`arXiv:2111.07845v2`, `main.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_07845.card_compBasisSH_of_isTypeBComp_of_isPathGraph`,
  `Papers.arxiv_2111_07845.isMetricGenerator_compBasisSH_of_isTypeBComp_of_isPathGraph`,
  `Papers.arxiv_2111_07845.exists_mem_compBasisSH_compProj_ne_midpoint_of_isPathGraph`
* `Papers.arxiv_2111_07845.compBasisSH_of_isTypeB1Star`,
  `Papers.arxiv_2111_07845.card_compBasisSH_of_isTypeB1Star_le`,
  `Papers.arxiv_2111_07845.card_compBasisSH_of_isTypeBComp_of_not_isTypeB1Star_le`
* `Papers.arxiv_2111_07845.interior_path_props_of_isTypeCComp`,
  `Papers.arxiv_2111_07845.isTerminalOf_farEndpoint_of_compBorderM_eq_singleton`,
  `Papers.arxiv_2111_07845.eq_of_isTypeCComp_compBasisSH_eq_empty`,
  `Papers.arxiv_2111_07845.card_compBasisUnion_eq_sum`
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Type B Component Properties (Path, `IsTypeB1Star`, and `¬ IsTypeB1Star`) -/

section TypeBProps

variable {V : Type*} [Fintype V]

private lemma exists_typeBPath_endpoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hP : IsPathGraph (compGraph H)) :
    ∃ t : compVerts H, (compGraph H).degree t = 1 ∧
      compProj (Or.inr hB) t ∈ compAttachSet H ∧
      compProj (Or.inr hB) t ≠ compMidpoint (Or.inr hB) := by
  classical
  have hT := isTree_compGraph H
  rcases id hB with ⟨_, x₀, hx₀, y₀, hy₀, α, hα, hxy₀, hxa₀, hya₀⟩
  let x : compVerts H := ⟨x₀, hx₀⟩; let y : compVerts H := ⟨y₀, hy₀⟩
  have hxy : x ≠ y := fun h ↦ hxy₀ (congrArg Subtype.val h)
  have hend_of_attach : ∀ a b : compVerts H, a ≠ b → G.Adj a.1 α → G.Adj b.1 α →
      ∃ t : compVerts H, (compGraph H).degree t = 1 ∧ compProj (Or.inr hB) t = a :=
    fun a b hab haα hbα ↦ by
      have hdeg_le2 :=
        ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT.isAcyclic).mp hP).2 a
      let p := hT.uniquePath b a
      have hadj_ap : (compGraph H).Adj a p.penultimate :=
        (p.adj_penultimate (Walk.not_nil_of_ne hab.symm)).symm
      have hdeg_pos : 1 ≤ (compGraph H).degree a := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨p.penultimate, (mem_neighborFinset _ a _).mpr hadj_ap⟩
      by_cases hd1 : (compGraph H).degree a = 1
      · exact ⟨a, hd1, compProj_eq_self_of_mem_spine (Or.inr hB) hab hα hα haα hbα
          (Walk.start_mem_support _)⟩
      · have hrem : 0 < ((compGraph H).neighborFinset a \ {p.penultimate}).card := by
          have hle := Finset.le_card_sdiff {p.penultimate} ((compGraph H).neighborFinset a)
          rw [Finset.card_singleton, card_neighborFinset_eq_degree] at hle; omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hrem
        rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hc
        obtain ⟨t, ht_in, ht1, -⟩ := exists_deg_one_path_in_branch hT hc.1
        have hbr : (compGraph H).IsBridge s(c, a) :=
          (isBridge_iff_forall_cycle_notMem hc.1.symm).mpr
            fun _ cy hcy ↦ (hT.isAcyclic cy hcy).elim
        have hb_side := start_mem_bridgeReachSet_of_ne_penultimate hT hc.1 hc.2
        refine ⟨t, ht1, compProj_eq_of_dist_add (Or.inr hB) hab hα hα haα hbα
          (Walk.start_mem_support _) fun w hw ↦ ?_⟩
        have hw_side : w ∈ (compGraph H).bridgeReachSet a c :=
          (Sym2.eq_swap ▸ hbr).mem_bridgeReachSet_of_mem_support_of_isPath
            (hT.uniquePath_isPath a b) ((compGraph H).self_mem_bridgeReachSet a c) hb_side hw
        have hd_tw := hT.connected.dist_eq_add_one_add_of_isBridge hbr ht_in hw_side
        have hd_ta := hT.connected.dist_eq_add_one_add_of_isBridge hbr ht_in
          ((compGraph H).self_mem_bridgeReachSet a c)
        simp only [SimpleGraph.dist_self, add_zero] at hd_ta; omega
  by_cases hyρ : y ≠ compMidpoint (Or.inr hB)
  · obtain ⟨t, ht1, hproj⟩ := hend_of_attach y x hxy.symm hya₀ hxa₀
    exact ⟨t, ht1, hproj ▸ mem_compAttachSet_iff.mpr ⟨α, hα, hya₀⟩, hproj ▸ hyρ⟩
  · push Not at hyρ
    obtain ⟨t, ht1, hproj⟩ := hend_of_attach x y hxy hxa₀ hya₀
    exact ⟨t, ht1, hproj ▸ mem_compAttachSet_iff.mpr ⟨α, hα, hxa₀⟩, hproj ▸ hyρ ▸ hxy⟩

/-- On a path Type B component `H`, `(compBasisSH H).card = 1`. -/
theorem card_compBasisSH_of_isTypeBComp_of_isPathGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hP : IsPathGraph (compGraph H)) : (compBasisSH H).card = 1 := by
  obtain ⟨t, -, -, -, heq⟩ :=
    compBasisSH_of_isTypeBComp_of_isPathGraph_aux hB hP (exists_typeBPath_endpoint hB hP)
  rw [heq, Finset.card_singleton]

/-- On a path Type B component `H`, `Subtype.val ⁻¹' (compBasisSH H)` generates `compGraph H`. -/
theorem isMetricGenerator_compBasisSH_of_isTypeBComp_of_isPathGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hP : IsPathGraph (compGraph H)) :
    (compGraph H).IsMetricGenerator (Subtype.val ⁻¹' (compBasisSH H : Set V)) := by
  obtain ⟨t, ht1, -, -, heq⟩ :=
    compBasisSH_of_isTypeBComp_of_isPathGraph_aux hB hP (exists_typeBPath_endpoint hB hP)
  rw [show Subtype.val ⁻¹' (compBasisSH H : Set V) = ({t} : Set (compVerts H)) by
    rw [heq]; ext u; simp [Subtype.ext_iff]]
  exact isMetricGenerator_singleton_of_isPathGraph_degree_eq_one hP ht1

/-- On a path Type B component `H` with attachment vertices `x ≠ y` adjacent to `α ∈ M`,
`compBasisSH H` contains a vertex whose spine projection is adjacent to `α`, distinct from
`compMidpoint (Or.inr hB)`, and splits ambient distances to all spine vertices additively. -/
theorem exists_mem_compBasisSH_compProj_ne_midpoint_of_isPathGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hP : IsPathGraph (compGraph H)) {x y : compVerts H} {α : V}
    (hxy : x ≠ y) (hα : α ∈ junctionSetM hG hc) (hxa : G.Adj x.1 α) (hya : G.Adj y.1 α) :
    ∃ t ∈ compBasisSH H, ∃ ht : t ∈ compVerts H,
      compProj (Or.inr hB) ⟨t, ht⟩ ≠ compMidpoint (Or.inr hB) ∧
      G.Adj (compProj (Or.inr hB) ⟨t, ht⟩).1 α ∧
      ∀ z ∈ ((isTree_compGraph H).uniquePath x y).support,
        G.dist t z.1 = (compGraph H).dist ⟨t, ht⟩ (compProj (Or.inr hB) ⟨t, ht⟩) +
          G.dist (compProj (Or.inr hB) ⟨t, ht⟩).1 z.1 := by
  obtain ⟨u, -, hu_att, hu_ne, heq⟩ :=
    compBasisSH_of_isTypeBComp_of_isPathGraph_aux hB hP (exists_typeBPath_endpoint hB hP)
  have hmem_pair : compProj (Or.inr hB) u ∈ ({x, y} : Set (compVerts H)) :=
    compAttachSet_eq_pair (Or.inr hB) hxy hα hα hxa hya ▸ hu_att
  have hadj_α : G.Adj (compProj (Or.inr hB) u).1 α := by
    rcases hmem_pair with h | h <;> { rw [h]; assumption }
  refine ⟨u.1, heq ▸ Finset.mem_singleton_self u.1, u.2, hu_ne, hadj_α, fun z hz ↦ ?_⟩
  exact dist_eq_compGraph_dist_compProj_add_dist (Or.inr hB) u fun _ hproj ↦
    congrArg Subtype.val
      ((compProj_eq_self_of_mem_spine (Or.inr hB) hxy hα hα hxa hya hz).symm.trans hproj)

private lemma exists_typeB1Star_basis {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hB1 : IsTypeB1Star H) :
    ∃ (S' : Finset (compVerts H)) (t_keep t_drop : compVerts H),
      t_keep ∈ S' ∧ t_drop ∈ S' ∧ t_keep ≠ t_drop ∧ S'.card = lowerBoundL (compGraph H) ∧
      (compGraph H).IsMetricGenerator (S' : Set (compVerts H)) ∧
      compProj (Or.inr hB1.isTypeBComp) t_keep ∈ compAttachSet H ∧
      compProj (Or.inr hB1.isTypeBComp) t_keep ≠ compMidpoint (Or.inr hB1.isTypeBComp) ∧
      compProj (Or.inr hB1.isTypeBComp) t_drop ∈ compAttachSet H := by
  classical
  obtain ⟨hB, hnp, x, hx_att, y, hy_att, hxy, tx, vx, ty, vy, htx, hty, htxy,
    hx_sp, hx_ne, hy_sp, hy_ne, heq_v, hne_v⟩ := (isTypeB1Star_def H).mp hB1
  obtain ⟨α, hα, hxa⟩ := mem_compAttachSet_iff.mp hx_att
  obtain ⟨β, hβ, hyb⟩ := mem_compAttachSet_iff.mp hy_att
  have hT := isTree_compGraph H
  have hP_term : ∀ u ∈ ({tx, ty} : Finset (compVerts H)),
      ∃ v, IsTerminalOf (compGraph H) u v := fun u hu ↦
    (Finset.mem_insert.mp hu).elim (fun h ↦ ⟨vx, h ▸ htx⟩)
      (fun h ↦ ⟨vy, Finset.mem_singleton.mp h ▸ hty⟩)
  have hP_card : ∀ v, (@Finset.filter (compVerts H) (IsTerminalOf (compGraph H) · v)
      (Classical.decPred _) {tx, ty}).card ≤ terminalDegree (compGraph H) v - 1 := fun v ↦ by
    let F := ({tx, ty} : Finset (compVerts H)).filter (IsTerminalOf (compGraph H) · v)
    change F.card ≤ terminalDegree (compGraph H) v - 1
    by_cases hxF : IsTerminalOf (compGraph H) tx v <;>
      by_cases hyF : IsTerminalOf (compGraph H) ty v
    · have hvx : vx = v := htx.unique hxF; have hvy : vy = v := hty.unique hyF
      have h3 : 3 ≤ terminalDegree (compGraph H) v := hvx ▸ heq_v (hvx.trans hvy.symm)
      have hle2 : F.card ≤ 2 := (Finset.card_filter_le _ _).trans_eq (Finset.card_pair htxy)
      omega
    · have hvx : vx = v := htx.unique hxF
      have hvxy : vx ≠ vy := fun h ↦ hyF (h.symm.trans hvx ▸ hty)
      have h2 : 2 ≤ terminalDegree (compGraph H) v := hvx ▸ (hne_v hvxy).1
      have hsub : F ⊆ {tx} := fun u hu ↦ by
        obtain ⟨hu_in, htu⟩ := Finset.mem_filter.mp hu
        exact (Finset.mem_insert.mp hu_in).elim Finset.mem_singleton.mpr
          fun h2' ↦ (hyF (Finset.mem_singleton.mp h2' ▸ htu)).elim
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton tx); omega
    · have hvy : vy = v := hty.unique hyF
      have hvxy : vx ≠ vy := fun h ↦ hxF (h.trans hvy ▸ htx)
      have h2 : 2 ≤ terminalDegree (compGraph H) v := hvy ▸ (hne_v hvxy).2
      have hsub : F ⊆ {ty} := fun u hu ↦ by
        obtain ⟨hu_in, htu⟩ := Finset.mem_filter.mp hu
        exact (Finset.mem_insert.mp hu_in).elim (fun h1' ↦ (hxF (h1' ▸ htu)).elim) id
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton ty); omega
    · have hem : F = ∅ := Finset.filter_eq_empty_iff.mpr fun u hu htu ↦
        (Finset.mem_insert.mp hu).elim (fun h ↦ hxF (h ▸ htu))
          (fun h ↦ hyF (Finset.mem_singleton.mp h ▸ htu))
      rw [hem, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨S', hsub, hScard, hSgen, -⟩ :=
    isTree_exists_finset_card_eq_lowerBoundL_terminal_of_prescribed hT hnp hP_term hP_card
  have htxS : tx ∈ S' := hsub (Finset.mem_insert_self tx {ty})
  have htyS : ty ∈ S' := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self ty))
  have hdisj := disjoint_terminalBranch hT.connected htx hty (fun h ↦ htxy (congrArg Prod.fst h))
  have hproj_tx : compProj (Or.inr hB) tx = x :=
    compProj_eq_of_mem_terminalBranch (Or.inr hB) hxy hα hβ hxa hyb htx ⟨hx_sp, hx_ne⟩
      (Set.disjoint_right.mp hdisj ⟨hy_sp, hy_ne⟩)
  have hproj_ty : compProj (Or.inr hB) ty = y :=
    compProj_eq_of_mem_terminalBranch (Or.inr hB) hxy.symm hβ hα hyb hxa hty ⟨hy_sp, hy_ne⟩
      (Set.disjoint_left.mp hdisj ⟨hx_sp, hx_ne⟩)
  by_cases hyρ : y ≠ compMidpoint (Or.inr hB)
  · exact ⟨S', ty, tx, htyS, htxS, htxy.symm, hScard, hSgen, hproj_ty ▸ hy_att, hproj_ty ▸ hyρ,
      hproj_tx ▸ hx_att⟩
  · push Not at hyρ
    exact ⟨S', tx, ty, htxS, htyS, htxy, hScard, hSgen, hproj_tx ▸ hx_att, hproj_tx ▸ hyρ ▸ hxy,
      hproj_ty ▸ hy_att⟩

/-- Unconditional branch characterization of `compBasisSH H` when `IsTypeB1Star H` holds. -/
theorem compBasisSH_of_isTypeB1Star {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hB1 : IsTypeB1Star H) :
    ∃ (S' : Finset (compVerts H)) (t_keep t_drop : compVerts H),
      t_keep ∈ S' ∧ t_drop ∈ S' ∧ t_keep ≠ t_drop ∧ S'.card = lowerBoundL (compGraph H) ∧
      (compGraph H).IsMetricGenerator (S' : Set (compVerts H)) ∧
      compProj (Or.inr hB1.isTypeBComp) t_keep ∈ compAttachSet H ∧
      compProj (Or.inr hB1.isTypeBComp) t_keep ≠ compMidpoint (Or.inr hB1.isTypeBComp) ∧
      compProj (Or.inr hB1.isTypeBComp) t_drop ∈ compAttachSet H ∧
      ∀ [DecidableEq V], compBasisSH H = (S'.erase t_drop).image Subtype.val :=
  compBasisSH_of_isTypeB1Star_aux hB1 (exists_typeB1Star_basis hB1)

/-- On an `IsTypeB1Star H` component with attachment vertices `x ≠ y` adjacent to `α ∈ M`,
`compBasisSH H` contains a kept terminal vertex whose spine projection is adjacent to `α`,
distinct from `compMidpoint`, and splits ambient distances to all spine vertices additively. -/
theorem exists_mem_compBasisSH_compProj_ne_midpoint_of_isTypeB1Star {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB1 : IsTypeB1Star H) {x y : compVerts H} {α : V}
    (hxy : x ≠ y) (hα : α ∈ junctionSetM hG hc) (hxa : G.Adj x.1 α) (hya : G.Adj y.1 α) :
    ∃ t ∈ compBasisSH H, ∃ ht : t ∈ compVerts H,
      compProj (Or.inr hB1.isTypeBComp) ⟨t, ht⟩ ≠ compMidpoint (Or.inr hB1.isTypeBComp) ∧
      G.Adj (compProj (Or.inr hB1.isTypeBComp) ⟨t, ht⟩).1 α ∧
      ∀ z ∈ ((isTree_compGraph H).uniquePath x y).support,
        G.dist t z.1 =
          (compGraph H).dist ⟨t, ht⟩ (compProj (Or.inr hB1.isTypeBComp) ⟨t, ht⟩) +
            G.dist (compProj (Or.inr hB1.isTypeBComp) ⟨t, ht⟩).1 z.1 := by
  classical
  obtain ⟨S', t_keep, t_drop, htk, -, hne, -, -, htk_att, htk_ne, -, hSH⟩ :=
    compBasisSH_of_isTypeB1Star hB1
  have hmem : t_keep.1 ∈ compBasisSH H := by
    rw [hSH]; exact Finset.mem_image.mpr ⟨t_keep, Finset.mem_erase.mpr ⟨hne, htk⟩, rfl⟩
  have hmem_pair : compProj (Or.inr hB1.isTypeBComp) t_keep ∈ ({x, y} : Set (compVerts H)) :=
    compAttachSet_eq_pair (Or.inr hB1.isTypeBComp) hxy hα hα hxa hya ▸ htk_att
  have hadj_α : G.Adj (compProj (Or.inr hB1.isTypeBComp) t_keep).1 α := by
    rcases hmem_pair with h | h <;> { rw [h]; assumption }
  refine ⟨t_keep.1, hmem, t_keep.2, htk_ne, hadj_α, fun z hz ↦ ?_⟩
  exact dist_eq_compGraph_dist_compProj_add_dist (Or.inr hB1.isTypeBComp) t_keep fun _ hproj ↦
    congrArg Subtype.val
      ((compProj_eq_self_of_mem_spine (Or.inr hB1.isTypeBComp) hxy hα hα hxa hya hz).symm.trans
        hproj)

/-- On an `IsTypeB1Star H` component, restoring the single dropped terminal vertex `t_drop` to
`Subtype.val ⁻¹' (compBasisSH H)` yields a metric generator of `compGraph H`. -/
theorem exists_dropped_terminal_of_isTypeB1Star {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hB1 : IsTypeB1Star H) :
    ∃ t_drop : compVerts H,
      compProj (Or.inr hB1.isTypeBComp) t_drop ∈ compAttachSet H ∧
      (compGraph H).IsMetricGenerator
        (insert t_drop (Subtype.val ⁻¹' (compBasisSH H : Set V))) := by
  classical
  obtain ⟨S', _, t_drop, -, htd, -, -, hgen, -, -, htd_att, hSH⟩ :=
    compBasisSH_of_isTypeB1Star hB1
  refine ⟨t_drop, htd_att, ?_⟩
  have heq :
      insert t_drop (Subtype.val ⁻¹' (compBasisSH H : Set V)) = (S' : Set (compVerts H)) := by
    rw [hSH]; ext u; simp only [Set.mem_insert_iff, Set.mem_preimage, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Finset.mem_erase, Subtype.val_inj, exists_eq_right]
    exact ⟨fun h ↦ h.elim (· ▸ htd) (·.2), fun hu ↦ by by_cases h : u = t_drop <;> tauto⟩
  rwa [heq]

/-- When `IsTypeB1Star H` holds, `(compBasisSH H).card = lowerBoundL (compGraph H) - 1`. -/
theorem card_compBasisSH_of_isTypeB1Star_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hB1 : IsTypeB1Star H) :
    (compBasisSH H).card = lowerBoundL (compGraph H) - 1 := by
  classical
  obtain ⟨S', _, t_drop, -, htd, -, hcard, -, -, -, -, hSH⟩ := compBasisSH_of_isTypeB1Star hB1
  rw [hSH, Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_erase_of_mem htd, hcard]

private lemma lowerBoundL_compGraph_le_clean_and_typeB {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hnp : ¬ IsPathGraph (compGraph H)) :
    lowerBoundL (compGraph H) ≤ (cleanTerminalBasis H).card + 2 ∧
      (¬ IsTypeB1Star H → lowerBoundL (compGraph H) ≤ (cleanTerminalBasis H).card + 1) := by
  classical
  have hT := isTree_compGraph H
  obtain ⟨x, y, α, β, hxy, hα, hβ, hxa, hyb, -⟩ := exists_attach_of_typeAB (Or.inr hB)
  have hatt_eq : compAttachSet H = {x, y} := compAttachSet_eq_pair (Or.inr hB) hxy hα hβ hxa hyb
  let ET := Finset.univ.filter (IsExteriorMajorVertex (compGraph H))
  let MT := Finset.univ.filter (IsMajorVertex (compGraph H))
  have hET_sub : ET ⊆ MT := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      (isExteriorMajorVertex_iff.mp (Finset.mem_filter.mp hv).2).1⟩
  let clSet : compVerts H → Finset (compVerts H) :=
    fun v ↦ Finset.univ.filter (IsCleanTerminal H · v)
  let bdSet : compVerts H → Finset (compVerts H) :=
    fun v ↦ Finset.univ.filter (fun u ↦ IsTerminalOf (compGraph H) u v ∧ ¬ IsCleanTerminal H u v)
  have hter_split : ∀ v, terminalDegree (compGraph H) v = (clSet v).card + (bdSet v).card :=
    fun v ↦ by
      have hd : Disjoint (clSet v) (bdSet v) :=
        Finset.disjoint_left.mpr fun u h1 h2 ↦ (Finset.mem_filter.mp h2).2.2
          (Finset.mem_filter.mp h1).2
      have hset_eq : ({u : compVerts H | IsTerminalOf (compGraph H) u v} : Set (compVerts H)) =
          ((clSet v ∪ bdSet v : Finset (compVerts H)) : Set (compVerts H)) := by
        ext u; simp only [Set.mem_ofPred, Finset.coe_union, Set.mem_union, Finset.mem_coe,
          clSet, bdSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ if hc : IsCleanTerminal H u v then Or.inl hc else Or.inr ⟨h, hc⟩,
          fun h ↦ h.elim IsCleanTerminal.isTerminalOf (·.1)⟩
      rw [terminalDegree_def, hset_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd]
  have hcl_ncard : ∀ v, (clSet v).card = ({u : compVerts H | IsCleanTerminal H u v}).ncard :=
    fun v ↦ by
      rw [show ({u : compVerts H | IsCleanTerminal H u v} : Set (compVerts H)) =
        ((clSet v : Finset (compVerts H)) : Set (compVerts H)) by ext; simp [clSet],
        Set.ncard_coe_finset]
  let BadU : Finset (compVerts H) := ET.biUnion bdSet
  have hbd_disj : (ET : Set (compVerts H)).PairwiseDisjoint bdSet := fun v₁ _ v₂ _ hne ↦
    Finset.disjoint_left.mpr fun u h1 h2 ↦
      hne (IsTerminalOf.unique (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)
  have hsum_bd_eq : ∑ v ∈ ET, (bdSet v).card = BadU.card := (Finset.card_biUnion hbd_disj).symm
  have hbad_wit : ∀ u ∈ BadU, ∃ v ∈ ET, ∃ huv : IsTerminalOf (compGraph H) u v,
      ∃ a ∈ ({x, y} : Finset (compVerts H)),
        a ∈ (terminalPath hT.connected huv).support ∧ a ≠ v := fun u hu ↦ by
    obtain ⟨v, hvE, hubd⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨huv, hncl⟩ := (Finset.mem_filter.mp hubd).2
    refine ⟨v, hvE, huv, ?_⟩; by_contra hno; push Not at hno
    refine hncl (isCleanTerminal_iff.mpr ⟨huv, fun w hw hwv hw_att ↦ ?_⟩)
    have hw_xy : w ∈ ({x, y} : Finset (compVerts H)) := by simpa [hatt_eq] using hw_att
    exact hwv (hno w hw_xy hw)
  have hbad_le2 : BadU.card ≤ 2 := by
    let f : {u // u ∈ BadU} → ({x, y} : Finset (compVerts H)) := fun ⟨u, hu⟩ ↦
      ⟨(hbad_wit u hu).choose_spec.2.choose_spec.choose,
        (hbad_wit u hu).choose_spec.2.choose_spec.choose_spec.1⟩
    have hinj : Function.Injective f := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hfeq ↦ by
      have hs₁ := (hbad_wit u₁ hu₁).choose_spec.2.choose_spec.choose_spec.2
      have hs₂ := (hbad_wit u₂ hu₂).choose_spec.2.choose_spec.choose_spec.2
      have ha : (hbad_wit u₁ hu₁).choose_spec.2.choose_spec.choose =
          (hbad_wit u₂ hu₂).choose_spec.2.choose_spec.choose := congrArg Subtype.val hfeq
      apply Subtype.ext; by_contra hne
      exact Set.disjoint_left.mp (disjoint_terminalBranch hT.connected
        (hbad_wit u₁ hu₁).choose_spec.2.choose (hbad_wit u₂ hu₂).choose_spec.2.choose
        (fun hp ↦ hne (congrArg Prod.fst hp))) hs₁ (ha ▸ hs₂)
    calc BadU.card = Fintype.card {u // u ∈ BadU} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card ({x, y} : Finset (compVerts H)) := Fintype.card_le_of_injective f hinj
      _ = ({x, y} : Finset (compVerts H)).card := Fintype.card_coe _
      _ ≤ 2 := Finset.card_le_two
  have hcl_sum_le : ∑ v ∈ ET, ((clSet v).card - 1) ≤ (cleanTerminalBasis H).card := by
    rw [card_cleanTerminalBasis_eq]
    exact (Finset.sum_congr rfl fun v _ ↦ by rw [hcl_ncard]).trans_le
      (Finset.sum_le_sum_of_subset hET_sub)
  have hL_eq : lowerBoundL (compGraph H) = ∑ v ∈ ET, (terminalDegree (compGraph H) v - 1) :=
    lowerBoundL_eq_sum_sub_one hnp
  have hpt :
      ∀ v ∈ ET, terminalDegree (compGraph H) v - 1 ≤ ((clSet v).card - 1) + (bdSet v).card :=
    fun v _ ↦ by have := hter_split v; omega
  have hsum_le : ∑ v ∈ ET, (terminalDegree (compGraph H) v - 1) ≤
      ∑ v ∈ ET, ((clSet v).card - 1) + BadU.card := by
    calc ∑ v ∈ ET, (terminalDegree (compGraph H) v - 1)
        ≤ ∑ v ∈ ET, (((clSet v).card - 1) + (bdSet v).card) := Finset.sum_le_sum hpt
      _ = ∑ v ∈ ET, ((clSet v).card - 1) + BadU.card := by
        rw [Finset.sum_add_distrib, hsum_bd_eq]
  refine ⟨by omega, fun hnB1 ↦ ?_⟩
  by_cases hle1 : BadU.card ≤ 1
  · omega
  · obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < BadU.card)
    obtain ⟨v₁, hv₁E, ht₁, a₁, ha₁_xy, ha₁_sp, ha₁_ne⟩ := hbad_wit u₁ hu₁
    obtain ⟨v₂, hv₂E, ht₂, a₂, ha₂_xy, ha₂_sp, ha₂_ne⟩ := hbad_wit u₂ hu₂
    have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ hu₁₂ (by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_terminalBranch hT.connected ht₁ ht₂
        (fun hp ↦ hne (congrArg Prod.fst hp))) ⟨ha₁_sp, ha₁_ne⟩ (heq ▸ ⟨ha₂_sp, ha₂_ne⟩))
    have ha₁_att : a₁ ∈ compAttachSet H := by simpa [hatt_eq] using ha₁_xy
    have ha₂_att : a₂ ∈ compAttachSet H := by simpa [hatt_eq] using ha₂_xy
    have hnot_deg : ¬ ((v₁ = v₂ → 3 ≤ terminalDegree (compGraph H) v₁) ∧
        (v₁ ≠ v₂ → 2 ≤ terminalDegree (compGraph H) v₁ ∧ 2 ≤ terminalDegree (compGraph H) v₂)) :=
      fun hdeg ↦ hnB1 ((isTypeB1Star_def H).mpr ⟨hB, hnp, a₁, ha₁_att, a₂, ha₂_att, ha₁₂,
        u₁, v₁, u₂, v₂, ht₁, ht₂, hu₁₂, ha₁_sp, ha₁_ne, ha₂_sp, ha₂_ne, hdeg.1, hdeg.2⟩)
    have hdrop : ∃ v₀ ∈ ET,
        terminalDegree (compGraph H) v₀ - 1 + 1 ≤ ((clSet v₀).card - 1) + (bdSet v₀).card := by
      by_cases hv₁₂ : v₁ = v₂
      · have hlt3 : terminalDegree (compGraph H) v₁ < 3 := by
          by_contra hge3; exact hnot_deg ⟨fun _ ↦ by omega, fun h ↦ (h hv₁₂).elim⟩
        have hbd2 : 2 ≤ (bdSet v₁).card := by
          refine (Finset.card_pair hu₁₂).symm.trans_le (Finset.card_le_card fun u hu ↦ ?_)
          rcases Finset.mem_insert.mp hu with rfl | h2
          · obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.mp hu₁
            exact ht₁.unique (Finset.mem_filter.mp hw).2.1 ▸ hw
          · rw [Finset.mem_singleton.mp h2]; obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.mp hu₂
            exact (hv₁₂ ▸ ht₂.unique (Finset.mem_filter.mp hw).2.1) ▸ hw
        exact ⟨v₁, hv₁E, by have := hter_split v₁; omega⟩
      · have hlt2 : terminalDegree (compGraph H) v₁ < 2 ∨ terminalDegree (compGraph H) v₂ < 2 := by
          by_contra hge; push Not at hge; exact hnot_deg ⟨fun h ↦ (hv₁₂ h).elim, fun _ ↦ hge⟩
        rcases hlt2 with h1 | h2
        · have hbd1 : 1 ≤ (bdSet v₁).card := by
            obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.mp hu₁
            exact Finset.card_pos.mpr ⟨u₁, ht₁.unique (Finset.mem_filter.mp hw).2.1 ▸ hw⟩
          exact ⟨v₁, hv₁E, by have := hter_split v₁; omega⟩
        · have hbd1 : 1 ≤ (bdSet v₂).card := by
            obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.mp hu₂
            exact Finset.card_pos.mpr ⟨u₂, ht₂.unique (Finset.mem_filter.mp hw).2.1 ▸ hw⟩
          exact ⟨v₂, hv₂E, by have := hter_split v₂; omega⟩
    obtain ⟨v₀, hv₀E, hv₀_ineq⟩ := hdrop
    have hsplit1 :=
      (Finset.add_sum_erase ET (fun v ↦ terminalDegree (compGraph H) v - 1) hv₀E).symm
    have hsplit2 := (Finset.add_sum_erase ET
      (fun v ↦ ((clSet v).card - 1) + (bdSet v).card) hv₀E).symm
    have herase_le : ∑ v ∈ ET.erase v₀, (terminalDegree (compGraph H) v - 1) ≤
        ∑ v ∈ ET.erase v₀, (((clSet v).card - 1) + (bdSet v).card) :=
      Finset.sum_le_sum fun v hv ↦ hpt v (Finset.mem_of_mem_erase hv)
    rw [Finset.sum_add_distrib, hsum_bd_eq] at hsplit2
    omega

/-- Upper bound `(compBasisSH H).card ≤ ell_H + 1` when `IsTypeB1Star H` holds. -/
theorem card_compBasisSH_of_isTypeB1Star_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hB1 : IsTypeB1Star H) :
    (compBasisSH H).card ≤
      (∑ w ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G),
        (terminalDegree G w - 1)) + 1 := by
  have h1 := card_compBasisSH_of_isTypeB1Star_eq hB1
  have h2 := (lowerBoundL_compGraph_le_clean_and_typeB hB1.isTypeBComp hB1.not_isPathGraph).1
  have h3 := card_cleanTerminalBasis_le H
  omega

/-- On a non-path Type B component with `¬ IsTypeB1Star H`,
`(compBasisSH H).card = lowerBoundL (compGraph H)`. -/
theorem card_compBasisSH_of_isTypeBComp_of_not_isTypeB1Star_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hnp : ¬ IsPathGraph (compGraph H)) (hnB1 : ¬ IsTypeB1Star H) :
    (compBasisSH H).card = lowerBoundL (compGraph H) := by
  obtain ⟨S', hcard, -, hmap, -⟩ := compBasisSH_of_isTypeBComp_of_not_isTypeB1Star hB hnp hnB1
  rw [hmap, Finset.card_map, hcard]

/-- On a non-path Type B component with `¬ IsTypeB1Star H`, `(compBasisSH H).card ≤ ell_H + 1`. -/
theorem card_compBasisSH_of_isTypeBComp_of_not_isTypeB1Star_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hnp : ¬ IsPathGraph (compGraph H)) (hnB1 : ¬ IsTypeB1Star H) :
    (compBasisSH H).card ≤
      (∑ w ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G),
        (terminalDegree G w - 1)) + 1 := by
  rw [card_compBasisSH_of_isTypeBComp_of_not_isTypeB1Star_eq hB hnp hnB1]
  exact ((lowerBoundL_compGraph_le_clean_and_typeB hB hnp).2 hnB1).trans
    (Nat.add_le_add_right (card_cleanTerminalBasis_le H) 1)

/-- On every Type B component `H`, `(compBasisSH H).card ≤ ell_H + 1`. -/
theorem card_compBasisSH_of_isTypeBComp_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hB : IsTypeBComp H) :
    (compBasisSH H).card ≤
      (∑ w ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G),
        (terminalDegree G w - 1)) + 1 := by
  by_cases hP : IsPathGraph (compGraph H)
  · rw [card_compBasisSH_of_isTypeBComp_of_isPathGraph hB hP]; omega
  · by_cases hB1 : IsTypeB1Star H
    · exact card_compBasisSH_of_isTypeB1Star_le hB1
    · exact card_compBasisSH_of_isTypeBComp_of_not_isTypeB1Star_le hB hP hB1

/-- On a non-path Type B component with `¬ IsTypeB1Star H`, `Subtype.val ⁻¹' (compBasisSH H)` is a
metric generator of `compGraph H`. -/
theorem isMetricGenerator_compBasisSH_of_isTypeBComp_of_not_isTypeB1Star {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hnp : ¬ IsPathGraph (compGraph H)) (hnB1 : ¬ IsTypeB1Star H) :
    (compGraph H).IsMetricGenerator (Subtype.val ⁻¹' (compBasisSH H : Set V)) := by
  obtain ⟨S', -, hgen, hmap, -⟩ := compBasisSH_of_isTypeBComp_of_not_isTypeB1Star hB hnp hnB1
  rwa [show Subtype.val ⁻¹' (compBasisSH H : Set V) = (S' : Set (compVerts H)) by
    rw [hmap]; ext u; simp]

end TypeBProps

/-! ### 2. Type A, Type C, and Global `compBasisUnion` / `resolvingSetS` Properties -/

section TypeACAndGlobalProps

variable {V : Type*} [Fintype V]

/-- On any Type A component `H`, `(compBasisSH H).card ≤ ell_H`. -/
theorem card_compBasisSH_of_isTypeAComp_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hA : IsTypeAComp H) :
    (compBasisSH H).card ≤
      ∑ w ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G),
        (terminalDegree G w - 1) := by
  by_cases hP : IsPathGraph (compGraph H)
  · rw [compBasisSH_of_isTypeAComp_of_isPathGraph hA hP, Finset.card_empty]; exact Nat.zero_le _
  · rw [compBasisSH_of_isTypeAComp_of_not_isPathGraph hA hP]; exact card_cleanTerminalBasis_le H

/-- Ambient degree of the unique attachment vertex `typeCAttach hC` of a Type C component `H`. -/
theorem degree_typeCAttach_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H) :
    G.degree (typeCAttach hC).1 =
      (compGraph H).degree (typeCAttach hC) + (compBorderM H).card := by
  classical
  rw [← ncard_neighborSet, ← ncard_neighborSet, ← Set.ncard_coe_finset (compBorderM H)]
  have hpart : G.neighborSet (typeCAttach hC).1 =
      Subtype.val '' (compGraph H).neighborSet (typeCAttach hC) ∪ (compBorderM H : Set V) := by
    ext z; simp only [mem_neighborSet, Set.mem_union, Set.mem_image, compGraph_adj,
      Finset.mem_coe, mem_compBorderM_iff]
    refine ⟨fun hxz ↦ ?_, fun h ↦ ?_⟩
    · by_cases hzH : z ∈ compVerts H
      · exact Or.inl ⟨⟨z, hzH⟩, hxz, rfl⟩
      · exact Or.inr ⟨mem_junctionSetM_of_adj_compVerts (typeCAttach hC).2 hzH hxz,
          (typeCAttach hC).1, (typeCAttach hC).2, hxz⟩
    · rcases h with ⟨w, hxw, rfl⟩ | ⟨hzM, u, huH, huz⟩
      · exact hxw
      · have hux : (⟨u, huH⟩ : compVerts H) = typeCAttach hC :=
          eq_typeCAttach_of_mem_compAttachSet hC (mem_compAttachSet_iff.mpr ⟨z, hzM, huz⟩)
        exact congrArg Subtype.val hux ▸ huz
  have hdisj : Disjoint (Subtype.val '' (compGraph H).neighborSet (typeCAttach hC))
      (compBorderM H : Set V) :=
    Set.disjoint_left.mpr fun z ⟨w, _, hwz⟩ hzB ↦
      compVerts_subset_compl_junctionSetM H (hwz ▸ w.2) (mem_compBorderM_iff.mp hzB).1
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- On an interior-attachment path Type C component `H` (`¬ IsTypeCEndpointPath H`),
`(compBasisSH H).card = 1`, `Subtype.val ⁻¹' (compBasisSH H)` generates `compGraph H`, and
`(typeCAttach hC).1` is an ambient major vertex with `2 ≤ terminalDegree G (typeCAttach hC).1`. -/
theorem interior_path_props_of_isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) (hP : IsPathGraph (compGraph H)) (hnEnd : ¬ IsTypeCEndpointPath H) :
    (compBasisSH H).card = 1 ∧
      (compGraph H).IsMetricGenerator (Subtype.val ⁻¹' (compBasisSH H : Set V)) ∧
      IsMajorVertex G (typeCAttach hC).1 ∧ 2 ≤ terminalDegree G (typeCAttach hC).1 := by
  classical
  have hT := isTree_compGraph H
  obtain ⟨e, he1, hSH⟩ := compBasisSH_of_isTypeCComp_interior hC hP hnEnd
  have hcard1 : (compBasisSH H).card = 1 := by rw [hSH, Finset.card_singleton]
  have hgen : (compGraph H).IsMetricGenerator (Subtype.val ⁻¹' (compBasisSH H : Set V)) := by
    rw [show Subtype.val ⁻¹' (compBasisSH H : Set V) = ({e} : Set (compVerts H)) by
      rw [hSH]; ext u; simp [Subtype.ext_iff]]
    exact isMetricGenerator_singleton_of_isPathGraph_degree_eq_one hP he1
  have hdeg_le2 := ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT.isAcyclic).mp hP).2
  have hdegx2 : (compGraph H).degree (typeCAttach hC) = 2 := by
    have := hdeg_le2 (typeCAttach hC)
    have hgt1 : ¬ (compGraph H).degree (typeCAttach hC) ≤ 1 :=
      fun h1 ↦ hnEnd ((isTypeCEndpointPath_def H).mpr ⟨hC, hP, h1⟩)
    omega
  have hxmaj : IsMajorVertex G (typeCAttach hC).1 := by
    rw [isMajorVertex_iff, degree_typeCAttach_eq hC, hdegx2]
    have := one_le_card_compBorderM H; omega
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂⟩ := Finset.one_lt_card_iff.mp
    (by rw [card_neighborFinset_eq_degree, hdegx2]; omega :
      1 < ((compGraph H).neighborFinset (typeCAttach hC)).card)
  rw [mem_neighborFinset] at hc₁ hc₂
  have hterm_in : ∀ c : compVerts H, (compGraph H).Adj (typeCAttach hC) c →
      ∃ u ∈ (compGraph H).bridgeReachSet c (typeCAttach hC),
        IsTerminalOf G u.1 (typeCAttach hC).1 := fun c hxc ↦ by
    have hbr : (compGraph H).IsBridge s(c, typeCAttach hC) :=
      (isBridge_iff_forall_cycle_notMem hxc.symm).mpr fun _ cy hcy ↦ (hT.isAcyclic cy hcy).elim
    have hno_maj : ∀ w ∈ (compGraph H).bridgeReachSet c (typeCAttach hC),
        ¬ IsMajorVertex (compGraph H) w := fun w _ hwm ↦ by
      have := hdeg_le2 w; have := hwm.three_le_degree; omega
    obtain ⟨u, hu_in, hu1, hpath⟩ := exists_deg_one_path_in_branch hT hxc
    have huv_ne : u ≠ typeCAttach hC := fun h ↦ hbr.notMem_bridgeReachSet (h ▸ hu_in)
    refine ⟨u, hu_in, isTerminalOf_ambient_of_compGraph_degTwo_path huv_ne hu1
      hxmaj.three_le_degree (hT.uniquePath_isPath u _)
      (fun w hw hwu hwx ↦ (hpath w hw hwx).2 hwu hno_maj)
      (fun w _ hwx ha ↦ hwx (eq_typeCAttach_of_mem_compAttachSet hC ha))⟩
  obtain ⟨u₁, hu₁_in, hu₁_t⟩ := hterm_in c₁ hc₁
  obtain ⟨u₂, hu₂_in, hu₂_t⟩ := hterm_in c₂ hc₂
  have hu₁₂ : u₁.1 ≠ u₂.1 := fun heq ↦ Set.disjoint_left.mp
    (disjoint_bridgeReachSet_of_ne_neighbors hT hc₁ hc₂ hc₁₂) hu₁_in (Subtype.ext heq ▸ hu₂_in)
  refine ⟨hcard1, hgen, hxmaj, ?_⟩
  rw [terminalDegree_def]
  exact Nat.succ_le_of_lt
    ((Set.one_lt_ncard (Set.toFinite _)).mpr ⟨u₁.1, hu₁_t, u₂.1, hu₂_t, hu₁₂⟩)

/-- On any Type C component `H` that is not an endpoint-attached path (`¬ IsTypeCEndpointPath H`),
`(compBasisSH H).card ≤ ell_H`. -/
theorem card_compBasisSH_of_isTypeCComp_of_not_isTypeCEndpointPath_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) (hnEnd : ¬ IsTypeCEndpointPath H) :
    (compBasisSH H).card ≤
      ∑ w ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G),
        (terminalDegree G w - 1) := by
  classical
  by_cases hP : IsPathGraph (compGraph H)
  · obtain ⟨hcard1, -, hxmaj, hter2⟩ := interior_path_props_of_isTypeCComp hC hP hnEnd
    rw [hcard1]
    have hx_mem : (typeCAttach hC).1 ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G) :=
      Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (typeCAttach hC).2,
        isExteriorMajorVertex_iff.mpr ⟨hxmaj, by omega⟩⟩
    exact (by omega : 1 ≤ terminalDegree G (typeCAttach hC).1 - 1).trans
      (Finset.single_le_sum (f := fun w ↦ terminalDegree G w - 1) (fun _ _ ↦ Nat.zero_le _) hx_mem)
  · rw [compBasisSH_of_isTypeCComp_of_not_isPathGraph hC hP]
    exact card_cleanTerminalBasis_le H

/-- On any non-representative Type C endpoint-path component `H`, `Subtype.val ⁻¹' (compBasisSH H)`
generates `compGraph H` metrically. -/
theorem isMetricGenerator_compBasisSH_of_isTypeCEndpointPath_ne_rep {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hEnd : IsTypeCEndpointPath H)
    (hne : H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩) :
    (compGraph H).IsMetricGenerator (Subtype.val ⁻¹' (compBasisSH H : Set V)) := by
  have hSH := compBasisSH_of_isTypeCEndpointPath_ne_rep hEnd hne
  rw [show Subtype.val ⁻¹' (compBasisSH H : Set V) = ({farEndpoint hEnd} : Set (compVerts H)) by
    rw [hSH]; ext u; simp [Subtype.ext_iff]]
  rcases farEndpoint_spec hEnd with ⟨hx0, _⟩ | ⟨_, _, hfe1⟩
  · rw [(isTree_compGraph H).connected.isMetricGenerator_iff_dist]; intro a b hab
    exfalso; apply hab
    have hsub : ∀ u : compVerts H, u = typeCAttach hEnd.isTypeCComp := fun u ↦ by
      by_contra hux
      let p := (isTree_compGraph H).uniquePath (typeCAttach hEnd.isTypeCComp) u
      have hadj := p.adj_snd (Walk.not_nil_of_ne (Ne.symm hux))
      have hpos : 0 < ((compGraph H).neighborFinset (typeCAttach hEnd.isTypeCComp)).card :=
        Finset.card_pos.mpr ⟨p.snd, (mem_neighborFinset _ _ _).mpr hadj⟩
      rw [card_neighborFinset_eq_degree, hx0] at hpos; omega
    exact (hsub a).trans (hsub b).symm
  · exact isMetricGenerator_singleton_of_isPathGraph_degree_eq_one hEnd.isPathGraph hfe1

/-- For any Type C endpoint-path component `H` with `compBorderM H = {m}`,
`(farEndpoint hEnd).1` is an ambient terminal vertex of `m` in `G`. -/
theorem isTerminalOf_farEndpoint_of_compBorderM_eq_singleton {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hEnd : IsTypeCEndpointPath H) {m : V} (hbm : compBorderM H = {m}) :
    IsTerminalOf G (farEndpoint hEnd).1 m := by
  classical
  have hT := isTree_compGraph H
  have hmB : m ∈ compBorderM H := hbm ▸ Finset.mem_singleton_self m
  obtain ⟨hmM, u₀, hu₀H, hu₀m⟩ := mem_compBorderM_iff.mp hmB
  have hux : (⟨u₀, hu₀H⟩ : compVerts H) = typeCAttach hEnd.isTypeCComp :=
    eq_typeCAttach_of_mem_compAttachSet hEnd.isTypeCComp (mem_compAttachSet_iff.mpr ⟨m, hmM, hu₀m⟩)
  have hxm : G.Adj (typeCAttach hEnd.isTypeCComp).1 m := congrArg Subtype.val hux ▸ hu₀m
  have hm_deg3 : 3 ≤ G.degree m := three_le_degree_of_mem_junctionSetM hG hc hmM
  have hm_notH : m ∉ compVerts H := fun h ↦ compVerts_subset_compl_junctionSetM H h hmM
  have hcardB : (compBorderM H).card = 1 := by rw [hbm, Finset.card_singleton]
  rcases farEndpoint_spec hEnd with ⟨hx0, hfe⟩ | ⟨hx1, hne, hfe1⟩
  · rw [hfe]
    have hxG1 : G.degree (typeCAttach hEnd.isTypeCComp).1 = 1 := by
      rw [degree_typeCAttach_eq hEnd.isTypeCComp, hx0, hcardB]
    have hp : (Walk.cons hxm Walk.nil).IsPath :=
      (Walk.cons_isPath_iff hxm Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hxm.ne]⟩
    refine (isTerminalOf_iff_exists_degTwo_path hG).mpr
      ⟨hxG1, hm_deg3, Walk.cons hxm Walk.nil, hp, fun y hy hyx hym ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy2
    · exact (hyx rfl).elim
    · exact (hym (List.mem_singleton.mp hy2)).elim
  · have he_not_att : farEndpoint hEnd ∉ compAttachSet H :=
      fun ha ↦ hne (eq_typeCAttach_of_mem_compAttachSet hEnd.isTypeCComp ha)
    have heG1 : G.degree (farEndpoint hEnd).1 = 1 :=
      (degree_eq_compGraph_degree_of_notMem_compAttachSet he_not_att).trans hfe1
    have hxG2 : G.degree (typeCAttach hEnd.isTypeCComp).1 = 2 := by
      rw [degree_typeCAttach_eq hEnd.isTypeCComp, hx1, hcardB]
    let p := hT.uniquePath (farEndpoint hEnd) (typeCAttach hEnd.isTypeCComp)
    have hp : p.IsPath := hT.uniquePath_isPath _ _
    have hpG : (p.map (compGraphEmb H).toHom).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]; exact hp.support_nodup.map (compGraphEmb H).injective
    have hm_not_p : m ∉ (p.map (compGraphEmb H).toHom).support := by
      rw [Walk.support_map, List.mem_map]; rintro ⟨w, -, rfl⟩; exact hm_notH w.2
    refine (isTerminalOf_iff_exists_degTwo_path hG).mpr
      ⟨heG1, hm_deg3, (p.map (compGraphEmb H).toHom).concat hxm, hpG.concat hm_not_p hxm,
        fun z hz hze hzm ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, Walk.support_map,
      List.mem_map] at hz
    rcases hz with ⟨w, hwp, rfl⟩ | rfl
    · by_cases hwx : w = typeCAttach hEnd.isTypeCComp
      · subst hwx; exact hxG2
      · have hwe : w ≠ farEndpoint hEnd := fun h ↦ hze (congrArg Subtype.val h)
        have hwT2 := degree_two_of_internal_on_pathGraph hEnd.isPathGraph hp hwp hwe hwx
        have hw_not_att : w ∉ compAttachSet H :=
          fun ha ↦ hwx (eq_typeCAttach_of_mem_compAttachSet hEnd.isTypeCComp ha)
        exact (degree_eq_compGraph_degree_of_notMem_compAttachSet hw_not_att).trans hwT2
    · exact (hzm rfl).elim

/-- Every Type C component `H` with `compBasisSH H = ∅` is the distinguished endpoint-path
representative of `compBorderM H`. -/
theorem isTypeCEndpointPath_of_isTypeCComp_compBasisSH_eq_empty {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) (hemp : compBasisSH H = ∅) :
    ∃ hEnd : IsTypeCEndpointPath H, H = typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩ := by
  by_cases hP : IsPathGraph (compGraph H)
  · by_cases hEnd : IsTypeCEndpointPath H
    · refine ⟨hEnd, ?_⟩; by_contra hne
      have hsing := compBasisSH_of_isTypeCEndpointPath_ne_rep hEnd hne
      rw [hemp] at hsing; exact Finset.singleton_ne_empty _ hsing.symm
    · obtain ⟨e, -, hsing⟩ := compBasisSH_of_isTypeCComp_interior hC hP hEnd
      rw [hemp] at hsing; exact (Finset.singleton_ne_empty _ hsing.symm).elim
  · have hne := cleanTerminalBasis_nonempty_of_isTypeCComp hC hP
    rw [← compBasisSH_of_isTypeCComp_of_not_isPathGraph hC hP, hemp] at hne
    exact (Finset.not_nonempty_empty hne).elim

/-- At most one Type C component per `compBorderM` class has empty `compBasisSH`. -/
theorem eq_of_isTypeCComp_compBasisSH_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H₁ H₂ : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC₁ : IsTypeCComp H₁) (hC₂ : IsTypeCComp H₂) (hB : compBorderM H₁ = compBorderM H₂)
    (he₁ : compBasisSH H₁ = ∅) (he₂ : compBasisSH H₂ = ∅) : H₁ = H₂ := by
  obtain ⟨hEnd₁, hrep₁⟩ := isTypeCEndpointPath_of_isTypeCComp_compBasisSH_eq_empty hC₁ he₁
  obtain ⟨hEnd₂, hrep₂⟩ := isTypeCEndpointPath_of_isTypeCComp_compBasisSH_eq_empty hC₂ he₂
  rw [hrep₁, hrep₂]; congr 1

/-- Distinct components `H₁ ≠ H₂` of `G \ M` have disjoint `compBasisSH` sets. -/
theorem disjoint_compBasisSH {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H₁ H₂ : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hne : H₁ ≠ H₂) :
    Disjoint (compBasisSH H₁) (compBasisSH H₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    Set.disjoint_left.mp (disjoint_compVerts hne)
      (compBasisSH_subset_compVerts H₁ h₁) (compBasisSH_subset_compVerts H₂ h₂)

/-- The family `compBasisSH` is pairwise disjoint across all connected components of `G \ M`. -/
theorem pairwiseDisjoint_compBasisSH {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (Set.univ : Set ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent)).PairwiseDisjoint
      (compBasisSH (hG := hG) (hc := hc)) :=
  fun _ _ _ _ hne ↦ disjoint_compBasisSH hne

/-- The cardinality of `compBasisUnion hG hc` equals the sum of `(compBasisSH H).card` over all
connected components `H` of `G \ M`. -/
theorem card_compBasisUnion_eq_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (compBasisUnion hG hc).card =
      ∑ H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
        (compBasisSH H).card := by
  classical
  rw [compBasisUnion_def, Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_compBasisSH hne]

end TypeACAndGlobalProps

end Papers.arxiv_2111_07845
