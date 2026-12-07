module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo, "Metric dimension on
sparse graphs and its applications to zero forcing sets", arXiv:2111.07845,
https://arxiv.org/abs/2111.07845. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2111_07845.CycleDecomposition

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Papers.arxiv_2111_07845.Elementary

/-!
# Edge-Deletion Metric Dimension Bound Along a Cycle

Formalizes the cycle edge-deletion bound `` and its complete Appendix A
proof (``) from Bousquet, Deschamps, Parreau, and Pelayo, *Metric dimension on
sparse graphs and its applications to zero forcing sets* (`arXiv:2111.07845v2`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2111_07845.metricDim_le_metricDim_deleteEdges_add_one`: deleting an edge `e`
  of a simple cycle `γ` whose `G \ γ.edges` components are vertex-disjoint along `cycleVerts γ`
  increases the metric dimension by at most `1`.

## Source correspondence

* `main.tex`: `` and Appendix A
  `` (`metricDim_le_metricDim_deleteEdges_add_one`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Cycle-Root Support and Walk-Traversal Helpers -/

section CycleEdgeDeletionBound

variable {V : Type*}

private lemma fin_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m).1 = 1 := by
  cases m with | zero => omega | succ m' => cases m' with | zero => omega | succ _ => rfl

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) :
    (i + 1).1 = if i.1 + 1 < m then i.1 + 1 else 0 := by
  rw [Fin.val_add, fin_one_val hm]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.1 + 1 = m by omega, Nat.mod_self]

private lemma notMem_support_induce_compl_walk {G : SimpleGraph V} {u : V} {s : Set (Sym2 V)}
    {a b : ({u}ᶜ : Set V)} (q : ((G.deleteEdges s).induce ({u}ᶜ : Set V)).Walk a b) :
    u ∉ ((q.map (Embedding.induce ({u}ᶜ : Set V)).toHom).mapLe (deleteEdges_le s)).support := by
  rw [Walk.support_mapLe_eq_support, Walk.support_map, List.mem_map]
  rintro ⟨⟨_, hw⟩, _, heq⟩; exact hw (by simpa using heq)

section CycleRootHelpers

variable {G : SimpleGraph V} (hG : G.Connected) (γ : G.SimpleCycle)
  (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
    ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
include hG γ hdisj

private noncomputable def cycleRootIdx {v : Fin γ.length → V}
    (hv_range : Set.range v = cycleVerts γ) (x : V) : Fin γ.length :=
  (hv_range ▸ cycleRoot_mem_cycleVerts hG γ hdisj x).choose

private lemma v_cycleRootIdx_eq {v : Fin γ.length → V} (hv_range : Set.range v = cycleVerts γ)
    (x : V) : v (cycleRootIdx hG γ hdisj hv_range x) = cycleRoot hG γ hdisj x :=
  (hv_range ▸ cycleRoot_mem_cycleVerts hG γ hdisj x).choose_spec

private lemma cycleRootIdx_v {v : Fin γ.length → V} (hv_inj : Function.Injective v)
    (hv_range : Set.range v = cycleVerts γ) (i : Fin γ.length) :
    cycleRootIdx hG γ hdisj hv_range (v i) = i :=
  hv_inj ((v_cycleRootIdx_eq hG γ hdisj hv_range (v i)).trans
    (cycleRoot_of_mem_cycleVerts hG γ hdisj (hv_range ▸ Set.mem_range_self i)))

private lemma mem_support_cycleRoot_of_ne {x y : V}
    (hne : cycleRoot hG γ hdisj x ≠ cycleRoot hG γ hdisj y) (p : G.Walk x y) :
    cycleRoot hG γ hdisj x ∈ p.support ∧ cycleRoot hG γ hdisj y ∈ p.support := by
  classical
  have haux : ∀ {a b : V} (q : G.Walk a b), cycleRoot hG γ hdisj a ≠ cycleRoot hG γ hdisj b →
      cycleRoot hG γ hdisj b ∈ q.support := fun {a b} q hq_ne ↦ by
    obtain ⟨z, hzq, hz⟩ : ∃ z ∈ q.support, z ∈ cycleVerts γ := by
      by_contra hnot; push Not at hnot
      have havoid : ∀ e ∈ q.edges, e ∉ (γ.edges : Set (Sym2 V)) := fun e he hm ↦ by
        induction e using Sym2.ind with | _ u₁ u₂ =>
          exact hnot u₁ (q.fst_mem_support_of_mem_edges he) (mem_cycleVerts_of_mem_edges γ hm)
      exact hq_ne (hdisj _ (cycleRoot_mem_cycleVerts hG γ hdisj a)
        _ (cycleRoot_mem_cycleVerts hG γ hdisj b)
        hq_ne |>.elim <| (reachable_deleteEdges_cycleRoot hG γ hdisj a).symm.trans
          ((q.toDeleteEdges _ havoid).reachable.trans
            (reachable_deleteEdges_cycleRoot hG γ hdisj b)))
    have hzr : z ∈ q.reverse.support := by simpa [Walk.support_reverse] using hzq
    obtain ⟨w, hw, q₁, _, hqr₁⟩ :=
      exists_walk_to_cycleVerts_avoiding_edges γ (q.reverse.takeUntil z hzr) hz
    have hw_eq : w = cycleRoot hG γ hdisj b :=
      (cycleRoot_eq_of_reachable hG γ hdisj hw q₁.reachable).symm
    have hw_mem : w ∈ (q.reverse.takeUntil z hzr).support :=
      hqr₁ ▸ Walk.support_subset_support_append_left _ _ (Walk.end_mem_support _)
    have hmem' : cycleRoot hG γ hdisj b ∈ q.reverse.support :=
      Walk.support_takeUntil_subset_support _ _ (hw_eq ▸ hw_mem)
    rwa [Walk.support_reverse, List.mem_reverse] at hmem'
  exact ⟨by have h := haux p.reverse hne.symm; rwa [Walk.support_reverse, List.mem_reverse] at h,
    haux p hne⟩

private lemma walk_deleteEdges_visit_cycle_vert {v : Fin γ.length → V}
    (hv_inj : Function.Injective v) (hv_range : Set.range v = cycleVerts γ)
    (hedge_mem : ∀ e' ∈ γ.edges, ∃ t : Fin γ.length, e' = s(v t, v (t + 1)))
    {e : Sym2 V} (he_eq : e = s(v ⟨γ.length - 1, by have := γ.three_le_length; omega⟩,
      v ⟨0, by have := γ.three_le_length; omega⟩))
    {x y : V} (hx : cycleRoot hG γ hdisj x = v ⟨0, by have := γ.three_le_length; omega⟩)
    (hy : cycleRoot hG γ hdisj y = v ⟨γ.length - 1, by have := γ.three_le_length; omega⟩)
    {k : Fin γ.length} (hk0 : 0 < k.1) (hkm : k.1 < γ.length - 1)
    (q : (G.deleteEdges {e}).Walk x y) :
    v k ∈ (q.mapLe (deleteEdges_le {e})).support := by
  classical
  have hm3 := γ.three_le_length; let qG := q.mapLe (deleteEdges_le {e})
  let p := qG.toPath.1; have hp_path : p.IsPath := qG.toPath.2
  have hp_avoid : ∀ e' ∈ p.edges, e' ≠ e := fun e' he' heq ↦ by
    have heq' : e' ∈ qG.edges := Walk.edges_toPath_subset_edges qG he'
    rw [Walk.edges_mapLe_eq_edges] at heq'
    have hs := q.edges_subset_edgeSet heq'; rw [edgeSet_deleteEdges] at hs
    exact hs.2 (heq ▸ rfl)
  have h0m : cycleRoot hG γ hdisj x ≠ cycleRoot hG γ hdisj y := by
    rw [hx, hy]; exact hv_inj.ne (Fin.ne_of_val_ne (by dsimp; omega))
  obtain ⟨h0p, hmp⟩ := mem_support_cycleRoot_of_ne hG γ hdisj h0m p
  rw [hx] at h0p; rw [hy] at hmp
  have hex_arc : ∃ p' : G.Walk (v ⟨0, by omega⟩) (v ⟨γ.length - 1, by omega⟩),
      p'.IsPath ∧ p'.support ⊆ p.support ∧ ∀ e' ∈ p'.edges, e' ∈ γ.edges ∧ e' ≠ e := by
    by_cases hdrop : v ⟨γ.length - 1, by omega⟩ ∈ (p.dropUntil (v ⟨0, by omega⟩) h0p).support
    · refine ⟨(p.dropUntil (v ⟨0, by omega⟩) h0p).takeUntil (v ⟨γ.length - 1, by omega⟩) hdrop,
        (hp_path.dropUntil h0p).takeUntil hdrop, fun u hu ↦
          Walk.support_dropUntil_subset_support _ _ (Walk.support_takeUntil_subset_support _ _ hu),
        fun e' he' ↦ ⟨edges_subset_cycle_of_isPath hdisj _
            ((hp_path.dropUntil h0p).takeUntil hdrop) (hv_range ▸ Set.mem_range_self _)
            (hv_range ▸ Set.mem_range_self _) e' he',
          hp_avoid e' (Walk.edges_dropUntil_subset_edges _ _
            (Walk.edges_takeUntil_subset_edges _ _ he'))⟩⟩
    · have htake : v ⟨γ.length - 1, by omega⟩ ∈ (p.takeUntil (v ⟨0, by omega⟩) h0p).support := by
        have hmem_app := hmp; rw [← Walk.take_spec p h0p, Walk.mem_support_append_iff] at hmem_app
        exact hmem_app.resolve_right hdrop
      let p' := ((p.takeUntil (v ⟨0, by omega⟩) h0p).dropUntil
        (v ⟨γ.length - 1, by omega⟩) htake).reverse
      refine ⟨p', ((hp_path.takeUntil h0p).dropUntil htake).reverse, fun u hu ↦ ?_, fun e' he' ↦ ?_⟩
      · rw [Walk.support_reverse, List.mem_reverse] at hu
        exact Walk.support_takeUntil_subset_support _ _
          (Walk.support_dropUntil_subset_support _ _ hu)
      · rw [Walk.edges_reverse, List.mem_reverse] at he'
        exact ⟨edges_subset_cycle_of_isPath hdisj p'
            (((hp_path.takeUntil h0p).dropUntil htake).reverse) (hv_range ▸ Set.mem_range_self _)
            (hv_range ▸ Set.mem_range_self _) e'
            (by rw [Walk.edges_reverse, List.mem_reverse]; exact he'),
          hp_avoid e' (Walk.edges_takeUntil_subset_edges _ _
            (Walk.edges_dropUntil_subset_edges _ _ he'))⟩
  obtain ⟨p', -, hp'_supp, hp'_edges⟩ := hex_arc
  have hvisit : ∀ {x y : V} (w : G.Walk x y) (a b : Fin γ.length),
      x = v a → y = v b → (∀ e' ∈ w.edges, e' ∈ γ.edges ∧ e' ≠ e) →
      a.1 ≤ k.1 → k.1 ≤ b.1 → v k ∈ w.support := by
    intro x y w; induction w with
    | nil =>
      rintro a b rfl hy _ hak hkb
      have : a = k := Fin.ext (by have := hv_inj hy; subst this; omega)
      rw [← this]; exact Walk.start_mem_support _
    | @cons x₁ y₁ z hxy q' ih =>
      rintro a b rfl rfl hq hak hkb
      by_cases hak_eq : a = k
      · rw [← hak_eq]; exact Walk.start_mem_support _
      · obtain ⟨hmem, hne_e⟩ := hq s(v a, y₁) (by simp)
        obtain ⟨t, c', rfl, ht, hstep⟩ :=
          simpleCycle_step_of_mem_edges hv_inj hv_range hedge_mem hmem
        have ht_ne : t.1 ≠ γ.length - 1 := fun hlast_t ↦ hne_e <| by
          have ht_eq : t = ⟨γ.length - 1, by omega⟩ := Fin.ext hlast_t
          have ht1_eq : t + 1 = ⟨0, by omega⟩ := Fin.ext (by
            rw [fin_add_one_val (by omega)]; dsimp; split_ifs <;> omega)
          have hvt : v t = v ⟨γ.length - 1, by omega⟩ := congrArg v ht_eq
          have hvt1 : v (t + 1) = v ⟨0, by omega⟩ := congrArg v ht1_eq
          rw [ht, hvt, hvt1, he_eq]
        have ht1_val : (t + 1).1 = t.1 + 1 := by
          rw [fin_add_one_val (by omega)]; split_ifs <;> omega
        have hca : c'.1 ≤ a.1 + 1 := by rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hck : c'.1 ≤ k.1 := by
          have : a.1 < k.1 := lt_of_le_of_ne hak (fun h ↦ hak_eq (Fin.ext h)); omega
        exact Walk.support_subset_support_cons _ _
          (ih c' b rfl rfl (fun e' he' ↦ hq e' (by simp [he'])) hck hkb)
  exact Walk.support_toPath_subset_support qG
    (hp'_supp (hvisit p' ⟨0, by omega⟩ ⟨γ.length - 1, by omega⟩ rfl rfl hp'_edges
      (by dsimp; omega) (by dsimp; omega)))

end CycleRootHelpers

/-! ### 2. Single-Component and Multi-Component Resolving Extensions -/

private lemma metricDim_le_add_one_of_cycleRoot_eq_zero [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {e : Sym2 V} (he : e ∈ γ.edges) (hG' : (G.deleteEdges {e}).Connected)
    {v : Fin γ.length → V} (hv_inj : Function.Injective v) (hv_range : Set.range v = cycleVerts γ)
    (hedge_mem : ∀ e' ∈ γ.edges, ∃ t : Fin γ.length, e' = s(v t, v (t + 1)))
    (hdist : ∀ i j : Fin γ.length, i ≤ j →
      G.dist (v i) (v j) = min (j.1 - i.1) (γ.length - j.1 + i.1))
    (hdist' : ∀ i j : Fin γ.length, i ≤ j →
      (G.deleteEdges {e}).dist (v i) (v j) = j.1 - i.1)
    (he_eq : e = s(v ⟨γ.length - 1, by have := γ.three_le_length; omega⟩,
      v ⟨0, by have := γ.three_le_length; omega⟩))
    {S : Finset V} (hS_gen : (G.deleteEdges {e}).IsMetricGenerator (S : Set V))
    (hS_zero : ∀ s ∈ S, cycleRoot hG γ hdisj s = v ⟨0, by have := γ.three_le_length; omega⟩) :
    ∃ y_r : V, G.IsMetricGenerator (insert y_r (S : Set V)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G' := G.deleteEdges {e}; let m := γ.length; have hm3 : 3 ≤ m := γ.three_le_length
  let i0 : Fin m := ⟨0, by omega⟩; let im1 : Fin m := ⟨m - 1, by omega⟩
  have h0v : i0.1 = 0 := rfl; have hmv : im1.1 = m - 1 := rfl
  let rIdx := cycleRootIdx hG γ hdisj hv_range
  have hrIdx_v : ∀ i : Fin m, rIdx (v i) = i := cycleRootIdx_v hG γ hdisj hv_inj hv_range
  have hv_rIdx : ∀ x : V, v (rIdx x) = cycleRoot hG γ hdisj x :=
    v_cycleRootIdx_eq hG γ hdisj hv_range
  have hreach_r : ∀ x : V, (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x (v (rIdx x)) :=
    fun x ↦ hv_rIdx x ▸ reachable_deleteEdges_cycleRoot hG γ hdisj x
  have hS_i0 : ∀ s ∈ S, rIdx s = i0 := fun s hs ↦ hv_inj ((hv_rIdx s).trans (hS_zero s hs))
  have hG'_decomp : ∀ x y : V, rIdx x ≠ rIdx y → G'.dist x y =
      G.dist x (v (rIdx x)) + G'.dist (v (rIdx x)) (v (rIdx y)) + G.dist (v (rIdx y)) y :=
    fun x y hne ↦ dist_eq_add_of_le_of_not_reachable hdisj
      (deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he))) (deleteEdges_le _)
      (hv_range ▸ Set.mem_range_self _) (hv_range ▸ Set.mem_range_self _) (hv_inj.ne hne)
      (hreach_r x) (hreach_r y) (hG' _ _)
  have hG_decomp : ∀ x y : V, rIdx x ≠ rIdx y → G.dist x y =
      G.dist x (v (rIdx x)) + G.dist (v (rIdx x)) (v (rIdx y)) + G.dist (v (rIdx y)) y :=
    fun x y hne ↦ dist_eq_add_of_not_reachable_deleteEdges_cycle hdisj
      (hv_range ▸ Set.mem_range_self _) (hv_range ▸ Set.mem_range_self _) (hv_inj.ne hne)
      (hreach_r x) (hreach_r y)
  have hmid_singleton : ∀ {k : Fin m}, 0 < k.1 → k.1 < m - 1 → ∀ z : V, rIdx z = k → z = v k := by
    intro k hk0 hkm z hzk; by_contra hzne
    have him1k : v im1 ∈ ({v k}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr fun h ↦ by
      have := congrArg Fin.val (hv_inj h); omega
    let c₁ := (G'.induce ({v k}ᶜ : Set V)).connectedComponentMk ⟨v im1, him1k⟩
    let c₂ := (G'.induce ({v k}ᶜ : Set V)).connectedComponentMk
      ⟨z, Set.mem_compl_singleton_iff.mpr hzne⟩
    have hc_ne : c₁ ≠ c₂ := fun heq ↦ by
      obtain ⟨q⟩ := ConnectedComponent.eq.mp heq
      have hzq : cycleRoot hG γ hdisj (v im1) ≠ cycleRoot hG γ hdisj z := by
        rw [← hv_rIdx (v im1), ← hv_rIdx z, hrIdx_v, hzk]; exact him1k
      have hmem := (mem_support_cycleRoot_of_ne hG γ hdisj hzq
        ((q.map (Embedding.induce _).toHom).mapLe (deleteEdges_le {e}))).2
      rw [← hv_rIdx z, hzk] at hmem; exact notMem_support_induce_compl_walk q hmem
    have hc₁_disj : Disjoint c₁.supp (Subtype.val ⁻¹' (S : Set V)) :=
      Set.disjoint_left.mpr fun ⟨s, _⟩ hs_supp hsS ↦ by
        obtain ⟨q⟩ := ConnectedComponent.eq.mp ((c₁.mem_supp_iff _).mp hs_supp)
        let q' : G'.Walk s (v im1) := q.map (Embedding.induce _).toHom
        exact notMem_support_induce_compl_walk q
          (walk_deleteEdges_visit_cycle_vert hG γ hdisj hv_inj hv_range hedge_mem he_eq
            (by rw [← hv_rIdx s, hS_i0 s hsS]) (by rw [← hv_rIdx (v im1), hrIdx_v]) hk0 hkm q')
    have hc₂_disj : Disjoint c₂.supp (Subtype.val ⁻¹' (S : Set V)) :=
      Set.disjoint_left.mpr fun ⟨s, _⟩ hs_supp hsS ↦ by
        obtain ⟨q⟩ := ConnectedComponent.eq.mp ((c₂.mem_supp_iff _).mp hs_supp)
        have hsz : cycleRoot hG γ hdisj s ≠ cycleRoot hG γ hdisj z := by
          rw [← hv_rIdx s, ← hv_rIdx z, hS_i0 s hsS, hzk]
          exact hv_inj.ne (Fin.ne_of_val_ne (by omega))
        have hmem := (mem_support_cycleRoot_of_ne hG γ hdisj hsz
          ((q.map (Embedding.induce _).toHom).mapLe (deleteEdges_le {e}))).2
        rw [← hv_rIdx z, hzk] at hmem; exact notMem_support_induce_compl_walk q hmem
    exact hc_ne (connectedComponent_induce_compl_eq_of_disjoint hG' (v k) hS_gen hc₁_disj hc₂_disj)
  have hv0_inj : ∀ {w₁ w₂ : V}, rIdx w₁ ≠ i0 → rIdx w₂ ≠ i0 →
      G'.dist (v i0) w₁ = G'.dist (v i0) w₂ → w₁ = w₂ := fun {w₁ w₂} hw₁ hw₂ hdeq ↦ by
    refine (isMetricGenerator_iff G' (S : Set V)).mp hS_gen fun s hsS ↦ ?_
    rw [← (hG' s w₁).coe_dist_eq_edist, ← (hG' s w₂).coe_dist_eq_edist]; congr 1
    have h1 : rIdx s ≠ rIdx w₁ := by rw [hS_i0 s hsS]; exact hw₁.symm
    have h2 : rIdx s ≠ rIdx w₂ := by rw [hS_i0 s hsS]; exact hw₂.symm
    have hdw₁ := hG'_decomp (v i0) w₁ (by rw [hrIdx_v]; exact hw₁.symm)
    have hdw₂ := hG'_decomp (v i0) w₂ (by rw [hrIdx_v]; exact hw₂.symm)
    rw [hrIdx_v, SimpleGraph.dist_self, zero_add] at hdw₁ hdw₂
    rw [hG'_decomp s w₁ h1, hG'_decomp s w₂ h2, hS_i0 s hsS]; omega
  obtain ⟨y_r, hyr_T, hyr_max⟩ := (Finset.univ.filter fun z : V ↦ rIdx z = im1).exists_max_image
    (fun z ↦ G.dist (v im1) z) ⟨v im1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrIdx_v im1⟩⟩
  have hyr_idx : rIdx y_r = im1 := (Finset.mem_filter.mp hyr_T).2
  let r := G.dist (v im1) y_r
  have hyr_dist : ∀ w : V, rIdx w = im1 →
      G.dist (v im1) w ≤ r ∧ G.dist y_r w = r - G.dist (v im1) w := fun w hw ↦ by
    have hle : G.dist (v im1) w ≤ r := hyr_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
    obtain ⟨q, hqp, hql⟩ := hG.exists_path_of_dist (v im1) y_r
    let dw := G.dist (v im1) w; let u := q.getVert dw
    have hu_idx : rIdx u = im1 := by
      by_contra hne
      rcases Nat.eq_zero_or_pos dw with h0 | hpos
      · exact hne (by simp [u, h0, hrIdx_v])
      · have hmy : cycleRoot hG γ hdisj u ≠ cycleRoot hG γ hdisj y_r := by
          rw [← hv_rIdx u, ← hv_rIdx y_r, hyr_idx]; exact hv_inj.ne hne
        have hm_drop := (mem_support_cycleRoot_of_ne hG γ hdisj hmy (q.drop dw)).2
        rw [← hv_rIdx y_r, hyr_idx] at hm_drop
        cases q with
        | nil => simp only [Walk.length_nil] at hql; have : r = 0 := hql.symm; omega
        | @cons _ b _ hadj q' =>
          have hnot := ((Walk.cons_isPath_iff hadj q').mp hqp).2
          rw [Walk.drop_support_eq_support_drop_min, min_eq_left (hql.symm ▸ hle),
            Walk.support_cons] at hm_drop
          obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          exact hnot (List.mem_of_mem_drop (hd' ▸ hm_drop))
    have hle1 : G.dist (v im1) u ≤ dw :=
      (dist_le (q.take dw)).trans_eq (by rw [Walk.take_length, min_eq_left (hql.symm ▸ hle)])
    have hle2 : G.dist u y_r ≤ r - dw :=
      (dist_le (q.drop dw)).trans_eq (by rw [Walk.drop_length, hql])
    have htri : r ≤ G.dist (v im1) u + G.dist u y_r := hG.dist_triangle
    have hdu : G.dist (v im1) u = dw := by omega
    have hu_eq_w : u = w := hv0_inj (hu_idx ▸ Fin.ne_of_val_ne (by omega))
      (hw ▸ Fin.ne_of_val_ne (by omega)) <| by
      have h1 := hG'_decomp (v i0) u (by rw [hrIdx_v, hu_idx]; exact Fin.ne_of_val_ne (by omega))
      have h2 := hG'_decomp (v i0) w (by rw [hrIdx_v, hw]; exact Fin.ne_of_val_ne (by omega))
      rw [hrIdx_v, SimpleGraph.dist_self, zero_add, hu_idx, hdu] at h1
      rw [hrIdx_v, SimpleGraph.dist_self, zero_add, hw] at h2; exact h1.trans h2.symm
    refine ⟨hle, ?_⟩; rw [dist_comm (u := y_r) (v := w), ← hu_eq_w]; omega
  refine ⟨y_r, (hG.isMetricGenerator_iff_dist _).mpr fun x y hxy ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hy_eq : G.dist y_r x = G.dist y_r y := hnot y_r (Set.mem_insert _ _)
  have hS_eq : ∀ s ∈ S, G.dist s x = G.dist s y := fun s hs ↦ hnot s (Set.mem_insert_of_mem _ hs)
  obtain ⟨s₀, hs₀, hG'_ne⟩ := (hG'.isMetricGenerator_iff_dist (S : Set V)).mp hS_gen hxy
  have hi0s : rIdx s₀ = i0 := hS_i0 s₀ hs₀
  have hmid_mem : ∀ w, rIdx w ≠ i0 → rIdx w ≠ im1 → w = v (rIdx w) := fun w hw0 hwm ↦
    hmid_singleton (Nat.pos_of_ne_zero (fun h ↦ hw0 (Fin.ext (h.trans h0v.symm))))
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp (by have := (rIdx w).isLt; omega))
        (fun h ↦ hwm (Fin.ext (h.trans hmv.symm)))) w rfl
  have h_yr_mid : ∀ w, rIdx w ≠ i0 → rIdx w ≠ im1 →
      G.dist y_r w = r + G.dist (v im1) (v (rIdx w)) := fun w hw0 hwm ↦ by
    have h1 := hG_decomp y_r w (by rw [hyr_idx]; exact Ne.symm hwm)
    have h2 : G.dist (v (rIdx w)) w = 0 := by rw [← hmid_mem w hw0 hwm, SimpleGraph.dist_self]
    rw [hyr_idx, dist_comm (u := y_r) (v := v im1), h2, add_zero] at h1; exact h1
  have hzero_ne : ∀ {a b : V}, rIdx a = i0 → rIdx b ≠ i0 → G.dist y_r a = G.dist y_r b →
      (∀ s ∈ S, G.dist s a = G.dist s b) → False := fun {a b} ha hb hy_ab hS_ab ↦ by
    by_cases hbm : rIdx b = im1
    · have hyb := (hyr_dist b hbm).1; have hyb2 := (hyr_dist b hbm).2
      change G.dist y_r b = r - G.dist (v im1) b at hyb2
      have hya := hG_decomp y_r a (by rw [hyr_idx, ha]; exact Fin.ne_of_val_ne (by omega))
      have h0m : G.dist (v im1) (v i0) = 1 := by
        rw [dist_comm (u := v im1) (v := v i0), hdist i0 im1 (Fin.zero_le _)]; omega
      have hr_def : G.dist (v im1) y_r = r := rfl
      rw [hyr_idx, ha, dist_comm (u := y_r) (v := v im1), h0m, hr_def] at hya; omega
    · have hb_eq : b = v (rIdx b) := hmid_mem b hb hbm
      have hdi0 : G.dist (v i0) (v (rIdx b)) = min (rIdx b).1 (m - (rIdx b).1) := by
        simpa [i0] using hdist i0 (rIdx b) (Fin.zero_le _)
      have hdb0 : G.dist (v (rIdx b)) b = 0 := by rw [← hb_eq, SimpleGraph.dist_self]
      let j : Fin m := if (rIdx b).1 ≤ m - (rIdx b).1 then rIdx b else ⟨m - (rIdx b).1, by omega⟩
      have hj0 : j ≠ i0 := by
        dsimp [j]; split_ifs
        · exact hb
        · exact Fin.ne_of_val_ne (by change m - (rIdx b).1 ≠ i0.1; rw [h0v]; omega)
      have hjv : G'.dist (v i0) (v j) = G.dist (v i0) (v (rIdx b)) := by
        rw [hdist' i0 j (Fin.zero_le j), hdi0, h0v, Nat.sub_zero]
        by_cases hle_b : (rIdx b).1 ≤ m - (rIdx b).1 <;> simp only [j, hle_b, ↓reduceIte] <;> omega
      have hEq : a = v j := (isMetricGenerator_iff G' (S : Set V)).mp hS_gen fun s hsS ↦ by
        rw [← (hG' s a).coe_dist_eq_edist, ← (hG' s (v j)).coe_dist_eq_edist]; congr 1
        rw [dist_deleteEdges_singleton_eq_of_reachable hdisj he (hv_range ▸ Set.mem_range_self i0)
          (hS_i0 s hsS ▸ hreach_r s) (ha ▸ hreach_r a), hS_ab s hsS]
        have hGb := hG_decomp s b (by rw [hS_i0 s hsS]; exact hb.symm)
        have hG'j := hG'_decomp s (v j) (by rw [hS_i0 s hsS, hrIdx_v]; exact hj0.symm)
        rw [hS_i0 s hsS, hdb0] at hGb
        rw [hS_i0 s hsS, hrIdx_v j, SimpleGraph.dist_self] at hG'j
        change G'.dist s (v j) = _ at hG'j; rw [hGb, hG'j, hjv]
      exact hj0 (by rw [← hrIdx_v j, ← hEq, ha])
  have h_im_mid : ∀ {a b : V}, rIdx a = im1 → rIdx b ≠ i0 → rIdx b ≠ im1 →
      G.dist y_r a = G.dist y_r b → False := fun {a b} ham hb0 hbm hy_ab ↦ by
    have h1 := (hyr_dist a ham).1; have h2 := (hyr_dist a ham).2; have hby := h_yr_mid b hb0 hbm
    rw [dist_comm (u := v im1) (v := v (rIdx b)),
      hdist (rIdx b) im1 (Fin.le_def.mpr (by omega))] at hby; omega
  by_cases hx0 : rIdx x = i0 <;> by_cases hy0 : rIdx y = i0
  · apply hG'_ne
    rw [dist_deleteEdges_singleton_eq_of_reachable hdisj he (hv_range ▸ Set.mem_range_self i0)
        (hi0s ▸ hreach_r s₀) (hx0 ▸ hreach_r x),
      dist_deleteEdges_singleton_eq_of_reachable hdisj he (hv_range ▸ Set.mem_range_self i0)
        (hi0s ▸ hreach_r s₀) (hy0 ▸ hreach_r y), hS_eq s₀ hs₀]
  · exact hzero_ne hx0 hy0 hy_eq hS_eq
  · exact hzero_ne hy0 hx0 hy_eq.symm (fun s hs ↦ (hS_eq s hs).symm)
  · have hdx_y : G.dist (v i0) x = G.dist (v i0) y := by
      have h1 := hG_decomp s₀ x (by rw [hi0s]; exact Ne.symm hx0)
      have h2 := hG_decomp s₀ y (by rw [hi0s]; exact Ne.symm hy0)
      have h1' := hG_decomp (v i0) x (by rw [hrIdx_v]; exact Ne.symm hx0)
      have h2' := hG_decomp (v i0) y (by rw [hrIdx_v]; exact Ne.symm hy0)
      rw [hrIdx_v, SimpleGraph.dist_self, zero_add] at h1' h2'; rw [hi0s] at h1 h2
      have := hS_eq s₀ hs₀; omega
    by_cases hxm : rIdx x = im1 <;> by_cases hym : rIdx y = im1
    · apply hxy; refine hv0_inj hx0 hy0 ?_
      have h1 := hG'_decomp (v i0) x (by rw [hrIdx_v]; exact Ne.symm hx0)
      have h2 := hG'_decomp (v i0) y (by rw [hrIdx_v]; exact Ne.symm hy0)
      have h1' := hG_decomp (v i0) x (by rw [hrIdx_v]; exact Ne.symm hx0)
      have h2' := hG_decomp (v i0) y (by rw [hrIdx_v]; exact Ne.symm hy0)
      rw [hrIdx_v, SimpleGraph.dist_self, zero_add] at h1 h2 h1' h2'
      rw [hxm] at h1 h1'; rw [hym] at h2 h2'; omega
    · exact h_im_mid hxm hy0 hym hy_eq
    · exact h_im_mid hym hx0 hxm hy_eq.symm
    · have hne_xy : (rIdx x).1 ≠ (rIdx y).1 := fun h ↦
        hxy (by rw [hmid_mem x hx0 hxm, hmid_mem y hy0 hym, Fin.ext h])
      have hx_yr := h_yr_mid x hx0 hxm; have hy_yr := h_yr_mid y hy0 hym
      have hx0' := congrArg (G.dist (v i0)) (hmid_mem x hx0 hxm)
      have hy0' := congrArg (G.dist (v i0)) (hmid_mem y hy0 hym)
      have hd1 : G.dist (v i0) (v (rIdx x)) = min (rIdx x).1 (m - (rIdx x).1) := by
        simpa [i0] using hdist i0 (rIdx x) (Fin.zero_le _)
      have hd2 : G.dist (v i0) (v (rIdx y)) = min (rIdx y).1 (m - (rIdx y).1) := by
        simpa [i0] using hdist i0 (rIdx y) (Fin.zero_le _)
      rw [dist_comm (u := v im1) (v := v (rIdx x)), hdist (rIdx x) im1
        (Fin.le_def.mpr (by omega))] at hx_yr
      rw [dist_comm (u := v im1) (v := v (rIdx y)), hdist (rIdx y) im1
        (Fin.le_def.mpr (by omega))] at hy_yr
      omega

private lemma metricDim_le_add_one_of_two_roots {G : SimpleGraph V}
    (hG : G.Connected) (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {e : Sym2 V} (he : e ∈ γ.edges) (hG' : (G.deleteEdges {e}).Connected)
    {v : Fin γ.length → V} (hv_inj : Function.Injective v) (hv_range : Set.range v = cycleVerts γ)
    (hdist : ∀ i j : Fin γ.length, i ≤ j →
      G.dist (v i) (v j) = min (j.1 - i.1) (γ.length - j.1 + i.1))
    {S : Finset V} (hS_gen : (G.deleteEdges {e}).IsMetricGenerator (S : Set V))
    (htwo : ∃ α₁ ∈ S, ∃ α₂ ∈ S, cycleRoot hG γ hdisj α₁ ≠ cycleRoot hG γ hdisj α₂) :
    ∃ α₀ : V, G.IsMetricGenerator (insert α₀ (S : Set V)) := by
  classical
  have hm3 : 3 ≤ γ.length := γ.three_le_length
  let rIdx := cycleRootIdx hG γ hdisj hv_range
  have hrIdx_v : ∀ i : Fin γ.length, rIdx (v i) = i := cycleRootIdx_v hG γ hdisj hv_inj hv_range
  have hv_rIdx : ∀ x : V, v (rIdx x) = cycleRoot hG γ hdisj x :=
    v_cycleRootIdx_eq hG γ hdisj hv_range
  have hreach_r : ∀ x : V, (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x (v (rIdx x)) :=
    fun x ↦ by rw [hv_rIdx]; exact reachable_deleteEdges_cycleRoot hG γ hdisj x
  have hG'_decomp : ∀ {x y : V}, rIdx x ≠ rIdx y →
      (G.deleteEdges {e}).dist x y = G.dist x (v (rIdx x)) +
        (G.deleteEdges {e}).dist (v (rIdx x)) (v (rIdx y)) + G.dist (v (rIdx y)) y :=
    fun {x y} hne ↦ dist_eq_add_of_le_of_not_reachable hdisj
      (deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he))) (deleteEdges_le _)
      (hv_range ▸ Set.mem_range_self _) (hv_range ▸ Set.mem_range_self _) (hv_inj.ne hne)
      (hreach_r x) (hreach_r y) (hG' _ _)
  have hG_decomp : ∀ {x y : V}, rIdx x ≠ rIdx y →
      G.dist x y = G.dist x (v (rIdx x)) + cycDist γ.length (rIdx x) (rIdx y) +
        G.dist (v (rIdx y)) y := fun {x y} hne ↦ by
    rw [dist_eq_add_of_not_reachable_deleteEdges_cycle hdisj
      (hv_range ▸ Set.mem_range_self _) (hv_range ▸ Set.mem_range_self _) (hv_inj.ne hne)
      (hreach_r x) (hreach_r y), cycDist_eq_dist hdist]
  obtain ⟨α₀, α, β, γ₀, hα, hβ, hγ₀, hab, hac, hbc, hhalf⟩ :
      ∃ α₀ α β γ₀ : V, α ∈ insert α₀ (S : Set V) ∧ β ∈ insert α₀ (S : Set V) ∧
        γ₀ ∈ insert α₀ (S : Set V) ∧ rIdx α ≠ rIdx β ∧ rIdx α ≠ rIdx γ₀ ∧
        rIdx β ≠ rIdx γ₀ ∧ cycDist γ.length (rIdx α) (rIdx β) = γ.length / 2 := by
    by_cases hhalf_ex : ∃ a ∈ S, ∃ b ∈ S, cycDist γ.length (rIdx a) (rIdx b) = γ.length / 2
    · obtain ⟨a, haS, b, hbS, hcd⟩ := hhalf_ex
      have hcard : ({rIdx a, rIdx b} : Finset (Fin γ.length)).card <
          (Finset.univ : Finset (Fin γ.length)).card := Finset.card_le_two.trans_lt (by simp; omega)
      obtain ⟨i₃, hi₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have h3a : rIdx a ≠ rIdx (v i₃) := by rw [hrIdx_v]; exact fun h ↦ hi₃.2 (by simp [h])
      have h3b : rIdx b ≠ rIdx (v i₃) := by rw [hrIdx_v]; exact fun h ↦ hi₃.2 (by simp [h])
      have hab' : rIdx a ≠ rIdx b := fun h ↦ by rw [h, cycDist_self] at hcd; omega
      exact ⟨v i₃, a, b, v i₃, Set.mem_insert_of_mem _ haS, Set.mem_insert_of_mem _ hbS,
        Set.mem_insert _ _, hab', h3a, h3b, hcd⟩
    · obtain ⟨α₁, hα₁, α₂, hα₂, h12⟩ := htwo
      have hr12 : rIdx α₁ ≠ rIdx α₂ := fun h ↦ h12 (by rw [← hv_rIdx α₁, ← hv_rIdx α₂, h])
      let d : Fin γ.length := ⟨γ.length / 2, by omega⟩; let i₀ : Fin γ.length := rIdx α₁ + d
      have hcd : cycDist γ.length (rIdx α₁) i₀ = γ.length / 2 := by
        have h1 := cycDist_shift (rIdx α₁) i₀ (rIdx α₁)
        rw [sub_self, show i₀ - rIdx α₁ = d by dsimp [i₀]; abel] at h1
        rw [← h1, cycDist_eq_of_le (Fin.zero_le d)]; dsimp [d]; omega
      have h10 : rIdx α₁ ≠ i₀ := fun h ↦ by rw [h, cycDist_self] at hcd; omega
      have h02 : i₀ ≠ rIdx α₂ := fun h ↦ hhalf_ex ⟨α₁, hα₁, α₂, hα₂, h ▸ hcd⟩
      exact ⟨v i₀, α₁, v i₀, α₂, Set.mem_insert_of_mem _ hα₁, Set.mem_insert _ _,
        Set.mem_insert_of_mem _ hα₂, by rw [hrIdx_v]; exact h10, hr12,
        by rw [hrIdx_v]; exact h02, by rw [hrIdx_v]; exact hcd⟩
  refine ⟨α₀, (hG.isMetricGenerator_iff_dist _).mpr fun x y hxy ↦ ?_⟩
  by_contra hnot; push Not at hnot
  by_cases hsame : rIdx x = rIdx y
  · obtain ⟨μ, hμS, hG'_ne⟩ := (hG'.isMetricGenerator_iff_dist (S : Set V)).mp hS_gen hxy
    have hμ_eq := hnot μ (Set.mem_insert_of_mem _ hμS)
    by_cases hμx : rIdx μ = rIdx x
    · apply hG'_ne
      rw [dist_deleteEdges_singleton_eq_of_reachable hdisj he (hv_range ▸ Set.mem_range_self _)
          (hμx ▸ hreach_r μ) (hreach_r x),
        dist_deleteEdges_singleton_eq_of_reachable hdisj he (hv_range ▸ Set.mem_range_self _)
          (hμx ▸ hreach_r μ) (hsame ▸ hreach_r y), hμ_eq]
    · have h1 := hG'_decomp hμx; have h2 := hG'_decomp (hsame ▸ hμx)
      have h1' := hG_decomp hμx; have h2' := hG_decomp (hsame ▸ hμx)
      rw [← hsame] at h2 h2'; exact hG'_ne (by omega)
  · have h_eq_of_ne : ∀ z w₁ w₂ : V, rIdx w₁ ≠ rIdx z → rIdx w₂ ≠ rIdx z →
        G.dist z w₁ = G.dist z w₂ →
        G.dist w₁ (v (rIdx w₁)) + cycDist γ.length (rIdx w₁) (rIdx z) =
          G.dist w₂ (v (rIdx w₂)) + cycDist γ.length (rIdx w₂) (rIdx z) :=
      fun z w₁ w₂ h1 h2 hdz ↦ by
        rw [hG_decomp h1.symm, hG_decomp h2.symm, cycDist_comm γ.length (rIdx z) (rIdx w₁),
          cycDist_comm γ.length (rIdx z) (rIdx w₂), dist_comm (u := v (rIdx w₁)) (v := w₁),
          dist_comm (u := v (rIdx w₂)) (v := w₂)] at hdz
        omega
    have h_le_of_eq : ∀ z w₁ w₂ : V, rIdx w₁ = rIdx z → rIdx w₂ ≠ rIdx z →
        G.dist z w₁ = G.dist z w₂ → G.dist w₂ (v (rIdx w₂)) +
          cycDist γ.length (rIdx w₂) (rIdx z) ≤ G.dist w₁ (v (rIdx w₁)) :=
      fun z w₁ w₂ h1 h2 hdz ↦ by
        have htri : G.dist z w₁ ≤ G.dist z (v (rIdx z)) + G.dist (v (rIdx z)) w₁ :=
          hG.dist_triangle
        rw [hdz, hG_decomp h2.symm, cycDist_comm γ.length (rIdx z) (rIdx w₂),
          dist_comm (u := v (rIdx w₂)) (v := w₂), dist_comm (u := v (rIdx z)) (v := w₁)] at htri
        rw [h1]; omega
    have h_le_gen : ∀ z w : V,
        G.dist z w ≤ G.dist w (v (rIdx w)) + cycDist γ.length (rIdx w) (rIdx z) +
          G.dist (v (rIdx z)) z := fun z w ↦ by
      by_cases hwz : rIdx w = rIdx z
      · have htri : G.dist z w ≤ G.dist z (v (rIdx z)) + G.dist (v (rIdx z)) w :=
          hG.dist_triangle
        rw [hwz, cycDist_self, add_zero, dist_comm (u := w) (v := v (rIdx z)),
          dist_comm (u := v (rIdx z)) (v := z), add_comm]
        exact htri
      · rw [hG_decomp (Ne.symm hwz), cycDist_comm γ.length (rIdx z) (rIdx w),
          dist_comm (u := z) (v := v (rIdx z)), dist_comm (u := v (rIdx w)) (v := w)]
        omega
    have h_sum_eq : rIdx x ≠ rIdx α → rIdx y ≠ rIdx α → rIdx x ≠ rIdx β → rIdx y ≠ rIdx β →
        G.dist x (v (rIdx x)) = G.dist y (v (rIdx y)) := fun h1a h2a h1b h2b ↦ by
      have ha := h_eq_of_ne α x y h1a h2a (hnot α hα)
      have hb := h_eq_of_ne β x y h1b h2b (hnot β hβ)
      have hs1 := cycDist_sum_of_dist_eq_half hm3 hhalf (rIdx x)
      have hs2 := cycDist_sum_of_dist_eq_half hm3 hhalf (rIdx y); omega
    have h_ab_case : ∀ a b w₁ w₂ : V, cycDist γ.length (rIdx a) (rIdx b) = γ.length / 2 →
        rIdx w₁ = rIdx a → rIdx w₁ ≠ rIdx w₂ → G.dist a w₁ = G.dist a w₂ →
        G.dist b w₁ = G.dist b w₂ → False := fun a b w₁ w₂ hcd hw1a hw12 heqa heqb ↦ by
      have hw2a : rIdx w₂ ≠ rIdx a := fun h ↦ hw12 (hw1a.trans h.symm)
      have hle1 := h_le_of_eq a w₁ w₂ hw1a hw2a heqa
      have hwb : rIdx w₁ ≠ rIdx b := fun h ↦ by rw [← hw1a, h, cycDist_self] at hcd; omega
      have hle2 := h_le_gen b w₂; have hbw1 := hG_decomp hwb.symm
      have hpos := cycDist_pos_of_ne hw2a; have hhalf2 := cycDist_le_half (rIdx w₂) (rIdx b)
      rw [hw1a, cycDist_comm γ.length (rIdx b) (rIdx a), hcd,
        dist_comm (u := b) (v := v (rIdx b)), dist_comm (u := v (rIdx a)) (v := w₁)] at hbw1
      rw [hw1a] at hle1; omega
    by_cases hxa : rIdx x = rIdx α
    · exact h_ab_case α β x y hhalf hxa hsame (hnot α hα) (hnot β hβ)
    by_cases hya : rIdx y = rIdx α
    · exact h_ab_case α β y x hhalf hya (Ne.symm hsame) (hnot α hα).symm (hnot β hβ).symm
    by_cases hxb : rIdx x = rIdx β
    · exact h_ab_case β α x y (cycDist_comm γ.length _ _ ▸ hhalf) hxb hsame (hnot β hβ) (hnot α hα)
    by_cases hyb : rIdx y = rIdx β
    · exact h_ab_case β α y x (cycDist_comm γ.length _ _ ▸ hhalf) hyb (Ne.symm hsame)
        (hnot β hβ).symm (hnot α hα).symm
    have hdxy := h_sum_eq hxa hya hxb hyb
    by_cases hxc : rIdx x = rIdx γ₀
    · have hle := h_le_of_eq γ₀ x y hxc (fun h ↦ hsame (hxc.trans h.symm)) (hnot γ₀ hγ₀)
      have hpos := cycDist_pos_of_ne (fun h ↦ hsame (hxc.trans h.symm)); omega
    by_cases hyc : rIdx y = rIdx γ₀
    · have hle := h_le_of_eq γ₀ y x hyc (fun h ↦ hsame (h.trans hyc.symm)) (hnot γ₀ hγ₀).symm
      have hpos := cycDist_pos_of_ne (fun h ↦ hsame (h.trans hyc.symm)); omega
    have hc1 : cycDist γ.length (rIdx α) (rIdx x) = cycDist γ.length (rIdx α) (rIdx y) := by
      have := h_eq_of_ne α x y hxa hya (hnot α hα)
      rw [cycDist_comm γ.length (rIdx x), cycDist_comm γ.length (rIdx y)] at this; omega
    have hc2 : cycDist γ.length (rIdx β) (rIdx x) = cycDist γ.length (rIdx β) (rIdx y) := by
      have := h_eq_of_ne β x y hxb hyb (hnot β hβ)
      rw [cycDist_comm γ.length (rIdx x), cycDist_comm γ.length (rIdx y)] at this; omega
    have hc3 : cycDist γ.length (rIdx γ₀) (rIdx x) = cycDist γ.length (rIdx γ₀) (rIdx y) := by
      have := h_eq_of_ne γ₀ x y hxc hyc (hnot γ₀ hγ₀)
      rw [cycDist_comm γ.length (rIdx x), cycDist_comm γ.length (rIdx y)] at this; omega
    let T3 : Finset V := {v (rIdx α), v (rIdx β), v (rIdx γ₀)}
    have hT3_sub : (T3 : Set V) ⊆ Set.range v := fun w hw ↦ by
      simp only [T3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> exact Set.mem_range_self _
    have hT3_card : 3 ≤ T3.card := by
      have h1 : v (rIdx α) ≠ v (rIdx β) := hv_inj.ne hab
      have h2 : v (rIdx α) ≠ v (rIdx γ₀) := hv_inj.ne hac
      have h3 : v (rIdx β) ≠ v (rIdx γ₀) := hv_inj.ne hbc
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    obtain ⟨w, hwT, hwne⟩ := resolves_range_of_cycle_dist_finset hm3 hdist hT3_sub hT3_card
      (v (rIdx x)) (Set.mem_range_self _) (v (rIdx y)) (Set.mem_range_self _) (hv_inj.ne hsame)
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hwT
    rcases hwT with rfl | rfl | rfl
    · exact hwne (by rw [cycDist_eq_dist hdist, cycDist_eq_dist hdist]; exact hc1)
    · exact hwne (by rw [cycDist_eq_dist hdist, cycDist_eq_dist hdist]; exact hc2)
    · exact hwne (by rw [cycDist_eq_dist hdist, cycDist_eq_dist hdist]; exact hc3)

/-! ### 3. Main Edge-Deletion Metric Dimension Inequality -/

/-- Deleting an edge `e` of a simple cycle `γ` whose `G \ γ.edges` components are vertex-disjoint
along `cycleVerts γ` increases the metric dimension by at most `1`. -/
theorem metricDim_le_metricDim_deleteEdges_add_one [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {e : Sym2 V} (he : e ∈ γ.edges) :
    G.metricDim ≤ (G.deleteEdges {e}).metricDim + 1 := by
  classical
  have hG' : (G.deleteEdges {e}).Connected := by
    obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have hnb : ¬ G.IsBridge e := fun hbr ↦
      hbr.notMem_edges_of_isCycle hc ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he)
    exact hG.preconnected.connected_deleteEdges_of_not_isBridge hnb
  obtain ⟨S, hS_card, hS_gen⟩ := (G.deleteEdges {e}).exists_finset_card_eq_metricDim
  obtain ⟨v, hv_inj, hv_range, hedge_mem, hdist, hdist', he_eq⟩ :=
    deleteEdges_singleton_cycle_dist_eq hdisj he
  let m := γ.length; have hm3 : 3 ≤ m := γ.three_le_length
  have hfin : ∃ z₀ : V, G.IsMetricGenerator (insert z₀ (S : Set V)) := by
    by_cases htwo : ∃ α₁ ∈ S, ∃ α₂ ∈ S, cycleRoot hG γ hdisj α₁ ≠ cycleRoot hG γ hdisj α₂
    · exact metricDim_le_add_one_of_two_roots hG γ hdisj he hG' hv_inj hv_range hdist hS_gen htwo
    · push Not at htwo
      obtain ⟨s₀, hs₀, -⟩ := hS_gen (hv_inj.ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega) :
        (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩))
      let i₀ := cycleRootIdx hG γ hdisj hv_range s₀
      have hS_i₀ : ∀ s ∈ S, cycleRoot hG γ hdisj s = v i₀ := fun s hs ↦
        (htwo s hs s₀ hs₀).trans (v_cycleRootIdx_eq hG γ hdisj hv_range s₀).symm
      have hi₀_end : i₀.1 = 0 ∨ i₀.1 = m - 1 := by
        by_contra hmid
        have hi0_pos : 0 < i₀.1 := Nat.pos_of_ne_zero (fun h ↦ hmid (Or.inl h))
        have him_lt : i₀.1 < m - 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp (by omega))
          (fun h ↦ hmid (Or.inr h))
        have h0ne : v ⟨0, by omega⟩ ∈ ({v i₀}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr
          (hv_inj.ne (Fin.ne_of_val_ne (by dsimp; omega)))
        have hmne : v ⟨m - 1, by omega⟩ ∈ ({v i₀}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr
          (hv_inj.ne (Fin.ne_of_val_ne (by dsimp; omega)))
        let G' := G.deleteEdges {e}
        let c₁ := (G'.induce ({v i₀}ᶜ : Set V)).connectedComponentMk ⟨v ⟨0, by omega⟩, h0ne⟩
        let c₂ := (G'.induce ({v i₀}ᶜ : Set V)).connectedComponentMk ⟨v ⟨m - 1, by omega⟩, hmne⟩
        have hc_ne : c₁ ≠ c₂ := fun heq ↦ by
          obtain ⟨q⟩ := ConnectedComponent.eq.mp heq
          exact notMem_support_induce_compl_walk q
            (walk_deleteEdges_visit_cycle_vert hG γ hdisj hv_inj hv_range hedge_mem he_eq
              (cycleRoot_of_mem_cycleVerts hG γ hdisj (hv_range ▸ Set.mem_range_self _))
              (cycleRoot_of_mem_cycleVerts hG γ hdisj (hv_range ▸ Set.mem_range_self _))
              hi0_pos him_lt (q.map (Embedding.induce _).toHom))
        have hdisj_comp : ∀ (b : Fin m) (hb : v b ∈ ({v i₀}ᶜ : Set V)),
            Disjoint ((G'.induce ({v i₀}ᶜ : Set V)).connectedComponentMk ⟨v b, hb⟩).supp
              (Subtype.val ⁻¹' (S : Set V)) := fun b hb ↦
          Set.disjoint_left.mpr fun ⟨s, _⟩ hs_supp hsS ↦ by
            obtain ⟨q⟩ := ConnectedComponent.eq.mp
              (((G'.induce ({v i₀}ᶜ : Set V)).connectedComponentMk ⟨v b, hb⟩).mem_supp_iff _ |>.mp
                hs_supp)
            have hsb : cycleRoot hG γ hdisj s ≠ cycleRoot hG γ hdisj (v b) := by
              rw [hS_i₀ s hsS,
                cycleRoot_of_mem_cycleVerts hG γ hdisj (hv_range ▸ Set.mem_range_self b)]
              exact (Set.mem_compl_singleton_iff.mp hb).symm
            let q' : G'.Walk s (v b) := q.map (Embedding.induce _).toHom
            have hmem := (mem_support_cycleRoot_of_ne hG γ hdisj hsb
              (q'.mapLe (deleteEdges_le {e}))).1
            rw [hS_i₀ s hsS] at hmem; exact notMem_support_induce_compl_walk q hmem
        exact hc_ne (connectedComponent_induce_compl_eq_of_disjoint hG' (v i₀) hS_gen
          (hdisj_comp ⟨0, by omega⟩ h0ne) (hdisj_comp ⟨m - 1, by omega⟩ hmne))
      rcases hi₀_end with hi0 | him1
      · have hi0_eq : i₀ = ⟨0, by omega⟩ := Fin.ext hi0
        exact metricDim_le_add_one_of_cycleRoot_eq_zero hG γ hdisj he hG' hv_inj hv_range hedge_mem
          hdist hdist' he_eq hS_gen (fun s hs ↦ by rw [hS_i₀ s hs, hi0_eq])
      · let rev : Fin m ≃ Fin m :=
          { toFun := fun i ↦ ⟨m - 1 - i.1, by omega⟩
            invFun := fun i ↦ ⟨m - 1 - i.1, by omega⟩
            left_inv := fun i ↦ Fin.ext (by dsimp; omega)
            right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
        let v' : Fin m → V := fun i ↦ v (rev i); have hv'_inj := hv_inj.comp rev.injective
        have hv'_range : Set.range v' = cycleVerts γ := by
          change Set.range (v ∘ rev) = cycleVerts γ
          rw [Set.range_comp, rev.surjective.range_eq, Set.image_univ, hv_range]
        have hedge'_mem : ∀ e' ∈ γ.edges, ∃ t : Fin m, e' = s(v' t, v' (t + 1)) := fun e' he' ↦ by
          obtain ⟨t, ht⟩ := hedge_mem e' he'
          by_cases htm : t.1 < m - 1
          · have ht1 : (t + 1).1 = t.1 + 1 := by
              rw [fin_add_one_val (by omega)]; split_ifs <;> omega
            let t' : Fin m := ⟨m - 2 - t.1, by omega⟩; have ht'v : t'.1 = m - 2 - t.1 := rfl
            have ht'1 : (t' + 1).1 = t'.1 + 1 := by
              rw [fin_add_one_val (by omega), ht'v]; split_ifs <;> omega
            have hr1 : rev t' = t + 1 := Fin.ext (by dsimp [rev]; rw [ht'v, ht1]; omega)
            have hr2 : rev (t' + 1) = t := Fin.ext (by dsimp [rev]; rw [ht'1, ht'v]; omega)
            exact ⟨t', ht.trans (by rw [Sym2.eq_swap]; dsimp [v']; rw [hr1, hr2])⟩
          · have hteq : t = ⟨m - 1, by omega⟩ := Fin.ext (show t.1 = m - 1 by omega)
            have ht1 : t + 1 = ⟨0, by omega⟩ := Fin.ext (by
              rw [fin_add_one_val (by omega)]; dsimp; split_ifs <;> omega)
            have hr1 : rev t = ⟨0, by omega⟩ := Fin.ext (by rw [hteq]; dsimp [rev]; omega)
            have hr2 : rev (t + 1) = ⟨m - 1, by omega⟩ := Fin.ext (by rw [ht1]; dsimp [rev])
            exact ⟨t, ht.trans (by rw [Sym2.eq_swap]; dsimp [v']; rw [hr1, hr2, ← hteq, ← ht1])⟩
        have hdist_v' : ∀ i j : Fin m, i ≤ j →
            G.dist (v' i) (v' j) = min (j.1 - i.1) (m - j.1 + i.1) := fun i j hij ↦ by
          have hle : rev j ≤ rev i := Fin.le_def.mpr (by dsimp [rev]; omega)
          dsimp only [v']; rw [SimpleGraph.dist_comm, hdist (rev j) (rev i) hle]
          dsimp [rev]; congr 1 <;> omega
        have hdist'_v' : ∀ i j : Fin m, i ≤ j →
            (G.deleteEdges {e}).dist (v' i) (v' j) = j.1 - i.1 := fun i j hij ↦ by
          have hle : rev j ≤ rev i := Fin.le_def.mpr (by dsimp [rev]; omega)
          dsimp only [v']; rw [SimpleGraph.dist_comm, hdist' (rev j) (rev i) hle]
          dsimp [rev]; omega
        have he_eq' : e = s(v' ⟨m - 1, by omega⟩, v' ⟨0, by omega⟩) := by
          rw [he_eq, Sym2.eq_swap]; dsimp only [v']
          rw [show rev ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ from Fin.ext (by dsimp [rev]; omega),
            show rev ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp [rev])]
        exact metricDim_le_add_one_of_cycleRoot_eq_zero hG γ hdisj he hG' hv'_inj hv'_range
          hedge'_mem hdist_v' hdist'_v' he_eq' hS_gen fun s hs ↦
            (hS_i₀ s hs).trans (congrArg v (Fin.ext him1.symm).symm)
  obtain ⟨z₀, hz₀⟩ := hfin
  exact (metricDim_le_of_isMetricGenerator (S := insert z₀ S) (by simpa using hz₀)).trans
    ((Finset.card_insert_le z₀ S).trans (by rw [hS_card]))

end CycleEdgeDeletionBound

end Papers.arxiv_2111_07845
