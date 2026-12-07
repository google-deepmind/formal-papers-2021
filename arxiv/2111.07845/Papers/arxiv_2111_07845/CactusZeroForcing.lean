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

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2111_07845.CycleDecomposition

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2111_07845.CycleEdgeDeletion
import Papers.arxiv_2111_07845.TreeZeroForcing
import Papers.arxiv_2111_07845.ZeroForcing
import Papers.arxiv_2111_07845.ZeroForcingCycles
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Unicyclic and Cactus Zero Forcing Bounds for Metric Dimension

Formalizes the unicyclic zero forcing bounds, the edge-disjoint-cycle characterization of cactus
graphs on `SimpleGraph.IsCactus`, the proof of $\dim(G) \le c(G) + Z(G)$ on cactus graphs, its
consequence for finite connected graphs with no even cycles, and the 5-vertex bowtie cactus
witness (`c = 2`) from Section 4.1 of Bousquet, Deschamps, Parreau, and Pelayo
(`arXiv:2111.07845v2`, `main.tex`).

## Main declarations

* `isUnicyclic_metricDim_le_zeroForcingNumber_add_two`,
  `isUnicyclic_metricDim_le_zeroForcingNumber_add_one`,
  `isUnicyclic_metricDim_le_zeroForcingNumber_add_cyclomaticNumber`.
* `HasEdgeDisjointCycles`, `deleteEdges_cycle_not_reachable_of_hasEdgeDisjointCycles`,
  `hasEdgeDisjointCycles_iff_forall_cycle_not_reachable`,
  `isCactus_iff_connected_and_hasEdgeDisjointCycles`, `isCactus_deleteEdges_cycle_not_reachable`.
* `metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_hasEdgeDisjointCycles`,
  `isCactus_metricDim_le_cyclomaticNumber_add_zeroForcingNumber`,
  `isCactus_metricDim_le_zeroForcingNumber_add_cyclomaticNumber`,
  `hasEdgeDisjointCycles_of_forall_odd_simpleCycle`,
  `isCactus_of_connected_of_forall_odd_simpleCycle`,
  `metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_forall_odd_simpleCycle`.
* `bowtieGraph`, `bowtieGraph_isCactus`, `bowtieGraph_cyclomaticNumber`, `bowtieGraph_witness`.

## Source correspondence

`main.tex` (Section 4.1, lines 758–812): ``
(`isUnicyclic_metricDim_le_zeroForcingNumber_add_two`); ``
(`isUnicyclic_metricDim_le_zeroForcingNumber_add_one`,
`isUnicyclic_metricDim_le_zeroForcingNumber_add_cyclomaticNumber`); cactus definition and
component-disjointness (`main.tex:798-807`, `HasEdgeDisjointCycles`,
`isCactus_iff_connected_and_hasEdgeDisjointCycles`, `isCactus_deleteEdges_cycle_not_reachable`);
`` (`isCactus_metricDim_le_cyclomaticNumber_add_zeroForcingNumber`,
`isCactus_metricDim_le_zeroForcingNumber_add_cyclomaticNumber`,
`metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_hasEdgeDisjointCycles`); and the
no-even-cycles remark (`main.tex:810`, `isCactus_of_connected_of_forall_odd_simpleCycle`,
`metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_forall_odd_simpleCycle`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Unicyclic Zero Forcing Bounds -/

section UnicyclicZeroForcing

variable {V : Type*} [Fintype V]

/-- If `G` is a finite unicyclic graph and `e` is a vertex pair whose deletion `G.deleteEdges {e}`
is a tree, then `G.metricDim ≤ G.zeroForcingNumber + 2`. -/
theorem isUnicyclic_metricDim_le_zeroForcingNumber_add_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {e : Sym2 V} (hT : (G.deleteEdges {e}).IsTree) :
    G.metricDim ≤ G.zeroForcingNumber + 2 := by
  obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hG.not_isAcyclic
  let γ := SimpleCycle.ofWalk c hc
  have he : e ∈ γ.edges := by_contra fun hnot ↦ by
    rw [SimpleCycle.mem_edges_ofWalk_iff] at hnot
    exact hT.isAcyclic (c.toDeleteEdges ({e} : Set (Sym2 V)) fun e' he' hmem ↦
      hnot ((Set.mem_singleton_iff.mp hmem) ▸ he')) (hc.transfer _)
  have hdim := metricDim_le_metricDim_deleteEdges_add_one hG.1 γ
    (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) he
  have htree := isTree_metricDim_le_zeroForcingNumber hT
  have hzf := zeroForcingNumber_deleteEdges_singleton_le_add_one G e; omega

/-- Every finite unicyclic graph `G` satisfies `G.metricDim ≤ G.zeroForcingNumber + 1`. -/
theorem isUnicyclic_metricDim_le_zeroForcingNumber_add_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : G.metricDim ≤ G.zeroForcingNumber + 1 := by
  obtain ⟨γ, -, -⟩ := hG.existsUnique_simpleCycle
  obtain ⟨e, he, hzf⟩ := exists_mem_cycle_zeroForcingNumber_deleteEdges_le γ
  have hdim := metricDim_le_metricDim_deleteEdges_add_one hG.1 γ
    (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) he
  have htree := isTree_metricDim_le_zeroForcingNumber (hG.deleteEdge_isTree_of_mem he); omega

/-- Cycle-rank form of the unicyclic zero forcing bound: for every finite unicyclic graph `G`,
`G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber`. -/
theorem isUnicyclic_metricDim_le_zeroForcingNumber_add_cyclomaticNumber {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber := by
  rw [hG.cyclomaticNumber_eq_one]; exact isUnicyclic_metricDim_le_zeroForcingNumber_add_one hG

end UnicyclicZeroForcing

/-! ### 2. Edge-Disjoint Cycles and Cycle-Component Disjointness -/

section EdgeDisjointCycles

variable {V W : Type*}

/-- Every edge of `G` belongs to at most one unoriented simple cycle of `G`. -/
def HasEdgeDisjointCycles (G : SimpleGraph V) : Prop :=
  ∀ (γ₁ γ₂ : G.SimpleCycle) {e : Sym2 V}, e ∈ γ₁.edges → e ∈ γ₂.edges → γ₁ = γ₂

/-- Definitional expansion of `HasEdgeDisjointCycles`. -/
theorem hasEdgeDisjointCycles_def (G : SimpleGraph V) : HasEdgeDisjointCycles G =
    (∀ (γ₁ γ₂ : G.SimpleCycle) {e : Sym2 V}, e ∈ γ₁.edges → e ∈ γ₂.edges → γ₁ = γ₂) := by rfl

@[simp] theorem hasEdgeDisjointCycles_iff {G : SimpleGraph V} : HasEdgeDisjointCycles G ↔
    ∀ (γ₁ γ₂ : G.SimpleCycle) {e : Sym2 V}, e ∈ γ₁.edges → e ∈ γ₂.edges → γ₁ = γ₂ := by rfl

private def mapSimpleCycleOfInjective {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H →g G) (hf : Function.Injective f) (γ : H.SimpleCycle) : G.SimpleCycle :=
  ⟨γ.edges.map ⟨Sym2.map f, Sym2.map.injective hf⟩, by
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    exact ⟨f u, c.map f, hc.map hf, fun e ↦ by simp [Walk.edges_map]⟩⟩

private lemma hasEdgeDisjointCycles_of_injective {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H →g G) (hf : Function.Injective f) (hG : HasEdgeDisjointCycles G) :
    HasEdgeDisjointCycles H := fun γ₁ γ₂ e he₁ he₂ ↦ by
  have heq := hG (mapSimpleCycleOfInjective f hf γ₁) (mapSimpleCycleOfInjective f hf γ₂)
    (Finset.mem_map.mpr ⟨e, he₁, rfl⟩) (Finset.mem_map.mpr ⟨e, he₂, rfl⟩)
  exact SimpleCycle.ext <| Finset.ext fun e' ↦ by
    simpa [mapSimpleCycleOfInjective, (Sym2.map.injective hf).eq_iff] using
      congrArg (fun γ : G.SimpleCycle ↦ Sym2.map f e' ∈ γ.edges) heq

private lemma exists_chord_path_avoiding_cycleVerts {G : SimpleGraph V} (γ : G.SimpleCycle) :
    ∀ {x v : V} (r : (G.deleteEdges (γ.edges : Set (Sym2 V))).Walk x v),
      r.IsPath → v ∈ cycleVerts γ →
      ∃ w ∈ cycleVerts γ, ∃ r₀ : (G.deleteEdges (γ.edges : Set (Sym2 V))).Walk x w,
        r₀.IsPath ∧ r₀.support ⊆ r.support ∧ ∀ z ∈ r₀.support, z ∈ cycleVerts γ → z = w
  | _, _, .nil, _, hv => ⟨_, hv, .nil, Walk.IsPath.nil, List.Subset.refl _,
      fun _ hz _ ↦ List.mem_singleton.mp hz⟩
  | a, _, .cons hab r', hr, hv => by
    classical
    by_cases ha : a ∈ cycleVerts γ
    · exact ⟨a, ha, .nil, Walk.IsPath.nil, by simp, fun _ hz _ ↦ List.mem_singleton.mp hz⟩
    · obtain ⟨w, hw, r₀, hr₀, hsub, hall⟩ :=
        exists_chord_path_avoiding_cycleVerts γ r' hr.of_cons hv
      have ha_not : a ∉ r₀.support := fun hm ↦ ((Walk.cons_isPath_iff hab r').mp hr).2 (hsub hm)
      refine ⟨w, hw, .cons hab r₀, (Walk.cons_isPath_iff hab r₀).mpr ⟨hr₀, ha_not⟩,
        List.cons_subset_cons a hsub, fun z hz hzc ↦ ?_⟩
      exact (List.mem_cons.mp hz).elim (fun hza ↦ (ha (hza ▸ hzc)).elim) (hall z · hzc)

private lemma isCycle_append_of_isPath_avoid {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {P : G.Walk a b} (hP : P.IsPath) {Q : G.Walk b a} (hQ : Q.IsPath)
    (hedges : ∀ e ∈ P.edges, e ∉ Q.edges)
    (hverts : ∀ z ∈ P.support, z ∈ Q.support → z = a ∨ z = b) : (P.append Q).IsCycle := by
  have hne : ∀ {x y z : V} {r : G.Walk x y}, r.IsPath → z ∈ r.support.tail → z ≠ x := by
    intro x y z r hr hz; cases r with
    | nil => simp at hz
    | cons h r' => exact fun heq ↦ ((Walk.cons_isPath_iff h r').mp hr).2 (heq ▸ hz)
  refine hP.isCycle_append hQ (List.disjoint_left.mpr fun z hzPt hzQt ↦
    (hverts z (List.mem_of_mem_tail hzPt) (List.mem_of_mem_tail hzQt)).elim
      (hne hP hzPt) (hne hQ hzQt)) ?_
  by_contra hnot
  match P, Q, hab, hedges, hnot with
  | .nil, _, hab, _, _ | _, .nil, hab, _, _ => exact hab rfl
  | .cons _ .nil, .cons _ .nil, _, hedges, _ =>
    exact hedges _ (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr Sym2.eq_swap)
  | .cons _ (.cons _ _), _, _, _, hnot | _, .cons _ (.cons _ _), _, _, hnot => simp at hnot

private lemma exists_theta_cycles_of_reachable_deleteEdges_cycle {G : SimpleGraph V}
    (γ : G.SimpleCycle) {u v : V} (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (huv : u ≠ v)
    (hreach : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v) :
    ∃ (γ₁ γ₂ : G.SimpleCycle) (e_shared e_new : Sym2 V) (plen : ℕ),
      e_shared ∈ γ₁.edges ∧ e_shared ∈ γ.edges ∧ e_new ∈ γ₁.edges ∧ e_new ∉ γ.edges ∧
      γ₁.length + γ₂.length = 2 * plen + γ.length := by
  classical
  obtain ⟨q₀⟩ := hreach
  match q₀.toPath.1, q₀.toPath.2 with
  | .nil, _ => exact (huv rfl).elim
  | .cons hadj r, hq =>
    obtain ⟨hr, hu_not⟩ := (Walk.cons_isPath_iff hadj r).mp hq
    obtain ⟨w, hw, r₀, hr₀, hsub, hall⟩ := exists_chord_path_avoiding_cycleVerts γ r hr hv
    have hu_not₀ : u ∉ r₀.support := fun hm ↦ hu_not (hsub hm)
    have huw : u ≠ w := fun heq ↦ hu_not₀ (heq ▸ r₀.end_mem_support)
    let Pdel : (G.deleteEdges (γ.edges : Set (Sym2 V))).Walk u w := Walk.cons hadj r₀
    let P : G.Walk u w := Pdel.mapLe (deleteEdges_le _)
    have hP : P.IsPath := ((Walk.cons_isPath_iff hadj r₀).mpr ⟨hr₀, hu_not₀⟩).mapLe _
    have hP_edges : ∀ e ∈ P.edges, e ∉ γ.edges := fun e he hm ↦ by
      have hs := Pdel.edges_subset_edgeSet (Walk.edges_mapLe_eq_edges _ _ ▸ he)
      rw [edgeSet_deleteEdges] at hs; exact hs.2 (Finset.mem_coe.mpr hm)
    have hP_verts : ∀ z ∈ P.support, z ∈ cycleVerts γ → z = u ∨ z = w := fun z hz hzc ↦
      (List.mem_cons.mp (Walk.support_mapLe_eq_support _ _ ▸ hz)).imp_right (hall z · hzc)
    obtain ⟨u₀, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have hw_c := (mem_cycleVerts_ofWalk_iff c hc w).mp hw
    let c' := c.rotate w hw_c; have hc' : c'.IsCycle := hc.rotate hw_c
    have hu_c' : u ∈ c'.support :=
      (Walk.mem_support_rotate_iff c w hw_c).mpr ((mem_cycleVerts_ofWalk_iff c hc u).mp hu)
    let Q₁ := c'.takeUntil u hu_c'; let Q₂ := c'.dropUntil u hu_c'
    have hQ₂ : Q₂.IsPath := ((Walk.take_spec c' hu_c').symm ▸ hc').isPath_of_append_right
      (Walk.not_nil_of_ne huw.symm)
    have hc'_e : ∀ e ∈ c'.edges, e ∈ (SimpleCycle.ofWalk c hc).edges := fun e he ↦
      (SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr ((c.rotate_edges w hw_c).mem_iff.mp he)
    have hc'_v : ∀ z ∈ c'.support, z ∈ cycleVerts (SimpleCycle.ofWalk c hc) := fun z hz ↦
      (mem_cycleVerts_ofWalk_iff c hc z).mpr ((Walk.mem_support_rotate_iff c w hw_c).mp hz)
    have hC₁ : (P.append Q₁).IsCycle :=
      isCycle_append_of_isPath_avoid huw hP (hc'.isPath_takeUntil hu_c')
        (fun e he heQ ↦ hP_edges e he (hc'_e e (Walk.edges_takeUntil_subset_edges c' hu_c' heQ)))
        (fun z hzP hzQ ↦
          hP_verts z hzP (hc'_v z (Walk.support_takeUntil_subset_support c' hu_c' hzQ)))
    have hC₂ : (P.reverse.append Q₂).IsCycle := isCycle_append_of_isPath_avoid huw.symm hP.reverse
      hQ₂ (fun e he heQ ↦ hP_edges e (by rwa [Walk.edges_reverse, List.mem_reverse] at he)
        (hc'_e e (Walk.edges_dropUntil_subset_edges c' hu_c' heQ)))
      (fun z hzP hzQ ↦ (hP_verts z (by rwa [Walk.support_reverse, List.mem_reverse] at hzP)
        (hc'_v z (Walk.support_dropUntil_subset_support c' hu_c' hzQ))).symm)
    obtain ⟨e_q, he_q⟩ := List.exists_mem_of_ne_nil Q₁.edges
      (Walk.edges_eq_nil.not.mpr (Walk.not_nil_of_ne huw.symm))
    obtain ⟨e_p, he_p⟩ := List.exists_mem_of_ne_nil P.edges
      (Walk.edges_eq_nil.not.mpr (Walk.not_nil_of_ne huw))
    have hlen_sum : Q₁.length + Q₂.length = c.length := by
      have h1 := congrArg Walk.length (Walk.take_spec c' hu_c')
      rwa [Walk.length_append, ← SimpleCycle.length_ofWalk c' hc',
        SimpleCycle.ofWalk_rotate c hc hw_c, SimpleCycle.length_ofWalk] at h1
    refine ⟨SimpleCycle.ofWalk (P.append Q₁) hC₁, SimpleCycle.ofWalk (P.reverse.append Q₂) hC₂,
      e_q, e_p, P.length, ?_, hc'_e e_q (Walk.edges_takeUntil_subset_edges c' hu_c' he_q),
      ?_, hP_edges e_p he_p, ?_⟩
    · rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append]; exact List.mem_append_right _ he_q
    · rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append]; exact List.mem_append_left _ he_p
    · simp only [SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_reverse]; omega

/-- If `G` has edge-disjoint cycles, distinct vertices on any simple cycle `γ` lie in distinct
connected components of `G.deleteEdges (γ.edges : Set (Sym2 V))`. -/
theorem deleteEdges_cycle_not_reachable_of_hasEdgeDisjointCycles {G : SimpleGraph V}
    (hed : HasEdgeDisjointCycles G) (γ : G.SimpleCycle) :
    ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v := fun _ hu _ hv huv hreach ↦
  let ⟨γ₁, _, _, _, _, hs₁, hsγ, hn₁, hnγ, _⟩ :=
    exists_theta_cycles_of_reachable_deleteEdges_cycle γ hu hv huv hreach
  hnγ (hed γ₁ γ hs₁ hsγ ▸ hn₁)

private lemma edges_subset_of_cycle_not_reachable {G : SimpleGraph V} {γ₁ γ₂ : G.SimpleCycle}
    (hdisj₁ : ∀ u ∈ cycleVerts γ₁, ∀ v ∈ cycleVerts γ₁, u ≠ v →
      ¬ (G.deleteEdges (γ₁.edges : Set (Sym2 V))).Reachable u v)
    {e₀ : Sym2 V} (he₁ : e₀ ∈ γ₁.edges) (he₂ : e₀ ∈ γ₂.edges) : γ₂.edges ⊆ γ₁.edges := by
  classical
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have hu₀_1 := mem_cycleVerts_of_mem_edges γ₁ he₁
    have hv₀_1 := mem_cycleVerts_of_mem_edges γ₁ (Sym2.eq_swap ▸ he₁)
    obtain ⟨_, c₂, hc₂, rfl⟩ := γ₂.exists_ofWalk_eq
    have he₂_c : s(u₀, v₀) ∈ c₂.edges := (SimpleCycle.mem_edges_ofWalk_iff c₂ hc₂ _).mp he₂
    have hu₀_2 := c₂.fst_mem_support_of_mem_edges he₂_c
    let c₂' := c₂.rotate u₀ hu₀_2; have hc₂' : c₂'.IsCycle := hc₂.rotate hu₀_2
    have hv₀_2' : v₀ ∈ c₂'.support :=
      (Walk.mem_support_rotate_iff c₂ u₀ hu₀_2).mpr (c₂.snd_mem_support_of_mem_edges he₂_c)
    have hp₂ : (c₂'.dropUntil v₀ hv₀_2').IsPath :=
      ((Walk.take_spec c₂' hv₀_2').symm ▸ hc₂').isPath_of_append_right
        (Walk.not_nil_of_ne (γ₁.edges_subset_edgeSet he₁).ne)
    intro e he
    rw [SimpleCycle.mem_edges_ofWalk_iff, ← (c₂.rotate_edges u₀ hu₀_2).mem_iff] at he
    change e ∈ c₂'.edges at he; rw [← Walk.take_spec c₂' hv₀_2', Walk.edges_append] at he
    exact (List.mem_append.mp he).elim
      (edges_subset_cycle_of_isPath hdisj₁ _ (hc₂'.isPath_takeUntil hv₀_2') hu₀_1 hv₀_1 e)
      (edges_subset_cycle_of_isPath hdisj₁ _ hp₂ hv₀_1 hu₀_1 e)

/-- A simple graph `G` has edge-disjoint cycles iff for every simple cycle `γ`, distinct vertices
on `cycleVerts γ` are unreachable in `G.deleteEdges (γ.edges : Set (Sym2 V))`. -/
theorem hasEdgeDisjointCycles_iff_forall_cycle_not_reachable {G : SimpleGraph V} :
    HasEdgeDisjointCycles G ↔ ∀ (γ : G.SimpleCycle), ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ,
      u ≠ v → ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v :=
  ⟨deleteEdges_cycle_not_reachable_of_hasEdgeDisjointCycles,
    fun hdisj _ _ _ he₁ he₂ ↦ SimpleCycle.ext (Finset.Subset.antisymm
      (edges_subset_of_cycle_not_reachable (hdisj _) he₂ he₁)
      (edges_subset_of_cycle_not_reachable (hdisj _) he₁ he₂))⟩

end EdgeDisjointCycles

/-! ### 3. Block-Theoretic Equivalence with `SimpleGraph.IsCactus` -/

section CactusCharacterization

variable {V : Type*}

private lemma connected_and_not_isCutVertex_induce_cycleVerts {G : SimpleGraph V}
    (γ : G.SimpleCycle) :
    (G.induce (cycleVerts γ)).Connected ∧ ∀ v, ¬ (G.induce (cycleVerts γ)).IsCutVertex v := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hverts : c.toSubgraph.verts = cycleVerts (SimpleCycle.ofWalk c hc) :=
    Set.ext fun y ↦ c.mem_verts_toSubgraph.trans (mem_cycleVerts_ofWalk_iff c hc y).symm
  have hle : c.toSubgraph.coe ≤ G.induce c.toSubgraph.verts := fun _ _ h ↦ c.toSubgraph.adj_sub h
  exact hverts ▸ (isVertexConnected_two_iff.mp (hc.isVertexConnected_two_toSubgraph.mono hle)).2

private lemma isUnicyclic_cycleGraph {i : ℕ} (hi : 3 ≤ i) : (cycleGraph i).IsUnicyclic := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
  refine isUnicyclic_iff.mpr ⟨connected_cycleGraph_add_one, ?_⟩
  have hsum := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (k + 3), (cycleGraph (k + 3)).degree v = 2 := fun _ ↦
    cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [Fintype.card_fin]; omega

private lemma nonempty_iso_cycleGraph_of_two_connected_of_hasEdgeDisjointCycles
    {W : Type*} [Fintype W] {H : SimpleGraph W} (hcard : 3 ≤ Fintype.card W)
    (hconn : H.Connected) (hcut : ∀ x : W, ¬ H.IsCutVertex x) (hed : HasEdgeDisjointCycles H) :
    ∃ i, 3 ≤ i ∧ Nonempty (H ≃g cycleGraph i) := by
  classical
  have hnot_acyc : ¬ H.IsAcyclic := fun hacyc ↦ by
    have hUniv : H.IsBlock Set.univ := isBlock_univ_of_forall_not_isCutVertex hconn hcut
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, hadj, heq⟩ := hacyc.exists_adj_pair_of_isBlock hUniv Set.nontrivial_univ
    have h2 : (Set.univ : Set W).ncard = 2 := heq ▸ Set.ncard_pair hadj.ne
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h2; omega
  obtain ⟨u₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
  let γ := SimpleCycle.ofWalk c hc
  have hdisj := deleteEdges_cycle_not_reachable_of_hasEdgeDisjointCycles hed γ
  have h_univ : cycleVerts γ = Set.univ := by
    ext y; simp only [Set.mem_univ, iff_true]; by_contra hy_not
    obtain ⟨u, hu, hyu⟩ := exists_reachable_deleteEdges_cycle hconn γ y
    obtain ⟨e_u, he_u, hue⟩ := (mem_cycleVerts_iff γ u).mp hu
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
    have huv : u ≠ v := fun h ↦ γ.not_isDiag_of_mem_edges he_u (Sym2.mk_isDiag_iff.mpr h)
    obtain ⟨p, hp⟩ := (hconn y v).exists_walk_notMem_support_of_not_isCutVertex (hcut u)
      (fun h ↦ hy_not (h ▸ hu)) huv.symm
    obtain ⟨w, hw, q, _, hqr⟩ := exists_walk_to_cycleVerts_avoiding_edges γ p
      (mem_cycleVerts_of_mem_edges γ (Sym2.eq_swap ▸ he_u))
    have hw_supp : w ∈ p.support :=
      hqr ▸ Walk.support_subset_support_append_left _ _ (Walk.end_mem_support _)
    exact hdisj u hu w hw (fun h ↦ hp (h.symm ▸ hw_supp)) (hyu.symm.trans q.reachable)
  have hedge_all : ∀ {x y : W}, H.Adj x y → s(x, y) ∈ γ.edges := fun {x y} hadj ↦
    by_contra fun hnot ↦ hdisj x (h_univ ▸ Set.mem_univ x) y (h_univ ▸ Set.mem_univ y) hadj.ne
      (Adj.reachable (deleteEdges_adj.mpr ⟨hadj, Finset.mem_coe.not.mpr hnot⟩))
  obtain ⟨e₀, he₀⟩ : γ.edges.Nonempty := Finset.card_pos.mp
    (by have := γ.three_le_length; rw [← SimpleCycle.length_def]; omega)
  obtain ⟨v, hvi, hvr, hem, -, -, -⟩ := deleteEdges_singleton_cycle_dist_eq hdisj he₀
  have hstep_all : ∀ t : Fin γ.length, s(v t, v (t + 1)) ∈ γ.edges := by
    let img : Finset (Sym2 W) := Finset.univ.image fun t : Fin γ.length ↦ s(v t, v (t + 1))
    have hsub : γ.edges ⊆ img := fun e he ↦ by
      obtain ⟨t, rfl⟩ := hem e he; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have hle : img.card ≤ γ.edges.card := Finset.card_image_le.trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, SimpleCycle.length_def])
    exact fun t ↦ Finset.eq_of_subset_of_card_le hsub hle ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ t)
  refine ⟨γ.length, γ.three_le_length, ⟨Iso.symm
    { toEquiv := Equiv.ofBijective v ⟨hvi, Set.range_eq_univ.mp (hvr.trans h_univ)⟩
      map_rel_iff' := fun {i j} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩ }⟩⟩
  · obtain ⟨t, c', hc'_eq, -, hstep⟩ :=
      simpleCycle_step_of_mem_edges hvi hvr hem (hedge_all hadj)
    obtain rfl : j = c' := hvi hc'_eq
    exact hstep.elim
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ TauCeti.cycleGraph_adj_add_one γ.three_le_length _)
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (TauCeti.cycleGraph_adj_add_one γ.three_le_length _).symm)
  · exact (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).elim
      (fun h ↦ h ▸ γ.edges_subset_edgeSet (hstep_all i))
      (fun h ↦ h ▸ (γ.edges_subset_edgeSet (hstep_all j)).symm)

private lemma walk_map_induce_eq {G : SimpleGraph V} {B : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ y ∈ p.support, y ∈ B),
      (p.induce B hp).map (Embedding.induce B).toHom = p
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp [Walk.induce, walk_map_induce_eq q (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy))]

/-- A finite simple graph is a cactus (`SimpleGraph.IsCactus`) iff it is connected and every edge
lies in at most one simple cycle (`HasEdgeDisjointCycles`). -/
theorem isCactus_iff_connected_and_hasEdgeDisjointCycles [Finite V] {G : SimpleGraph V} :
    G.IsCactus ↔ G.Connected ∧ HasEdgeDisjointCycles G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG ↦ ⟨hG.1, fun γ₁ γ₂ e he₁ he₂ ↦ ?_⟩, fun ⟨hconn, hed⟩ ↦ ⟨hconn, fun B hB ↦ ?_⟩⟩
  · obtain ⟨hconn₁, hcut₁⟩ := connected_and_not_isCutVertex_induce_cycleVerts γ₁
    obtain ⟨hconn₂, hcut₂⟩ := connected_and_not_isCutVertex_induce_cycleVerts γ₂
    obtain ⟨B₁, hB₁, hsub₁⟩ := exists_isBlock_superset hconn₁ hcut₁
    obtain ⟨B₂, hB₂, hsub₂⟩ := exists_isBlock_superset hconn₂ hcut₂
    obtain rfl : B₁ = B₂ := by
      induction e using Sym2.ind with | _ u v =>
        exact hB₁.eq_of_inter_nontrivial hB₂ ⟨u, ⟨hsub₁ (mem_cycleVerts_of_mem_edges γ₁ he₁),
          hsub₂ (mem_cycleVerts_of_mem_edges γ₂ he₂)⟩,
          v, ⟨hsub₁ (mem_cycleVerts_of_mem_edges γ₁ (Sym2.eq_swap ▸ he₁)),
            hsub₂ (mem_cycleVerts_of_mem_edges γ₂ (Sym2.eq_swap ▸ he₂))⟩,
          (γ₁.edges_subset_edgeSet he₁).ne⟩
    have liftCycle : ∀ (γ : G.SimpleCycle), cycleVerts γ ⊆ B₁ → ∃ γ' : (G.induce B₁).SimpleCycle,
        mapSimpleCycleOfInjective (Embedding.induce B₁).toHom Subtype.val_injective γ' = γ := by
      intro γ hsubB; obtain ⟨u₀, c, hc, rfl⟩ := γ.exists_ofWalk_eq
      have hc_sub : ∀ y ∈ c.support, y ∈ B₁ := fun y hy ↦
        hsubB ((mem_cycleVerts_ofWalk_iff c hc y).mpr hy)
      let cB := c.induce B₁ hc_sub
      have hcB_map : cB.map (Embedding.induce B₁).toHom = c := walk_map_induce_eq c hc_sub
      have hcB : cB.IsCycle :=
        (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp (hcB_map.symm ▸ hc)
      refine ⟨SimpleCycle.ofWalk cB hcB, SimpleCycle.ext (Finset.ext fun e' ↦ ?_)⟩
      simp only [mapSimpleCycleOfInjective, SimpleCycle.edges_mk, Finset.mem_map,
        Function.Embedding.coeFn_mk, SimpleCycle.mem_edges_ofWalk_iff]
      rw [← List.mem_map, ← Walk.edges_map, congrArg Walk.edges hcB_map]; rfl
    obtain ⟨γ₁', hγ₁'⟩ := liftCycle γ₁ hsub₁; obtain ⟨γ₂', hγ₂'⟩ := liftCycle γ₂ hsub₂
    have h3B : 3 ≤ B₁.ncard := by
      have hnot_acycB : ¬ (G.induce B₁).IsAcyclic := fun hacyc ↦ by
        obtain ⟨_, cB, hcB, _⟩ := γ₁'.exists_ofWalk_eq; exact hacyc cB hcB
      have := three_le_card_of_not_isAcyclic hnot_acycB
      rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rcases hG.2 B₁ hB₁ with hsub_sing | hedge_blk | ⟨_, i, hi, ⟨φ⟩⟩
    · have := (Set.ncard_le_one (Set.toFinite B₁)).mpr hsub_sing; omega
    · have := hedge_blk.2; omega
    · obtain ⟨_, -, huniq⟩ :=
        (φ.isUnicyclic_iff.mpr (isUnicyclic_cycleGraph hi)).existsUnique_simpleCycle
      rw [← hγ₁', ← hγ₂', (huniq γ₁' trivial).trans (huniq γ₂' trivial).symm]
  · rcases lt_trichotomy B.ncard 2 with hlt2 | heq2 | hgt2
    · exact Or.inl ((Set.ncard_le_one (Set.toFinite B)).mp (by omega))
    · exact Or.inr (Or.inl ⟨hB, heq2⟩)
    · have hcardB : 3 ≤ Fintype.card B := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact Or.inr (Or.inr ⟨hB, nonempty_iso_cycleGraph_of_two_connected_of_hasEdgeDisjointCycles
        hcardB hB.connected hB.not_isCutVertex (hasEdgeDisjointCycles_of_injective
          (Embedding.induce B).toHom Subtype.val_injective hed)⟩)

/-- In any finite cactus graph `G`, distinct vertices on any simple cycle `γ` are unreachable in
`G.deleteEdges (γ.edges : Set (Sym2 V))`. -/
theorem isCactus_deleteEdges_cycle_not_reachable [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) (γ : G.SimpleCycle) : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v :=
  deleteEdges_cycle_not_reachable_of_hasEdgeDisjointCycles
    (isCactus_iff_connected_and_hasEdgeDisjointCycles.mp hG).2 γ

end CactusCharacterization

/-! ### 4. Cycle-Rank Bound for Cactus Graphs and Graphs with No Even Cycles -/

section CactusZeroForcingBound

variable {V : Type*}

/-- Every finite connected simple graph `G` with edge-disjoint cycles satisfies the cycle-rank
inequality `G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber`. -/
theorem metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_hasEdgeDisjointCycles [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (hed : HasEdgeDisjointCycles G) :
    G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber := by
  have hrec : ∀ (n : ℕ) (H : SimpleGraph V) [Fintype H.edgeSet], H.Connected →
      HasEdgeDisjointCycles H → H.cyclomaticNumber = n →
      H.metricDim ≤ H.zeroForcingNumber + n := by
    intro n; induction n with
    | zero =>
      intro H _ hH _ h0
      simpa using isTree_metricDim_le_zeroForcingNumber
        ⟨hH, cyclomaticNumber_eq_zero_iff_isAcyclic.mp h0⟩
    | succ m ih =>
      intro H _ hH hedH hm
      have hnot_acyc : ¬ H.IsAcyclic := fun hacyc ↦ by
        rw [cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc] at hm; omega
      obtain ⟨u₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
      let γ := SimpleCycle.ofWalk c hc
      obtain ⟨e, he, hzf⟩ := exists_mem_cycle_zeroForcingNumber_deleteEdges_le γ
      have he_c : e ∈ c.edges := (SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he
      have hnb : ¬ H.IsBridge e := fun hbr ↦ hbr.notMem_edges_of_isCycle hc he_c
      let _ : Fintype (H.deleteEdges {e}).edgeSet := Fintype.ofFinite _
      have hcyc_del : (H.deleteEdges {e}).cyclomaticNumber = m := by
        have := cyclomaticNumber_deleteEdges_singleton_of_not_isBridge
          (c.edges_subset_edgeSet he_c) hnb; omega
      have hih := ih (H.deleteEdges {e})
        (hH.preconnected.connected_deleteEdges_of_not_isBridge hnb)
        (hasEdgeDisjointCycles_of_injective (Hom.ofLE (deleteEdges_le {e}))
          Function.injective_id hedH) hcyc_del
      have hdim := metricDim_le_metricDim_deleteEdges_add_one hH γ
        (deleteEdges_cycle_not_reachable_of_hasEdgeDisjointCycles hedH γ) he; omega
  exact hrec G.cyclomaticNumber G hG hed rfl

/-- Cycle-rank conjecture order for cactus graphs: `G.metricDim ≤ G.zeroForcingNumber + c(G)`. -/
theorem isCactus_metricDim_le_zeroForcingNumber_add_cyclomaticNumber [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsCactus) :
    G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber :=
  let ⟨hconn, hed⟩ := isCactus_iff_connected_and_hasEdgeDisjointCycles.mp hG
  metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_hasEdgeDisjointCycles hconn hed

/-- Cactus bound: `G.metricDim ≤ G.cyclomaticNumber + G.zeroForcingNumber`. -/
theorem isCactus_metricDim_le_cyclomaticNumber_add_zeroForcingNumber [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsCactus) :
    G.metricDim ≤ G.cyclomaticNumber + G.zeroForcingNumber := by
  have h := isCactus_metricDim_le_zeroForcingNumber_add_cyclomaticNumber hG; omega

/-- If every simple cycle of `G` has odd length, then `G` has edge-disjoint cycles. -/
theorem hasEdgeDisjointCycles_of_forall_odd_simpleCycle {G : SimpleGraph V}
    (hodd : ∀ γ : G.SimpleCycle, Odd γ.length) : HasEdgeDisjointCycles G := by
  refine hasEdgeDisjointCycles_iff_forall_cycle_not_reachable.mpr fun γ u hu v hv huv hreach ↦ ?_
  obtain ⟨γ₁, γ₂, _, _, plen, -, -, -, -, hlen⟩ :=
    exists_theta_cycles_of_reachable_deleteEdges_cycle γ hu hv huv hreach
  obtain ⟨k₁, hk₁⟩ := hodd γ₁; obtain ⟨k₂, hk₂⟩ := hodd γ₂; obtain ⟨k₃, hk₃⟩ := hodd γ; omega

/-- Every finite connected simple graph containing no even simple cycles is a cactus graph. -/
theorem isCactus_of_connected_of_forall_odd_simpleCycle [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hodd : ∀ γ : G.SimpleCycle, Odd γ.length) : G.IsCactus :=
  isCactus_iff_connected_and_hasEdgeDisjointCycles.mpr
    ⟨hG, hasEdgeDisjointCycles_of_forall_odd_simpleCycle hodd⟩

/-- Every finite connected simple graph containing no even simple cycles satisfies
`G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber`. -/
theorem metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_forall_odd_simpleCycle [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (hodd : ∀ γ : G.SimpleCycle, Odd γ.length) :
    G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber :=
  metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_hasEdgeDisjointCycles hG
    (hasEdgeDisjointCycles_of_forall_odd_simpleCycle hodd)

end CactusZeroForcingBound

/-! ### 5. Concrete Non-Degenerate Cactus Witness (`bowtieGraph`, `c = 2`) -/

section BowtieWitness

/-- Concrete 5-vertex bowtie cactus graph on `Fin 5` formed by two triangles `{0, 1, 2}` and
`{2, 3, 4}` sharing the single cut vertex `2`. -/
def bowtieGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (2 ≤ u.val ∧ 2 ≤ v.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun h1 ↦ ⟨h1.2, h1.1⟩) (fun h2 ↦ ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem bowtieGraph_adj_iff {u v : Fin 5} :
    bowtieGraph.Adj u v ↔ u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (2 ≤ u.val ∧ 2 ≤ v.val)) := by rfl

/-- Decidable adjacency relation on `bowtieGraph`. -/
instance instDecidableRelBowtieGraphAdj : DecidableRel bowtieGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (2 ≤ u.val ∧ 2 ≤ v.val))))

/-- `bowtieGraph` is connected. -/
theorem bowtieGraph_connected : bowtieGraph.Connected := by
  have h2 : ∀ u : Fin 5, bowtieGraph.Reachable u 2 := fun u ↦ by
    by_cases hu : u = 2
    · exact hu ▸ .rfl
    · exact Adj.reachable (by fin_cases u <;> simp_all [bowtieGraph_adj_iff])
  exact { preconnected := fun u v ↦ (h2 u).trans (h2 v).symm, nonempty := ⟨0⟩ }

private lemma bowtieGraph_simpleCycle_length_eq_three (γ : bowtieGraph.SimpleCycle) :
    γ.length = 3 := by
  have hcyc : ∀ f : bowtieGraph.edgeFinset → ZMod 2, bowtieGraph.modTwoBoundary f = 0 →
      (Finset.univ.filter fun e ↦ f e = 1).card ∈ ({0, 3, 6} : Finset ℕ) := by decide
  have hmem := hcyc γ.toCycleSpace ((mem_cycleSpace_iff_modTwoBoundary _).mp γ.toCycleSpace.2)
  have hcard : (Finset.univ.filter fun e : bowtieGraph.edgeFinset ↦
      (γ.toCycleSpace : _ → ZMod 2) e = 1).card = γ.length := by
    rw [SimpleCycle.length_def]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ by simpa using (Finset.mem_filter.mp he).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun e he ↦ ⟨⟨e, mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)⟩, by simp [he], rfl⟩
  have hle5 : γ.length ≤ 5 := by
    obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have hnd := hc.support_nodup.length_le_card
    have htl : c.support.tail.length = c.length := by cases c <;> simp
    rw [Fintype.card_fin, htl] at hnd; simpa using hnd
  have h3 := γ.three_le_length
  rw [hcard] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega

/-- `bowtieGraph` is a cactus graph. -/
theorem bowtieGraph_isCactus : bowtieGraph.IsCactus :=
  isCactus_of_connected_of_forall_odd_simpleCycle bowtieGraph_connected fun γ ↦ by
    rw [bowtieGraph_simpleCycle_length_eq_three γ]; exact ⟨1, rfl⟩

/-- `bowtieGraph` has cyclomatic number `2`. -/
theorem bowtieGraph_cyclomaticNumber : bowtieGraph.cyclomaticNumber = 2 := by
  rw [bowtieGraph_connected.cyclomaticNumber_eq]; decide

/-- Concrete intended-domain witness: `bowtieGraph` is a finite cactus graph with two cycles
(`cyclomaticNumber = 2`) satisfying the cactus cycle-rank bound
`bowtieGraph.metricDim ≤ bowtieGraph.cyclomaticNumber + bowtieGraph.zeroForcingNumber`. -/
theorem bowtieGraph_witness :
    bowtieGraph.IsCactus ∧ bowtieGraph.cyclomaticNumber = 2 ∧
      bowtieGraph.metricDim ≤ bowtieGraph.cyclomaticNumber + bowtieGraph.zeroForcingNumber :=
  ⟨bowtieGraph_isCactus, bowtieGraph_cyclomaticNumber,
    isCactus_metricDim_le_cyclomaticNumber_add_zeroForcingNumber bowtieGraph_isCactus⟩

end BowtieWitness

end Papers.arxiv_2111_07845
