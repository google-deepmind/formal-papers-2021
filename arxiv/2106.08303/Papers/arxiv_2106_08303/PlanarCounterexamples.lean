module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Geneson, Eunjeong Yi, "The distance-k
   dimension of graphs", arXiv:2106.08303v2, https://arxiv.org/abs/2106.08303. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceKMetric
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Non-Planar Counterexamples for Metric, Connected, and Distance-$k$ Dimension
Formalizes the constructive counterexamples in Section 4 (`\label{s:planar}`, Figure 1(b)
`\label{fig_planarity}(b)`, and subdivided cliques $K_{\beta+2}^*$) of Jesse Geneson and
Eunjeong Yi, *The distance-$k$ dimension of graphs* (`arXiv:2106.08303v2`):
* **Figure 1(b) (`fig1bGraph`)**: `metricDim_fig1bGraph` ($= 2$, Theorem 4.2(b)),
  `connectedMetricDim_fig1bGraph` ($= 3$, Theorem 4.4(a)), `distKDim_fig1bGraph`
  ($= 2$ for $k \ge 2$, Theorem 4.5(a)), and `not_isTopologicallyPlanar_fig1bGraph`.
* **Subdivided cliques (`subdividedClique β`, `β ≥ 3`)**:
  `not_isTopologicallyPlanar_subdividedClique`, `metricDim_subdividedClique`,
  `connectedMetricDim_subdividedClique`, `distKDim_subdividedClique`
  (Theorems 4.3(b), 4.4(b), 4.5(b)).
## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2106_08303
open SimpleGraph
variable {V : Type*}
private lemma exists_pair_of_sInf_finset_eq_two {P : Set V → Prop}
    (h : sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ P (S : Set V)} = 2) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ P ({u₁, u₂} : Set V) := by classical
  obtain ⟨S, hcard, hS⟩ := Nat.sInf_mem (by_contra fun hemp ↦ by
    rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Nat.sInf_empty] at h; omega :
      {m : ℕ | ∃ S : Finset V, S.card = m ∧ P (S : Set V)}.Nonempty)
  obtain ⟨u₁, u₂, hu12, hSeq⟩ := Finset.card_eq_two.mp (hcard.trans h)
  exact ⟨u₁, u₂, hu12, by simpa [hSeq] using hS⟩
private lemma dist_eq_one_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.dist u v = 1 :=
  Nat.cast_injective (h.reachable.coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr h))
private lemma two_le_edist_of_not_adj {G : SimpleGraph V} {u x : V} (hne : u ≠ x)
    (hadj : ¬ G.Adj x u) : (2 : ℕ∞) ≤ G.edist u x := by
  by_contra hlt; have hle1 : G.edist u x ≤ 1 := Order.le_of_lt_succ (not_le.mp hlt)
  rcases eq_or_ne (G.edist u x) 0 with h0 | hne0
  · exact hne (SimpleGraph.edist_eq_zero_iff.mp h0)
  · exact hadj (edist_eq_one_iff_adj.mp (le_antisymm hle1 (Order.one_le_iff_ne_zero.mpr hne0))).symm
private lemma adj_of_connected_pair {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hconn : (G.induce ({u, v} : Set V)).Connected) : G.Adj u v := by
  obtain ⟨p⟩ := hconn ⟨u, Or.inl rfl⟩ ⟨v, Or.inr rfl⟩
  cases p with | nil => exact absurd rfl huv | @cons _ w _ hadj _ =>
    rcases w with ⟨w, hw | hw⟩ <;> subst hw <;> first | exact absurd rfl (Adj.ne hadj) | exact hadj
/-- A vertex subset `S : Set V` is a *connected resolving set* of `G` if `S` is a metric
generator of `G` and the induced subgraph `G.induce S` is connected. -/
def IsConnectedMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsMetricGenerator S ∧ (G.induce S).Connected
/-- Definitional expansion of `IsConnectedMetricGenerator`. -/
theorem isConnectedMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    IsConnectedMetricGenerator G S ↔ G.IsMetricGenerator S ∧ (G.induce S).Connected := Iff.rfl
/-- The *connected metric dimension* $\mathrm{cdim}(G)$ of a simple graph `G`, defined as the
minimum cardinality over all finite connected resolving sets of `G`. -/
noncomputable def connectedMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ IsConnectedMetricGenerator G (S : Set V)}
/-- Definitional expansion of `connectedMetricDim`. -/
theorem connectedMetricDim_def (G : SimpleGraph V) : connectedMetricDim G =
      sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ IsConnectedMetricGenerator G (S : Set V)} := rfl
/-- Any finite connected resolving set `S` satisfies `connectedMetricDim G ≤ S.card`. -/
theorem connectedMetricDim_le_of_isConnectedMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : IsConnectedMetricGenerator G (S : Set V)) : connectedMetricDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩
/-- On any finite connected graph, `G.metricDim ≤ connectedMetricDim G`. -/
theorem metricDim_le_connectedMetricDim [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.metricDim ≤ connectedMetricDim G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty ((Finset.univ : Finset V) : Set V) := ⟨⟨hG.nonempty.some, by simp⟩⟩
  obtain ⟨S, hcard, hS⟩ := Nat.sInf_mem
    (⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isMetricGenerator_univ,
      ⟨fun x y ↦ (hG x.1 y.1).rec fun p ↦ ⟨p.map
        (⟨fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩, fun h ↦ h⟩ :
          G →g G.induce ((Finset.univ : Finset V) : Set V))⟩⟩⟩ :
      {m : ℕ | ∃ S : Finset V, S.card = m ∧ IsConnectedMetricGenerator G (S : Set V)}.Nonempty)
  exact (metricDim_le_of_isMetricGenerator hS.1).trans_eq hcard
/-! ### 1. Figure 1(b) and Theorems 4.2(b), 4.4(a) Witness, and 4.5(a) -/
/-- Adjacency predicate on `Fin 10` for the $10$-vertex graph of Figure 1(b)
(`\label{fig_planarity}(b)`), with resolving vertices `0, 1` (`v₁, v₂`) and `2..9` (`11..8`). -/
def fig1bAdj (u v : Fin 10) : Bool := let a := min u.val v.val; let b := max u.val v.val
  (a == 0 && (b == 3 || b == 6 || b == 7)) || (a == 1 && (b == 3 || b == 5 || b == 8)) ||
  (a == 2 && (b == 3 || b == 4 || b == 5)) || (a == 4 && (b == 6 || b == 9)) ||
  (a == 5 && b == 7) || (a == 8 && b == 9)
/-- The $10$-vertex non-planar graph of Figure 1(b) (`\label{fig_planarity}(b)`), satisfying
`dim(G) = 2`, `dim_k(G) = 2` for all `k ≥ 2`, and `cdim(G) = 3`. -/
def fig1bGraph : SimpleGraph (Fin 10) where
  Adj u v := fig1bAdj u v = true
  symm := ⟨fun u v h ↦ by dsimp only [fig1bAdj] at h ⊢; rwa [Nat.min_comm, Nat.max_comm]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩
private instance instDecidableRelFig1bGraphAdj : DecidableRel fig1bGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1bAdj u v = true))
/-- Definitional expansion of `fig1bGraph.Adj`. -/
theorem fig1bGraph_adj_iff (u v : Fin 10) :
    fig1bGraph.Adj u v ↔ let a := min u.val v.val; let b := max u.val v.val
      (a = 0 ∧ (b = 3 ∨ b = 6 ∨ b = 7)) ∨ (a = 1 ∧ (b = 3 ∨ b = 5 ∨ b = 8)) ∨
      (a = 2 ∧ (b = 3 ∨ b = 4 ∨ b = 5)) ∨ (a = 4 ∧ (b = 6 ∨ b = 9)) ∨
      (a = 5 ∧ b = 7) ∨ (a = 8 ∧ b = 9) := by revert u v; decide
theorem fig1bGraph_connected : fig1bGraph.Connected := by
  suffices h0 : ∀ x : Fin 10, fig1bGraph.Reachable 0 x from ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have s : ∀ {a b : Fin 10}, fig1bGraph.Adj a b → fig1bGraph.Reachable 0 a →
      fig1bGraph.Reachable 0 b := fun hab ha ↦ ha.trans (Adj.reachable hab)
  have r3 := s (by decide : fig1bGraph.Adj 0 3) (Reachable.refl 0)
  have r6 := s (by decide : fig1bGraph.Adj 0 6) (Reachable.refl 0)
  have r7 := s (by decide : fig1bGraph.Adj 0 7) (Reachable.refl 0)
  have r4 := s (by decide : fig1bGraph.Adj 6 4) r6; have r9 := s (by decide : fig1bGraph.Adj 4 9) r4
  intro x; fin_cases x <;>
    first | exact Reachable.refl _ | exact r3 | exact r4 | exact r6 | exact r7 | exact r9
          | exact s (by decide) r3 | exact s (by decide) r7 | exact s (by decide) r9
private def fig1bK33Branch : Fin 3 ⊕ Fin 3 → Set (Fin 10)
  | Sum.inl 0 => {0} | Sum.inl 1 => {1} | Sum.inl 2 => {2}
  | Sum.inr 0 => {3} | Sum.inr 1 => {4, 6, 8, 9} | Sum.inr 2 => {5, 7}
private lemma not_isWagnerPlanar_fig1bGraph : ¬ fig1bGraph.IsWagnerPlanar := by
  intro hw; apply hw.not_isMinor_completeBipartiteGraph_fin3
  refine ⟨fig1bK33Branch, fun u ↦ by fin_cases u <;> simp [fig1bK33Branch], fun u ↦ ?_,
    fun u v huv ↦ Set.disjoint_left.mpr fun x hx hy ↦ by
      fin_cases u <;> fin_cases v <;> simp only [fig1bK33Branch, Set.mem_singleton_iff,
        Set.mem_insert_iff, ne_eq, not_true_eq_false] at huv hx hy <;>
        fin_cases x <;> simp at hx hy, fun u v hadj ↦ ?_⟩
  · have hconn : ∀ {s : Set (Fin 10)} (a b c d : Fin 10),
        (∀ x, x ∈ s ↔ x = a ∨ x = b ∨ x = c ∨ x = d) → fig1bGraph.Adj a b →
        fig1bGraph.Adj b c → fig1bGraph.Adj c d → (fig1bGraph.induce s).Connected := by
      intro s a b c d hs eab ebc ecd
      have ha_m : a ∈ s := (hs a).mpr (.inl rfl); have hb_m : b ∈ s := (hs b).mpr (.inr (.inl rfl))
      have hc_m : c ∈ s := (hs c).mpr (.inr (.inr (.inl rfl)))
      have hd_m : d ∈ s := (hs d).mpr (.inr (.inr (.inr rfl)))
      have : Nonempty s := ⟨⟨a, ha_m⟩⟩; let G' := fig1bGraph.induce s
      have rab : G'.Reachable ⟨a, ha_m⟩ ⟨b, hb_m⟩ := Adj.reachable (show G'.Adj _ _ from eab)
      have rbc : G'.Reachable ⟨b, hb_m⟩ ⟨c, hc_m⟩ := Adj.reachable (show G'.Adj _ _ from ebc)
      have rcd : G'.Reachable ⟨c, hc_m⟩ ⟨d, hd_m⟩ := Adj.reachable (show G'.Adj _ _ from ecd)
      have ha : ∀ z : s, G'.Reachable ⟨a, ha_m⟩ z := fun ⟨z, hz⟩ ↦ by
        rcases (hs z).mp hz with rfl | rfl | rfl | rfl <;>
          first | exact Reachable.refl _ | exact rab | exact rab.trans rbc
                | exact rab.trans (rbc.trans rcd)
      exact ⟨fun x y ↦ (ha x).symm.trans (ha y)⟩
    fin_cases u <;> dsimp only [fig1bK33Branch] <;> first
      | exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by cases hx; cases hy; exact Reachable.refl _⟩
      | exact hconn 6 4 9 8 (fun x ↦ by simp; tauto) (by decide) (by decide) (by decide)
      | exact hconn 7 5 7 5 (fun x ↦ by simp; tauto) (by decide) (by decide) (by decide)
  · fin_cases u <;> fin_cases v <;>
      simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
        Sum.isRight_inr, Bool.false_eq_true, and_true, and_false, or_false, or_true,
        fig1bK33Branch, Set.mem_singleton_iff, Set.mem_insert_iff,
        exists_eq_left, exists_eq_or_imp] at hadj ⊢ <;> decide
/-- `fig1bGraph` contains $K_{3,3}$ as a minor and is therefore not topologically planar. -/
theorem not_isTopologicallyPlanar_fig1bGraph : ¬ fig1bGraph.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar fig1bGraph).not.mpr not_isWagnerPlanar_fig1bGraph
/-- Exact shortest-path distance table for `fig1bGraph`. -/
def fig1bDist (u v : Fin 10) : ℕ := (![
  ![0,2,2,1,2,2,1,1,3,3], ![2,0,2,1,3,1,3,2,1,2], ![2,2,0,1,1,1,2,2,3,2], ![1,1,1,0,2,2,2,2,2,3],
  ![2,3,1,2,0,2,1,3,2,1], ![2,1,1,2,2,0,3,1,2,3], ![1,3,2,2,1,3,0,2,3,2], ![1,2,2,2,3,1,2,0,3,4],
  ![3,1,3,2,2,2,3,3,0,1], ![3,2,2,3,1,3,2,4,1,0]] : Fin 10 → Fin 10 → ℕ) u v
private lemma fig1bDist_step : ∀ (d : ℕ) (u v : Fin 10),
    fig1bDist u v = d + 1 → ∃ w : Fin 10, fig1bGraph.Adj u w ∧ fig1bDist w v = d := by
  intro d u v h; have := (by decide : ∀ a b : Fin 10, fig1bDist a b ≤ 4) u v
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
    revert u v <;> decide
private lemma fig1bDist_le_walk_length {u v : Fin 10} (p : fig1bGraph.Walk u v) :
    fig1bDist u v ≤ p.length := by induction p with
  | nil => exact Nat.le_of_eq ((by decide : ∀ a : Fin 10, fig1bDist a a = 0) _)
  | @cons x y z h q ih =>
    have h1 := (by decide : ∀ a b c, fig1bDist a c ≤ fig1bDist a b + fig1bDist b c) x y z
    have h2 : fig1bDist x y = 1 :=
      (by decide : ∀ a b, fig1bGraph.Adj a b → fig1bDist a b = 1) x y h
    rw [Walk.length_cons]; omega
private lemma fig1bGraph_dist_eq (u v : Fin 10) : fig1bGraph.dist u v = fig1bDist u v := by
  refine le_antisymm ?_ ((fig1bGraph_connected u v).exists_walk_length_eq_dist.elim fun p hp ↦
    hp ▸ fig1bDist_le_walk_length p)
  suffices h : ∀ (d : ℕ) (x y : Fin 10), fig1bDist x y = d → fig1bGraph.dist x y ≤ d from
    h (fig1bDist u v) u v rfl
  intro d; induction d with
  | zero => intro x y h; obtain rfl : x = y := by revert x y h; decide
            exact dist_self.le
  | succ d ih =>
    intro x y h; obtain ⟨w, hadj, hw⟩ := fig1bDist_step d x y h
    exact (fig1bGraph_connected.dist_triangle (v := w)).trans
      (by rw [dist_eq_one_of_adj hadj]; have := ih w y hw; omega)
private lemma fig1bGraph_edist_eq (u v : Fin 10) :
    fig1bGraph.edist u v = (fig1bDist u v : ℕ∞) :=
  (fig1bGraph_connected u v).coe_dist_eq_edist.symm.trans
    (congrArg Nat.cast (fig1bGraph_dist_eq u v))
private lemma isMetricGenerator_fig1bGraph_pair01 :
    fig1bGraph.IsMetricGenerator ({(0 : Fin 10), 1} : Set (Fin 10)) := by
  rw [fig1bGraph_connected.isMetricGenerator_iff_dist]; intro x y hxy
  by_contra hall; push Not at hall; exact hxy ((by decide : ∀ a b : Fin 10,
      fig1bDist 0 a = fig1bDist 0 b → fig1bDist 1 a = fig1bDist 1 b → a = b) x y
    (by rw [← fig1bGraph_dist_eq 0 x, ← fig1bGraph_dist_eq 0 y]; exact hall 0 (by simp))
    (by rw [← fig1bGraph_dist_eq 1 x, ← fig1bGraph_dist_eq 1 y]; exact hall 1 (by simp)))
private lemma two_le_metricDim_fig1bGraph : 2 ≤ fig1bGraph.metricDim := by
  by_contra hlt; obtain ⟨S, hcard, hS⟩ := fig1bGraph.exists_finset_card_eq_metricDim
  rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1) with ⟨u, hsub⟩
  obtain ⟨x, y, hxy, hwx, hwy⟩ :=
    (by decide : ∀ w : Fin 10, ∃ x y : Fin 10, x ≠ y ∧ fig1bGraph.Adj w x ∧ fig1bGraph.Adj w y) u
  obtain ⟨v, hv, hdiff⟩ := hS hxy; obtain rfl : v = u := Finset.mem_singleton.mp (hsub hv)
  exact hdiff (by rw [edist_eq_one_iff_adj.mpr hwx, edist_eq_one_iff_adj.mpr hwy])
/-- The metric dimension of Figure 1(b) is `2`. -/
theorem metricDim_fig1bGraph : fig1bGraph.metricDim = 2 := le_antisymm
  ((metricDim_le_of_isMetricGenerator (S := ({0, 1} : Finset (Fin 10)))
    (by simpa using isMetricGenerator_fig1bGraph_pair01)).trans_eq (by decide))
  two_le_metricDim_fig1bGraph
/-- **Theorem 4.2(b)**: `∃` finite connected non-planar `G` with `G.metricDim = 2`. -/
theorem exists_not_isTopologicallyPlanar_metricDim_eq_two :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧ G.metricDim = 2 :=
  ⟨_, inferInstance, fig1bGraph, fig1bGraph_connected,
    not_isTopologicallyPlanar_fig1bGraph, metricDim_fig1bGraph⟩
private lemma isConnectedMetricGenerator_fig1bGraph_triple :
    IsConnectedMetricGenerator fig1bGraph ({(0 : Fin 10), 1, 3} : Set (Fin 10)) := by
  have : Nonempty ({(0 : Fin 10), 1, 3} : Set (Fin 10)) := ⟨⟨3, by simp⟩⟩
  refine ⟨fun x y hxy ↦ ?_, ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨v, hv, hd⟩ := isMetricGenerator_fig1bGraph_pair01 hxy
    exact ⟨v, by simp at hv ⊢; tauto, hd⟩
  · let G3 := fig1bGraph.induce ({(0 : Fin 10), 1, 3} : Set (Fin 10))
    have e30 : G3.Adj ⟨3, by simp⟩ ⟨0, by simp⟩ := by change fig1bGraph.Adj 3 0; decide
    have e31 : G3.Adj ⟨3, by simp⟩ ⟨1, by simp⟩ := by change fig1bGraph.Adj 3 1; decide
    have h3 : ∀ z : ({(0 : Fin 10), 1, 3} : Set (Fin 10)), G3.Reachable ⟨3, by simp⟩ z := by
      rintro ⟨z, hz⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Adj.reachable e30
      · exact Adj.reachable e31
      · exact Reachable.refl _
    exact (h3 x).symm.trans (h3 y)
private def fig1bEdgeWitness (u v : Fin 10) : Fin 10 × Fin 10 :=
  match min u.val v.val, max u.val v.val with
  | 0, 3 | 0, 7 | 5, 7 => (1, 2) | 0, 6 => (1, 5) | 1, 3 | 1, 8 => (0, 2)
  | 1, 5 => (3, 8) | 2, 3 => (0, 1) | 2, 5 => (3, 4) | 4, 6 => (5, 8) | 4, 9 => (2, 6)
  | _, _ => (3, 5)
/-- The connected metric dimension of Figure 1(b) is `3`. -/
theorem connectedMetricDim_fig1bGraph : connectedMetricDim fig1bGraph = 3 := by
  refine le_antisymm ((connectedMetricDim_le_of_isConnectedMetricGenerator
    (S := ({0, 1, 3} : Finset (Fin 10)))
    (by simpa using isConnectedMetricGenerator_fig1bGraph_triple)).trans_eq (by decide)) ?_
  by_contra hlt; have hge2 : 2 ≤ connectedMetricDim fig1bGraph :=
    metricDim_fig1bGraph ▸ metricDim_le_connectedMetricDim fig1bGraph_connected
  obtain ⟨u, v, huv, hgen, hconn⟩ := exists_pair_of_sInf_finset_eq_two
    (by rw [← connectedMetricDim_def]; omega : sInf {m : ℕ | ∃ S : Finset (Fin 10),
      S.card = m ∧ IsConnectedMetricGenerator fig1bGraph (S : Set (Fin 10))} = 2)
  obtain ⟨hxy, hax, hbx⟩ := (by decide : ∀ a b : Fin 10, fig1bGraph.Adj a b →
    (fig1bEdgeWitness a b).1 ≠ (fig1bEdgeWitness a b).2 ∧
    fig1bDist a (fig1bEdgeWitness a b).1 = fig1bDist a (fig1bEdgeWitness a b).2 ∧
    fig1bDist b (fig1bEdgeWitness a b).1 = fig1bDist b (fig1bEdgeWitness a b).2)
    u v (adj_of_connected_pair huv hconn)
  obtain ⟨w, hw, hdiff⟩ := hgen hxy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl <;>
    exact hdiff (by rw [fig1bGraph_edist_eq, fig1bGraph_edist_eq]; exact congrArg Nat.cast ‹_›)
/-- **Theorem 4.4(a), second part**: Figure 1(b) satisfies `dim = 2 < connectedMetricDim`. -/
theorem exists_not_isTopologicallyPlanar_metricDim_two_lt_connectedMetricDim :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧ G.metricDim = 2 ∧ 2 < connectedMetricDim G :=
  ⟨_, inferInstance, fig1bGraph, fig1bGraph_connected, not_isTopologicallyPlanar_fig1bGraph,
    metricDim_fig1bGraph, by rw [connectedMetricDim_fig1bGraph]; decide⟩
/-- For every `k ≥ 2`, the distance-`k` dimension of Figure 1(b) is `2`. -/
theorem distKDim_fig1bGraph {k : ℕ} (hk : 2 ≤ k) : fig1bGraph.distKDim k = 2 := by
  refine le_antisymm ?_ (metricDim_fig1bGraph ▸ fig1bGraph.metricDim_le_distKDim k)
  have hbound : ∀ z : Fin 10, fig1bDist 0 z ≤ 3 ∧ fig1bDist 1 z ≤ 3 := by decide
  refine (distKDim_le_of_isDistKResolvingSet (S := ({0, 1} : Finset (Fin 10))) ?_).trans_eq
    (by decide)
  rw [Finset.coe_pair, fig1bGraph_connected.isDistKResolvingSet_iff_dist]; intro x y hxy
  obtain ⟨v, hv, hd⟩ := (fig1bGraph_connected.isMetricGenerator_iff_dist _).mp
    isMetricGenerator_fig1bGraph_pair01 hxy
  have hv_le : ∀ z : Fin 10, fig1bGraph.dist v z ≤ k + 1 := fun z ↦ by
    rw [fig1bGraph_dist_eq]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> [have := (hbound z).1; have := (hbound z).2] <;> omega
  exact ⟨v, hv, by rwa [min_eq_left (hv_le x), min_eq_left (hv_le y)]⟩
/-- **Theorem 4.5(a)**: `∃` finite connected non-planar `G` with `G.distKDim k = 2` (`k ≥ 2`). -/
theorem exists_not_isTopologicallyPlanar_distKDim_eq_two {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧ G.distKDim k = 2 :=
  ⟨_, inferInstance, fig1bGraph, fig1bGraph_connected,
    not_isTopologicallyPlanar_fig1bGraph, distKDim_fig1bGraph hk⟩
/-! ### 2. Subdivided Cliques and Theorems 4.3(b), 4.4(b), and 4.5(b) -/
/-- The graph obtained from $K_{\beta+2}$ by subdividing `s(0, 1)` once (`Sum.inr ()` is the
degree-$2$ subdivision vertex adjacent to `Sum.inl 0` and `Sum.inl 1`). -/
def subdividedClique (β : ℕ) : SimpleGraph (Fin (β + 2) ⊕ Unit) :=
  (completeGraph (Fin (β + 2))).subdivideEdge s(0, 1)
/-- Definitional expansion of `subdividedClique`. -/
theorem subdividedClique_def (β : ℕ) :
    subdividedClique β = (completeGraph (Fin (β + 2))).subdivideEdge s(0, 1) := rfl
private lemma fin_zero_ne_one (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
private lemma fin_ne_zero_one_of_two_le {n : ℕ} {i : Fin (n + 2)} (hi : 2 ≤ i.val) :
    i ≠ 0 ∧ i ≠ 1 := ⟨by rintro rfl; simp at hi, by rintro rfl; simp at hi⟩
private lemma subdividedClique_adj_inl_inl {β : ℕ} {i j : Fin (β + 2)} :
    (subdividedClique β).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ s(i, j) ≠ s(0, 1) :=
  subdivideEdge_adj_inl_inl (completeGraph (Fin (β + 2))) s(0, 1) i j
private lemma subdividedClique_adj_inl_inr {β : ℕ} {i : Fin (β + 2)} :
    (subdividedClique β).Adj (Sum.inl i) (Sum.inr ()) ↔ i = 0 ∨ i = 1 :=
  (subdivideEdge_adj_inl_inr (completeGraph (Fin (β + 2))) s(0, 1) i ()).trans Sym2.mem_iff
private lemma subdividedClique_adj_inr_inl {β : ℕ} {i : Fin (β + 2)} :
    (subdividedClique β).Adj (Sum.inr ()) (Sum.inl i) ↔ i = 0 ∨ i = 1 :=
  (subdivideEdge_adj_inr_inl (completeGraph (Fin (β + 2))) s(0, 1) () i).trans Sym2.mem_iff
private lemma subdividedClique_adj_inl_of_ne_zero_one {β : ℕ} {i j : Fin (β + 2)}
    (hij : i ≠ j) (hi0 : i ≠ 0) (hi1 : i ≠ 1) : (subdividedClique β).Adj (Sum.inl i) (Sum.inl j) :=
  subdividedClique_adj_inl_inl.mpr ⟨hij, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by assumption)⟩
private lemma subdividedClique_edist_le_two {β : ℕ} (x y : Fin (β + 2) ⊕ Unit) :
    (subdividedClique β).edist x y ≤ 2 := by
  have hadj0 := subdividedClique_adj_inl_inr (β := β) (i := 0).mpr (.inl rfl)
  have hadj1 := subdividedClique_adj_inl_inr (β := β) (i := 1).mpr (.inr rfl)
  have h1 : ∀ {a b : Fin (β + 2) ⊕ Unit}, (subdividedClique β).Adj a b →
      (subdividedClique β).edist a b ≤ 2 :=
    fun h ↦ (edist_eq_one_iff_adj.mpr h).le.trans (by decide)
  have hinr : ∀ j : Fin (β + 2), (subdividedClique β).edist (Sum.inr ()) (Sum.inl j) ≤ 2 := by
    intro j; rcases eq_or_ne j 0 with rfl | hj0; · exact h1 hadj0.symm
    rcases eq_or_ne j 1 with rfl | hj1; · exact h1 hadj1.symm
    exact Walk.edist_le (Walk.cons hadj0.symm
      (Walk.cons (subdividedClique_adj_inl_of_ne_zero_one hj0 hj0 hj1).symm Walk.nil))
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · rcases eq_or_ne i j with rfl | hij; · simp
    by_cases hs : s(i, j) = s(0, 1)
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
        | exact Walk.edist_le (Walk.cons hadj0 (Walk.cons hadj1.symm Walk.nil))
        | exact Walk.edist_le (Walk.cons hadj1 (Walk.cons hadj0.symm Walk.nil))
    · exact h1 (subdividedClique_adj_inl_inl.mpr ⟨hij, hs⟩)
  · rw [(subdividedClique β).edist_comm]; exact hinr i
  · exact hinr j
  · simp
private lemma subdividedClique_edist_eq_two {β : ℕ} {x y : Fin (β + 2) ⊕ Unit}
    (hne : x ≠ y) (hna : ¬ (subdividedClique β).Adj y x) : (subdividedClique β).edist x y = 2 :=
  le_antisymm (subdividedClique_edist_le_two x y) (two_le_edist_of_not_adj hne hna)
/-- For every `β`, `subdividedClique β` is connected. -/
theorem subdividedClique_connected (β : ℕ) : (subdividedClique β).Connected := ⟨fun x y ↦
  edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (by decide) (subdividedClique_edist_le_two x y))⟩
private lemma not_isWagnerPlanar_subdividedClique {β : ℕ} (hβ : 3 ≤ β) :
    ¬ (subdividedClique β).IsWagnerPlanar := fun hw ↦ hw.not_isMinor_completeGraph_fin5 <|
  (IsMinor.of_injective_of_adj (Fin.castLE_injective (by omega))
    fun _ _ h ↦ (Fin.castLE_injective (by omega)).ne h).trans
    (by simp [fin_zero_ne_one β] :
      (completeGraph (Fin (β + 2))).Adj 0 1).isTopologicalMinor_subdivideEdge.isMinor
/-- For every `β ≥ 3`, `subdividedClique β` contains $K_5$ as a minor and is not topologically
planar. -/
theorem not_isTopologicallyPlanar_subdividedClique {β : ℕ} (hβ : 3 ≤ β) :
    ¬ (subdividedClique β).IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar (subdividedClique β)).not.mpr
    (not_isWagnerPlanar_subdividedClique hβ)
private lemma card_univ_filter_avoid_two {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (p : Fin n → Prop) [DecidablePred p] (hp : ∀ i, ¬ p i ↔ i = a ∨ i = b) :
    (Finset.univ.filter p).card = n - 2 := by
  have hcompl : Finset.univ.filter (fun i ↦ ¬ p i) = {a, b} := by ext i; simp [hp]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := p)
  rw [hcompl, Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at hsum; omega
private lemma beta_le_metricDim_subdividedClique {β : ℕ} (hβ : 3 ≤ β) :
    β ≤ (subdividedClique β).metricDim := by
  by_contra hlt; obtain ⟨S, hcard, hS⟩ := (subdividedClique β).exists_finset_card_eq_metricDim
  let T : Finset (Fin (β + 2) ⊕ Unit) :=
    (Finset.univ.filter (fun i : Fin (β + 2) ↦ 2 ≤ i.val)).image Sum.inl
  have hTcard : T.card = β := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      card_univ_filter_avoid_two (fin_zero_ne_one β)
        (fun i : Fin (β + 2) ↦ 2 ≤ i.val) (fun i ↦ by
          have h1 : ((1 : Fin (β + 2)) : ℕ) = 1 := Nat.mod_eq_of_lt (by omega : 1 < β + 2)
          simp only [not_le, Fin.ext_iff, Fin.val_zero, h1]; omega)]; omega
  obtain ⟨x₀, hx₀⟩ : (T \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨hx₀T, hx₀S⟩ := Finset.mem_sdiff.mp hx₀
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp hx₀T; subst hi₀_eq
  have hi₀_ne := fin_ne_zero_one_of_two_le (Finset.mem_filter.mp hi₀).2
  have hT_sub : T \ {Sum.inl i₀} ⊆ S := by
    intro x hx
    obtain ⟨hxT, hx_ne⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_image.mp hxT with ⟨i, hi, rfl⟩; by_contra hxS
    obtain ⟨v, hv, hdist⟩ := hS (Sum.inl_injective.ne fun h ↦
      hx_ne (Finset.mem_singleton.mpr (congrArg Sum.inl h)))
    have hvi : v ≠ Sum.inl i := fun h ↦ hxS (h ▸ hv)
    have hvi₀ : v ≠ Sum.inl i₀ := fun h ↦ hx₀S (h ▸ hv)
    have hi_ne := fin_ne_zero_one_of_two_le (Finset.mem_filter.mp hi).2
    have hadj_eq : (subdividedClique β).Adj v (Sum.inl i) ↔
        (subdividedClique β).Adj v (Sum.inl i₀) := by
      rcases v with r | ⟨⟩
      · exact ⟨fun _ ↦ (subdividedClique_adj_inl_of_ne_zero_one
            (fun h ↦ hvi₀ (congrArg Sum.inl h.symm)) hi₀_ne.1 hi₀_ne.2).symm,
          fun _ ↦ (subdividedClique_adj_inl_of_ne_zero_one
            (fun h ↦ hvi (congrArg Sum.inl h.symm)) hi_ne.1 hi_ne.2).symm⟩
      · rw [subdividedClique_adj_inr_inl, subdividedClique_adj_inr_inl]
        exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 hi_ne.1) (fun h1 ↦ absurd h1 hi_ne.2),
          fun h ↦ h.elim (fun h0 ↦ absurd h0 hi₀_ne.1) (fun h1 ↦ absurd h1 hi₀_ne.2)⟩
    apply hdist; by_cases hadj : (subdividedClique β).Adj v (Sum.inl i)
    · rw [edist_eq_one_iff_adj.mpr hadj, edist_eq_one_iff_adj.mpr (hadj_eq.mp hadj)]
    · rw [subdividedClique_edist_eq_two hvi fun h ↦ hadj h.symm,
        subdividedClique_edist_eq_two hvi₀ fun h ↦ hadj (hadj_eq.mpr h.symm)]
  have hS_eq : S = T \ {Sum.inl i₀} := (Finset.eq_of_subset_of_card_le hT_sub <| by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx₀T),
      hTcard, Finset.card_singleton]; omega).symm
  obtain ⟨v, hv, hdist01⟩ := hS (Sum.inl_injective.ne (fin_zero_ne_one β))
  rw [hS_eq] at hv; obtain ⟨hvT, _⟩ := Finset.mem_sdiff.mp hv
  rcases Finset.mem_image.mp hvT with ⟨r, hr, rfl⟩
  have hr_ne := fin_ne_zero_one_of_two_le (Finset.mem_filter.mp hr).2; exact hdist01 (by rw [
    edist_eq_one_iff_adj.mpr (subdividedClique_adj_inl_of_ne_zero_one hr_ne.1 hr_ne.1 hr_ne.2),
    edist_eq_one_iff_adj.mpr (subdividedClique_adj_inl_of_ne_zero_one hr_ne.2 hr_ne.1 hr_ne.2)])
private lemma exists_connectedMetricGenerator_subdividedClique {β : ℕ} (hβ : 3 ≤ β) :
    ∃ S : Finset (Fin (β + 2) ⊕ Unit), S.card = β ∧
      IsConnectedMetricGenerator (subdividedClique β) (S : Set (Fin (β + 2) ⊕ Unit)) := by
  let S : Finset (Fin (β + 2) ⊕ Unit) :=
    (Finset.univ.filter (fun i : Fin (β + 2) ↦ i.val = 0 ∨ (2 ≤ i.val ∧ i.val ≤ β))).image Sum.inl
  let i1 : Fin (β + 2) := ⟨1, by omega⟩; let i2 : Fin (β + 2) := ⟨2, by omega⟩
  let ilast : Fin (β + 2) := ⟨β + 1, by omega⟩
  have hi1 : i1.val = 1 := rfl; have hi2 : i2.val = 2 := rfl; have hilast : ilast.val = β + 1 := rfl
  have hScard : S.card = β := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      card_univ_filter_avoid_two (Fin.ne_of_val_ne (by omega) : i1 ≠ ilast)
        (fun i : Fin (β + 2) ↦ i.val = 0 ∨ (2 ≤ i.val ∧ i.val ≤ β))
        (fun i ↦ by
          have := i.isLt
          simp only [not_or, not_and_or, not_le, Fin.ext_iff, hi1, hilast]
          omega)]; omega
  have hi2_ne := fin_ne_zero_one_of_two_le (n := β) (i := i2) (by omega)
  have hlast_ne := fin_ne_zero_one_of_two_le (n := β) (i := ilast) (by omega)
  have hmem_S : ∀ i : Fin (β + 2), i.val = 0 ∨ (2 ≤ i.val ∧ i.val ≤ β) →
      Sum.inl i ∈ (S : Set (Fin (β + 2) ⊕ Unit)) := fun i h ↦
    Finset.mem_coe.mpr <| Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have hi2_mem := hmem_S i2 (Or.inr ⟨by omega, by omega⟩); have hi0_mem := hmem_S 0 (Or.inl rfl)
  have : Nonempty (S : Set (Fin (β + 2) ⊕ Unit)) := ⟨⟨Sum.inl i2, hi2_mem⟩⟩
  refine ⟨S, hScard, fun x y hxy ↦ ?_, ⟨fun x y ↦ ?_⟩⟩
  · by_cases hxS : x ∈ (S : Set (Fin (β + 2) ⊕ Unit))
    · exact ⟨x, hxS, fun h ↦ hxy ((SimpleGraph.edist_eq_zero_iff (G := subdividedClique β)).mp
        (h.symm.trans SimpleGraph.edist_self))⟩
    by_cases hyS : y ∈ (S : Set (Fin (β + 2) ⊕ Unit))
    · exact ⟨y, hyS, fun h ↦ hxy ((SimpleGraph.edist_eq_zero_iff (G := subdividedClique β)).mp
        (h.trans SimpleGraph.edist_self)).symm⟩
    have hcases : ∀ z : Fin (β + 2) ⊕ Unit, z ∉ (S : Set (Fin (β + 2) ⊕ Unit)) →
        z = Sum.inl i1 ∨ z = Sum.inl ilast ∨ z = Sum.inr () := by
      rintro (i | ⟨⟩) hz
      · have hnot : ¬ (i.val = 0 ∨ (2 ≤ i.val ∧ i.val ≤ β)) := fun h ↦ hz (hmem_S i h)
        have hlt : i.val ≤ β + 1 := Nat.lt_succ_iff.mp i.isLt
        rcases (by omega : i.val = 1 ∨ i.val = β + 1) with h1 | hl
        · exact Or.inl (congrArg Sum.inl (Fin.ext (h1.trans hi1.symm)))
        · exact Or.inr (Or.inl (congrArg Sum.inl (Fin.ext (hl.trans hilast.symm))))
      · exact Or.inr (Or.inr rfl)
    have hi1_eq : i1 = 1 := Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < β + 2)).symm
    have hd0_1 : (subdividedClique β).edist (Sum.inl (0 : Fin (β + 2))) (Sum.inl i1) = 2 :=
      subdividedClique_edist_eq_two
        (Sum.inl_injective.ne (Fin.ne_of_val_ne (by simp [hi1])))
        fun h ↦ (subdividedClique_adj_inl_inl.mp h).2 (hi1_eq ▸ Sym2.eq_swap)
    have hd0_last : (subdividedClique β).edist (Sum.inl (0 : Fin (β + 2))) (Sum.inl ilast) = 1 :=
      edist_eq_one_iff_adj.mpr
        (subdividedClique_adj_inl_of_ne_zero_one hlast_ne.1 hlast_ne.1 hlast_ne.2).symm
    have hd0_inr : (subdividedClique β).edist (Sum.inl (0 : Fin (β + 2))) (Sum.inr ()) = 1 :=
      (edist_eq_one_iff_adj (G := subdividedClique β)).mpr
        (subdividedClique_adj_inl_inr.mpr (.inl rfl))
    have hdi2_last : (subdividedClique β).edist (Sum.inl i2) (Sum.inl ilast) = 1 :=
      edist_eq_one_iff_adj.mpr (subdividedClique_adj_inl_of_ne_zero_one
        (Fin.ne_of_val_ne (by simp [hi2, hilast]; omega)) hi2_ne.1 hi2_ne.2)
    have hdi2_inr : (subdividedClique β).edist (Sum.inl i2) (Sum.inr ()) = 2 :=
      subdividedClique_edist_eq_two Sum.inl_ne_inr fun h ↦ by
        rcases subdividedClique_adj_inr_inl.mp h with h0 | h1
        · exact hi2_ne.1 h0
        · exact hi2_ne.2 h1
    rcases hcases x hxS with rfl | rfl | rfl <;> rcases hcases y hyS with rfl | rfl | rfl <;> first
      | exact absurd rfl hxy
      | exact ⟨Sum.inl 0, hi0_mem, fun h ↦ by simp only [hd0_1, hd0_last, hd0_inr] at h; simp at h⟩
      | exact ⟨Sum.inl i2, hi2_mem, fun h ↦ by rw [hdi2_last, hdi2_inr] at h; cases h⟩
  · have hstar : ∀ z : (S : Set (Fin (β + 2) ⊕ Unit)),
        ((subdividedClique β).induce (S : Set (Fin (β + 2) ⊕ Unit))).Reachable
          ⟨Sum.inl i2, hi2_mem⟩ z := by
      rintro ⟨z, hz⟩
      obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); subst hj_eq
      rcases eq_or_ne j i2 with rfl | hji2; · exact Reachable.refl _
      exact Adj.reachable (subdividedClique_adj_inl_of_ne_zero_one hji2.symm hi2_ne.1 hi2_ne.2)
    exact (hstar x).symm.trans (hstar y)
/-- For every `β ≥ 3`, the metric dimension of `subdividedClique β` is `β`. -/
theorem metricDim_subdividedClique {β : ℕ} (hβ : 3 ≤ β) : (subdividedClique β).metricDim = β :=
  have ⟨_, hcard, hS⟩ := exists_connectedMetricGenerator_subdividedClique hβ
  le_antisymm ((metricDim_le_of_isMetricGenerator hS.1).trans_eq hcard)
    (beta_le_metricDim_subdividedClique hβ)
/-- For every `β ≥ 3`, the connected metric dimension of `subdividedClique β` is `β`. -/
theorem connectedMetricDim_subdividedClique {β : ℕ} (hβ : 3 ≤ β) :
    connectedMetricDim (subdividedClique β) = β :=
  have ⟨_, hcard, hS⟩ := exists_connectedMetricGenerator_subdividedClique hβ
  le_antisymm ((connectedMetricDim_le_of_isConnectedMetricGenerator hS).trans_eq hcard)
    ((metricDim_subdividedClique hβ).symm.trans_le
      (metricDim_le_connectedMetricDim (subdividedClique_connected β)))
/-- For every `β ≥ 3` and `k ≥ 1`, the distance-`k` dimension of `subdividedClique β` is `β`. -/
theorem distKDim_subdividedClique {β k : ℕ} (hβ : 3 ≤ β) (hk : 1 ≤ k) :
    (subdividedClique β).distKDim k = β :=
  ((subdividedClique β).distKDim_eq_metricDim_of_ediam_le (ediam_le_iff.mpr fun x y ↦
    (subdividedClique_edist_le_two x y).trans (Nat.cast_le.mpr (by omega : 2 ≤ k + 1)))).trans
    (metricDim_subdividedClique hβ)
/-- **Theorem 4.3(b)**: `∃` finite connected non-planar `G` with `G.distKDim 1 = β` (`β ≥ 3`). -/
theorem exists_not_isTopologicallyPlanar_distKDim_one_eq {β : ℕ} (hβ : 3 ≤ β) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧ G.distKDim 1 = β :=
  ⟨_, inferInstance, _, subdividedClique_connected β,
    not_isTopologicallyPlanar_subdividedClique hβ, distKDim_subdividedClique hβ le_rfl⟩
/-- **Theorem 4.4(b)**: `∃` finite connected non-planar `G` with `connectedMetricDim G = β`. -/
theorem exists_not_isTopologicallyPlanar_connectedMetricDim_eq {β : ℕ} (hβ : 3 ≤ β) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧ connectedMetricDim G = β :=
  ⟨_, inferInstance, _, subdividedClique_connected β,
    not_isTopologicallyPlanar_subdividedClique hβ, connectedMetricDim_subdividedClique hβ⟩
/-- **Theorem 4.5(b)**: `∃` finite connected non-planar `G` with `G.distKDim k = β` (`k ≥ 1`). -/
theorem exists_not_isTopologicallyPlanar_distKDim_eq {k β : ℕ} (hk : 1 ≤ k) (hβ : 3 ≤ β) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧ G.distKDim k = β :=
  ⟨_, inferInstance, _, subdividedClique_connected β,
    not_isTopologicallyPlanar_subdividedClique hβ, distKDim_subdividedClique hβ hk⟩
end Papers.arxiv_2106_08303
