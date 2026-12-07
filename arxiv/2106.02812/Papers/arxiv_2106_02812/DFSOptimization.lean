module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritajit Majumdar, Dhiraj Madan, Debasmita
   Bhoumik, Dhinakaran Vinayagamurthy, Shesha S. Raghunathan, Susmita Sur-Kolay, "Optimizing Ansatz
   Design in QAOA for Max-cut", arXiv:2106.02812v4, https://arxiv.org/abs/2106.02812v4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DFSTree
public import Papers.arxiv_2106_02812.EdgeColoring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-First Search Ansatz Optimization (Theorem 3) and Optimality Analysis (Theorem 4)

Formalizes Section 5 (Algorithm 2, Theorem 3 `thm:dfs`, Theorem 4 `thm:optimal`, and the `C₄`
example of Figures 3–4) of Majumdar, Madan, Bhoumik, Vinayagamurthy, Raghunathan, and Sur-Kolay,
*Optimizing Ansatz Design in QAOA for Max-cut* (`arXiv:2106.02812`):

- **Algorithm 2 (`alg:dfs`) and Theorem 3 (`thm:dfs`)**: directly building on
  `PaperLib.Combinatorics.SimpleGraph.DFSTree` (`SimpleGraph.DFSTrace`, `SimpleGraph.IsDFSTreeAt`),
  every connected graph on `n` vertices admits a DFS tree whose `n - 1` discovery edges all satisfy
  Corollary 1.1 (`IsCorCondValid`), yielding a full `p = 1` QAOA schedule preserving the exact
  ansatz state (fidelity `1`) while reducing `n - 1` CNOT gates (`2m - (n - 1)` total CNOTs).
- **Theorem 4 (`thm:optimal`) — Sharp characterization and global counterexamples**:
  1. Under Corollary 1.1 (`IsCorCondValid`), the optimized edges form an acyclic subgraph (forest)
     and at most `n - 1` edges can be optimized (`theorem_optimal_corCond_acyclic`,
     `theorem_optimal_corCond_le`).
  2. Corollary 1.1 is **necessary and sufficient** for prefix-by-prefix (step-by-step) preservation
     of the partial QAOA state for all `γ ∈ ℝ` (`isCorCondValid_of_prefix_invariant`,
     `theorem_optimal_prefix_invariant`), so any step-by-step optimization method optimizes at most
     `n - 1` edges.
  3. **Disproof of the unrestricted global fidelity-`1` bound** (`main.tex:108`, `main.tex:393`):
     for the complete graph `K₃` (`n = 3`), deleting the first CNOT gate on all `3 > 2 = n - 1`
     edges in order `(1,2), (0,2), (0,1)` yields exact equality (fidelity `1`) with the `p = 1`
     Max-Cut QAOA ansatz for all `γ, β ∈ ℝ` under both phase-gate and standard `R_z` conventions
     (`theorem_optimal_global_counterexample_K3`, `theorem_optimal_global_counterexample_K3_rz`),
     and extending by a path produces a connected counterexample optimizing `n > n - 1` edges for
     every `n ≥ 3` (`theorem_optimal_global_counterexample_forall_ge_three`).
- **`C₄` comparison (`main.tex:423`, Figs. 3–4)**: edge coloring optimizes `2` edges with chromatic
  index `2`, while DFS optimizes `3` edges with `4` sequential layers.
-/

public section

namespace Papers.arxiv_2106_02812

open Cslib.Quantum Matrix Finset Complex
open scoped BigOperators

/-! ### Algorithm 2 (`alg:dfs`) and Theorem 3 (`thm:dfs`) -/

section DFSAlgorithmAndThm3

variable {n : ℕ}

/-- Operational induction along `SimpleGraph.DFSTrace`: every DFS execution trace yields an ordered
list of discovery edges `(u, v)` whose endpoints are all optimized (`opt = true`), satisfy
Corollary 1.1 (`IsCorCondValid`), cover `D.edgeSet` without duplicates, lie inside `visited`, and
have exact length `visited.ncard - 1`. -/
theorem exists_dfs_discovery_edges_of_dfsTrace {G : SimpleGraph (Fin n)} {r : Fin n}
    {visited : Set (Fin n)} {stack : List (Fin n)} {D : SimpleGraph (Fin n)}
    (ht : SimpleGraph.DFSTrace G r visited stack D) :
    (∀ w ∈ stack, w ∈ visited) ∧
    ∃ treeSteps : List (EdgeStep n),
      (∀ s ∈ treeSteps, s.opt = true) ∧
      IsCorCondValid treeSteps ∧
      (treeSteps.map EdgeStep.sym2).Nodup ∧
      (∀ e : Sym2 (Fin n), e ∈ D.edgeSet ↔ e ∈ treeSteps.map EdgeStep.sym2) ∧
      (∀ v ∈ scheduleVertices treeSteps, v ∈ visited) ∧
      treeSteps.length + 1 = visited.ncard := by
  induction ht with
  | init =>
    refine ⟨by simp, [], by simp, isCorCondValid_nil, by simp, ?_, ?_, by simp⟩
    · intro e; simp
    · intro v hv; rw [mem_scheduleVertices_iff] at hv; simp at hv
  | @discover visited u rest D v _ huv hnv ih =>
    obtain ⟨hstack, treeSteps, hopt, hval, hnodup, hedge, hverts, hlen⟩ := ih
    have hu_vis : u ∈ visited := hstack u (List.mem_cons_self ..)
    let step : EdgeStep n := ⟨u, v, huv.ne, true⟩
    have hv_fresh : v ∉ scheduleVertices treeSteps := fun hv ↦ hnv (hverts v hv)
    have hsym_notMem : step.sym2 ∉ treeSteps.map EdgeStep.sym2 := by
      intro hm
      obtain ⟨t, ht_mem, hteq⟩ := List.mem_map.mp hm
      have hv_in : v ∈ s(t.ctrl, t.targ) := by
        have h1 : v ∈ step.sym2 := step.targ_mem_sym2
        rw [← hteq, EdgeStep.sym2_eq] at h1
        exact h1
      rw [Sym2.mem_iff] at hv_in
      exact hv_fresh ((mem_scheduleVertices_iff treeSteps v).mpr ⟨t, ht_mem, hv_in⟩)
    refine ⟨?_, treeSteps ++ [step], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with hwv | hwu | hw
      · rw [hwv]; exact Set.mem_insert v visited
      · rw [hwu]; exact Set.mem_insert_of_mem v hu_vis
      · exact Set.mem_insert_of_mem v (hstack w (List.mem_cons_of_mem u hw))
    · intro s hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact hopt s hs
      · rfl
    · exact isCorCondValid_append_singleton.mpr ⟨hval, fun _ ↦ hv_fresh⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton _, ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton.mp hb] at heq
      exact hsym_notMem (heq ▸ ha)
    · intro e
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, ← hedge e]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
          EdgeStep.sym2_eq, step, Sym2.eq_iff]
        constructor
        · rintro (hD | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
          · exact Or.inl hD
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rintro (hD | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl hD
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.ne.symm⟩
    · intro w hw
      rw [mem_scheduleVertices_iff] at hw
      obtain ⟨t, ht_mem, hwt⟩ := hw
      simp only [List.mem_append, List.mem_singleton] at ht_mem
      rcases ht_mem with ht_mem | rfl
      · exact Set.mem_insert_of_mem v
          (hverts w ((mem_scheduleVertices_iff treeSteps w).mpr ⟨t, ht_mem, hwt⟩))
      · rcases hwt with hwu | hwv
        · rw [hwu]; exact Set.mem_insert_of_mem v hu_vis
        · rw [hwv]; exact Set.mem_insert v visited
    · rw [List.length_append, List.length_singleton,
        Set.ncard_insert_of_notMem hnv (Set.toFinite _)]
      omega
  | @backtrack visited u rest D _ _ ih =>
    obtain ⟨hstack, rest_res⟩ := ih
    exact ⟨fun w hw ↦ hstack w (List.mem_cons_of_mem u hw), rest_res⟩

/-- **Theorem 3 (`thm:dfs`, `main.tex:356–369`)**: Every DFS spanning tree `D` of `G` rooted at `r`
admits a discovery ordering of its `n - 1` edges in which every tree edge is optimized according
to Corollary 1.1 (`IsCorCondValid`). -/
theorem theorem_dfs_tree_edges_optimizable {G D : SimpleGraph (Fin n)} {r : Fin n}
    (hD : G.IsDFSTreeAt D r) :
    ∃ treeSteps : List (EdgeStep n),
      (∀ s ∈ treeSteps, s.opt = true) ∧
      IsCorCondValid treeSteps ∧
      (treeSteps.map EdgeStep.sym2).Nodup ∧
      (∀ e : Sym2 (Fin n), e ∈ D.edgeSet ↔ e ∈ treeSteps.map EdgeStep.sym2) ∧
      treeSteps.length = n - 1 := by
  obtain ⟨_, treeSteps, hopt, hval, hnodup, hedge, _, hlen⟩ :=
    exists_dfs_discovery_edges_of_dfsTrace hD.dfsTrace
  have huniv : (Set.univ : Set (Fin n)).ncard = n := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [huniv] at hlen
  exact ⟨treeSteps, hopt, hval, hnodup, hedge, by omega⟩

/-- **Algorithm 2 + Theorem 3 (`alg:dfs`, `thm:dfs`, full QAOA circuit)**:
Every connected simple graph `G` on `n` vertices (with starting vertex `r`) admits a full QAOA
edge schedule whose first `n - 1` steps are the optimized edges of a DFS spanning tree
(`G.IsDFSTreeAt D r`), followed by the remaining `m - (n - 1)` unoptimized edges. The resulting
circuit satisfies Corollary 1.1, reduces the CNOT count from `2m` to `2m - (n - 1)`, and produces
the exact `p = 1` QAOA ansatz state with fidelity `1` for all `γ, β ∈ ℝ`. -/
theorem theorem_dfs_optimization (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (r : Fin n) :
    ∃ (D : SimpleGraph (Fin n)) (sched : List (EdgeStep n)),
      G.IsDFSTreeAt D r ∧
      CoversGraph G sched ∧
      IsCorCondValid sched ∧
      optimizedCount sched = n - 1 ∧
      (∀ gate : Gate 1,
        circuitTwoQubitCount (scheduleCircuit gate sched) = 2 * G.edgeFinset.card - (n - 1)) ∧
      (∀ γ β : ℝ,
        (mixerCircuit n β).eval
            ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n)) =
          qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β) ∧
        stateFidelity (qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β))
          ((mixerCircuit n β).eval
            ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n))) = 1) := by
  classical
  obtain ⟨D, hD⟩ := hconn.exists_isDFSTreeAt r
  obtain ⟨treeSteps, hopt, hval_tree, hnodup_tree, hedge_tree, hlen_tree⟩ :=
    theorem_dfs_tree_edges_optimizable hD
  let nonTree : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∉ D.edgeSet
  let rest : List (EdgeStep n) := nonTree.toList.map fun e ↦ orientEdge e false
  let sched : List (EdgeStep n) := treeSteps ++ rest
  have hcov : CoversGraph G sched := by
    rw [coversGraph_iff]
    have hmap_rest : rest.map EdgeStep.sym2 = nonTree.toList.map Subtype.val := by
      simp [rest, List.map_map, Function.comp_def]
    refine ⟨?_, ?_⟩
    · rw [List.map_append, hmap_rest, List.nodup_append]
      refine ⟨hnodup_tree, nonTree.nodup_toList.map Subtype.val_injective, ?_⟩
      intro a ha b hb heq
      subst heq
      obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hb
      have hnt := (Finset.mem_filter.mp (Finset.mem_toList.mp he_mem)).2
      exact hnt ((hedge_tree e.1).mpr ha)
    · intro e
      rw [List.map_append, hmap_rest, List.mem_append, ← hedge_tree e]
      constructor
      · intro heG
        by_cases heD : e ∈ D.edgeSet
        · exact Or.inl heD
        · right
          refine List.mem_map.mpr ⟨⟨e, heG⟩, ?_, rfl⟩
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩)
      · rintro (heD | heR)
        · exact SimpleGraph.edgeSet_mono hD.le heD
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp heR
          exact a.2
  have hval : IsCorCondValid sched := by
    refine isCorCondValid_append_unoptimized hval_tree fun s hs ↦ ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
    exact orientEdge_opt e false
  have hopt_cnt : optimizedCount sched = n - 1 := by
    rw [optimizedCount_append, optimizedCount_eq_length_of_forall_true hopt,
      optimizedCount_eq_zero_of_forall_false (fun s hs ↦ by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs; exact orientEdge_opt e false),
      add_zero, hlen_tree]
  have hlen : sched.length = G.edgeFinset.card := by
    obtain ⟨hnodup_s, hiff_s⟩ := (coversGraph_iff G sched).mp hcov
    have hfinset : G.edgeFinset = (sched.map EdgeStep.sym2).toFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset, hiff_s e]
    rw [hfinset, List.toFinset_card_of_nodup hnodup_s, List.length_map]
  refine ⟨D, sched, hD, hcov, hval, hopt_cnt, ?_,
    fun γ β ↦ corollary_cond_qaoa_p1_fidelity_one G γ β hcov hval⟩
  intro gate
  rw [circuitTwoQubitCount_scheduleCircuit_eq, hlen, hopt_cnt]

end DFSAlgorithmAndThm3

/-! ### Theorem 4 (`thm:optimal`): Corollary 1.1 & Prefix-Invariance Optimality -/

section Theorem4Optimality

variable {n : ℕ}

/-- The simple graph formed by the optimized (`opt = true`) edges of a schedule. -/
def optimizedSubgraph (sched : List (EdgeStep n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ s ∈ sched, s.opt = true ∧ s.sym2 = e}

private theorem fst_mem_edges_zero {V : Type*} {G : SimpleGraph V} {u v : V} (q : G.Walk u v)
    (h : 0 < q.edges.length) : u ∈ q.edges[0] := by
  cases q with
  | nil => simp at h
  | cons _ _ => simp [SimpleGraph.Walk.edges_cons]

private theorem fst_mem_edges_last {V : Type*} {G : SimpleGraph V} {u : V} (q : G.Walk u u)
    (h : 0 < q.edges.length) :
    u ∈ q.edges[q.edges.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) := by
  have hrev : q.reverse.edges = q.edges.reverse := SimpleGraph.Walk.edges_reverse q
  have h0 : 0 < q.reverse.edges.length := by simpa [hrev] using h
  have hm := fst_mem_edges_zero q.reverse h0
  have hget : q.edges[q.edges.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
      q.edges.reverse[0]'(by simpa using h) := by
    rw [List.getElem_reverse]
    congr 1
  rw [hget]
  simpa [hrev] using hm

/-- **Theorem 4 (`thm:optimal`, Corollary 1.1 acyclicity)**: under Corollary 1.1 (`IsCorCondValid`),
the subgraph of optimized edges is acyclic (a forest). This formalizes and completes the cycle
argument in `main.tex:398` by taking the last edge of any putative cycle in execution order. -/
theorem theorem_optimal_corCond_acyclic {sched : List (EdgeStep n)}
    (hval : IsCorCondValid sched) :
    (optimizedSubgraph sched).IsAcyclic := by
  classical
  intro v p hp
  have hne : p.edges ≠ [] := by
    intro hnil
    have hlen := hp.three_le_length
    have heq : p.edges.length = p.length := SimpleGraph.Walk.length_edges p
    rw [hnil] at heq
    simp at heq
    omega
  have hmem_idx : ∀ e ∈ p.edges, ∃ i : Fin sched.length,
      sched[i].opt = true ∧ sched[i].sym2 = e := by
    intro e he
    have he_set : e ∈ (optimizedSubgraph sched).edgeSet :=
      SimpleGraph.Walk.edges_subset_edgeSet p he
    simp only [optimizedSubgraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_ofPred_eq] at he_set
    obtain ⟨s, hs, hopt, hsym⟩ := he_set.1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    exact ⟨⟨i, hi⟩, hopt, hsym⟩
  let idxOf (e : Sym2 (Fin n)) (he : e ∈ p.edges) : ℕ := (hmem_idx e he).choose.1
  have hfin_ne : p.edges.toFinset.Nonempty := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hne
    exact ⟨e, List.mem_toFinset.mpr he⟩
  let f : Sym2 (Fin n) → ℕ := fun e ↦ if he : e ∈ p.edges then idxOf e he else 0
  obtain ⟨e₀, he₀_fin, hmax⟩ := Finset.exists_max_image p.edges.toFinset f hfin_ne
  have he₀ : e₀ ∈ p.edges := List.mem_toFinset.mp he₀_fin
  let i₀ : Fin sched.length := (hmem_idx e₀ he₀).choose
  have hi₀_opt : sched[i₀].opt = true := (hmem_idx e₀ he₀).choose_spec.1
  have hi₀_sym : sched[i₀].sym2 = e₀ := (hmem_idx e₀ he₀).choose_spec.2
  have huniq : ∀ (e₁ e₂ : Sym2 (Fin n)) (he₁ : e₁ ∈ p.edges) (he₂ : e₂ ∈ p.edges),
      idxOf e₁ he₁ = idxOf e₂ he₂ → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ heq
    have h1 := (hmem_idx e₁ he₁).choose_spec.2
    have h2 := (hmem_idx e₂ he₂).choose_spec.2
    have hfin : (hmem_idx e₁ he₁).choose = (hmem_idx e₂ he₂).choose := Fin.ext heq
    rw [← h1, ← h2, hfin]
  have htarg_in_e₀ : sched[i₀].targ ∈ e₀ := by
    have h := sched[i₀].targ_mem_sym2
    rwa [hi₀_sym] at h
  -- Since `p` is a cycle and `sched[i₀].targ ∈ e₀ ∈ p.edges`, some other edge `e₁ ≠ e₀` of `p`
  -- is also incident to `sched[i₀].targ`.
  have hother : ∃ e₁ ∈ p.edges, e₁ ≠ e₀ ∧ sched[i₀].targ ∈ e₁ := by
    have hnodup_e : p.edges.Nodup := hp.edges_nodup
    have hdeg_two : (p.edges.filter fun e ↦ decide (sched[i₀].targ ∈ e)).length ≥ 2 := by
      -- Every vertex in the support of a cycle is incident to at least 2 distinct edges of `p`:
      -- specifically, rotating the cycle to start at `sched[i₀].targ` exposes both its first and
      -- last edges, which are distinct since `p.edges.Nodup` and `p.length ≥ 3`.
      have hsupp : sched[i₀].targ ∈ p.support := by
        have hmem_uw : e₀ = s(sched[i₀].targ, sched[i₀].ctrl) :=
          hi₀_sym.symm.trans ((EdgeStep.sym2_eq _).trans Sym2.eq_swap)
        exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p (hmem_uw ▸ he₀)
      let q := p.rotate sched[i₀].targ hsupp
      have hq_cyc : q.IsCycle := (SimpleGraph.Walk.isCycle_rotate hsupp).mpr hp
      have hq_edges_perm : q.edges.Perm p.edges :=
        (SimpleGraph.Walk.rotate_edges p sched[i₀].targ hsupp).perm
      have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
      have hq_elen : 3 ≤ q.edges.length := by rwa [SimpleGraph.Walk.length_edges]
      have h0_lt : 0 < q.edges.length := by omega
      have hlast_lt : q.edges.length - 1 < q.edges.length := by omega
      have h0_ne_last : (0 : ℕ) ≠ q.edges.length - 1 := by omega
      have hfirst_mem : sched[i₀].targ ∈ q.edges[0]'h0_lt :=
        fst_mem_edges_zero q h0_lt
      have hlast_mem : sched[i₀].targ ∈ q.edges[q.edges.length - 1]'hlast_lt :=
        fst_mem_edges_last q h0_lt
      have hne_edges : q.edges[0]'h0_lt ≠ q.edges[q.edges.length - 1]'hlast_lt :=
        fun h ↦ h0_ne_last ((hq_cyc.edges_nodup.getElem_inj_iff).mp h)
      have hmem1 : q.edges[0]'h0_lt ∈ p.edges.filter (fun e ↦ decide (sched[i₀].targ ∈ e)) :=
        List.mem_filter.mpr ⟨hq_edges_perm.subset (List.getElem_mem h0_lt),
          decide_eq_true hfirst_mem⟩
      have hmem2 : q.edges[q.edges.length - 1]'hlast_lt ∈
          p.edges.filter (fun e ↦ decide (sched[i₀].targ ∈ e)) :=
        List.mem_filter.mpr ⟨hq_edges_perm.subset (List.getElem_mem hlast_lt),
          decide_eq_true hlast_mem⟩
      have hnodup_f : (p.edges.filter fun e ↦ decide (sched[i₀].targ ∈ e)).Nodup :=
        hnodup_e.filter _
      have hsub_card : ({q.edges[0]'h0_lt, q.edges[q.edges.length - 1]'hlast_lt} :
          Finset (Sym2 (Fin n))).card ≤
          (p.edges.filter fun e ↦ decide (sched[i₀].targ ∈ e)).toFinset.card := by
        refine Finset.card_le_card ?_
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact List.mem_toFinset.mpr hmem1
        · exact List.mem_toFinset.mpr hmem2
      rw [Finset.card_pair hne_edges, List.toFinset_card_of_nodup hnodup_f] at hsub_card
      exact hsub_card
    by_contra hnone
    push Not at hnone
    have hsub : (p.edges.filter fun e ↦ decide (sched[i₀].targ ∈ e)).toFinset ⊆ {e₀} := by
      intro e he
      obtain ⟨hep, hinc⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
      rw [Finset.mem_singleton]
      by_contra hne'
      exact hnone e hep hne' (of_decide_eq_true hinc)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hp.edges_nodup.filter _), Finset.card_singleton] at hle
    omega
  obtain ⟨e₁, he₁, hne₁₀, htarg_in_e₁⟩ := hother
  let i₁ : Fin sched.length := (hmem_idx e₁ he₁).choose
  have hi₁_sym : sched[i₁].sym2 = e₁ := (hmem_idx e₁ he₁).choose_spec.2
  have hle₁₀ : i₁.1 ≤ i₀.1 := by
    have h := hmax e₁ (List.mem_toFinset.mpr he₁)
    simpa [f, he₁, he₀, idxOf, i₁, i₀] using h
  have hne_idx : i₁.1 ≠ i₀.1 := fun h ↦ hne₁₀ (huniq e₁ e₀ he₁ he₀ h)
  have hlt₁₀ : i₁.1 < i₀.1 := Nat.lt_of_le_of_ne hle₁₀ hne_idx
  have hcor := (isCorCondValid_iff sched).mp hval i₀.1 i₀.2 hi₀_opt i₁.1 hlt₁₀
  rw [← hi₁_sym, EdgeStep.sym2_eq, Sym2.mem_iff] at htarg_in_e₁
  rcases htarg_in_e₁ with h | h
  · exact hcor.1 h
  · exact hcor.2 h

/-- **Theorem 4 (`thm:optimal`, Corollary 1.1 bound)**: under Corollary 1.1 (`IsCorCondValid`), at
most `n - 1` edges can be optimized on an `n`-qubit graph. -/
theorem theorem_optimal_corCond_le {sched : List (EdgeStep n)}
    (hval : IsCorCondValid sched) :
    optimizedCount sched ≤ n - 1 := by
  classical
  let optIdx : Finset (Fin sched.length) := Finset.univ.filter fun i ↦ sched[i].opt = true
  have hcard_eq : optIdx.card = optimizedCount sched :=
    (optimizedCount_eq_card_fin_filter sched).symm
  rw [← hcard_eq]
  by_cases hempty : optIdx = ∅
  · simp [hempty]
  · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image optIdx Fin.val
      (Finset.nonempty_iff_ne_empty.mpr hempty)
    let u₀ : Fin n := sched[i₀].ctrl
    have hinj : Set.InjOn (fun i : Fin sched.length ↦ sched[i].targ) (optIdx : Set _) := by
      intro i hi j hj heq
      by_contra hij
      have hne_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hj_opt : sched[j].opt = true := (Finset.mem_filter.mp hj).2
        exact ((isCorCondValid_iff sched).mp hval j.1 j.2 hj_opt i.1 hlt).2 heq.symm
      · have hi_opt : sched[i].opt = true := (Finset.mem_filter.mp hi).2
        exact ((isCorCondValid_iff sched).mp hval i.1 i.2 hi_opt j.1 hgt).2 heq
    have hmaps : Set.MapsTo (fun i : Fin sched.length ↦ sched[i].targ) (optIdx : Set _)
        ((Finset.univ.erase u₀ : Finset (Fin n)) : Set (Fin n)) := by
      intro i hi
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases heq : i = i₀
      · subst heq
        exact sched[i].ne.symm
      · have hle : i₀.1 ≤ i.1 := hi₀_min i hi
        have hlt : i₀.1 < i.1 := Nat.lt_of_le_of_ne hle fun h ↦ heq (Fin.ext h.symm)
        have hi_opt : sched[i].opt = true := (Finset.mem_filter.mp hi).2
        exact ((isCorCondValid_iff sched).mp hval i.1 i.2 hi_opt i₀.1 hlt).1
    have hle := Finset.card_le_card_of_injOn (fun i : Fin sched.length ↦ sched[i].targ) hmaps hinj
    have herase : (Finset.univ.erase u₀ : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin]
    exact herase ▸ hle

/-- **Necessity of Corollary 1.1 for prefix-preserving optimization**:
If a duplicate-free schedule preserves the partial QAOA state at every intermediate prefix
`k ≤ sched.length` for all `γ ∈ ℝ`, then it MUST satisfy `IsCorCondValid sched`. -/
theorem isCorCondValid_of_prefix_invariant {sched : List (EdgeStep n)}
    (hnodup : (sched.map EdgeStep.sym2).Nodup)
    (hpref : ∀ (k : ℕ), k ≤ sched.length → ∀ γ : ℝ,
      (scheduleCircuit (phaseGate (-γ)) (sched.take k)).eval (uniformState n) =
        unitaryEquiv (((sched.take k).map fun s ↦ sym2EdgeCostUnitary s.sym2 γ).prod)
          (uniformState n)) :
    IsCorCondValid sched := by
  by_contra hnot
  rw [isCorCondValid_iff] at hnot
  push Not at hnot
  obtain ⟨i, hi, hopt, j, hj, hhit⟩ := hnot
  let P : List (EdgeStep n) := sched.take i
  let s : EdgeStep n := sched[i]
  have htake_succ : sched.take (i + 1) = P ++ [s] := List.take_succ_eq_append_getElem hi
  have hjP : j < P.length := by simp [P]; omega
  have hsj_mem : sched[j] ∈ P := by
    have hmem := List.getElem_mem hjP
    simpa [P, List.getElem_take] using hmem
  have hdistinct : ∀ t ∈ P, t.sym2 ≠ s.sym2 := by
    intro t ht heq
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
    have hmlt : m < i := by simp [P] at hm; omega
    have hget : P[m] = sched[m]'(hmlt.trans hi) := List.getElem_take
    rw [hget] at heq
    have hinj := (hnodup.getElem_inj_iff (i := m) (j := i)
      (hi := by simp only [List.length_map]; omega)
      (hj := by simp only [List.length_map]; exact hi)).mp
      (by simp only [List.getElem_map]; exact heq)
    omega
  -- Define indicator bitstrings `y₀ = 1_{s.ctrl}` and `y₁ = cnotAction s.ctrl s.targ y₀`.
  let y₀ : Fin n → Bool := fun v ↦ decide (v = s.ctrl)
  let y₁ : Fin n → Bool := cnotAction s.ctrl s.targ y₀
  have hy₁_eq : ∀ v : Fin n, y₁ v = decide (v = s.ctrl ∨ v = s.targ) := by
    intro v
    by_cases hvt : v = s.targ
    · subst hvt
      simp [y₁, y₀, s.ne.symm]
    · simp only [y₁]
      rw [cnotAction_of_ne hvt]
      simp [y₀, hvt]
  let cutP (x : Fin n → Bool) : ℕ :=
    (P.filter fun t ↦ edgeCutIndicator t.sym2 x).length
  let degTarg : ℕ := (P.filter fun t ↦ decide (s.targ = t.ctrl ∨ s.targ = t.targ)).length
  have hdeg_pos : 0 < degTarg := by
    have hmem : sched[j] ∈ P.filter (fun t ↦ decide (s.targ = t.ctrl ∨ s.targ = t.targ)) := by
      refine List.mem_filter.mpr ⟨hsj_mem, decide_eq_true ?_⟩
      by_cases h1 : s.targ = sched[j].ctrl
      · exact Or.inl h1
      · exact Or.inr (hhit h1)
    exact List.length_pos_of_mem hmem
  -- For every edge `t ∈ P`, `t` is distinct from `s`, so flipping `s.targ` changes `cut(t)` by
  -- `+1` if `s.targ ∈ t` and by `0` otherwise.
  have hcut_diff : cutP y₁ = cutP y₀ + degTarg := by
    have haux : ∀ (L : List (EdgeStep n)), (∀ t ∈ L, t.sym2 ≠ s.sym2) →
        (L.filter fun t ↦ edgeCutIndicator t.sym2 y₁).length =
          (L.filter fun t ↦ edgeCutIndicator t.sym2 y₀).length +
            (L.filter fun t ↦ decide (s.targ = t.ctrl ∨ s.targ = t.targ)).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons t L ihL =>
        have ht_ne : t.sym2 ≠ s.sym2 := hL t (List.mem_cons_self ..)
        have hih := ihL fun a ha ↦ hL a (List.mem_cons_of_mem _ ha)
        have hnotboth : ¬((t.ctrl = s.ctrl ∧ t.targ = s.targ) ∨
            (t.ctrl = s.targ ∧ t.targ = s.ctrl)) := by
          intro h
          apply ht_ne
          simp only [EdgeStep.sym2_eq, Sym2.eq_iff]
          exact h
        have hstep_cut :
            (if edgeCutIndicator t.sym2 y₁ then (1 : ℕ) else 0) =
              (if edgeCutIndicator t.sym2 y₀ then (1 : ℕ) else 0) +
                (if decide (s.targ = t.ctrl ∨ s.targ = t.targ) then (1 : ℕ) else 0) := by
          rw [EdgeStep.sym2_eq, edgeCutIndicator_mk, hy₁_eq, hy₁_eq]
          by_cases h1 : t.ctrl = s.ctrl <;> by_cases h2 : t.targ = s.targ <;>
            by_cases h3 : t.ctrl = s.targ <;> by_cases h4 : t.targ = s.ctrl
          · exfalso; exact hnotboth (Or.inl ⟨h1, h2⟩)
          · exfalso; exact hnotboth (Or.inl ⟨h1, h2⟩)
          · exfalso; exact hnotboth (Or.inl ⟨h1, h2⟩)
          · exfalso; exact hnotboth (Or.inl ⟨h1, h2⟩)
          · exfalso; exact s.ne (h1.symm.trans h3)
          · exfalso; exact s.ne (h1.symm.trans h3)
          · exfalso; exact t.ne (h1.trans h4.symm)
          · have hs' := s.ne.symm; have h2' := Ne.symm h2; simp_all [y₀]
          · exfalso; exact hnotboth (Or.inr ⟨h3, h4⟩)
          · exfalso; exact t.ne (h3.trans h2.symm)
          · exfalso; exact s.ne (h4.symm.trans h2)
          · have h3' := Ne.symm h3; simp_all [y₀]
          · exfalso; exact hnotboth (Or.inr ⟨h3, h4⟩)
          · have hs' := s.ne.symm; simp_all [y₀]
          · have h2' := Ne.symm h2; have h3' := Ne.symm h3; simp_all [y₀]
          · have h2' := Ne.symm h2; have h3' := Ne.symm h3; simp_all [y₀]
        simp only [List.filter_cons]
        cases hb1 : edgeCutIndicator t.sym2 y₁ <;>
          cases hb0 : edgeCutIndicator t.sym2 y₀ <;>
          cases hd : decide (s.targ = t.ctrl ∨ s.targ = t.targ) <;>
          simp_all [List.length_cons] <;> omega
    exact haux P hdistinct
  -- Pick `γ = π / degTarg` so `e^{-i γ degTarg} = -1`, contradicting CNOT invariance of `ψ_P`.
  let γ : ℝ := Real.pi / (degTarg : ℝ)
  have hP := hpref i (Nat.le_of_lt hi) γ
  have hP1 := hpref (i + 1) hi γ
  rw [htake_succ] at hP1
  -- Cancel `edgeCostUnitary s.ctrl s.targ γ` to deduce `(cnotPlaced s.ne).eval ψ_P = ψ_P`.
  have hcnot_fix : (cnotPlaced s.ne).eval
      (unitaryEquiv ((P.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod) (uniformState n)) =
      unitaryEquiv ((P.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod) (uniformState n) := by
    have hstep : (edgeCircuitU2 s.ne (phaseGate (-γ))).eval
        (unitaryEquiv ((P.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod) (uniformState n)) =
        (edgeCircuitU1 s.ne (phaseGate (-γ))).eval
          (unitaryEquiv ((P.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod) (uniformState n)) := by
      rw [← hP]
      have hL : (edgeCircuitU2 s.ne (phaseGate (-γ))).eval
          ((scheduleCircuit (phaseGate (-γ)) P).eval (uniformState n)) =
          (scheduleCircuit (phaseGate (-γ)) (P ++ [s])).eval (uniformState n) := by
        rw [scheduleCircuit_append, Circuit.eval_append, scheduleCircuit_cons, scheduleCircuit_nil,
          List.append_nil, EdgeStep.circuit_of_opt_true (phaseGate (-γ)) hopt]
      rw [hL, hP1, hP]
      have hmat := edgeCircuitU1_phase_matrix_eq s.ne γ
      have hcomm : ∀ (L : List (EdgeStep n)), sym2EdgeCostUnitary s.sym2 γ *
          (L.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod =
          (L.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod *
            sym2EdgeCostUnitary s.sym2 γ := by
        intro L
        induction L with
        | nil => simp
        | cons t ts iht =>
          simp only [List.map_cons, List.prod_cons]
          rw [← mul_assoc, sym2EdgeCostUnitary_comm, mul_assoc, iht, ← mul_assoc]
      simp only [Circuit.eval, hmat, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, ← unitaryEquiv_mul]
      rw [← sym2EdgeCostUnitary_mk s.ctrl s.targ γ, ← EdgeStep.sym2_eq s]
      exact congrArg (fun U ↦ unitaryEquiv U (uniformState n)) (hcomm P).symm
    have hcancel : ∀ ψ : Qubits n,
        (edgeCircuitU2 s.ne (phaseGate (-γ))).eval ψ =
          (edgeCircuitU1 s.ne (phaseGate (-γ))).eval ψ →
        (cnotPlaced s.ne).eval ψ = ψ := by
      intro ψ h
      rw [edgeCircuitU1_eval_eq, edgeCircuitU2_eval_eq] at h
      have h1 := congrArg (cnotPlaced s.ne).eval h
      simp only [cnotPlaced_eval_self] at h1
      have h2 := congrArg (singlePlaced (phaseGate (-γ)) s.targ).eval.symm h1
      simp only [LinearIsometryEquiv.symm_apply_apply] at h2
      exact h2.symm
    exact hcancel _ hstep
  have hpt := congrFun (congrArg WithLp.ofLp hcnot_fix) y₀
  rw [cnotPlaced_eval_apply] at hpt
  have hamp (x : Fin n → Bool) :
      (unitaryEquiv ((P.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod)
        (uniformState n)).ofLp x =
      Complex.exp (-Complex.I * (γ : ℂ) * (cutP x : ℂ)) *
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp only [unitaryEquiv_apply, mulVec, dotProduct]
    have hmap : (P.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ) =
        (P.map EdgeStep.sym2).map (fun e ↦ sym2EdgeCostUnitary e γ) := by
      rw [List.map_map]; rfl
    rw [hmap]
    rw [Finset.sum_eq_single x]
    · rw [list_prod_sym2EdgeCostUnitary_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
        uniformState_apply]
      congr 2
      rw [List.map_map]
      have hsum_cut : ∀ (L : List (EdgeStep n)),
          (L.map ((fun e ↦ if edgeCutIndicator e x = true then (1 : ℂ) else 0) ∘
            EdgeStep.sym2)).sum =
            ((L.filter fun t ↦ edgeCutIndicator t.sym2 x).length : ℂ) := by
        intro L
        induction L with
        | nil => simp
        | cons t L ihL =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.filter_cons, ihL]
          cases edgeCutIndicator t.sym2 x <;> simp [add_comm]
      exact congrArg (-Complex.I * (γ : ℂ) * ·) (hsum_cut P)
    · intro z _ hzx
      rw [list_prod_sym2EdgeCostUnitary_apply,
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Ne.symm hzx)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (unitaryEquiv ((P.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod)
      (uniformState n)).ofLp y₁ =
    (unitaryEquiv ((P.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod) (uniformState n)).ofLp y₀
    at hpt
  rw [hamp y₁, hamp y₀, hcut_diff, Nat.cast_add] at hpt
  have hpos : (0 : ℝ) < (Real.sqrt (2 ^ n : ℝ))⁻¹ := by positivity
  have hne_s : ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hexp_eq : Complex.exp (-Complex.I * (γ : ℂ) * ((cutP y₀ : ℂ) + (degTarg : ℂ))) =
      Complex.exp (-Complex.I * (γ : ℂ) * (cutP y₀ : ℂ)) :=
    mul_right_cancel₀ hne_s hpt
  have hdeg_ne : (degTarg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
  have hneg : Complex.exp (-Complex.I * (γ : ℂ) * (degTarg : ℂ)) = -1 := by
    have hmul : -Complex.I * (γ : ℂ) * (degTarg : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      simp only [γ, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hdeg_ne]
    rw [hmul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hsplit : Complex.exp (-Complex.I * (γ : ℂ) * ((cutP y₀ : ℂ) + (degTarg : ℂ))) =
      Complex.exp (-Complex.I * (γ : ℂ) * (cutP y₀ : ℂ)) * (-1) := by
    rw [mul_add, Complex.exp_add, hneg]
  rw [hsplit] at hexp_eq
  have hne_e : Complex.exp (-Complex.I * (γ : ℂ) * (cutP y₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have h2 : (2 : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (cutP y₀ : ℂ)) = 0 := by
    linear_combination -hexp_eq
  exact hne_e ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- **Theorem 4 (`thm:optimal`, step-by-step prefix-invariance optimality)**:
Any duplicate-free edge schedule that preserves the partial QAOA state at every intermediate prefix
for all `γ ∈ ℝ` optimizes at most `n - 1` edges. -/
theorem theorem_optimal_prefix_invariant {sched : List (EdgeStep n)}
    (hnodup : (sched.map EdgeStep.sym2).Nodup)
    (hpref : ∀ (k : ℕ), k ≤ sched.length → ∀ γ : ℝ,
      (scheduleCircuit (phaseGate (-γ)) (sched.take k)).eval (uniformState n) =
        unitaryEquiv (((sched.take k).map fun s ↦ sym2EdgeCostUnitary s.sym2 γ).prod)
          (uniformState n)) :
    optimizedCount sched ≤ n - 1 :=
  theorem_optimal_corCond_le (isCorCondValid_of_prefix_invariant hnodup hpref)

end Theorem4Optimality

/-! ### Refutation of the unrestricted global fidelity-1 bound (`K₃` and all `n ≥ 3`) -/

section GlobalOptimalityCounterexamples

/-- All-optimized 3-edge schedule for the complete graph `K₃` (`n = 3`): every edge has its first
CNOT gate deleted (`(1, 2), (0, 2), (0, 1)`). -/
def k3AllOptSchedule : List (EdgeStep 3) :=
  [⟨1, 2, by decide, true⟩, ⟨0, 2, by decide, true⟩, ⟨0, 1, by decide, true⟩]

/-- Core algebraic identity for `K₃`: executing `U₂(1, 2)`, `U₂(0, 2)`, `U₂(0, 1)` on any
`phaseSuperposition` independent of qubits `{0, 1, 2}` (in particular `uniformState n` for any
`n ≥ 3`) yields the EXACT same state as executing `U₁(1, 2)`, `U₁(0, 2)`, `U₁(0, 1)` for EVERY
single-qubit diagonal gate `D`! -/
private theorem triangle_all_opt_eval_eq {n : ℕ} (hn : 3 ≤ n)
    {D : Gate 1} {d : Bool → ℂ}
    (hD : ∀ y x : Fin 1 → Bool,
      (D : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = if y 0 = x 0 then d (x 0) else 0)
    (ψ : Qubits n)
    (hinv : ∀ (x : Fin n → Bool) (b₀ b₁ b₂ : Bool),
      ψ.ofLp (Function.update (Function.update (Function.update x ⟨0, by omega⟩ b₀)
        ⟨1, by omega⟩ b₁) ⟨2, by omega⟩ b₂) = ψ.ofLp x) :
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let h12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v1, v2] at this
    let h02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v0, v2] at this
    let h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    (scheduleCircuit D [⟨v1, v2, h12, true⟩, ⟨v0, v2, h02, true⟩, ⟨v0, v1, h01, true⟩]).eval ψ =
      WithLp.toLp 2 (fun y : Fin n → Bool ↦
        d (y v0 ^^ y v1) * (d (y v0 ^^ y v2) * (d (y v1 ^^ y v2) * ψ.ofLp y))) := by
  intro v0 v1 v2 h12 h02 h01
  ext y
  simp only [scheduleCircuit_cons, scheduleCircuit_nil, List.append_nil, Circuit.eval_append,
    EdgeStep.circuit_of_opt_true, edgeCircuitU2_eval_eq,
    cnotPlaced_eval_apply, diagSinglePlaced_eval_apply hD]
  let y1 := cnotAction v0 v1 y
  let y2 := cnotAction v0 v2 y1
  let y3 := cnotAction v1 v2 y2
  have hv0_ne_v1 : v0 ≠ v1 := h01
  have hv0_ne_v2 : v0 ≠ v2 := h02
  have hv1_ne_v2 : v1 ≠ v2 := h12
  have hy1_0 : y1 v0 = y v0 := cnotAction_of_ne hv0_ne_v1 y
  have hy1_1 : y1 v1 = (y v1 ^^ y v0) := cnotAction_self v0 v1 y
  have hy1_2 : y1 v2 = y v2 := cnotAction_of_ne hv1_ne_v2.symm y
  have hy2_0 : y2 v0 = y v0 := by simp only [y2]; rw [cnotAction_of_ne hv0_ne_v2, hy1_0]
  have hy2_1 : y2 v1 = (y v1 ^^ y v0) := by simp only [y2]; rw [cnotAction_of_ne hv1_ne_v2, hy1_1]
  have hy2_2 : y2 v2 = (y v2 ^^ y v0) := by
    simp only [y2]; rw [cnotAction_self, hy1_2, hy1_0]
  have hy3_2 : y3 v2 = (y v1 ^^ y v2) := by
    simp only [y3]; rw [cnotAction_self, hy2_2, hy2_1]
    cases y v0 <;> cases y v1 <;> cases y v2 <;> rfl
  have hpsi : ψ.ofLp y3 = ψ.ofLp y := by
    have heq : y3 = Function.update (Function.update (Function.update y v0 (y3 v0)) v1 (y3 v1))
        v2 (y3 v2) := by
      funext i
      by_cases hi2 : i = v2
      · subst hi2; simp
      · rw [Function.update_of_ne hi2]
        by_cases hi1 : i = v1
        · subst hi1; simp
        · rw [Function.update_of_ne hi1]
          by_cases hi0 : i = v0
          · subst hi0; simp
          · rw [Function.update_of_ne hi0]
            simp only [y3, y2, y1]
            rw [cnotAction_of_ne hi2, cnotAction_of_ne hi2, cnotAction_of_ne hi1]
    rw [heq]
    exact hinv y (y3 v0) (y3 v1) (y3 v2)
  change d (y1 v1) * (d (y2 v2) * (d (y3 v2) * ψ.ofLp y3)) = _
  rw [hy1_1, hy2_2, hy3_2, hpsi, Bool.xor_comm (y v1) (y v0), Bool.xor_comm (y v2) (y v0)]

/-- **Disproof of the unrestricted global fidelity-`1` optimality claim (`main.tex:108`,
`main.tex:393`) on `K₃`**:
For the unweighted connected complete graph `K₃` (`n = 3`, `m = 3`), deleting the first CNOT gate
on ALL `3 > 2 = n - 1` edges (`k3AllOptSchedule`) reduces the CNOT count from `6` to `3` while
producing the EXACT `p = 1` Max-Cut QAOA state (fidelity `1`) for ALL `γ, β ∈ ℝ`. -/
theorem theorem_optimal_global_counterexample_K3 :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
    CoversGraph (⊤ : SimpleGraph (Fin 3)) k3AllOptSchedule ∧
    optimizedCount k3AllOptSchedule = 3 ∧
    3 > 3 - 1 ∧
    (∀ γ : ℝ, circuitTwoQubitCount (scheduleCircuit (phaseGate (-γ)) k3AllOptSchedule) = 3) ∧
    (∀ γ β : ℝ,
      (scheduleCircuit (phaseGate (-γ)) k3AllOptSchedule).eval (uniformState 3) =
        unitaryEquiv (unweightedCostUnitary (⊤ : SimpleGraph (Fin 3)) γ) (uniformState 3) ∧
      (mixerCircuit 3 β).eval
          ((scheduleCircuit (phaseGate (-γ)) k3AllOptSchedule).eval (uniformState 3)) =
        qaoaAnsatz (⊤ : SimpleGraph (Fin 3)) 1 (fun _ ↦ γ) (fun _ ↦ β) ∧
      stateFidelity (qaoaAnsatz (⊤ : SimpleGraph (Fin 3)) 1 (fun _ ↦ γ) (fun _ ↦ β))
        ((mixerCircuit 3 β).eval
          ((scheduleCircuit (phaseGate (-γ)) k3AllOptSchedule).eval (uniformState 3))) = 1) := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable h
  have hcov : CoversGraph (⊤ : SimpleGraph (Fin 3)) k3AllOptSchedule := by
    rw [coversGraph_iff]
    simp only [k3AllOptSchedule, List.map_cons, List.map_nil, EdgeStep.sym2_eq]
    refine ⟨by decide, fun e ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases a <;> fin_cases b <;> decide
  have hopt : optimizedCount k3AllOptSchedule = 3 := by
    simp [k3AllOptSchedule, optimizedCount_cons, optimizedCount_nil]
  refine ⟨hconn, hcov, hopt, by omega, fun γ ↦ ?_, fun γ β ↦ ?_⟩
  · rw [circuitTwoQubitCount_scheduleCircuit_eq, hopt]; rfl
  · have hcost : (scheduleCircuit (phaseGate (-γ)) k3AllOptSchedule).eval (uniformState 3) =
        unitaryEquiv (unweightedCostUnitary (⊤ : SimpleGraph (Fin 3)) γ) (uniformState 3) := by
      have htri := triangle_all_opt_eval_eq (n := 3) (le_refl 3)
        (D := phaseGate (-γ)) (d := fun b ↦ if b then Complex.exp (Complex.I * (-γ : ℝ)) else 1)
        (phaseGate_apply (-γ)) (uniformState 3) (fun _ _ _ _ ↦ by simp [uniformState_apply])
      rw [show k3AllOptSchedule =
          [⟨⟨1, by omega⟩, ⟨2, by omega⟩, by decide, true⟩,
           ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, true⟩,
           ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, true⟩] from rfl]
      rw [htri]
      have hfac := unweightedCostUnitary_eq_list_prod (⊤ : SimpleGraph (Fin 3)) γ
        ((coversGraph_iff _ _).mp hcov).1 ((coversGraph_iff _ _).mp hcov).2
      rw [hfac]
      ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct]
      rw [Finset.sum_eq_single y]
      · rw [list_prod_sym2EdgeCostUnitary_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
          uniformState_apply]
        simp only [k3AllOptSchedule, List.map_cons, List.map_nil, EdgeStep.sym2_eq,
          edgeCutIndicator_mk, List.sum_cons, List.sum_nil, add_zero]
        have hce : Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (γ : ℂ)) := by
          congr 1; push_cast; ring
        rw [hce]
        have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
        have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
        have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        simp only [h0, h1, h2]
        rcases Bool.eq_false_or_eq_true (y 0) with hb0 | hb0 <;>
          rcases Bool.eq_false_or_eq_true (y 1) with hb1 | hb1 <;>
          rcases Bool.eq_false_or_eq_true (y 2) with hb2 | hb2 <;>
          simp only [hb0, hb1, hb2, Bool.false_bne, Bool.true_bne, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, one_mul, zero_add, add_zero, mul_zero,
            Complex.exp_zero, ← mul_assoc]
        all_goals
          congr 1
          rw [← Complex.exp_add]
          congr 1
          ring
      · intro z _ hzy
        rw [list_prod_sym2EdgeCostUnitary_apply,
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Ne.symm hzy)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hqaoa : (mixerCircuit 3 β).eval
        ((scheduleCircuit (phaseGate (-γ)) k3AllOptSchedule).eval (uniformState 3)) =
        qaoaAnsatz (⊤ : SimpleGraph (Fin 3)) 1 (fun _ ↦ γ) (fun _ ↦ β) := by
      rw [hcost, qaoaAnsatz_one]
    exact ⟨hcost, hqaoa,
      by rw [hqaoa]; exact stateFidelity_self_of_norm_eq_one (norm_qaoaAnsatz _ 1 _ _)⟩

/-- The same `K₃` counterexample holds verbatim under the standard Pauli-`Z` rotation gate
`rzGate θ` for EVERY `θ ∈ ℝ`: all `3` edges optimized equals the unoptimized circuit identically. -/
theorem theorem_optimal_global_counterexample_K3_rz (θ : ℝ) :
    (scheduleCircuit (rzGate θ) k3AllOptSchedule).eval (uniformState 3) =
      (scheduleCircuit (rzGate θ) (k3AllOptSchedule.map fun s ↦ { s with opt := false })).eval
        (uniformState 3) := by
  have htri := triangle_all_opt_eval_eq (n := 3) (le_refl 3)
    (D := rzGate θ)
    (d := fun b ↦ Complex.exp (Complex.I * (if b then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ))))
    (rzGate_apply θ) (uniformState 3) (fun _ _ _ _ ↦ by simp [uniformState_apply])
  change (scheduleCircuit (rzGate θ)
      [⟨⟨1, by omega⟩, ⟨2, by omega⟩, by decide, true⟩,
       ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, true⟩,
       ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, true⟩]).eval (uniformState 3) = _
  rw [htri]
  ext y
  have hu1 (j k : Fin 3) (hjk : j ≠ k) (ψ : Qubits 3) (z : Fin 3 → Bool) :
      ((edgeCircuitU1 hjk (rzGate θ)).eval ψ).ofLp z =
        Complex.exp (Complex.I * (if (z j ^^ z k) then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ))) *
          ψ.ofLp z := by
    simp only [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single z]
    · rw [edgeCircuitU1_rz_matrix_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    · intro w _ hwz
      rw [edgeCircuitU1_rz_matrix_apply,
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Ne.symm hwz)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [k3AllOptSchedule, List.map_cons, List.map_nil, scheduleCircuit_cons,
    scheduleCircuit_nil, List.append_nil, Circuit.eval_append,
    EdgeStep.circuit_of_opt_false, hu1]
  rfl

/-- Infinite-family disproof of the unrestricted global fidelity-`1` bound (`main.tex:108`,
`main.tex:393`): for EVERY `n ≥ 3`, there exists a connected simple graph `G` on `Fin n` and an
edge schedule covering `G` once that optimizes `n > n - 1` edges by first-CNOT deletion while
achieving exact `p = 1` QAOA state equality (fidelity `1`) for all `γ, β ∈ ℝ`. -/
theorem theorem_optimal_global_counterexample_forall_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (sched : List (EdgeStep n)),
      G.Connected ∧
      CoversGraph G sched ∧
      optimizedCount sched = n ∧
      (∀ γ β : ℝ,
        (scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n) =
          unitaryEquiv (unweightedCostUnitary G γ) (uniformState n) ∧
        (mixerCircuit n β).eval ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n)) =
          qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β) ∧
        stateFidelity (qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β))
          ((mixerCircuit n β).eval
            ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n))) = 1) := by
  classical
  -- Tadpole graph `G_n`: triangle on `{0, 1, 2}` plus path `2 - 3 - ... - (n - 1)`.
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let h12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v1, v2] at this
  let h02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v0, v2] at this
  let h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  let triSteps : List (EdgeStep n) :=
    [⟨v1, v2, h12, true⟩, ⟨v0, v2, h02, true⟩, ⟨v0, v1, h01, true⟩]
  let mkTailStep : (k : Fin (n - 3)) → EdgeStep n := fun k ↦
    ⟨⟨k.1 + 2, by omega⟩, ⟨k.1 + 3, by omega⟩,
      by intro h; have := congrArg Fin.val h; simp at this, true⟩
  let tailSteps : List (EdgeStep n) := (List.finRange (n - 3)).map mkTailStep
  let sched : List (EdgeStep n) := triSteps ++ tailSteps
  let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {e | e ∈ sched.map EdgeStep.sym2}
  have hnodup : (sched.map EdgeStep.sym2).Nodup := by
    have htri_nd : (triSteps.map EdgeStep.sym2).Nodup := by
      simp only [triSteps, List.map_cons, List.map_nil, EdgeStep.sym2_eq, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff,
        Fin.ext_iff, v0, v1, v2]
      decide
    have htail_nd : (tailSteps.map EdgeStep.sym2).Nodup := by
      rw [List.map_map]
      refine (List.nodup_finRange (n - 3)).map ?_
      intro a b hab
      simp only [Function.comp_apply, mkTailStep, EdgeStep.sym2_eq, Sym2.eq_iff, Fin.ext_iff] at hab
      exact Fin.ext (by omega)
    rw [List.map_append, List.nodup_append]
    refine ⟨htri_nd, htail_nd, ?_⟩
    intro a ha b hb heq
    subst heq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (by rwa [List.map_map] at hb)
    simp only [triSteps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      EdgeStep.sym2_eq, Function.comp_apply, mkTailStep, Sym2.eq_iff, Fin.ext_iff,
      v0, v1, v2] at ha
    omega
  have hcov : CoversGraph G sched := by
    rw [coversGraph_iff]
    refine ⟨hnodup, fun e ↦ ?_⟩
    simp only [G, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      and_iff_left_iff_imp]
    intro hm hdiag
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
    rw [EdgeStep.sym2_eq] at hdiag
    exact s.ne (Sym2.mk_isDiag_iff.mp hdiag)
  have hconn : G.Connected := by
    have hadj_of_mem : ∀ s ∈ sched, G.Adj s.ctrl s.targ := by
      intro s hs
      have hmem : s.sym2 ∈ G.edgeSet :=
        (((coversGraph_iff G sched).mp hcov).2 s.sym2).mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
      rw [EdgeStep.sym2_eq] at hmem
      exact hmem
    have hreach0 : ∀ (m : ℕ) (hm : m < n), G.Reachable v0 ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl v0
      | succ m ih =>
        intro hm
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact (hadj_of_mem ⟨v0, v1, h01, true⟩ (by simp [sched, triSteps])).reachable
        · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
          · exact (hadj_of_mem ⟨v0, v2, h02, true⟩ (by simp [sched, triSteps])).reachable
          · have hprev := ih (by omega)
            have hk : m - 2 < n - 3 := by omega
            have hstep_mem : mkTailStep ⟨m - 2, hk⟩ ∈ sched :=
              List.mem_append_right _
                (List.mem_map.mpr ⟨⟨m - 2, hk⟩, List.mem_finRange _, rfl⟩)
            have hadj := hadj_of_mem _ hstep_mem
            have heq1 : (mkTailStep ⟨m - 2, hk⟩).ctrl = ⟨m, by omega⟩ :=
              Fin.ext (by simp only [mkTailStep]; omega)
            have heq2 : (mkTailStep ⟨m - 2, hk⟩).targ = ⟨m + 1, hm⟩ :=
              Fin.ext (by simp only [mkTailStep]; omega)
            rw [heq1, heq2] at hadj
            exact hprev.trans hadj.reachable
    have _ : Nonempty (Fin n) := ⟨v0⟩
    exact ⟨fun u w ↦ (hreach0 u.1 u.2).symm.trans (hreach0 w.1 w.2)⟩
  have hopt_cnt : optimizedCount sched = n := by
    have hall : ∀ s ∈ sched, s.opt = true := by
      intro s hs
      simp only [sched, List.mem_append] at hs
      rcases hs with hs | hs
      · simp only [triSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> rfl
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs; rfl
    rw [optimizedCount_eq_length_of_forall_true hall]
    simp [sched, triSteps, tailSteps]
    omega
  refine ⟨G, inferInstance, sched, hconn, hcov, hopt_cnt, fun γ β ↦ ?_⟩
  -- Step 1: After `triSteps`, the state equals `phaseSuperposition n {v0, v1, v2}` with the exact
  -- triangle cost phases.
  have htri_eval : (scheduleCircuit (phaseGate (-γ)) triSteps).eval (uniformState n) =
      phaseSuperposition n ({v0, v1, v2} : Finset (Fin n)) (fun x ↦
        -γ * ((if x ⟨v0, by simp⟩ ^^ x ⟨v1, by simp⟩ then (1 : ℝ) else 0) +
              (if x ⟨v0, by simp⟩ ^^ x ⟨v2, by simp⟩ then (1 : ℝ) else 0) +
              (if x ⟨v1, by simp⟩ ^^ x ⟨v2, by simp⟩ then (1 : ℝ) else 0))) := by
    have htri := triangle_all_opt_eval_eq hn (D := phaseGate (-γ))
      (d := fun b ↦ if b then Complex.exp (Complex.I * (-γ : ℝ)) else 1)
      (phaseGate_apply (-γ)) (uniformState n) (fun _ _ _ _ ↦ by simp [uniformState_apply])
    rw [htri]
    ext y
    simp only [phaseSuperposition_apply, uniformState_apply]
    have hce : Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (γ : ℂ)) := by
      congr 1; push_cast; ring
    rw [hce]
    change (if y v0 ^^ y v1 then Complex.exp (-Complex.I * (γ : ℂ)) else 1) *
        ((if y v0 ^^ y v2 then Complex.exp (-Complex.I * (γ : ℂ)) else 1) *
          ((if y v1 ^^ y v2 then Complex.exp (-Complex.I * (γ : ℂ)) else 1) *
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ))) = _
    rcases Bool.eq_false_or_eq_true (y v0) with hb0 | hb0 <;>
      rcases Bool.eq_false_or_eq_true (y v1) with hb1 | hb1 <;>
      rcases Bool.eq_false_or_eq_true (y v2) with hb2 | hb2 <;>
      simp only [hb0, hb1, hb2, Bool.false_bne, Bool.true_bne, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, zero_add, add_zero, mul_zero,
        Complex.exp_zero, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_add, Complex.ofReal_one, ← mul_assoc]
    all_goals
      rw [mul_comm _ (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)]
      congr 1
      rw [← Complex.exp_add]
      congr 1
      ring
  -- Step 2: Induct over prefixes `m ≤ n - 3` of `tailSteps`; each edge `(m + 2, m + 3)` has fresh
  -- target `m + 3` outside `{i | i.1 < m + 3}`, so Theorem 1 applies at every step!
  have htail_ind : ∀ (m : ℕ) (hm : m ≤ n - 3),
      (∃ φ : ((Finset.univ.filter fun i : Fin n ↦ i.1 < m + 3) → Bool) → ℝ,
        (scheduleCircuit (phaseGate (-γ)) (triSteps ++ tailSteps.take m)).eval (uniformState n) =
          phaseSuperposition n (Finset.univ.filter fun i : Fin n ↦ i.1 < m + 3) φ) ∧
      (scheduleCircuit (phaseGate (-γ)) (triSteps ++ tailSteps.take m)).eval (uniformState n) =
        unitaryEquiv (((triSteps ++ tailSteps.take m).map
          fun s ↦ sym2EdgeCostUnitary s.sym2 γ).prod) (uniformState n) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.take_zero, List.append_nil]
      have hset0 : ({v0, v1, v2} : Finset (Fin n)) =
          Finset.univ.filter (fun i : Fin n ↦ i.1 < 0 + 3) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.ext_iff, v0, v1, v2]
        omega
      have hprod0 : (scheduleCircuit (phaseGate (-γ)) triSteps).eval (uniformState n) =
          unitaryEquiv ((triSteps.map fun s ↦ sym2EdgeCostUnitary s.sym2 γ).prod)
            (uniformState n) := by
        rw [htri_eval]
        ext y
        simp only [phaseSuperposition_apply, unitaryEquiv_apply, mulVec, dotProduct]
        rw [Finset.sum_eq_single y]
        · have hmap : (triSteps.map fun s ↦ sym2EdgeCostUnitary s.sym2 γ) =
              (triSteps.map EdgeStep.sym2).map (fun e ↦ sym2EdgeCostUnitary e γ) := by
            rw [List.map_map]; rfl
          rw [hmap, list_prod_sym2EdgeCostUnitary_apply,
            ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), uniformState_apply]
          simp only [triSteps, List.map_cons, List.map_nil, EdgeStep.sym2_eq, edgeCutIndicator_mk,
            List.sum_cons, List.sum_nil, add_zero]
          rw [mul_comm]
          congr 1
          rcases Bool.eq_false_or_eq_true (y v0) with hb0 | hb0 <;>
            rcases Bool.eq_false_or_eq_true (y v1) with hb1 | hb1 <;>
            rcases Bool.eq_false_or_eq_true (y v2) with hb2 | hb2 <;>
            simp only [hb0, hb1, hb2, Bool.false_bne, Bool.true_bne, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, mul_zero,
              Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add,
              Complex.ofReal_one] <;>
            congr 1 <;> ring
        · intro z _ hzy
          have hmap : (triSteps.map fun s ↦ sym2EdgeCostUnitary s.sym2 γ) =
              (triSteps.map EdgeStep.sym2).map (fun e ↦ sym2EdgeCostUnitary e γ) := by
            rw [List.map_map]; rfl
          rw [hmap, list_prod_sym2EdgeCostUnitary_apply,
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Ne.symm hzy)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨?_, hprod0⟩
      refine ⟨fun x ↦ -γ *
          ((if x ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v0]⟩⟩ ^^
               x ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v1]⟩⟩
            then (1 : ℝ) else 0) +
           (if x ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v0]⟩⟩ ^^
               x ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v2]⟩⟩
            then (1 : ℝ) else 0) +
           (if x ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v1]⟩⟩ ^^
               x ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v2]⟩⟩
            then (1 : ℝ) else 0)), ?_⟩
      rw [htri_eval]
      ext y
      simp only [phaseSuperposition_apply]
    | succ m ih =>
      intro hm
      have hm_lt : m < n - 3 := by omega
      obtain ⟨⟨φprev, hsup⟩, hprod⟩ := ih (Nat.le_of_succ_le hm)
      let st : EdgeStep n := mkTailStep ⟨m, hm_lt⟩
      have htake_s : tailSteps.take (m + 1) = tailSteps.take m ++ [st] := by
        rw [List.take_succ_eq_append_getElem
          (by simp only [tailSteps, List.length_map, List.length_finRange]; exact hm_lt)]
        simp [tailSteps, st]
      rw [htake_s, ← List.append_assoc]
      have hfresh : st.targ ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 3) := by
        simp [st, mkTailStep]
      have hstep_eq : (st.circuit (phaseGate (-γ))).eval
          ((scheduleCircuit (phaseGate (-γ)) (triSteps ++ tailSteps.take m)).eval
            (uniformState n)) =
          (edgeCircuitU1 st.ne (phaseGate (-γ))).eval
            ((scheduleCircuit (phaseGate (-γ)) (triSteps ++ tailSteps.take m)).eval
              (uniformState n)) := by
        rw [hsup, EdgeStep.circuit_of_opt_true (phaseGate (-γ)) (show st.opt = true from rfl)]
        exact (theorem_equiv_phase φprev st.ne hfresh γ).symm
      have heval : (scheduleCircuit (phaseGate (-γ))
          ((triSteps ++ tailSteps.take m) ++ [st])).eval (uniformState n) =
          (edgeCircuitU1 st.ne (phaseGate (-γ))).eval
            ((scheduleCircuit (phaseGate (-γ)) (triSteps ++ tailSteps.take m)).eval
              (uniformState n)) := by
        rw [scheduleCircuit_append, Circuit.eval_append]
        simp only [scheduleCircuit_cons, scheduleCircuit_nil, List.append_nil]
        exact hstep_eq
      have hprod' : (scheduleCircuit (phaseGate (-γ))
          ((triSteps ++ tailSteps.take m) ++ [st])).eval (uniformState n) =
          unitaryEquiv ((((triSteps ++ tailSteps.take m) ++ [st]).map
            fun s ↦ sym2EdgeCostUnitary s.sym2 γ).prod) (uniformState n) := by
        rw [heval, hprod]
        have hmat := edgeCircuitU1_phase_matrix_eq st.ne γ
        have hcomm : ∀ (L : List (EdgeStep n)),
            sym2EdgeCostUnitary st.sym2 γ * (L.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod =
              (L.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod *
                sym2EdgeCostUnitary st.sym2 γ := by
          intro L
          induction L with
          | nil => simp
          | cons t ts iht =>
            simp only [List.map_cons, List.prod_cons]
            rw [← mul_assoc, sym2EdgeCostUnitary_comm, mul_assoc, iht, ← mul_assoc]
        simp only [Circuit.eval, hmat, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← unitaryEquiv_mul]
        rw [← sym2EdgeCostUnitary_mk st.ctrl st.targ γ, ← EdgeStep.sym2_eq st]
        have hc := hcomm (triSteps ++ tailSteps.take m)
        rw [List.map_append, List.prod_append] at hc
        exact congrArg (fun U ↦ unitaryEquiv U (uniformState n)) hc
      refine ⟨?_, hprod'⟩
      let Snext : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m + 1 + 3
      let extBits (x : Snext → Bool) (v : Fin n) : Bool :=
        if hv : v.1 < m + 1 + 3 then x ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        else false
      let Lnext : List (EdgeStep n) := (triSteps ++ tailSteps.take m) ++ [st]
      refine ⟨fun x ↦ -γ * (Lnext.map fun s ↦
          if extBits x s.ctrl ^^ extBits x s.targ then (1 : ℝ) else 0).sum, ?_⟩
      have hbound : ∀ s ∈ Lnext, s.ctrl.1 < m + 1 + 3 ∧ s.targ.1 < m + 1 + 3 := by
        intro s hs
        simp only [Lnext, List.mem_append, List.mem_singleton] at hs
        rcases hs with (hs | hs) | rfl
        · simp only [triSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> simp [v0, v1, v2]
        · have htake_mem : s ∈ ((List.finRange (n - 3)).take m).map mkTailStep := by
            simpa [tailSteps, List.map_take] using hs
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htake_mem
          have hk_lt : k.1 < m := by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
            have hidx' : idx < m := by simp at hidx; omega
            simp [List.getElem_take, hidx']
          simp [mkTailStep]
          omega
        · simp [st, mkTailStep]
      rw [hprod']
      ext y
      simp only [phaseSuperposition_apply, unitaryEquiv_apply, mulVec, dotProduct]
      rw [Finset.sum_eq_single y]
      · have hmap : (Lnext.map fun s ↦ sym2EdgeCostUnitary s.sym2 γ) =
            (Lnext.map EdgeStep.sym2).map (fun e ↦ sym2EdgeCostUnitary e γ) := by
          rw [List.map_map]; rfl
        rw [hmap, list_prod_sym2EdgeCostUnitary_apply,
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), uniformState_apply, mul_comm]
        congr 2
        simp only [List.map_map, Complex.ofReal_mul, Complex.ofReal_neg]
        have hsum_eq : ∀ (L : List (EdgeStep n)),
            (∀ s ∈ L, s.ctrl.1 < m + 1 + 3 ∧ s.targ.1 < m + 1 + 3) →
            (L.map ((fun e ↦ if edgeCutIndicator e y = true then (1 : ℂ) else 0) ∘
              EdgeStep.sym2)).sum =
            ((L.map fun s ↦
              if extBits (fun i ↦ y i.1) s.ctrl ^^ extBits (fun i ↦ y i.1) s.targ
              then (1 : ℝ) else 0).sum : ℂ) := by
          intro L hL
          induction L with
          | nil => simp
          | cons a L ihL =>
            have ha := hL a (List.mem_cons_self ..)
            have hih := ihL fun s hs ↦ hL s (List.mem_cons_of_mem _ hs)
            have hc1 : extBits (fun i ↦ y i.1) a.ctrl = y a.ctrl := by
              simp only [extBits, dite_eq_left_iff]
              exact fun h ↦ absurd ha.1 h
            have hc2 : extBits (fun i ↦ y i.1) a.targ = y a.targ := by
              simp only [extBits, dite_eq_left_iff]
              exact fun h ↦ absurd ha.2 h
            simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, hih,
              Function.comp_apply, EdgeStep.sym2_eq, edgeCutIndicator_mk, hc1, hc2]
            cases y a.ctrl ^^ y a.targ <;> simp
        rw [hsum_eq Lnext hbound]
        ring
      · intro z _ hzy
        have hmap : (Lnext.map fun s ↦ sym2EdgeCostUnitary s.sym2 γ) =
            (Lnext.map EdgeStep.sym2).map (fun e ↦ sym2EdgeCostUnitary e γ) := by
          rw [List.map_map]; rfl
        rw [hmap, list_prod_sym2EdgeCostUnitary_apply,
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Ne.symm hzy)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hfull := (htail_ind (n - 3) (le_refl _)).2
  have htake_all : tailSteps.take (n - 3) = tailSteps := by
    simp [tailSteps]
  rw [htake_all] at hfull
  have hcost : (scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n) =
      unitaryEquiv (unweightedCostUnitary G γ) (uniformState n) := by
    rw [hfull]
    have hfac := unweightedCostUnitary_eq_list_prod G γ
      ((coversGraph_iff G sched).mp hcov).1 ((coversGraph_iff G sched).mp hcov).2
    rw [hfac, List.map_map]
    rfl
  have hqaoa : (mixerCircuit n β).eval
      ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n)) =
      qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β) := by
    rw [hcost, qaoaAnsatz_one]
  exact ⟨hcost, hqaoa,
    by rw [hqaoa]; exact stateFidelity_self_of_norm_eq_one (norm_qaoaAnsatz G 1 _ _)⟩

end GlobalOptimalityCounterexamples

/-! ### Concrete `C₄` comparison (`main.tex:423`, Figures 3–4) -/

section C4Example

/-- The 2-regular 4-cycle graph `C₄` on `Fin 4` (Figures 2–4, `main.tex:177, 423`). -/
def c4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

/-- Adjacency characterization for `c4Graph`. -/
theorem c4Graph_adj (u v : Fin 4) :
    c4Graph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) := by
  simp only [c4Graph, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    rintro rfl
    fin_cases u <;> simp at h

/-- `c4Graph` is connected. -/
theorem c4Graph_connected : c4Graph.Connected := by
  have h01 : c4Graph.Adj 0 1 := (c4Graph_adj 0 1).mpr (by decide)
  have h12 : c4Graph.Adj 1 2 := (c4Graph_adj 1 2).mpr (by decide)
  have h23 : c4Graph.Adj 2 3 := (c4Graph_adj 2 3).mpr (by decide)
  have hreach0 : ∀ v : Fin 4, c4Graph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- Explicit proper `2`-edge-coloring of `C₄` (alternating edges `{0,1}, {2,3}` and
`{1,2}, {3,0}`), showing edge-coloring depth `2` and `2` optimized edges. -/
def c4EdgeColoring : c4Graph.EdgeColoring (Fin 2) :=
  SimpleGraph.EdgeColoring.mk
    (fun e ↦ if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 0 else 1)
    (by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ x hne hx₁ hx₂
      have hne' : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext h)
      simp only [c4Graph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁.1 with rfl | rfl | rfl | rfl <;>
        rcases he₂.1 with rfl | rfl | rfl | rfl <;>
        fin_cases x <;> simp_all)

/-- DFS schedule for `C₄` starting at vertex `0`: optimizes `3` edges `(0,1), (1,2), (2,3)`
followed by the unoptimized edge `(3,0)` (`main.tex:423`, Fig. 3(b) & Fig. 4(b)). -/
def c4DfsSchedule : List (EdgeStep 4) :=
  [⟨0, 1, by decide, true⟩, ⟨1, 2, by decide, true⟩,
   ⟨2, 3, by decide, true⟩, ⟨3, 0, by decide, false⟩]

/-- Verification of the `C₄` comparison (`main.tex:388, 423`):
`C₄` has `χ'(C₄) = 2` (edge coloring uses `2` layers and optimizes `2` edges), whereas DFS
optimizes `3` edges via `c4DfsSchedule` under Corollary 1.1 (reducing CNOTs from `8` to `5`). -/
theorem c4_edgeColoring_vs_dfs :
    c4Graph.chromaticIndex = 2 ∧
    (maxColorClass c4EdgeColoring (by decide)).card = 2 ∧
    CoversGraph c4Graph c4DfsSchedule ∧
    IsCorCondValid c4DfsSchedule ∧
    optimizedCount c4DfsSchedule = 3 ∧
    (∀ γ : ℝ, circuitTwoQubitCount (scheduleCircuit (phaseGate (-γ)) c4DfsSchedule) = 5) := by
  classical
  have hnb0 : c4Graph.neighborFinset 0 = {1, 3} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, c4Graph_adj]
    fin_cases v <;> decide
  have hdeg0 : c4Graph.degree 0 = 2 := by
    rw [SimpleGraph.degree, hnb0]
    decide
  have hchi_le : c4Graph.chromaticIndex ≤ 2 :=
    (SimpleGraph.chromaticIndex_le_iff_edgeColorable c4Graph).mpr ⟨c4EdgeColoring⟩
  have hchi_ge : (2 : ℕ∞) ≤ c4Graph.chromaticIndex := by
    have hmax := simpleGraph_maxDegree_le_chromaticIndex c4Graph
    have h2le : 2 ≤ c4Graph.maxDegree := hdeg0 ▸ c4Graph.degree_le_maxDegree 0
    exact le_trans (Nat.cast_le.mpr h2le) hmax
  have hchi : c4Graph.chromaticIndex = 2 := le_antisymm hchi_le hchi_ge
  have hcov : CoversGraph c4Graph c4DfsSchedule := by
    rw [coversGraph_iff]
    simp only [c4DfsSchedule, List.map_cons, List.map_nil, EdgeStep.sym2_eq]
    refine ⟨by decide, fun e ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, c4Graph_adj, List.mem_cons, List.not_mem_nil, or_false]
  have hedge4 : c4Graph.edgeFinset.card = 4 := by
    obtain ⟨hnodup_c, hiff_c⟩ := (coversGraph_iff c4Graph c4DfsSchedule).mp hcov
    have hfin : c4Graph.edgeFinset = (c4DfsSchedule.map EdgeStep.sym2).toFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset, hiff_c e]
    rw [hfin, List.toFinset_card_of_nodup hnodup_c, List.length_map]
    rfl
  have hmax_col : (maxColorClass c4EdgeColoring (by decide)).card = 2 := by
    have hup := card_maxColorClass_le_half c4EdgeColoring (by decide)
    have hlo := (edge_coloring_lower_bound c4EdgeColoring (by decide)).1
    rw [hedge4] at hlo
    simp at hup
    omega
  have hval : IsCorCondValid c4DfsSchedule := by
    rw [isCorCondValid_iff]
    intro i hi hopt j hj
    simp only [c4DfsSchedule, List.length_cons, List.length_nil] at hi
    interval_cases i <;> interval_cases j <;> simp_all [c4DfsSchedule]
  have hopt : optimizedCount c4DfsSchedule = 3 := by
    simp [c4DfsSchedule, optimizedCount_cons, optimizedCount_nil]
  refine ⟨hchi, hmax_col, hcov, hval, hopt, fun γ ↦ ?_⟩
  rw [circuitTwoQubitCount_scheduleCircuit_eq, hopt]
  rfl

end C4Example

end Papers.arxiv_2106_02812
