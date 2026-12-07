module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Xu, Joel Vaughan, Jie Chen, Aijun
   Zhang, Agus Sudjianto, "Traversing the Local Polytopes of ReLU Neural Networks: A Unified
   Approach for Network Verification", arXiv:2111.08922 (v2), https://arxiv.org/abs/2111.08922.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08922.LocalPolytopes

/-!
# Polytope Traversal for One-Hidden-Layer and Multilayer ReLU Networks (`arXiv:2111.08922`, §4)

Formalizes Section 4 and the Appendix proof of Theorem 1 of Xu, Vaughan, Chen, Zhang, and
Sudjianto (*Traversing the Local Polytopes of ReLU Neural Networks: A Unified Approach for
Network Verification*, `arXiv:2111.08922v2`):

- **One-hidden-layer BFS traversal (§4.1 & Appendix)**:
  - Explicit FIFO queue `Q`, visited polytope set `S_R`, and checked activation-code hash set
    `S_c` (`algo1Traverse`, `algo1Checked`) faithfully modeling Algorithm 1 (`algo:traverseI`),
    with termination bound `2 * (2 ^ M - checked.card) + queue.length`, structural invariants on
    `algo1Checked`, and exact agreement with `Optimization.bfsTraverseHalfspaces`.
  - Appendix simultaneous `K`-bit redundancy and hyperplane-crossing contradiction proof
    (`eq:connected_proof`): individual inequality redundancy from empty flipped polytopes,
    simultaneous constraint removal when all flipped sets in `K` are empty, union inclusion for
    codes agreeing outside `K`, contradiction against nonempty target polytopes, existence of a
    one-adjacent step strictly closer in Hamming distance, and full one-adjacent connectivity.
  - Theorem 1 (`them:traverseI`): non-empty polytope thoroughness (`algo1_covers_all_nonempty`),
    ambient point coverage (`algo1_point_coverage`), and `2 ^ M` cardinality bounds on both
    visited and checked code sets.
- **Bounded polytope traversal with hyperplane pre-screening (§4.2)**:
  - Hyperplane pre-screening `oneHiddenPrescreen` (`algo:prescreening`), FIFO bounded traversal
    `algo1BoundedTraverse` / `algo1BoundedChecked` flipping only pre-screened hyperplanes,
    exact agreement with `Optimization.bfsTraverseHalfspaces`, convex-domain thoroughness, point
    coverage, closed hypercube specialization, and `2 ^ |T|` complexity bound.
- **Hierarchical polytope traversal for multilayer ReLU networks (§4.3)**:
  - Prefix-passing hierarchical BFS `algo3HierarchicalTraverse` invoking `algo1BoundedTraverse`
    at each hidden layer, Theorem 2 (`them:hierarchical_traverse`: `algo3_covers_all_nonempty`
    and `algo3_point_coverage`), and exact agreement with `Optimization.hierarchicalTraverse`.

## Source correspondence

- `main.tex` (`arXiv:2111.08922v2`):
  - §4.1 (``, Algorithm 1 ``, Theorem 1
    ``, lines 315–360): `algo1Traverse`, `algo1Checked`,
    `algo1Traverse_eq_bfsTraverseHalfspaces`, `algo1_visited_subset_checked`,
    `algo1_checked_iff_visited_or_empty`, `algo1_neighbors_checked`,
    `algo1_covers_all_nonempty`, `algo1_point_coverage`, `card_algo1Traverse_le`,
    `card_algo1Checked_le`.
  - Appendix (``, lines 615–642):
    `oneHidden_redundant_of_flipped_empty_on`, `oneHiddenPolytope_eq_without_flipped_empty`,
    `oneHiddenPolytope_union_subset_relaxed`, `not_all_flipped_empty_of_nonempty`,
    `oneHidden_exists_oneAdjacent_closer`, `oneHidden_reachable_oneAdjacent`.
  - §4.2 (``, Algorithm 2 ``,
    lines 362–389): `oneHiddenPrescreen`, `algo1BoundedTraverse`, `algo1BoundedChecked`,
    `algo1BoundedTraverse_eq_bfsTraverseHalfspaces`, `algo1Bounded_covers_all_nonempty`,
    `algo1Bounded_point_coverage`, `algo1Hypercube_covers_all_nonempty`,
    `algo1Hypercube_point_coverage`, `card_algo1BoundedTraverse_le`.
  - §4.3 (``, Algorithm 3
    ``, Theorem 2 ``,
    lines 390–460): `algo3HierarchicalTraverse`,
    `algo3HierarchicalTraverse_eq_hierarchicalTraverse`, `algo3_covers_all_nonempty`,
    `algo3_point_coverage`, `literalAlgo3Traverse`,
    `exists_literalAlgo3_misses_nonempty_polytope`.

## Formalization Notes

- **Algorithm 3 line 4 (`main.tex:417`)**: In the literal pseudocode of
  `HIERARCHICAL_TRAVERSE(x, l)`, recursive calls at level `l + 1` recompute the activation prefix
  `c := C(x̂)` from the witness point `x̂ ∈ R_{ĉ} ∩ B^{l-1}` via `encodeReluPrefix` rather than
  retaining the caller's prefix `p^{1:l}`. Whenever `x̂` lies on a shared level-`l` hyperplane
  where `encodeReluPrefix` tie-breaks `0 ≤ 0` to `true`, `C(x̂)` switches to a different level-`l`
  parent polytope and fails to traverse valid level-`L` child polytopes (demonstrated on a
  concrete `P = 1, L = 2` network in `exists_literalAlgo3_misses_nonempty_polytope`). Retaining
  the active prefix (`algo3HierarchicalTraverse`) restores Theorem 2 unconditionally.
-/

open Matrix Set PaperLib

namespace Papers.arxiv_2111_08922

section ExplicitQueueBFS

/-- Inner candidate-flipping loop over a list of hyperplane indices `cands`, maintaining the FIFO
queue, visited code set, and checked code hash set. -/
private noncomputable def bfsQueueStep {M : ℕ} (feas : (Fin M → Bool) → Prop)
    (c : Fin M → Bool) :
    List (Fin M) → List (Fin M → Bool) → Finset (Fin M → Bool) → Finset (Fin M → Bool) →
      List (Fin M → Bool) × Finset (Fin M → Bool) × Finset (Fin M → Bool)
  | [], q, vis, chk => (q, vis, chk)
  | m :: ms, q, vis, chk =>
    by
      classical
      let c' := Optimization.flipBit c m
      exact if c' ∈ chk then
        bfsQueueStep feas c ms q vis chk
      else
        let chk' := insert c' chk
        if feas c' then
          bfsQueueStep feas c ms (q ++ [c']) (insert c' vis) chk'
        else
          bfsQueueStep feas c ms q vis chk'

private lemma card_bool_vec (M : ℕ) : Fintype.card (Fin M → Bool) = 2 ^ M := by
  simp

private lemma bfsQueueStep_progress {M : ℕ} (feas : (Fin M → Bool) → Prop)
    (c : Fin M → Bool) (ms : List (Fin M)) (q : List (Fin M → Bool))
    (vis chk : Finset (Fin M → Bool)) :
    let res := bfsQueueStep feas c ms q vis chk
    chk ⊆ res.2.2 ∧
    vis ⊆ res.2.1 ∧
    res.1.length + chk.card ≤ q.length + res.2.2.card := by
  induction ms generalizing q vis chk with
  | nil =>
    simp [bfsQueueStep]
  | cons m ms ih =>
    classical
    simp only [bfsQueueStep]
    set c' := Optimization.flipBit c m
    by_cases hmem : c' ∈ chk
    · simp only [hmem, ↓reduceIte]
      exact ih q vis chk
    · simp only [hmem, ↓reduceIte]
      have hcard_ins : (insert c' chk).card = chk.card + 1 :=
        Finset.card_insert_of_notMem hmem
      by_cases hf : feas c'
      · simp only [hf, ↓reduceIte]
        obtain ⟨hchk, hvis, hlen⟩ := ih (q ++ [c']) (insert c' vis) (insert c' chk)
        refine ⟨(Finset.subset_insert c' chk).trans hchk,
          (Finset.subset_insert c' vis).trans hvis, ?_⟩
        rw [List.length_append, List.length_singleton, hcard_ins] at hlen
        omega
      · simp only [hf, ↓reduceIte]
        obtain ⟨hchk, hvis, hlen⟩ := ih q vis (insert c' chk)
        refine ⟨(Finset.subset_insert c' chk).trans hchk, hvis, ?_⟩
        rw [hcard_ins] at hlen
        omega

/-- Outer while-queue BFS loop returning `(visited, checked)` with explicit FIFO queue and checked
hash set. -/
private noncomputable def bfsQueueLoop {M : ℕ} (cands : List (Fin M))
    (feas : (Fin M → Bool) → Prop) (q : List (Fin M → Bool))
    (vis chk : Finset (Fin M → Bool)) :
    Finset (Fin M → Bool) × Finset (Fin M → Bool) :=
  match q with
  | [] => (vis, chk)
  | c :: rest =>
    let step := bfsQueueStep feas c cands rest vis chk
    bfsQueueLoop cands feas step.1 step.2.1 step.2.2
termination_by 2 * (2 ^ M - chk.card) + q.length
decreasing_by
  obtain ⟨_, _, hlen⟩ := bfsQueueStep_progress feas c cands rest vis chk
  have hchk_le : (bfsQueueStep feas c cands rest vis chk).2.2.card ≤ 2 ^ M := by
    rw [← card_bool_vec M]
    exact Finset.card_le_univ _
  have hchk_sub := (bfsQueueStep_progress feas c cands rest vis chk).1
  have hchk_mono : chk.card ≤ (bfsQueueStep feas c cands rest vis chk).2.2.card :=
    Finset.card_le_card hchk_sub
  simp only [List.length_cons]
  omega

private def IsQueueInv {M : ℕ} (cands : List (Fin M)) (feas : (Fin M → Bool) → Prop)
    (c₀ : Fin M → Bool) (q : List (Fin M → Bool))
    (vis chk : Finset (Fin M → Bool)) : Prop :=
  q.Nodup ∧
  vis ⊆ chk ∧
  (∀ x ∈ q, x ∈ vis) ∧
  c₀ ∈ vis ∧
  (∀ x ∈ chk, feas x → x ∈ vis) ∧
  (∀ x ∈ vis, x = c₀ ∨ feas x) ∧
  (∀ x ∈ chk, x ∈ vis ∨ ¬ feas x) ∧
  (∀ x ∈ vis,
    Relation.ReflTransGen (fun u v ↦ ∃ m ∈ cands, v = Optimization.flipBit u m ∧ feas v) c₀ x) ∧
  (∀ x ∈ vis, x ∉ q → ∀ m ∈ cands, Optimization.flipBit x m ∈ chk)

private lemma bfsQueueStep_preserves {M : ℕ} (cands : List (Fin M))
    (feas : (Fin M → Bool) → Prop) (c₀ c : Fin M → Bool)
    (hc_vis_init : Relation.ReflTransGen
      (fun u v ↦ ∃ m ∈ cands, v = Optimization.flipBit u m ∧ feas v) c₀ c)
    (ms : List (Fin M)) (hms : ∀ m ∈ ms, m ∈ cands)
    (q : List (Fin M → Bool)) (vis chk : Finset (Fin M → Bool))
    (h_nodup : q.Nodup) (h_vis_chk : vis ⊆ chk) (h_q_vis : ∀ x ∈ q, x ∈ vis)
    (h_c0 : c₀ ∈ vis) (h_cfv : ∀ x ∈ chk, feas x → x ∈ vis)
    (h_vfi : ∀ x ∈ vis, x = c₀ ∨ feas x)
    (h_reach : ∀ x ∈ vis,
      Relation.ReflTransGen (fun u v ↦ ∃ m ∈ cands, v = Optimization.flipBit u m ∧ feas v) c₀ x)
    (hc_chk : c ∈ chk) (hc_not_q : c ∉ q) :
    let res := bfsQueueStep feas c ms q vis chk
    res.1.Nodup ∧
    res.2.1 ⊆ res.2.2 ∧
    (∀ x ∈ res.1, x ∈ res.2.1) ∧
    c₀ ∈ res.2.1 ∧
    (∀ x ∈ res.2.2, feas x → x ∈ res.2.1) ∧
    (∀ x ∈ res.2.1, x = c₀ ∨ feas x) ∧
    (∀ x ∈ res.2.1,
      Relation.ReflTransGen (fun u v ↦ ∃ m ∈ cands, v = Optimization.flipBit u m ∧ feas v) c₀ x) ∧
    c ∉ res.1 ∧
    (∀ x ∈ res.2.1, x ∉ res.1 → x ∈ vis ∧ x ∉ q) ∧
    (∀ m ∈ ms, Optimization.flipBit c m ∈ res.2.2) := by
  induction ms generalizing q vis chk with
  | nil =>
    refine ⟨h_nodup, h_vis_chk, h_q_vis, h_c0, h_cfv, h_vfi, h_reach, hc_not_q, ?_, ?_⟩
    · intro x hx hxq; exact ⟨hx, hxq⟩
    · intro m hm; cases hm
  | cons m ms ih =>
    classical
    simp only [bfsQueueStep]
    set c' := Optimization.flipBit c m
    have hm_cands : m ∈ cands := hms m List.mem_cons_self
    have hms_sub : ∀ k ∈ ms, k ∈ cands := fun k hk ↦ hms k (List.mem_cons_of_mem m hk)
    by_cases hmem : c' ∈ chk
    · simp only [hmem, ↓reduceIte]
      obtain ⟨hn, hvc, hqv, hc0', hcfv', hvfi', hr', hcnq, hold, hall⟩ :=
        ih hms_sub q vis chk h_nodup h_vis_chk h_q_vis h_c0 h_cfv h_vfi h_reach hc_chk hc_not_q
      refine ⟨hn, hvc, hqv, hc0', hcfv', hvfi', hr', hcnq, hold, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hkms
      · exact (bfsQueueStep_progress feas c ms q vis chk).1 hmem
      · exact hall k hkms
    · simp only [hmem, ↓reduceIte]
      have hc'_ne_c : c' ≠ c := fun heq ↦ hmem (heq ▸ hc_chk)
      have hc'_not_q : c' ∉ q := fun hq ↦ hmem (h_vis_chk (h_q_vis c' hq))
      by_cases hf : feas c'
      · simp only [hf, ↓reduceIte]
        have h_nodup1 : (q ++ [c']).Nodup :=
          List.Nodup.append h_nodup (List.nodup_singleton c')
            (fun x hx hxc' ↦ hc'_not_q ((List.mem_singleton.mp hxc') ▸ hx))
        have h_vis_chk1 : insert c' vis ⊆ insert c' chk :=
          Finset.insert_subset_insert c' h_vis_chk
        have h_q_vis1 : ∀ x ∈ q ++ [c'], x ∈ insert c' vis := by
          intro x hx
          rcases List.mem_append.mp hx with hxq | hxc'
          · exact Finset.mem_insert_of_mem (h_q_vis x hxq)
          · rw [List.mem_singleton.mp hxc']
            exact Finset.mem_insert_self c' vis
        have h_c01 : c₀ ∈ insert c' vis := Finset.mem_insert_of_mem h_c0
        have h_cfv1 : ∀ x ∈ insert c' chk, feas x → x ∈ insert c' vis := by
          intro x hx hfx
          rcases Finset.mem_insert.mp hx with rfl | hxchk
          · exact Finset.mem_insert_self c' vis
          · exact Finset.mem_insert_of_mem (h_cfv x hxchk hfx)
        have h_vfi1 : ∀ x ∈ insert c' vis, x = c₀ ∨ feas x := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxvis
          · exact Or.inr hf
          · exact h_vfi x hxvis
        have h_reach1 : ∀ x ∈ insert c' vis,
            Relation.ReflTransGen
              (fun u v ↦ ∃ k ∈ cands, v = Optimization.flipBit u k ∧ feas v) c₀ x := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxvis
          · exact Relation.ReflTransGen.tail hc_vis_init ⟨m, hm_cands, rfl, hf⟩
          · exact h_reach x hxvis
        have hc_chk1 : c ∈ insert c' chk := Finset.mem_insert_of_mem hc_chk
        have hc_not_q1 : c ∉ q ++ [c'] := by
          intro hcq
          rcases List.mem_append.mp hcq with hcq | hcc'
          · exact hc_not_q hcq
          · exact hc'_ne_c (List.mem_singleton.mp hcc').symm
        obtain ⟨hn, hvc, hqv, hc0', hcfv', hvfi', hr', hcnq, hold, hall⟩ :=
          ih hms_sub (q ++ [c']) (insert c' vis) (insert c' chk)
            h_nodup1 h_vis_chk1 h_q_vis1 h_c01 h_cfv1 h_vfi1 h_reach1 hc_chk1 hc_not_q1
        refine ⟨hn, hvc, hqv, hc0', hcfv', hvfi', hr', hcnq, ?_, ?_⟩
        · intro x hx hxq
          obtain ⟨hx1, hxq1⟩ := hold x hx hxq
          have hne_xc' : x ≠ c' := fun h ↦
            hxq1 (List.mem_append_right q (List.mem_singleton.mpr h))
          rcases Finset.mem_insert.mp hx1 with rfl | hxv
          · exact absurd rfl hne_xc'
          · exact ⟨hxv, fun hxm ↦ hxq1 (List.mem_append_left [c'] hxm)⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hkms
          · exact (bfsQueueStep_progress feas c ms (q ++ [c']) (insert c' vis)
              (insert c' chk)).1 (Finset.mem_insert_self c' chk)
          · exact hall k hkms
      · simp only [hf, ↓reduceIte]
        have h_vis_chk1 : vis ⊆ insert c' chk :=
          h_vis_chk.trans (Finset.subset_insert c' chk)
        have h_cfv1 : ∀ x ∈ insert c' chk, feas x → x ∈ vis := by
          intro x hx hfx
          rcases Finset.mem_insert.mp hx with rfl | hxchk
          · exact absurd hfx hf
          · exact h_cfv x hxchk hfx
        have hc_chk1 : c ∈ insert c' chk := Finset.mem_insert_of_mem hc_chk
        obtain ⟨hn, hvc, hqv, hc0', hcfv', hvfi', hr', hcnq, hold, hall⟩ :=
          ih hms_sub q vis (insert c' chk)
            h_nodup h_vis_chk1 h_q_vis h_c0 h_cfv1 h_vfi h_reach hc_chk1 hc_not_q
        refine ⟨hn, hvc, hqv, hc0', hcfv', hvfi', hr', hcnq, hold, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hkms
        · exact (bfsQueueStep_progress feas c ms q vis (insert c' chk)).1
            (Finset.mem_insert_self c' chk)
        · exact hall k hkms

private lemma bfsQueueLoop_spec {M : ℕ} (cands : List (Fin M))
    (feas : (Fin M → Bool) → Prop) (c₀ : Fin M → Bool)
    (q : List (Fin M → Bool)) (vis chk : Finset (Fin M → Bool))
    (hinv : IsQueueInv cands feas c₀ q vis chk) :
    let res := bfsQueueLoop cands feas q vis chk
    res.1 ⊆ res.2 ∧
    c₀ ∈ res.1 ∧
    (∀ x ∈ res.2, feas x → x ∈ res.1) ∧
    (∀ x ∈ res.1, x = c₀ ∨ feas x) ∧
    (∀ x ∈ res.2, x ∈ res.1 ∨ ¬ feas x) ∧
    (∀ x ∈ res.1,
      Relation.ReflTransGen (fun u v ↦ ∃ m ∈ cands, v = Optimization.flipBit u m ∧ feas v) c₀ x) ∧
    (∀ x ∈ res.1, ∀ m ∈ cands, Optimization.flipBit x m ∈ res.2) := by
  match q with
  | [] =>
    rcases hinv with ⟨_, hvis_chk, _, hc0_vis, hcfv, hvfi, hcev, hvreach, hpop⟩
    rw [bfsQueueLoop]
    refine ⟨hvis_chk, hc0_vis, hcfv, hvfi, hcev, hvreach, ?_⟩
    intro x hx m hm
    exact hpop x hx List.not_mem_nil m hm
  | c :: rest =>
    rcases hinv with ⟨hnodup, hvis_chk, hq_vis, hc0_vis, hcfv, hvfi, _, hvreach, hpop⟩
    rw [bfsQueueLoop]
    have hc_vis : c ∈ vis := hq_vis c List.mem_cons_self
    have hc_chk : c ∈ chk := hvis_chk hc_vis
    have hc_reach := hvreach c hc_vis
    obtain ⟨hc_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hrest_vis : ∀ x ∈ rest, x ∈ vis :=
      fun x hx ↦ hq_vis x (List.mem_cons_of_mem c hx)
    obtain ⟨hn, hvc, hqv, hc0', hcfv', hvfi', hr', hcnq, hold, hall⟩ :=
      bfsQueueStep_preserves cands feas c₀ c hc_reach cands (fun _ h ↦ h)
        rest vis chk hrest_nodup hvis_chk hrest_vis hc0_vis
        hcfv hvfi hvreach hc_chk hc_not_rest
    set step := bfsQueueStep feas c cands rest vis chk
    have hinv' : IsQueueInv cands feas c₀ step.1 step.2.1 step.2.2 := by
      refine ⟨hn, hvc, hqv, hc0', hcfv', hvfi', ?_, hr', ?_⟩
      · intro x hx
        by_cases hfx : feas x
        · exact Or.inl (hcfv' x hx hfx)
        · exact Or.inr hfx
      · intro x hx hxq m hm
        by_cases hxc : x = c
        · subst hxc
          exact hall m hm
        · obtain ⟨hx_vis, hx_nrest⟩ := hold x hx hxq
          have hx_nq0 : x ∉ c :: rest := by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hxr
            · exact hxc rfl
            · exact hx_nrest hxr
          exact (bfsQueueStep_progress feas c cands rest vis chk).1
            (hpop x hx_vis hx_nq0 m hm)
    exact bfsQueueLoop_spec cands feas c₀ step.1 step.2.1 step.2.2 hinv'
termination_by 2 * (2 ^ M - chk.card) + q.length
decreasing_by
  obtain ⟨hsub, _, hlen⟩ := bfsQueueStep_progress feas c cands rest vis chk
  have hchk_le : (bfsQueueStep feas c cands rest vis chk).2.2.card ≤ 2 ^ M := by
    rw [← card_bool_vec M]
    exact Finset.card_le_univ _
  have hchk_mono : chk.card ≤ (bfsQueueStep feas c cands rest vis chk).2.2.card :=
    Finset.card_le_card hsub
  simp only [List.length_cons]
  omega

private lemma bfsQueueLoop_init_eq_bfsTraverse {M : ℕ} (cands : List (Fin M))
    (feas : (Fin M → Bool) → Prop) (c₀ : Fin M → Bool) :
    (bfsQueueLoop cands feas [c₀] {c₀} {c₀}).1 =
      Optimization.bfsTraverse
        (fun u v ↦ ∃ m ∈ cands, v = Optimization.flipBit u m ∧ feas v) c₀ := by
  classical
  have hinit : IsQueueInv cands feas c₀ [c₀] {c₀} {c₀} := by
    refine ⟨List.nodup_singleton c₀, Subset.rfl, ?_, Finset.mem_singleton_self c₀, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro x hx; simpa using hx
    · intro x hx _; exact hx
    · intro x hx; exact Or.inl (Finset.mem_singleton.mp hx)
    · intro x hx; exact Or.inl hx
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
    · intro x hx hnq
      exfalso
      exact hnq (List.mem_singleton.mpr (Finset.mem_singleton.mp hx))
  obtain ⟨_, hc0, hcfv, _, _, hreach, hclosed⟩ :=
    bfsQueueLoop_spec cands feas c₀ [c₀] {c₀} {c₀} hinit
  ext y
  rw [Optimization.mem_bfsTraverse_iff]
  refine ⟨hreach y, fun hr ↦ ?_⟩
  induction hr with
  | refl => exact hc0
  | @tail u v _ huv ih =>
    rcases huv with ⟨m, hm, rfl, hfv⟩
    exact hcfv _ (hclosed u ih m hm) hfv

end ExplicitQueueBFS

section OneHiddenTraversal

/-- Visited activation-code set returned by the unbounded FIFO queue traversal for a
one-hidden-layer ReLU network `(W, b)` initialized at `x₀`. -/
public noncomputable def algo1Traverse {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (x₀ : Fin P → ℝ) : Finset (Fin M → Bool) :=
  let c₀ := oneHiddenCode W b x₀
  (bfsQueueLoop (List.finRange M) (fun c' ↦ (oneHiddenPolytope W b c').Nonempty)
    [c₀] {c₀} {c₀}).1

/-- Checked activation-code hash set accumulated during the unbounded FIFO queue traversal for a
one-hidden-layer ReLU network `(W, b)` initialized at `x₀`. -/
public noncomputable def algo1Checked {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (x₀ : Fin P → ℝ) : Finset (Fin M → Bool) :=
  let c₀ := oneHiddenCode W b x₀
  (bfsQueueLoop (List.finRange M) (fun c' ↦ (oneHiddenPolytope W b c').Nonempty)
    [c₀] {c₀} {c₀}).2

private lemma algo1_init_inv {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (x₀ : Fin P → ℝ) :
    let c₀ := oneHiddenCode W b x₀
    IsQueueInv (List.finRange M) (fun c' ↦ (oneHiddenPolytope W b c').Nonempty) c₀
      [c₀] {c₀} {c₀} := by
  intro c₀
  refine ⟨List.nodup_singleton c₀, Subset.rfl, ?_, Finset.mem_singleton_self c₀, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro x hx; simpa using hx
  · intro x hx _; exact hx
  · intro x hx; exact Or.inl (Finset.mem_singleton.mp hx)
  · intro x hx; exact Or.inl hx
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
  · intro x hx hnq
    exfalso
    exact hnq (List.mem_singleton.mpr (Finset.mem_singleton.mp hx))

/-- Every visited code in `algo1Traverse W b x₀` belongs to `algo1Checked W b x₀` and cuts out a
nonempty local polytope. -/
public theorem algo1_visited_subset_checked {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x₀ : Fin P → ℝ) :
    algo1Traverse W b x₀ ⊆ algo1Checked W b x₀ ∧
    ∀ c ∈ algo1Traverse W b x₀, (oneHiddenPolytope W b c).Nonempty := by
  obtain ⟨hsub, _, _, hvfi, _, _, _⟩ :=
    bfsQueueLoop_spec (List.finRange M) (fun c' ↦ (oneHiddenPolytope W b c').Nonempty)
      (oneHiddenCode W b x₀) [oneHiddenCode W b x₀] {oneHiddenCode W b x₀}
      {oneHiddenCode W b x₀} (algo1_init_inv W b x₀)
  refine ⟨hsub, fun c hc ↦ ?_⟩
  rcases hvfi c hc with rfl | hne
  · exact ⟨x₀, mem_oneHiddenPolytope_oneHiddenCode W b x₀⟩
  · exact hne

/-- Every checked code in `algo1Checked W b x₀` is visited if and only if its local polytope is
nonempty. -/
public theorem algo1_checked_iff_visited_or_empty {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x₀ : Fin P → ℝ) {c : Fin M → Bool} (hc : c ∈ algo1Checked W b x₀) :
    c ∈ algo1Traverse W b x₀ ↔ (oneHiddenPolytope W b c).Nonempty := by
  obtain ⟨_, _, hcfv, _, _, _, _⟩ :=
    bfsQueueLoop_spec (List.finRange M) (fun c' ↦ (oneHiddenPolytope W b c').Nonempty)
      (oneHiddenCode W b x₀) [oneHiddenCode W b x₀] {oneHiddenCode W b x₀}
      {oneHiddenCode W b x₀} (algo1_init_inv W b x₀)
  exact ⟨fun hvis ↦ (algo1_visited_subset_checked W b x₀).2 c hvis, hcfv c hc⟩

/-- Every single-bit flip of any visited code in `algo1Traverse W b x₀` has been recorded in the
checked hash set `algo1Checked W b x₀`. -/
public theorem algo1_neighbors_checked {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x₀ : Fin P → ℝ) {c : Fin M → Bool} (hc : c ∈ algo1Traverse W b x₀)
    (m : Fin M) :
    Optimization.flipBit c m ∈ algo1Checked W b x₀ := by
  obtain ⟨_, _, _, _, _, _, hclosed⟩ :=
    bfsQueueLoop_spec (List.finRange M) (fun c' ↦ (oneHiddenPolytope W b c').Nonempty)
      (oneHiddenCode W b x₀) [oneHiddenCode W b x₀] {oneHiddenCode W b x₀}
      {oneHiddenCode W b x₀} (algo1_init_inv W b x₀)
  exact hclosed c hc m (List.mem_finRange m)

/-- Exact agreement between `algo1Traverse W b x₀` and
`Optimization.bfsTraverseHalfspaces (fun m ↦ W m) b univ x₀`. -/
public theorem algo1Traverse_eq_bfsTraverseHalfspaces {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x₀ : Fin P → ℝ) :
    algo1Traverse W b x₀ = Optimization.bfsTraverseHalfspaces (fun m ↦ W m) b univ x₀ := by
  change (bfsQueueLoop (List.finRange M) (fun c' ↦ (oneHiddenPolytope W b c').Nonempty)
    [oneHiddenCode W b x₀] {oneHiddenCode W b x₀} {oneHiddenCode W b x₀}).1 = _
  rw [bfsQueueLoop_init_eq_bfsTraverse, Optimization.bfsTraverseHalfspaces_def, oneHiddenCode_def]
  ext y
  simp only [Optimization.mem_bfsTraverse_iff]
  let step1 : (Fin M → Bool) → (Fin M → Bool) → Prop :=
    fun u v ↦ ∃ m ∈ List.finRange M,
      v = Optimization.flipBit u m ∧ (oneHiddenPolytope W b v).Nonempty
  let step2 : (Fin M → Bool) → (Fin M → Bool) → Prop :=
    fun u v ↦ ∃ m ∈ Optimization.prescreenHyperplanes (fun m ↦ W m) b univ,
      v = Optimization.flipBit u m ∧
      (univ ∩ Optimization.signPolytope (fun m ↦ W m) b v).Nonempty
  have hc0_ne :
      (univ ∩ Optimization.signPolytope (fun m ↦ W m) b
        (Optimization.encodeHalfspaces (fun m ↦ W m) b x₀)).Nonempty :=
    ⟨x₀, mem_univ x₀, Optimization.mem_signPolytope_encodeHalfspaces (fun m ↦ W m) b x₀⟩
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · have hboth : (univ ∩ Optimization.signPolytope (fun m ↦ W m) b y).Nonempty ∧
        Relation.ReflTransGen step2 (Optimization.encodeHalfspaces (fun m ↦ W m) b x₀) y := by
      induction hr with
      | refl => exact ⟨hc0_ne, Relation.ReflTransGen.refl⟩
      | @tail u v _ huv ih =>
        rcases huv with ⟨m, _, rfl, hfv⟩
        rw [oneHiddenPolytope_def] at hfv
        have hfv_univ : (univ ∩ Optimization.signPolytope (fun m ↦ W m) b
            (Optimization.flipBit u m)).Nonempty := by
          rcases hfv with ⟨z, hz⟩
          exact ⟨z, mem_univ z, hz⟩
        have hadj : Optimization.IsOneAdjacentIn (fun m ↦ W m) b univ u
            (Optimization.flipBit u m) := by
          rw [Optimization.isOneAdjacentIn_iff]
          exact ⟨ih.1, hfv_univ, m, rfl⟩
        have hm_pre := Optimization.mem_prescreenHyperplanes_of_oneAdjacentIn hadj
        exact ⟨hfv_univ, Relation.ReflTransGen.tail ih.2 ⟨m, hm_pre, rfl, hfv_univ⟩⟩
    exact hboth.2
  · induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      rcases huv with ⟨m, _, rfl, hfv⟩
      rw [univ_inter, ← oneHiddenPolytope_def] at hfv
      exact Relation.ReflTransGen.tail ih ⟨m, List.mem_finRange m, rfl, hfv⟩

end OneHiddenTraversal

section AppendixConnectivityProof

/-- If flipping every bit `m ∈ K` yields an empty polytope, then every inequality `m ∈ K` is
redundant in `oneHiddenPolytope W b c`. -/
public theorem oneHidden_redundant_of_flipped_empty_on {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (c : Fin M → Bool) (K : Finset (Fin M))
    (hempty : ∀ m ∈ K, oneHiddenPolytope W b (Optimization.flipBit c m) = ∅) :
    ∀ m ∈ K, Optimization.IsRedundantIneq (Optimization.signedAffine (fun i ↦ W i) b c) m := by
  intro m hm
  refine redundantIneq_of_flipped_empty _ m ?_
  rw [← flippedIneqSet_def, flippedIneqSet_signedAffine_eq, ← oneHiddenPolytope_def]
  exact hempty m hm

/-- Simultaneous constraint removal: if `oneHiddenPolytope W b c` is nonempty and flipping every
bit `m ∈ K` yields an empty polytope, removing all inequalities `m ∈ K` simultaneously leaves
`oneHiddenPolytope W b c` unchanged. -/
public theorem oneHiddenPolytope_eq_without_flipped_empty {P M : ℕ}
    (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ) (c : Fin M → Bool) (K : Finset (Fin M))
    (hc : (oneHiddenPolytope W b c).Nonempty)
    (hempty : ∀ m ∈ K, oneHiddenPolytope W b (Optimization.flipBit c m) = ∅) :
    oneHiddenPolytope W b c =
      {x | ∀ m, m ∉ K → Optimization.signedAffine (fun i ↦ W i) b c m x ≤ 0} := by
  rcases hc with ⟨x₀, hx₀⟩
  rw [oneHiddenPolytope_def] at hx₀ ⊢
  ext y
  simp only [Optimization.mem_signPolytope_iff, mem_ofPred_eq]
  refine ⟨fun hy m _ ↦ hy m, fun hy ↦ ?_⟩
  have hx₀_strict : ∀ m ∈ K, Optimization.signedAffine (fun i ↦ W i) b c m x₀ < 0 := by
    intro m hm
    by_contra! hge
    have hmem : x₀ ∈ flippedIneqSet (Optimization.signedAffine (fun i ↦ W i) b c) m := by
      rw [mem_flippedIneqSet_iff]
      exact ⟨fun k _ ↦ hx₀ k, hge⟩
    rw [flippedIneqSet_signedAffine_eq, ← oneHiddenPolytope_def, hempty m hm] at hmem
    exact hmem
  by_contra hnot
  push Not at hnot
  let Kpos : Finset (Fin M) :=
    K.filter fun m ↦ 0 < Optimization.signedAffine (fun i ↦ W i) b c m y
  have hKpos_ne : Kpos.Nonempty := by
    rcases hnot with ⟨m₀, hm₀_pos⟩
    have hm₀K : m₀ ∈ K := by
      by_contra hm₀nK
      linarith [hy m₀ hm₀nK]
    exact ⟨m₀, Finset.mem_filter.mpr ⟨hm₀K, hm₀_pos⟩⟩
  let ratio : Fin M → ℝ := fun m ↦
    (- Optimization.signedAffine (fun i ↦ W i) b c m x₀) /
      (Optimization.signedAffine (fun i ↦ W i) b c m y -
        Optimization.signedAffine (fun i ↦ W i) b c m x₀)
  obtain ⟨mStar, hmStar_mem, hmStar_min⟩ := Finset.exists_min_image Kpos ratio hKpos_ne
  obtain ⟨hmStarK, hmStar_pos⟩ := Finset.mem_filter.mp hmStar_mem
  have hmStar_x₀ := hx₀_strict mStar hmStarK
  set t := ratio mStar
  have hden_star : 0 < Optimization.signedAffine (fun i ↦ W i) b c mStar y -
      Optimization.signedAffine (fun i ↦ W i) b c mStar x₀ := by linarith
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hmStar_x₀) hden_star
  have ht_le_one : t ≤ 1 := by
    rw [div_le_one hden_star]
    linarith
  let z : Fin P → ℝ := (1 - t) • x₀ + t • y
  have hz_flip : z ∈ flippedIneqSet (Optimization.signedAffine (fun i ↦ W i) b c) mStar := by
    rw [mem_flippedIneqSet_iff]
    refine ⟨fun k _ ↦ ?_, ?_⟩
    · rw [Optimization.signedAffine_convex_combo (fun i ↦ W i) b c k t x₀ y]
      by_cases hkK : k ∈ K
      · by_cases hky : 0 < Optimization.signedAffine (fun i ↦ W i) b c k y
        · have hk_pos : k ∈ Kpos := Finset.mem_filter.mpr ⟨hkK, hky⟩
          have hle_r : t ≤ ratio k := hmStar_min k hk_pos
          have hk_x₀ := hx₀_strict k hkK
          have hden_k : 0 < Optimization.signedAffine (fun i ↦ W i) b c k y -
              Optimization.signedAffine (fun i ↦ W i) b c k x₀ := by linarith
          have hmul : t * (Optimization.signedAffine (fun i ↦ W i) b c k y -
              Optimization.signedAffine (fun i ↦ W i) b c k x₀) ≤
              - Optimization.signedAffine (fun i ↦ W i) b c k x₀ :=
            (le_div_iff₀ hden_k).mp hle_r
          linarith
        · push Not at hky
          exact add_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_le_one) (hx₀ k))
            (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hky)
      · exact add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_le_one) (hx₀ k))
          (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hy k hkK))
    · rw [Optimization.signedAffine_convex_combo (fun i ↦ W i) b c mStar t x₀ y]
      have hcancel : t * (Optimization.signedAffine (fun i ↦ W i) b c mStar y -
          Optimization.signedAffine (fun i ↦ W i) b c mStar x₀) =
          - Optimization.signedAffine (fun i ↦ W i) b c mStar x₀ :=
        div_mul_cancel₀ _ hden_star.ne'
      linarith
  rw [flippedIneqSet_signedAffine_eq, ← oneHiddenPolytope_def, hempty mStar hmStarK] at hz_flip
  exact hz_flip

/-- If two activation codes `c` and `c'` agree outside `K`, then the union of their local polytopes
is contained in the relaxed region obtained by dropping all inequalities in `K`. -/
public theorem oneHiddenPolytope_union_subset_relaxed {P M : ℕ}
    (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ) {c c' : Fin M → Bool} (K : Finset (Fin M))
    (hagree : ∀ m, m ∉ K → c m = c' m) :
    oneHiddenPolytope W b c ∪ oneHiddenPolytope W b c' ⊆
      {x | ∀ m, m ∉ K → Optimization.signedAffine (fun i ↦ W i) b c m x ≤ 0} := by
  intro x hx m hmK
  rw [oneHiddenPolytope_def, oneHiddenPolytope_def] at hx
  rcases hx with hxc | hxc'
  · exact Optimization.mem_signPolytope_iff.mp hxc m
  · have hcm := hagree m hmK
    have hm' := Optimization.mem_signPolytope_iff.mp hxc' m
    cases hc_val : c m
    · have hc'_val : c' m = false := hcm ▸ hc_val
      rw [Optimization.signedAffine_false hc_val]
      rwa [Optimization.signedAffine_false hc'_val] at hm'
    · have hc'_val : c' m = true := hcm ▸ hc_val
      rw [Optimization.signedAffine_true hc_val]
      rwa [Optimization.signedAffine_true hc'_val] at hm'

/-- Contradiction core of the hyperplane-crossing argument: when `oneHiddenPolytope W b c` and
`oneHiddenPolytope W b c'` are both nonempty with `c ≠ c'`, and `c` agrees with `c'` outside `K`,
it is impossible for every single-bit flip `m ∈ K` of `c` to yield an empty polytope. -/
public theorem not_all_flipped_empty_of_nonempty {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) {c c' : Fin M → Bool} (K : Finset (Fin M))
    (hc : (oneHiddenPolytope W b c).Nonempty)
    (hc' : (oneHiddenPolytope W b c').Nonempty)
    (hne : c ≠ c') (hagree : ∀ m, m ∉ K → c m = c' m) :
    ¬ ∀ m ∈ K, oneHiddenPolytope W b (Optimization.flipBit c m) = ∅ := by
  intro hempty
  have hrel := oneHiddenPolytope_eq_without_flipped_empty W b c K hc hempty
  have hunion := oneHiddenPolytope_union_subset_relaxed W b K hagree
  rw [← hrel] at hunion
  rcases hc' with ⟨y, hyc'⟩
  have hyc : y ∈ oneHiddenPolytope W b c := hunion (Or.inr hyc')
  have hex_diff : ∃ m₀ ∈ K, c m₀ ≠ c' m₀ := by
    by_contra! hall
    apply hne
    ext m
    by_cases hmK : m ∈ K
    · exact hall m hmK
    · exact hagree m hmK
  rcases hex_diff with ⟨m₀, hm₀K, hm₀_ne⟩
  have hy_flip : y ∈ flippedIneqSet (Optimization.signedAffine (fun i ↦ W i) b c) m₀ := by
    rw [mem_flippedIneqSet_iff]
    rw [oneHiddenPolytope_def, Optimization.mem_signPolytope_iff] at hyc hyc'
    refine ⟨fun k _ ↦ hyc k, ?_⟩
    have hm₀' := hyc' m₀
    cases h0 : c m₀ <;> cases h1 : c' m₀
    · exact absurd (h0.trans h1.symm) hm₀_ne
    · rw [Optimization.signedAffine_false h0]
      rw [Optimization.signedAffine_true h1] at hm₀'
      linarith
    · rw [Optimization.signedAffine_true h0]
      rw [Optimization.signedAffine_false h1] at hm₀'
      linarith
    · exact absurd (h0.trans h1.symm) hm₀_ne
  rw [flippedIneqSet_signedAffine_eq, ← oneHiddenPolytope_def, hempty m₀ hm₀K] at hy_flip
  exact hy_flip

/-- Deduces from the simultaneous-redundancy contradiction that between any two distinct codes
with nonempty polytopes, flipping one disagreeing bit produces a nonempty one-adjacent polytope
strictly closer in Hamming distance. -/
public theorem oneHidden_exists_oneAdjacent_closer {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) {c c' : Fin M → Bool}
    (hc : (oneHiddenPolytope W b c).Nonempty)
    (hc' : (oneHiddenPolytope W b c').Nonempty) (hne : c ≠ c') :
    ∃ m : Fin M, c m ≠ c' m ∧
      (oneHiddenPolytope W b (Optimization.flipBit c m)).Nonempty ∧
      Optimization.IsOneAdjacentIn (fun i ↦ W i) b univ c (Optimization.flipBit c m) := by
  let K : Finset (Fin M) := Finset.univ.filter fun m ↦ c m ≠ c' m
  have hagree : ∀ m, m ∉ K → c m = c' m := by
    intro m hmK
    by_contra hdiff
    exact hmK (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hdiff⟩)
  have hnot := not_all_flipped_empty_of_nonempty W b K hc hc' hne hagree
  push Not at hnot
  rcases hnot with ⟨m, hmK, hne_flip⟩
  have hdiff : c m ≠ c' m := (Finset.mem_filter.mp hmK).2
  refine ⟨m, hdiff, hne_flip, ?_⟩
  rw [Optimization.isOneAdjacentIn_iff, univ_inter, univ_inter, ← oneHiddenPolytope_def,
    ← oneHiddenPolytope_def]
  exact ⟨hc, hne_flip, m, rfl⟩

/-- Any two nonempty one-hidden-layer local polytopes are connected by a finite path of
one-adjacent polytopes in `Fin P → ℝ`. -/
public theorem oneHidden_reachable_oneAdjacent {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) {c c' : Fin M → Bool}
    (hc : (oneHiddenPolytope W b c).Nonempty)
    (hc' : (oneHiddenPolytope W b c').Nonempty) :
    Relation.ReflTransGen (Optimization.IsOneAdjacentIn (fun i ↦ W i) b univ) c c' := by
  let dist : (Fin M → Bool) → (Fin M → Bool) → ℕ :=
    fun u v ↦ (Finset.univ.filter fun m ↦ u m ≠ v m).card
  have hstep : ∀ n : ℕ, ∀ u : Fin M → Bool, dist u c' = n →
      (oneHiddenPolytope W b u).Nonempty →
      Relation.ReflTransGen (Optimization.IsOneAdjacentIn (fun i ↦ W i) b univ) u c' := by
    intro n
    induction n with
    | zero =>
      intro u hdist _
      have hu : u = c' := by
        ext m
        by_contra hdiff
        have hpos : 0 < dist u c' :=
          Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hdiff⟩⟩
        omega
      rw [hu]
    | succ n ih =>
      intro u hdist hu
      have hne : u ≠ c' := by
        rintro rfl
        simp [dist] at hdist
      obtain ⟨m, hm_ne, hflip_ne, hadj⟩ := oneHidden_exists_oneAdjacent_closer W b hu hc' hne
      have herase : (Finset.univ.filter fun k ↦ Optimization.flipBit u m k ≠ c' k) =
          (Finset.univ.filter fun k ↦ u k ≠ c' k).erase m := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hkm : k = m
        · subst hkm
          rw [Optimization.flipBit_self]
          cases h1 : u k <;> cases h2 : c' k <;> simp_all
        · rw [Optimization.flipBit_ne u hkm]
          exact ⟨fun h ↦ ⟨hkm, h⟩, fun h ↦ h.2⟩
      have hdist' : dist (Optimization.flipBit u m) c' = n := by
        simp only [dist, herase]
        have hm_in : m ∈ Finset.univ.filter fun k ↦ u k ≠ c' k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne⟩
        rw [Finset.card_erase_of_mem hm_in]
        change dist u c' - 1 = n
        omega
      exact Relation.ReflTransGen.head hadj (ih _ hdist' hflip_ne)
  exact hstep (dist c c') c rfl hc

/-- Unbounded BFS thoroughness: `c ∈ algo1Traverse W b x₀` if and only if `oneHiddenPolytope W b c`
is nonempty. -/
public theorem algo1_covers_all_nonempty {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x₀ : Fin P → ℝ) {c : Fin M → Bool} :
    c ∈ algo1Traverse W b x₀ ↔ (oneHiddenPolytope W b c).Nonempty := by
  rw [algo1Traverse_eq_bfsTraverseHalfspaces,
    Optimization.mem_bfsTraverseHalfspaces_iff convex_univ (mem_univ x₀),
    univ_inter, ← oneHiddenPolytope_def]

/-- Unbounded BFS ambient point coverage: every input `x : Fin P → ℝ` belongs to
`oneHiddenPolytope W b c` for some visited code `c ∈ algo1Traverse W b x₀`. -/
public theorem algo1_point_coverage {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x₀ x : Fin P → ℝ) :
    ∃ c ∈ algo1Traverse W b x₀, x ∈ oneHiddenPolytope W b c := by
  refine ⟨oneHiddenCode W b x, ?_, mem_oneHiddenPolytope_oneHiddenCode W b x⟩
  rw [algo1_covers_all_nonempty]
  exact ⟨x, mem_oneHiddenPolytope_oneHiddenCode W b x⟩

/-- Worst-case cardinality bound on visited polytopes: `(algo1Traverse W b x₀).card ≤ 2 ^ M`. -/
public theorem card_algo1Traverse_le {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x₀ : Fin P → ℝ) :
    (algo1Traverse W b x₀).card ≤ 2 ^ M := by
  rw [← card_bool_vec M]
  exact Finset.card_le_univ _

/-- Worst-case space/time bound on checked activation codes:
`(algo1Checked W b x₀).card ≤ 2 ^ M`. -/
public theorem card_algo1Checked_le {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x₀ : Fin P → ℝ) :
    (algo1Checked W b x₀).card ≤ 2 ^ M := by
  rw [← card_bool_vec M]
  exact Finset.card_le_univ _

end AppendixConnectivityProof

section BoundedTraversal

/-- Hyperplane pre-screening set for a one-hidden-layer ReLU network `(W, b)` over a traversing
region `B`, collecting all indices `m` whose hyperplane cuts through `B`. -/
public noncomputable def oneHiddenPrescreen {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (B : Set (Fin P → ℝ)) : Finset (Fin M) :=
  Optimization.prescreenHyperplanes (fun m ↦ W m) b B

public lemma oneHiddenPrescreen_def {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (B : Set (Fin P → ℝ)) :
    oneHiddenPrescreen W b B = Optimization.prescreenHyperplanes (fun m ↦ W m) b B := by rfl

@[simp, grind =]
public theorem mem_oneHiddenPrescreen_iff {P M : ℕ} {W : Matrix (Fin M) (Fin P) ℝ}
    {b : Fin M → ℝ} {B : Set (Fin P → ℝ)} {m : Fin M} :
    m ∈ oneHiddenPrescreen W b B ↔
      (B ∩ {x | dotProduct (W m) x + b m ≤ 0}).Nonempty ∧
      (B ∩ {x | 0 ≤ dotProduct (W m) x + b m}).Nonempty := by
  rw [oneHiddenPrescreen_def, Optimization.mem_prescreenHyperplanes_iff]

/-- Bounded FIFO queue traversal for `(W, b)` inside region `B` starting from `x₀`, flipping only
hyperplanes in `oneHiddenPrescreen W b B`. -/
public noncomputable def algo1BoundedTraverse {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (B : Set (Fin P → ℝ)) (x₀ : Fin P → ℝ) : Finset (Fin M → Bool) :=
  let c₀ := oneHiddenCode W b x₀
  (bfsQueueLoop (oneHiddenPrescreen W b B).toList
    (fun c' ↦ (B ∩ oneHiddenPolytope W b c').Nonempty) [c₀] {c₀} {c₀}).1

/-- Checked activation-code hash set accumulated during `algo1BoundedTraverse W b B x₀`. -/
public noncomputable def algo1BoundedChecked {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (B : Set (Fin P → ℝ)) (x₀ : Fin P → ℝ) : Finset (Fin M → Bool) :=
  let c₀ := oneHiddenCode W b x₀
  (bfsQueueLoop (oneHiddenPrescreen W b B).toList
    (fun c' ↦ (B ∩ oneHiddenPolytope W b c').Nonempty) [c₀] {c₀} {c₀}).2

/-- Exact agreement between `algo1BoundedTraverse W b B x₀` and
`Optimization.bfsTraverseHalfspaces (fun m ↦ W m) b B x₀`. -/
public theorem algo1BoundedTraverse_eq_bfsTraverseHalfspaces {P M : ℕ}
    (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ) (B : Set (Fin P → ℝ)) (x₀ : Fin P → ℝ) :
    algo1BoundedTraverse W b B x₀ =
      Optimization.bfsTraverseHalfspaces (fun m ↦ W m) b B x₀ := by
  change (bfsQueueLoop (oneHiddenPrescreen W b B).toList
    (fun c' ↦ (B ∩ oneHiddenPolytope W b c').Nonempty)
    [oneHiddenCode W b x₀] {oneHiddenCode W b x₀} {oneHiddenCode W b x₀}).1 = _
  rw [bfsQueueLoop_init_eq_bfsTraverse, Optimization.bfsTraverseHalfspaces_def, oneHiddenCode_def]
  congr 1
  ext u v
  simp only [Finset.mem_toList, oneHiddenPrescreen_def, oneHiddenPolytope_def]

/-- Bounded BFS thoroughness: for any convex region `B` and `x₀ ∈ B`,
`c ∈ algo1BoundedTraverse W b B x₀` if and only if `B ∩ oneHiddenPolytope W b c` is nonempty. -/
public theorem algo1Bounded_covers_all_nonempty {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) {B : Set (Fin P → ℝ)} (hB : Convex ℝ B) {x₀ : Fin P → ℝ} (hx₀ : x₀ ∈ B)
    {c : Fin M → Bool} :
    c ∈ algo1BoundedTraverse W b B x₀ ↔ (B ∩ oneHiddenPolytope W b c).Nonempty := by
  rw [algo1BoundedTraverse_eq_bfsTraverseHalfspaces,
    Optimization.mem_bfsTraverseHalfspaces_iff hB hx₀, ← oneHiddenPolytope_def]

/-- Bounded BFS point coverage: for any convex region `B`, initial point `x₀ ∈ B`, and query point
`x ∈ B`, there exists `c ∈ algo1BoundedTraverse W b B x₀` such that `x ∈ oneHiddenPolytope W b c`.
-/
public theorem algo1Bounded_point_coverage {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) {B : Set (Fin P → ℝ)} (hB : Convex ℝ B) {x₀ : Fin P → ℝ} (hx₀ : x₀ ∈ B)
    {x : Fin P → ℝ} (hx : x ∈ B) :
    ∃ c ∈ algo1BoundedTraverse W b B x₀, x ∈ oneHiddenPolytope W b c := by
  refine ⟨oneHiddenCode W b x, ?_, mem_oneHiddenPolytope_oneHiddenCode W b x⟩
  rw [algo1Bounded_covers_all_nonempty W b hB hx₀]
  exact ⟨x, hx, mem_oneHiddenPolytope_oneHiddenCode W b x⟩

/-- Specialization of bounded BFS thoroughness to an axis-aligned closed hypercube
`Optimization.hypercubeBox l u`. -/
public theorem algo1Hypercube_covers_all_nonempty {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (l u : Fin P → ℝ) {x₀ : Fin P → ℝ}
    (hx₀ : x₀ ∈ Optimization.hypercubeBox l u) {c : Fin M → Bool} :
    c ∈ algo1BoundedTraverse W b (Optimization.hypercubeBox l u) x₀ ↔
      (Optimization.hypercubeBox l u ∩ oneHiddenPolytope W b c).Nonempty :=
  algo1Bounded_covers_all_nonempty W b (Optimization.convex_hypercubeBox l u) hx₀

/-- Specialization of bounded BFS point coverage to `Optimization.hypercubeBox l u`. -/
public theorem algo1Hypercube_point_coverage {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (l u : Fin P → ℝ) {x₀ : Fin P → ℝ}
    (hx₀ : x₀ ∈ Optimization.hypercubeBox l u) {x : Fin P → ℝ}
    (hx : x ∈ Optimization.hypercubeBox l u) :
    ∃ c ∈ algo1BoundedTraverse W b (Optimization.hypercubeBox l u) x₀,
      x ∈ oneHiddenPolytope W b c :=
  algo1Bounded_point_coverage W b (Optimization.convex_hypercubeBox l u) hx₀ hx

/-- Pre-screening complexity bound: `algo1BoundedTraverse W b B x₀` visits at most
`2 ^ (oneHiddenPrescreen W b B).card` activation codes. -/
public theorem card_algo1BoundedTraverse_le {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (B : Set (Fin P → ℝ)) (x₀ : Fin P → ℝ) :
    (algo1BoundedTraverse W b B x₀).card ≤ 2 ^ (oneHiddenPrescreen W b B).card := by
  rw [algo1BoundedTraverse_eq_bfsTraverseHalfspaces, oneHiddenPrescreen_def]
  exact Optimization.card_bfsTraverseHalfspaces_le (fun m ↦ W m) b B x₀

end BoundedTraversal

section HierarchicalTraversal

private def truncateCode {L : ℕ} {d : Fin (L + 2) → ℕ} :
    ∀ {m : ℕ}, Optimization.ReluPrefixCode d m → ∀ (l : ℕ), l ≤ m →
      Optimization.ReluPrefixCode d l
  | 0, r, l, hlm => (Nat.eq_zero_of_le_zero hlm) ▸ r
  | m + 1, r, l, hlm =>
    if h : l = m + 1 then
      h ▸ r
    else
      truncateCode (Optimization.initCode r) l (by omega)

private lemma truncateCode_self {L m : ℕ} {d : Fin (L + 2) → ℕ}
    (r : Optimization.ReluPrefixCode d m) :
    truncateCode r m le_rfl = r := by
  cases m <;> simp [truncateCode]

private lemma truncateCode_succ_of_le {L m l : ℕ} {d : Fin (L + 2) → ℕ}
    (r : Optimization.ReluPrefixCode d (m + 1)) (hlm : l ≤ m) :
    truncateCode r l (Nat.le_succ_of_le hlm) =
      truncateCode (Optimization.initCode r) l hlm := by
  have hne : l ≠ m + 1 := by omega
  simp only [truncateCode, hne, ↓reduceDIte]

private lemma truncateCode_zero {L m : ℕ} {d : Fin (L + 2) → ℕ}
    (r : Optimization.ReluPrefixCode d m) :
    truncateCode r 0 (Nat.zero_le m) = Optimization.emptyPrefixCode d := by
  ext k j
  exact Fin.elim0 k

private lemma initCode_truncateCode {L m l : ℕ} {d : Fin (L + 2) → ℕ}
    (r : Optimization.ReluPrefixCode d m) (hl : l + 1 ≤ m) :
    Optimization.initCode (truncateCode r (l + 1) hl) =
      truncateCode r l (Nat.le_of_succ_le hl) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : l + 1 = m + 1
    · have hlm : l = m := by omega
      subst hlm
      rw [truncateCode_self, truncateCode_succ_of_le r le_rfl, truncateCode_self]
    · have hlt : l + 1 ≤ m := by omega
      rw [truncateCode_succ_of_le r hlt,
        truncateCode_succ_of_le r (Nat.le_of_succ_le hlt)]
      exact ih (Optimization.initCode r) hlt

private lemma localPolytope_subset_truncateCode {L m l : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (hm : m ≤ L) (hlm : l ≤ m)
    (r : Optimization.ReluPrefixCode d m) :
    Optimization.localPolytope d θ m hm r ⊆
      Optimization.localPolytope d θ l (hlm.trans hm) (truncateCode r l hlm) := by
  induction m with
  | zero =>
    have hl0 : l = 0 := by omega
    subst hl0
    rw [truncateCode_self]
  | succ m ih =>
    by_cases heq : l = m + 1
    · subst heq
      rw [truncateCode_self]
    · have hle : l ≤ m := by omega
      rw [Optimization.localPolytope_succ, truncateCode_succ_of_le r hle]
      exact inter_subset_left.trans (ih (Nat.le_of_succ_le hm) hle (Optimization.initCode r))

/-- Recursive prefix-passing hierarchical BFS worker invoking `algo1BoundedTraverse` on each
hidden layer's effective halfspace system within `B ∩ localPolytope d θ l _ p`. -/
private noncomputable def algo3Aux {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ)) :
    (l rem : ℕ) → (hl : l + rem = L) → Optimization.ReluPrefixCode d l →
      (Fin (d 0) → ℝ) → Finset (Optimization.ReluCode d)
  | l, 0, hl, p, _ => {Optimization.castPrefix hl p}
  | l, rem + 1, hl, p, x =>
    by
      classical
      have hl' : l ≤ L := by omega
      let Bl : Set (Fin (d 0) → ℝ) := B ∩ Optimization.localPolytope d θ l hl' p
      let levelSet := algo1BoundedTraverse
        (Optimization.effWeight d θ l hl' p)
        (Optimization.effBias d θ l hl' p)
        Bl x
      exact levelSet.biUnion fun cl ↦
        if hne : (Bl ∩ oneHiddenPolytope
            (Optimization.effWeight d θ l hl' p)
            (Optimization.effBias d θ l hl' p) cl).Nonempty then
          algo3Aux d θ B (l + 1) rem (by omega)
            (Optimization.snocCode (Nat.succ_le_succ hl') p cl) hne.some
        else
          ∅

/-- Prefix-passing hierarchical BFS traversal of all nonempty level-`L` local polytopes of
`Optimization.reluSpec d` overlapping `B`, initialized at `x₀`. -/
public noncomputable def algo3HierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ))
    (x₀ : Fin (d 0) → ℝ) : Finset (Optimization.ReluCode d) :=
  algo3Aux d θ B 0 L (zero_add L) (Optimization.emptyPrefixCode d) x₀

private lemma mem_algo3Aux_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B) :
    ∀ (rem l : ℕ) (hl : l + rem = L) (p : Optimization.ReluPrefixCode d l)
      (x : Fin (d 0) → ℝ),
      x ∈ B ∩ Optimization.localPolytope d θ l (by omega) p →
      ∀ (q : Optimization.ReluCode d),
      q ∈ algo3Aux d θ B l rem hl p x ↔
        truncateCode q l (by omega) = p ∧
        (B ∩ Optimization.localPolytope d θ L le_rfl q).Nonempty := by
  intro rem
  induction rem with
  | zero =>
    intro l hl p x hx q
    have hl_eq : l = L := by omega
    subst hl_eq
    have hcast : Optimization.castPrefix hl p = p := Optimization.castPrefix_rfl p
    rw [algo3Aux, Finset.mem_singleton, hcast, truncateCode_self]
    refine ⟨fun hqp ↦ ⟨hqp, ?_⟩, fun h ↦ h.1⟩
    subst hqp
    exact ⟨x, hx⟩
  | succ rem ih =>
    intro l hl p x hx q
    have hl' : l ≤ L := by omega
    have hsucc : l + 1 ≤ L := by omega
    let Bl : Set (Fin (d 0) → ℝ) := B ∩ Optimization.localPolytope d θ l hl' p
    have hBl_conv : Convex ℝ Bl := hB.inter (Optimization.convex_localPolytope d θ l hl' p)
    rw [algo3Aux]
    simp only [Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨cl, _, hq_sub⟩
      split_ifs at hq_sub with hne
      · have hx_hat : hne.some ∈ B ∩ Optimization.localPolytope d θ (l + 1) hsucc
            (Optimization.snocCode (Nat.succ_le_succ hl') p cl) := by
          rcases hne.some_mem with ⟨⟨hxB, hxP⟩, hxS⟩
          have hxS' : hne.some ∈ Optimization.signPolytope
              (fun i ↦ Optimization.effWeight d θ l hl' p i)
              (Optimization.effBias d θ l hl' p) cl :=
            oneHiddenPolytope_def _ _ _ ▸ hxS
          refine ⟨hxB, ?_⟩
          rw [Optimization.localPolytope_succ]
          simpa using ⟨hxP, hxS'⟩
        obtain ⟨htr_snoc, hq_ne⟩ :=
          (ih (l + 1) (by omega) (Optimization.snocCode (Nat.succ_le_succ hl') p cl)
            hne.some hx_hat q).mp hq_sub
        have hinit := congrArg Optimization.initCode htr_snoc
        rw [initCode_truncateCode, Optimization.initCode_snocCode] at hinit
        exact ⟨hinit, hq_ne⟩
      · simp at hq_sub
    · rintro ⟨htr_p, hq_ne⟩
      let q_succ := truncateCode q (l + 1) hsucc
      let cl := Optimization.lastCode (Nat.succ_le_succ hl') q_succ
      have hq_succ_eq : q_succ = Optimization.snocCode (Nat.succ_le_succ hl') p cl := by
        have hinit : Optimization.initCode q_succ = p :=
          (initCode_truncateCode q hsucc).trans htr_p
        simpa [cl, hinit] using
          (Optimization.snocCode_initCode_lastCode (Nat.succ_le_succ hl') q_succ).symm
      have hsub_q : Optimization.localPolytope d θ L le_rfl q ⊆
          Optimization.localPolytope d θ (l + 1) hsucc
            (Optimization.snocCode (Nat.succ_le_succ hl') p cl) := by
        rw [← hq_succ_eq]
        exact localPolytope_subset_truncateCode d θ le_rfl hsucc q
      have hne : (Bl ∩ oneHiddenPolytope
          (Optimization.effWeight d θ l hl' p)
          (Optimization.effBias d θ l hl' p) cl).Nonempty := by
        rcases hq_ne with ⟨y, hyB, hyQ⟩
        have hy_snoc := hsub_q hyQ
        rw [Optimization.localPolytope_succ] at hy_snoc
        simp only [Optimization.initCode_snocCode, Optimization.lastCode_snocCode] at hy_snoc
        rw [oneHiddenPolytope_def]
        exact ⟨y, ⟨hyB, hy_snoc.1⟩, hy_snoc.2⟩
      have hcl_mem : cl ∈ algo1BoundedTraverse
          (Optimization.effWeight d θ l hl' p)
          (Optimization.effBias d θ l hl' p) Bl x :=
        (algo1Bounded_covers_all_nonempty _ _ hBl_conv hx).mpr hne
      refine ⟨cl, hcl_mem, ?_⟩
      split_ifs with hne'
      · have hx_hat : hne'.some ∈ B ∩ Optimization.localPolytope d θ (l + 1) hsucc
            (Optimization.snocCode (Nat.succ_le_succ hl') p cl) := by
          rcases hne'.some_mem with ⟨⟨hxB, hxP⟩, hxS⟩
          have hxS' : hne'.some ∈ Optimization.signPolytope
              (fun i ↦ Optimization.effWeight d θ l hl' p i)
              (Optimization.effBias d θ l hl' p) cl :=
            oneHiddenPolytope_def _ _ _ ▸ hxS
          refine ⟨hxB, ?_⟩
          rw [Optimization.localPolytope_succ]
          simpa using ⟨hxP, hxS'⟩
        exact (ih (l + 1) (by omega) (Optimization.snocCode (Nat.succ_le_succ hl') p cl)
          hne'.some hx_hat q).mpr ⟨hq_succ_eq, hq_ne⟩
      · exact absurd hne hne'

/-- Hierarchical BFS thoroughness: for any multilayer ReLU network, convex traversing region `B`,
and initial point `x₀ ∈ B`, `c ∈ algo3HierarchicalTraverse d θ B x₀` if and only if
`B ∩ Optimization.localPolytope d θ L le_rfl c` is nonempty. -/
public theorem algo3_covers_all_nonempty {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B)
    {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B) {c : Optimization.ReluCode d} :
    c ∈ algo3HierarchicalTraverse d θ B x₀ ↔
      (B ∩ Optimization.localPolytope d θ L le_rfl c).Nonempty := by
  have hx₀' : x₀ ∈ B ∩ Optimization.localPolytope d θ 0 (Nat.zero_le L)
      (Optimization.emptyPrefixCode d) := by
    simp [hx₀]
  have hiff := mem_algo3Aux_iff d θ hB L 0 (zero_add L)
    (Optimization.emptyPrefixCode d) x₀ hx₀' c
  simpa [algo3HierarchicalTraverse, truncateCode_zero] using hiff

/-- Exact agreement between `algo3HierarchicalTraverse d θ B x₀` and
`Optimization.hierarchicalTraverse d θ B x₀` on any convex domain `B` containing `x₀`. -/
public theorem algo3HierarchicalTraverse_eq_hierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B)
    {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B) :
    algo3HierarchicalTraverse d θ B x₀ = Optimization.hierarchicalTraverse d θ B x₀ := by
  ext c
  rw [algo3_covers_all_nonempty d θ hB hx₀, Optimization.mem_hierarchicalTraverse_iff d θ hB hx₀]

/-- Hierarchical BFS point coverage: for any convex region `B`, initial point `x₀ ∈ B`, and query
point `x ∈ B`, there exists `c ∈ algo3HierarchicalTraverse d θ B x₀` such that
`x ∈ Optimization.localPolytope d θ L le_rfl c`. -/
public theorem algo3_point_coverage {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B)
    {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B) {x : Fin (d 0) → ℝ} (hx : x ∈ B) :
    ∃ c ∈ algo3HierarchicalTraverse d θ B x₀,
      x ∈ Optimization.localPolytope d θ L le_rfl c := by
  refine ⟨Optimization.encodeRelu d θ x, ?_, Optimization.mem_localPolytope_encodeRelu d θ x⟩
  rw [algo3_covers_all_nonempty d θ hB hx₀]
  exact ⟨x, hx, Optimization.mem_localPolytope_encodeRelu d θ x⟩

/-- Recursive helper faithfully modeling the literal pseudocode where recursive calls recompute
`Optimization.encodeReluPrefix d θ x k hkL` from the passed point `x` instead of retaining the
caller's prefix code. -/
private noncomputable def literalAlgo3Aux {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ)) :
    (k rem : ℕ) → (hk : k + 1 + rem = L) → (Fin (d 0) → ℝ) →
      Finset (Optimization.ReluCode d)
  | k, 0, hk, x =>
    by
      classical
      have hkL : k ≤ L := by omega
      let p := Optimization.encodeReluPrefix d θ x k hkL
      let Bk := B ∩ Optimization.localPolytope d θ k hkL p
      let levelSet := algo1BoundedTraverse
        (Optimization.effWeight d θ k hkL p)
        (Optimization.effBias d θ k hkL p)
        Bk x
      exact levelSet.image fun ck ↦
        Optimization.castPrefix hk (Optimization.snocCode (Nat.succ_le_succ hkL) p ck)
  | k, rem + 1, hk, x =>
    by
      classical
      have hkL : k ≤ L := by omega
      let p := Optimization.encodeReluPrefix d θ x k hkL
      let Bk := B ∩ Optimization.localPolytope d θ k hkL p
      let ck0 := oneHiddenCode
        (Optimization.effWeight d θ k hkL p)
        (Optimization.effBias d θ k hkL p) x
      let initRes := literalAlgo3Aux d θ B (k + 1) rem (by omega) x
      let levelSet := algo1BoundedTraverse
        (Optimization.effWeight d θ k hkL p)
        (Optimization.effBias d θ k hkL p)
        Bk x
      let restRes := (levelSet.erase ck0).biUnion fun ck ↦
        if hne : (Bk ∩ oneHiddenPolytope
            (Optimization.effWeight d θ k hkL p)
            (Optimization.effBias d θ k hkL p) ck).Nonempty then
          literalAlgo3Aux d θ B (k + 1) rem (by omega) hne.some
        else
          ∅
      exact initRes ∪ restRes

/-- Literal hierarchical traversal recomputing `Optimization.encodeReluPrefix` from witness points
at each recursive call rather than passing the caller's activation prefix. -/
public noncomputable def literalAlgo3Traverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ))
    (x₀ : Fin (d 0) → ℝ) : Finset (Optimization.ReluCode d) :=
  match L with
  | 0 => {Optimization.emptyPrefixCode d}
  | rem + 1 => literalAlgo3Aux d θ B 0 rem (by omega) x₀

/-- Concrete counterexample demonstrating that `literalAlgo3Traverse` can miss nonempty local
polytopes when recursive calls recompute `Optimization.encodeReluPrefix` on a shared hyperplane
boundary point where `0 ≤ 0` tie-breaks to `true`, whereas `algo3HierarchicalTraverse` visits
all nonempty local polytopes. -/
public theorem exists_literalAlgo3_misses_nonempty_polytope :
    let d : Fin 4 → ℕ := fun _ ↦ 1
    ∃ (θ : (Optimization.reluSpec d).Parameters) (l u x₀ : Fin 1 → ℝ)
      (c₀₁ c₁₁ : Optimization.ReluCode d),
      l 0 < u 0 ∧
      x₀ ∈ Optimization.hypercubeBox l u ∧
      (Optimization.hypercubeBox l u ∩
        Optimization.localPolytope d θ 2 le_rfl c₀₁).Nonempty ∧
      (Optimization.hypercubeBox l u ∩
        Optimization.localPolytope d θ 2 le_rfl c₁₁).Nonempty ∧
      c₀₁ ∉ literalAlgo3Traverse d θ (Optimization.hypercubeBox l u) x₀ ∧
      c₀₁ ∈ algo3HierarchicalTraverse d θ (Optimization.hypercubeBox l u) x₀ ∧
      c₁₁ ∈ algo3HierarchicalTraverse d θ (Optimization.hypercubeBox l u) x₀ := by
  intro d
  let W0 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b0 : Fin 1 → ℝ := ![-1]
  let W1 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b1 : Fin 1 → ℝ := ![0]
  let W2 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b2 : Fin 1 → ℝ := ![0]
  let θ : (Optimization.reluSpec d).Parameters := fun i ↦
    match i with
    | ⟨0, _⟩ => (W0, b0)
    | ⟨1, _⟩ => (W1, b1)
    | ⟨2, _⟩ => (W2, b2)
  let l_box : Fin 1 → ℝ := ![1]
  let u_box : Fin 1 → ℝ := ![2]
  let B : Set (Fin 1 → ℝ) := Optimization.hypercubeBox l_box u_box
  let x₀ : Fin 1 → ℝ := ![1]
  let c₀₁ : Optimization.ReluCode d := fun k _ ↦ if k.1 = 0 then false else true
  let c₁₁ : Optimization.ReluCode d := fun _ _ ↦ true
  have hlu : l_box 0 < u_box 0 := by norm_num [l_box, u_box]
  have hx₀B : x₀ ∈ B := by
    rw [Optimization.mem_hypercubeBox_iff]
    intro j
    fin_cases j
    norm_num [x₀, l_box, u_box]
  have hc01_bit0 : Optimization.lastCode (L := 2) (by decide : 0 + 1 ≤ 2 + 1)
      (Optimization.initCode c₀₁) ⟨0, by decide⟩ = false := rfl
  have hc01_bit1 : Optimization.lastCode (L := 2) (by decide : 1 + 1 ≤ 2 + 1)
      c₀₁ ⟨0, by decide⟩ = true := rfl
  have hc11_bit0 : Optimization.lastCode (L := 2) (by decide : 0 + 1 ≤ 2 + 1)
      (Optimization.initCode c₁₁) ⟨0, by decide⟩ = true := rfl
  have hc11_bit1 : Optimization.lastCode (L := 2) (by decide : 1 + 1 ≤ 2 + 1)
      c₁₁ ⟨0, by decide⟩ = true := rfl
  have hw0_c01 : Optimization.effWeight d θ 0 (by decide : 0 ≤ 2)
      (Optimization.initCode (Optimization.initCode c₀₁)) ⟨0, by decide⟩ = ![1] := rfl
  have hb0_c01 : Optimization.effBias d θ 0 (by decide : 0 ≤ 2)
      (Optimization.initCode (Optimization.initCode c₀₁)) ⟨0, by decide⟩ = -1 := rfl
  have hw0_c11 : Optimization.effWeight d θ 0 (by decide : 0 ≤ 2)
      (Optimization.initCode (Optimization.initCode c₁₁)) ⟨0, by decide⟩ = ![1] := rfl
  have hb0_c11 : Optimization.effBias d θ 0 (by decide : 0 ≤ 2)
      (Optimization.initCode (Optimization.initCode c₁₁)) ⟨0, by decide⟩ = -1 := rfl
  have hmW_c01 : Optimization.maskedWeight d θ 0 (by decide : 0 + 1 ≤ 2)
      (Optimization.initCode c₀₁) = 0 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hmb_c01 : Optimization.maskedBias d θ 0 (by decide : 0 + 1 ≤ 2)
      (Optimization.initCode c₀₁) = 0 := by
    ext i; fin_cases i; rfl
  have hw1_c01 : Optimization.effWeight d θ 1 (by decide : 1 ≤ 2)
      (Optimization.initCode c₀₁) ⟨0, by decide⟩ = 0 := by
    rw [Optimization.effWeight_succ, hmW_c01, mul_zero]
    rfl
  have hb1_c01 : Optimization.effBias d θ 1 (by decide : 1 ≤ 2)
      (Optimization.initCode c₀₁) ⟨0, by decide⟩ = 0 := by
    rw [Optimization.effBias_succ, hmb_c01, mulVec_zero, zero_add]
    rfl
  have hmW_c11 : Optimization.maskedWeight d θ 0 (by decide : 0 + 1 ≤ 2)
      (Optimization.initCode c₁₁) = W0 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hmb_c11 : Optimization.maskedBias d θ 0 (by decide : 0 + 1 ≤ 2)
      (Optimization.initCode c₁₁) = b0 := by
    ext i; fin_cases i; rfl
  have hw1_c11 : Optimization.effWeight d θ 1 (by decide : 1 ≤ 2)
      (Optimization.initCode c₁₁) ⟨0, by decide⟩ = ![1] := by
    rw [Optimization.effWeight_succ, hmW_c11]
    ext j; fin_cases j
    change ∑ k : Fin 1, W1 0 k * W0 k 0 = 1
    rw [Fin.sum_univ_one]
    norm_num [W1, W0]
  have hb1_c11 : Optimization.effBias d θ 1 (by decide : 1 ≤ 2)
      (Optimization.initCode c₁₁) ⟨0, by decide⟩ = -1 := by
    rw [Optimization.effBias_succ, hmb_c11]
    change (∑ k : Fin 1, W1 0 k * b0 k) + b1 0 = -1
    rw [Fin.sum_univ_one]
    norm_num [W1, b0, b1]
  have hx₀_c01 : x₀ ∈ Optimization.localPolytope d θ 2 le_rfl c₀₁ := by
    rw [Optimization.localPolytope_succ, Optimization.localPolytope_succ,
      Optimization.localPolytope_zero, univ_inter]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · fin_cases m
      rw [Optimization.signedAffine_false hc01_bit0, hw0_c01, hb0_c01]
      change (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * x₀ k) + (-1) ≤ 0
      rw [Fin.sum_univ_one]
      norm_num [x₀]
    · fin_cases m
      rw [Optimization.signedAffine_true hc01_bit1, hw1_c01, hb1_c01, zero_dotProduct,
        zero_add, neg_zero]
  have hx₀_c11 : x₀ ∈ Optimization.localPolytope d θ 2 le_rfl c₁₁ := by
    rw [Optimization.localPolytope_succ, Optimization.localPolytope_succ,
      Optimization.localPolytope_zero, univ_inter]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · fin_cases m
      rw [Optimization.signedAffine_true hc11_bit0, hw0_c11, hb0_c11]
      change -((∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * x₀ k) + (-1)) ≤ 0
      rw [Fin.sum_univ_one]
      norm_num [x₀]
    · fin_cases m
      rw [Optimization.signedAffine_true hc11_bit1, hw1_c11, hb1_c11]
      change -((∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * x₀ k) + (-1)) ≤ 0
      rw [Fin.sum_univ_one]
      norm_num [x₀]
  have hne_c01 : (B ∩ Optimization.localPolytope d θ 2 le_rfl c₀₁).Nonempty := ⟨x₀, hx₀B, hx₀_c01⟩
  have hne_c11 : (B ∩ Optimization.localPolytope d θ 2 le_rfl c₁₁).Nonempty := ⟨x₀, hx₀B, hx₀_c11⟩
  have hB_conv : Convex ℝ B := Optimization.convex_hypercubeBox l_box u_box
  have hmem_algo3_01 : c₀₁ ∈ algo3HierarchicalTraverse d θ B x₀ :=
    (algo3_covers_all_nonempty d θ hB_conv hx₀B).mpr hne_c01
  have hmem_algo3_11 : c₁₁ ∈ algo3HierarchicalTraverse d θ B x₀ :=
    (algo3_covers_all_nonempty d θ hB_conv hx₀B).mpr hne_c11
  have hleaf_bit0 : ∀ (hk : 1 + 1 + 0 = 2) (y : Fin 1 → ℝ), y ∈ B →
      ∀ q ∈ literalAlgo3Aux d θ B 1 0 hk y, q 0 ⟨0, by decide⟩ = true := by
    intro hk y hyB q hq
    rw [literalAlgo3Aux] at hq
    rcases Finset.mem_image.mp hq with ⟨ck, _, rfl⟩
    have hbit : (Optimization.castPrefix hk
        (Optimization.snocCode (by decide : 1 + 1 ≤ 2 + 1)
          (Optimization.encodeReluPrefix d θ y 1 (by decide)) ck)) 0 ⟨0, by decide⟩ =
        Optimization.encodeHalfspaces (fun i ↦ W0 i) b0 y ⟨0, by decide⟩ := rfl
    rw [hbit, Optimization.encodeHalfspaces_apply]
    have hy_ge : 1 ≤ y 0 := ((Optimization.mem_hypercubeBox_iff.mp hyB) 0).1
    refine decide_eq_true ?_
    change 0 ≤ (∑ k : Fin 1, W0 0 k * y k) + b0 0
    rw [Fin.sum_univ_one]
    have hw : W0 0 0 = 1 := rfl
    have hb : b0 0 = -1 := rfl
    rw [hw, hb]
    linarith
  have hmiss : c₀₁ ∉ literalAlgo3Traverse d θ B x₀ := by
    intro hmem
    change c₀₁ ∈ literalAlgo3Aux d θ B 0 1 (by decide) x₀ at hmem
    rw [literalAlgo3Aux] at hmem
    have htrue : c₀₁ 0 ⟨0, by decide⟩ = true := by
      rcases Finset.mem_union.mp hmem with hinit | hrest
      · exact hleaf_bit0 _ x₀ hx₀B c₀₁ hinit
      · rcases Finset.mem_biUnion.mp hrest with ⟨ck, _, hsub⟩
        split_ifs at hsub with hne
        · have hyB : hne.some ∈ B := hne.some_mem.1.1
          exact hleaf_bit0 _ hne.some hyB c₀₁ hsub
        · simp at hsub
    have hfalse : c₀₁ 0 ⟨0, by decide⟩ = false := rfl
    rw [hfalse] at htrue
    cases htrue
  exact ⟨θ, l_box, u_box, x₀, c₀₁, c₁₁, hlu, hx₀B, hne_c01, hne_c11,
    hmiss, hmem_algo3_01, hmem_algo3_11⟩

end HierarchicalTraversal

end Papers.arxiv_2111_08922
