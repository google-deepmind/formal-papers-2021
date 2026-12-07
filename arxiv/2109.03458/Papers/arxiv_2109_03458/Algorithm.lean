module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khyodeno Mozhui, K. V. Krishna, "On the
   Representation Number of Bipartite Graphs", arXiv:2109.03458 (v1),
   https://arxiv.org/abs/2109.03458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WordRepresentable.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.List.Sort

/-!
# Relabeling Algorithm and Word Representations of Bipartite Graphs

Formalization of Section 3.1 (the relabeling algorithm), Remark 3 (insertion of
isolated vertices), and Section 3.2 (Theorem 1, correctness of the algorithm and its
repaired degree-ordered variant) of `main.tex`
(`arXiv:2109.03458v1`).

## Main declarations

- **Isolated vertex insertion**: `insertIsolatedPerms`, `insertIsolatedPerms_apply`,
  `insertIsolatedPerms_isPermWord`, `insertIsolatedPerms_represents`,
  `isPermKRepresentable_of_induce_compl_isolated`.
- **Complete bipartite 2-representation**: `completeBipartitePerms`, `completeBipartitePerms_zero`,
  `completeBipartitePerms_one`, `completeBipartitePerms_isPermWord`,
  `completeBipartitePerms_represents`, `isPermKRepresentable_two_of_complete_bipartite`.
- **Step 6 permutation list and validity**: `stepSixPerms`, `stepSixPerms_isPermWord`,
  `stepSixPerms_represents`, `stepSixPerms_represents_of_degree_antitone`.
- **Degree-ordered relabeling algorithm and length bounds**: `relabelBipartiteEquiv`,
  `relabelingPerms`, `relabelingWord`, `relabelingWord_def`, `relabelingPerms_isPermWord`,
  `relabelingWord_represents`, `one_le_relabelingPerms_length`,
  `isPermKRepresentable_relabelingPerms`, `relabelingPerms_length_of_complete`,
  `relabelingPerms_length_of_no_universal`, `relabelingPerms_length_of_universal`,
  `relabelingPerms_length_le_max`, `relabelingPerms_length_le`,
  `relabelingPerms_length_le_sub_add`.

## Source correspondence

`main.tex` (`arXiv:2109.03458v1`):
- Section 3, Remark 3: `insertIsolatedPerms`, `insertIsolatedPerms_isPermWord`,
  `insertIsolatedPerms_represents`, `isPermKRepresentable_of_induce_compl_isolated`.
- Section 3.1, Steps 2–3: `completeBipartitePerms`, `completeBipartitePerms_isPermWord`,
  `completeBipartitePerms_represents`, `isPermKRepresentable_two_of_complete_bipartite`.
- Section 3.1, Steps 3–6 and Section 3.2, Theorem 1: `stepSixPerms`,
  `stepSixPerms_isPermWord`, `stepSixPerms_represents`,
  `stepSixPerms_represents_of_degree_antitone`, `relabelBipartiteEquiv`, `relabelingPerms`,
  `relabelingWord`, `relabelingPerms_isPermWord`, `relabelingWord_represents`.

## Formalization Notes

1. In Step 5(c) of Section 3.1 (`arXiv:2109.03458v1`), ordering $V_2 \cap N(c_1)$ arbitrarily allows
   a vertex $c_q \in N(c_1)$ whose sole neighbor is $c_1$ to precede a higher-degree neighbor
   $c_p \in N(c_1)$ ($q < p$), in which case $c_q$ precedes $c_p$ in every produced permutation and
   Case 3 of the proof of Theorem 1 fails. The repaired construction
   `relabelBipartiteEquiv` sorts $V_2 \cap N(c_1)$ by non-increasing degree, and
   `stepSixPerms_represents` records the exact private-leaf separation condition on $N(c_1)$.
2. Remark 3 applies only when $k \ge 2$ (for $k = 1$ with a nonempty isolated set,
   adding isolated vertices breaks alternation with $K_m$), and the upper bound $\le |V_1|$ on the
   number of permutations requires $2 \le |V_1|$ (for $K_{1, n}$ with $n \ge 2$, the complete
   bipartite Step 2 construction uses $2 > 1 = |V_1|$ permutations).
-/

public section

namespace Papers.arxiv_2109_03458

/-! ### Private List, Interval, and Alternation Helpers -/

section Helpers

private lemma pair_sublist_of_mem_append {α : Type*} {l₁ l₂ : List α} {a b : α}
    (ha : a ∈ l₁) (hb : b ∈ l₂) : [a, b].Sublist (l₁ ++ l₂) :=
  (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)

private lemma sublist_or_sublist_rev_of_mem {α : Type*} {w : List α} {a b : α}
    (ha : a ∈ w) (hb : b ∈ w) (hab : a ≠ b) :
    [a, b].Sublist w ∨ [b, a].Sublist w := by
  induction w with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      exact Or.inl ((List.singleton_sublist.mpr
        ((List.mem_cons.mp hb).resolve_left hab.symm)).cons_cons x)
    · by_cases hxb : x = b
      · subst hxb
        exact Or.inr ((List.singleton_sublist.mpr
          ((List.mem_cons.mp ha).resolve_left hab)).cons_cons x)
      · exact (ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
          ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb))).imp
          (List.sublist_cons_of_sublist x) (List.sublist_cons_of_sublist x)

private lemma pair_sublist_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (hnba : ¬ R b a) : [a, b].Sublist l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (List.singleton_sublist.mpr
        ((List.mem_cons.mp hb).resolve_left hab.symm)).cons_cons a
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (hp.1 a ha') hnba
      · exact List.sublist_cons_of_sublist x (ih hp.2 ha' hb')

private lemma not_alternatesIn_of_sublists {V : Type*} {L : List (List V)} (hL : L ≠ [])
    (hws : ∀ w ∈ L, w.IsPermWord) {a b : V} (hab : a ≠ b)
    {w₁ w₂ : List V} (hw₁ : w₁ ∈ L) (h₁ : [a, b].Sublist w₁)
    (hw₂ : w₂ ∈ L) (h₂ : [b, a].Sublist w₂) :
    ¬ L.flatten.AlternatesIn a b := by
  rw [List.alternatesIn_flatten_iff hL hws hab]
  rintro (h | h)
  · exact (hws w₂ hw₂).not_sublist_rev_of_sublist (h w₂ hw₂) h₂
  · exact (hws w₁ hw₁).not_sublist_rev_of_sublist (h w₁ hw₁) h₁

private lemma flatten_map_map {α β : Type*} (f : α → β) :
    ∀ L : List (List α), (L.map (List.map f)).flatten = L.flatten.map f
  | [] => rfl
  | w :: ws => by
    rw [List.map_cons, List.flatten_cons, flatten_map_map f ws, ← List.map_append]
    rfl

private lemma nodup_append_disjoint_of_mem {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∈ l₂ → False) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun x hx₁ _ hx₂ hxy ↦ hdisj x hx₁ (hxy ▸ hx₂)⟩

private lemma length_filterMap_ite_eq {α β : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → β) (l : List α) :
    (l.filterMap (fun i ↦ if p i then some (f i) else none)).length =
      (l.filter (fun i ↦ decide (p i))).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases hx : p x
    · simp [hx, ih]
    · simp [hx, ih]

private def finIco (N a b : ℕ) : List (Fin N) :=
  (List.finRange N).filter (fun x : Fin N ↦ decide (a ≤ x.1 ∧ x.1 < b))

private lemma finIco_nodup (N a b : ℕ) : (finIco N a b).Nodup :=
  (List.nodup_finRange N).filter _

private lemma mem_finIco {N a b : ℕ} {x : Fin N} :
    x ∈ finIco N a b ↔ a ≤ x.1 ∧ x.1 < b := by
  simp [finIco]

private lemma finIco_pairwise_lt (N a b : ℕ) :
    (finIco N a b).Pairwise (fun x y : Fin N ↦ x.1 < y.1) :=
  ((List.sortedLT_finRange N).pairwise.imp fun {_ _} h ↦ Fin.lt_def.mp h).filter _

private lemma finIco_reverse_pairwise_gt (N a b : ℕ) :
    (finIco N a b).reverse.Pairwise (fun x y : Fin N ↦ y.1 < x.1) :=
  List.pairwise_reverse.mpr (finIco_pairwise_lt N a b)

end Helpers

/-! ### 1. Isolated Vertex Insertion (Remark 3) -/

section IsolatedVertices

/-- Given a list `u` enumerating an isolated vertex set `s` and a `k`-tuple `ws` of lists over
`sᶜ`, `insertIsolatedPerms u ws` appends `u` after even-indexed blocks and prepends `u.reverse`
before odd-indexed blocks. -/
@[expose] def insertIsolatedPerms {V : Type*} (u : List V) {s : Set V} {k : ℕ}
    (ws : Fin k → List {v : V // v ∉ s}) : Fin k → List V :=
  fun i ↦ if Even i.1 then (ws i).map Subtype.val ++ u else u.reverse ++ (ws i).map Subtype.val

/-- Definitional characterization of `insertIsolatedPerms` at index `i`. -/
theorem insertIsolatedPerms_apply {V : Type*} (u : List V) {s : Set V} {k : ℕ}
    (ws : Fin k → List {v : V // v ∉ s}) (i : Fin k) :
    insertIsolatedPerms u ws i =
      if Even i.1 then (ws i).map Subtype.val ++ u else u.reverse ++ (ws i).map Subtype.val :=
  rfl

/-- If `u` is a duplicate-free list with membership matching `s`, and every `ws i` is a
permutation word over `sᶜ`, then every `insertIsolatedPerms u ws i` is a permutation word over
`V`. -/
theorem insertIsolatedPerms_isPermWord {V : Type*} {u : List V} {s : Set V} {k : ℕ}
    (hu : u.Nodup ∧ ∀ v, v ∈ u ↔ v ∈ s) {ws : Fin k → List {v : V // v ∉ s}}
    (hws : ∀ i, (ws i).IsPermWord) (i : Fin k) :
    (insertIsolatedPerms u ws i).IsPermWord := by
  rw [insertIsolatedPerms_apply, List.isPermWord_iff]
  have hnodup_map : ((ws i).map Subtype.val).Nodup := (hws i).1.map Subtype.val_injective
  have hdisj : ∀ ⦃v⦄, v ∈ (ws i).map Subtype.val → v ∈ u → False := by
    intro v hv_map hv_u
    obtain ⟨⟨v', hv'⟩, _, rfl⟩ := List.mem_map.mp hv_map
    exact hv' ((hu.2 v').mp hv_u)
  split_ifs with hev
  · refine ⟨nodup_append_disjoint_of_mem hnodup_map hu.1 hdisj, fun v ↦ ?_⟩
    by_cases hv : v ∈ s
    · exact List.mem_append_right _ ((hu.2 v).mpr hv)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨v, hv⟩, (hws i).2 ⟨v, hv⟩, rfl⟩)
  · refine ⟨nodup_append_disjoint_of_mem (List.nodup_reverse.mpr hu.1) hnodup_map
        (fun v h1 h2 ↦ hdisj h2 (List.mem_reverse.mp h1)), fun v ↦ ?_⟩
    by_cases hv : v ∈ s
    · exact List.mem_append_left _ (List.mem_reverse.mpr ((hu.2 v).mpr hv))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨v, hv⟩, (hws i).2 ⟨v, hv⟩, rfl⟩)

private lemma filter_insertIsolatedPerms_of_notMem {V : Type*} [DecidableEq V] (u : List V)
    {s : Set V} {k : ℕ} (hu : ∀ v, v ∈ u ↔ v ∈ s) (ws : Fin k → List {v : V // v ∉ s})
    {a b : V} (ha : a ∉ s) (hb : b ∉ s) (i : Fin k) :
    let p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
    (insertIsolatedPerms u ws i).filter p = ((ws i).map Subtype.val).filter p := by
  intro p
  have hu_nil : u.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
    have hxs : x ∈ s := (hu x).mp hx
    simp [p, show x ≠ a from fun h ↦ ha (h ▸ hxs), show x ≠ b from fun h ↦ hb (h ▸ hxs)]
  have hrev_nil : u.reverse.filter p = [] := by rw [List.filter_reverse, hu_nil, List.reverse_nil]
  rw [insertIsolatedPerms_apply]
  split_ifs <;> simp [List.filter_append, hu_nil, hrev_nil]

private lemma filter_flatten_insertIsolatedPerms_of_notMem {V : Type*} [DecidableEq V]
    (u : List V) {s : Set V} {k : ℕ} (hu : ∀ v, v ∈ u ↔ v ∈ s)
    (ws : Fin k → List {v : V // v ∉ s}) {a b : V} (ha : a ∉ s) (hb : b ∉ s) :
    let p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
    (List.ofFn (insertIsolatedPerms u ws)).flatten.filter p =
      ((List.ofFn ws).flatten.map Subtype.val).filter p := by
  intro p
  have hmap : (List.ofFn (insertIsolatedPerms u ws)).map (List.filter p) =
      ((List.ofFn ws).map (List.map Subtype.val)).map (List.filter p) := by
    simp only [List.map_ofFn]
    congr 1
    funext i
    exact filter_insertIsolatedPerms_of_notMem u hu ws ha hb i
  rw [List.filter_flatten, hmap, ← List.filter_flatten, flatten_map_map]

/-- Inserting a permutation `u` of an isolated vertex set `s` into `k ≥ 2` words representing the
induced subgraph on `sᶜ` yields a word representing `G`. -/
theorem insertIsolatedPerms_represents {V : Type*} {G : SimpleGraph V} {u : List V} {s : Set V}
    {k : ℕ} (hk : 2 ≤ k) (hu : u.Nodup ∧ ∀ v, v ∈ u ↔ v ∈ s)
    (hiso : ∀ v ∈ s, G.IsIsolated v) {ws : Fin k → List {v : V // v ∉ s}}
    (hrep : (G.induce sᶜ).WordRepresents (List.ofFn ws).flatten) :
    G.WordRepresents (List.ofFn (insertIsolatedPerms u ws)).flatten := by
  classical
  let W := (List.ofFn (insertIsolatedPerms u ws)).flatten
  refine ⟨fun v ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hv : v ∈ s
    · refine List.mem_flatten.mpr ⟨insertIsolatedPerms u ws ⟨0, by omega⟩,
        List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
      simp [insertIsolatedPerms_apply, (hu.2 v).mpr hv]
    · obtain ⟨w, hw, hmem⟩ := List.mem_flatten.mp (hrep.1 ⟨v, hv⟩)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      refine List.mem_flatten.mpr ⟨insertIsolatedPerms u ws i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
      rw [insertIsolatedPerms_apply]
      split_ifs
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨v, hv⟩, hmem, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨v, hv⟩, hmem, rfl⟩)
  · have hpair_iso : ∀ {x y : V}, x ∈ s → ¬ G.Adj x y ∧ ¬ W.AlternatesIn x y := by
      intro x y hxs
      refine ⟨hiso x hxs y, ?_⟩
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk
      subst hk'
      let ws' := insertIsolatedPerms u ws
      have hof : List.ofFn ws' =
          ws' 0 :: ws' 1 :: List.ofFn (fun j : Fin k' ↦ ws' j.succ.succ) := by
        rw [List.ofFn_succ, List.ofFn_succ]; rfl
      have hw0 : ws' 0 = (ws 0).map Subtype.val ++ u := by simp [ws', insertIsolatedPerms_apply]
      have hw1 : ws' 1 = u.reverse ++ (ws 1).map Subtype.val := by
        have hodd : ¬ Even (Fin.mk 1 (by omega) : Fin (k' + 2)).1 := by simp
        change ws' ⟨1, by omega⟩ = _
        simp [ws', insertIsolatedPerms_apply, hodd]
      let p : V → Bool := fun z ↦ decide (z = x ∨ z = y)
      let uf := u.filter p
      have huf_ne : uf ≠ [] := List.ne_nil_of_mem
        (List.mem_filter.mpr ⟨(hu.2 x).mpr hxs, decide_eq_true (Or.inl rfl)⟩)
      have hW_eq : W = ((ws 0).map Subtype.val ++ (u ++ u.reverse)) ++
          ((ws 1).map Subtype.val ++ (List.ofFn (fun j : Fin k' ↦ ws' j.succ.succ)).flatten) := by
        change (List.ofFn ws').flatten = _
        rw [hof, List.flatten_cons, List.flatten_cons, hw0, hw1]
        simp only [List.append_assoc]
      have huf_dup : uf ++ uf.reverse = uf.dropLast ++
          uf.getLast huf_ne :: uf.getLast huf_ne :: uf.dropLast.reverse := by
        conv_lhs =>
          rw [← List.dropLast_append_getLast huf_ne, List.reverse_append, List.reverse_singleton]
        simp [List.append_assoc]
      rw [List.alternatesIn_iff_filter, hW_eq]
      simp only [List.filter_append, List.filter_reverse]
      have hfilt_eq : List.filter p (List.map Subtype.val (ws 0)) ++ (uf ++ uf.reverse) ++
          (List.filter p (List.map Subtype.val (ws 1)) ++
            List.filter p (List.ofFn fun j ↦ ws' j.succ.succ).flatten) =
          (List.filter p (List.map Subtype.val (ws 0)) ++ uf.dropLast) ++
            uf.getLast huf_ne :: uf.getLast huf_ne :: (uf.dropLast.reverse ++
              (List.filter p (List.map Subtype.val (ws 1)) ++
                List.filter p (List.ofFn fun j ↦ ws' j.succ.succ).flatten)) := by
        rw [huf_dup]
        simp only [List.append_assoc, List.cons_append]
      rw [hfilt_eq]
      intro ⟨_, hch⟩
      exact (List.isChain_append_cons_cons.mp hch).2.1 rfl
    by_cases ha : a ∈ s
    · exact iff_of_false (hpair_iso ha).1 (hpair_iso ha).2
    · by_cases hb : b ∈ s
      · have hsym := hpair_iso (x := b) (y := a) hb
        exact iff_of_false (fun h ↦ hsym.1 h.symm) (fun h ↦ hsym.2 h.symm)
      · have hfilt_eq : W.AlternatesIn a b ↔
            ((List.ofFn ws).flatten.map Subtype.val).AlternatesIn a b := by
          simp only [List.alternatesIn_iff_filter]
          rw [filter_flatten_insertIsolatedPerms_of_notMem u hu.2 ws ha hb]
        rw [hfilt_eq]
        have hab' : (⟨a, ha⟩ : {v : V // v ∉ s}) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
        have hmap_alt := List.alternatesIn_map_iff_of_injective Subtype.val_injective
          (⟨a, ha⟩ : {v : V // v ∉ s}) ⟨b, hb⟩ (List.ofFn ws).flatten
        exact (hrep.2 ⟨a, ha⟩ ⟨b, hb⟩ hab').trans hmap_alt.symm

/-- Adding finitely many isolated vertices preserves permutation `k`-representability for every
`k ≥ 2`. -/
theorem isPermKRepresentable_of_induce_compl_isolated {V : Type*} {G : SimpleGraph V}
    {s : Set V} [Finite s] {k : ℕ} (hk : 2 ≤ k) (hiso : ∀ v ∈ s, G.IsIsolated v)
    (hrep : (G.induce sᶜ).IsPermKRepresentable k) :
    G.IsPermKRepresentable k := by
  obtain ⟨_, ws, hws, hwr⟩ := hrep
  obtain ⟨u', hu'_nodup, hu'_mem⟩ := Finite.exists_univ_list s
  let u : List V := u'.map Subtype.val
  have hu : u.Nodup ∧ ∀ v, v ∈ u ↔ v ∈ s := by
    refine ⟨hu'_nodup.map Subtype.val_injective, fun v ↦ ?_⟩
    simp only [u, List.mem_map, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, hu'_mem ⟨v, hv⟩⟩⟩
  refine ⟨by omega, insertIsolatedPerms u ws,
    insertIsolatedPerms_isPermWord hu hws,
    insertIsolatedPerms_represents hk hu hiso hwr⟩

end IsolatedVertices

/-! ### 2. Complete Bipartite Step 2 Representation -/

section CompleteBipartite

/-- The 2-permutation word family used for complete bipartite graphs with parts `V₁` and `V₂`:
`0 ↦ V₁.toList ++ V₂.toList` and `1 ↦ V₁.toList.reverse ++ V₂.toList.reverse`. -/
@[expose] noncomputable def completeBipartitePerms {V : Type*} (V₁ V₂ : Finset V) :
    Fin 2 → List V
  | ⟨0, _⟩ => V₁.toList ++ V₂.toList
  | ⟨1, _⟩ => V₁.toList.reverse ++ V₂.toList.reverse

/-- Value of `completeBipartitePerms` at index `0`. -/
@[simp]
theorem completeBipartitePerms_zero {V : Type*} (V₁ V₂ : Finset V) :
    completeBipartitePerms V₁ V₂ 0 = V₁.toList ++ V₂.toList :=
  rfl

/-- Value of `completeBipartitePerms` at index `1`. -/
@[simp]
theorem completeBipartitePerms_one {V : Type*} (V₁ V₂ : Finset V) :
    completeBipartitePerms V₁ V₂ 1 = V₁.toList.reverse ++ V₂.toList.reverse :=
  rfl

/-- When `V₁` and `V₂` partition `Finset.univ`, both words in `completeBipartitePerms V₁ V₂` are
permutation words over `V`. -/
theorem completeBipartitePerms_isPermWord {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ) (i : Fin 2) :
    (completeBipartitePerms V₁ V₂ i).IsPermWord := by
  have hmem : ∀ v : V, v ∈ V₁.toList ++ V₂.toList := fun v ↦ by
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ v) with hv₁ | hv₂
    · exact List.mem_append_left _ (Finset.mem_toList.mpr hv₁)
    · exact List.mem_append_right _ (Finset.mem_toList.mpr hv₂)
  have hdisj_list : ∀ x, x ∈ V₁.toList → x ∈ V₂.toList → False := fun v hv₁ hv₂ ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hv₁) (Finset.mem_toList.mp hv₂)
  rcases i with ⟨_ | _ | i, hi⟩
  · exact ⟨nodup_append_disjoint_of_mem V₁.nodup_toList V₂.nodup_toList hdisj_list, hmem⟩
  · change (completeBipartitePerms V₁ V₂ 1).IsPermWord
    refine ⟨nodup_append_disjoint_of_mem (List.nodup_reverse.mpr V₁.nodup_toList)
        (List.nodup_reverse.mpr V₂.nodup_toList)
        (fun v hv₁ hv₂ ↦ hdisj_list v (List.mem_reverse.mp hv₁) (List.mem_reverse.mp hv₂)),
      fun v ↦ ?_⟩
    simpa only [completeBipartitePerms_one, List.mem_append, List.mem_reverse] using
      List.mem_append.mp (hmem v)
  · omega

/-- If `G` is complete bipartite with bipartition `(V₁, V₂)` covering `V`, then the concatenation
of `completeBipartitePerms V₁ V₂` represents `G`. -/
theorem completeBipartitePerms_represents {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hcomp : ∀ a ∈ V₁, V₂ ⊆ G.neighborFinset a) :
    G.WordRepresents (List.ofFn (completeBipartitePerms V₁ V₂)).flatten := by
  let ws := completeBipartitePerms V₁ V₂
  have hws : ∀ i, (ws i).IsPermWord := completeBipartitePerms_isPermWord hdisj huniv
  have hL_ne : List.ofFn ws ≠ [] := by rw [← List.length_pos_iff, List.length_ofFn]; omega
  have hL_ws : ∀ w ∈ List.ofFn ws, w.IsPermWord := List.forall_mem_ofFn_iff.mpr hws
  have hw0_mem : ws 0 ∈ List.ofFn ws := List.mem_ofFn.mpr ⟨0, rfl⟩
  have hw1_mem : ws 1 ∈ List.ofFn ws := List.mem_ofFn.mpr ⟨1, rfl⟩
  refine ⟨fun v ↦ List.mem_flatten.mpr ⟨ws 0, hw0_mem, (hws 0).2 v⟩, fun a b hab ↦ ?_⟩
  have hcross : ∀ {x y : V}, x ∈ V₁ → y ∈ V₂ →
      G.Adj x y ∧ (List.ofFn ws).flatten.AlternatesIn x y := by
    intro x y hx hy
    have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
    refine ⟨(G.mem_neighborFinset x y).mp (hcomp x hx hy), ?_⟩
    rw [List.alternatesIn_flatten_ofFn_iff (by omega) hws hne]
    refine Or.inl fun i ↦ ?_
    rcases i with ⟨_ | _ | i, hi⟩
    · exact pair_sublist_of_mem_append (Finset.mem_toList.mpr hx) (Finset.mem_toList.mpr hy)
    · exact pair_sublist_of_mem_append
        (List.mem_reverse.mpr (Finset.mem_toList.mpr hx))
        (List.mem_reverse.mpr (Finset.mem_toList.mpr hy))
    · omega
  have hsame : ∀ {x y : V}, x ≠ y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) →
      ¬ G.Adj x y ∧ ¬ (List.ofFn ws).flatten.AlternatesIn x y := by
    intro x y hne hpart
    refine ⟨fun hadj ↦ ?_, fun halt ↦ ?_⟩
    · rcases hpart with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Finset.disjoint_left.mp hdisj hy (hbip.mem_of_mem_adj hx hadj)
      · exact Finset.disjoint_left.mp hdisj (hbip.mem_of_mem_adj' hy hadj) hx
    · have hkill : ∀ {S : Finset V}, x ∈ S → y ∈ S →
          (∀ {l : List V}, l.Sublist S.toList → l.Sublist (ws 0)) →
          (∀ {l : List V}, l.Sublist S.toList.reverse → l.Sublist (ws 1)) → False := by
        intro S hxS hyS hl0 hl1
        rcases sublist_or_sublist_rev_of_mem (Finset.mem_toList.mpr hxS)
            (Finset.mem_toList.mpr hyS) hne with hsub | hsub
        · exact not_alternatesIn_of_sublists hL_ne hL_ws hne hw0_mem (hl0 hsub) hw1_mem
            (hl1 (List.reverse_sublist.mpr hsub)) halt
        · exact not_alternatesIn_of_sublists hL_ne hL_ws hne hw1_mem
            (hl1 (List.reverse_sublist.mpr hsub)) hw0_mem (hl0 hsub) halt
      rcases hpart with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hkill hx hy (fun h ↦ h.trans (List.sublist_append_left _ _))
          (fun h ↦ h.trans (List.sublist_append_left _ _))
      · exact hkill hx hy (fun h ↦ h.trans (List.sublist_append_right _ _))
          (fun h ↦ h.trans (List.sublist_append_right _ _))
  rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ a) with ha | ha <;>
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ b) with hb | hb
  · exact iff_of_false (hsame hab (Or.inl ⟨ha, hb⟩)).1 (hsame hab (Or.inl ⟨ha, hb⟩)).2
  · exact iff_of_true (hcross ha hb).1 (hcross ha hb).2
  · exact iff_of_true (hcross hb ha).1.symm (hcross hb ha).2.symm
  · exact iff_of_false (hsame hab (Or.inr ⟨ha, hb⟩)).1 (hsame hab (Or.inr ⟨ha, hb⟩)).2

/-- Every finite complete bipartite graph is permutation `2`-representable. -/
theorem isPermKRepresentable_two_of_complete_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hcomp : ∀ a ∈ V₁, V₂ ⊆ G.neighborFinset a) :
    G.IsPermKRepresentable 2 :=
  ⟨by omega, completeBipartitePerms V₁ V₂,
    completeBipartitePerms_isPermWord hdisj huniv,
    completeBipartitePerms_represents hdisj huniv hbip hcomp⟩

end CompleteBipartite

/-! ### 3. Step 6 Word Construction and Validity Criterion on `Fin (m + n)` -/

section StepSix

private def stepSixW0 (m n k₁ : ℕ) : List (Fin (m + n)) :=
  (finIco (m + n) 1 m).reverse ++ finIco (m + n) m (m + k₁) ++
    finIco (m + n) 0 1 ++ finIco (m + n) (m + k₁) (m + n)

private def stepSixMiddleWord {m n : ℕ} (G' : SimpleGraph (Fin (m + n))) [DecidableRel G'.Adj]
    (i : Fin (m + n)) : List (Fin (m + n)) :=
  finIco (m + n) 0 i.1 ++ finIco (m + n) (i.1 + 1) m ++
    ((finIco (m + n) m (m + n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse ++ [i] ++
    ((finIco (m + n) m (m + n)).filter (fun j ↦ G'.Adj i j)).reverse

private def stepSixUnivWord (m n : ℕ) : List (Fin (m + n)) :=
  finIco (m + n) 0 m ++ (finIco (m + n) m (m + n)).reverse

/-- The list of permutation words over `Fin (m + n)` produced by Step 6 of the relabeling
algorithm when `0` has `k₁` non-neighbors in `{j | m ≤ j.1}`. -/
@[expose] def stepSixPerms {m n : ℕ} (G' : SimpleGraph (Fin (m + n))) [DecidableRel G'.Adj]
    (k₁ : ℕ) : List (List (Fin (m + n))) :=
  let ico : ℕ → ℕ → List (Fin (m + n)) := fun a b ↦
    (List.finRange (m + n)).filter (fun x : Fin (m + n) ↦ decide (a ≤ x.1 ∧ x.1 < b))
  let w0 : List (Fin (m + n)) :=
    (ico 1 m).reverse ++ ico m (m + k₁) ++ ico 0 1 ++ ico (m + k₁) (m + n)
  let middle : List (List (Fin (m + n))) :=
    (ico 1 m).filterMap fun i ↦
      if ∃ j ∈ ico m (m + n), ¬ G'.Adj i j then
        some (ico 0 i.1 ++ ico (i.1 + 1) m ++
          ((ico m (m + n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse ++ [i] ++
          ((ico m (m + n)).filter (fun j ↦ G'.Adj i j)).reverse)
      else none
  let univ : List (List (Fin (m + n))) :=
    if ∃ i ∈ ico 0 m, ∀ j ∈ ico m (m + n), G'.Adj i j then
      [ico 0 m ++ (ico m (m + n)).reverse]
    else []
  w0 :: middle ++ univ

private lemma stepSixPerms_eq {m n : ℕ} (G' : SimpleGraph (Fin (m + n))) [DecidableRel G'.Adj]
    (k₁ : ℕ) :
    stepSixPerms G' k₁ =
      stepSixW0 m n k₁ ::
        ((finIco (m + n) 1 m).filterMap fun i ↦
          if ∃ j ∈ finIco (m + n) m (m + n), ¬ G'.Adj i j then
            some (stepSixMiddleWord G' i)
          else none) ++
        (if ∃ i ∈ finIco (m + n) 0 m, ∀ j ∈ finIco (m + n) m (m + n), G'.Adj i j then
          [stepSixUnivWord m n]
        else []) :=
  rfl

private lemma stepSixW0_isPermWord {m n k₁ : ℕ} (hm : 1 ≤ m) :
    (stepSixW0 m n k₁).IsPermWord := by
  rw [stepSixW0, List.isPermWord_iff]
  have h12 : ((finIco (m + n) 1 m).reverse ++ finIco (m + n) m (m + k₁)).Nodup :=
    nodup_append_disjoint_of_mem (List.nodup_reverse.mpr (finIco_nodup _ _ _))
      (finIco_nodup _ _ _) fun x hx₁ hx₂ ↦ by
        rw [List.mem_reverse, mem_finIco] at hx₁; rw [mem_finIco] at hx₂; omega
  have h123 : (((finIco (m + n) 1 m).reverse ++ finIco (m + n) m (m + k₁)) ++
      finIco (m + n) 0 1).Nodup :=
    nodup_append_disjoint_of_mem h12 (finIco_nodup _ _ _) fun x hx₁₂ hx₃ ↦ by
      simp only [List.mem_append, List.mem_reverse, mem_finIco] at hx₁₂ hx₃; omega
  refine ⟨nodup_append_disjoint_of_mem h123 (finIco_nodup _ _ _) fun x hx₁₂₃ hx₄ ↦ ?_,
      fun x ↦ ?_⟩
  · simp only [List.mem_append, List.mem_reverse, mem_finIco] at hx₁₂₃ hx₄; omega
  · simp only [List.mem_append, List.mem_reverse, mem_finIco]; have hx := x.isLt; omega

private lemma stepSixMiddleWord_isPermWord {m n : ℕ} (G' : SimpleGraph (Fin (m + n)))
    [DecidableRel G'.Adj] {i : Fin (m + n)} (him : 1 ≤ i.1 ∧ i.1 < m) :
    (stepSixMiddleWord G' i).IsPermWord := by
  rw [stepSixMiddleWord, List.isPermWord_iff]
  let lA := finIco (m + n) 0 i.1
  let lB := finIco (m + n) (i.1 + 1) m
  let lC := ((finIco (m + n) m (m + n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse
  let lE := ((finIco (m + n) m (m + n)).filter (fun j ↦ G'.Adj i j)).reverse
  have hAB : (lA ++ lB).Nodup :=
    nodup_append_disjoint_of_mem (finIco_nodup _ _ _) (finIco_nodup _ _ _) fun x h1 h2 ↦ by
      simp only [lA, lB, mem_finIco] at h1 h2; omega
  have hABC : ((lA ++ lB) ++ lC).Nodup :=
    nodup_append_disjoint_of_mem hAB (List.nodup_reverse.mpr ((finIco_nodup _ _ _).filter _))
      fun x h1 h2 ↦ by
        simp only [lA, lB, lC, List.mem_append, List.mem_reverse, List.mem_filter,
          mem_finIco] at h1 h2; omega
  have hABCD : (((lA ++ lB) ++ lC) ++ [i]).Nodup :=
    nodup_append_disjoint_of_mem hABC (List.nodup_singleton i) fun x h1 h2 ↦ by
      simp only [lA, lB, lC, List.mem_append, List.mem_reverse, List.mem_filter,
        mem_finIco, List.mem_singleton] at h1 h2
      subst h2; omega
  refine ⟨nodup_append_disjoint_of_mem hABCD
      (List.nodup_reverse.mpr ((finIco_nodup _ _ _).filter _)) fun x h1 h2 ↦ ?_, fun x ↦ ?_⟩
  · simp only [List.mem_append, List.mem_reverse, List.mem_filter, mem_finIco,
      List.mem_singleton] at h1 h2
    rcases h1 with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨⟨_, _⟩, hnot⟩) | rfl
    · omega
    · omega
    · exact of_decide_eq_true hnot (of_decide_eq_true h2.2)
    · omega
  · simp only [List.mem_append, List.mem_reverse, List.mem_filter, mem_finIco,
      List.mem_singleton, decide_eq_true_eq]
    have hx := x.isLt
    by_cases hx0 : x.1 < i.1
    · left; left; left; left; exact ⟨Nat.zero_le _, hx0⟩
    · by_cases hxi : x = i
      · left; right; exact hxi
      · have hne : x.1 ≠ i.1 := fun h ↦ hxi (Fin.ext h)
        by_cases hxm : x.1 < m
        · left; left; left; right; exact ⟨by omega, hxm⟩
        · by_cases hadj : G'.Adj i x
          · right; exact ⟨⟨by omega, hx⟩, hadj⟩
          · left; left; right; exact ⟨⟨by omega, hx⟩, hadj⟩

private lemma stepSixUnivWord_isPermWord (m n : ℕ) : (stepSixUnivWord m n).IsPermWord := by
  rw [stepSixUnivWord, List.isPermWord_iff]
  refine ⟨nodup_append_disjoint_of_mem (finIco_nodup _ _ _)
      (List.nodup_reverse.mpr (finIco_nodup _ _ _)) fun x h1 h2 ↦ by
        rw [mem_finIco] at h1; rw [List.mem_reverse, mem_finIco] at h2; omega,
      fun x ↦ ?_⟩
  simp only [List.mem_append, List.mem_reverse, mem_finIco]; have hx := x.isLt; omega

/-- Every word in `stepSixPerms G' k₁` is a permutation word over `Fin (m + n)` when `2 ≤ m`. -/
theorem stepSixPerms_isPermWord {m n : ℕ} (G' : SimpleGraph (Fin (m + n))) [DecidableRel G'.Adj]
    (k₁ : ℕ) (hm : 2 ≤ m) {w : List (Fin (m + n))} (hw : w ∈ stepSixPerms G' k₁) :
    w.IsPermWord := by
  rw [stepSixPerms_eq] at hw
  rcases List.mem_cons.mp hw with rfl | hw'
  · exact stepSixW0_isPermWord (by omega)
  · rcases List.mem_append.mp hw' with hw_mid | hw_univ
    · obtain ⟨i, hi, hw_some⟩ := List.mem_filterMap.mp hw_mid
      by_cases hex : ∃ j ∈ finIco (m + n) m (m + n), ¬ G'.Adj i j
      · simp only [hex, ↓reduceIte, Option.some.injEq] at hw_some
        subst hw_some
        exact stepSixMiddleWord_isPermWord G' (mem_finIco.mp hi)
      · simp only [hex, ↓reduceIte, reduceCtorEq] at hw_some
    · by_cases hex : ∃ i ∈ finIco (m + n) 0 m, ∀ j ∈ finIco (m + n) m (m + n), G'.Adj i j
      · simp only [hex, ↓reduceIte, List.mem_singleton] at hw_univ
        subst hw_univ
        exact stepSixUnivWord_isPermWord m n
      · simp only [hex, ↓reduceIte, List.not_mem_nil] at hw_univ

private lemma mem_stepSixPerms_middle {m n : ℕ} {G' : SimpleGraph (Fin (m + n))}
    [DecidableRel G'.Adj] {k₁ : ℕ} {i : Fin (m + n)} (hi1 : 1 ≤ i.1) (him : i.1 < m)
    (hex : ∃ j ∈ finIco (m + n) m (m + n), ¬ G'.Adj i j) :
    stepSixMiddleWord G' i ∈ stepSixPerms G' k₁ := by
  rw [stepSixPerms_eq]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr ?_))
  exact ⟨i, mem_finIco.mpr ⟨hi1, him⟩, by simp [hex]⟩

private lemma mem_stepSixPerms_univ {m n : ℕ} {G' : SimpleGraph (Fin (m + n))}
    [DecidableRel G'.Adj] {k₁ : ℕ}
    (hex : ∃ i ∈ finIco (m + n) 0 m, ∀ j ∈ finIco (m + n) m (m + n), G'.Adj i j) :
    stepSixUnivWord m n ∈ stepSixPerms G' k₁ := by
  rw [stepSixPerms_eq]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [hex]))

private lemma stepSixW0_sublist_left_right {m n k₁ : ℕ} {a b : Fin (m + n)}
    (ha : a.1 < m) (hb : m ≤ b.1) (h0 : a.1 = 0 → m + k₁ ≤ b.1) :
    [a, b].Sublist (stepSixW0 m n k₁) := by
  rw [stepSixW0]
  have ha_mem : a ∈ (finIco (m + n) 1 m).reverse ++ finIco (m + n) m (m + k₁) ++
      finIco (m + n) 0 1 := by
    by_cases ha0 : a.1 = 0
    · exact List.mem_append_right _ (mem_finIco.mpr ⟨Nat.zero_le _, by omega⟩)
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_reverse.mpr (mem_finIco.mpr ⟨by omega, ha⟩)))
  by_cases hbk : b.1 < m + k₁
  · have ha0 : a.1 ≠ 0 := fun h ↦ absurd hbk (not_lt_of_ge (h0 h))
    exact ((pair_sublist_of_mem_append
        (List.mem_reverse.mpr (mem_finIco.mpr ⟨by omega, ha⟩))
        (mem_finIco.mpr ⟨hb, hbk⟩)).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _)
  · exact pair_sublist_of_mem_append ha_mem (mem_finIco.mpr ⟨by omega, b.isLt⟩)

private lemma stepSixW0_sublist_V2 {m n k₁ : ℕ} {a b : Fin (m + n)}
    (hb : m ≤ b.1) (hba : b.1 < a.1) :
    [b, a].Sublist (stepSixW0 m n k₁) := by
  rw [stepSixW0]
  have ha : m ≤ a.1 := le_trans hb (le_of_lt hba)
  have hne : b ≠ a := fun h ↦ by omega
  by_cases hak : a.1 < m + k₁
  · exact ((pair_sublist_of_pairwise (finIco_pairwise_lt _ _ _)
        (mem_finIco.mpr ⟨hb, by omega⟩) (mem_finIco.mpr ⟨ha, hak⟩) hne (by omega)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _)
  · by_cases hbk : b.1 < m + k₁
    · exact pair_sublist_of_mem_append
        (List.mem_append_left _ (List.mem_append_right _ (mem_finIco.mpr ⟨hb, hbk⟩)))
        (mem_finIco.mpr ⟨by omega, a.isLt⟩)
    · exact (pair_sublist_of_pairwise (finIco_pairwise_lt _ _ _)
        (mem_finIco.mpr ⟨by omega, b.isLt⟩) (mem_finIco.mpr ⟨by omega, a.isLt⟩)
        hne (by omega)).trans (List.sublist_append_right _ _)

private lemma stepSixMiddleWord_sublist_V2 {m n : ℕ} {G' : SimpleGraph (Fin (m + n))}
    [DecidableRel G'.Adj] {i a b : Fin (m + n)}
    (ha : m ≤ a.1) (hb : m ≤ b.1) (hba : b.1 < a.1) (hbi : G'.Adj i b) :
    [a, b].Sublist (stepSixMiddleWord G' i) := by
  rw [stepSixMiddleWord]
  have hne : a ≠ b := fun h ↦ by omega
  let lNon := ((finIco (m + n) m (m + n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse
  let lAdj := ((finIco (m + n) m (m + n)).filter (fun j ↦ G'.Adj i j)).reverse
  have hb_mem : b ∈ lAdj := List.mem_reverse.mpr
    (List.mem_filter.mpr ⟨mem_finIco.mpr ⟨hb, b.isLt⟩, decide_eq_true hbi⟩)
  by_cases hai : G'.Adj i a
  · have ha_mem : a ∈ lAdj := List.mem_reverse.mpr
      (List.mem_filter.mpr ⟨mem_finIco.mpr ⟨ha, a.isLt⟩, decide_eq_true hai⟩)
    exact (pair_sublist_of_pairwise
      (List.pairwise_reverse.mpr ((finIco_pairwise_lt _ _ _).filter _))
      ha_mem hb_mem hne (by omega)).trans (List.sublist_append_right _ _)
  · have ha_mem : a ∈ finIco (m + n) 0 i.1 ++ finIco (m + n) (i.1 + 1) m ++ lNon ++ [i] :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr
        (List.mem_filter.mpr ⟨mem_finIco.mpr ⟨ha, a.isLt⟩, decide_eq_true hai⟩)))
    exact pair_sublist_of_mem_append ha_mem hb_mem

private lemma stepSix_adj_sublist {m n k₁ : ℕ} {G' : SimpleGraph (Fin (m + n))}
    [DecidableRel G'.Adj] (hm : 2 ≤ m)
    (h0 : ∀ j : Fin (m + n), m ≤ j.1 → (j.1 < m + k₁ ↔ ¬ G'.Adj ⟨0, by omega⟩ j))
    {a b : Fin (m + n)} (ha : a.1 < m) (hb : m ≤ b.1) (hadj : G'.Adj a b)
    {w : List (Fin (m + n))} (hw : w ∈ stepSixPerms G' k₁) :
    [a, b].Sublist w := by
  rw [stepSixPerms_eq] at hw
  rcases List.mem_cons.mp hw with rfl | hw'
  · refine stepSixW0_sublist_left_right ha hb fun ha0 ↦ ?_
    have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
    have hnot : ¬ b.1 < m + k₁ := fun hlt ↦ (h0 b hb).mp hlt (ha_eq ▸ hadj)
    omega
  · rcases List.mem_append.mp hw' with hw_mid | hw_univ
    · obtain ⟨i, _, hw_some⟩ := List.mem_filterMap.mp hw_mid
      by_cases hex : ∃ j ∈ finIco (m + n) m (m + n), ¬ G'.Adj i j
      · simp only [hex, ↓reduceIte, Option.some.injEq] at hw_some
        subst hw_some
        rw [stepSixMiddleWord]
        by_cases hai : a = i
        · subst hai
          exact pair_sublist_of_mem_append (List.mem_append_right _ List.mem_cons_self)
            (List.mem_reverse.mpr
              (List.mem_filter.mpr ⟨mem_finIco.mpr ⟨hb, b.isLt⟩, decide_eq_true hadj⟩))
        · have ha_mem : a ∈ finIco (m + n) 0 i.1 ++ finIco (m + n) (i.1 + 1) m := by
            have hne : a.1 ≠ i.1 := fun h ↦ hai (Fin.ext h)
            by_cases hlt : a.1 < i.1
            · exact List.mem_append_left _ (mem_finIco.mpr ⟨Nat.zero_le _, hlt⟩)
            · exact List.mem_append_right _ (mem_finIco.mpr ⟨by omega, ha⟩)
          have hb_mem : b ∈ ((finIco (m + n) m (m + n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse ++
              [i] ++ ((finIco (m + n) m (m + n)).filter (fun j ↦ G'.Adj i j)).reverse := by
            by_cases hbi : G'.Adj i b
            · exact List.mem_append_right _ (List.mem_reverse.mpr
                (List.mem_filter.mpr ⟨mem_finIco.mpr ⟨hb, b.isLt⟩, decide_eq_true hbi⟩))
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr
                (List.mem_filter.mpr ⟨mem_finIco.mpr ⟨hb, b.isLt⟩, decide_eq_true hbi⟩)))
          simpa only [List.append_assoc] using pair_sublist_of_mem_append ha_mem hb_mem
      · simp only [hex, ↓reduceIte, reduceCtorEq] at hw_some
    · by_cases hex : ∃ i ∈ finIco (m + n) 0 m, ∀ j ∈ finIco (m + n) m (m + n), G'.Adj i j
      · simp only [hex, ↓reduceIte, List.mem_singleton] at hw_univ
        subst hw_univ
        exact pair_sublist_of_mem_append (mem_finIco.mpr ⟨Nat.zero_le _, ha⟩)
          (List.mem_reverse.mpr (mem_finIco.mpr ⟨hb, b.isLt⟩))
      · simp only [hex, ↓reduceIte, List.not_mem_nil] at hw_univ

/-- Correctness of Step 6 on `Fin (m + n)` under the sharp private-leaf separation condition on
`N(0)`: if `q` precedes `p` in `N(0)` and `0` is the sole neighbor of `q`, then `0` is also the
sole neighbor of `p`. -/
theorem stepSixPerms_represents {m n : ℕ} (G' : SimpleGraph (Fin (m + n))) [DecidableRel G'.Adj]
    (k₁ : ℕ) (hm : 2 ≤ m)
    (hbip : G'.IsBipartiteWith {i : Fin (m + n) | i.1 < m} {j : Fin (m + n) | m ≤ j.1})
    (hiso : ∀ i : Fin (m + n), ¬ G'.IsIsolated i)
    (h0 : ∀ j : Fin (m + n), m ≤ j.1 → (j.1 < m + k₁ ↔ ¬ G'.Adj ⟨0, by omega⟩ j))
    (hsep : ∀ p q : Fin (m + n), m + k₁ ≤ q.1 → q.1 < p.1 →
      (∀ r : Fin (m + n), G'.Adj r q → r.1 = 0) →
      (∀ r : Fin (m + n), G'.Adj r p → r.1 = 0)) :
    G'.WordRepresents (stepSixPerms G' k₁).flatten := by
  let L := stepSixPerms G' k₁
  have hL_eq : L = stepSixPerms G' k₁ := rfl
  have hL_ne : L ≠ [] := by dsimp [L]; rw [stepSixPerms_eq]; exact List.cons_ne_nil _ _
  have hL_ws : ∀ w ∈ L, w.IsPermWord := fun _ hw ↦ stepSixPerms_isPermWord G' k₁ hm hw
  have hw0_mem : stepSixW0 m n k₁ ∈ L := by
    dsimp [L]; rw [stepSixPerms_eq]; exact List.mem_cons_self
  refine ⟨fun v ↦ List.mem_flatten.mpr ⟨stepSixW0 m n k₁, hw0_mem, (hL_ws _ hw0_mem).2 v⟩, ?_⟩
  intro a b hab
  refine ⟨fun hadj ↦ ?_, fun halt ↦ ?_⟩
  · rw [List.alternatesIn_flatten_iff hL_ne hL_ws hab]
    rcases hbip.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl fun w hw ↦ stepSix_adj_sublist hm h0 ha hb hadj hw
    · exact Or.inr fun w hw ↦ stepSix_adj_sublist hm h0 hb ha hadj.symm hw
  · by_contra hnot_adj
    have hnot : ∀ {x y : Fin (m + n)}, x ≠ y → ¬ G'.Adj x y → x.1 ≤ y.1 →
        ¬ L.flatten.AlternatesIn x y := by
      intro x y hne hnadj hxy halt'
      by_cases hxm : x.1 < m
      · by_cases hym : y.1 < m
        · have hy_pos : 1 ≤ y.1 := by
            have : x.1 ≠ y.1 := fun h ↦ hne (Fin.ext h)
            omega
          have hyx : [y, x].Sublist (stepSixW0 m n k₁) := by
            rw [stepSixW0]
            by_cases hx0 : x.1 = 0
            · exact (pair_sublist_of_mem_append
                  (List.mem_append_left _ (List.mem_reverse.mpr (mem_finIco.mpr ⟨hy_pos, hym⟩)))
                  (mem_finIco.mpr ⟨Nat.zero_le _, by omega⟩)).trans
                (List.sublist_append_left _ _)
            · exact ((pair_sublist_of_pairwise (finIco_reverse_pairwise_gt _ _ _)
                  (List.mem_reverse.mpr (mem_finIco.mpr ⟨hy_pos, hym⟩))
                  (List.mem_reverse.mpr (mem_finIco.mpr ⟨by omega, hxm⟩)) hne.symm
                  (by omega)).trans (List.sublist_append_left _ _)).trans
                (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
          by_cases hex : ∃ j ∈ finIco (m + n) m (m + n), ¬ G'.Adj y j
          · have hxy_sub : [x, y].Sublist (stepSixMiddleWord G' y) := by
              rw [stepSixMiddleWord]
              have hx_mem : x ∈ finIco (m + n) 0 y.1 ++ finIco (m + n) (y.1 + 1) m ++
                  ((finIco (m + n) m (m + n)).filter (fun j ↦ ¬ G'.Adj y j)).reverse :=
                List.mem_append_left _ (List.mem_append_left _
                  (mem_finIco.mpr ⟨Nat.zero_le _, lt_of_le_of_ne hxy (fun h ↦ hne (Fin.ext h))⟩))
              exact (pair_sublist_of_mem_append hx_mem List.mem_cons_self).trans
                (List.sublist_append_left _ _)
            exact not_alternatesIn_of_sublists hL_ne hL_ws hne
              (mem_stepSixPerms_middle hy_pos hym hex) hxy_sub hw0_mem hyx halt'
          · push Not at hex
            have hlt : x.1 < y.1 := lt_of_le_of_ne hxy (fun h ↦ hne (Fin.ext h))
            have hxy_sub : [x, y].Sublist (stepSixUnivWord m n) :=
              (pair_sublist_of_pairwise (finIco_pairwise_lt _ _ _)
                (mem_finIco.mpr ⟨Nat.zero_le _, hxm⟩) (mem_finIco.mpr ⟨Nat.zero_le _, hym⟩)
                hne (by omega)).trans (List.sublist_append_left _ _)
            exact not_alternatesIn_of_sublists hL_ne hL_ws hne
              (mem_stepSixPerms_univ ⟨y, mem_finIco.mpr ⟨Nat.zero_le _, hym⟩, hex⟩)
              hxy_sub hw0_mem hyx halt'
        · have hy_ge : m ≤ y.1 := by omega
          by_cases hx0 : x.1 = 0
          · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
            have hyk : y.1 < m + k₁ := (h0 y hy_ge).mpr (hx_eq ▸ hnadj)
            have hyx : [y, x].Sublist (stepSixW0 m n k₁) := by
              rw [stepSixW0]
              exact (pair_sublist_of_mem_append
                  (List.mem_append_right _ (mem_finIco.mpr ⟨hy_ge, hyk⟩))
                  (mem_finIco.mpr ⟨Nat.zero_le _, by omega⟩)).trans
                (List.sublist_append_left _ _)
            have hyi := hiso y
            rw [SimpleGraph.IsIsolated] at hyi
            push Not at hyi
            obtain ⟨c, hcy⟩ := hyi
            have hcm : c.1 < m := hbip.mem_of_mem_adj' hy_ge hcy.symm
            have hc_pos : 1 ≤ c.1 := by
              by_contra hc0
              exact hnadj (hx_eq ▸ (Fin.ext (by omega) : c = ⟨0, by omega⟩) ▸ hcy.symm)
            by_cases hex : ∃ j ∈ finIco (m + n) m (m + n), ¬ G'.Adj c j
            · have hxy_sub : [x, y].Sublist (stepSixMiddleWord G' c) := by
                rw [stepSixMiddleWord]
                have hx_mem : x ∈ finIco (m + n) 0 c.1 ++ finIco (m + n) (c.1 + 1) m ++
                    ((finIco (m + n) m (m + n)).filter (fun j ↦ ¬ G'.Adj c j)).reverse ++
                    [c] :=
                  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (mem_finIco.mpr ⟨Nat.zero_le _, by omega⟩)))
                have hy_mem :
                    y ∈ ((finIco (m + n) m (m + n)).filter (fun j ↦ G'.Adj c j)).reverse :=
                  List.mem_reverse.mpr
                    (List.mem_filter.mpr ⟨mem_finIco.mpr ⟨hy_ge, y.isLt⟩, decide_eq_true hcy.symm⟩)
                exact pair_sublist_of_mem_append hx_mem hy_mem
              exact not_alternatesIn_of_sublists hL_ne hL_ws hne
                (mem_stepSixPerms_middle hc_pos hcm hex) hxy_sub hw0_mem hyx halt'
            · push Not at hex
              have hxy_sub : [x, y].Sublist (stepSixUnivWord m n) :=
                pair_sublist_of_mem_append (mem_finIco.mpr ⟨Nat.zero_le _, hxm⟩)
                  (List.mem_reverse.mpr (mem_finIco.mpr ⟨hy_ge, y.isLt⟩))
              exact not_alternatesIn_of_sublists hL_ne hL_ws hne
                (mem_stepSixPerms_univ ⟨c, mem_finIco.mpr ⟨Nat.zero_le _, hcm⟩, hex⟩)
                hxy_sub hw0_mem hyx halt'
          · have hx_pos : 1 ≤ x.1 := by omega
            have hxy_sub : [x, y].Sublist (stepSixW0 m n k₁) :=
              stepSixW0_sublist_left_right hxm hy_ge (fun h ↦ absurd h hx0)
            have hyx_sub : [y, x].Sublist (stepSixMiddleWord G' x) := by
              rw [stepSixMiddleWord]
              have hy_mem : y ∈ finIco (m + n) 0 x.1 ++ finIco (m + n) (x.1 + 1) m ++
                  ((finIco (m + n) m (m + n)).filter (fun j ↦ ¬ G'.Adj x j)).reverse :=
                List.mem_append_right _ (List.mem_reverse.mpr
                  (List.mem_filter.mpr ⟨mem_finIco.mpr ⟨hy_ge, y.isLt⟩, decide_eq_true hnadj⟩))
              exact (pair_sublist_of_mem_append hy_mem List.mem_cons_self).trans
                (List.sublist_append_left _ _)
            exact not_alternatesIn_of_sublists hL_ne hL_ws hne hw0_mem hxy_sub
              (mem_stepSixPerms_middle hx_pos hxm ⟨y, mem_finIco.mpr ⟨hy_ge, y.isLt⟩, hnadj⟩)
              hyx_sub halt'
      · have hx_ge : m ≤ x.1 := by omega
        have hy_ge : m ≤ y.1 := by omega
        have hlt : x.1 < y.1 := lt_of_le_of_ne hxy (fun h ↦ hne (Fin.ext h))
        have hxy_sub : [x, y].Sublist (stepSixW0 m n k₁) := stepSixW0_sublist_V2 hx_ge hlt
        by_cases hex_r : ∃ r : Fin (m + n), r.1 ≠ 0 ∧ G'.Adj r x
        · obtain ⟨r, hr0, hrx⟩ := hex_r
          have hrm : r.1 < m := hbip.mem_of_mem_adj' hx_ge hrx
          have hr_pos : 1 ≤ r.1 := by omega
          by_cases hex : ∃ j ∈ finIco (m + n) m (m + n), ¬ G'.Adj r j
          · exact not_alternatesIn_of_sublists hL_ne hL_ws hne hw0_mem hxy_sub
              (mem_stepSixPerms_middle hr_pos hrm hex)
              (stepSixMiddleWord_sublist_V2 hy_ge hx_ge hlt hrx) halt'
          · push Not at hex
            have hyx_sub : [y, x].Sublist (stepSixUnivWord m n) :=
              (pair_sublist_of_pairwise (finIco_reverse_pairwise_gt _ _ _)
                (List.mem_reverse.mpr (mem_finIco.mpr ⟨hy_ge, y.isLt⟩))
                (List.mem_reverse.mpr (mem_finIco.mpr ⟨hx_ge, x.isLt⟩))
                hne.symm (by omega)).trans (List.sublist_append_right _ _)
            exact not_alternatesIn_of_sublists hL_ne hL_ws hne hw0_mem hxy_sub
              (mem_stepSixPerms_univ ⟨r, mem_finIco.mpr ⟨Nat.zero_le _, hrm⟩, hex⟩)
              hyx_sub halt'
        · have hx_priv : ∀ r : Fin (m + n), G'.Adj r x → r.1 = 0 :=
            fun r hr ↦ by_contra fun h0r ↦ hex_r ⟨r, h0r, hr⟩
          have hxniso := hiso x
          rw [SimpleGraph.IsIsolated] at hxniso
          push Not at hxniso
          obtain ⟨r₀, hr₀⟩ := hxniso
          have h0x : G'.Adj ⟨0, by omega⟩ x :=
            (Fin.ext (hx_priv r₀ hr₀.symm) : r₀ = ⟨0, by omega⟩) ▸ hr₀.symm
          have hxk : m + k₁ ≤ x.1 := by
            by_contra hlt_k
            exact (h0 x hx_ge).mp (by omega) h0x
          have hy_priv : ∀ r : Fin (m + n), G'.Adj r y → r.1 = 0 := hsep y x hxk hlt hx_priv
          let x₁ : Fin (m + n) := ⟨1, by omega⟩
          have hx₁_not_x : ¬ G'.Adj x₁ x := fun h ↦ by simpa [x₁] using hx_priv x₁ h
          have hx₁_not_y : ¬ G'.Adj x₁ y := fun h ↦ by simpa [x₁] using hy_priv x₁ h
          have hyx_sub : [y, x].Sublist (stepSixMiddleWord G' x₁) := by
            rw [stepSixMiddleWord]
            let lNon := ((finIco (m + n) m (m + n)).filter (fun j ↦ ¬ G'.Adj x₁ j)).reverse
            have hpair : lNon.Pairwise (fun u v : Fin (m + n) ↦ v.1 < u.1) :=
              List.pairwise_reverse.mpr ((finIco_pairwise_lt _ _ _).filter _)
            exact (((pair_sublist_of_pairwise hpair
                (List.mem_reverse.mpr (List.mem_filter.mpr
                  ⟨mem_finIco.mpr ⟨hy_ge, y.isLt⟩, decide_eq_true hx₁_not_y⟩))
                (List.mem_reverse.mpr (List.mem_filter.mpr
                  ⟨mem_finIco.mpr ⟨hx_ge, x.isLt⟩, decide_eq_true hx₁_not_x⟩))
                hne.symm (by omega)).trans (List.sublist_append_right _ _)).trans
              (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
          exact not_alternatesIn_of_sublists hL_ne hL_ws hne hw0_mem hxy_sub
            (mem_stepSixPerms_middle (by simp [x₁]) (by simp [x₁]; omega)
              ⟨x, mem_finIco.mpr ⟨hx_ge, x.isLt⟩, hx₁_not_x⟩)
            hyx_sub halt'
    rcases le_total a.1 b.1 with hle | hle
    · exact hnot hab hnot_adj hle halt
    · exact hnot hab.symm (fun h ↦ hnot_adj h.symm) hle halt.symm

/-- Correctness of Step 6 on `Fin (m + n)` under non-increasing degrees along `N(0)`. -/
theorem stepSixPerms_represents_of_degree_antitone {m n : ℕ} (G' : SimpleGraph (Fin (m + n)))
    [DecidableRel G'.Adj] (k₁ : ℕ) (hm : 2 ≤ m)
    (hbip : G'.IsBipartiteWith {i : Fin (m + n) | i.1 < m} {j : Fin (m + n) | m ≤ j.1})
    (hiso : ∀ i : Fin (m + n), ¬ G'.IsIsolated i)
    (h0 : ∀ j : Fin (m + n), m ≤ j.1 → (j.1 < m + k₁ ↔ ¬ G'.Adj ⟨0, by omega⟩ j))
    (hdeg : ∀ p q : Fin (m + n), m + k₁ ≤ q.1 → q.1 < p.1 → G'.degree p ≤ G'.degree q) :
    G'.WordRepresents (stepSixPerms G' k₁).flatten := by
  refine stepSixPerms_represents G' k₁ hm hbip hiso h0 fun p q hqk hqp hq_priv ↦ ?_
  have h0q : G'.Adj ⟨0, by omega⟩ q := by
    by_contra hnot; have := (h0 q (by omega)).mpr hnot; omega
  have h0p : G'.Adj ⟨0, by omega⟩ p := by
    by_contra hnot; have := (h0 p (by omega)).mpr hnot; omega
  have hq_sub : G'.neighborFinset q ⊆ {⟨0, by omega⟩} := fun r hr ↦
    Finset.mem_singleton.mpr (Fin.ext (hq_priv r ((G'.mem_neighborFinset q r).mp hr).symm))
  have hdeg_p : G'.degree p ≤ 1 := (hdeg p q hqk hqp).trans <| by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hq_sub).trans (by simp)
  intro r hrp
  by_contra hr0
  have hne : r ≠ ⟨0, by omega⟩ := fun h ↦ hr0 (congrArg Fin.val h)
  have h2 : ({r, ⟨0, by omega⟩} : Finset (Fin (m + n))) ⊆ G'.neighborFinset p := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (G'.mem_neighborFinset p x).mpr hrp.symm
    · rw [Finset.mem_singleton.mp hx']; exact (G'.mem_neighborFinset p _).mpr h0p.symm
  have hcard : 2 ≤ G'.degree p := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_pair hne).symm ▸ Finset.card_le_card h2
  omega

end StepSix

/-! ### 4. Degree-Ordered Relabeling Algorithm and Length Bounds -/

section RelabelingAlgorithm

variable {V : Type*} [DecidableEq V]

private noncomputable def relabelList₁ (V₁ : Finset V) (c₁ : V) : List V :=
  c₁ :: (V₁.erase c₁).toList

private lemma relabelList₁_nodup (V₁ : Finset V) (c₁ : V) : (relabelList₁ V₁ c₁).Nodup :=
  List.nodup_cons.mpr
    ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl, Finset.nodup_toList _⟩

private lemma mem_relabelList₁_iff {V₁ : Finset V} {c₁ : V} (hc₁ : c₁ ∈ V₁) (v : V) :
    v ∈ relabelList₁ V₁ c₁ ↔ v ∈ V₁ := by
  rw [relabelList₁, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
  exact ⟨by rintro (rfl | ⟨_, hv⟩) <;> assumption, fun hv ↦ by
    by_cases hvc : v = c₁
    · exact Or.inl hvc
    · exact Or.inr ⟨hvc, hv⟩⟩

private lemma relabelList₁_length {V₁ : Finset V} {c₁ : V} (hc₁ : c₁ ∈ V₁) :
    (relabelList₁ V₁ c₁).length = V₁.card := by
  rw [relabelList₁, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hc₁]
  have hpos : 0 < V₁.card := Finset.card_pos.mpr ⟨c₁, hc₁⟩
  omega

variable [Fintype V]

private noncomputable def relabelList₂ (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₂ : Finset V) (c₁ : V) : List V :=
  (V₂ \ G.neighborFinset c₁).toList ++
    ((V₂ ∩ G.neighborFinset c₁).toList).mergeSort (fun x y ↦ decide (G.degree y ≤ G.degree x))

private noncomputable def relabelList (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (c₁ : V) : List V :=
  relabelList₁ V₁ c₁ ++ relabelList₂ G V₂ c₁

private lemma relabelList₂_nodup (G : SimpleGraph V) [DecidableRel G.Adj] (V₂ : Finset V)
    (c₁ : V) : (relabelList₂ G V₂ c₁).Nodup := by
  rw [relabelList₂]
  refine nodup_append_disjoint_of_mem (Finset.nodup_toList _)
    ((List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)) fun x hx₁ hx₂ ↦ ?_
  rw [Finset.mem_toList, Finset.mem_sdiff] at hx₁
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_inter] at hx₂
  exact hx₁.2 hx₂.2

private lemma mem_relabelList₂_iff (G : SimpleGraph V) [DecidableRel G.Adj] (V₂ : Finset V)
    (c₁ v : V) : v ∈ relabelList₂ G V₂ c₁ ↔ v ∈ V₂ := by
  rw [relabelList₂, List.mem_append, Finset.mem_toList, (List.mergeSort_perm _ _).mem_iff,
    Finset.mem_toList, Finset.mem_sdiff, Finset.mem_inter]
  tauto

private lemma relabelList₂_length (G : SimpleGraph V) [DecidableRel G.Adj] (V₂ : Finset V)
    (c₁ : V) : (relabelList₂ G V₂ c₁).length = V₂.card := by
  rw [relabelList₂, List.length_append, Finset.length_toList, (List.mergeSort_perm _ _).length_eq,
    Finset.length_toList, Finset.card_sdiff_add_card_inter]

private lemma relabelList_isPermWord (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ) {c₁ : V} (hc₁ : c₁ ∈ V₁) :
    (relabelList G V₁ V₂ c₁).IsPermWord := by
  rw [relabelList, List.isPermWord_iff]
  refine ⟨nodup_append_disjoint_of_mem (relabelList₁_nodup V₁ c₁) (relabelList₂_nodup G V₂ c₁)
      fun x hx₁ hx₂ ↦ ?_, fun v ↦ ?_⟩
  · exact Finset.disjoint_left.mp hdisj ((mem_relabelList₁_iff hc₁ x).mp hx₁)
      ((mem_relabelList₂_iff G V₂ c₁ x).mp hx₂)
  · rw [List.mem_append, mem_relabelList₁_iff hc₁, mem_relabelList₂_iff]
    exact Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)

private lemma relabelList_length (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    {c₁ : V} (hc₁ : c₁ ∈ V₁) : (relabelList G V₁ V₂ c₁).length = V₁.card + V₂.card := by
  rw [relabelList, List.length_append, relabelList₁_length hc₁, relabelList₂_length]

private lemma relabelList_append_length (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} {c₁ : V} (hc₁ : c₁ ∈ V₁) :
    (relabelList₁ V₁ c₁ ++ relabelList₂ G V₂ c₁).length = V₁.card + V₂.card :=
  relabelList_length G hc₁

/-- Relabeling equivalence `V ≃ Fin (V₁.card + V₂.card)` for a non-complete bipartite partition
`(V₁, V₂)` of `V`, placing a non-universal vertex `c₁ ∈ V₁` at `0`, the remaining vertices of `V₁`
at `1, ..., V₁.card - 1`, `V₂ \ N(c₁)` next, and `V₂ ∩ N(c₁)` last in non-increasing order of
`G.degree`. -/
noncomputable def relabelBipartiteEquiv (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) :
    V ≃ Fin (V₁.card + V₂.card) := by
  classical
  let c₁ := Classical.choose hnc
  have hc₁ : c₁ ∈ V₁ := (Classical.choose_spec hnc).1
  let L := relabelList G V₁ V₂ c₁
  have hperm : L.IsPermWord := relabelList_isPermWord G hdisj huniv hc₁
  have hlen : L.length = V₁.card + V₂.card := relabelList_length G hc₁
  have hbij : Function.Bijective (fun i : Fin (V₁.card + V₂.card) ↦
      L[i.1]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) := by
    refine ⟨fun i j hij ↦ Fin.ext (hperm.1.getElem_inj_iff.mp hij), fun v ↦ ?_⟩
    obtain ⟨idx, hidx, hv⟩ := List.mem_iff_getElem.mp (hperm.2 v)
    exact ⟨⟨idx, Nat.lt_of_lt_of_eq hidx hlen⟩, hv⟩
  exact (Equiv.ofBijective _ hbij).symm

private lemma relabelBipartiteEquiv_symm_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) (hpos : 0 < V₁.card + V₂.card) :
    (relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc).symm ⟨0, hpos⟩ = Classical.choose hnc :=
  rfl

private lemma relabelBipartiteEquiv_symm_eq₁ (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) (i : Fin (V₁.card + V₂.card)) :
    (relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc).symm i =
      (relabelList₁ V₁ (Classical.choose hnc) ++
        relabelList₂ G V₂ (Classical.choose hnc))[i.1]'(Nat.lt_of_lt_of_eq i.isLt
          (relabelList_append_length G (Classical.choose_spec hnc).1).symm) :=
  rfl

private lemma relabelBipartiteEquiv_symm_lt_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) (i : Fin (V₁.card + V₂.card)) :
    i.1 < V₁.card ↔ (relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc).symm i ∈ V₁ := by
  rw [relabelBipartiteEquiv_symm_eq₁]
  have hc₁ : Classical.choose hnc ∈ V₁ := (Classical.choose_spec hnc).1
  have hlen₁ : (relabelList₁ V₁ (Classical.choose hnc)).length = V₁.card :=
    relabelList₁_length hc₁
  constructor
  · intro hi
    rw [List.getElem_append_left (by omega), ← mem_relabelList₁_iff hc₁]
    exact List.getElem_mem _
  · intro hmem
    by_contra hge
    rw [List.getElem_append_right (by omega)] at hmem
    exact Finset.disjoint_left.mp hdisj hmem
      ((mem_relabelList₂_iff G V₂ _ _).mp (List.getElem_mem _))

private lemma relabelBipartiteEquiv_symm_eq₂ (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) (j : Fin (V₁.card + V₂.card))
    (hj : V₁.card ≤ j.1) :
    let c₁ := Classical.choose hnc
    let B := (V₂ \ G.neighborFinset c₁).toList ++
      ((V₂ ∩ G.neighborFinset c₁).toList).mergeSort
        (fun x y ↦ decide (G.degree y ≤ G.degree x))
    have hB : B.length = V₂.card := by
      rw [List.length_append, Finset.length_toList, (List.mergeSort_perm _ _).length_eq,
        Finset.length_toList]
      exact Finset.card_sdiff_add_card_inter _ _
    (relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc).symm j =
      B[j.1 - V₁.card]'(by have := j.isLt; omega) := by
  intro c₁ B hB
  rw [relabelBipartiteEquiv_symm_eq₁]
  have hlen₁ : (relabelList₁ V₁ (Classical.choose hnc)).length = V₁.card :=
    relabelList₁_length (Classical.choose_spec hnc).1
  rw [List.getElem_append_right (by omega)]
  have hjB : j.1 - V₁.card < B.length := by have := j.isLt; omega
  let L₂ := relabelList₂ G V₂ (Classical.choose hnc)
  have hL₂_len : L₂.length = V₂.card := relabelList₂_length G V₂ _
  have hrel₂ : L₂[j.1 - V₁.card]'(by have := j.isLt; omega) = B[j.1 - V₁.card]'hjB := rfl
  have hidx_eq :
      (⟨j.1 - (relabelList₁ V₁ (Classical.choose hnc)).length, by have := j.isLt; omega⟩ :
        Fin L₂.length) = ⟨j.1 - V₁.card, by have := j.isLt; omega⟩ := by
    rw [Fin.mk.injEq]; omega
  exact (congrArg (fun k : Fin L₂.length ↦ L₂[k.1]'k.2) hidx_eq).trans hrel₂

private lemma relabelBipartiteEquiv_symm_not_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) (j : Fin (V₁.card + V₂.card))
    (hj : V₁.card ≤ j.1) :
    let c₁ := Classical.choose hnc
    let k₁ := (V₂ \ G.neighborFinset c₁).card
    j.1 < V₁.card + k₁ ↔
      ¬ G.Adj c₁ ((relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc).symm j) := by
  intro c₁ k₁
  rw [relabelBipartiteEquiv_symm_eq₂ G V₁ V₂ hdisj huniv hnc j hj]
  let B₁ := (V₂ \ G.neighborFinset c₁).toList
  let B₂ := ((V₂ ∩ G.neighborFinset c₁).toList).mergeSort
    (fun x y ↦ decide (G.degree y ≤ G.degree x))
  have hB₁_len : B₁.length = k₁ := Finset.length_toList _
  have hB_len : B₁.length + B₂.length = V₂.card := by
    rw [hB₁_len, (List.mergeSort_perm _ _).length_eq, Finset.length_toList]
    exact Finset.card_sdiff_add_card_inter _ _
  have hjB : j.1 - V₁.card < (B₁ ++ B₂).length := by
    rw [List.length_append]; have := j.isLt; omega
  change j.1 < V₁.card + k₁ ↔ ¬ G.Adj c₁ ((B₁ ++ B₂)[j.1 - V₁.card]'hjB)
  constructor
  · intro hlt
    rw [List.getElem_append_left (by omega)]
    have hmem : B₁[j.1 - V₁.card]'(by omega) ∈ V₂ \ G.neighborFinset c₁ :=
      Finset.mem_toList.mp (List.getElem_mem _)
    exact (G.mem_neighborFinset c₁ _).not.mp (Finset.mem_sdiff.mp hmem).2
  · intro hnadj
    by_contra hge
    rw [List.getElem_append_right (by omega)] at hnadj
    have hjB₂ : j.1 - V₁.card - B₁.length < B₂.length := by have := j.isLt; omega
    have hmem : B₂[j.1 - V₁.card - B₁.length]'hjB₂ ∈ B₂ := List.getElem_mem _
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_inter,
      G.mem_neighborFinset] at hmem
    exact hnadj hmem.2

private lemma relabelBipartiteEquiv_degree_antitone (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) :
    let e := relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc
    let k₁ := (V₂ \ G.neighborFinset (Classical.choose hnc)).card
    ∀ p q : Fin (V₁.card + V₂.card), V₁.card + k₁ ≤ q.1 → q.1 < p.1 →
      G.degree (e.symm p) ≤ G.degree (e.symm q) := by
  intro e k₁ p q hqk hqp
  let c₁ := Classical.choose hnc
  let B₁ := (V₂ \ G.neighborFinset c₁).toList
  let B₂ := ((V₂ ∩ G.neighborFinset c₁).toList).mergeSort
    (fun x y ↦ decide (G.degree y ≤ G.degree x))
  have hB₁_len : B₁.length = k₁ := Finset.length_toList _
  let R : V → V → Prop := fun x y ↦ G.degree y ≤ G.degree x
  have : Std.Total R := ⟨fun x y ↦ le_total (G.degree y) (G.degree x)⟩
  have : IsTrans V R := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁⟩
  have hpair : B₂.Pairwise R := by
    simpa [B₂, R] using List.pairwise_mergeSort' R ((V₂ ∩ G.neighborFinset c₁).toList)
  have hpw := List.pairwise_iff_getElem.mp hpair
  have hB₂_len : k₁ + B₂.length = V₂.card := by
    rw [(List.mergeSort_perm _ _).length_eq, Finset.length_toList]
    exact Finset.card_sdiff_add_card_inter V₂ (G.neighborFinset c₁)
  have hi_lt : q.1 - V₁.card - B₁.length < B₂.length := by have := q.isLt; omega
  have hj_lt : p.1 - V₁.card - B₁.length < B₂.length := by have := p.isLt; omega
  have hget : ∀ (r : Fin (V₁.card + V₂.card))
      (hr : r.1 - V₁.card - B₁.length < B₂.length) (hr_ge : V₁.card + k₁ ≤ r.1),
      e.symm r = B₂[r.1 - V₁.card - B₁.length]'hr := fun r hr hr_ge ↦ by
    dsimp only [e]
    rw [relabelBipartiteEquiv_symm_eq₂ G V₁ V₂ hdisj huniv hnc r (by omega)]
    have hrB : r.1 - V₁.card < (B₁ ++ B₂).length := by rw [List.length_append]; omega
    change (B₁ ++ B₂)[r.1 - V₁.card]'hrB = _
    rw [List.getElem_append_right (by omega)]
  rw [hget p hj_lt (by omega), hget q hi_lt hqk]
  exact hpw _ _ hi_lt hj_lt (by omega)

private lemma noncomplete_params (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (hiso : ∀ v, ¬ G.IsIsolated v)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) :
    let c₁ := Classical.choose hnc
    let k₁ := (V₂ \ G.neighborFinset c₁).card
    2 ≤ V₁.card ∧ 1 ≤ k₁ ∧ k₁ < V₂.card := by
  intro c₁ k₁
  have hc₁ : c₁ ∈ V₁ := (Classical.choose_spec hnc).1
  obtain ⟨b, hbV₂, hb_not⟩ := Finset.not_subset.mp (Classical.choose_spec hnc).2
  have hk1 : 1 ≤ k₁ := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hbV₂, hb_not⟩⟩
  have hnot_iso : ∀ x : V, ∃ y, G.Adj x y := fun x ↦ by
    have hx := hiso x; rw [SimpleGraph.IsIsolated] at hx; push Not at hx; exact hx
  obtain ⟨b', hcb'⟩ := hnot_iso c₁
  have hinter : 1 ≤ (V₂ ∩ G.neighborFinset c₁).card := Finset.card_pos.mpr
    ⟨b', Finset.mem_inter.mpr ⟨hbip.mem_of_mem_adj hc₁ hcb', (G.mem_neighborFinset c₁ b').mpr hcb'⟩⟩
  have hkn : k₁ < V₂.card := by
    have hsum := Finset.card_sdiff_add_card_inter V₂ (G.neighborFinset c₁)
    omega
  obtain ⟨a', hba'⟩ := hnot_iso b
  have ha'V₁ : a' ∈ V₁ := hbip.mem_of_mem_adj' hbV₂ hba'.symm
  have ha'_ne : a' ≠ c₁ := fun h ↦ hb_not ((G.mem_neighborFinset c₁ b).mpr (h ▸ hba'.symm))
  have hm : 2 ≤ V₁.card := by
    have hsub : ({c₁, a'} : Finset V) ⊆ V₁ := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hc₁
      · exact (Finset.mem_singleton.mp hx') ▸ ha'V₁
    exact (Finset.card_pair ha'_ne.symm) ▸ Finset.card_le_card hsub
  exact ⟨hm, hk1, hkn⟩

private lemma noncomplete_exists_non_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) (i : Fin (V₁.card + V₂.card)) :
    let e := relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc
    (∃ j ∈ finIco (V₁.card + V₂.card) V₁.card (V₁.card + V₂.card),
      ¬ (G.comap e.symm).Adj i j) ↔ ¬ V₂ ⊆ G.neighborFinset (e.symm i) := by
  intro e
  simp only [mem_finIco, SimpleGraph.comap_adj, Finset.not_subset, G.mem_neighborFinset]
  constructor
  · rintro ⟨j, ⟨hj₁, _⟩, hnadj⟩
    refine ⟨e.symm j, ?_, hnadj⟩
    by_contra hj₂
    have hj₁' : e.symm j ∈ V₁ :=
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ (e.symm j))).resolve_right hj₂
    have := (relabelBipartiteEquiv_symm_lt_iff G V₁ V₂ hdisj huniv hnc j).mpr hj₁'
    omega
  · rintro ⟨b, hbV₂, hnadj⟩
    refine ⟨e b, ⟨?_, (e b).isLt⟩, by simpa using hnadj⟩
    by_contra hlt
    have hb₁ := (relabelBipartiteEquiv_symm_lt_iff G V₁ V₂ hdisj huniv hnc (e b)).mp (by omega)
    rw [e.symm_apply_apply] at hb₁
    exact Finset.disjoint_left.mp hdisj hb₁ hbV₂

private lemma noncomplete_middle_length (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) :
    let e := relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc
    let mid := (finIco (V₁.card + V₂.card) 1 V₁.card).filterMap fun i ↦
      if ∃ j ∈ finIco (V₁.card + V₂.card) V₁.card (V₁.card + V₂.card),
          ¬ (G.comap e.symm).Adj i j then
        some (stepSixMiddleWord (G.comap e.symm) i)
      else none
    mid.length = V₁.card - 1 - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card := by
  intro e mid
  let c₁ := Classical.choose hnc
  have hc₁ : c₁ ∈ V₁ := (Classical.choose_spec hnc).1
  have hc₁_not : ¬ V₂ ⊆ G.neighborFinset c₁ := (Classical.choose_spec hnc).2
  have h1 : 1 ≤ V₁.card := Finset.card_pos.mpr ⟨c₁, hc₁⟩
  let P : Fin (V₁.card + V₂.card) → Prop := fun i ↦
    ∃ j ∈ finIco (V₁.card + V₂.card) V₁.card (V₁.card + V₂.card), ¬ (G.comap e.symm).Adj i j
  have hlen_eq : mid.length =
      ((finIco (V₁.card + V₂.card) 1 V₁.card).filter (fun i ↦ decide (P i))).length :=
    length_filterMap_ite_eq P _ _
  rw [hlen_eq, ← List.toFinset_card_of_nodup ((finIco_nodup _ _ _).filter _)]
  have hbij : ((finIco (V₁.card + V₂.card) 1 V₁.card).filter (fun i ↦ decide (P i))).toFinset.card =
      ((V₁.erase c₁).filter (fun a ↦ ¬ V₂ ⊆ G.neighborFinset a)).card := by
    refine Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun a ha ↦ ?_)
    · simp only [List.mem_toFinset, List.mem_filter, mem_finIco, decide_eq_true_eq] at hi
      have ha₁ := (relabelBipartiteEquiv_symm_lt_iff G V₁ V₂ hdisj huniv hnc i).mp hi.1.2
      have hne : e.symm i ≠ c₁ := fun heq ↦ by
        have hi0 : i = ⟨0, by omega⟩ := e.symm.injective
          (heq.trans (relabelBipartiteEquiv_symm_zero G V₁ V₂ hdisj huniv hnc (by omega)).symm)
        have : i.1 = 0 := congrArg Fin.val hi0
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, ha₁⟩,
        (noncomplete_exists_non_adj_iff G hdisj huniv hnc i).mp hi.2⟩
    · simp only [Finset.mem_filter, Finset.mem_erase] at ha
      refine ⟨e a, ?_, e.symm_apply_apply a⟩
      simp only [List.mem_toFinset, List.mem_filter, mem_finIco, decide_eq_true_eq]
      have hlt : (e a).1 < V₁.card :=
        (relabelBipartiteEquiv_symm_lt_iff G V₁ V₂ hdisj huniv hnc (e a)).mpr
          (by simpa [e] using ha.1.2)
      have hne0 : (e a).1 ≠ 0 := fun h0 ↦ by
        have heq0 : e a = ⟨0, by omega⟩ := Fin.ext h0
        have := congrArg e.symm heq0
        rw [e.symm_apply_apply, relabelBipartiteEquiv_symm_zero] at this
        exact ha.1.1 this
      refine ⟨⟨by omega, hlt⟩, ?_⟩
      have hex := (noncomplete_exists_non_adj_iff G hdisj huniv hnc (e a)).mpr
      rw [e.symm_apply_apply] at hex
      exact hex ha.2
  rw [hbij]
  have hT_eq : (V₁.erase c₁).filter (fun a ↦ ¬ V₂ ⊆ G.neighborFinset a) =
      V₁.erase c₁ \ V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]; tauto
  have hsub : V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a) ⊆ V₁.erase c₁ := fun a ha ↦ by
    rw [Finset.mem_filter] at ha
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hc₁_not (heq ▸ ha.2), ha.1⟩
  rw [hT_eq, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hc₁]

private lemma noncomplete_univ_length (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a) :
    let e := relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc
    (∃ i ∈ finIco (V₁.card + V₂.card) 0 V₁.card,
      ∀ j ∈ finIco (V₁.card + V₂.card) V₁.card (V₁.card + V₂.card),
        (G.comap e.symm).Adj i j) ↔
      1 ≤ (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card := by
  intro e
  rw [Finset.one_le_card, Finset.Nonempty]
  constructor
  · rintro ⟨i, hi, hall⟩
    have ha₁ : e.symm i ∈ V₁ :=
      (relabelBipartiteEquiv_symm_lt_iff G V₁ V₂ hdisj huniv hnc i).mp (mem_finIco.mp hi).2
    refine ⟨e.symm i, Finset.mem_filter.mpr ⟨ha₁, ?_⟩⟩
    by_contra hnot
    obtain ⟨j, hj, hnadj⟩ := (noncomplete_exists_non_adj_iff G hdisj huniv hnc i).mpr hnot
    exact hnadj (hall j hj)
  · rintro ⟨a, ha⟩
    rw [Finset.mem_filter] at ha
    refine ⟨e a, mem_finIco.mpr ⟨Nat.zero_le _, ?_⟩, fun j hj ↦ ?_⟩
    · exact (relabelBipartiteEquiv_symm_lt_iff G V₁ V₂ hdisj huniv hnc (e a)).mpr
        (by simpa [e] using ha.1)
    · by_contra hnadj
      have hnot := (noncomplete_exists_non_adj_iff G hdisj huniv hnc (e a)).mp ⟨j, hj, hnadj⟩
      rw [e.symm_apply_apply] at hnot
      exact hnot ha.2

section PublicRelabeling

variable (G : SimpleGraph V) [DecidableRel G.Adj] (V₁ V₂ : Finset V)
  (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)

/-- The list of permutation words produced by the degree-ordered relabeling algorithm on a
bipartite partition `(V₁, V₂)` of `V`. -/
noncomputable def relabelingPerms : List (List V) :=
  if hcomp : ∀ a ∈ V₁, V₂ ⊆ G.neighborFinset a then
    List.ofFn (completeBipartitePerms V₁ V₂)
  else
    let hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a := by push Not at hcomp; exact hcomp
    let e := relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc
    let k₁ := (V₂ \ G.neighborFinset (Classical.choose hnc)).card
    (stepSixPerms (G.comap e.symm) k₁).map (List.map e.symm)

/-- The word over `V` produced by the degree-ordered relabeling algorithm, obtained by
concatenating `relabelingPerms`. -/
noncomputable def relabelingWord : List V :=
  (relabelingPerms G V₁ V₂ hdisj huniv).flatten

/-- Definitional expansion of `relabelingWord`. -/
theorem relabelingWord_def :
    relabelingWord G V₁ V₂ hdisj huniv = (relabelingPerms G V₁ V₂ hdisj huniv).flatten := by
  rfl

/-- Every word in `relabelingPerms G V₁ V₂ hdisj huniv` is a permutation word over `V`. -/
theorem relabelingPerms_isPermWord (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hiso : ∀ v, ¬ G.IsIsolated v) {w : List V}
    (hw : w ∈ relabelingPerms G V₁ V₂ hdisj huniv) : w.IsPermWord := by
  rw [relabelingPerms] at hw
  split_ifs at hw with hcomp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact completeBipartitePerms_isPermWord hdisj huniv i
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    let hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a := by push Not at hcomp; exact hcomp
    obtain ⟨hm, _, _⟩ := noncomplete_params G hbip hiso hnc
    let e := relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc
    exact (stepSixPerms_isPermWord (G.comap e.symm) _ hm hw').map_equiv e.symm

/-- The word `relabelingWord G V₁ V₂ hdisj huniv` produced by the degree-ordered relabeling
algorithm represents `G`. -/
theorem relabelingWord_represents (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hiso : ∀ v, ¬ G.IsIsolated v) :
    G.WordRepresents (relabelingWord G V₁ V₂ hdisj huniv) := by
  rw [relabelingWord_def, relabelingPerms]
  split_ifs with hcomp
  · exact completeBipartitePerms_represents hdisj huniv hbip hcomp
  · let hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a := by push Not at hcomp; exact hcomp
    let c₁ := Classical.choose hnc
    let k₁ := (V₂ \ G.neighborFinset c₁).card
    obtain ⟨hm, _, _⟩ := noncomplete_params G hbip hiso hnc
    let e := relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc
    let G' := G.comap e.symm
    let iso : G' ≃g G := SimpleGraph.Iso.comap e.symm G
    have hbip' : G'.IsBipartiteWith {i : Fin (V₁.card + V₂.card) | i.1 < V₁.card}
        {j : Fin (V₁.card + V₂.card) | V₁.card ≤ j.1} := by
      have hpart : ∀ {u v : Fin (V₁.card + V₂.card)},
          e.symm u ∈ V₁ → e.symm v ∈ V₂ → u.1 < V₁.card ∧ V₁.card ≤ v.1 := fun hu hv ↦
        ⟨(relabelBipartiteEquiv_symm_lt_iff G V₁ V₂ hdisj huniv hnc _).mpr hu,
          by_contra fun hlt ↦ Finset.disjoint_left.mp hdisj
            ((relabelBipartiteEquiv_symm_lt_iff G V₁ V₂ hdisj huniv hnc _).mp
              (Nat.lt_of_not_ge hlt)) hv⟩
      refine ⟨Set.disjoint_left.mpr (fun _ (hi : _ < V₁.card) (hj : V₁.card ≤ _) ↦ by omega),
        fun i j hij ↦ ?_⟩
      change G.Adj (e.symm i) (e.symm j) at hij
      rcases hbip.mem_of_adj hij with ⟨hi₁, hj₂⟩ | ⟨hi₂, hj₁⟩
      · exact Or.inl (hpart hi₁ hj₂)
      · exact Or.inr ⟨(hpart hj₁ hi₂).2, (hpart hj₁ hi₂).1⟩
    have hiso' : ∀ i : Fin (V₁.card + V₂.card), ¬ G'.IsIsolated i := fun i hi ↦
      hiso (e.symm i) fun w hw ↦ hi (e w) (by simpa [G'] using hw)
    have h0' : ∀ j : Fin (V₁.card + V₂.card), V₁.card ≤ j.1 →
        (j.1 < V₁.card + k₁ ↔ ¬ G'.Adj ⟨0, by omega⟩ j) := fun j hj ↦ by
      have h0_eq : e.symm ⟨0, by omega⟩ = c₁ :=
        relabelBipartiteEquiv_symm_zero G V₁ V₂ hdisj huniv hnc (by omega)
      change j.1 < V₁.card + k₁ ↔ ¬ G.Adj (e.symm ⟨0, by omega⟩) (e.symm j)
      rw [h0_eq]
      exact relabelBipartiteEquiv_symm_not_adj_iff G V₁ V₂ hdisj huniv hnc j hj
    have hdeg' : ∀ p q : Fin (V₁.card + V₂.card), V₁.card + k₁ ≤ q.1 → q.1 < p.1 →
        G'.degree p ≤ G'.degree q := by
      have hdeg_eq : ∀ r : Fin (V₁.card + V₂.card), G'.degree r = G.degree (e.symm r) := fun r ↦ by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_congr (iso.mapNeighborSet r)
      intro p q hqk hqp
      rw [hdeg_eq p, hdeg_eq q]
      exact relabelBipartiteEquiv_degree_antitone G V₁ V₂ hdisj huniv hnc p q hqk hqp
    have hrep' := stepSixPerms_represents_of_degree_antitone G' k₁ hm hbip' hiso' h0' hdeg'
    rw [flatten_map_map]
    exact (iso.wordRepresents_iff _).mpr hrep'

/-- The list `relabelingPerms G V₁ V₂ hdisj huniv` always contains at least one permutation. -/
theorem one_le_relabelingPerms_length : 1 ≤ (relabelingPerms G V₁ V₂ hdisj huniv).length := by
  rw [relabelingPerms]
  split_ifs
  · simp
  · rw [List.length_map, stepSixPerms_eq, List.length_append, List.length_cons]
    omega

/-- The degree-ordered relabeling algorithm produces a permutation representation of `G` using
`(relabelingPerms G V₁ V₂ hdisj huniv).length` permutations. -/
theorem isPermKRepresentable_relabelingPerms (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hiso : ∀ v, ¬ G.IsIsolated v) :
    G.IsPermKRepresentable (relabelingPerms G V₁ V₂ hdisj huniv).length := by
  let L := relabelingPerms G V₁ V₂ hdisj huniv
  refine ⟨one_le_relabelingPerms_length G V₁ V₂ hdisj huniv, fun i ↦ L[i.1]'i.isLt,
    fun i ↦ relabelingPerms_isPermWord G V₁ V₂ hdisj huniv hbip hiso (List.getElem_mem _), ?_⟩
  rw [List.ofFn_getElem]
  exact relabelingWord_represents G V₁ V₂ hdisj huniv hbip hiso

/-- In the complete bipartite case, `relabelingPerms` produces exactly `2` permutations. -/
theorem relabelingPerms_length_of_complete (hcomp : ∀ a ∈ V₁, V₂ ⊆ G.neighborFinset a) :
    (relabelingPerms G V₁ V₂ hdisj huniv).length = 2 := by
  rw [relabelingPerms]
  split_ifs
  simp

/-- When `V₁` is nonempty and has `0` universal vertices, `relabelingPerms` produces exactly
`V₁.card` permutations. -/
theorem relabelingPerms_length_of_no_universal (hne : V₁.Nonempty)
    (hk0 : (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card = 0) :
    (relabelingPerms G V₁ V₂ hdisj huniv).length = V₁.card := by
  have hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a := by
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, ha, fun hsub ↦ ?_⟩
    have : 0 < (V₁.filter (fun x ↦ V₂ ⊆ G.neighborFinset x)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hsub⟩⟩
    omega
  have hnot_comp : ¬ ∀ a ∈ V₁, V₂ ⊆ G.neighborFinset a := by push Not; exact hnc
  rw [relabelingPerms, dite_eq_right (fun h ↦ absurd h hnot_comp), List.length_map,
    stepSixPerms_eq, List.length_append, List.length_cons]
  have hmid := noncomplete_middle_length G hdisj huniv hnc
  have huniv_false : ¬ ∃ i ∈ finIco (V₁.card + V₂.card) 0 V₁.card,
      ∀ j ∈ finIco (V₁.card + V₂.card) V₁.card (V₁.card + V₂.card),
        (G.comap (relabelBipartiteEquiv G V₁ V₂ hdisj huniv hnc).symm).Adj i j :=
    fun hex ↦ by have := (noncomplete_univ_length G hdisj huniv hnc).mp hex; omega
  simp only [huniv_false, ↓reduceIte, List.length_nil]
  change _ + 1 + 0 = V₁.card
  rw [hmid, hk0]
  have h1 : 1 ≤ V₁.card := Finset.card_pos.mpr hne
  omega

/-- When `V₁` has `k` universal vertices with `1 ≤ k < V₁.card`, `relabelingPerms` produces
exactly `V₁.card - k + 1` permutations. -/
theorem relabelingPerms_length_of_universal
    (hk1 : 1 ≤ (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card)
    (hk_lt : (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card < V₁.card) :
    (relabelingPerms G V₁ V₂ hdisj huniv).length =
      V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1 := by
  have hnc : ∃ a ∈ V₁, ¬ V₂ ⊆ G.neighborFinset a := by
    by_contra hcomp
    push Not at hcomp
    rw [Finset.filter_true_of_mem hcomp] at hk_lt
    exact (lt_irrefl _) hk_lt
  have hnot_comp : ¬ ∀ a ∈ V₁, V₂ ⊆ G.neighborFinset a := by push Not; exact hnc
  rw [relabelingPerms, dite_eq_right (fun h ↦ absurd h hnot_comp), List.length_map,
    stepSixPerms_eq, List.length_append, List.length_cons]
  have hmid := noncomplete_middle_length G hdisj huniv hnc
  have huniv_true := (noncomplete_univ_length G hdisj huniv hnc).mpr hk1
  simp only [huniv_true, ↓reduceIte, List.length_singleton]
  change _ + 1 + 1 = _
  rw [hmid]
  omega

/-- In all cases, `relabelingPerms` produces at most `max V₁.card 2` permutations. -/
theorem relabelingPerms_length_le_max :
    (relabelingPerms G V₁ V₂ hdisj huniv).length ≤ max V₁.card 2 := by
  by_cases hcomp : ∀ a ∈ V₁, V₂ ⊆ G.neighborFinset a
  · rw [relabelingPerms_length_of_complete G V₁ V₂ hdisj huniv hcomp]
    exact le_max_right _ _
  · push Not at hcomp
    obtain ⟨a, ha, hnot⟩ := hcomp
    let k := (V₁.filter (fun x ↦ V₂ ⊆ G.neighborFinset x)).card
    have hk_lt : k < V₁.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦
        hnot (Finset.mem_filter.mp (heq.symm ▸ ha : a ∈ V₁.filter _)).2⟩)
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · rw [relabelingPerms_length_of_no_universal G V₁ V₂ hdisj huniv ⟨a, ha⟩ hk0]
      exact le_max_left _ _
    · rw [relabelingPerms_length_of_universal G V₁ V₂ hdisj huniv hk1 hk_lt]
      exact le_trans (by omega) (le_max_left V₁.card 2)

/-- Whenever `2 ≤ V₁.card`, `relabelingPerms` produces at most `V₁.card` permutations. -/
theorem relabelingPerms_length_le (hm : 2 ≤ V₁.card) :
    (relabelingPerms G V₁ V₂ hdisj huniv).length ≤ V₁.card := by
  simpa [max_eq_left hm] using relabelingPerms_length_le_max G V₁ V₂ hdisj huniv

/-- Whenever `V₁` has `k < V₁.card` universal vertices, `relabelingPerms` produces at most
`V₁.card - k + 1` permutations. -/
theorem relabelingPerms_length_le_sub_add
    (hk_lt : (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card < V₁.card) :
    (relabelingPerms G V₁ V₂ hdisj huniv).length ≤
      V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1 := by
  have hne : V₁.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hk0 : (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card = 0
  · rw [relabelingPerms_length_of_no_universal G V₁ V₂ hdisj huniv hne hk0, hk0]
    omega
  · rw [relabelingPerms_length_of_universal G V₁ V₂ hdisj huniv (Nat.pos_of_ne_zero hk0) hk_lt]

end PublicRelabeling

end RelabelingAlgorithm

end Papers.arxiv_2109_03458
