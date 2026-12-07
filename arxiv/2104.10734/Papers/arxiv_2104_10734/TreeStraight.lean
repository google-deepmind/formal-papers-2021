module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luz Grisales, Antoine Labelle, Rodrigo
   Posada, Stoyan Dimitrov, "Digraphs with exactly one Eulerian tour", arXiv:2104.10734v3,
   https://arxiv.org/abs/2104.10734. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10734.PlaneTreeDefs
public import Papers.arxiv_2104_10734.Section1

/-!
# Forward Direction of `g : L'_n → A_n` (`arXiv:2104.10734v3` §2, `lemma:straight`)

This module proves that `treeToDigraph t` belongs to `A_n` for every labeled plane tree
`t ∈ L_n` (`2 ≤ n`) and in particular every `t ∈ L'_n`:

1. **Subtree vertex subsets and gateway localization** (`subtreeVerts`,
   `isDirectedPathFromTo_subset_subtreeVerts`): simple directed paths with both endpoints inside
   `subtreeVerts s` remain entirely inside `subtreeVerts s`, and crossing a subtree boundary
   must pass through the subtree root `s.label`.
2. **Unique simple directed paths and spanning in-arborescences**:
   `existsUnique_isDirectedPathFromTo_treeToDigraph`,
   `spanningInArborescenceCount_treeToDigraph_eq_one`, and `connected_treeToDigraph`.
3. **Cycle classification and root-cycle separation**:
   `isDirectedCycle_treeToDigraph_iff` (every simple directed cycle is a cyclic rotation of
   `subtreeCycle s` for a unique active subtree `s`),
   `isDirectedPathFromTo_zero_one_subset_firstChild`, and
   `isDirectedPathFromTo_zero_one_disjoint_rootCycle`.
4. **Forward lemma `lemma:straight`**: `treeToDigraph_mem_A` and `lemma_straight`.
-/

public section

namespace Papers.arxiv_2104_10734

section TreeStraight

/-- Set of vertices `Fin n` whose labels `u.succ` appear in
`PaperLib.Order.RoseTree.preorder s`. -/
def subtreeVerts {n : ℕ} (s : Order.RoseTree (Fin (n + 1))) : Set (Fin n) :=
  { u | u.succ ∈ PaperLib.Order.RoseTree.preorder s }

/-- Definitional unfolding of `subtreeVerts`. -/
theorem subtreeVerts_def {n : ℕ} (s : Order.RoseTree (Fin (n + 1))) :
    subtreeVerts s = { u | u.succ ∈ PaperLib.Order.RoseTree.preorder s } := by rfl

/-- Characterization of membership in `subtreeVerts s`. -/
@[simp, grind =]
theorem mem_subtreeVerts_iff {n : ℕ} {s : Order.RoseTree (Fin (n + 1))} {u : Fin n} :
    u ∈ subtreeVerts s ↔ u.succ ∈ PaperLib.Order.RoseTree.preorder s := by rfl

private theorem mem_localCycleVertices_crossing_eq {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) {s q : Order.RoseTree (Fin (n + 1))}
    (hs : s ∈ subtrees t) (hq : q ∈ subtrees t) {a b : Fin (n + 1)}
    (haq : a ∈ localCycleVertices false q.label q.children)
    (hbq : b ∈ localCycleVertices false q.label q.children)
    (has : a ∈ PaperLib.Order.RoseTree.preorder s)
    (hbs : b ∉ PaperLib.Order.RoseTree.preorder s) : a = s.label := by
  rcases subtrees_trichotomy hnd hs hq with hsq | hqs | hdisj
  · by_cases hne : s = q
    · exact absurd (hne ▸ mem_preorder_of_mem_localCycleVertices hbq) hbs
    · obtain ⟨c, hc, hsc, rfl⟩ :=
        mem_localCycle_of_desc (nodup_preorder_of_mem_subtrees hnd hq) hsq hne haq has
      rcases List.mem_cons.mp (subtrees_def c ▸ hsc) with rfl | hmem
      · rfl
      · obtain ⟨d, hd, hsd⟩ := List.mem_flatMap.mp hmem
        have hndc := nodup_preorder_of_mem_subtrees (nodup_preorder_of_mem_subtrees hnd hq)
          (mem_subtrees_of_mem_children (mem_subtrees_self q) hc)
        rw [PaperLib.Order.RoseTree.preorder_def, List.nodup_cons] at hndc
        exact absurd
          (List.mem_flatMap.mpr ⟨d, hd, preorder_subset_of_mem_subtrees hsd has⟩) hndc.1
  · exact absurd (preorder_subset_of_mem_subtrees hqs
      (mem_preorder_of_mem_localCycleVertices hbq)) hbs
  · exact absurd (hdisj has (mem_preorder_of_mem_localCycleVertices haq)) False.elim

private theorem subtreeGateway_dichotomy {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hs : s ∈ subtrees t) {u w : Fin n}
    (hu : u ∈ subtreeVerts s) (hw : w ∉ subtreeVerts s)
    (hadj : (treeToDigraph t).Adj u w ∨ (treeToDigraph t).Adj w u) :
    u.succ = s.label := by
  rcases hadj with h | h <;> rw [treeToDigraph_adj, mem_nodeCycleArcs_iff] at h <;>
    obtain ⟨q, hq, hloc⟩ := h <;> rw [localCycleArcs_def] at hloc <;>
    obtain ⟨haq, hbq⟩ := mem_of_mem_cycleEdges hloc
  · exact mem_localCycleVertices_crossing_eq hnd hs hq haq hbq hu hw
  · exact mem_localCycleVertices_crossing_eq hnd hs hq hbq haq hu hw

private theorem exists_crossing_out {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hs : s ∈ subtrees t) {P : List (Fin n)}
    (hch : P.IsChain (treeToDigraph t).Adj) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length)
    (hiS : P[i] ∈ subtreeVerts s) (hjS : P[j] ∉ subtreeVerts s) :
    ∃ (k : ℕ) (hk : k < P.length), i ≤ k ∧ k < j ∧ (P[k]'hk).succ = s.label := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m generalizing i with
  | zero => exact absurd hiS hjS
  | succ m ih =>
    by_cases h1 : P[i + 1]'(by omega) ∈ subtreeVerts s
    · obtain ⟨k, hk, h1k, hkj, hl⟩ := ih (i := i + 1) (by omega) (by omega) h1
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 m] using hjS)
      exact ⟨k, hk, by omega, by omega, hl⟩
    · exact ⟨i, by omega, le_rfl, by omega, subtreeGateway_dichotomy hnd hs hiS h1
        (.inl (List.isChain_iff_getElem.mp hch i (by omega)))⟩

private theorem exists_crossing_in {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hs : s ∈ subtrees t) {P : List (Fin n)}
    (hch : P.IsChain (treeToDigraph t).Adj) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length)
    (hiS : P[i] ∉ subtreeVerts s) (hjS : P[j] ∈ subtreeVerts s) :
    ∃ (k : ℕ) (hk : k < P.length), i < k ∧ k ≤ j ∧ (P[k]'hk).succ = s.label := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m generalizing i with
  | zero => exact absurd hjS hiS
  | succ m ih =>
    by_cases h1 : P[i + 1]'(by omega) ∈ subtreeVerts s
    · exact ⟨i + 1, by omega, by omega, by omega, subtreeGateway_dichotomy hnd hs h1 hiS
        (.inr (List.isChain_iff_getElem.mp hch i (by omega)))⟩
    · obtain ⟨k, hk, h1k, hkj, hl⟩ := ih (i := i + 1) (by omega) (by omega) h1
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 m] using hjS)
      exact ⟨k, hk, by omega, by omega, hl⟩

private theorem isDirectedPathFromTo_zero {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) : P[0]'(hP.isDirectedPath.length_pos) = u := by
  cases P with
  | nil => exact absurd rfl hP.isDirectedPath.ne_nil
  | cons _ _ => simpa using hP.head?_eq

private theorem isDirectedPathFromTo_last {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) :
    P[P.length - 1]'(Nat.sub_lt hP.isDirectedPath.length_pos Nat.zero_lt_one) = v := by
  rw [← List.getLast_eq_getElem hP.isDirectedPath.ne_nil]
  exact Option.some.inj ((List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil).symm.trans
    hP.getLast?_eq)

/-- Any simple directed path in `treeToDigraph t` whose endpoints lie in `subtreeVerts s`
remains entirely inside `subtreeVerts s`. -/
theorem isDirectedPathFromTo_subset_subtreeVerts {n : ℕ} {t s : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hs : s ∈ subtrees t)
    {P : List (Fin n)} {u v : Fin n}
    (hP : (treeToDigraph t).IsDirectedPathFromTo P u v)
    (hu : u ∈ subtreeVerts s) (hv : v ∈ subtreeVerts s) :
    ∀ w ∈ P, w ∈ subtreeVerts s := by
  intro w hwP; by_contra hw; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwP
  obtain ⟨k₁, hk1l, _, hk1, h1⟩ := exists_crossing_out hnd hs hP.isDirectedPath.isChain
    (Nat.zero_le k) hk (by rw [isDirectedPathFromTo_zero hP]; exact hu) hw
  obtain ⟨k₂, hk2l, hk2, _, h2⟩ := exists_crossing_in hnd hs hP.isDirectedPath.isChain
    (by omega : k ≤ P.length - 1) (Nat.sub_lt hP.isDirectedPath.length_pos Nat.zero_lt_one) hw
    (by rw [isDirectedPathFromTo_last hP]; exact hv)
  have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hP.isDirectedPath.nodup)
    (a₁ := ⟨k₁, hk1l⟩) (a₂ := ⟨k₂, hk2l⟩) (Fin.succ_injective n (h1.trans h2.symm))); omega

private theorem isDirectedPathFromTo_disjoint_subtreeVerts_sdiff {n : ℕ}
    {t s : Order.RoseTree (Fin (n + 1))} (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup)
    (hs : s ∈ subtrees t) {P : List (Fin n)} {u v : Fin n}
    (hP : (treeToDigraph t).IsDirectedPathFromTo P u v)
    (hu : u ∈ subtreeVerts s → u.succ = s.label) (hv : v ∈ subtreeVerts s → v.succ = s.label) :
    ∀ w ∈ P, w ∈ subtreeVerts s → w.succ = s.label := by
  intro w hwP hw; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwP; by_contra hne
  have hpos := hP.isDirectedPath.length_pos
  have hleft : ∃ (k₁ : ℕ) (hk₁ : k₁ < P.length), k₁ < k ∧ (P[k₁]'hk₁).succ = s.label := by
    by_cases h0 : P[0]'hpos ∈ subtreeVerts s
    · have hl0 := hu (by rw [← isDirectedPathFromTo_zero hP]; exact h0)
      rw [← isDirectedPathFromTo_zero hP] at hl0
      exact ⟨0, hpos, Nat.pos_of_ne_zero fun hk0 ↦ hne (hk0 ▸ hl0), hl0⟩
    · obtain ⟨k₁, hk1l, _, hk1k, hl1⟩ := exists_crossing_in hnd hs hP.isDirectedPath.isChain
        (Nat.zero_le k) hk h0 hw
      exact ⟨k₁, hk1l, lt_of_le_of_ne hk1k fun h ↦ hne (by subst h; exact hl1), hl1⟩
  have hright : ∃ (k₂ : ℕ) (hk₂ : k₂ < P.length), k < k₂ ∧ (P[k₂]'hk₂).succ = s.label := by
    by_cases hl : P[P.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ∈ subtreeVerts s
    · have hll := hv (by rw [← isDirectedPathFromTo_last hP]; exact hl)
      rw [← isDirectedPathFromTo_last hP] at hll
      exact ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one,
        lt_of_le_of_ne (by omega : k ≤ P.length - 1) fun h ↦ hne (by subst h; exact hll), hll⟩
    · obtain ⟨k₂, hk2l, hkk2, _, hl2⟩ := exists_crossing_out hnd hs hP.isDirectedPath.isChain
        (by omega : k ≤ P.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one) hw hl
      exact ⟨k₂, hk2l, lt_of_le_of_ne hkk2 fun h ↦ hne (by subst h; exact hl2), hl2⟩
  obtain ⟨k₁, hk1l, hk1, h1⟩ := hleft; obtain ⟨k₂, hk2l, hk2, h2⟩ := hright
  have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hP.isDirectedPath.nodup)
    (a₁ := ⟨k₁, hk1l⟩) (a₂ := ⟨k₂, hk2l⟩) (Fin.succ_injective n (h1.trans h2.symm))); omega

private theorem isDirectedCycle_subset_or_disjoint_subtreeVerts {n : ℕ}
    {t : Order.RoseTree (Fin (n + 1))} (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup)
    (s : Order.RoseTree (Fin (n + 1))) (hs : s ∈ subtrees t) {C : List (Fin n)}
    (hC : (treeToDigraph t).IsDirectedCycle C) :
    (∀ w ∈ C, w ∈ subtreeVerts s) ∨ (∀ w ∈ C, w ∈ subtreeVerts s → w.succ = s.label) := by
  by_contra h; push Not at h; obtain ⟨⟨a, haC, haS⟩, ⟨b, hbC, hbS, hbne⟩⟩ := h
  let C' := C.rotate (C.idxOf a)
  have hC' : (treeToDigraph t).IsDirectedCycle C' := hC.rotate (C.idxOf a)
  have hpos : 0 < C'.length := List.length_pos_of_ne_nil hC'.ne_nil
  have h0 : C'[0]'hpos = a := by simp only [C', List.getElem_rotate, Nat.zero_add,
    Nat.mod_eq_of_lt (List.idxOf_lt_length_iff.mpr haC), List.getElem_idxOf]
  have hQch : (C' ++ [a]).IsChain (treeToDigraph t).Adj := List.isChain_append.mpr
    ⟨hC'.isChain, List.isChain_singleton _, fun x hx y hy ↦ by
      rw [List.getLast?_eq_some_getLast hC'.ne_nil, Option.mem_some_iff] at hx
      rw [List.head?_cons, Option.mem_some_iff] at hy
      have hhd : C'.head hC'.ne_nil = a := by rw [List.head_eq_getElem_zero]; exact h0
      have hadj := hC'.adj_getLast_head; rw [hhd] at hadj; subst x y; exact hadj⟩
  obtain ⟨k, hk0, hkb⟩ := List.getElem_of_mem ((List.mem_rotate (n := C.idxOf a)).mpr hbC)
  have hk : k < C'.length := hk0
  have hkQ : k < (C' ++ [a]).length := by rw [List.length_append, List.length_singleton]; omega
  have hQ0 : (C' ++ [a])[0]'(by rw [List.length_append]; omega) = a := by
    rw [List.getElem_append_left hpos]; exact h0
  have hQk : (C' ++ [a])[k]'hkQ = b := by rw [List.getElem_append_left hk]; exact hkb
  obtain ⟨k₁, hk1l, _, hk1k, hl1⟩ := exists_crossing_in hnd hs hQch (Nat.zero_le k) hkQ
    (by rw [hQ0]; exact haS) (by rw [hQk]; exact hbS)
  obtain ⟨k₂, hk2l, hkk2, hk2c, hl2⟩ := exists_crossing_out hnd hs hQch (Nat.le_of_lt hk)
    (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self C'.length)
    (by rw [hQk]; exact hbS) (by rw [List.getElem_append_right le_rfl]; simp [haS])
  have hk1' : k₁ < k := lt_of_le_of_ne hk1k fun h ↦
    hbne (by rw [← hQk]; simp only [← h]; exact hl1)
  have hk2' : k < k₂ := lt_of_le_of_ne hkk2 fun h ↦ hbne (by rw [← hQk]; simp only [h]; exact hl2)
  have h1' : C'[k₁]'(by omega) = (C' ++ [a])[k₁]'hk1l :=
    (List.getElem_append_left (by omega)).symm
  have h2' : C'[k₂]'(by omega) = (C' ++ [a])[k₂]'hk2l :=
    (List.getElem_append_left (by omega)).symm
  have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hC'.nodup) (a₁ := ⟨k₁, by omega⟩)
    (a₂ := ⟨k₂, by omega⟩)
    (h1'.trans (Fin.succ_injective n (hl1.trans hl2.symm)) |>.trans h2'.symm))
  omega

private theorem mem_cycleEdges_rotate {α : Type*} {L : List α} {k : ℕ} {a b : α} :
    (a, b) ∈ cycleEdges (L.rotate k) ↔ (a, b) ∈ cycleEdges L := by
  cases L with
  | nil => simp only [List.rotate_nil]
  | cons x xs =>
    simp only [mem_cycleEdges_iff, List.length_rotate, List.getElem_rotate, List.length_cons]
    have hpos : 0 < xs.length + 1 := Nat.succ_pos _
    have get_mod : ∀ {i j : ℕ} (hi : i < xs.length + 1) (hj : j < xs.length + 1),
        i = j → (x :: xs)[i]'hi = (x :: xs)[j]'hj := fun _ _ h ↦ by subst h; rfl
    refine ⟨fun ⟨i, hi, ha, hb⟩ ↦ ⟨(i + k) % (xs.length + 1), Nat.mod_lt _ hpos, ha, hb.trans
      (get_mod _ _
        (by rw [Nat.mod_add_mod, Nat.mod_add_mod, show i + 1 + k = i + k + 1 by omega]))⟩,
      fun ⟨j, hj, ha, hb⟩ ↦ ?_⟩
    have hkmod := Nat.mod_lt k hpos; have hkdiv := Nat.div_add_mod k (xs.length + 1)
    have hij : ((j + (xs.length + 1 - k % (xs.length + 1))) % (xs.length + 1) + k) %
        (xs.length + 1) = j := by
      rw [Nat.mod_add_mod, show j + (xs.length + 1 - k % (xs.length + 1)) + k =
        j + (xs.length + 1) + (xs.length + 1) * (k / (xs.length + 1)) by omega,
        Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have h2 : (((j + (xs.length + 1 - k % (xs.length + 1))) % (xs.length + 1) + 1) %
        (xs.length + 1) + k) % (xs.length + 1) = (j + 1) % (xs.length + 1) := by
      rw [Nat.mod_add_mod, show (j + (xs.length + 1 - k % (xs.length + 1))) % (xs.length + 1) +
        1 + k = (j + (xs.length + 1 - k % (xs.length + 1))) % (xs.length + 1) + k + 1 by omega,
        ← Nat.mod_add_mod, hij]
    exact ⟨(j + (xs.length + 1 - k % (xs.length + 1))) % (xs.length + 1), Nat.mod_lt _ hpos,
      ha.trans (get_mod _ _ hij.symm), hb.trans (get_mod _ _ h2.symm)⟩

private theorem mem_cycleEdges_of_isRotated {α : Type*} {L L' : List α} (hrot : L ~r L')
    {a b : α} : (a, b) ∈ cycleEdges L' ↔ (a, b) ∈ cycleEdges L := by
  obtain ⟨_, rfl⟩ := hrot; exact mem_cycleEdges_rotate

private theorem isChain_cycleEdges {α : Type*} (L : List α) :
    L.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L) :=
  List.isChain_iff_getElem.mpr fun i hi ↦ mem_cycleEdges_iff.mpr
    ⟨i, by omega, rfl, by simp only [Nat.mod_eq_of_lt hi]⟩

private theorem exists_chain_cycleEdges_of_mem {α : Type*} {L : List α} (hnd : L.Nodup)
    (_hlen : 2 ≤ L.length) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    ∃ P : List α, P ≠ [] ∧ P.Nodup ∧ P.head? = some a ∧ P.getLast? = some b ∧
      P.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L) ∧ ∀ w ∈ P, w ∈ L := by
  classical
  let L' := L.rotate (L.idxOf a); have hL'len : L'.length = L.length := List.length_rotate L _
  have hm_lt : L'.idxOf b < L'.length := List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hb)
  have h0 : L'[0]'(by omega) = a := by simp only [L', List.getElem_rotate, Nat.zero_add,
    Nat.mod_eq_of_lt (List.idxOf_lt_length_iff.mpr ha), List.getElem_idxOf]
  have hm_pos : 0 < L'.idxOf b := Nat.pos_of_ne_zero fun h0' ↦ hne <|
    h0.symm.trans ((show L'[0]'(by omega) = L'[L'.idxOf b]'hm_lt by congr 1; exact h0'.symm).trans
      (List.getElem_idxOf hm_lt))
  let P := L'.take (L'.idxOf b + 1)
  have hPlen : P.length = L'.idxOf b + 1 := List.length_take_of_le (by omega)
  refine ⟨P, List.ne_nil_of_length_pos (by omega),
    (List.nodup_rotate.mpr hnd).sublist (List.take_sublist _ _), ?_, ?_,
    ((isChain_cycleEdges L').take _).imp fun _ _ h ↦ mem_cycleEdges_rotate.mp h,
    fun w hw ↦ List.mem_rotate.mp (List.mem_of_mem_take hw)⟩
  · rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), h0]
  · rw [List.getLast?_eq_getElem?, hPlen, Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem hm_lt, List.getElem_idxOf]

private theorem eq_of_chain_cycleEdges {α : Type*} {L : List α} (hnd : L.Nodup) :
    ∀ {P Q : List α}, P ≠ [] → Q ≠ [] → P.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L) →
      Q.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L) →
      P.head? = Q.head? → P.length = Q.length → P = Q
  | [], _, hPne, _, _, _, _, _ => absurd rfl hPne
  | [x], Q, _, hQne, _, _, hhead, hlen => by
    rcases Q with _ | ⟨y, _ | ⟨_, _⟩⟩
    · exact absurd rfl hQne
    · simpa using congrArg (· :: []) (Option.some.inj hhead)
    · simp only [List.length_cons, List.length_nil] at hlen; omega
  | x :: y :: xs, Q, _, hQne, hPch, hQch, hhead, hlen => by
    rcases Q with _ | ⟨a, _ | ⟨b, zs⟩⟩
    · exact absurd rfl hQne
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
      have hxy := (List.isChain_cons_cons.mp hPch).1
      have hxb := (List.isChain_cons_cons.mp hQch).1
      have hyb := (existsUnique_out_cycleEdges hnd (mem_of_mem_cycleEdges hxy).1).unique hxy hxb
      subst hyb; exact congrArg (x :: ·) (eq_of_chain_cycleEdges hnd (by simp) (by simp)
        (List.isChain_cons_cons.mp hPch).2 (List.isChain_cons_cons.mp hQch).2 rfl
        (by simp only [List.length_cons] at hlen ⊢; omega))

private theorem take_min_eq_of_chain_cycleEdges {α : Type*} {L A B : List α} (hnd : L.Nodup)
    (hAne : A ≠ []) (hBne : B ≠ []) (hAch : A.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L))
    (hBch : B.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L)) (hhead : A.head? = B.head?) :
    A.take (min A.length B.length) = B.take (min A.length B.length) := by
  let m := min A.length B.length
  have hmne : m ≠ 0 := Nat.ne_of_gt (lt_min (List.length_pos_of_ne_nil hAne)
    (List.length_pos_of_ne_nil hBne))
  exact eq_of_chain_cycleEdges hnd
    (List.ne_nil_of_length_pos (by simp only [List.length_take]; omega))
    (List.ne_nil_of_length_pos (by simp only [List.length_take]; omega))
    (hAch.take m) (hBch.take m)
    (by rw [List.head?_take, List.head?_take, ite_eq_right_iff.mpr (fun h ↦ absurd h hmne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hmne), hhead]) (by simp [List.length_take])

private theorem getElem_pred_eq_of_take_lt {α : Type*} {A B : List α} (hAne : A ≠ [])
    (ht : A.take (min A.length B.length) = B.take (min A.length B.length))
    (hlt : A.length < B.length) :
    A[A.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hAne) Nat.zero_lt_one) =
      B[A.length - 1]'(by omega) := Option.some.inj <| by
  have hApos := List.length_pos_of_ne_nil hAne
  rw [Nat.min_eq_left hlt.le, List.take_length] at ht
  have hq := congrArg (·[A.length - 1]?) ht
  rwa [List.getElem?_eq_getElem (by omega : A.length - 1 < A.length),
    List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hq

private theorem eq_of_chain_cycleEdges_end {α : Type*} {L : List α} (hnd : L.Nodup)
    {P Q : List α} (hPne : P ≠ []) (hQne : Q ≠ []) (hPnd : P.Nodup) (hQnd : Q.Nodup)
    (hPch : P.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L))
    (hQch : Q.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L))
    (hhead : P.head? = Q.head?) (hlast : P.getLast? = Q.getLast?) : P = Q := by
  have htake := take_min_eq_of_chain_cycleEdges hnd hPne hQne hPch hQch hhead
  have hnotlt : ∀ {A B : List α} (hAne : A ≠ []) (hBne : B ≠ []), B.Nodup →
      A.take (min A.length B.length) = B.take (min A.length B.length) →
      A.getLast? = B.getLast? → A.length < B.length → False :=
    fun {A B} hAne hBne hBnd ht hlst hlt ↦ by
      have hApos := List.length_pos_of_ne_nil hAne; have hBpos := List.length_pos_of_ne_nil hBne
      have hblast : A.getLast hAne = B.getLast hBne := Option.some.inj
        ((List.getLast?_eq_some_getLast hAne).symm.trans
          (hlst.trans (List.getLast?_eq_some_getLast hBne)))
      rw [List.getLast_eq_getElem hAne, List.getLast_eq_getElem hBne] at hblast
      have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hBnd)
        (a₁ := ⟨A.length - 1, by omega⟩) (a₂ := ⟨B.length - 1, by omega⟩)
        ((getElem_pred_eq_of_take_lt hAne ht hlt).symm.trans hblast))
      omega
  have hlen : P.length = Q.length := by
    rcases lt_trichotomy P.length Q.length with hlt | hEq | hgt
    · exact absurd hlt (hnotlt hPne hQne hQnd htake hlast)
    · exact hEq
    · exact absurd hgt
        (hnotlt hQne hPne hPnd (by simpa [Nat.min_comm] using htake.symm) hlast.symm)
  rwa [show min P.length Q.length = P.length from Nat.min_eq_left hlen.le,
    List.take_length, hlen, List.take_length] at htake

private theorem isRotated_of_cycle_subset_cycleEdges {α : Type*} {L C : List α} (hndL : L.Nodup)
    (_hlenL : 2 ≤ L.length) (hCne : C ≠ []) (hCnd : C.Nodup)
    (hCch : C.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L))
    (hClast : (C.getLast hCne, C.head hCne) ∈ cycleEdges L) : C ~r L := by
  classical
  have hCsubL : ∀ w ∈ C, w ∈ L := fun w hw ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    by_cases hi1 : i + 1 < C.length
    · exact (mem_of_mem_cycleEdges (List.isChain_iff_getElem.mp hCch i hi1)).1
    · exact (show C[i] = C.getLast hCne by rw [List.getLast_eq_getElem]; congr 1; omega) ▸
        (mem_of_mem_cycleEdges hClast).1
  have hCleL : C.length ≤ L.length := by
    rw [← List.toFinset_card_of_nodup hCnd, ← List.toFinset_card_of_nodup hndL]
    exact Finset.card_le_card fun w hw ↦
      List.mem_toFinset.mpr (hCsubL w (List.mem_toFinset.mp hw))
  let L' := L.rotate (L.idxOf (C.head hCne))
  have hL'nd : L'.Nodup := List.nodup_rotate.mpr hndL
  have hL'len : L'.length = L.length := List.length_rotate L _
  have hL'ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL'0 : L'[0]'(by omega) = C.head hCne := by simp only [L', List.getElem_rotate,
    Nat.zero_add,
    Nat.mod_eq_of_lt (List.idxOf_lt_length_iff.mpr (mem_of_mem_cycleEdges hClast).2),
    List.getElem_idxOf]
  have hL'ch : L'.IsChain (fun x y ↦ (x, y) ∈ cycleEdges L) :=
    (isChain_cycleEdges L').imp fun _ _ h ↦ mem_cycleEdges_rotate.mp h
  have hhead : C.head? = L'.head? := by rw [List.head?_eq_some_head hCne, List.head?_eq_getElem?,
    List.getElem?_eq_getElem (by omega : 0 < L'.length), hL'0]
  have htake := take_min_eq_of_chain_cycleEdges hndL hCne hL'ne hCch hL'ch hhead
  have hlen : C.length = L'.length := le_antisymm (by omega) <| not_lt.mp fun hlt ↦ by
    have hCpos := List.length_pos_of_ne_nil hCne
    have h1 : (C[C.length - 1]'(by omega), L'[C.length]'hlt) ∈ cycleEdges L := by
      rw [getElem_pred_eq_of_take_lt hCne htake hlt,
        ← show L'[C.length - 1 + 1]'(by omega) = L'[C.length]'hlt by
          simp [Nat.sub_add_cancel hCpos]]
      exact List.isChain_iff_getElem.mp hL'ch (C.length - 1) (by omega)
    have h2 : (C[C.length - 1]'(by omega), L'[0]'(by omega)) ∈ cycleEdges L := by
      rw [hL'0, ← List.getLast_eq_getElem hCne]; exact hClast
    have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hL'nd) (a₁ := ⟨C.length, hlt⟩)
      (a₂ := ⟨0, by omega⟩)
      ((existsUnique_out_cycleEdges hndL (mem_of_mem_cycleEdges h2).1).unique h1 h2))
    omega
  rw [show min C.length L'.length = C.length from Nat.min_eq_left hlen.le, List.take_length, hlen,
    List.take_length] at htake
  exact List.IsRotated.symm ⟨L.idxOf (C.head hCne), htake.symm⟩

private theorem isDirectedPathFromTo_take {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) {k : ℕ} (hk : k < P.length) :
    D.IsDirectedPathFromTo (P.take (k + 1)) u P[k] :=
  ⟨hP.isDirectedPath.take (by omega), by rw [List.head?_take]; simp [hP.head?_eq],
    by rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega), Nat.add_sub_cancel,
      List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hk]⟩

private theorem isDirectedPathFromTo_drop {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) {k : ℕ} (hk : k < P.length) :
    D.IsDirectedPathFromTo (P.drop k) P[k] v :=
  ⟨hP.isDirectedPath.drop hk, by rw [List.head?_drop, List.getElem?_eq_getElem hk], by
    have hne : P.drop k ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [List.getLast?_eq_some_getLast hne, List.getLast_drop,
      ← List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil, hP.getLast?_eq]⟩

private theorem take_append_drop_tail {α : Type*} (Q : List α) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    Q.take (k₁ + 1) ++ ((Q.take (k₂ + 1)).drop k₁).tail ++ (Q.drop k₂).tail = Q := by
  rw [List.tail_drop, List.tail_drop, ← show (Q.take (k₂ + 1)).take (k₁ + 1) = Q.take (k₁ + 1) by
    rw [List.take_take, Nat.min_eq_left (by omega)], List.take_append_drop, List.take_append_drop]

private theorem mem_subtreeCycle_of_active {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    {a : Fin (n + 1)} {cs : List (Order.RoseTree (Fin (n + 1)))}
    (hact : IsActiveSubtree t (.node a cs)) {x : Fin n}
    (hx : x.succ = a ∨ ∃ c ∈ cs, c.label = x.succ) : x ∈ subtreeCycle (.node a cs) := by
  rw [mem_subtreeCycle_iff, mem_localCycleVertices_false_iff]
  rcases hx with hxa | ⟨c, hc, hcl⟩
  · exact .inr ⟨hxa ▸ Fin.succ_ne_zero x,
      ((isActiveSubtree_iff.mp hact).2.resolve_left fun h ↦ Fin.succ_ne_zero x (hxa.trans h.1)).2,
      .inl hxa⟩
  · by_cases ha0 : a = 0
    · exact .inl ⟨ha0, (isActiveSubtree_iff.mp hact).2.elim And.right fun h ↦ absurd ha0 h.1,
        c, hc, hcl.symm⟩
    · exact .inr ⟨ha0, (isActiveSubtree_iff.mp hact).2.elim (fun h ↦ absurd h.1 ha0) And.right,
        .inr ⟨c, hc, hcl.symm⟩⟩

private theorem subtree_gate_eq_of_mem_cycle {n : ℕ} {a : Fin (n + 1)}
    {cs : List (Order.RoseTree (Fin (n + 1)))}
    (hsnd : (PaperLib.Order.RoseTree.preorder (Order.RoseTree.node a cs)).Nodup)
    {c : Order.RoseTree (Fin (n + 1))} (hc : c ∈ cs) {x : Fin n}
    (hxc : x ∈ subtreeVerts c) (hxC : x ∈ subtreeCycle (.node a cs)) : x.succ = c.label := by
  have hchild : ∀ {d : Order.RoseTree (Fin (n + 1))},
      d ∈ cs → x.succ = d.label → x.succ = c.label := fun {d} hd hxd ↦
    if hdc : d = c then hxd.trans (hdc ▸ rfl) else absurd (disjoint_preorder_of_mem_children hsnd
      hd hc hdc (hxd ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)) hxc) False.elim
  rw [mem_subtreeCycle_iff, mem_localCycleVertices_false_iff] at hxC
  rcases hxC with ⟨_, _, d, hd, hxd⟩ | ⟨_, _, hxa | ⟨d, hd, hxd⟩⟩
  · exact hchild hd hxd
  · rw [PaperLib.Order.RoseTree.preorder_node, List.nodup_cons] at hsnd
    have hxa' : x.succ = a := hxa
    exact absurd (List.mem_flatMap.mpr ⟨c, hc, hxa' ▸ mem_subtreeVerts_iff.mp hxc⟩) hsnd.1
  · exact hchild hd hxd

private theorem isDirectedPathFromTo_singleton {V : Type*} (D : Digraph V) (u : V) :
    D.IsDirectedPathFromTo [u] u u := ⟨Digraph.isDirectedPath_singleton D u, rfl, rfl⟩

private theorem exit_subtreeVerts {n : ℕ} {t c : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hc : c ∈ subtrees t) {u g v : Fin n}
    (hu : u ∈ subtreeVerts c)
    (hv : v ∉ subtreeVerts c) (hg : g.succ = c.label) {P Q : List (Fin n)}
    (hPuniq : ∀ R, (treeToDigraph t).IsDirectedPathFromTo R u g → R = P)
    (hQ : (treeToDigraph t).IsDirectedPathFromTo Q u v) :
    ∃ (k₁ : ℕ) (hk₁ : k₁ < Q.length), Q[k₁]'hk₁ = g ∧ Q.take (k₁ + 1) = P ∧
      ∀ (k : ℕ), k₁ < k → ∀ (hk : k < Q.length), Q[k]'hk ∉ subtreeVerts c := by
  obtain ⟨k₁, hk1l, _, _, hk1eq⟩ := exists_crossing_out hnd hc hQ.isDirectedPath.isChain
    (Nat.zero_le _) (Nat.sub_lt hQ.isDirectedPath.length_pos zero_lt_one)
    (by rw [isDirectedPathFromTo_zero hQ]; exact hu)
    (by rw [isDirectedPathFromTo_last hQ]; exact hv)
  have hQk1 : Q[k₁]'hk1l = g := Fin.succ_injective n (hk1eq.trans hg.symm)
  refine ⟨k₁, hk1l, hQk1, hPuniq _ (by simpa [hQk1] using isDirectedPathFromTo_take hQ hk1l),
    fun k hk1k hklen hQk ↦ ?_⟩
  have hdrop := isDirectedPathFromTo_drop hQ hk1l; rw [hQk1] at hdrop
  have hQk_eq := isDirectedPathFromTo_disjoint_subtreeVerts_sdiff hnd hc hdrop (fun _ ↦ hg)
    (fun hv' ↦ absurd hv' hv) (Q[k]'hklen) (List.mem_iff_getElem.mpr
      ⟨k - k₁, by simp; omega, by simp [Nat.add_sub_cancel' hk1k.le]⟩) hQk
  have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hQ.isDirectedPath.nodup)
    (a₁ := ⟨k₁, hk1l⟩) (a₂ := ⟨k, hklen⟩)
    (hQk1.trans (Fin.succ_injective n (hg.trans hQk_eq.symm)))); omega

private theorem enter_subtreeVerts {n : ℕ} {t c : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hc : c ∈ subtrees t) {u g v : Fin n}
    (hu : u ∉ subtreeVerts c)
    (hv : v ∈ subtreeVerts c) (hg : g.succ = c.label) {P Q : List (Fin n)}
    (hPuniq : ∀ R, (treeToDigraph t).IsDirectedPathFromTo R g v → R = P)
    (hQ : (treeToDigraph t).IsDirectedPathFromTo Q u v) :
    ∃ (k₂ : ℕ) (hk₂ : k₂ < Q.length), Q[k₂]'hk₂ = g ∧ Q.drop k₂ = P ∧
      ∀ (k : ℕ) (hk : k < Q.length), k < k₂ → Q[k]'hk ∉ subtreeVerts c := by
  obtain ⟨k₂, hk2l, _, _, hk2eq⟩ := exists_crossing_in hnd hc hQ.isDirectedPath.isChain
    (Nat.zero_le _) (Nat.sub_lt hQ.isDirectedPath.length_pos zero_lt_one)
    (by rw [isDirectedPathFromTo_zero hQ]; exact hu)
    (by rw [isDirectedPathFromTo_last hQ]; exact hv)
  have hQk2 : Q[k₂]'hk2l = g := Fin.succ_injective n (hk2eq.trans hg.symm)
  refine ⟨k₂, hk2l, hQk2, hPuniq _ (by simpa [hQk2] using isDirectedPathFromTo_drop hQ hk2l),
    fun k hklen hkk2 hQk ↦ ?_⟩
  have htake := isDirectedPathFromTo_take hQ hk2l; rw [hQk2] at htake
  have hQk_eq := isDirectedPathFromTo_disjoint_subtreeVerts_sdiff hnd hc htake
    (fun hu' ↦ absurd hu' hu) (fun _ ↦ hg) (Q[k]'hklen) (List.mem_iff_getElem.mpr
      ⟨k, by rw [List.length_take_of_le (by omega)]; omega, by rw [List.getElem_take]⟩) hQk
  have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hQ.isDirectedPath.nodup)
    (a₁ := ⟨k, hklen⟩) (a₂ := ⟨k₂, hk2l⟩)
    ((Fin.succ_injective n (hQk_eq.trans hg.symm)).trans hQk2.symm)); omega

private theorem existsUnique_path_via_cycle {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) {a : Fin (n + 1)}
    {cs : List (Order.RoseTree (Fin (n + 1)))} (hs : .node a cs ∈ subtrees t)
    (hact : IsActiveSubtree t (.node a cs)) {u v g_u g_v : Fin n} {P_u P_v : List (Fin n)}
    {S_u S_v : Set (Fin n)} (hu : u ∈ subtreeVerts (.node a cs))
    (hv : v ∈ subtreeVerts (.node a cs)) (hguC : g_u ∈ subtreeCycle (.node a cs))
    (hgvC : g_v ∈ subtreeCycle (.node a cs)) (hguS : g_u ∈ S_u) (hgvS : g_v ∈ S_v)
    (hPu : (treeToDigraph t).IsDirectedPathFromTo P_u u g_u)
    (hPv : (treeToDigraph t).IsDirectedPathFromTo P_v g_v v) (hPuS : ∀ x ∈ P_u, x ∈ S_u)
    (hPvS : ∀ x ∈ P_v, x ∈ S_v) (hSu : ∀ x ∈ S_u, x ∈ subtreeCycle (.node a cs) → x = g_u)
    (hSv : ∀ x ∈ S_v, x ∈ subtreeCycle (.node a cs) → x = g_v) (hdisj : Disjoint S_u S_v)
    (hu_not : ∀ c ∈ cs, ∀ w ∈ subtreeVerts c, w ∉ S_u → u ∉ subtreeVerts c)
    (hv_not : ∀ c ∈ cs, ∀ w ∈ subtreeVerts c, w ∉ S_v → v ∉ subtreeVerts c)
    (hQk1 : ∀ Q, (treeToDigraph t).IsDirectedPathFromTo Q u v → ∃ (k₁ : ℕ) (hk₁ : k₁ < Q.length),
      Q[k₁]'hk₁ = g_u ∧ Q.take (k₁ + 1) = P_u ∧ ∀ k, k₁ < k → ∀ hk : k < Q.length, Q[k]'hk ∉ S_u)
    (hQk2 : ∀ Q, (treeToDigraph t).IsDirectedPathFromTo Q u v → ∃ (k₂ : ℕ) (hk₂ : k₂ < Q.length),
      Q[k₂]'hk₂ = g_v ∧ Q.drop k₂ = P_v ∧ ∀ k, ∀ hk : k < Q.length, k < k₂ → Q[k]'hk ∉ S_v) :
    ∃! P : List (Fin n), (treeToDigraph t).IsDirectedPathFromTo P u v := by
  have hcyc_nd := nodup_subtreeCycle hnd hroot hs
  have hcyc_len : 2 ≤ (subtreeCycle (.node a cs)).length := by
    rw [← List.length_map (f := Fin.succ), map_succ_subtreeCycle hnd hroot hs]
    exact two_le_length_localCycleVertices_of_active hact
  obtain ⟨M, hMne, hMnd, hMhd, hMlast, hMch, hMsub⟩ := exists_chain_cycleEdges_of_mem hcyc_nd
    hcyc_len hguC hgvC (fun hEq ↦ Set.disjoint_left.mp hdisj hguS (hEq ▸ hgvS))
  have hM_path : (treeToDigraph t).IsDirectedPathFromTo M g_u g_v := ⟨⟨hMne, hMnd,
    hMch.imp fun _ _ h ↦ (treeToDigraph_adj_iff_exists_cycleEdges hnd hroot).mpr ⟨_, hact, h⟩⟩,
    hMhd, hMlast⟩
  have hdisj1 : List.Disjoint P_u M.tail := fun x hxPu hxMt ↦ by
    have hx := hSu x (hPuS x hxPu) (hMsub x (List.mem_of_mem_tail hxMt))
    rcases M with _ | ⟨m₀, _⟩
    · exact absurd rfl hMne
    · exact (List.nodup_cons.mp hMnd).1 ((by simpa using hMhd : m₀ = g_u) ▸ hx ▸ hxMt)
  have hdisj2 : List.Disjoint (P_u ++ M.tail) P_v.tail := fun x hxPM hxPvt ↦ by
    have hngv : x ≠ g_v := by
      rcases P_v with _ | ⟨p₀, _⟩
      · exact absurd rfl hPv.isDirectedPath.ne_nil
      · exact fun h ↦ (List.nodup_cons.mp hPv.isDirectedPath.nodup).1
          ((by simpa using hPv.head?_eq : p₀ = g_v) ▸ h ▸ hxPvt)
    rcases List.mem_append.mp hxPM with h | h
    · exact Set.disjoint_left.mp hdisj (hPuS x h) (hPvS x (List.mem_of_mem_tail hxPvt))
    · exact hngv (hSv x (hPvS x (List.mem_of_mem_tail hxPvt)) (hMsub x (List.mem_of_mem_tail h)))
  refine ⟨(P_u ++ M.tail) ++ P_v.tail, (hPu.append_tail hM_path hdisj1).append_tail hPv hdisj2,
    fun Q hQ ↦ ?_⟩
  obtain ⟨k₁, hk1l, hQk1_eq, hQtake, hQ_gt⟩ := hQk1 Q hQ
  obtain ⟨k₂, hk2l, hQk2_eq, hQdrop, hQ_lt⟩ := hQk2 Q hQ
  have hk12 : k₁ < k₂ := by_contra fun _ ↦ Set.disjoint_left.mp hdisj
    (hPuS _ (hQtake ▸ List.mem_iff_getElem.mpr
      ⟨k₂, by rw [List.length_take_of_le (by omega)]; omega, by rw [List.getElem_take]⟩))
    (hQk2_eq ▸ hgvS)
  let Q₂ := (Q.take (k₂ + 1)).drop k₁
  have hQ₂_path : (treeToDigraph t).IsDirectedPathFromTo Q₂ g_u g_v := by
    have hd := isDirectedPathFromTo_drop (isDirectedPathFromTo_take hQ hk2l) (k := k₁)
      (by rw [List.length_take_of_le (by omega)]; omega)
    rwa [List.getElem_take, hQk1_eq, hQk2_eq] at hd
  have hQ₂_sub : ∀ w ∈ Q₂, w ∈ subtreeCycle (.node a cs) := fun w hwQ₂ ↦ by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwQ₂
    have hm' : k₁ + m ≤ k₂ := by
      simp only [Q₂, List.length_drop,
        List.length_take_of_le (by omega : k₂ + 1 ≤ Q.length)] at hm
      omega
    rw [show Q₂[m]'hm = Q[k₁ + m]'(by omega) by simp [Q₂]]
    by_cases hmk1 : k₁ + m = k₁
    · have hEq : Q[k₁ + m]'(by omega) = g_u := by rw [← hQk1_eq]; congr 1
      exact hEq ▸ hguC
    · by_cases hmk2 : k₁ + m = k₂
      · have hEq : Q[k₁ + m]'(by omega) = g_v := by rw [← hQk2_eq]; congr 1
        exact hEq ▸ hgvC
      · have hw_s := isDirectedPathFromTo_subset_subtreeVerts hnd hs hQ hu hv _
          (List.getElem_mem (by omega : k₁ + m < Q.length))
        rw [mem_subtreeVerts_iff, PaperLib.Order.RoseTree.preorder_node, List.mem_cons,
          List.mem_flatMap] at hw_s
        rcases hw_s with hwa | ⟨c, hc, hwc⟩
        · exact mem_subtreeCycle_of_active hact (.inl hwa)
        · exact mem_subtreeCycle_of_active hact (.inr ⟨c, hc,
            (isDirectedPathFromTo_disjoint_subtreeVerts_sdiff hnd
              (mem_subtrees_of_mem_children hs hc) hQ
              (fun hu' ↦ absurd hu' (hu_not c hc _ hwc (hQ_gt _ (by omega) (by omega))))
              (fun hv' ↦ absurd hv' (hv_not c hc _ hwc (hQ_lt _ (by omega) (by omega))))
              (Q[k₁ + m]'(by omega)) (List.getElem_mem (by omega)) hwc).symm⟩)
  have hQ₂_ch : Q₂.IsChain (fun x y ↦ (x, y) ∈ cycleEdges (subtreeCycle (.node a cs))) :=
    List.isChain_iff_getElem.mpr fun i hi ↦ by
      have hadj := List.isChain_iff_getElem.mp hQ₂_path.isDirectedPath.isChain i hi
      obtain ⟨q, ⟨hq, hcyc⟩, -⟩ := existsUnique_subtreeCycle_adj hnd hroot hadj
      have hq_eq : q = .node a cs := by_contra fun hne ↦ isLoopless_treeToDigraph hnd (Q₂[i]) (by
        have hEq := Fin.succ_injective n
          (eq_of_mem_localCycleVertices_two hnd hs (isActiveSubtree_iff.mp hq).1
          (fun h ↦ hne h.symm) (mem_subtreeCycle_iff.mp (hQ₂_sub _ (List.getElem_mem (by omega))))
          (mem_subtreeCycle_iff.mp (hQ₂_sub _ (List.getElem_mem hi)))
          (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc).1)
          (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc).2))
        exact hEq ▸ hadj)
      exact hq_eq ▸ hcyc
  have hQ₂_eq : Q₂ = M := eq_of_chain_cycleEdges_end hcyc_nd hQ₂_path.isDirectedPath.ne_nil hMne
    hQ₂_path.isDirectedPath.nodup hMnd hQ₂_ch hMch
    (hQ₂_path.head?_eq.trans hMhd.symm) (hQ₂_path.getLast?_eq.trans hMlast.symm)
  rw [← hQtake, ← hQ₂_eq, ← hQdrop]; exact (take_append_drop_tail Q hk12.le).symm

private theorem existsUnique_isDirectedPathFromTo_subtree {n : ℕ}
    {t : Order.RoseTree (Fin (n + 1))} (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup)
    (hroot : t.label = 0) :
    ∀ s ∈ subtrees t, ∀ {u v : Fin n}, u ∈ subtreeVerts s → v ∈ subtreeVerts s →
      ∃! P : List (Fin n), (treeToDigraph t).IsDirectedPathFromTo P u v := by
  intro s hs; induction s using Order.RoseTree.induction_on with
  | node a cs ih =>
    intro u v hu hv
    by_cases huv : u = v
    · subst huv; refine ⟨[u], isDirectedPathFromTo_singleton _ u, fun Q hQ ↦ ?_⟩
      rcases Q with _ | ⟨x, _ | ⟨y, xs⟩⟩
      · exact absurd rfl hQ.isDirectedPath.ne_nil
      · simpa using hQ.head?_eq
      · have hl : (x :: y :: xs).getLast (by simp) = u :=
          Option.some.inj ((List.getLast?_eq_some_getLast (by simp)).symm.trans hQ.getLast?_eq)
        exact absurd ((by simpa using hQ.head?_eq : x = u) ▸ hl ▸ List.getLast_mem (by simp))
          (List.nodup_cons.mp hQ.isDirectedPath.nodup).1
    · by_cases hsame : ∃ c ∈ cs, u ∈ subtreeVerts c ∧ v ∈ subtreeVerts c
      · obtain ⟨c, hc, huc, hvc⟩ := hsame
        exact ih c hc (mem_subtrees_of_mem_children hs hc) huc hvc
      · have hsnd : (PaperLib.Order.RoseTree.preorder (Order.RoseTree.node a cs)).Nodup :=
          nodup_preorder_of_mem_subtrees hnd hs
        have hact : IsActiveSubtree t (.node a cs) := isActiveSubtree_iff.mpr ⟨hs, by
          by_cases ha0 : a = 0
          · refine .inl ⟨ha0, ?_⟩
            rw [mem_subtreeVerts_iff, PaperLib.Order.RoseTree.preorder_node, ha0, List.mem_cons,
              List.mem_flatMap] at hu hv
            obtain ⟨c₁, hc₁, hu₁⟩ := hu.resolve_left (Fin.succ_ne_zero u)
            obtain ⟨c₂, hc₂, hv₂⟩ := hv.resolve_left (Fin.succ_ne_zero v)
            have hc12 : c₁ ≠ c₂ := fun hEq ↦ hsame ⟨c₁, hc₁, hu₁, hEq ▸ hv₂⟩
            rcases cs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
          · refine .inr ⟨ha0, ?_⟩
            rcases cs with _ | ⟨_, _⟩
            · rw [mem_subtreeVerts_iff, PaperLib.Order.RoseTree.preorder_node] at hu hv
              simp only [List.flatMap_nil, List.mem_singleton] at hu hv
              exact absurd (Fin.succ_injective n (hu.trans hv.symm)) huv
            · simp⟩
        have hcl_ne0 : ∀ {c : Order.RoseTree (Fin (n + 1))}, c ∈ cs → c.label ≠ 0 :=
          fun {c} hc h0 ↦ zero_notMem_preorder_of_mem_subtrees_ne hnd hroot
            (mem_subtrees_of_mem_children hs hc) (fun hct ↦ by
              have hsz := Order.RoseTree.size_lt_node_of_mem a hc
              have := size_le_of_mem_subtrees hs; rw [hct] at hsz; omega)
            (h0 ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl))
        have hu_c : u.succ = a ∨ ∃ c ∈ cs, u ∈ subtreeVerts c := by
          simpa [mem_subtreeVerts_iff, PaperLib.Order.RoseTree.preorder_node] using hu
        have hv_c : v.succ = a ∨ ∃ c ∈ cs, v ∈ subtreeVerts c := by
          simpa [mem_subtreeVerts_iff, PaperLib.Order.RoseTree.preorder_node] using hv
        have hnot_child : ∀ {x : Fin n}, x.succ = a → ∀ c ∈ cs, x ∉ subtreeVerts c :=
          fun hxa c hc hxc ↦
            (List.nodup_cons.mp (by rwa [PaperLib.Order.RoseTree.preorder_node] at hsnd)).1
            (List.mem_flatMap.mpr ⟨c, hc, hxa ▸ mem_subtreeVerts_iff.mp hxc⟩)
        obtain ⟨g_u, P_u, S_u, hguC, hguS, hPu, hPuS, hSu, hv_not_Su, hSu_disj, hu_not, hQk1⟩ :
            ∃ (g_u : Fin n) (P_u : List (Fin n)) (S_u : Set (Fin n)), g_u ∈ subtreeCycle
              (.node a cs) ∧ g_u ∈ S_u ∧ (treeToDigraph t).IsDirectedPathFromTo P_u u g_u ∧
              (∀ x ∈ P_u, x ∈ S_u) ∧ (∀ x ∈ S_u, x ∈ subtreeCycle (.node a cs) → x = g_u) ∧
              v ∉ S_u ∧ (∀ d ∈ cs, v ∈ subtreeVerts d → Disjoint S_u (subtreeVerts d)) ∧
              (∀ c ∈ cs, ∀ w ∈ subtreeVerts c, w ∉ S_u → u ∉ subtreeVerts c) ∧
              (∀ Q, (treeToDigraph t).IsDirectedPathFromTo Q u v →
                ∃ (k₁ : ℕ) (hk₁ : k₁ < Q.length),
                Q[k₁]'hk₁ = g_u ∧ Q.take (k₁ + 1) = P_u ∧
                ∀ k, k₁ < k → ∀ hk : k < Q.length, Q[k]'hk ∉ S_u) := by
          rcases hu_c with hua | ⟨c_u, hcu, huc⟩
          · refine ⟨u, [u], {u}, mem_subtreeCycle_of_active hact (.inl hua), rfl,
              isDirectedPathFromTo_singleton _ u, fun _ hx ↦ by simpa using hx, fun _ hx _ ↦ hx,
              fun h ↦ huv h.symm,
              fun d hd _ ↦ Set.disjoint_singleton_left.mpr (hnot_child hua d hd),
              fun c hc _ _ _ ↦ hnot_child hua c hc, fun Q hQ ↦ ⟨0, hQ.isDirectedPath.length_pos,
                isDirectedPathFromTo_zero hQ, by
                  rcases Q with _ | ⟨_, _⟩
                  · exact absurd rfl hQ.isDirectedPath.ne_nil
                  · simpa using hQ.head?_eq,
                fun k hk0 hklen hQk ↦ by
                  have := Fin.mk.inj
                    ((List.nodup_iff_injective_getElem.mp hQ.isDirectedPath.nodup)
                    (a₁ := ⟨0, hQ.isDirectedPath.length_pos⟩) (a₂ := ⟨k, hklen⟩)
                    ((isDirectedPathFromTo_zero hQ).trans (Set.mem_singleton_iff.mp hQk).symm))
                  omega⟩⟩
          · let g_u : Fin n := c_u.label.pred (hcl_ne0 hcu)
            have hgs : g_u.succ = c_u.label := Fin.succ_pred _ _
            have hgu_c : g_u ∈ subtreeVerts c_u :=
              mem_subtreeVerts_iff.mpr
                (hgs ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl))
            obtain ⟨P_u, hPu, hPu_uniq⟩ :=
              ih c_u hcu (mem_subtrees_of_mem_children hs hcu) huc hgu_c
            exact ⟨g_u, P_u, subtreeVerts c_u, mem_subtreeCycle_of_active hact
              (.inr ⟨c_u, hcu, hgs.symm⟩), hgu_c, hPu,
              isDirectedPathFromTo_subset_subtreeVerts hnd
                (mem_subtrees_of_mem_children hs hcu) hPu huc hgu_c,
              fun x hxS hxC ↦ Fin.succ_injective n
                ((subtree_gate_eq_of_mem_cycle hsnd hcu hxS hxC).trans hgs.symm),
              fun hvc ↦ hsame ⟨c_u, hcu, huc, hvc⟩,
              fun d hd hvd ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
                disjoint_preorder_of_mem_children hsnd hcu hd
                  (fun h ↦ hsame ⟨c_u, hcu, huc, h ▸ hvd⟩) h1 h2,
              fun c hc w hwc hwn huc' ↦ hwn (by rwa [show c_u = c from by_contra fun hne ↦
                disjoint_preorder_of_mem_children hsnd hcu hc hne huc huc']),
              fun Q hQ ↦ exit_subtreeVerts hnd (mem_subtrees_of_mem_children hs hcu) huc
                (fun hvc ↦ hsame ⟨c_u, hcu, huc, hvc⟩) hgs hPu_uniq hQ⟩
        obtain ⟨g_v, P_v, S_v, hgvC, hgvS, hPv, hPvS, hSv, hdisj_uv, hv_not, hQk2⟩ :
            ∃ (g_v : Fin n) (P_v : List (Fin n)) (S_v : Set (Fin n)), g_v ∈ subtreeCycle
              (.node a cs) ∧ g_v ∈ S_v ∧ (treeToDigraph t).IsDirectedPathFromTo P_v g_v v ∧
              (∀ x ∈ P_v, x ∈ S_v) ∧ (∀ x ∈ S_v, x ∈ subtreeCycle (.node a cs) → x = g_v) ∧
              Disjoint S_u S_v ∧ (∀ c ∈ cs, ∀ w ∈ subtreeVerts c, w ∉ S_v → v ∉ subtreeVerts c) ∧
              (∀ Q, (treeToDigraph t).IsDirectedPathFromTo Q u v →
                ∃ (k₂ : ℕ) (hk₂ : k₂ < Q.length),
                Q[k₂]'hk₂ = g_v ∧ Q.drop k₂ = P_v ∧
                ∀ k, ∀ hk : k < Q.length, k < k₂ → Q[k]'hk ∉ S_v) := by
          rcases hv_c with hva | ⟨c_v, hcv, hvc⟩
          · refine ⟨v, [v], {v}, mem_subtreeCycle_of_active hact (.inl hva), rfl,
              isDirectedPathFromTo_singleton _ v, fun _ hx ↦ by simpa using hx, fun _ hx _ ↦ hx,
              Set.disjoint_singleton_right.mpr hv_not_Su, fun c hc _ _ _ ↦ hnot_child hva c hc,
              fun Q hQ ↦ ⟨Q.length - 1, Nat.sub_lt hQ.isDirectedPath.length_pos zero_lt_one,
                isDirectedPathFromTo_last hQ, List.ext_getElem
                  (by simp [List.length_drop]; have := hQ.isDirectedPath.length_pos; omega)
                  (fun i hi _ ↦ by
                    have : i = 0 := by simp only [List.length_drop] at hi; omega
                    subst this; simp [isDirectedPathFromTo_last hQ]),
                fun k hklen hkl hQk ↦ by
                  have := Fin.mk.inj
                    ((List.nodup_iff_injective_getElem.mp hQ.isDirectedPath.nodup)
                    (a₁ := ⟨k, hklen⟩)
                    (a₂ := ⟨Q.length - 1, Nat.sub_lt hQ.isDirectedPath.length_pos zero_lt_one⟩)
                    ((Set.mem_singleton_iff.mp hQk).trans (isDirectedPathFromTo_last hQ).symm))
                  omega⟩⟩
          · let g_v : Fin n := c_v.label.pred (hcl_ne0 hcv)
            have hgs : g_v.succ = c_v.label := Fin.succ_pred _ _
            have hgv_c : g_v ∈ subtreeVerts c_v :=
              mem_subtreeVerts_iff.mpr
                (hgs ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl))
            obtain ⟨P_v, hPv, hPv_uniq⟩ :=
              ih c_v hcv (mem_subtrees_of_mem_children hs hcv) hgv_c hvc
            have hu_not_cv : u ∉ subtreeVerts c_v := fun huc' ↦ Set.disjoint_left.mp
              (hSu_disj c_v hcv hvc) (by_contra fun hnu ↦ hu_not c_v hcv u huc' hnu huc') huc'
            exact ⟨g_v, P_v, subtreeVerts c_v, mem_subtreeCycle_of_active hact
              (.inr ⟨c_v, hcv, hgs.symm⟩), hgv_c, hPv,
              isDirectedPathFromTo_subset_subtreeVerts hnd
                (mem_subtrees_of_mem_children hs hcv) hPv hgv_c hvc,
              fun x hxS hxC ↦ Fin.succ_injective n
                ((subtree_gate_eq_of_mem_cycle hsnd hcv hxS hxC).trans hgs.symm),
              hSu_disj c_v hcv hvc, fun c hc w hwc hwn hvc' ↦ hwn (by
                rwa [show c_v = c from by_contra fun hne ↦
                  disjoint_preorder_of_mem_children hsnd hcv hc hne hvc hvc']),
              fun Q hQ ↦ enter_subtreeVerts hnd (mem_subtrees_of_mem_children hs hcv)
                hu_not_cv hvc hgs hPv_uniq hQ⟩
        exact existsUnique_path_via_cycle hnd hroot hs hact hu hv hguC hgvC hguS hgvS hPu hPv
          hPuS hPvS hSu hSv hdisj_uv hu_not hv_not hQk1 hQk2

/-- For every `t` with `t.size = n + 1`, `(PaperLib.Order.RoseTree.preorder t).Nodup`, and
`t.label = 0`, any two vertices `u, v : Fin n` are joined by a unique simple directed path in
`treeToDigraph t`. -/
theorem existsUnique_isDirectedPathFromTo_treeToDigraph {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hsize : t.size = n + 1) (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup)
    (hroot : t.label = 0) (u v : Fin n) :
    ∃! P : List (Fin n), (treeToDigraph t).IsDirectedPathFromTo P u v :=
  existsUnique_isDirectedPathFromTo_subtree hnd hroot t (mem_subtrees_self t)
    (mem_preorder_of_size_of_nodup hsize hnd u.succ)
    (mem_preorder_of_size_of_nodup hsize hnd v.succ)

/-- Every vertex of `treeToDigraph t` has spanning in-arborescence count `1`. -/
theorem spanningInArborescenceCount_treeToDigraph_eq_one {n : ℕ}
    {t : Order.RoseTree (Fin (n + 1))} (hsize : t.size = n + 1)
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (v : Fin n) :
    (treeToDigraph t).spanningInArborescenceCount v = 1 := by
  refine (Digraph.forall_spanningInArborescenceCount_eq_one_iff_unique_path
    (treeToDigraph t)).mpr (fun u w ↦ ?_) v
  rw [Digraph.isLoopless_iff_loopless_eq.mp (isLoopless_treeToDigraph hnd)]
  exact existsUnique_isDirectedPathFromTo_treeToDigraph hsize hnd hroot u w

/-- When `1 ≤ n`, `treeToDigraph t` is weakly connected. -/
theorem connected_treeToDigraph {n : ℕ} (hn : 1 ≤ n) {t : Order.RoseTree (Fin (n + 1))}
    (hsize : t.size = n + 1) (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup)
    (hroot : t.label = 0) :
    (treeToDigraph t).toSimpleGraphInclusive.Connected := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Digraph.connected_of_forall_spanningInArborescenceCount_eq_one
    (spanningInArborescenceCount_treeToDigraph_eq_one hsize hnd hroot)

/-- Every simple directed cycle of `treeToDigraph t` is a cyclic rotation of `subtreeCycle s`
for a unique active subtree `s` of `t`. -/
theorem isDirectedCycle_treeToDigraph_iff {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) (C : List (Fin n)) :
    (treeToDigraph t).IsDirectedCycle C ↔
      ∃! s : Order.RoseTree (Fin (n + 1)), IsActiveSubtree t s ∧ C ~r subtreeCycle s := by
  classical
  refine ⟨fun hC ↦ ?_, fun ⟨s, ⟨hs, hrot⟩, _⟩ ↦
    (isDirectedCycle_subtreeCycle hnd hroot hs).of_isRotated hrot.symm⟩
  have h2C : 2 ≤ C.length := hC.two_le_length_of_isLoopless (isLoopless_treeToDigraph hnd)
  have ht_sub : ∀ w ∈ C, w ∈ subtreeVerts t := fun w hw ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hadj : ∃ w', (treeToDigraph t).Adj C[i] w' := if hi1 : i + 1 < C.length then
      ⟨_, List.isChain_iff_getElem.mp hC.isChain i hi1⟩ else ⟨_, (show C[i] = C.getLast hC.ne_nil
        by rw [List.getLast_eq_getElem]; congr 1; omega) ▸ hC.adj_getLast_head⟩
    obtain ⟨_, h⟩ := hadj; obtain ⟨q, ⟨hq, hcyc⟩, -⟩ := existsUnique_subtreeCycle_adj hnd hroot h
    exact preorder_subset_of_mem_subtrees (isActiveSubtree_iff.mp hq).1
      (mem_preorder_of_mem_localCycleVertices
        (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc).1))
  let S : Finset (Order.RoseTree (Fin (n + 1))) :=
    (subtrees t).toFinset.filter fun s ↦ ∀ w ∈ C, w ∈ subtreeVerts s
  obtain ⟨s, hsS, hsmin⟩ := S.exists_min_image Order.RoseTree.size
    ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_subtrees_self t), ht_sub⟩⟩
  have hs_sub : s ∈ subtrees t := List.mem_toFinset.mp (Finset.mem_filter.mp hsS).1
  have hCs : ∀ w ∈ C, w ∈ subtreeVerts s := (Finset.mem_filter.mp hsS).2
  have hC_cyc : ∀ w ∈ C, w ∈ subtreeCycle s := fun w hw ↦ by
    have hwS := hCs w hw
    rw [mem_subtreeVerts_iff, PaperLib.Order.RoseTree.preorder_def, List.mem_cons,
      List.mem_flatMap] at hwS
    rcases hwS with hwa | ⟨c, hc, hwc⟩
    · refine mem_subtreeCycle_iff.mpr (mem_localCycleVertices_false_iff.mpr (.inr ?_))
      have hc_ne : s.children ≠ [] := fun hnil ↦ by
        have h0s := hCs _ (List.getElem_mem (by omega : 0 < C.length))
        have h1s := hCs _ (List.getElem_mem (by omega : 1 < C.length))
        rw [mem_subtreeVerts_iff, PaperLib.Order.RoseTree.preorder_def, hnil, List.flatMap_nil,
          List.mem_singleton] at h0s h1s
        have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hC.nodup)
          (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) (Fin.succ_injective n (h0s.trans h1s.symm)))
        omega
      exact ⟨hwa ▸ Fin.succ_ne_zero w, List.length_pos_iff_ne_nil.mpr hc_ne, .inl hwa⟩
    · have hcs := mem_subtrees_of_mem_children hs_sub hc
      have hwc_lbl : w.succ = c.label :=
        match isDirectedCycle_subset_or_disjoint_subtreeVerts hnd c hcs hC with
        | .inl hsub => absurd (hsmin c (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hcs, hsub⟩))
            (by have : c.size < s.size := by
                  cases s; exact Order.RoseTree.size_lt_node_of_mem _ hc
                omega)
        | .inr hdisj => hdisj w hw hwc
      refine mem_subtreeCycle_iff.mpr (mem_localCycleVertices_false_iff.mpr
        (if h0 : s.label = 0 then .inl ⟨h0, ?_, c, hc, hwc_lbl⟩
         else .inr ⟨h0, List.length_pos_of_mem hc, .inr ⟨c, hc, hwc_lbl⟩⟩))
      by_contra hlt
      have hc1 : s.children = [c] := by
        rcases hcs' : s.children with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
      have := hsmin c (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hcs, fun z hz ↦ by
        have hzs := hCs z hz
        rw [mem_subtreeVerts_iff, PaperLib.Order.RoseTree.preorder_def, h0, hc1,
          List.flatMap_singleton, List.mem_cons] at hzs
        exact hzs.resolve_left (Fin.succ_ne_zero z)⟩)
      have : c.size < s.size := by cases s; exact Order.RoseTree.size_lt_node_of_mem _ hc
      omega
  have hact : IsActiveSubtree t s := isActiveSubtree_iff.mpr ⟨hs_sub, by
    rcases mem_localCycleVertices_false_iff.mp (mem_subtreeCycle_iff.mp
      (hC_cyc (C.head hC.ne_nil) (List.head_mem hC.ne_nil))) with ⟨h0, hl, _⟩ | ⟨h0, hl, _⟩
    exacts [.inl ⟨h0, hl⟩, .inr ⟨h0, hl⟩]⟩
  have h_edge : ∀ {u w : Fin n}, u ∈ C → w ∈ C → (treeToDigraph t).Adj u w →
      (u, w) ∈ cycleEdges (subtreeCycle s) := fun huC hwC hadj ↦ by
    obtain ⟨q, ⟨hq, hcyc⟩, -⟩ := existsUnique_subtreeCycle_adj hnd hroot hadj
    have hqs : q = s := by_contra fun hne ↦ isLoopless_treeToDigraph hnd _ <|
      (Fin.succ_injective n
        (eq_of_mem_localCycleVertices_two hnd hs_sub (isActiveSubtree_iff.mp hq).1
        (fun h ↦ hne h.symm)
        (mem_subtreeCycle_iff.mp (hC_cyc _ huC)) (mem_subtreeCycle_iff.mp (hC_cyc _ hwC))
        (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc).1)
        (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hcyc).2))) ▸ hadj
    exact hqs ▸ hcyc
  have hrot : C ~r subtreeCycle s := isRotated_of_cycle_subset_cycleEdges
    (nodup_subtreeCycle hnd hroot hs_sub)
    (by rw [← List.length_map (f := Fin.succ), map_succ_subtreeCycle hnd hroot hs_sub]
        exact two_le_length_localCycleVertices_of_active hact) hC.ne_nil hC.nodup
    (List.isChain_iff_getElem.mpr fun i hi ↦ h_edge (List.getElem_mem (by omega))
      (List.getElem_mem (by omega)) (List.isChain_iff_getElem.mp hC.isChain i hi))
    (h_edge (List.getLast_mem hC.ne_nil) (List.head_mem hC.ne_nil) hC.adj_getLast_head)
  refine ⟨s, ⟨hact, hrot⟩, fun s' ⟨hs', hrot'⟩ ↦ ?_⟩
  have h01 : (C[0]'(by omega), C[1]'(by omega)) ∈ cycleEdges C :=
    mem_cycleEdges_iff.mpr ⟨0, by omega, rfl,
      by simp [Nat.mod_eq_of_lt (by omega : 1 < C.length)]⟩
  have hadj := (treeToDigraph_adj_iff_exists_cycleEdges hnd hroot).mpr
    ⟨s, hact, (mem_cycleEdges_of_isRotated hrot).mpr h01⟩
  exact (existsUnique_subtreeCycle_adj hnd hroot hadj).unique
    ⟨hs', (mem_cycleEdges_of_isRotated hrot').mpr h01⟩
    ⟨hact, (mem_cycleEdges_of_isRotated hrot).mpr h01⟩

/-- For `2 ≤ n` and `t ∈ L'_n` with `t.children = c₁ :: cs`, the unique simple directed path
from `0` to `1` in `treeToDigraph t` lies inside `subtreeVerts c₁`. -/
theorem isDirectedPathFromTo_zero_one_subset_firstChild {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTreeWithTwo n t)
    {c₁ : Order.RoseTree (Fin (n + 1))} {cs : List (Order.RoseTree (Fin (n + 1)))}
    (hc : t.children = c₁ :: cs) {P : List (Fin n)}
    (hP : (treeToDigraph t).IsDirectedPathFromTo P 0 1) :
    ∀ w ∈ P, w ∈ subtreeVerts c₁ := by
  obtain ⟨c', cs', hc', h2c'⟩ := (isLabeledPlaneTreeWithTwo_iff.mp ht).2
  rw [hc, List.cons.injEq] at hc'; rcases hc' with ⟨rfl, rfl⟩
  obtain ⟨c'', cs'', hc'', h1⟩ := ht.isLabeledPlaneTree.exists_children_cons
  rw [hc, List.cons.injEq] at hc''; rcases hc'' with ⟨rfl, rfl⟩
  have h0c : (0 : Fin n) ∈ subtreeVerts c₁ := by
    rw [mem_subtreeVerts_iff, show (0 : Fin n).succ = 1 from
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]), ← h1]
    exact PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)
  have h1c : (1 : Fin n) ∈ subtreeVerts c₁ := by
    rwa [mem_subtreeVerts_iff, show (1 : Fin n).succ = (2 : Fin (n + 1)) from Fin.ext
      (by simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n + 1)])]
  exact isDirectedPathFromTo_subset_subtreeVerts ht.isLabeledPlaneTree.nodup_preorder
    (mem_subtrees_of_mem_children (mem_subtrees_self t) (hc ▸ List.mem_cons_self)) hP h0c h1c

/-- For `2 ≤ n` and `t ∈ L'_n`, the unique simple directed path `P` from `0` to `1` in
`treeToDigraph t` meets `subtreeCycle t` only at `0` and shares no arc with
`cycleEdges (subtreeCycle t)`. -/
theorem isDirectedPathFromTo_zero_one_disjoint_rootCycle {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {t : Order.RoseTree (Fin (n + 1))} (ht : IsLabeledPlaneTreeWithTwo n t)
    {P : List (Fin n)} (hP : (treeToDigraph t).IsDirectedPathFromTo P 0 1) :
    (∀ w ∈ P, w ∈ subtreeCycle t → w = 0) ∧
      ∀ a b : Fin n, (a, b) ∈ P.zip P.tail → (a, b) ∉ cycleEdges (subtreeCycle t) := by
  obtain ⟨c₁, cs, hc, h1⟩ := ht.isLabeledPlaneTree.exists_children_cons
  have hmeet : ∀ w ∈ P, w ∈ subtreeCycle t → w = 0 := fun w hwP hwC ↦ by
    have hwc := isDirectedPathFromTo_zero_one_subset_firstChild hn ht hc hP w hwP
    rw [mem_subtreeCycle_iff, mem_localCycleVertices_false_iff] at hwC
    rcases hwC with ⟨_, _, d, hd, hwd⟩ | ⟨h0, _⟩
    · have hdc : d = c₁ := by_contra fun hne ↦ disjoint_preorder_of_mem_children
        ht.isLabeledPlaneTree.nodup_preorder hd (hc ▸ List.mem_cons_self) hne
        (hwd ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)) hwc
      exact Fin.succ_injective n <| by
        rw [hwd, hdc, h1]
        exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])
    · exact absurd ht.isLabeledPlaneTree.label_eq h0
  refine ⟨hmeet, fun a b hab hcyc ↦ ?_⟩
  obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hab
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi; rw [List.getElem_zip] at hEq
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  have hlt_tail : i < P.tail.length := by simpa [List.length_tail] using hi.2
  have hadj : (treeToDigraph t).Adj P[i] (P.tail[i]'hlt_tail) := by
    rw [List.getElem_tail]
    exact List.isChain_iff_getElem.mp hP.isDirectedPath.isChain i (by omega)
  obtain ⟨haC, hbC⟩ := mem_of_mem_cycleEdges hcyc
  exact isLoopless_treeToDigraph ht.isLabeledPlaneTree.nodup_preorder 0
    (by simpa [hmeet _ (List.getElem_mem hi.1) haC,
      hmeet _ (List.mem_of_mem_tail (List.getElem_mem hlt_tail)) hbC] using hadj)

/-- For `2 ≤ n` and `t ∈ L_n`, the digraph `treeToDigraph t` is loopless and has a unique
Eulerian tour (`∈ A_n`). -/
theorem treeToDigraph_mem_A {n : ℕ} (hn : 2 ≤ n) {t : Order.RoseTree (Fin (n + 1))}
    (ht : IsLabeledPlaneTree n t) :
    (treeToDigraph t).IsLoopless ∧ (treeToDigraph t).HasUniqueEulerianTour :=
  (mem_A_iff_BEST (by omega)).mpr
    ⟨isLoopless_treeToDigraph ht.nodup_preorder,
      spanningInArborescenceCount_treeToDigraph_eq_one ht.size_eq ht.nodup_preorder ht.label_eq,
      outDegree_treeToDigraph_eq_one_or_two hn ht⟩

/-- **Forward lemma**: for `2 ≤ n` and every `t ∈ L'_n`, `treeToDigraph t.1` belongs to `A_n`. -/
theorem lemma_straight {n : ℕ} (hn : 2 ≤ n) (t : LabeledPlaneTreeWithTwo n) :
    (treeToDigraph t.1).IsLoopless ∧ (treeToDigraph t.1).HasUniqueEulerianTour :=
  treeToDigraph_mem_A hn t.2.isLabeledPlaneTree

end TreeStraight

end Papers.arxiv_2104_10734

end
