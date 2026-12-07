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

public import Papers.arxiv_2104_10734.TreeStraight

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Inverse Tree Map, Bijection `L'_n ≃ A_n`, and Section 2 Theorem 1 (`arXiv:2104.10734v3`)

Formalizes `g⁻¹`, `lemma:inverse`, `L'_n ≃ A_n`, and the Section 2 proof of Theorem 1 (`th:main`)
from Grisales, Labelle, Posada, and Dimitrov (`arXiv:2104.10734v3`, `main.tex:80-83, 311, 389-451`)
under standard Lean axioms:

1. **Canonical cycle traversal**: `cycleFrom` (unique representative list of a simple cycle at `r`).
2. **Cycle-gateway partition**: `existsUnique_cycleGateway`, `cycleGate`, `cycleBranch`.
3. **Subtree builder and inverse map**: `buildSubtree` (`build-subtree`) and `digraphToTree`.
4. **Correctness & Theorem 1**: `digraphToTree_mem_L'`, `lemma_inverse`,
   `equivLabeledPlaneTreeWithTwoToA : LabeledPlaneTreeWithTwo n ≃ A n`,
   `two_mul_card_A_eq_of_trees`, `card_A_eq_div_two_of_trees`, `card_A_cast_rat_eq_of_trees`,
   and `treeToDigraph_twoVertexChain`.
-/

public section

namespace Papers.arxiv_2104_10734

/-! ### Section 1: Path Helpers and Canonical Cycle Traversal `cycleFrom` -/

section CycleFrom

private lemma isDirectedPathFromTo_zero {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) : P[0]'(hP.1.length_pos) = u := by
  cases P with | nil => exact absurd rfl hP.1.ne_nil | cons _ _ => simpa using hP.2.1

private lemma isDirectedPathFromTo_last {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) :
    P[P.length - 1]'(Nat.sub_lt hP.1.length_pos zero_lt_one) = v :=
  (List.getLast_eq_getElem hP.1.ne_nil).symm.trans
    (Option.some.inj ((List.getLast?_eq_some_getLast hP.1.ne_nil).symm.trans hP.2.2))

private lemma isDirectedPathFromTo_take {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) {k : ℕ} (hk : k < P.length) :
    D.IsDirectedPathFromTo (P.take (k + 1)) u P[k] :=
  ⟨hP.1.take (by omega), by rw [List.head?_take]; simp [hP.2.1], by rw [List.getLast?_eq_getElem?,
    List.length_take_of_le (by omega), Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega),
    List.getElem?_eq_getElem hk]⟩

private lemma isDirectedPathFromTo_drop {V : Type*} {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) {k : ℕ} (hk : k < P.length) :
    D.IsDirectedPathFromTo (P.drop k) P[k] v :=
  ⟨hP.1.drop hk, by rw [List.head?_drop, List.getElem?_eq_getElem hk], by
    rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by simp; omega)),
      List.getLast_drop, ← List.getLast?_eq_some_getLast hP.1.ne_nil, hP.2.2]⟩

private lemma mem_cycleEdges_of_cycleHasArc {V : Type*} {L : List V} {c : Cycle V}
    (hL : (L : Cycle V) = c) {u w : V} : (u, w) ∈ cycleEdges L ↔ CycleHasArc c u w := by
  rw [← hL, cycleHasArc_coe, mem_cycleEdges_iff, Digraph.mem_tourArcs_iff_exists_idx]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr eq_comm eq_comm

private lemma head?_eq_of_rotate_idxOf {V : Type*} [DecidableEq V] {L : List V} {r : V}
    (hr : r ∈ L) : (L.rotate (L.idxOf r)).head? = some r := by
  have hlt := List.idxOf_lt_length_iff.mpr hr
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by simp; omega)),
    List.head_eq_getElem_zero]; simp [List.getElem_rotate, Nat.mod_eq_of_lt hlt]

private lemma idx_eq_of_nodup {α : Type*} {L : List α} (hnd : L.Nodup) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : L[i]'hi = L[j]'hj) : i = j :=
  Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

private lemma eq_of_cycle_coe_eq_of_nodup_of_head? {V : Type*} {L₁ L₂ : List V} {r : V}
    (hnd : L₁.Nodup) (hcoe : (L₁ : Cycle V) = (L₂ : Cycle V)) (h1 : L₁.head? = some r)
    (h2 : L₂.head? = some r) : L₁ = L₂ := by
  obtain ⟨k, -, hrot⟩ := List.isRotated_iff_mod.mp (Cycle.coe_eq_coe.mp hcoe)
  rcases L₁ with _ | ⟨x₁, xs₁⟩ <;> rcases L₂ with _ | ⟨x₂, xs₂⟩ <;> try (simp at h1 h2; done)
  simp only [List.head?_cons, Option.some.injEq] at h1 h2; subst x₁ x₂
  have hk : k % (r :: xs₁).length < (r :: xs₁).length := Nat.mod_lt k (by simp)
  have hget := congrArg (·[0]?) hrot
  rw [List.getElem?_eq_getElem (by simp), List.getElem_rotate, List.getElem?_cons_zero] at hget
  rw [← hrot, ← List.rotate_mod, idx_eq_of_nodup hnd hk (j := 0) (by simp)
    (by simpa [Nat.mod_eq_of_lt hk] using Option.some.inj hget), List.rotate_zero]

/-- For `D : A n`, a simple oriented cycle `c` of `D`, and a vertex `r ∈ c`, there is a unique
representative directed cycle list `L` of `c` starting at `r`. -/
theorem existsUnique_list_of_isSimpleCycle_mem {n : ℕ} (D : A n) (c : Cycle (Fin n))
    (hc : IsSimpleCycle D.1 c) (r : Fin n) (hr : r ∈ c) :
    ∃! L : List (Fin n), (L : Cycle (Fin n)) = c ∧ D.1.IsDirectedCycle L ∧ L.head? = some r := by
  obtain ⟨C, hCcoe, hC⟩ := isSimpleCycle_iff_exists.mp hc
  have hrC : r ∈ C := Cycle.mem_coe_iff.mp (hCcoe ▸ hr)
  exact ⟨C.rotate (C.idxOf r), ⟨(Cycle.coe_eq_coe.mpr ⟨C.idxOf r, rfl⟩).symm.trans hCcoe,
      hC.rotate (C.idxOf r), head?_eq_of_rotate_idxOf hrC⟩, fun L' ⟨hL'coe, hL', hL'hd⟩ ↦
    eq_of_cycle_coe_eq_of_nodup_of_head? hL'.nodup ((hL'coe.trans hCcoe.symm).trans
      (Cycle.coe_eq_coe.mpr ⟨C.idxOf r, rfl⟩)) hL'hd (head?_eq_of_rotate_idxOf hrC)⟩

/-- Canonical representative list of simple cycle `c` starting at vertex `r` (defaulting to `[r]`
when `¬ IsSimpleCycle D.1 c ∨ r ∉ c`). -/
noncomputable def cycleFrom {n : ℕ} (D : A n) (c : Cycle (Fin n)) (r : Fin n) : List (Fin n) := by
  classical exact if h : IsSimpleCycle D.1 c ∧ r ∈ c then
    (existsUnique_list_of_isSimpleCycle_mem D c h.1 r h.2).choose else [r]

/-- Definitional unfolding of `cycleFrom`. -/
theorem cycleFrom_def {n : ℕ} (D : A n) (c : Cycle (Fin n)) (r : Fin n) :
    cycleFrom D c r = (by classical exact if h : IsSimpleCycle D.1 c ∧ r ∈ c then
      (existsUnique_list_of_isSimpleCycle_mem D c h.1 r h.2).choose else [r]) := by rfl

private lemma cycleFrom_spec {n : ℕ} (D : A n) {c : Cycle (Fin n)} (hc : IsSimpleCycle D.1 c)
    {r : Fin n} (hr : r ∈ c) : (cycleFrom D c r : Cycle (Fin n)) = c ∧
      D.1.IsDirectedCycle (cycleFrom D c r) ∧ (cycleFrom D c r).head? = some r := by
  rw [cycleFrom_def]; split_ifs with h
  exacts [(existsUnique_list_of_isSimpleCycle_mem D c h.1 r h.2).choose_spec.1, absurd ⟨hc, hr⟩ h]

/-- `cycleFrom D c r` coerces back to `c` when `c` is a simple cycle containing `r`. -/
@[simp]
theorem cycleFrom_coe {n : ℕ} (D : A n) {c : Cycle (Fin n)} (hc : IsSimpleCycle D.1 c)
    {r : Fin n} (hr : r ∈ c) : (cycleFrom D c r : Cycle (Fin n)) = c := (cycleFrom_spec D hc hr).1

/-- `cycleFrom D c r` is a directed cycle in `D.1` when `c` is a simple cycle containing `r`. -/
theorem cycleFrom_isDirectedCycle {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {r : Fin n} (hr : r ∈ c) :
    D.1.IsDirectedCycle (cycleFrom D c r) := (cycleFrom_spec D hc hr).2.1

/-- Any directed cycle list representing `c` and starting at `r` equals `cycleFrom D c r`. -/
theorem cycleFrom_eq_of_isDirectedCycle {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {r : Fin n} (hr : r ∈ c) {L : List (Fin n)}
    (hcoe : (L : Cycle (Fin n)) = c) (hL : D.1.IsDirectedCycle L) (hhd : L.head? = some r) :
    cycleFrom D c r = L :=
  (existsUnique_list_of_isSimpleCycle_mem D c hc r hr).unique
    (cycleFrom_spec D hc hr) ⟨hcoe, hL, hhd⟩

/-- `cycleFrom D c r` always has `head? = some r`. -/
@[simp]
theorem cycleFrom_head? {n : ℕ} (D : A n) (c : Cycle (Fin n)) (r : Fin n) :
    (cycleFrom D c r).head? = some r := by
  by_cases h : IsSimpleCycle D.1 c ∧ r ∈ c
  exacts [(cycleFrom_spec D h.1 h.2).2.2, by rw [cycleFrom_def]; split_ifs; rfl]

/-- `cycleFrom D c r` is always nonempty. -/
@[simp]
theorem cycleFrom_ne_nil {n : ℕ} (D : A n) (c : Cycle (Fin n)) (r : Fin n) :
    cycleFrom D c r ≠ [] := fun h ↦ by have := cycleFrom_head? D c r; simp [h] at this

/-- `cycleFrom D c r` always has `head = r`. -/
@[simp]
theorem cycleFrom_head {n : ℕ} (D : A n) (c : Cycle (Fin n)) (r : Fin n) :
    (cycleFrom D c r).head (cycleFrom_ne_nil D c r) = r :=
  Option.some.inj ((List.head?_eq_some_head _).symm.trans (cycleFrom_head? D c r))

/-- `cycleFrom D c r` is always duplicate-free. -/
theorem cycleFrom_nodup {n : ℕ} (D : A n) (c : Cycle (Fin n)) (r : Fin n) :
    (cycleFrom D c r).Nodup := by
  by_cases h : IsSimpleCycle D.1 c ∧ r ∈ c
  exacts [(cycleFrom_isDirectedCycle D h.1 h.2).nodup,
    by rw [cycleFrom_def]; split_ifs; exact List.nodup_singleton r]

/-- Membership in `cycleFrom D c r` matches membership in `c`. -/
theorem mem_cycleFrom_iff {n : ℕ} (D : A n) {c : Cycle (Fin n)} (hc : IsSimpleCycle D.1 c)
    {r : Fin n} (hr : r ∈ c) {x : Fin n} : x ∈ cycleFrom D c r ↔ x ∈ c := by
  rw [← Cycle.mem_coe_iff, cycleFrom_coe D hc hr]

/-- Directed edges of `cycleFrom D c r` match `CycleHasArc c`. -/
theorem mem_cycleEdges_cycleFrom_iff {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {r : Fin n} (hr : r ∈ c) {u v : Fin n} :
    (u, v) ∈ cycleEdges (cycleFrom D c r) ↔ CycleHasArc c u v :=
  mem_cycleEdges_of_cycleHasArc (cycleFrom_coe D hc hr)

end CycleFrom

/-! ### Section 2: Cycle-Gateway Partition -/

section CycleGateway

private lemma head_notMem_tail_of_nodup {α : Type*} {L : List α} {z : α}
    (hnd : L.Nodup) (hhd : L.head? = some z) : z ∉ L.tail := by
  cases L with | nil => simp at hhd | cons x xs =>
    exact (Option.some.inj hhd) ▸ (List.nodup_cons.mp hnd).1

private lemma isDirectedPathFromTo_pair {V : Type*} {D : Digraph V} {a b : V} (hne : a ≠ b)
    (hab : D.Adj a b) : D.IsDirectedPathFromTo [a, b] a b :=
  ⟨⟨by simp, by simp [hne], by simp [hab]⟩, rfl, rfl⟩

private lemma cycleFrom_take_isDirectedPathFromTo {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {a b : Fin n} (ha : a ∈ c) (hb : b ∈ c) :
    let L := cycleFrom D c a
    L.idxOf b < L.length ∧ D.1.IsDirectedPathFromTo (L.take (L.idxOf b + 1)) a b := by
  have hm := List.idxOf_lt_length_iff.mpr ((mem_cycleFrom_iff D hc ha).mpr hb)
  have ht := isDirectedPathFromTo_take ⟨(cycleFrom_isDirectedCycle D hc ha).isDirectedPath,
    cycleFrom_head? D c a, List.getLast?_eq_some_getLast (cycleFrom_ne_nil D c a)⟩ hm
  rw [List.getElem_idxOf hm] at ht; exact ⟨hm, ht⟩

private lemma exists_directedPathFromTo_of_isSimpleCycle {n : ℕ} (D : A n)
    {c : Cycle (Fin n)} (hc : IsSimpleCycle D.1 c) {a b : Fin n} (ha : a ∈ c) (hb : b ∈ c) :
    ∃ M : List (Fin n), D.1.IsDirectedPathFromTo M a b ∧ ∀ w ∈ M, w ∈ c :=
  ⟨_, (cycleFrom_take_isDirectedPathFromTo D hc ha hb).2,
    fun _ hw ↦ (mem_cycleFrom_iff D hc ha).mp (List.mem_of_mem_take hw)⟩

private lemma exists_take_min_idx_mem {α : Type*} (P : List α) (S : Set α)
    (hex : ∃ i : ℕ, ∃ _ : i < P.length, P[i] ∈ S) :
    ∃ (i : ℕ) (hi : i < P.length), P[i] ∈ S ∧ ∀ z ∈ P.take (i + 1), z ∈ S → z = P[i] := by classical
  let T := Finset.univ.filter fun i : Fin P.length ↦ P[i.1] ∈ S
  have hT : T.Nonempty := let ⟨i, hi, h⟩ := hex; ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨by simp, h⟩⟩
  refine ⟨(T.min' hT).1, (T.min' hT).2, (Finset.mem_filter.mp (T.min'_mem hT)).2, fun z hz hzs ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  obtain ⟨_, hjP⟩ := lt_min_iff.mp (List.length_take ▸ hj)
  have hge := Fin.le_def.mp (Finset.min'_le T ⟨j, hjP⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [List.getElem_take] using hzs⟩))
  rw [List.getElem_take]; congr 1; dsimp at hge; omega

/-- For `D : A n`, simple cycle `c` of `D.1`, and `w ∉ c`, there exists a unique gateway vertex
`g ∈ c` such that every path `P(w, x)` (`x ∈ c`) hits `c` first at `g`, and every path
`P(x, w)` (`x ∈ c`) leaves `c` last at `g`. -/
theorem existsUnique_cycleGateway {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {w : Fin n} (_hw : w ∉ c) :
    ∃! g : Fin n, g ∈ c ∧
      (∀ x ∈ c, ∀ P : List (Fin n), D.1.IsDirectedPathFromTo P w x →
        ∃ (i : ℕ) (hi : i < P.length), P[i] = g ∧
          ∀ j (hj : j < i), P[j]'(Nat.lt_trans hj hi) ∉ c) ∧
      (∀ x ∈ c, ∀ P : List (Fin n), D.1.IsDirectedPathFromTo P x w →
        ∃ (i : ℕ) (hi : i < P.length), P[i] = g ∧
          ∀ (j : ℕ) (hj : j < P.length), i < j → P[j] ∉ c) := by classical
  obtain ⟨L, hLcoe, hL⟩ := isSimpleCycle_iff_exists.mp hc
  have hmemL : L.head hL.ne_nil ∈ c := hLcoe ▸ Cycle.mem_coe_iff.mpr (List.head_mem _)
  obtain ⟨P₀, hP₀, -⟩ := A.unique_directedPath D w (L.head hL.ne_nil)
  obtain ⟨i₀, hi₀, hg₀', hQc'⟩ := exists_take_min_idx_mem P₀ { z | z ∈ c }
    ⟨_, Nat.sub_lt hP₀.1.length_pos zero_lt_one, by rwa [isDirectedPathFromTo_last hP₀]⟩
  obtain ⟨g₀, hg₀, Q, hQ, hQc⟩ : ∃ g₀ ∈ c, ∃ Q,
      D.1.IsDirectedPathFromTo Q w g₀ ∧ (∀ z ∈ Q, z ∈ c → z = g₀) :=
    ⟨_, hg₀', _, isDirectedPathFromTo_take hP₀ hi₀, hQc'⟩
  obtain ⟨R₀, hR₀, -⟩ := A.unique_directedPath D (L.head hL.ne_nil) w
  let T := Finset.univ.filter fun i : Fin R₀.length ↦ R₀[i.1] ∈ c
  have hT : T.Nonempty := ⟨⟨0, hR₀.1.length_pos⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rwa [isDirectedPathFromTo_zero hR₀]⟩⟩
  let j₀ := (T.max' hT).1
  obtain ⟨h, hh, R, hR, hRc⟩ : ∃ h ∈ c, ∃ R,
      D.1.IsDirectedPathFromTo R h w ∧ (∀ z ∈ R, z ∈ c → z = h) :=
    ⟨R₀[j₀]'(T.max' hT).2, (Finset.mem_filter.mp (T.max'_mem hT)).2, R₀.drop j₀,
      isDirectedPathFromTo_drop hR₀ (T.max' hT).2, fun z hzR hzc ↦ by
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hzR
        have hm0 : m = 0 := by_contra fun _ ↦ absurd (Fin.le_def.mp (T.le_max' ⟨j₀ + m, by
          simp only [List.length_drop] at hm; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [List.getElem_drop] using hzc⟩))) (by dsimp [j₀]; omega)
        simp [hm0]⟩
  have hhg : h = g₀ := by_contra fun hne ↦ by
    obtain ⟨k, hk, hzk, hR₂only⟩ := exists_take_min_idx_mem R { z | z ∈ Q }
      ⟨R.length - 1, Nat.sub_lt hR.1.length_pos zero_lt_one, by
        rw [isDirectedPathFromTo_last hR, ← isDirectedPathFromTo_zero hQ]; exact List.getElem_mem _⟩
    have hR₂ := isDirectedPathFromTo_take hR hk
    have hQ₂ := isDirectedPathFromTo_drop hQ (List.idxOf_lt_length_iff.mpr hzk)
    rw [List.getElem_idxOf] at hQ₂
    obtain ⟨M, hM, hMc⟩ := exists_directedPathFromTo_of_isSimpleCycle D hc hh hg₀
    have hzM : R[k]'hk ∈ M := ((A.unique_directedPath D h g₀).unique hM (hR₂.append_tail hQ₂
      fun y hyR hyQ ↦ head_notMem_tail_of_nodup hQ₂.1.nodup hQ₂.2.1 (hR₂only y hyR
        (List.mem_of_mem_drop (List.mem_of_mem_tail hyQ)) ▸ hyQ))) ▸ List.mem_append_left _
      (by rw [← isDirectedPathFromTo_last hR₂]; exact List.getElem_mem _)
    exact hne ((hRc _ (List.getElem_mem hk) (hMc _ hzM)).symm.trans (hQc _ hzk (hMc _ hzM)))
  rw [hhg] at hR hRc
  refine ⟨g₀, ⟨hg₀, fun x hx P hP ↦ ?_, fun x hx P hP ↦ ?_⟩, fun g' ⟨hg', hfwd, _⟩ ↦ ?_⟩
  · obtain ⟨M, hM, hMc⟩ := exists_directedPathFromTo_of_isSimpleCycle D hc hg₀ hx
    have hiQ := Nat.sub_lt hQ.1.length_pos zero_lt_one
    obtain rfl := (A.unique_directedPath D w x).unique hP (hQ.append_tail hM fun y hyQ hyM ↦
      head_notMem_tail_of_nodup hM.1.nodup hM.2.1
        (hQc y hyQ (hMc y (List.mem_of_mem_tail hyM)) ▸ hyM))
    refine ⟨Q.length - 1, by rw [List.length_append]; omega,
      by rw [List.getElem_append_left hiQ]; exact isDirectedPathFromTo_last hQ, fun j hj hjc ↦ ?_⟩
    rw [List.getElem_append_left (by omega)] at hjc
    exact absurd (idx_eq_of_nodup hQ.1.nodup (by omega) hiQ
      ((hQc _ (List.getElem_mem (by omega)) hjc).trans (isDirectedPathFromTo_last hQ).symm))
      (by omega)
  · obtain ⟨M, hM, hMc⟩ := exists_directedPathFromTo_of_isSimpleCycle D hc hx hg₀
    have hiM := Nat.sub_lt hM.1.length_pos zero_lt_one
    obtain rfl := (A.unique_directedPath D x w).unique hP (hM.append_tail hR fun y hyM hyR ↦
      head_notMem_tail_of_nodup hR.1.nodup hR.2.1
        (hRc y (List.mem_of_mem_tail hyR) (hMc y hyM) ▸ hyR))
    refine ⟨M.length - 1, by rw [List.length_append]; omega,
      by rw [List.getElem_append_left hiM]; exact isDirectedPathFromTo_last hM,
      fun j hj hij hjc ↦ ?_⟩
    rw [List.getElem_append_right (by omega)] at hjc
    exact head_notMem_tail_of_nodup hR.1.nodup hR.2.1
      ((hRc _ (List.mem_of_mem_tail (List.getElem_mem _)) hjc) ▸ List.getElem_mem _)
  · obtain ⟨i, hi, hQeq, _⟩ := hfwd g₀ hg₀ Q hQ; exact hQc g' (hQeq ▸ List.getElem_mem hi) hg'

/-- Canonical gateway vertex `cycleGate D c w ∈ c` for `w ∉ c` (defaulting to `w` when invalid). -/
noncomputable def cycleGate {n : ℕ} (D : A n) (c : Cycle (Fin n)) (w : Fin n) : Fin n := by
  classical
  exact if h : IsSimpleCycle D.1 c ∧ w ∉ c then (existsUnique_cycleGateway D h.1 h.2).choose else w

/-- Definitional unfolding of `cycleGate`. -/
theorem cycleGate_def {n : ℕ} (D : A n) (c : Cycle (Fin n)) (w : Fin n) :
    cycleGate D c w = (by classical exact if h : IsSimpleCycle D.1 c ∧ w ∉ c then
      (existsUnique_cycleGateway D h.1 h.2).choose else w) := by rfl

private lemma cycleGate_spec {n : ℕ} (D : A n) {c : Cycle (Fin n)} (hc : IsSimpleCycle D.1 c)
    {w : Fin n} (hw : w ∉ c) :
    let g := cycleGate D c w
    g ∈ c ∧ (∀ x ∈ c, ∀ P : List (Fin n), D.1.IsDirectedPathFromTo P w x →
        ∃ (i : ℕ) (hi : i < P.length), P[i] = g ∧
          ∀ j (hj : j < i), P[j]'(Nat.lt_trans hj hi) ∉ c) ∧
      (∀ x ∈ c, ∀ P : List (Fin n), D.1.IsDirectedPathFromTo P x w →
        ∃ (i : ℕ) (hi : i < P.length), P[i] = g ∧
          ∀ (j : ℕ) (hj : j < P.length), i < j → P[j] ∉ c) := by
  dsimp only; rw [cycleGate_def]; split_ifs with h
  exacts [(existsUnique_cycleGateway D h.1 h.2).choose_spec.1, absurd ⟨hc, hw⟩ h]

/-- `cycleGate D c w ∈ c` whenever `IsSimpleCycle D.1 c` and `w ∉ c`. -/
theorem cycleGate_mem {n : ℕ} (D : A n) {c : Cycle (Fin n)} (hc : IsSimpleCycle D.1 c)
    {w : Fin n} (hw : w ∉ c) : cycleGate D c w ∈ c := (cycleGate_spec D hc hw).1

private lemma path_to_cycleGate_only_at_gate {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {w : Fin n} (hw : w ∉ c) {P : List (Fin n)}
    (hP : D.1.IsDirectedPathFromTo P w (cycleGate D c w)) :
    ∀ z ∈ P, z ∈ c → z = cycleGate D c w := fun z hz hzc ↦ by_contra fun hne ↦ by
  obtain ⟨i, hi, hgi, hmin⟩ := (cycleGate_spec D hc hw).2.1 _ (cycleGate_mem D hc hw) P hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have hi' := idx_eq_of_nodup hP.1.nodup hi (Nat.sub_lt hP.1.length_pos zero_lt_one)
    (hgi.trans (isDirectedPathFromTo_last hP).symm)
  exact hmin j (lt_of_le_of_ne (by omega) fun h ↦ hne (by subst h; exact hgi)) hzc

private lemma path_from_cycleGate_only_at_gate {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {w : Fin n} (hw : w ∉ c) {P : List (Fin n)}
    (hP : D.1.IsDirectedPathFromTo P (cycleGate D c w) w) :
    ∀ z ∈ P, z ∈ c → z = cycleGate D c w := fun z hz hzc ↦ by_contra fun hne ↦ by
  obtain ⟨i, hi, hgi, hmax⟩ := (cycleGate_spec D hc hw).2.2 _ (cycleGate_mem D hc hw) P hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have hi' := idx_eq_of_nodup hP.1.nodup hi hP.1.length_pos
    (hgi.trans (isDirectedPathFromTo_zero hP).symm)
  exact hmax j hj (hi' ▸ Nat.pos_of_ne_zero fun h ↦ hne (by subst h; exact hi'.symm ▸ hgi)) hzc

private lemma cycleGate_eq_of_path_to {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {w g : Fin n} (hw : w ∉ c) (hg : g ∈ c) {P : List (Fin n)}
    (hP : D.1.IsDirectedPathFromTo P w g) (honly : ∀ z ∈ P, z ∈ c → z = g) :
    cycleGate D c w = g :=
  let ⟨_, hi, hgi, _⟩ := (cycleGate_spec D hc hw).2.1 g hg P hP
  honly _ (hgi ▸ List.getElem_mem hi) (cycleGate_mem D hc hw)

/-- The branch of simple cycle `c` attached at vertex `v`, consisting of `v` together with all
vertices outside `c` whose gateway to `c` is `v`. -/
noncomputable def cycleBranch {n : ℕ} (D : A n) (c : Cycle (Fin n)) (v : Fin n) : Set (Fin n) :=
  { w : Fin n | w = v ∨ (w ∉ c ∧ cycleGate D c w = v) }

/-- Definitional unfolding of `cycleBranch`. -/
theorem cycleBranch_def {n : ℕ} (D : A n) (c : Cycle (Fin n)) (v : Fin n) :
    cycleBranch D c v = { w : Fin n | w = v ∨ (w ∉ c ∧ cycleGate D c w = v) } := by rfl

/-- Characterization of membership in `cycleBranch D c v`. -/
@[simp, grind =]
theorem mem_cycleBranch_iff {n : ℕ} (D : A n) (c : Cycle (Fin n)) (v w : Fin n) :
    w ∈ cycleBranch D c v ↔ w = v ∨ (w ∉ c ∧ cycleGate D c w = v) := by rfl

/-- Every vertex `v` belongs to its own `cycleBranch D c v`. -/
theorem mem_cycleBranch_self {n : ℕ} (D : A n) (c : Cycle (Fin n)) (v : Fin n) :
    v ∈ cycleBranch D c v := .inl rfl

/-- `cycleBranch D c v` meets `c` solely at `v`. -/
theorem mem_cycleBranch_inter_cycle_iff {n : ℕ} (D : A n) {c : Cycle (Fin n)} {v w : Fin n}
    (hw : w ∈ c) : w ∈ cycleBranch D c v ↔ w = v :=
  ⟨fun h ↦ h.elim id fun h' ↦ absurd hw h'.1, .inl⟩

/-- The family `{ cycleBranch D c v | v ∈ c }` partitions `Fin n`. -/
theorem existsUnique_mem_cycleBranch {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) (w : Fin n) :
    ∃! v : Fin n, v ∈ c ∧ w ∈ cycleBranch D c v :=
  if hw : w ∈ c then
    ⟨w, ⟨hw, .inl rfl⟩, fun _ ⟨_, hv⟩ ↦ ((mem_cycleBranch_inter_cycle_iff D hw).mp hv).symm⟩
  else ⟨cycleGate D c w, ⟨cycleGate_mem D hc hw, .inr ⟨hw, rfl⟩⟩, fun _ ⟨hv, hm⟩ ↦
    hm.elim (fun h ↦ absurd (h ▸ hv) hw) (·.2.symm)⟩

/-- Distinct vertices on `c` have pairwise disjoint branches. -/
theorem pairwise_disjoint_cycleBranch {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {v₁ v₂ : Fin n} (hv₁ : v₁ ∈ c) (hv₂ : v₂ ∈ c) (hne : v₁ ≠ v₂) :
    Disjoint (cycleBranch D c v₁) (cycleBranch D c v₂) := Set.disjoint_left.mpr fun w h₁ h₂ ↦
  hne ((existsUnique_mem_cycleBranch D hc w).unique ⟨hv₁, h₁⟩ ⟨hv₂, h₂⟩)

/-- A simple cycle in `D : A n` has no chords: any arc of `D.1` with both endpoints in `c` is an
arc of `c`. -/
theorem cycleHasArc_of_adj_mem_cycle {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {u w : Fin n} (hu : u ∈ c) (hw : w ∈ c) (hadj : D.1.Adj u w) :
    CycleHasArc c u w := by
  obtain ⟨hm_lt, hM⟩ := cycleFrom_take_isDirectedPathFromTo D hc hu hw
  have hlenM := congrArg List.length ((A.unique_directedPath D u w).unique hM
    (isDirectedPathFromTo_pair (D.isLoopless.ne_of_adj hadj) hadj))
  rw [List.length_take_of_le (by omega)] at hlenM
  have hm1 : (cycleFrom D c u).idxOf w = 1 := by simp at hlenM; omega
  refine (mem_cycleEdges_cycleFrom_iff D hc hu).mp (mem_cycleEdges_iff.mpr
    ⟨0, (cycleFrom_isDirectedCycle D hc hu).isDirectedPath.length_pos,
      by rw [← List.head_eq_getElem_zero (cycleFrom_ne_nil D c u), cycleFrom_head],
      by simpa [Nat.mod_eq_of_lt (by omega : 1 < (cycleFrom D c u).length), hm1] using
        (List.getElem_idxOf hm_lt).symm⟩)

/-- Arcs of `D.1` outside `c` never cross between distinct branches of `c`. -/
theorem mem_cycleBranch_iff_of_adj {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {u w : Fin n} (hadj : D.1.Adj u w) (hnarc : ¬ CycleHasArc c u w)
    {v : Fin n} (hv : v ∈ c) : u ∈ cycleBranch D c v ↔ w ∈ cycleBranch D c v := by
  have hpair := isDirectedPathFromTo_pair (D.isLoopless.ne_of_adj hadj) hadj
  have hsame : ∃ v₀ ∈ c, u ∈ cycleBranch D c v₀ ∧ w ∈ cycleBranch D c v₀ := by
    by_cases hu : u ∈ c <;> by_cases hw : w ∈ c
    · exact absurd (cycleHasArc_of_adj_mem_cycle D hc hu hw hadj) hnarc
    · obtain ⟨_, hi, hgi, _⟩ := (cycleGate_spec D hc hw).2.2 u hu [u, w] hpair
      exact ⟨u, hu, .inl rfl, .inr ⟨hw, (List.mem_cons.mp (hgi ▸ List.getElem_mem hi)).elim id
        fun h ↦ absurd (cycleGate_mem D hc hw) (List.mem_singleton.mp h ▸ hw)⟩⟩
    · exact ⟨w, hw, .inr ⟨hu, cycleGate_eq_of_path_to D hc hu hw hpair fun _ hz hzc ↦
        (List.mem_cons.mp hz).elim (fun h ↦ absurd hzc (h ▸ hu)) List.mem_singleton.mp⟩, .inl rfl⟩
    · obtain ⟨P, hP, -⟩ := A.unique_directedPath D w (cycleGate D c w)
      have hPonly := path_to_cycleGate_only_at_gate D hc hw hP
      refine ⟨cycleGate D c w, cycleGate_mem D hc hw, .inr ⟨hu, ?_⟩, .inr ⟨hw, rfl⟩⟩
      by_cases huP : u ∈ P
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem huP
        exact cycleGate_eq_of_path_to D hc hu (cycleGate_mem D hc hw)
          (isDirectedPathFromTo_drop hP hk) fun z hz ↦ hPonly z (List.mem_of_mem_drop hz)
      · exact cycleGate_eq_of_path_to D hc hu (cycleGate_mem D hc hw) ⟨⟨by simp,
          List.nodup_cons.mpr ⟨huP, hP.1.nodup⟩, List.isChain_cons.mpr
            ⟨fun y hy ↦ (Option.mem_some_iff.mp (hP.2.1 ▸ hy)) ▸ hadj, hP.1.isChain⟩⟩, rfl,
          (List.getLast?_cons_of_ne_nil hP.1.ne_nil).trans hP.2.2⟩
          fun z hz hzc ↦ (List.mem_cons.mp hz).elim (fun h ↦ absurd (h ▸ hzc) hu) (hPonly z · hzc)
  obtain ⟨v₀, hv₀, huv₀, hwv₀⟩ := hsame
  exact ⟨fun hu ↦ ((existsUnique_mem_cycleBranch D hc u).unique ⟨hv, hu⟩ ⟨hv₀, huv₀⟩) ▸ hwv₀,
    fun hw ↦ ((existsUnique_mem_cycleBranch D hc w).unique ⟨hv, hw⟩ ⟨hv₀, hwv₀⟩) ▸ huv₀⟩

/-- Any simple cycle `c' ≠ c` sharing `v ∈ c` lies entirely inside `cycleBranch D c v`. -/
theorem subset_cycleBranch_of_isSimpleCycle_ne {n : ℕ} (D : A n) {c c' : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) (hc' : IsSimpleCycle D.1 c') (hne : c' ≠ c) {v : Fin n}
    (hv : v ∈ c) (hv' : v ∈ c') : ∀ w ∈ c', w ∈ cycleBranch D c v := fun w hw' ↦ by
  suffices h : ∀ i (hi : i < (cycleFrom D c' v).length), (cycleFrom D c' v)[i] ∈ cycleBranch D c v
    from let ⟨i, hi, heq⟩ := List.getElem_of_mem ((mem_cycleFrom_iff D hc' hv').mpr hw')
    heq ▸ h i hi
  have hL := cycleFrom_isDirectedCycle D hc' hv'
  intro i; induction i with
  | zero => intro hi; rw [← List.head_eq_getElem_zero hL.ne_nil, cycleFrom_head]; exact .inl rfl
  | succ k ih =>
    intro hi; have hk : k < (cycleFrom D c' v).length := by omega
    exact (mem_cycleBranch_iff_of_adj D hc (List.isChain_iff_getElem.mp hL.isChain k hi)
      (fun h ↦ hne <| corr_lem1 D.2 hc' hc ((mem_cycleEdges_cycleFrom_iff D hc' hv').mp
        (mem_cycleEdges_iff.mpr ⟨k, hk, rfl, by simp [Nat.mod_eq_of_lt hi]⟩)) h) hv).mp (ih hk)

/-- For a secondary cycle `c' ≠ c` meeting `c` at `v`, any `w ∈ c'` with `w ≠ v` has its branch
strictly contained in `cycleBranch D c v`. -/
theorem cycleBranch_ssubset_of_isSimpleCycle_ne {n : ℕ} (D : A n) {c c' : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) (hc' : IsSimpleCycle D.1 c') (hne : c' ≠ c) {v : Fin n}
    (hv : v ∈ c) (hv' : v ∈ c') {w : Fin n} (hw' : w ∈ c') (hwv : w ≠ v) :
    cycleBranch D c' w ⊂ cycleBranch D c v := by
  have hsub_w := subset_cycleBranch_of_isSimpleCycle_ne D hc hc' hne hv hv' w hw'
  have hwc : w ∉ c := fun hwc ↦ hwv ((mem_cycleBranch_inter_cycle_iff D hwc).mp hsub_w)
  refine ⟨fun x hx ↦ ?_, fun hsub ↦
    hwv ((mem_cycleBranch_inter_cycle_iff D hv').mp (hsub (mem_cycleBranch_self D c v))).symm⟩
  rcases hx with rfl | ⟨hxc', hgx⟩; · exact hsub_w
  obtain ⟨P, hP, -⟩ := A.unique_directedPath D x w
  have hPc' := hgx ▸ path_to_cycleGate_only_at_gate D hc' hxc' (hgx ▸ hP)
  have hPc : ∀ z ∈ P, z ∉ c := fun z hz hzc ↦ by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨j, hj, hv_j, _⟩ :=
      (cycleGate_spec D hc hwc).2.2 _ hzc (P.drop k) (isDirectedPathFromTo_drop hP hk)
    exact hwv (hPc' v ((hv_j.trans (hsub_w.elim (fun h ↦ absurd h hwv) And.right)) ▸
      List.mem_of_mem_drop (List.getElem_mem hj)) hv').symm
  have hx_mem : ∀ m i (hi : i < P.length), i + m = P.length - 1 → P[i]'hi ∈ cycleBranch D c v := by
    intro m; induction m with
    | zero => intro i hi hm; obtain rfl : i = P.length - 1 := by omega
              exact (isDirectedPathFromTo_last hP).symm ▸ hsub_w
    | succ m ih =>
      intro i hi _; exact (mem_cycleBranch_iff_of_adj D hc (List.isChain_iff_getElem.mp hP.1.isChain
        i (by omega)) (fun harc ↦ hPc _ (List.getElem_mem hi) harc.mem_left) hv).mpr
        (ih (i + 1) (by omega) (by omega))
  simpa [isDirectedPathFromTo_zero hP] using hx_mem (P.length - 1) 0 hP.1.length_pos (by omega)

/-- Strictly smaller `Fintype.card` of `cycleBranch D c' w` compared to `cycleBranch D c v`. -/
theorem card_cycleBranch_lt_of_isSimpleCycle_ne {n : ℕ} (D : A n) {c c' : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) (hc' : IsSimpleCycle D.1 c') (hne : c' ≠ c) {v : Fin n}
    (hv : v ∈ c) (hv' : v ∈ c') {w : Fin n} (hw' : w ∈ c') (hwv : w ≠ v)
    [Fintype { x : Fin n // x ∈ cycleBranch D c' w }]
    [Fintype { x : Fin n // x ∈ cycleBranch D c v }] :
    Fintype.card { x : Fin n // x ∈ cycleBranch D c' w } <
      Fintype.card { x : Fin n // x ∈ cycleBranch D c v } := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact Set.ncard_lt_ncard (cycleBranch_ssubset_of_isSimpleCycle_ne D hc hc' hne hv hv' hw' hwv)
    (Set.toFinite _)

end CycleGateway

/-! ### Section 3: `simpleCycles`, `secondCycle`, `buildSubtree`, and `digraphToTree` -/

section BuildSubtree

/-- Finite set of all simple oriented cycles of `D : A n`. -/
noncomputable def simpleCycles {n : ℕ} (D : A n) : Finset (Cycle (Fin n)) := by
  classical exact Finset.univ.image fun p : { p : Fin n × Fin n // D.1.Adj p.1 p.2 } ↦
    (existsUnique_isSimpleCycle_of_cycleHasArc D.2 p.2).choose

/-- Definitional unfolding of `simpleCycles`. -/
theorem simpleCycles_def {n : ℕ} (D : A n) :
    simpleCycles D = (by classical exact Finset.univ.image fun
      p : { p : Fin n × Fin n // D.1.Adj p.1 p.2 } ↦
        (existsUnique_isSimpleCycle_of_cycleHasArc D.2 p.2).choose) := by rfl

/-- `simpleCycles D` contains precisely the simple oriented cycles of `D.1`. -/
@[simp]
theorem mem_simpleCycles_iff {n : ℕ} (D : A n) {c : Cycle (Fin n)} :
    c ∈ simpleCycles D ↔ IsSimpleCycle D.1 c := by classical
  rw [simpleCycles_def, Finset.mem_image]
  refine ⟨fun ⟨p, _, hp⟩ ↦ hp ▸ (existsUnique_isSimpleCycle_of_cycleHasArc D.2 p.2).choose_spec.1.1,
    fun hc ↦ ?_⟩
  obtain ⟨L, hLcoe, hL⟩ := isSimpleCycle_iff_exists.mp hc
  obtain ⟨w, huw⟩ := hc.exists_cycleHasArc_of_mem
    (hLcoe ▸ Cycle.mem_coe_iff.mpr (List.head_mem hL.ne_nil))
  have hu := existsUnique_isSimpleCycle_of_cycleHasArc D.2 (huw.adj hc)
  exact ⟨⟨(_, w), huw.adj hc⟩, Finset.mem_univ _, hu.unique hu.choose_spec.1 ⟨hc, huw⟩⟩

/-- Finite set of simple oriented cycles of `D : A n` passing through vertex `v`. -/
noncomputable def cyclesThrough {n : ℕ} (D : A n) (v : Fin n) : Finset (Cycle (Fin n)) := by
  classical exact (simpleCycles D).filter fun c ↦ v ∈ c

/-- Definitional unfolding of `cyclesThrough`. -/
theorem cyclesThrough_def {n : ℕ} (D : A n) (v : Fin n) :
    cyclesThrough D v = (by classical exact (simpleCycles D).filter fun c ↦ v ∈ c) := by rfl

/-- `c ∈ cyclesThrough D v` iff `c` is a simple cycle of `D.1` containing `v`. -/
@[simp]
theorem mem_cyclesThrough_iff {n : ℕ} (D : A n) (v : Fin n) {c : Cycle (Fin n)} :
    c ∈ cyclesThrough D v ↔ IsSimpleCycle D.1 c ∧ v ∈ c := by classical
  rw [cyclesThrough_def, Finset.mem_filter, mem_simpleCycles_iff]

/-- The number of simple cycles through `v` equals `D.1.outDegree v`. -/
theorem card_cyclesThrough_eq_outDegree {n : ℕ} (D : A n) (v : Fin n) :
    (cyclesThrough D v).card = D.1.outDegree v := by
  rw [outDegree_eq_card_cycles D.2 v, Nat.card_congr (⟨fun c ↦ ⟨c.1,
    (mem_cyclesThrough_iff D v).mpr c.2⟩, fun c ↦ ⟨c.1, (mem_cyclesThrough_iff D v).mp c.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ ↥(cyclesThrough D v)), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Every vertex `v` of `D : A n` lies in `1` or `2` simple oriented cycles. -/
theorem card_cyclesThrough_eq_one_or_two {n : ℕ} (D : A n) (v : Fin n) :
    (cyclesThrough D v).card = 1 ∨ (cyclesThrough D v).card = 2 := by
  rw [card_cyclesThrough_eq_outDegree, outDegree_eq_card_cycles D.2 v]
  exact ((lemma_1 (Fin.pos v)).mp D.2).2.2 v

private lemma eq_of_mem_cyclesThrough_of_card_eq_one {n : ℕ} (D : A n) {v : Fin n}
    (hcard : (cyclesThrough D v).card = 1) {c c' : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) (hv : v ∈ c) (hc' : IsSimpleCycle D.1 c') (hv' : v ∈ c') :
    c' = c := by
  let ⟨_, ha⟩ := Finset.card_eq_one.mp hcard
  exact (Finset.mem_singleton.mp (ha ▸ (mem_cyclesThrough_iff D v).mpr ⟨hc', hv'⟩)).trans
    (Finset.mem_singleton.mp (ha ▸ (mem_cyclesThrough_iff D v).mpr ⟨hc, hv⟩)).symm

private lemma eq_or_eq_of_mem_cyclesThrough {n : ℕ} (D : A n) {v : Fin n} {c₁ c₂ c' : Cycle (Fin n)}
    (hc₁ : IsSimpleCycle D.1 c₁) (hv₁ : v ∈ c₁) (hc₂ : IsSimpleCycle D.1 c₂) (hv₂ : v ∈ c₂)
    (hne : c₁ ≠ c₂) (hc' : IsSimpleCycle D.1 c') (hv' : v ∈ c') : c' = c₁ ∨ c' = c₂ := by
  have hsub : {c₁, c₂} ⊆ cyclesThrough D v := Finset.insert_subset_iff.mpr
    ⟨(mem_cyclesThrough_iff D v).mpr ⟨hc₁, hv₁⟩,
      Finset.singleton_subset_iff.mpr ((mem_cyclesThrough_iff D v).mpr ⟨hc₂, hv₂⟩)⟩
  have hle := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
  have heq := Finset.eq_of_subset_of_card_le hsub <| by
    rw [(card_cyclesThrough_eq_one_or_two D v).resolve_left (by omega), Finset.card_pair hne]
  simpa using (heq ▸ (mem_cyclesThrough_iff D v).mpr ⟨hc', hv'⟩ : c' ∈ ({c₁, c₂} : Finset _))

/-- Returns the unique simple cycle `c' ≠ c` of `D.1` passing through `v`, or `none` if no such
cycle exists. -/
noncomputable def secondCycle {n : ℕ} (D : A n) (c : Cycle (Fin n)) (v : Fin n) :
    Option (Cycle (Fin n)) := by
  classical exact if h : ∃ c' : Cycle (Fin n), IsSimpleCycle D.1 c' ∧ v ∈ c' ∧ c' ≠ c then
    Option.some (Exists.choose h) else none

/-- Definitional unfolding of `secondCycle`. -/
theorem secondCycle_def {n : ℕ} (D : A n) (c : Cycle (Fin n)) (v : Fin n) :
    secondCycle D c v = (by
      classical exact if h : ∃ c' : Cycle (Fin n), IsSimpleCycle D.1 c' ∧ v ∈ c' ∧ c' ≠ c then
        Option.some (Exists.choose h) else none) := by rfl

/-- When `c` is a simple cycle containing `v`, `secondCycle D c v = some c'` iff `c'` is a
simple cycle of `D.1` distinct from `c` containing `v`. -/
theorem secondCycle_eq_some_iff {n : ℕ} (D : A n) {c c' : Cycle (Fin n)} {v : Fin n}
    (hc : IsSimpleCycle D.1 c) (hv : v ∈ c) :
    secondCycle D c v = some c' ↔ IsSimpleCycle D.1 c' ∧ v ∈ c' ∧ c' ≠ c := by
  rw [secondCycle_def]; split_ifs with h
  · rw [Option.some.injEq]; exact ⟨(· ▸ h.choose_spec), fun ⟨hc', hv', hne⟩ ↦
      ((eq_or_eq_of_mem_cyclesThrough D hc hv h.choose_spec.1 h.choose_spec.2.1
        h.choose_spec.2.2.symm hc' hv').resolve_left (absurd · hne)).symm⟩
  · exact ⟨by simp, fun hc' ↦ absurd ⟨c', hc'⟩ h⟩

/-- `secondCycle D c v = none` iff no simple cycle of `D.1` distinct from `c` contains `v`. -/
theorem secondCycle_eq_none_iff {n : ℕ} (D : A n) (c : Cycle (Fin n)) (v : Fin n) :
    secondCycle D c v = none ↔ ∀ c' : Cycle (Fin n), IsSimpleCycle D.1 c' → v ∈ c' → c' = c := by
  rw [secondCycle_def]; split_ifs with h
  · exact ⟨by simp, fun hall ↦ absurd (hall _ h.choose_spec.1 h.choose_spec.2.1) h.choose_spec.2.2⟩
  · exact ⟨fun _ c' hc' hv' ↦ by_contra fun hne ↦ h ⟨c', hc', hv', hne⟩, fun _ ↦ rfl⟩

private lemma firstArc_cycle_of_ne {n : ℕ} (D : A n) {v w : Fin n} (hvw : v ≠ w) :
    let P := (A.unique_directedPath D v w).choose
    ∃ h2 : 2 ≤ P.length, ∃ c' : Cycle (Fin n), D.1.IsDirectedPathFromTo P v w ∧
      IsSimpleCycle D.1 c' ∧ CycleHasArc c' v (P[1]'(by omega)) := by
  have hP := (A.unique_directedPath D v w).choose_spec.1
  have h2 : 2 ≤ (A.unique_directedPath D v w).choose.length := by_contra fun h ↦ hvw <|
    (isDirectedPathFromTo_zero hP).symm.trans <| by
      have := isDirectedPathFromTo_last hP
      simp only [show (A.unique_directedPath D v w).choose.length = 1 by
        have := hP.1.length_pos; omega, Nat.sub_self] at this; exact this
  obtain ⟨c', ⟨hc', harc⟩, -⟩ := existsUnique_isSimpleCycle_of_cycleHasArc D.2
    (isDirectedPathFromTo_zero hP ▸ List.isChain_iff_getElem.mp hP.1.isChain 0 (by omega))
  exact ⟨h2, c', hP, hc', harc⟩

private lemma ne_cycle_of_mem_cycleBranch {n : ℕ} (D : A n) {c c' : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {v w : Fin n} (hw : w ∈ cycleBranch D c v) (hwv : w ≠ v)
    (hP : D.1.IsDirectedPathFromTo (A.unique_directedPath D v w).choose v w)
    (h2 : 2 ≤ (A.unique_directedPath D v w).choose.length)
    (h1 : (A.unique_directedPath D v w).choose[1]'(by omega) ∈ c') : c' ≠ c := by
  rintro rfl; rcases hw with rfl | ⟨hwc, hgw⟩; · exact hwv rfl
  have hadj := isDirectedPathFromTo_zero hP ▸ List.isChain_iff_getElem.mp hP.1.isChain 0 (by omega)
  exact D.isLoopless.ne_of_adj hadj ((path_from_cycleGate_only_at_gate D hc hwc
    (by rwa [hgw]) _ (List.getElem_mem (by omega)) h1).trans hgw).symm

/-- If `v ∈ c` lies in no other simple cycle of `D.1`, then `cycleBranch D c v = {v}`. -/
theorem cycleBranch_eq_singleton_of_unique_cycle {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {v : Fin n} (_hv : v ∈ c)
    (huniq : ∀ c' : Cycle (Fin n), IsSimpleCycle D.1 c' → v ∈ c' → c' = c) :
    cycleBranch D c v = {v} := by
  ext w; refine ⟨fun hw ↦ by_contra fun hwv ↦ ?_, (· ▸ mem_cycleBranch_self D c v)⟩
  obtain ⟨h2, c₁, hP, hc₁, harc₁⟩ := firstArc_cycle_of_ne D fun h ↦ hwv h.symm
  exact ne_cycle_of_mem_cycleBranch D hc hw hwv hP h2 harc₁.mem_right (huniq c₁ hc₁ harc₁.mem_left)

/-- Two distinct simple cycles `c₁ ≠ c₂` sharing `v` have branches intersecting solely at `v`. -/
theorem disjoint_cycleBranch_of_two_cycles {n : ℕ} (D : A n) {c₁ c₂ : Cycle (Fin n)}
    (hc₁ : IsSimpleCycle D.1 c₁) (hc₂ : IsSimpleCycle D.1 c₂) (hne : c₁ ≠ c₂) {v : Fin n}
    (hv₁ : v ∈ c₁) (hv₂ : v ∈ c₂) :
    cycleBranch D c₁ v ∩ cycleBranch D c₂ v = {v} := by
  ext w; refine ⟨fun ⟨hw₁, hw₂⟩ ↦ by_contra fun hwv ↦ ?_, fun hw ↦ by
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨mem_cycleBranch_self D c₁ v, mem_cycleBranch_self D c₂ v⟩⟩
  obtain ⟨h2, c₃, hP, hc₃, harc₃⟩ := firstArc_cycle_of_ne D fun h ↦ hwv h.symm
  rcases eq_or_eq_of_mem_cyclesThrough D hc₁ hv₁ hc₂ hv₂ hne hc₃ harc₃.mem_left with rfl | rfl
  exacts [ne_cycle_of_mem_cycleBranch D hc₁ hw₁ hwv hP h2 harc₃.mem_right rfl,
    ne_cycle_of_mem_cycleBranch D hc₂ hw₂ hwv hP h2 harc₃.mem_right rfl]

/-- Vertex domain `{r} ∪ (cycleBranch D c r)ᶜ` covered by `buildSubtree D r c seen`. -/
noncomputable def branchDomain {n : ℕ} (D : A n) (r : Fin n) (c : Cycle (Fin n)) : Set (Fin n) :=
  {r} ∪ (cycleBranch D c r)ᶜ

/-- Definitional unfolding of `branchDomain`. -/
theorem branchDomain_def {n : ℕ} (D : A n) (r : Fin n) (c : Cycle (Fin n)) :
    branchDomain D r c = {r} ∪ (cycleBranch D c r)ᶜ := by rfl

/-- Characterization of membership in `branchDomain D r c`. -/
@[simp]
theorem mem_branchDomain_iff {n : ℕ} (D : A n) (r : Fin n) (c : Cycle (Fin n)) (w : Fin n) :
    w ∈ branchDomain D r c ↔ w = r ∨ w ∉ cycleBranch D c r := by rfl

/-- When `v` lies in only one simple cycle `c`, `branchDomain D v c = Set.univ`. -/
theorem branchDomain_eq_univ_of_unique_cycle {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {v : Fin n} (hv : v ∈ c)
    (huniq : ∀ c' : Cycle (Fin n), IsSimpleCycle D.1 c' → v ∈ c' → c' = c) :
    branchDomain D v c = Set.univ := by
  rw [branchDomain_def, cycleBranch_eq_singleton_of_unique_cycle D hc hv huniq,
    Set.union_compl_self]

/-- When `secondCycle D c v = some c'`, `branchDomain D v c' = cycleBranch D c v`. -/
theorem branchDomain_eq_cycleBranch_of_secondCycle {n : ℕ} (D : A n) {c c' : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {v : Fin n} (hv : v ∈ c) (hsec : secondCycle D c v = some c') :
    branchDomain D v c' = cycleBranch D c v := by
  obtain ⟨hc', hv', hne⟩ := (secondCycle_eq_some_iff D hc hv).mp hsec
  ext w; rw [mem_branchDomain_iff]; refine ⟨?_, fun hw ↦ ?_⟩
  · rintro (rfl | hnot); · exact mem_cycleBranch_self D c _
    obtain ⟨u, hu, hwu⟩ := (existsUnique_mem_cycleBranch D hc w).exists
    exact if huv : u = v then huv ▸ hwu else
      absurd ((cycleBranch_ssubset_of_isSimpleCycle_ne D hc' hc hne.symm hv' hv hu huv).1 hwu) hnot
  · exact if hwv : w = v then .inl hwv else .inr fun hwc' ↦ hwv <| by
      have hm : w ∈ cycleBranch D c v ∩ cycleBranch D c' v := ⟨hw, hwc'⟩
      rwa [disjoint_cycleBranch_of_two_cycles D hc hc' hne.symm hv hv'] at hm

private lemma card_sdiff_insert_lt {n : ℕ} (D : A n) {c' : Cycle (Fin n)}
    {seen : Finset (Cycle (Fin n))} (hc' : IsSimpleCycle D.1 c') (hc'_not : c' ∉ seen) :
    (simpleCycles D \ insert c' seen).card < (simpleCycles D \ seen).card :=
  Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _),
    fun hsub ↦ absurd (Finset.mem_insert_self c' seen) (Finset.mem_sdiff.mp <| hsub <|
      Finset.mem_sdiff.mpr ⟨(mem_simpleCycles_iff D).mpr hc', hc'_not⟩).2⟩

/-- Recursive subtree constructor corresponding to `build-subtree(r, C, T, D)`
(`main.tex:396-403`). -/
noncomputable def buildSubtree {n : ℕ} (D : A n) (r : Fin n) (c : Cycle (Fin n))
    (seen : Finset (Cycle (Fin n))) : Order.RoseTree (Fin (n + 1)) := by
  classical exact .node r.succ ((cycleFrom D c r).tail.map fun v ↦
    if h : ∃ c', secondCycle D c v = some c' ∧ c' ∉ seen then
      buildSubtree D v h.choose (insert h.choose seen) else .node v.succ [])
termination_by (simpleCycles D \ seen).card
decreasing_by
  exact card_sdiff_insert_lt D (by
    have h1 := h.choose_spec.1; conv at h1 => lhs; rw [secondCycle_def]
    split_ifs at h1 with hs; exact (Option.some.inj h1 ▸ hs.choose_spec).1) h.choose_spec.2

/-- Child-subtree dispatch helper used in `buildSubtree` and `digraphToTree`. -/
noncomputable def expandChild {n : ℕ} (D : A n) (c : Cycle (Fin n))
    (seen : Finset (Cycle (Fin n))) (v : Fin n) : Order.RoseTree (Fin (n + 1)) :=
  match secondCycle D c v with
  | none => .node v.succ []
  | some c' => if c' ∈ seen then .node v.succ [] else buildSubtree D v c' (insert c' seen)

/-- Unfolding identity for `buildSubtree` in terms of `expandChild`. -/
theorem buildSubtree_eq {n : ℕ} (D : A n) (r : Fin n) (c : Cycle (Fin n))
    (seen : Finset (Cycle (Fin n))) :
    buildSubtree D r c seen = .node r.succ ((cycleFrom D c r).tail.map (expandChild D c seen)) := by
  conv_lhs => rw [buildSubtree]
  congr 1; refine List.map_congr_left fun v _ ↦ ?_; dsimp only [expandChild]
  rcases hsec : secondCycle D c v with _ | c'
  · split_ifs with h <;> [exact absurd (let ⟨_, hx, _⟩ := h; by simp at hx) id; rfl]
  · by_cases hc' : c' ∈ seen <;> simp only [hc', ite_true, ite_false] <;> split_ifs with h
    exacts [absurd ((Option.some.inj h.choose_spec.1) ▸ hc') h.choose_spec.2, rfl,
      by rw [(Option.some.inj h.choose_spec.1).symm], absurd ⟨c', rfl, hc'⟩ h]

/-- Simplification of `expandChild` when `secondCycle D c v = none`. -/
theorem expandChild_none {n : ℕ} (D : A n) (c : Cycle (Fin n)) (seen : Finset (Cycle (Fin n)))
    {v : Fin n} (h : secondCycle D c v = none) :
    expandChild D c seen v = .node v.succ [] := by simp [expandChild, h]

/-- Simplification of `expandChild` when `secondCycle D c v = some c'` and `c' ∈ seen`. -/
theorem expandChild_some_mem {n : ℕ} (D : A n) (c : Cycle (Fin n)) (seen : Finset (Cycle (Fin n)))
    {v : Fin n} {c' : Cycle (Fin n)} (h : secondCycle D c v = some c') (hmem : c' ∈ seen) :
    expandChild D c seen v = .node v.succ [] := by simp [expandChild, h, hmem]

/-- Simplification of `expandChild` when `secondCycle D c v = some c'` and `c' ∉ seen`. -/
theorem expandChild_some_notMem {n : ℕ} (D : A n) (c : Cycle (Fin n))
    (seen : Finset (Cycle (Fin n))) {v : Fin n} {c' : Cycle (Fin n)}
    (h : secondCycle D c v = some c') (hnmem : c' ∉ seen) :
    expandChild D c seen v = buildSubtree D v c' (insert c' seen) := by simp [expandChild, h, hnmem]

/-- Label of `expandChild D c seen v` is always `v.succ`. -/
@[simp]
theorem label_expandChild {n : ℕ} (D : A n) (c : Cycle (Fin n)) (seen : Finset (Cycle (Fin n)))
    (v : Fin n) : (expandChild D c seen v).label = v.succ := by
  dsimp only [expandChild]; rcases secondCycle D c v with _ | c' <;>
    [rfl; (dsimp only; split_ifs <;> [rfl; (rw [buildSubtree_eq]; rfl)])]

/-- The unique simple cycle of `D : A n` containing the first arc of the unique path from
`⟨0, _⟩` to `⟨1, _⟩` (`2 ≤ n`). -/
noncomputable def pathZeroOneFirstCycle {n : ℕ} (hn : 2 ≤ n) (D : A n) : Cycle (Fin n) :=
  (firstArc_cycle_of_ne D (Fin.ne_of_val_ne (by simp) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)).2.choose

private lemma pathZeroOneFirstCycle_spec {n : ℕ} (hn : 2 ≤ n) (D : A n) :
    let P := (A.unique_directedPath D ⟨0, by omega⟩ ⟨1, by omega⟩).choose
    ∃ h2 : 2 ≤ P.length, IsSimpleCycle D.1 (pathZeroOneFirstCycle hn D) ∧
      CycleHasArc (pathZeroOneFirstCycle hn D) ⟨0, by omega⟩ (P[1]'(by omega)) ∧
      (⟨0, by omega⟩ : Fin n) ∈ pathZeroOneFirstCycle hn D :=
  have h := firstArc_cycle_of_ne D (Fin.ne_of_val_ne (by simp) : (⟨0, _⟩ : Fin n) ≠ ⟨1, _⟩)
  ⟨h.1, h.2.choose_spec.2.1, h.2.choose_spec.2.2, h.2.choose_spec.2.2.mem_left⟩

/-- The inverse map `g⁻¹ : A_n → L'_n` (`main.tex:404-407`). -/
noncomputable def digraphToTree {n : ℕ} (hn : 2 ≤ n) (D : A n) : Order.RoseTree (Fin (n + 1)) :=
  let z : Fin n := ⟨0, by omega⟩; let c₂ := pathZeroOneFirstCycle hn D
  match secondCycle D c₂ z with
  | none => .node 0 [buildSubtree D z c₂ {c₂}]
  | some c₁ => .node 0 (buildSubtree D z c₂ {c₁, c₂} ::
      ((cycleFrom D c₁ z).tail.map (expandChild D c₁ {c₁, c₂})))

/-- Definitional unfolding of `digraphToTree`. -/
theorem digraphToTree_def {n : ℕ} (hn : 2 ≤ n) (D : A n) :
    digraphToTree hn D = let z : Fin n := ⟨0, by omega⟩; let c₂ := pathZeroOneFirstCycle hn D
      match secondCycle D c₂ z with
      | none => .node 0 [buildSubtree D z c₂ {c₂}]
      | some c₁ => .node 0 (buildSubtree D z c₂ {c₁, c₂} ::
          ((cycleFrom D c₁ z).tail.map (expandChild D c₁ {c₁, c₂}))) := by rfl

/-- Unfolding of `digraphToTree` when vertex `⟨0, _⟩` (`label 1`) lies in `1` simple cycle `c₀`. -/
theorem digraphToTree_eq_of_card_eq_one {n : ℕ} (hn : 2 ≤ n) (D : A n) {c₀ : Cycle (Fin n)}
    (hc₀ : IsSimpleCycle D.1 c₀) (h0 : (⟨0, by omega⟩ : Fin n) ∈ c₀)
    (hcard : (cyclesThrough D ⟨0, by omega⟩).card = 1) :
    digraphToTree hn D = .node 0 [buildSubtree D ⟨0, by omega⟩ c₀ {c₀}] := by
  obtain ⟨_, hc₂, _, h0₂⟩ := pathZeroOneFirstCycle_spec hn D
  rw [digraphToTree_def]; dsimp only
  rw [eq_of_mem_cyclesThrough_of_card_eq_one D hcard hc₀ h0 hc₂ h0₂,
    (secondCycle_eq_none_iff D c₀ _).mpr fun _ hc' h0' ↦
      eq_of_mem_cyclesThrough_of_card_eq_one D hcard hc₀ h0 hc' h0']

/-- Unfolding of `digraphToTree` when vertex `⟨0, _⟩` (`label 1`) lies in `2` simple cycles. -/
theorem digraphToTree_eq_of_card_eq_two {n : ℕ} (hn : 2 ≤ n) (D : A n) {c₁ : Cycle (Fin n)}
    (hsec : secondCycle D (pathZeroOneFirstCycle hn D) ⟨0, by omega⟩ = some c₁) :
    digraphToTree hn D = .node 0 (buildSubtree D ⟨0, by omega⟩ (pathZeroOneFirstCycle hn D)
        {c₁, pathZeroOneFirstCycle hn D} :: ((cycleFrom D c₁ ⟨0, by omega⟩).tail.map
          (expandChild D c₁ {c₁, pathZeroOneFirstCycle hn D}))) := by
  rw [digraphToTree_def]; dsimp only; rw [hsec]

end BuildSubtree

/-! ### Section 4: Correctness, Uniqueness (`lemma:inverse`), and Theorem 1 -/

section InverseAndTheorem1

private lemma cycleFrom_cons_tail {n : ℕ} (D : A n) {c : Cycle (Fin n)} (hc : IsSimpleCycle D.1 c)
    {r : Fin n} (hr : r ∈ c) :
    cycleFrom D c r = r :: (cycleFrom D c r).tail ∧ 2 ≤ (cycleFrom D c r).length :=
  ⟨(List.cons_head_tail (cycleFrom_ne_nil D c r)).symm.trans (by simp), by
    simpa only [← Cycle.length_coe, cycleFrom_coe D hc hr] using
      hc.two_le_length_of_isLoopless D.isLoopless⟩

private lemma mem_cycleFrom_tail_iff {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {r v : Fin n} (hr : r ∈ c) :
    v ∈ (cycleFrom D c r).tail ↔ v ∈ c ∧ v ≠ r := by
  have hnd := cycleFrom_nodup D c r; have hcs := (cycleFrom_cons_tail D hc hr).1
  rw [hcs, List.nodup_cons] at hnd
  rw [← (hcs ▸ mem_cycleFrom_iff D hc hr : v ∈ r :: _ ↔ v ∈ c), List.mem_cons]
  exact ⟨fun hv ↦ ⟨.inr hv, fun h ↦ hnd.1 (h ▸ hv)⟩, fun ⟨hv, hne⟩ ↦ hv.resolve_left hne⟩

private lemma mem_cycleBranch_tail_iff {n : ℕ} (D : A n) {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) {r x : Fin n} (hr : r ∈ c) :
    (∃ v ∈ (cycleFrom D c r).tail, x ∈ cycleBranch D c v) ↔ x ∉ cycleBranch D c r := by
  refine ⟨fun ⟨v, hv, hxv⟩ hxr ↦ ?_, fun hnx ↦ ?_⟩
  · obtain ⟨hvc, hvr⟩ := (mem_cycleFrom_tail_iff D hc hr).mp hv
    exact Set.disjoint_left.mp (pairwise_disjoint_cycleBranch D hc hvc hr hvr) hxv hxr
  · obtain ⟨v, ⟨hvc, hxv⟩, -⟩ := existsUnique_mem_cycleBranch D hc x
    exact ⟨v, (mem_cycleFrom_tail_iff D hc hr).mpr ⟨hvc, fun h ↦ hnx (h ▸ hxv)⟩, hxv⟩

private lemma filterMap_pred_map_succ_eq {n : ℕ} (L : List (Fin n)) :
    (L.map Fin.succ).filterMap (fun x ↦ if hx : x = 0 then none else some (x.pred hx)) = L := by
  induction L with | nil => rfl | cons _ _ ih => simp [Fin.succ_ne_zero, ih]

private def IsBuildValid {n : ℕ} (D : A n) (r : Fin n) (c : Cycle (Fin n))
    (seen : Finset (Cycle (Fin n))) : Prop :=
  IsSimpleCycle D.1 c ∧ r ∈ c ∧ c ∈ seen ∧ ∀ s ∈ seen, s ≠ c → ∀ x ∈ s, x ∈ cycleBranch D c r

private lemma isBuildValid_singleton {n : ℕ} (D : A n) {r : Fin n} {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) (hr : r ∈ c) : IsBuildValid D r c {c} :=
  ⟨hc, hr, Finset.mem_singleton_self c, fun _ hs hne ↦ absurd (Finset.mem_singleton.mp hs) hne⟩

private lemma isBuildValid_pair {n : ℕ} (D : A n) {r : Fin n} {c₁ c₂ : Cycle (Fin n)}
    (hc₁ : IsSimpleCycle D.1 c₁) (hr₁ : r ∈ c₁) (hc₂ : IsSimpleCycle D.1 c₂) (hr₂ : r ∈ c₂)
    (hne : c₁ ≠ c₂) : IsBuildValid D r c₁ {c₁, c₂} :=
  ⟨hc₁, hr₁, Finset.mem_insert_self _ _, fun _ hs hsne x hx ↦ (Finset.mem_insert.mp hs).elim
    (absurd · hsne) fun hs' ↦ (Finset.mem_singleton.mp hs' ▸
      subset_cycleBranch_of_isSimpleCycle_ne D hc₁ hc₂ hne.symm hr₁ hr₂ x) hx⟩

private lemma isBuildValid_step {n : ℕ} (D : A n) {r v : Fin n} {c c' : Cycle (Fin n)}
    {seen : Finset (Cycle (Fin n))} (hv : IsBuildValid D r c seen)
    (hv_tail : v ∈ (cycleFrom D c r).tail) (hsec : secondCycle D c v = some c') :
    c' ∉ seen ∧ IsBuildValid D v c' (insert c' seen) := by
  obtain ⟨hv_c, hvr⟩ := (mem_cycleFrom_tail_iff D hv.1 hv.2.1).mp hv_tail
  obtain ⟨hc', hv', hne⟩ := (secondCycle_eq_some_iff D hv.1 hv_c).mp hsec
  refine ⟨fun hm ↦ hvr ((mem_cycleBranch_inter_cycle_iff D hv_c).mp
    (hv.2.2.2 c' hm hne v hv')), hc', hv', Finset.mem_insert_self _ _, fun s hs hsne x hx ↦ ?_⟩
  rcases Finset.mem_insert.mp hs with rfl | hs_mem; · exact absurd rfl hsne
  exact if hsc : s = c then subset_cycleBranch_of_isSimpleCycle_ne D hc' hv.1 hne.symm hv'
    hv_c x (hsc ▸ hx) else (cycleBranch_ssubset_of_isSimpleCycle_ne D hc' hv.1 hne.symm hv'
    hv_c hv.2.1 hvr.symm).1 (hv.2.2.2 s hs_mem hsc x hx)

private def PreorderProp {n : ℕ} (T : Order.RoseTree (Fin (n + 1))) (S : Set (Fin n)) : Prop :=
  (PaperLib.Order.RoseTree.preorder T).Nodup ∧
    (0 : Fin (n + 1)) ∉ PaperLib.Order.RoseTree.preorder T ∧
    ∀ x : Fin n, x.succ ∈ PaperLib.Order.RoseTree.preorder T ↔ x ∈ S

private lemma nodup_flatMap_expandChild {n : ℕ} (D : A n) {r : Fin n} {c : Cycle (Fin n)}
    (hc : IsSimpleCycle D.1 c) (hr : r ∈ c) (seen : Finset (Cycle (Fin n)))
    (hchild : ∀ v ∈ (cycleFrom D c r).tail,
      PreorderProp (expandChild D c seen v) (cycleBranch D c v)) :
    ((cycleFrom D c r).tail.flatMap fun v ↦
      PaperLib.Order.RoseTree.preorder (expandChild D c seen v)).Nodup :=
  List.nodup_flatMap.mpr ⟨fun v hv ↦ (hchild v hv).1,
    (cycleFrom_nodup D c r).tail.pairwise_of_forall_ne fun v₁ hv₁ v₂ hv₂ hne ↦
      List.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨x, rfl⟩; · exact (hchild v₁ hv₁).2.1 hy₁
        exact Set.disjoint_left.mp (pairwise_disjoint_cycleBranch D hc
          ((mem_cycleFrom_tail_iff D hc hr).mp hv₁).1
          ((mem_cycleFrom_tail_iff D hc hr).mp hv₂).1 hne)
          (((hchild v₁ hv₁).2.2 x).mp hy₁) (((hchild v₂ hv₂).2.2 x).mp hy₂)⟩

private lemma preorder_expandChild_of {n : ℕ} {D : A n} {r v : Fin n} {c : Cycle (Fin n)}
    {seen : Finset (Cycle (Fin n))} (hv : IsBuildValid D r c seen)
    (hv_tail : v ∈ (cycleFrom D c r).tail)
    (hrec : ∀ c', secondCycle D c v = some c' → c' ∉ seen → IsBuildValid D v c' (insert c' seen) →
      PreorderProp (buildSubtree D v c' (insert c' seen)) (branchDomain D v c')) :
    PreorderProp (expandChild D c seen v) (cycleBranch D c v) := by
  obtain ⟨hv_c, _⟩ := (mem_cycleFrom_tail_iff D hv.1 hv.2.1).mp hv_tail
  rcases hsec : secondCycle D c v with _ | c'
  · rw [PreorderProp, expandChild_none D c seen hsec, PaperLib.Order.RoseTree.preorder_node,
      List.flatMap_nil, cycleBranch_eq_singleton_of_unique_cycle D hv.1 hv_c
      ((secondCycle_eq_none_iff D c v).mp hsec)]
    exact ⟨List.nodup_singleton _, fun h ↦ Fin.succ_ne_zero v (List.mem_singleton.mp h).symm,
      fun _ ↦ by simp [Fin.succ_inj]⟩
  · obtain ⟨hc'_not, hv'⟩ := isBuildValid_step D hv hv_tail hsec
    rw [expandChild_some_notMem D c seen hsec hc'_not,
      ← branchDomain_eq_cycleBranch_of_secondCycle D hv.1 hv_c hsec]
    exact hrec c' hsec hc'_not hv'

private lemma preorder_buildSubtree {n : ℕ} {D : A n} {r : Fin n} {c : Cycle (Fin n)}
    {seen : Finset (Cycle (Fin n))} (hv : IsBuildValid D r c seen) :
    PreorderProp (buildSubtree D r c seen) (branchDomain D r c) := by
  suffices h : ∀ k r c seen, (simpleCycles D \ seen).card = k → IsBuildValid D r c seen →
      PreorderProp (buildSubtree D r c seen) (branchDomain D r c) from h _ r c seen rfl hv
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro r c seen hcard hv
  have hchild : ∀ v ∈ (cycleFrom D c r).tail, _ := fun v hv_tail ↦
    preorder_expandChild_of hv hv_tail fun c' _ hc'_not hv' ↦
      ih _ (hcard ▸ card_sdiff_insert_lt D hv'.1 hc'_not) v c' (insert c' seen) rfl hv'
  rw [PreorderProp, buildSubtree_eq, PaperLib.Order.RoseTree.preorder_node, List.flatMap_map]
  refine ⟨List.nodup_cons.mpr ⟨fun hrv ↦ ?_, nodup_flatMap_expandChild D hv.1 hv.2.1 seen hchild⟩,
    fun h ↦ (List.mem_cons.mp h).elim (Fin.succ_ne_zero r ·.symm) fun h0 ↦
      let ⟨v, hv_t, hv0⟩ := List.mem_flatMap.mp h0; (hchild v hv_t).2.1 hv0, fun x ↦ ?_⟩
  · obtain ⟨v, hv_t, hrv⟩ := List.mem_flatMap.mp hrv
    exact ((mem_cycleFrom_tail_iff D hv.1 hv.2.1).mp hv_t).2
      ((mem_cycleBranch_inter_cycle_iff D hv.2.1).mp (((hchild v hv_t).2.2 r).mp hrv)).symm
  · rw [List.mem_cons, List.mem_flatMap, Fin.succ_inj, mem_branchDomain_iff]
    exact or_congr_right ((exists_congr fun v ↦ and_congr_right fun hv_t ↦
      (hchild v hv_t).2.2 x).trans (mem_cycleBranch_tail_iff D hv.1 hv.2.1))

private lemma isLabeledPlaneTreeWithTwo_of_preorder {n : ℕ} {T c₁ : Order.RoseTree (Fin (n + 1))}
    {cs : List (Order.RoseTree (Fin (n + 1)))} (hroot : T.label = 0)
    (hnd : (PaperLib.Order.RoseTree.preorder T).Nodup)
    (hall : ∀ y : Fin (n + 1), y ∈ PaperLib.Order.RoseTree.preorder T)
    (hcs : T.children = c₁ :: cs) (hc1 : c₁.label = 1)
    (h2mem : (2 : Fin (n + 1)) ∈ PaperLib.Order.RoseTree.preorder c₁) :
    IsLabeledPlaneTreeWithTwo n T :=
  isLabeledPlaneTreeWithTwo_iff.mpr ⟨isLabeledPlaneTree_iff.mpr ⟨by
    simpa [PaperLib.Order.RoseTree.length_preorder, List.toFinset_card_of_nodup hnd] using
      congrArg Finset.card (Finset.eq_univ_of_forall fun y ↦ List.mem_toFinset.mpr (hall y)),
    hnd, hroot, c₁, cs, hcs, hc1⟩, c₁, cs, hcs, h2mem⟩

/-- For `2 ≤ n` and `D : A n`, `digraphToTree hn D` belongs to `L'_n`. -/
theorem digraphToTree_mem_L' {n : ℕ} (hn : 2 ≤ n) (D : A n) :
    IsLabeledPlaneTreeWithTwo n (digraphToTree hn D) := by
  let z : Fin n := ⟨0, by omega⟩; let o : Fin n := ⟨1, by omega⟩
  let c₂ := pathZeroOneFirstCycle hn D
  obtain ⟨h2P, hc₂, harc₂, hz₂⟩ := pathZeroOneFirstCycle_spec hn D
  have h1z : (1 : Fin (n + 1)) = z.succ := Fin.ext (by simp [z]; omega)
  have h2o : (2 : Fin (n + 1)) = o.succ := Fin.ext (by simp [o]; omega)
  rcases hsec : secondCycle D c₂ z with _ | c₁
  · obtain ⟨hnd, h0, hmem⟩ := preorder_buildSubtree (isBuildValid_singleton D hc₂ hz₂)
    have hall : ∀ x : Fin n, x.succ ∈ PaperLib.Order.RoseTree.preorder (buildSubtree D z c₂ {c₂}) :=
      fun x ↦ (hmem x).mpr (branchDomain_eq_univ_of_unique_cycle D hc₂ hz₂
        ((secondCycle_eq_none_iff D c₂ z).mp hsec) ▸ Set.mem_univ x)
    rw [digraphToTree_def]; dsimp only; rw [hsec]
    refine isLabeledPlaneTreeWithTwo_of_preorder rfl
      (by simpa [PaperLib.Order.RoseTree.preorder_node] using ⟨h0, hnd⟩) (fun y ↦ by
        simpa [PaperLib.Order.RoseTree.preorder_node] using
          Fin.cases (.inl rfl) (fun x ↦ .inr (hall x)) y)
      rfl (by rw [buildSubtree_eq]; exact h1z.symm) (h2o ▸ hall o)
  · obtain ⟨hc₁, hz₁, hne12⟩ := (secondCycle_eq_some_iff D hc₂ hz₂).mp hsec
    obtain ⟨hnd₂, h0₂, hmem₂⟩ := preorder_buildSubtree (show IsBuildValid D z c₂ {c₁, c₂} from by
      simpa only [Finset.pair_comm] using isBuildValid_pair D hc₂ hz₂ hc₁ hz₁ hne12.symm)
    have hchild : ∀ v ∈ (cycleFrom D c₁ z).tail, _ := fun v hv_t ↦ preorder_expandChild_of
      (isBuildValid_pair D hc₁ hz₁ hc₂ hz₂ hne12) hv_t fun _ _ _ hv' ↦ preorder_buildSubtree hv'
    rw [digraphToTree_eq_of_card_eq_two hn D hsec]
    refine isLabeledPlaneTreeWithTwo_of_preorder rfl (by
      rw [PaperLib.Order.RoseTree.preorder_node, List.flatMap_cons, List.flatMap_map,
        List.nodup_cons, List.nodup_append]
      refine ⟨fun h ↦ (List.mem_append.mp h).elim h0₂ fun h ↦
          let ⟨v, ht, h0⟩ := List.mem_flatMap.mp h; (hchild v ht).2.1 h0,
        hnd₂, nodup_flatMap_expandChild D hc₁ hz₁ {c₁, c₂} hchild,
        List.disjoint_iff_ne.mp <| List.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
          obtain ⟨v, hv_t, hyv⟩ := List.mem_flatMap.mp hy₂
          rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨x, rfl⟩; · exact h0₂ hy₁
          obtain ⟨hvc, hvz⟩ := (mem_cycleFrom_tail_iff D hc₁ hz₁).mp hv_t
          exact ((hmem₂ x).mp hy₁).elim (fun hxz ↦ hvz ((mem_cycleBranch_inter_cycle_iff D hz₁).mp
            (((hchild v hv_t).2.2 z).mp (Set.mem_singleton_iff.mp hxz ▸ hyv))).symm) (· <|
            (cycleBranch_ssubset_of_isSimpleCycle_ne D hc₂ hc₁ hne12 hz₂ hz₁ hvc hvz).1
              (((hchild v hv_t).2.2 x).mp hyv))⟩)
      (Fin.cases (by simp [PaperLib.Order.RoseTree.preorder_node]) fun x ↦ by
        rw [PaperLib.Order.RoseTree.preorder_node, List.flatMap_cons, List.flatMap_map,
          List.mem_cons, List.mem_append, List.mem_flatMap]; refine .inr ?_
        by_cases hx₂ : x ∈ branchDomain D z c₂; · exact .inl ((hmem₂ x).mpr hx₂)
        obtain ⟨v, hv_t, hxv⟩ := (mem_cycleBranch_tail_iff D hc₁ hz₁).mpr fun hx₁ ↦ hx₂ (.inl <|
          Set.mem_singleton_iff.mp <| (disjoint_cycleBranch_of_two_cycles D hc₁ hc₂ hne12 hz₁ hz₂
            ▸ (⟨hx₁, not_not.mp fun h ↦ hx₂ (.inr h)⟩ :
              x ∈ cycleBranch D c₁ z ∩ cycleBranch D c₂ z)))
        exact .inr ⟨v, hv_t, ((hchild v hv_t).2.2 x).mpr hxv⟩) rfl
      (by rw [buildSubtree_eq]; exact h1z.symm)
      (h2o ▸ (hmem₂ o).mpr (.inr fun ho_br ↦ ne_cycle_of_mem_cycleBranch D hc₂ ho_br
        (Fin.ne_of_val_ne (by simp [z, o])) (A.unique_directedPath D z o).choose_spec.1 h2P
        harc₂.mem_right rfl))

private lemma absurd_mem_cycleEdges_subtreeCycle {n : ℕ} {s : Order.RoseTree (Fin (n + 1))}
    {u w : Fin n} (huw : (u, w) ∈ cycleEdges (subtreeCycle s))
    (h : (s.label = 0 ∧ s.children.length < 2) ∨ (s.label ≠ 0 ∧ s.children.length = 0)) :
    False := by rcases mem_localCycleVertices_false_iff.mp (mem_subtreeCycle_iff.mp
  (mem_of_mem_cycleEdges huw).1) with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
  rcases h with ⟨hs0, _⟩ | ⟨hs0, _⟩ <;> [omega; exact hs0 h0; exact h0 hs0; omega]

private lemma ne_parent_of_mem_subtrees_child {α : Type*} {p c e : Order.RoseTree α}
    (hc : c ∈ p.children) (he : e ∈ subtrees c) : e ≠ p := fun h ↦ by
  cases p; exact absurd (h ▸ size_le_of_mem_subtrees he)
    (Nat.not_le_of_gt (Order.RoseTree.size_lt_node_of_mem _ hc))

private lemma roseTree_eq_node_of_label_children {α : Type*} {t : Order.RoseTree α}
    {a : α} {cs : List (Order.RoseTree α)} (hl : t.label = a) (hc : t.children = cs) :
    t = .node a cs := by cases t; subst hl hc; rfl

private lemma cycleEdges_buildSubtree_subset {n : ℕ} (D : A n) :
    ∀ k r c seen, (simpleCycles D \ seen).card = k → IsBuildValid D r c seen →
      ∀ s ∈ subtrees (buildSubtree D r c seen), ∀ u w : Fin n,
        (u, w) ∈ cycleEdges (subtreeCycle s) → D.1.Adj u w := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro r c seen hcard hv s hs u w huw
  have hcs := cycleFrom_cons_tail D hv.1 hv.2.1
  rw [buildSubtree_eq, subtrees_node, List.mem_cons, List.mem_flatMap] at hs
  rcases hs with rfl | ⟨t, ht, hst⟩
  · have hlen := congrArg List.length hcs.1; rw [List.length_cons] at hlen
    rw [subtreeCycle_def, Order.RoseTree.label_node, Order.RoseTree.children_node,
      localCycleVertices_false_of_ne (Fin.succ_ne_zero r), ite_eq_left_iff.mpr (by simp; omega),
      List.map_map] at huw
    simp only [Function.comp_def, label_expandChild, ← List.map_cons, ← hcs.1,
      filterMap_pred_map_succ_eq] at huw
    exact ((mem_cycleEdges_cycleFrom_iff D hv.1 hv.2.1).mp huw).adj hv.1
  · obtain ⟨v, hv_t, rfl⟩ := List.mem_map.mp ht
    rcases hsec : secondCycle D c v with _ | c'
    · rw [expandChild_none D c seen hsec, subtrees_node, List.flatMap_nil,
        List.mem_singleton] at hst
      subst hst
      exact (absurd_mem_cycleEdges_subtreeCycle huw (.inr ⟨Fin.succ_ne_zero v, rfl⟩)).elim
    · obtain ⟨hc'_not, hv'⟩ := isBuildValid_step D hv hv_t hsec
      exact ih _ (hcard ▸ card_sdiff_insert_lt D hv'.1 hc'_not) v c' _ rfl hv' s
        (expandChild_some_notMem D c seen hsec hc'_not ▸ hst) u w huw

/-- Right-inverse identity: `treeToDigraph (digraphToTree hn D) = D.1`. -/
theorem treeToDigraph_digraphToTree {n : ℕ} (hn : 2 ≤ n) (D : A n) :
    treeToDigraph (digraphToTree hn D) = D.1 := by
  have hTL' := digraphToTree_mem_L' hn D
  have hle : ∀ u w : Fin n, (treeToDigraph (digraphToTree hn D)).Adj u w → D.1.Adj u w :=
    fun u w hadj ↦ by
      obtain ⟨s, hs, hcyc⟩ := (treeToDigraph_adj_iff_exists_cycleEdges
        hTL'.isLabeledPlaneTree.nodup_preorder hTL'.isLabeledPlaneTree.label_eq).mp hadj
      have hs_sub := (isActiveSubtree_iff.mp hs).1
      let z : Fin n := ⟨0, by omega⟩; let c₂ := pathZeroOneFirstCycle hn D
      obtain ⟨_, hc₂, _, hz₂⟩ := pathZeroOneFirstCycle_spec hn D
      rcases hsec : secondCycle D c₂ z with _ | c₁
      · dsimp only [digraphToTree] at hs_sub
        rw [hsec, subtrees_node, List.flatMap_singleton, List.mem_cons] at hs_sub
        rcases hs_sub with rfl | hmem
        · exact (absurd_mem_cycleEdges_subtreeCycle hcyc (.inl ⟨rfl, by simp⟩)).elim
        · exact cycleEdges_buildSubtree_subset D _ z c₂ {c₂} rfl
            (isBuildValid_singleton D hc₂ hz₂) s hmem u w hcyc
      · obtain ⟨hc₁, hz₁, hne12⟩ := (secondCycle_eq_some_iff D hc₂ hz₂).mp hsec
        rw [digraphToTree_eq_of_card_eq_two hn D hsec, subtrees_node, List.flatMap_cons,
          List.flatMap_map, List.mem_cons, List.mem_append, List.mem_flatMap] at hs_sub
        rcases hs_sub with rfl | hs2 | ⟨v, hv_t, hsv⟩
        · have hcs := cycleFrom_cons_tail D hc₁ hz₁
          rw [subtreeCycle_def, Order.RoseTree.label_node, Order.RoseTree.children_node,
            localCycleVertices_false_zero, ite_eq_left_iff.mpr (by simp; omega), List.map_cons,
            buildSubtree_eq, Order.RoseTree.label_node, List.map_map] at hcyc
          simp only [Function.comp_def, label_expandChild, ← List.map_cons, ← hcs.1,
            filterMap_pred_map_succ_eq] at hcyc
          exact ((mem_cycleEdges_cycleFrom_iff D hc₁ hz₁).mp hcyc).adj hc₁
        · exact cycleEdges_buildSubtree_subset D _ z c₂ {c₁, c₂} rfl
            (by simpa only [Finset.pair_comm] using isBuildValid_pair D hc₂ hz₂ hc₁ hz₁ hne12.symm)
            s hs2 u w hcyc
        · rcases hsec' : secondCycle D c₁ v with _ | c'
          · rw [expandChild_none _ _ _ hsec', subtrees_node, List.flatMap_nil,
              List.mem_singleton] at hsv
            subst hsv
            exact (absurd_mem_cycleEdges_subtreeCycle hcyc (.inr ⟨Fin.succ_ne_zero v, rfl⟩)).elim
          · obtain ⟨hc'_not, hv'⟩ :=
              isBuildValid_step D (isBuildValid_pair D hc₁ hz₁ hc₂ hz₂ hne12) hv_t hsec'
            exact cycleEdges_buildSubtree_subset D _ v c' _ rfl hv' s
              (expandChild_some_notMem D c₁ {c₁, c₂} hsec' hc'_not ▸ hsv) u w hcyc
  ext u w; refine ⟨hle u w, fun hadj ↦ ?_⟩
  obtain ⟨P, hP, -⟩ := A.unique_directedPath ⟨_, lemma_straight hn ⟨_, hTL'⟩⟩ u w
  rw [(A.unique_directedPath D u w).unique ⟨⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain.imp hle⟩,
    hP.2.1, hP.2.2⟩ (isDirectedPathFromTo_pair (D.isLoopless.ne_of_adj hadj) hadj)] at hP
  exact (List.isChain_cons_cons.mp hP.1.isChain).1

private lemma subtreeCycle_coe_ne {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0)
    {s₁ s₂ : Order.RoseTree (Fin (n + 1))}
    (h₁ : IsActiveSubtree t s₁) (h₂ : IsActiveSubtree t s₂) (hne : s₁ ≠ s₂) :
    (subtreeCycle s₁ : Cycle (Fin n)) ≠ (subtreeCycle s₂ : Cycle (Fin n)) := fun h ↦ hne <|
  ((isDirectedCycle_treeToDigraph_iff hnd hroot (subtreeCycle s₁)).mp
    (isDirectedCycle_subtreeCycle hnd hroot h₁)).unique ⟨h₁, .refl _⟩ ⟨h₂, Cycle.coe_eq_coe.mp h⟩

private lemma cycleFrom_subtreeCycle_of_map_eq {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) {D : A n}
    (hEq : treeToDigraph t = D.1) {s : Order.RoseTree (Fin (n + 1))} (hs : IsActiveSubtree t s)
    {r : Fin n} {L_lbl : List (Fin (n + 1))}
    (hmap : (subtreeCycle s).map Fin.succ = r.succ :: L_lbl) :
    IsSimpleCycle D.1 (subtreeCycle s : Cycle (Fin n)) ∧ r ∈ (subtreeCycle s : Cycle (Fin n)) ∧
      (cycleFrom D (subtreeCycle s : Cycle (Fin n)) r).tail.map Fin.succ = L_lbl := by
  have hcyc := hEq ▸ isDirectedCycle_subtreeCycle hnd hroot hs
  rcases hS : subtreeCycle s with _ | ⟨x, xs⟩; · simp [hS] at hmap
  rw [hS, List.map_cons, List.cons.injEq] at hmap
  have hxr : x = r := Fin.succ_injective n hmap.1; subst x
  have hr : r ∈ (subtreeCycle s : Cycle (Fin n)) := Cycle.mem_coe_iff.mpr (hS ▸ List.mem_cons_self)
  rw [← hS]; exact ⟨isSimpleCycle_coe.mpr hcyc, hr, by rw [cycleFrom_eq_of_isDirectedCycle D
    (isSimpleCycle_coe.mpr hcyc) hr (congrArg ((↑) : List (Fin n) → Cycle (Fin n)) hS).symm
    (hS ▸ hcyc) (by simp), List.tail_cons, hmap.2]⟩

private lemma list_map_eq_of_map_succ {n : ℕ} {f : Fin n → Order.RoseTree (Fin (n + 1))} :
    ∀ {L : List (Fin n)} {cs : List (Order.RoseTree (Fin (n + 1)))},
      L.map Fin.succ = cs.map Order.RoseTree.label →
      (∀ v ∈ L, ∀ c ∈ cs, c.label = v.succ → f v = c) → L.map f = cs
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ | [], _ :: _, h, _ => by simp at h
  | v :: vs, c :: cs, h, hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact congrArg₂ (· :: ·) (hf v List.mem_cons_self c List.mem_cons_self h.1.symm)
      (list_map_eq_of_map_succ h.2 fun w hw d hd ↦
        hf w (List.mem_cons_of_mem _ hw) d (List.mem_cons_of_mem _ hd))

private lemma mem_subtreeCycle_self {n : ℕ} {t d : Order.RoseTree (Fin (n + 1))}
    (hd : IsActiveSubtree t d) {v : Fin n} (hlbl : d.label = v.succ) :
    v ∈ (subtreeCycle d : Cycle (Fin n)) := Cycle.mem_coe_iff.mpr <| mem_subtreeCycle_iff.mpr <|
  mem_localCycleVertices_false_iff.mpr (.inr ⟨hlbl ▸ Fin.succ_ne_zero v,
    (isActiveSubtree_iff.mp hd).2.elim (fun h ↦ absurd (hlbl ▸ h.1) (Fin.succ_ne_zero v))
      And.right, .inl hlbl.symm⟩)

private lemma expandChild_eq_of_child_aux {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) {D : A n}
    (hEq : treeToDigraph t = D.1)
    {p d : Order.RoseTree (Fin (n + 1))} (hp : IsActiveSubtree t p) (hd : d ∈ p.children)
    {v : Fin n} (hlbl : d.label = v.succ) (seen : Finset (Cycle (Fin n)))
    (hseen : ∀ e ∈ subtrees d, IsActiveSubtree t e → (subtreeCycle e : Cycle (Fin n)) ∉ seen)
    (hrec : IsActiveSubtree t d → ∀ seen' : Finset (Cycle (Fin n)),
      (∀ e ∈ subtrees d, IsActiveSubtree t e → e ≠ d → (subtreeCycle e : Cycle (Fin n)) ∉ seen') →
      buildSubtree D v (subtreeCycle d : Cycle (Fin n)) seen' = d) :
    expandChild D (subtreeCycle p : Cycle (Fin n)) seen v = d := by
  have hcp := isSimpleCycle_coe.mpr (hEq ▸ isDirectedCycle_subtreeCycle hnd hroot hp)
  have hvp : v ∈ (subtreeCycle p : Cycle (Fin n)) := Cycle.mem_coe_iff.mpr <|
    mem_subtreeCycle_iff.mpr <| mem_localCycleVertices_false_iff.mpr <| if h0 : p.label = 0 then
      .inl ⟨h0, (isActiveSubtree_iff.mp hp).2.elim And.right (fun h ↦ absurd h0 h.1), d, hd,
        hlbl.symm⟩ else .inr ⟨h0, List.length_pos_of_mem hd, .inr ⟨d, hd, hlbl.symm⟩⟩
  have hd_sub := mem_subtrees_of_mem_children (isActiveSubtree_iff.mp hp).1 hd
  rcases hd_ch : d.children with _ | ⟨_, _⟩
  · rw [expandChild_none _ _ _ ((secondCycle_eq_none_iff D _ v).mpr fun _ hc' hv' ↦
      eq_of_mem_cyclesThrough_of_card_eq_one D ((card_cyclesThrough_eq_one_or_two D v).resolve_right
        fun h2 ↦ by
          obtain ⟨s, hs, hsl, hlen⟩ := ((outDegree_treeToDigraph_eq_two_iff hnd hroot v).mp
            (hEq ▸ card_cyclesThrough_eq_outDegree D v ▸ h2)).1
          simp [eq_of_mem_subtrees_of_label_eq hnd hs hd_sub (hsl.trans hlbl.symm), hd_ch] at hlen)
        hcp hvp hc' hv')]
    exact (roseTree_eq_node_of_label_children hlbl hd_ch).symm
  · have hd_act : IsActiveSubtree t d :=
      isActiveSubtree_iff.mpr ⟨hd_sub, .inr ⟨hlbl ▸ Fin.succ_ne_zero v, by simp [hd_ch]⟩⟩
    rw [expandChild_some_notMem D _ seen ((secondCycle_eq_some_iff D hcp hvp).mpr
      ⟨isSimpleCycle_coe.mpr (hEq ▸ isDirectedCycle_subtreeCycle hnd hroot hd_act),
        mem_subtreeCycle_self hd_act hlbl, subtreeCycle_coe_ne hnd hroot hd_act hp
          (ne_parent_of_mem_subtrees_child hd (mem_subtrees_self d))⟩)
      (hseen d (mem_subtrees_self d) hd_act)]
    exact hrec hd_act _ fun e he_sub he_act hed ↦ (Finset.mem_insert.mp · |>.elim
      (subtreeCycle_coe_ne hnd hroot he_act hd_act hed) (hseen e he_sub he_act))

private lemma buildSubtree_eq_of_subtree {n : ℕ} {t : Order.RoseTree (Fin (n + 1))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0) {D : A n}
    (hEq : treeToDigraph t = D.1) :
    ∀ d, IsActiveSubtree t d → ∀ {v : Fin n}, d.label = v.succ → ∀ seen,
      (∀ e ∈ subtrees d, IsActiveSubtree t e → e ≠ d → (subtreeCycle e : Cycle (Fin n)) ∉ seen) →
      buildSubtree D v (subtreeCycle d : Cycle (Fin n)) seen = d := by
  intro d; induction d using Order.RoseTree.induction_on with | node a ds ih =>
  intro hd_act v hlbl seen hseen; have hd_spec := isActiveSubtree_iff.mp hd_act
  simp only [Order.RoseTree.label_node] at hlbl
  have hpos : 1 ≤ ds.length :=
    hd_spec.2.elim (fun h ↦ absurd (hlbl ▸ h.1) (Fin.succ_ne_zero v)) And.right
  obtain ⟨_, _, htail⟩ := cycleFrom_subtreeCycle_of_map_eq hnd hroot hEq hd_act (by
    rw [map_succ_subtreeCycle hnd hroot hd_spec.1, Order.RoseTree.label_node,
      Order.RoseTree.children_node, localCycleVertices_false_of_ne (hlbl ▸ Fin.succ_ne_zero v),
      ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), hlbl] :
      (subtreeCycle (.node a ds)).map Fin.succ = v.succ :: ds.map Order.RoseTree.label)
  rw [buildSubtree_eq, ← hlbl]; congr 1
  exact list_map_eq_of_map_succ htail fun w _ c hc hcw ↦ expandChild_eq_of_child_aux hnd hroot
    hEq hd_act hc hcw seen (fun e he_c he_act ↦ hseen e (mem_subtrees_node_of_mem hc he_c)
      he_act (ne_parent_of_mem_subtrees_child hc he_c)) (fun hc_act ↦ ih c hc hc_act hcw)

private lemma pathZeroOneFirstCycle_eq_firstChild {n : ℕ} (hn : 2 ≤ n)
    {t : LabeledPlaneTreeWithTwo n} {D : A n} (hEq : treeToDigraph t.1 = D.1)
    {c₁ : Order.RoseTree (Fin (n + 1))} {cs : List (Order.RoseTree (Fin (n + 1)))}
    (hcs : t.1.children = c₁ :: cs) (hc₁_sub : c₁ ∈ subtrees t.1)
    (hc₁_act : IsActiveSubtree t.1 c₁) (hz1 : c₁.label = (⟨0, by omega⟩ : Fin n).succ) :
    pathZeroOneFirstCycle hn D = (subtreeCycle c₁ : Cycle (Fin n)) := by
  let _ : NeZero n := ⟨by omega⟩; let z : Fin n := ⟨0, by omega⟩; let o : Fin n := ⟨1, by omega⟩
  have hz0 : (0 : Fin n) = z := Fin.ext (by simp [z])
  have ho1 : (1 : Fin n) = o := Fin.ext (by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega))
  have ht := t.2.isLabeledPlaneTree; have hnd := ht.nodup_preorder; have hroot := ht.label_eq
  let P := (A.unique_directedPath D z o).choose
  have hP := (A.unique_directedPath D z o).choose_spec.1
  obtain ⟨h2P, hc₂, harc₂, _⟩ := pathZeroOneFirstCycle_spec hn D
  obtain ⟨hmeet, _⟩ := isDirectedPathFromTo_zero_one_disjoint_rootCycle hn t.2 (P := P)
    ⟨hEq ▸ hP.1, hP.2.1.trans (congrArg some hz0.symm), hP.2.2.trans (congrArg some ho1.symm)⟩
  obtain ⟨q, ⟨hq_act, hq_cyc⟩, -⟩ :=
    existsUnique_subtreeCycle_adj hnd hroot (by rw [hEq]; exact harc₂.adj hc₂)
  have hqc₁ : q = c₁ := by
    have hz_q : c₁.label ∈ PaperLib.Order.RoseTree.preorder q := hz1 ▸
      mem_preorder_of_mem_localCycleVertices
        (mem_subtreeCycle_iff.mp (mem_of_mem_cycleEdges hq_cyc).1)
    obtain ⟨d, hd, hqd⟩ := List.mem_flatMap.mp ((List.mem_cons.mp
      (subtrees_def t.1 ▸ (isActiveSubtree_iff.mp hq_act).1)).resolve_left fun hq ↦
        D.isLoopless.ne_of_adj (harc₂.adj hc₂) ((hmeet _ (List.getElem_mem
          (Nat.lt_of_lt_of_le (by decide) h2P)) (hq ▸ (mem_of_mem_cycleEdges hq_cyc).2)).trans
          hz0).symm)
    have hdc : d = c₁ := by_contra fun hne ↦ disjoint_preorder_of_mem_children hnd hd
      (hcs ▸ List.mem_cons_self) hne (preorder_subset_of_mem_subtrees hqd hz_q)
      (PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl))
    rw [hdc, subtrees_def] at hqd; by_contra hne
    obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp ((List.mem_cons.mp hqd).resolve_left hne)
    exact (List.nodup_cons.mp (PaperLib.Order.RoseTree.preorder_def c₁ ▸
      nodup_preorder_of_mem_subtrees hnd hc₁_sub)).1
      (List.mem_flatMap.mpr ⟨e, he, preorder_subset_of_mem_subtrees hqe hz_q⟩)
  exact corr_lem1 D.2 hc₂ (isSimpleCycle_coe.mpr (hEq ▸ isDirectedCycle_subtreeCycle hnd hroot
    hc₁_act)) harc₂ (hqc₁ ▸ (mem_cycleEdges_of_cycleHasArc rfl).mp hq_cyc)

private lemma subtreeCycle_notMem_pair {n : ℕ} {t c₁ c e : Order.RoseTree (Fin (n + 1))}
    {cs : List (Order.RoseTree (Fin (n + 1)))}
    (hnd : (PaperLib.Order.RoseTree.preorder t).Nodup) (hroot : t.label = 0)
    (hcs : t.children = c₁ :: cs) (hc : c ∈ t.children) (he : e ∈ subtrees c)
    (ht_act : IsActiveSubtree t t) (hc₁_act : IsActiveSubtree t c₁)
    (he_act : IsActiveSubtree t e) (hcases : (c = c₁ ∧ e ≠ c₁) ∨ c ∈ cs) :
    (subtreeCycle e : Cycle (Fin n)) ∉
      ({(subtreeCycle t : Cycle (Fin n)), (subtreeCycle c₁ : Cycle (Fin n))} : Finset _) := by
  rw [Finset.mem_insert, Finset.mem_singleton]; rintro (heq | heq)
  · exact subtreeCycle_coe_ne hnd hroot he_act ht_act (ne_parent_of_mem_subtrees_child hc he) heq
  · refine subtreeCycle_coe_ne hnd hroot he_act hc₁_act (fun h ↦ hcases.elim (·.2 h) fun hc_cs ↦
      ?_) heq
    have hnd_ch := nodup_children_map_label hnd
    rw [hcs, List.map_cons, List.nodup_cons, List.nodup_cons] at hnd_ch
    have hdc : c ≠ c₁ := fun hEqd ↦ hnd_ch.2.1 (hEqd ▸ List.mem_map_of_mem hc_cs)
    exact disjoint_preorder_of_mem_children hnd hc (hcs ▸ List.mem_cons_self) hdc
      (preorder_subset_of_mem_subtrees he
        (h ▸ PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl)))
      (PaperLib.Order.RoseTree.mem_preorder_iff.mpr (.inl rfl))

/-- Left-inverse identity: if `treeToDigraph t.1 = D.1`, then `digraphToTree hn D = t.1`. -/
theorem digraphToTree_treeToDigraph {n : ℕ} (hn : 2 ≤ n) {t : LabeledPlaneTreeWithTwo n}
    {D : A n} (hEq : treeToDigraph t.1 = D.1) : digraphToTree hn D = t.1 := by
  have ht := t.2.isLabeledPlaneTree; have hnd := ht.nodup_preorder; have hroot := ht.label_eq
  obtain ⟨c₁, cs, hcs, hc₁_lbl⟩ := ht.exists_children_cons
  obtain ⟨_, _, hcs', h2c₁⟩ := (isLabeledPlaneTreeWithTwo_iff.mp t.2).2
  obtain ⟨rfl, rfl⟩ := List.cons.inj (hcs.symm.trans hcs')
  let z : Fin n := ⟨0, by omega⟩
  have hz1 : c₁.label = z.succ := hc₁_lbl.trans (Fin.ext (by simp [z]; omega))
  have hc₁_sub := mem_subtrees_of_mem_children (mem_subtrees_self t.1) (hcs ▸ List.mem_cons_self)
  have hc₁_act : IsActiveSubtree t.1 c₁ := isActiveSubtree_iff.mpr ⟨hc₁_sub, .inr
    ⟨hz1 ▸ Fin.succ_ne_zero z, List.length_pos_of_ne_nil fun hch ↦ by
      rw [PaperLib.Order.RoseTree.preorder_def, hch, List.flatMap_nil, List.mem_singleton,
        hc₁_lbl] at h2c₁
      exact absurd (Fin.val_eq_of_eq h2c₁) (by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 1),
        Nat.mod_eq_of_lt (by omega : 1 < n + 1)])⟩⟩
  have hc₁_cyc := isSimpleCycle_coe.mpr (hEq ▸ isDirectedCycle_subtreeCycle hnd hroot hc₁_act)
  have hz_c₁ := mem_subtreeCycle_self hc₁_act hz1
  have hpath_c₁ := pathZeroOneFirstCycle_eq_firstChild hn hEq hcs hc₁_sub hc₁_act hz1
  rcases hcs_case : cs with _ | ⟨d₀, ds⟩
  · have hcard := (card_cyclesThrough_eq_one_or_two D z).resolve_right fun h2 ↦ by
      obtain ⟨p, hp, ⟨d, hd, hdl⟩, hp0⟩ := ((outDegree_treeToDigraph_eq_two_iff hnd hroot z).mp
        (hEq ▸ card_cyclesThrough_eq_outDegree D z ▸ h2)).2
      rw [eq_of_mem_subtrees_of_label_eq hnd (mem_subtrees_of_mem_children hp hd) hc₁_sub
        (hdl.trans hz1.symm)] at hd
      rcases eq_or_ne p t.1 with rfl | hpt
      · have hlen := hp0 hroot; simp [hcs, hcs_case] at hlen
      · obtain ⟨e, he, hpe⟩ :=
          List.mem_flatMap.mp ((List.mem_cons.mp (subtrees_def t.1 ▸ hp)).resolve_left hpt)
        exact ne_parent_of_mem_subtrees_child hd
          ((List.mem_singleton.mp (by simpa [hcs, hcs_case] using he)) ▸ hpe) rfl
    rw [digraphToTree_eq_of_card_eq_one hn D hc₁_cyc hz_c₁ hcard,
      buildSubtree_eq_of_subtree hnd hroot hEq c₁ hc₁_act hz1 _ fun e _ he_act hed ↦ by
        rw [Finset.mem_singleton]; exact subtreeCycle_coe_ne hnd hroot he_act hc₁_act hed]
    exact (roseTree_eq_node_of_label_children hroot (by rw [hcs, hcs_case])).symm
  · have ht_act : IsActiveSubtree t.1 t.1 :=
      isActiveSubtree_iff.mpr ⟨mem_subtrees_self t.1, .inl ⟨hroot, by rw [hcs, hcs_case]; simp⟩⟩
    obtain ⟨_, hz_t, htail_t⟩ := cycleFrom_subtreeCycle_of_map_eq hnd hroot hEq ht_act (by
      rw [map_succ_subtreeCycle hnd hroot (mem_subtrees_self t.1), hroot, hcs,
        localCycleVertices_false_zero, ite_eq_left_iff.mpr (fun h ↦ by simp [hcs_case] at h),
        List.map_cons, hz1] :
        (subtreeCycle t.1).map Fin.succ = z.succ :: cs.map Order.RoseTree.label)
    have hsec : secondCycle D (pathZeroOneFirstCycle hn D) z =
        some (subtreeCycle t.1 : Cycle (Fin n)) := hpath_c₁ ▸ (secondCycle_eq_some_iff D hc₁_cyc
      hz_c₁).mpr ⟨isSimpleCycle_coe.mpr (hEq ▸ isDirectedCycle_subtreeCycle hnd hroot ht_act),
        hz_t, subtreeCycle_coe_ne hnd hroot ht_act hc₁_act fun h ↦ by
          have h01 := congrArg Order.RoseTree.label h; rw [hroot, hc₁_lbl] at h01
          exact Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]) h01⟩
    rw [digraphToTree_eq_of_card_eq_two hn D hsec, hpath_c₁,
      buildSubtree_eq_of_subtree hnd hroot hEq c₁ hc₁_act hz1 _
        fun e he he_act hed ↦ subtreeCycle_notMem_pair hnd hroot hcs (hcs ▸ List.mem_cons_self)
          he ht_act hc₁_act he_act (.inl ⟨rfl, hed⟩),
      list_map_eq_of_map_succ htail_t fun w _ d hd hdw ↦ expandChild_eq_of_child_aux hnd hroot
        hEq ht_act (hcs ▸ List.mem_cons_of_mem _ hd) hdw _ (fun e he he_act ↦
          subtreeCycle_notMem_pair hnd hroot hcs (hcs ▸ List.mem_cons_of_mem _ hd) he ht_act
            hc₁_act he_act (.inr hd))
        (fun hd_act ↦ buildSubtree_eq_of_subtree hnd hroot hEq d hd_act hdw)]
    exact (roseTree_eq_node_of_label_children hroot hcs).symm

/-- **Inverse lemma (`lemma:inverse`, `main.tex:389-450`)**: every `D : A n` (`2 ≤ n`) comes
from a unique tree `t : LabeledPlaneTreeWithTwo n`. -/
theorem lemma_inverse {n : ℕ} (hn : 2 ≤ n) (D : A n) :
    ∃! t : LabeledPlaneTreeWithTwo n, treeToDigraph t.1 = D.1 :=
  ⟨⟨digraphToTree hn D, digraphToTree_mem_L' hn D⟩, treeToDigraph_digraphToTree hn D,
    fun _ ht ↦ Subtype.ext (digraphToTree_treeToDigraph hn ht).symm⟩

/-- Explicit bijection `L'_n ≃ A_n` for `2 ≤ n` (`main.tex:450`). -/
noncomputable def equivLabeledPlaneTreeWithTwoToA {n : ℕ} (hn : 2 ≤ n) :
    LabeledPlaneTreeWithTwo n ≃ A n where
  toFun t := ⟨treeToDigraph t.1, lemma_straight hn t⟩
  invFun D := ⟨digraphToTree hn D, digraphToTree_mem_L' hn D⟩
  left_inv _ := Subtype.ext (digraphToTree_treeToDigraph hn rfl)
  right_inv D := Subtype.ext (treeToDigraph_digraphToTree hn D)

/-- Underlying digraph of `equivLabeledPlaneTreeWithTwoToA hn t`. -/
@[simp]
theorem equivLabeledPlaneTreeWithTwoToA_apply_coe {n : ℕ} (hn : 2 ≤ n)
    (t : LabeledPlaneTreeWithTwo n) :
    (equivLabeledPlaneTreeWithTwoToA hn t).1 = treeToDigraph t.1 := by rfl

/-- Underlying tree of `(equivLabeledPlaneTreeWithTwoToA hn).symm D`. -/
@[simp]
theorem equivLabeledPlaneTreeWithTwoToA_symm_apply {n : ℕ} (hn : 2 ≤ n) (D : A n) :
    ((equivLabeledPlaneTreeWithTwoToA hn).symm D).1 = digraphToTree hn D := by rfl

/-- `|A_n| = |L'_n|` for `2 ≤ n`. -/
theorem card_A_eq_card_labeledPlaneTreeWithTwo {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (A n) = Fintype.card (LabeledPlaneTreeWithTwo n) :=
  Fintype.card_congr (equivLabeledPlaneTreeWithTwoToA hn).symm

/-- Section 2 proof of **Theorem 1 (`th:main`, `main.tex:80-83, 311`)**:
`2 * |A_n| = (n - 1)! * C_n` for `2 ≤ n`. -/
theorem two_mul_card_A_eq_of_trees {n : ℕ} (hn : 2 ≤ n) :
    2 * Fintype.card (A n) = (n - 1).factorial * catalan n := by
  rw [card_A_eq_card_labeledPlaneTreeWithTwo hn, two_mul_card_labeledPlaneTreeWithTwo hn]

/-- Exact integer-division form of **Theorem 1 (`th:main`)**:
`|A_n| = ((n - 1)! * C_n) / 2` for `2 ≤ n`. -/
theorem card_A_eq_div_two_of_trees {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (A n) = ((n - 1).factorial * catalan n) / 2 := by
  rw [← two_mul_card_A_eq_of_trees hn, Nat.mul_div_right _ (by decide)]

/-- Rational form of **Theorem 1 (`th:main`)**: `|A_n| = (1/2) * (n - 1)! * C_n` for `2 ≤ n`. -/
theorem card_A_cast_rat_eq_of_trees {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card (A n) : ℚ) = (1 / 2 : ℚ) * ((n - 1).factorial : ℚ) * (catalan n : ℚ) := by
  have : (2 : ℚ) * (Fintype.card (A n) : ℚ) = ((n - 1).factorial : ℚ) * (catalan n : ℚ) :=
    by exact_mod_cast two_mul_card_A_eq_of_trees hn
  linarith

/-- Concrete `A 2` witness: `treeToDigraph twoVertexChain.1 = Digraph.directedCycle 2`. -/
theorem treeToDigraph_twoVertexChain :
    treeToDigraph twoVertexChain.1 = Digraph.directedCycle 2 := by
  have h2 := two_mul_card_labeledPlaneTreeWithTwo (by decide : 2 ≤ 2)
  rw [catalan_two] at h2; norm_num at h2
  let r₂ : Order.RoseTree (Fin 3) := .node 0 [.node 1 [.node 2 []]]
  have hr₂ : IsLabeledPlaneTreeWithTwo 2 r₂ := by
    rw [isLabeledPlaneTreeWithTwo_iff, isLabeledPlaneTree_iff]
    refine ⟨⟨by simp [r₂, Order.RoseTree.size_node], ?_, rfl, _, [], rfl, rfl⟩, _, [], rfl, ?_⟩ <;>
      simp [r₂, PaperLib.Order.RoseTree.preorder_node]
  rw [congrArg Subtype.val (@Subsingleton.elim _
    (Fintype.card_le_one_iff_subsingleton.mp (by omega)) twoVertexChain ⟨r₂, hr₂⟩)]
  ext u w; simp only [treeToDigraph_adj, Digraph.directedCycle_adj, mem_nodeCycleArcs_iff, r₂,
    subtrees_node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Order.RoseTree.label_node,
    Order.RoseTree.children_node, mem_localCycleArcs_iff]
  fin_cases u <;> fin_cases w <;> simp

/-- Forward bijection evaluates `twoVertexChain` to `Digraph.directedCycle 2`. -/
theorem equivLabeledPlaneTreeWithTwoToA_twoVertexChain :
    (equivLabeledPlaneTreeWithTwoToA (by decide : 2 ≤ 2) twoVertexChain).1 =
      Digraph.directedCycle 2 := treeToDigraph_twoVertexChain

/-- Inverse bijection sends `Digraph.directedCycle 2` back to `twoVertexChain`. -/
theorem equivLabeledPlaneTreeWithTwoToA_symm_directedCycle_two :
    ((equivLabeledPlaneTreeWithTwoToA (by decide : 2 ≤ 2)).symm ⟨Digraph.directedCycle 2,
      treeToDigraph_twoVertexChain ▸ lemma_straight (by decide : 2 ≤ 2) twoVertexChain⟩).1 =
      twoVertexChain.1 :=
  (equivLabeledPlaneTreeWithTwoToA_symm_apply _ _).trans
    (digraphToTree_treeToDigraph (by decide : 2 ≤ 2) treeToDigraph_twoVertexChain)

end InverseAndTheorem1

end Papers.arxiv_2104_10734

end
