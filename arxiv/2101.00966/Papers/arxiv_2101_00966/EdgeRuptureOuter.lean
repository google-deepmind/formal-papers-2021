module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00966.EdgeRuptureSurgery

/-!
# Surviving Outer Cycle After Edge Rupture (`arXiv:2101.00966v2`, §2.3)

Constructs the surviving outer boundary cycle `RuptureSite.outerVertList` on `S.VertSet`, proves
its length identity and `3 ≤ S.outerVertList.length`, classifies each consecutive step of
`outerVertList` against `S.𝒢.outer`, and establishes `ChenYuPlanar.IsSimpleCycle`.

## Main declarations

* `RuptureSite.outerVertList`: surviving outer boundary vertices in cyclic order.
* `RuptureSite.outerVertList_length_add`, `RuptureSite.three_le_outerVertList_length`:
  length relation and lower bound `≥ 3`.
* `RuptureSite.outerVertList_step_cases`: step-by-step alignment with `S.𝒢.outer`.
* `RuptureSite.outerVertList_isSimpleCycle`: simplicity of `S.outerVertList` in `S.graph`.

## Source correspondence

- `manuscript.tex:647-670` (Definition 7 `rupdef2`): surviving boundary cycle `outerVertList`.
- `manuscript.tex:721-733` (Theorem 1 `closelemma`): outer cycle preservation.
-/

public section

namespace Papers.arxiv_2101_00966

open SimpleGraph

/-! ### 1. List Rotation and Filtered Cycle Helpers -/

section ListFilterCycle

private lemma list_getElem_eq_of_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma list_getElem_congr {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂)
    {i : ℕ} (h1 : i < L₁.length) (h2 : i < L₂.length) : L₁[i]'h1 = L₂[i]'h2 := by
  subst hL; rfl

private lemma isRotated_filter {α : Type*} (p : α → Bool) :
    ∀ {L₁ L₂ : List α}, L₁ ~r L₂ → L₁.filter p ~r L₂.filter p := by
  intro L₁ L₂ hrot
  rw [List.isRotated_iff_mod] at hrot
  rcases hrot with ⟨k, hk_le, rfl⟩
  have hsplit : ∃ pfx sfx : List α, L₁ = pfx ++ sfx ∧ L₁.rotate k = sfx ++ pfx :=
    ⟨L₁.take k, L₁.drop k, (List.take_append_drop k L₁).symm,
      List.rotate_eq_drop_append_take hk_le⟩
  rcases hsplit with ⟨pfx, sfx, hL1, hrotk⟩
  rw [hrotk, List.filter_append]
  conv_lhs => rw [hL1, List.filter_append]
  refine List.isRotated_iff_mod.mpr ⟨(pfx.filter p).length, by simp, ?_⟩
  rw [List.rotate_eq_drop_append_take (by simp), List.drop_left, List.take_left]

private lemma nodup_isRotated_succ_eq {α : Type*} {A B : List α} (hnd : A.Nodup)
    (hrot : A ~r B) {a b : α} {t : List α} (hB : B = a :: b :: t) {i : ℕ} (hi : i < A.length)
    (ha : A[i] = a) :
    A[(i + 1) % A.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) = b := by
  have hlenA : 0 < A.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  rw [List.isRotated_iff_mod] at hrot
  rcases hrot with ⟨k, _, hk⟩
  subst hk
  have hlenR : (A.rotate k).length = A.length := List.length_rotate A k
  have hlenB : 2 ≤ (A.rotate k).length := by rw [hB]; simp
  have hB0 : (A.rotate k)[0]'(by omega) = a := by
    rw [list_getElem_congr hB (by omega) (by simp), List.getElem_cons_zero]
  have hB1 : (A.rotate k)[1]'(by omega) = b := by
    rw [list_getElem_congr hB (by omega) (by simp), List.getElem_cons_succ, List.getElem_cons_zero]
  have hA_k0 : A[k % A.length]'(Nat.mod_lt _ hlenA) = a := by
    simpa [List.getElem_rotate, Nat.zero_add] using hB0
  have hA_k1 : A[(1 + k) % A.length]'(Nat.mod_lt _ hlenA) = b := by
    simpa [List.getElem_rotate] using hB1
  have hik : i = k % A.length :=
    (List.Nodup.getElem_inj_iff hnd).mp (ha.trans hA_k0.symm)
  have hmod : (i + 1) % A.length = (1 + k) % A.length := by
    rw [hik, Nat.mod_add_mod]; congr 1; omega
  exact (list_getElem_eq_of_eq _ (Nat.mod_lt _ hlenA) hmod).trans hA_k1

private lemma countP_eq_card_filter {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (q : α → Bool) : (L.filter q).length = (L.toFinset.filter fun x ↦ q x = true).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter q)]
  congr 1; ext x; simp

end ListFilterCycle

/-! ### 2. Surviving Outer Cycle `outerVertList` -/

namespace RuptureSite

variable (S : RuptureSite)

/-- Surviving outer-boundary vertices of `S.𝒢.outer` in cyclic order. -/
def outerVertList : List S.VertSet :=
  S.𝒢.outer.filterMap fun w ↦ if h : w ≠ S.d.fst ∧ w ≠ S.d.snd then some ⟨w, h⟩ else none

theorem outerVertList_map_val :
    S.outerVertList.map Subtype.val =
      S.𝒢.outer.filter (fun w ↦ decide (w ≠ S.d.fst ∧ w ≠ S.d.snd)) := by
  rw [outerVertList]
  induction S.𝒢.outer with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons, List.filter_cons]
    by_cases h : a ≠ S.d.fst ∧ a ≠ S.d.snd
    · have hd : decide (a ≠ S.d.fst ∧ a ≠ S.d.snd) = true := decide_eq_true h
      rw [dite_eq_left_of_eq_true (eq_true h), hd]
      exact congrArg (a :: ·) ih
    · have hd : decide (a ≠ S.d.fst ∧ a ≠ S.d.snd) = false := decide_eq_false h
      rw [dite_eq_right_of_eq_false (eq_false h), hd]
      exact ih

theorem outerVertList_nodup : S.outerVertList.Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  rw [S.outerVertList_map_val]
  exact S.𝒢.outerCycle.1.filter _

theorem mem_outerVertList_iff (w : S.VertSet) : w ∈ S.outerVertList ↔ w.1 ∈ S.𝒢.outer := by
  rw [← List.mem_map_of_injective Subtype.val_injective, S.outerVertList_map_val, List.mem_filter]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [w.2.1, w.2.2]⟩⟩

theorem outerVertList_length_add :
    S.outerVertList.length + (if S.d.fst ∈ S.𝒢.outer then 1 else 0) +
      (if S.d.snd ∈ S.𝒢.outer then 1 else 0) = S.𝒢.outer.length := by
  classical
  have hnd := S.𝒢.outerCycle.1
  let p : S.𝒢.verts → Bool := fun w ↦ decide (w ≠ S.d.fst ∧ w ≠ S.d.snd)
  have hmap : S.outerVertList.length = (S.𝒢.outer.filter p).length := by
    have h := congrArg List.length S.outerVertList_map_val
    simpa only [List.length_map] using h
  have hnot_p : ∀ w, decide (¬p w = true) = !p w := fun w ↦ by cases p w <;> rfl
  have hpart := S.𝒢.outer.length_eq_countP_add_countP p
  simp_rw [List.countP_eq_length_filter, hnot_p, countP_eq_card_filter hnd] at hpart
  have hcard : (S.𝒢.outer.toFinset.filter fun x ↦ (!p x) = true).card =
      (if S.d.fst ∈ S.𝒢.outer then 1 else 0) + (if S.d.snd ∈ S.𝒢.outer then 1 else 0) := by
    let A : Finset S.𝒢.verts :=
      (if S.d.fst ∈ S.𝒢.outer then {S.d.fst} else ∅) ∪
      (if S.d.snd ∈ S.𝒢.outer then {S.d.snd} else ∅)
    have hset : S.𝒢.outer.toFinset.filter (fun x ↦ (!p x) = true) = A := by
      ext x
      simp only [A, p, Finset.mem_filter, List.mem_toFinset, Bool.not_eq_true',
        decide_eq_false_iff_not, not_and, not_not, Finset.mem_union]
      constructor
      · rintro ⟨hx, hnot⟩
        by_cases h1 : x = S.d.fst
        · left; subst h1; simp [hx]
        · right; have h2 := hnot h1; subst h2; simp [hx]
      · rintro (h1 | h2)
        · split_ifs at h1 with hm
          · rw [Finset.mem_singleton] at h1; exact ⟨h1 ▸ hm, fun hne ↦ (hne h1).elim⟩
          · exact (Finset.notMem_empty _ h1).elim
        · split_ifs at h2 with hm
          · rw [Finset.mem_singleton] at h2; exact ⟨h2 ▸ hm, fun _ ↦ h2⟩
          · exact (Finset.notMem_empty _ h2).elim
    rw [hset, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · by_cases h1 : S.d.fst ∈ S.𝒢.outer <;> by_cases h2 : S.d.snd ∈ S.𝒢.outer <;>
        simp [h1, h2, S.d.adj.ne]
  rw [hmap, countP_eq_card_filter hnd]
  omega

theorem three_le_outerVertList_length : 3 ≤ S.outerVertList.length := by
  classical
  have hlen := (((isRupturable_def _ _).mp S.rupturable).2.2.2 S.d rfl).2.2.2
  have hadd := S.outerVertList_length_add
  change _ ≤ S.𝒢.outer.length at hlen
  have hbd1 : S.𝒢.isBoundaryVertex S.d.fst ↔ S.d.fst ∈ S.𝒢.outer :=
    S.𝒢.isBoundaryVertex_def _
  have hbd2 : S.𝒢.isBoundaryVertex S.d.snd ↔ S.d.snd ∈ S.𝒢.outer :=
    S.𝒢.isBoundaryVertex_def _
  simp only [hbd1, hbd2] at hlen
  omega

private lemma d_not_outerFace : Quotient.mk _ S.d ≠ S.𝒢.outerFace := by
  intro heq
  have hmem := S.rupturable.notMem_cycleEdgeSet_outer
  obtain ⟨i, hi⟩ := (S.𝒢.eq_outerFace_iff S.d).mp heq
  have hcd := congrArg (fun x : S.𝒢.G.Dart ↦ s(x.fst, x.snd)) hi
  rw [cycleDart_def] at hcd
  dsimp only at hcd
  exact hmem ⟨i.1, i.2, hcd⟩

private lemma d_symm_not_outerFace : Quotient.mk _ S.d.symm ≠ S.𝒢.outerFace := by
  intro heq
  have hmem := S.rupturable.notMem_cycleEdgeSet_outer
  obtain ⟨i, hi⟩ := (S.𝒢.eq_outerFace_iff S.d.symm).mp heq
  have hcd := congrArg (fun x : S.𝒢.G.Dart ↦ s(x.fst, x.snd)) hi
  rw [cycleDart_def] at hcd
  change s(S.d.snd, S.d.fst) = s(S.𝒢.outer[i.1], S.𝒢.outer[(i.1 + 1) % S.𝒢.outer.length]'
    (Nat.mod_lt _ S.𝒢.outerCycle.length_pos)) at hcd
  exact hmem ⟨i.1, i.2, Sym2.eq_swap.trans hcd⟩

private lemma outer_step_u0 (hu : S.d.fst ∈ S.𝒢.outer) :
    ∃ (i j : Fin S.𝒢.outer.length), (i.1 + 1) % S.𝒢.outer.length = j.1 ∧
      S.𝒢.outer[i.1] = S.u2'.1 ∧ S.𝒢.outer[j.1] = S.d.fst ∧
      S.𝒢.outer[(j.1 + 1) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) =
        S.u1'.1 := by
  obtain ⟨i, j, hij, hci, hcj⟩ :=
    outer_neighbors_of_dart hu S.d_not_outerFace S.d_symm_not_outerFace
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) hci
    simpa only [cycleDart_def, S.u2'_val] using h
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) hcj
    rw [cycleDart_def] at h
    simpa only [show (S.𝒢.M.rot⁻¹ S.d).fst = S.d.fst from
      by simpa using (S.𝒢.M.rot_fst (S.𝒢.M.rot⁻¹ S.d)).symm] using h
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) hcj
    simpa only [cycleDart_def, S.u1'_val, u1OfDart_def] using h

private lemma outer_step_v0 (hv : S.d.snd ∈ S.𝒢.outer) :
    ∃ (i j : Fin S.𝒢.outer.length), (i.1 + 1) % S.𝒢.outer.length = j.1 ∧
      S.𝒢.outer[i.1] = S.v1'.1 ∧ S.𝒢.outer[j.1] = S.d.snd ∧
      S.𝒢.outer[(j.1 + 1) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) =
        S.v2'.1 := by
  obtain ⟨i, j, hij, hci, hcj⟩ :=
    outer_neighbors_of_dart (e₀ := S.d.symm) hv S.d_symm_not_outerFace
      (by simpa only [Dart.symm_symm] using S.d_not_outerFace)
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) hci
    simpa only [cycleDart_def, S.v1'_val, v1OfDart_def, u2OfDart_def] using h
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) hcj
    rw [cycleDart_def] at h
    simpa only [show (S.𝒢.M.rot⁻¹ S.d.symm).fst = S.d.snd from
      by simpa using (S.𝒢.M.rot_fst (S.𝒢.M.rot⁻¹ S.d.symm)).symm] using h
  · have h := congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) hcj
    simpa only [cycleDart_def, S.v2'_val, v2OfDart_def] using h

private lemma outer_next_surv_of_not_surv {k : Fin S.𝒢.outer.length}
    (hk : S.𝒢.outer[k.1] = S.d.fst ∨ S.𝒢.outer[k.1] = S.d.snd) :
    let k1 : Fin S.𝒢.outer.length :=
      ⟨(k.1 + 1) % S.𝒢.outer.length, Nat.mod_lt _ S.𝒢.outerCycle.length_pos⟩
    S.𝒢.outer[k1.1] ≠ S.d.fst ∧ S.𝒢.outer[k1.1] ≠ S.d.snd := by
  intro k1
  have hadj := S.𝒢.outerCycle.2.2 k.1 k.2
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rcases hk with hk0 | hk0
    · exact hadj.ne (hk0.trans h1.symm)
    · exact S.rupturable.notMem_cycleEdgeSet_outer ⟨k.1, k.2, by rw [hk0, h1, Sym2.eq_swap]⟩
  · rcases hk with hk0 | hk0
    · exact S.rupturable.notMem_cycleEdgeSet_outer ⟨k.1, k.2, by rw [hk0, h2]⟩
    · exact hadj.ne (hk0.trans h2.symm)

private lemma mod_succ_inj {n x y : ℕ} (hx : x < n) (hy : y < n)
    (heq : (x + 1) % n = (y + 1) % n) : x = y := by
  by_cases hx1 : x + 1 = n <;> by_cases hy1 : y + 1 = n
  · omega
  · rw [hx1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [hy1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega

/-- Classifies each consecutive step `(a, b)` of `S.outerVertList` into either a surviving outer
edge `(a, b)` or a boundary smoothing bypass around `u₀` (`u₂ → u₀ → u₁`) or `v₀`
(`v₁ → v₀ → v₂`). -/
theorem outerVertList_step_cases (idx : Fin S.outerVertList.length) :
    let a := S.outerVertList[idx.1]
    let b := S.outerVertList[(idx.1 + 1) % S.outerVertList.length]'(Nat.mod_lt _
      (by have := S.three_le_outerVertList_length; omega))
    ∃ k : Fin S.𝒢.outer.length,
      S.𝒢.outer[k.1] = a.1 ∧
      let k1 : Fin S.𝒢.outer.length :=
        ⟨(k.1 + 1) % S.𝒢.outer.length, Nat.mod_lt _ S.𝒢.outerCycle.length_pos⟩
      (S.𝒢.outer[k1.1] = b.1 ∧ S.𝒢.G.Adj a.1 b.1) ∨
      (S.𝒢.outer[k1.1] = S.d.fst ∧ a = S.u2' ∧ b = S.u1' ∧
        S.𝒢.outer[(k.1 + 2) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) =
          b.1) ∨
      (S.𝒢.outer[k1.1] = S.d.snd ∧ a = S.v1' ∧ b = S.v2' ∧
        S.𝒢.outer[(k.1 + 2) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) =
          b.1) := by
  intro a b
  have ha_mem : a.1 ∈ S.𝒢.outer := (S.mem_outerVertList_iff a).mp (List.getElem_mem idx.2)
  obtain ⟨k0, hk0, hka⟩ := List.mem_iff_getElem.mp ha_mem
  let k : Fin S.𝒢.outer.length := ⟨k0, hk0⟩
  let k1 : Fin S.𝒢.outer.length :=
    ⟨(k.1 + 1) % S.𝒢.outer.length, Nat.mod_lt _ S.𝒢.outerCycle.length_pos⟩
  refine ⟨k, hka, ?_⟩
  let p : S.𝒢.verts → Bool := fun w ↦ decide (w ≠ S.d.fst ∧ w ≠ S.d.snd)
  have hrot0 : S.𝒢.outer ~r S.𝒢.outer.rotate k0 :=
    List.isRotated_iff_mod.mpr ⟨k0, hk0.le, rfl⟩
  have hrot_out : (S.𝒢.outer.rotate k0).filter p ~r S.outerVertList.map Subtype.val := by
    rw [S.outerVertList_map_val]
    exact isRotated_filter p hrot0.symm
  have hmap_nd : (S.outerVertList.map Subtype.val).Nodup :=
    S.outerVertList_nodup.map Subtype.val_injective
  have hlen3 : 3 ≤ S.𝒢.outer.length := S.outer_length_ge_three
  have hlen_out : (S.𝒢.outer.rotate k0).length = S.𝒢.outer.length := List.length_rotate _ _
  have hr0 : (S.𝒢.outer.rotate k0)[0]'(by omega) = a.1 := by
    rw [List.getElem_rotate]
    exact (list_getElem_eq_of_eq _ hk0 (by rw [Nat.zero_add, Nat.mod_eq_of_lt hk0])).trans hka
  have hr1 : (S.𝒢.outer.rotate k0)[1]'(by omega) = S.𝒢.outer[k1.1] := by
    rw [List.getElem_rotate]
    exact list_getElem_eq_of_eq _ k1.2 (by simp [k1, k, Nat.add_comm])
  have hr2 : (S.𝒢.outer.rotate k0)[2]'(by omega) =
      S.𝒢.outer[(k.1 + 2) % S.𝒢.outer.length]'(Nat.mod_lt _ S.𝒢.outerCycle.length_pos) := by
    rw [List.getElem_rotate]
    exact list_getElem_eq_of_eq _ _ (by simp [k, Nat.add_comm])
  have hpa : p a.1 = true := by simp [p, a.2.1, a.2.2]
  have hr_cons : ∃ x y rest, S.𝒢.outer.rotate k0 = x :: y :: rest ∧ x = a.1 ∧
      y = S.𝒢.outer[k1.1] := by
    cases hR : S.𝒢.outer.rotate k0 with
    | nil => rw [hR] at hlen_out; simp at hlen_out; omega
    | cons x t =>
      cases ht : t with
      | nil => rw [hR, ht] at hlen_out; simp at hlen_out; omega
      | cons y rest =>
        refine ⟨x, y, rest, rfl, ?_, ?_⟩
        · simpa [hR] using hr0
        · simpa [hR, ht] using hr1
  rcases hr_cons with ⟨x, y, rest, hR_eq, rfl, rfl⟩
  by_cases hpy : p (S.𝒢.outer[k1.1]) = true
  · have hf_eq : ((S.𝒢.outer.rotate k0).filter p) =
        a.1 :: S.𝒢.outer[k1.1] :: rest.filter p := by
      simp only [hR_eq, List.filter_cons, hpa, hpy, ↓reduceIte]
    have hid_val : (S.outerVertList.map Subtype.val)[idx.1]'(by simp) = a.1 := by simp [a]
    have hsucc := nodup_isRotated_succ_eq hmap_nd hrot_out.symm hf_eq (by simp) hid_val
    have hidx1 : (idx.1 + 1) % (S.outerVertList.map Subtype.val).length =
        (idx.1 + 1) % S.outerVertList.length := by simp
    rw [List.getElem_map] at hsucc
    have hb_eq : S.𝒢.outer[k1.1] = b.1 := by
      simpa only [b, hidx1] using hsucc.symm
    exact Or.inl ⟨hb_eq, by rw [← hka, ← hb_eq]; exact S.𝒢.outerCycle.2.2 k.1 k.2⟩
  · have hy_not : S.𝒢.outer[k1.1] = S.d.fst ∨ S.𝒢.outer[k1.1] = S.d.snd := by
      simp only [p, decide_eq_true_eq, not_and, not_not] at hpy
      by_cases h1 : S.𝒢.outer[k1.1] = S.d.fst
      · exact Or.inl h1
      · exact Or.inr (hpy h1)
    have hrest_ne : rest ≠ [] := by
      intro hnil
      rw [hnil] at hR_eq
      have hlen_eq := congrArg List.length hR_eq
      rw [List.length_rotate] at hlen_eq
      rcases hy_not with hy0 | hy0
      · have h4 := S.outer_length_ge_four_of_fst (hy0 ▸ List.getElem_mem k1.2)
        simp at hlen_eq; omega
      · have h4 := S.outer_length_ge_four_of_snd (hy0 ▸ List.getElem_mem k1.2)
        simp at hlen_eq; omega
    cases hrest : rest with
    | nil => exact (hrest_ne hrest).elim
    | cons z tail =>
      have hz_eq : z = S.𝒢.outer[(k.1 + 2) % S.𝒢.outer.length]'
          (Nat.mod_lt _ S.𝒢.outerCycle.length_pos) := by
        simpa [hR_eq, hrest] using hr2
      have hnext := S.outer_next_surv_of_not_surv hy_not
      have hpz : p z = true := by
        have hk12 : (k1.1 + 1) % S.𝒢.outer.length = (k.1 + 2) % S.𝒢.outer.length := by
          dsimp [k1]; rw [Nat.mod_add_mod]
        simp only [p, decide_eq_true_eq, hz_eq]
        simpa only [hk12] using hnext
      have hpy_f : p S.𝒢.outer[k1.1] = false := Bool.eq_false_iff.mpr hpy
      have hf_eq : ((S.𝒢.outer.rotate k0).filter p) = a.1 :: z :: tail.filter p := by
        simp only [hR_eq, hrest, List.filter_cons, hpa, hpy_f, hpz, ↓reduceIte,
          Bool.false_eq_true]
      have hid_val : (S.outerVertList.map Subtype.val)[idx.1]'(by simp) = a.1 := by simp [a]
      have hsucc := nodup_isRotated_succ_eq hmap_nd hrot_out.symm hf_eq (by simp) hid_val
      have hb_eq : z = b.1 := by simpa [b] using hsucc.symm
      rcases hy_not with hy0 | hy0
      · obtain ⟨iu, ju, hiju, hiu, hju, hju1⟩ := S.outer_step_u0 (hy0 ▸ List.getElem_mem k1.2)
        have hj_eq : k1 = ju := Fin.ext ((List.Nodup.getElem_inj_iff S.𝒢.outerCycle.1).mp
          (hy0.trans hju.symm))
        have hi_eq : k = iu := Fin.ext (mod_succ_inj k.2 iu.2 (by
          change k1.1 = (iu.1 + 1) % S.𝒢.outer.length; rw [hj_eq, hiju]))
        have hkiu : k0 = iu.1 := congrArg Fin.val hi_eq
        have hk2_eq : (k.1 + 2) % S.𝒢.outer.length = (ju.1 + 1) % S.𝒢.outer.length := by
          have hk1_eq : (k.1 + 1) % S.𝒢.outer.length = k1.1 := rfl
          rw [show (k.1 + 2) % S.𝒢.outer.length =
              ((k.1 + 1) % S.𝒢.outer.length + 1) % S.𝒢.outer.length from
            (Nat.mod_add_mod (k.1 + 1) S.𝒢.outer.length 1).symm, hk1_eq, hj_eq]
        refine Or.inr (Or.inl ⟨hy0, Subtype.ext ?_, Subtype.ext ?_, hz_eq ▸ hb_eq⟩)
        · exact hka.symm.trans ((list_getElem_eq_of_eq hk0 iu.2 hkiu).trans hiu)
        · exact hb_eq.symm.trans (hz_eq.trans ((list_getElem_eq_of_eq _ _ hk2_eq).trans hju1))
      · obtain ⟨iv, jv, hijv, hiv, hjv, hjv1⟩ := S.outer_step_v0 (hy0 ▸ List.getElem_mem k1.2)
        have hj_eq : k1 = jv := Fin.ext ((List.Nodup.getElem_inj_iff S.𝒢.outerCycle.1).mp
          (hy0.trans hjv.symm))
        have hi_eq : k = iv := Fin.ext (mod_succ_inj k.2 iv.2 (by
          change k1.1 = (iv.1 + 1) % S.𝒢.outer.length; rw [hj_eq, hijv]))
        have hkiv : k0 = iv.1 := congrArg Fin.val hi_eq
        have hk2_eq : (k.1 + 2) % S.𝒢.outer.length = (jv.1 + 1) % S.𝒢.outer.length := by
          have hk1_eq : (k.1 + 1) % S.𝒢.outer.length = k1.1 := rfl
          rw [show (k.1 + 2) % S.𝒢.outer.length =
              ((k.1 + 1) % S.𝒢.outer.length + 1) % S.𝒢.outer.length from
            (Nat.mod_add_mod (k.1 + 1) S.𝒢.outer.length 1).symm, hk1_eq, hj_eq]
        refine Or.inr (Or.inr ⟨hy0, Subtype.ext ?_, Subtype.ext ?_, hz_eq ▸ hb_eq⟩)
        · exact hka.symm.trans ((list_getElem_eq_of_eq hk0 iv.2 hkiv).trans hiv)
        · exact hb_eq.symm.trans (hz_eq.trans ((list_getElem_eq_of_eq _ _ hk2_eq).trans hjv1))

theorem outerVertList_isSimpleCycle : ChenYuPlanar.IsSimpleCycle S.graph S.outerVertList := by
  refine ⟨S.outerVertList_nodup, S.three_le_outerVertList_length, fun i hi ↦ ?_⟩
  rcases S.outerVertList_step_cases ⟨i, hi⟩ with ⟨k, -, h1 | h2 | h3⟩
  · exact S.graph_adj_iff.mpr (Or.inl h1.2)
  · rcases h2 with ⟨-, hu2, hu1, -⟩
    rw [hu2, hu1]
    exact S.graph_adj_iff.mpr (Or.inr (Or.inl ⟨Sym2.eq_swap, S.u1'_ne_u2'.symm⟩))
  · rcases h3 with ⟨-, hv1, hv2, -⟩
    rw [hv1, hv2]
    exact S.graph_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, S.v1'_ne_v2'⟩))

end RuptureSite

end Papers.arxiv_2101_00966
