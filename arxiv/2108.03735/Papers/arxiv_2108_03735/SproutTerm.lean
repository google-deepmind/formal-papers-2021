module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Bohn, Christof Löding, "Constructing
   deterministic $\omega$-automata from examples by an extension of the RPNI algorithm",
   arXiv:2108.03735 (v1), https://arxiv.org/abs/2108.03735. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2108_03735.SproutInv

/-!
# Sprout: the main loop stops after polynomially many iterations

Potential argument: the sum over positive words of the (capped) position where they escape
strictly increases in every effective iteration.
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*}

/-- `w` escapes `T` at step `n`. -/
@[expose] def EscAt (T : TS (List α) α) (w : ℕ → α) (n : ℕ) : Prop :=
  ∃ p, T.reach w n = some p ∧ T.δ p (w n) = none

lemma EscAt.unique {T : TS (List α) α} {w : ℕ → α} {m n : ℕ} (hm : EscAt T w m) (hn : EscAt T w n) :
    m = n := by
  obtain ⟨p, h1, h2⟩ := hm
  obtain ⟨p', h1', h2'⟩ := hn
  rcases lt_trichotomy m n with h | h | h
  · have := TS.reach_eq_none_of_escape h1 h2 (n - (m + 1))
    rw [show m + 1 + (n - (m + 1)) = n by omega, h1'] at this; simp at this
  · exact h
  · have := TS.reach_eq_none_of_escape h1' h2' (m - (n + 1))
    rw [show n + 1 + (m - (n + 1)) = m by omega, h1] at this; simp at this

open Classical in
/-- Capped escape position (`K` if `w` never escapes). -/
@[expose] noncomputable def depth (K : ℕ) (T : TS (List α) α) (w : ℕ → α) : ℕ :=
  if h : ∃ n, EscAt T w n then min (Nat.find h) K else K

open Classical in
lemma depth_le (K : ℕ) (T : TS (List α) α) (w : ℕ → α) : depth K T w ≤ K := by
  unfold depth; split_ifs <;> simp

open Classical in
lemma depth_of_esc {K : ℕ} {T : TS (List α) α} {w : ℕ → α} {n : ℕ} (h : EscAt T w n) :
    depth K T w = min n K := by
  have hex : ∃ n, EscAt T w n := ⟨n, h⟩
  simp only [depth, hex, dite_true]
  congr 1
  exact (EscAt.unique (Nat.find_spec hex) h)

open Classical in
lemma depth_of_noesc {K : ℕ} {T : TS (List α) α} {w : ℕ → α} (h : ¬ ∃ n, EscAt T w n) :
    depth K T w = K := by simp [depth, h]

section Add
variable {T : TS (List α) α} {p : List α} {a : α} {q : List α}

/-- No escape of `T` up to step `m` ⇒ none of `T.addEdge p a q` at step `m`. -/
lemma not_escAt_addEdge (hu : T.δ p a = none) {w : ℕ → α} {m : ℕ}
    (h : ∀ j ≤ m, ¬ EscAt T w j) : ¬ EscAt (addEdge T p a q) w m := by
  rintro ⟨r, hr, hδ⟩
  have e : (addEdge T p a q).reach w m = T.reach w m := addEdge_reach T p a q w m fun k hk hhit =>
    h k hk.le ⟨p, hhit.1, hhit.2 ▸ hu⟩
  rw [e] at hr
  by_cases hc : r = p ∧ w m = a
  · simp [addEdge, hc] at hδ
  · simp only [addEdge, hc, ↓reduceIte] at hδ
    exact h m le_rfl ⟨r, hr, hδ⟩

lemma depth_mono (hu : T.δ p a = none) (K : ℕ) (w : ℕ → α) :
    depth K T w ≤ depth K (addEdge T p a q) w := by
  by_cases hex : ∃ n, EscAt T w n
  · obtain ⟨n, hn⟩ := hex
    rw [depth_of_esc hn]
    have hno : ∀ m < n, ¬ EscAt (addEdge T p a q) w m := fun m hm =>
      not_escAt_addEdge hu fun j hj hj' => by have := EscAt.unique hj' hn; omega
    by_cases hex' : ∃ n, EscAt (addEdge T p a q) w n
    · obtain ⟨n', hn'⟩ := hex'
      rw [depth_of_esc hn']
      have : n ≤ n' := by by_contra hlt; exact hno n' (by omega) hn'
      exact min_le_min_right _ this
    · rw [depth_of_noesc hex']; exact min_le_right _ _
  · rw [depth_of_noesc hex]
    have : ¬ ∃ n, EscAt (addEdge T p a q) w n := fun ⟨m, hm⟩ =>
      not_escAt_addEdge hu (fun j _ hj => hex ⟨j, hj⟩) hm
    rw [depth_of_noesc this]

/-- The word whose escape position is `n₀` at `(p, a)` strictly gains depth. -/
lemma depth_strict (hu : T.δ p a = none) {K n : ℕ} {w : ℕ → α} (hn : n < K)
    (hesc : T.reach w n = some p) (ha : w n = a) :
    depth K T w < depth K (addEdge T p a q) w := by
  have h0 : EscAt T w n := ⟨p, hesc, ha ▸ hu⟩
  rw [depth_of_esc h0, min_eq_left hn.le]
  have hno : ∀ m ≤ n, ¬ EscAt (addEdge T p a q) w m := by
    intro m hm
    rcases Nat.lt_or_ge m n with h | h
    · exact not_escAt_addEdge hu fun j hj hj' => by have := EscAt.unique hj' h0; omega
    · have hmn : m = n := le_antisymm hm h
      subst hmn
      rintro ⟨r, hr, hδ⟩
      have e : (addEdge T p a q).reach w m = T.reach w m :=
        addEdge_reach T p a q w m fun k hk hhit => by
          have := EscAt.unique ⟨p, hhit.1, hhit.2 ▸ hu⟩ h0; omega
      rw [e, hesc] at hr
      cases hr
      simp [addEdge, ha] at hδ
  by_cases hex' : ∃ n, EscAt (addEdge T p a q) w n
  · obtain ⟨n', hn'⟩ := hex'
    rw [depth_of_esc hn']
    have : n < n' := by by_contra hlt; exact hno n' (by omega) hn'
    exact lt_min this hn
  · rw [depth_of_noesc hex']; exact hn

end Add

variable [LinearOrder α]

/-- Potential: total capped escape position of the positive words. -/
@[expose] noncomputable def pot (S : Sample α) (K : ℕ) (T : TS (List α) α) : ℕ :=
  ∑ w ∈ S.pos_finite.toFinset, depth K T w

omit [LinearOrder α] in
lemma pot_le (S : Sample α) (K : ℕ) (T : TS (List α) α) :
    pot S K T ≤ S.pos_finite.toFinset.card * K := by
  unfold pot
  calc _ ≤ ∑ _w ∈ S.pos_finite.toFinset, K := Finset.sum_le_sum fun w _ => depth_le K T w
    _ = _ := by simp

omit [LinearOrder α] in
lemma pot_lt_addEdge {S : Sample α} {K : ℕ} {T : TS (List α) α} {p : List α} {a : α} {q : List α}
    (hu : T.δ p a = none) {w : ℕ → α} (hw : w ∈ S.pos) {n : ℕ} (hn : n < K)
    (hesc : T.reach w n = some p) (ha : w n = a) :
    pot S K T < pot S K (addEdge T p a q) :=
  Finset.sum_lt_sum (fun w _ => depth_mono hu K w)
    ⟨w, by simpa using hw, depth_strict hu hn hesc ha⟩

lemma minBy_none {β : Type*} {f : β → ℕ ×ₗ List α} {s : Set β} (hs : s.Finite)
    (h : minBy f s = none) : s = ∅ := by
  unfold minBy at h
  split_ifs at h with hh
  exact Set.not_nonempty_iff_eq_empty.1 fun hne => hh ⟨hs, hne⟩

/-- Every effective step strictly increases the potential; an ineffective step means the loop has
stopped: no escaping positive word, or the minimal escape-prefix exceeds the threshold. -/
theorem pot_step (Ω : AccType (List α × α)) (S : Sample α) (c : Cfg α) :
    (step Ω S c = c ∧ (escSet c.T S = ∅ ∨
      ∃ ua, minBy lkey (escSet c.T S) = some ua ∧ thres S < ua.dropLast.length)) ∨
    pot S (thres S + 2) c.T < pot S (thres S + 2) (step Ω S c).T := by
  unfold Sprout.step
  split
  · rename_i hmin
    exact Or.inl ⟨rfl, Or.inl (minBy_none (escSet_finite _ _) hmin)⟩
  · rename_i ua hmin
    obtain ⟨⟨w, hwS, hw⟩, -⟩ := minBy_some hmin
    obtain ⟨n, p, h1, h2, rfl⟩ := hw
    have hl : (List.range (n + 1)).map w = (List.range n).map w ++ [w n] := by
      simp [List.range_succ]
    split
    · rename_i hla; rw [hl] at hla; simp at hla
    · rename_i a' ha'
      rw [hl] at ha'
      simp only [List.getLast?_append, List.getLast?_singleton, List.getLast?_map, Option.some_or,
          Option.some.injEq] at ha'; subst ha'
      split_ifs with hth
      · exact Or.inl ⟨rfl, Or.inr ⟨_, hmin, hth⟩⟩
      · split
        · rename_i hû
          have h1' : c.T.deltaStar c.T.q0 ((List.range n).map w) = some p := h1
          rw [hl] at hû
          simp only [ne_eq, List.cons_ne_self, not_false_eq_true, List.dropLast_append_of_ne_nil,
              List.dropLast_singleton, List.append_nil] at hû; rw [h1'] at hû; simp at hû
        · rename_i û hû
          rw [hl] at hû
          simp only [ne_eq, List.cons_ne_self, not_false_eq_true, List.dropLast_append_of_ne_nil,
              List.dropLast_singleton, List.append_nil] at hû
          have h1' : c.T.deltaStar c.T.q0 ((List.range n).map w) = some p := h1
          have hû' : û = p := by rw [h1'] at hû; exact (Option.some.inj hû).symm
          subst hû'
          have hlt : n < thres S + 2 := by simp [hl] at hth; omega
          right
          split
          · exact pot_lt_addEdge h2 hwS hlt h1 rfl
          · exact pot_lt_addEdge h2 hwS hlt h1 rfl

/-- The loop stops after at most `|S₊|·(Thres+2)` iterations. -/
theorem exists_stop (Ω : AccType (List α × α)) (S : Sample α) :
    ∃ k ≤ S.pos_finite.toFinset.card * (thres S + 2), step Ω S (run Ω S k) = run Ω S k := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k ≤ S.pos_finite.toFinset.card * (thres S + 2) + 1,
      k ≤ pot S (thres S + 2) (run Ω S k).T := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hne := hcon k (by omega)
      have hrun : run Ω S (k + 1) = step Ω S (run Ω S k) := by
        rw [run, Function.iterate_succ_apply']; rfl
      rw [hrun]
      rcases pot_step Ω S (run Ω S k) with h | h
      · exact absurd h.1 hne
      · omega
  have := key (S.pos_finite.toFinset.card * (thres S + 2) + 1) le_rfl
  have := pot_le S (thres S + 2) (run Ω S (S.pos_finite.toFinset.card * (thres S + 2) + 1)).T
  omega


/-- At a stopped configuration no positive word escapes, or the threshold is exceeded. -/
theorem stopped_spec (Ω : AccType (List α × α)) (S : Sample α) (c : Cfg α) (h : step Ω S c = c) :
    escSet c.T S = ∅ ∨
      ∃ ua, minBy lkey (escSet c.T S) = some ua ∧ thres S < ua.dropLast.length := by
  rcases pot_step Ω S c with ⟨-, h'⟩ | h'
  · exact h'
  · rw [h] at h'; exact absurd h' (lt_irrefl _)

end Sprout

end Papers.arxiv_2108_03735
