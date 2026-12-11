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

public import Papers.arxiv_2108_03735.ThmUP

/-!
# Theorem 9 (core), part 3: the characteristic sample
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*}

/-- State reached from `p` after `n` letters of `w` in the congruence automaton. -/
@[expose] def st (L : Set (ℕ → α)) (p : Cls L) (w : ℕ → α) : ℕ → Cls L
  | 0 => p
  | n + 1 => clsStep L (st L p w n) (w n)

/-- `T_L` started in `p`. -/
@[expose] def TLfrom (L : Set (ℕ → α)) (p : Cls L) : TS (Cls L) α :=
  ⟨p, fun q a => some (clsStep L q a)⟩

lemma TLfrom_reach (L : Set (ℕ → α)) (p : Cls L) (w : ℕ → α) (n : ℕ) :
    (TLfrom L p).reach w n = some (st L p w n) := by
  induction n with
  | zero => simp [TS.reach_zero, TLfrom, st]
  | succ n ih => rw [TS.reach_succ, ih]; simp [TLfrom, st]

lemma TLfrom_hasRun (L : Set (ℕ → α)) (p : Cls L) (w : ℕ → α) : (TLfrom L p).HasRun w :=
  fun n => by simp [TLfrom_reach]

lemma pfx_prepend (s : List α) (w : ℕ → α) : pfx (prepend s w) s.length = s := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [pfx, List.getElem_map, List.getElem_range]
  exact prepend_lt s w h2

lemma TL_reach_prepend (L : Set (ℕ → α)) (s : List α) (w : ℕ → α) (n : ℕ) :
    (TL L).reach (prepend s w) (s.length + n) = some (st L (Cls.mk' L s) w n) := by
  induction n with
  | zero => simp [TL_reach, pfx_prepend, st]
  | succ n ih =>
    rw [← add_assoc, TS.reach_succ, ih, prepend_ge]; simp [TL, st]

lemma TL_inf_prepend (L : Set (ℕ → α)) (s : List α) (w : ℕ → α) :
    (TL L).inf (prepend s w) = (TLfrom L (Cls.mk' L s)).inf w := by
  ext ⟨q, a⟩
  constructor
  · intro h N
    obtain ⟨n, hn, h1, h2⟩ := h (N + s.length)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show s.length ≤ n by omega)
    refine ⟨m, by omega, ?_, ?_⟩
    · rw [TLfrom_reach]; change (TL L).reach _ _ = some q at h1
      rw [TL_reach_prepend] at h1; exact h1
    · change prepend s w _ = a at h2; rwa [prepend_ge] at h2
  · intro h N
    obtain ⟨m, hm, h1, h2⟩ := h N
    refine ⟨s.length + m, by omega, ?_, ?_⟩
    · rw [TL_reach_prepend]; rw [TLfrom_reach] at h1; exact h1
    · change prepend s w _ = a; rwa [prepend_ge]

lemma mem_prepend_iff {L : Set (ℕ → α)} {sat : Set (Cls L × α) → Prop} (hsat : (TL L).lang sat = L)
    (s : List α) (w : ℕ → α) : prepend s w ∈ L ↔ sat ((TLfrom L (Cls.mk' L s)).inf w) := by
  refine (Set.ext_iff.1 hsat (prepend s w)).symm.trans ?_
  exact ⟨fun h => by rw [← TL_inf_prepend]; exact h.2,
    fun h => ⟨TL_hasRun L _, by rw [TL_inf_prepend]; exact h⟩⟩

/-! ### product automaton -/

/-- `T_L × T_L` started in `(p, q)`. -/
@[expose] def TL2 (L : Set (ℕ → α)) (p q : Cls L) : TS (Cls L × Cls L) α :=
  ⟨(p, q), fun s a => some (clsStep L s.1 a, clsStep L s.2 a)⟩

lemma TL2_reach (L : Set (ℕ → α)) (p q : Cls L) (w : ℕ → α) (n : ℕ) :
    (TL2 L p q).reach w n = some (st L p w n, st L q w n) := by
  induction n with
  | zero => simp [TS.reach_zero, TL2, st]
  | succ n ih => rw [TS.reach_succ, ih]; simp [TL2, st]

lemma TL2_hasRun (L : Set (ℕ → α)) (p q : Cls L) (w : ℕ → α) : (TL2 L p q).HasRun w :=
  fun n => by simp [TL2_reach]

variable [Finite α]

omit [Finite α] in
lemma inf_fst_iff (L : Set (ℕ → α)) [Finite (Cls L)] (p q : Cls L) (w : ℕ → α) (c : Cls L) (a : α) :
    (c, a) ∈ (TLfrom L p).inf w ↔ ∃ c2, ((c, c2), a) ∈ (TL2 L p q).inf w := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_inf_sub (fun n => st L p w n = c ∧ w n = a)
      (fun N => by obtain ⟨n, hn, h1, h2⟩ := h N; rw [TLfrom_reach] at h1
                   exact ⟨n, hn, Option.some.inj h1, h2⟩) (st L q w)
    refine ⟨y, fun N => ?_⟩
    obtain ⟨n, hn, ⟨h1, h2⟩, h3⟩ := hy N
    exact ⟨n, hn, by rw [TL2_reach, h1, h3], h2⟩
  · rintro ⟨c2, h⟩ N
    obtain ⟨n, hn, h1, h2⟩ := h N
    rw [TL2_reach] at h1
    have e := congrArg Prod.fst (Option.some.inj h1)
    exact ⟨n, hn, by rw [TLfrom_reach]; exact congrArg some e, h2⟩

omit [Finite α] in
lemma inf_snd_iff (L : Set (ℕ → α)) [Finite (Cls L)] (p q : Cls L) (w : ℕ → α) (c : Cls L) (a : α) :
    (c, a) ∈ (TLfrom L q).inf w ↔ ∃ c1, ((c1, c), a) ∈ (TL2 L p q).inf w := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_inf_sub (fun n => st L q w n = c ∧ w n = a)
      (fun N => by obtain ⟨n, hn, h1, h2⟩ := h N; rw [TLfrom_reach] at h1
                   exact ⟨n, hn, Option.some.inj h1, h2⟩) (st L p w)
    refine ⟨y, fun N => ?_⟩
    obtain ⟨n, hn, ⟨h1, h2⟩, h3⟩ := hy N
    exact ⟨n, hn, by rw [TL2_reach, h1, h3], h2⟩
  · rintro ⟨c1, h⟩ N
    obtain ⟨n, hn, h1, h2⟩ := h N
    rw [TL2_reach] at h1
    have := Option.some.inj h1
    exact ⟨n, hn, by rw [TLfrom_reach]; exact congrArg some (congrArg Prod.snd this), h2⟩

/-- Two classes with different residuals are separated by an ultimately periodic word. -/
theorem exists_up_sep {L : Set (ℕ → α)} {sat : Set (Cls L × α) → Prop}
    (hsat : (TL L).lang sat = L) [Finite (Cls L)] {s t : List α} (h : ¬ canonRel L s t) :
    ∃ w, IsUP w ∧ ¬ (prepend s w ∈ L ↔ prepend t w ∈ L) := by
  unfold canonRel at h
  obtain ⟨w, hw⟩ := not_forall.1 h
  obtain ⟨u, v, hv, -, hinf⟩ := exists_up_same_inf (TL2 L (Cls.mk' L s) (Cls.mk' L t))
    (TL2_hasRun L _ _ w)
  refine ⟨upWord u v hv, ⟨u, v, hv, rfl⟩, ?_⟩
  have e1 : (TLfrom L (Cls.mk' L s)).inf (upWord u v hv) = (TLfrom L (Cls.mk' L s)).inf w := by
    ext ⟨c, a⟩
    rw [inf_fst_iff L _ (Cls.mk' L t), inf_fst_iff L _ (Cls.mk' L t), hinf]
  have e2 : (TLfrom L (Cls.mk' L t)).inf (upWord u v hv) = (TLfrom L (Cls.mk' L t)).inf w := by
    ext ⟨c, a⟩
    rw [inf_snd_iff L (Cls.mk' L s), inf_snd_iff L (Cls.mk' L s), hinf]
  rw [mem_prepend_iff hsat, mem_prepend_iff hsat, e1, e2,
    ← mem_prepend_iff hsat, ← mem_prepend_iff hsat]
  exact hw

/-- A live word has an ultimately periodic continuation in `L`. -/
theorem exists_up_live {L : Set (ℕ → α)} {sat : Set (Cls L × α) → Prop}
    (hsat : (TL L).lang sat = L) [Finite (Cls L)] {s : List α} (h : Live L s) :
    ∃ w, IsUP w ∧ prepend s w ∈ L := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨u, v, hv, -, hinf⟩ := exists_up_same_inf (TLfrom L (Cls.mk' L s)) (TLfrom_hasRun L _ w)
  refine ⟨upWord u v hv, ⟨u, v, hv, rfl⟩, ?_⟩
  rw [mem_prepend_iff hsat, hinf, ← mem_prepend_iff hsat]; exact hw

/-! ### the live automaton -/

/-- Liveness of a class. -/
@[expose] def LiveC (L : Set (ℕ → α)) (q : Cls L) : Prop :=
  Quotient.liftOn q (Live L) (fun _ _ h => propext (Live.congr h))

omit [Finite α] in
lemma LiveC_mk (L : Set (ℕ → α)) (u : List α) : LiveC L (Cls.mk' L u) ↔ Live L u := Iff.rfl

open Classical in
/-- `T_L` restricted to live transitions. -/
@[expose] noncomputable def TLive (L : Set (ℕ → α)) : TS (Cls L) α :=
  ⟨Cls.mk' L [], fun q a => if LiveC L (clsStep L q a) then some (clsStep L q a) else none⟩

omit [Finite α] in
lemma Live.of_append {L : Set (ℕ → α)} {u : List α} {a : α} (h : Live L (u ++ [a])) : Live L u := by
  obtain ⟨w, hw⟩ := h
  exact ⟨Stream'.cons a w, by rwa [prepend_append_singleton] at hw⟩

omit [Finite α] in
lemma tlive_hasRun_iff (L : Set (ℕ → α)) (w : ℕ → α) :
    (TLive L).HasRun w ↔ ∀ n, Live L (pfx w n) := by
  constructor
  · intro h
    have key : ∀ n, (TLive L).reach w n = some (Cls.mk' L (pfx w n)) ∧
        (1 ≤ n → Live L (pfx w n)) := by
      intro n
      induction n with
      | zero => simp [TS.reach_zero, TLive, pfx]
      | succ n ih =>
        have hs := h (n + 1)
        rw [TS.reach_succ, ih.1] at hs
        simp only [Option.bind_some, TLive] at hs
        split_ifs at hs with hl
        · rw [TS.reach_succ, ih.1]
          refine ⟨by simp only [Option.bind_some, TLive, hl, ↓reduceIte, pfx_succ]; rfl,
              fun _ => ?_⟩
          rw [pfx_succ]; exact hl
        · simp at hs
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := (key 1).2 le_rfl
      rw [pfx_succ] at this; simpa [pfx] using this.of_append
    · exact (key n).2 hn
  · intro h n
    have key : ∀ n, (TLive L).reach w n = some (Cls.mk' L (pfx w n)) := by
      intro n
      induction n with
      | zero => simp [TS.reach_zero, TLive, pfx]
      | succ n ih =>
        rw [TS.reach_succ, ih]
        have := h (n + 1)
        rw [pfx_succ] at this
        simp [TLive, clsStep_mk, LiveC_mk, this, pfx_succ]
    simp [key n]

omit [Finite α] in
lemma tlive_reach {L : Set (ℕ → α)} {w : ℕ → α} (h : (TLive L).HasRun w) (n : ℕ) :
    (TLive L).reach w n = some (Cls.mk' L (pfx w n)) := by
  have hl := (tlive_hasRun_iff L w).1 h
  induction n with
  | zero => simp [TS.reach_zero, TLive, pfx]
  | succ n ih =>
    rw [TS.reach_succ, ih]
    have := hl (n + 1)
    rw [pfx_succ] at this
    simp [TLive, clsStep_mk, LiveC_mk, this, pfx_succ]

omit [Finite α] in
lemma tlive_inf {L : Set (ℕ → α)} {w : ℕ → α} (h : (TLive L).HasRun w) :
    (TLive L).inf w = (TL L).inf w := by
  ext ⟨q, a⟩
  simp only [TS.inf, Set.mem_ofPred_eq, tlive_reach h, TL_reach]

end Sprout

end Papers.arxiv_2108_03735
