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

public import Papers.arxiv_2108_03735.SproutProp8

/-!
# Theorem 9 (core), part 1: the congruence automaton, `MR`, `MTR`, order lemmas
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*}

/-! ### prefixes and `prepend` -/

/-- The first `n` letters of `w`. -/
@[expose] def pfx (w : ℕ → α) (n : ℕ) : List α := (List.range n).map w

@[simp] lemma length_pfx (w : ℕ → α) (n : ℕ) : (pfx w n).length = n := by simp [pfx]

lemma pfx_succ (w : ℕ → α) (n : ℕ) : pfx w (n + 1) = pfx w n ++ [w n] := by
  simp [pfx, List.range_succ]

lemma prepend_lt (u : List α) (w : ℕ → α) {n : ℕ} (h : n < u.length) : prepend u w n = u[n] := by
  simp [prepend, h]

lemma prepend_ge (u : List α) (w : ℕ → α) (k : ℕ) : prepend u w (u.length + k) = w k := by
  simp [prepend]

lemma prepend_pfx (w : ℕ → α) (n : ℕ) : prepend (pfx w n) (fun k => w (n + k)) = w := by
  funext m
  by_cases h : m < n
  · rw [prepend_lt _ _ (by simpa using h)]; simp [pfx]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    have := prepend_ge (pfx w n) (fun k => w (n + k)) k
    simpa using this

lemma prepend_append' (u v : List α) (w : ℕ → α) :
    prepend (u ++ v) w = prepend u (prepend v w) := by
  funext n
  by_cases h1 : n < u.length
  · rw [prepend_lt _ _ (by simp; omega), prepend_lt _ _ h1]; simp [List.getElem_append_left h1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    rw [prepend_ge]
    by_cases h2 : k < v.length
    · rw [prepend_lt _ _ (by simp; omega), prepend_lt _ _ h2]
      simp [List.getElem_append_right]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
      have := prepend_ge (u ++ v) w j
      rw [show u.length + (v.length + j) = (u ++ v).length + j by simp; omega, this, prepend_ge]

lemma isUP_prepend (u : List α) {w : ℕ → α} (h : IsUP w) : IsUP (prepend u w) := by
  obtain ⟨x, y, hy, rfl⟩ := h
  exact ⟨u ++ x, y, hy, by simp [upWord, prepend_append']⟩

/-! ### the congruence automaton -/

/-- `∼_L` as a setoid. -/
@[expose] def canonSetoid (L : Set (ℕ → α)) : Setoid (List α) :=
  ⟨canonRel L, (canonRel_isRightCong L).1⟩

/-- The classes of `∼_L`, i.e. the states of the congruence automaton. -/
abbrev Cls (L : Set (ℕ → α)) := Quotient (canonSetoid L)

/-- Class of a finite word. -/
@[expose] def Cls.mk' (L : Set (ℕ → α)) (u : List α) : Cls L := Quotient.mk (canonSetoid L) u

lemma Cls.mk'_eq_iff {L : Set (ℕ → α)} {u v : List α} :
    Cls.mk' L u = Cls.mk' L v ↔ canonRel L u v :=
  Quotient.eq (r := canonSetoid L)

/-- `[u] ↦ [ua]`. -/
@[expose] def clsStep (L : Set (ℕ → α)) (q : Cls L) (a : α) : Cls L :=
  Quotient.liftOn q (fun u => Cls.mk' L (u ++ [a]))
    (fun u v h => Quotient.sound (s := canonSetoid L) ((canonRel_isRightCong L).2 u v a h))

lemma clsStep_mk (L : Set (ℕ → α)) (u : List α) (a : α) :
    clsStep L (Cls.mk' L u) a = Cls.mk' L (u ++ [a]) := rfl

/-- The congruence automaton's transition system `T_L`. -/
@[expose] def TL (L : Set (ℕ → α)) : TS (Cls L) α := ⟨Cls.mk' L [], fun q a => some (clsStep L q a)⟩

lemma TL_deltaStar (L : Set (ℕ → α)) (u v : List α) :
    (TL L).deltaStar (Cls.mk' L u) v = some (Cls.mk' L (u ++ v)) := by
  induction v generalizing u with
  | nil => simp [TS.deltaStar]
  | cons a v ih =>
    have := ih (u ++ [a])
    simpa [TS.deltaStar, TL, clsStep_mk, List.foldlM, List.append_assoc] using this

lemma TL_reach (L : Set (ℕ → α)) (w : ℕ → α) (n : ℕ) :
    (TL L).reach w n = some (Cls.mk' L (pfx w n)) := by
  simpa [TS.reach, pfx, TL] using TL_deltaStar L [] ((List.range n).map w)

lemma TL_hasRun (L : Set (ℕ → α)) (w : ℕ → α) : (TL L).HasRun w := fun n => by simp [TL_reach]

/-- `L` has a (finite) `Ω`-informative right congruence: the congruence automaton `⟨T_L, C_L⟩`
with `C_L` of type `Ω` recognises `L`. -/
@[expose] def IsIRCLang (κ : AccKind) (L : Set (ℕ → α)) : Prop :=
  Finite (Cls L) ∧ ∃ sat ∈ κ.type (Cls L × α), (TL L).lang sat = L

/-! ### liveness, `MR`, `MTR` -/

/-- `u ∈ Prf(L)`. -/
@[expose] def Live (L : Set (ℕ → α)) (u : List α) : Prop := ∃ w, prepend u w ∈ L

lemma Live.congr {L : Set (ℕ → α)} {u v : List α} (h : canonRel L u v) : Live L u ↔ Live L v :=
  ⟨fun ⟨w, hw⟩ => ⟨w, (h w).1 hw⟩, fun ⟨w, hw⟩ => ⟨w, (h w).2 hw⟩⟩

lemma canonRel_symm {L : Set (ℕ → α)} {u v : List α} (h : canonRel L u v) : canonRel L v u :=
  (canonRel_isRightCong L).1.symm h

lemma canonRel_trans {L : Set (ℕ → α)} {u v x : List α} (h : canonRel L u v) (h' : canonRel L v x) :
    canonRel L u x := (canonRel_isRightCong L).1.trans h h'

lemma canonRel_append {L : Set (ℕ → α)} {u v : List α} (h : canonRel L u v) (a : α) :
    canonRel L (u ++ [a]) (v ++ [a]) := (canonRel_isRightCong L).2 u v a h

lemma mem_iff_of_canonRel {L : Set (ℕ → α)} {u v : List α} (h : canonRel L u v) (w : ℕ → α) :
    prepend u w ∈ L ↔ prepend v w ∈ L := h w

variable [LinearOrder α]

/-- Minimal representatives. -/
@[expose] def MR (L : Set (ℕ → α)) : Set (List α) :=
  {u | Live L u ∧ ∀ v, canonRel L u v → lkey u ≤ lkey v}

/-- Minimal transition representatives. -/
@[expose] def MTR (L : Set (ℕ → α)) : Set (List α) :=
  {v | ∃ u ∈ MR L, ∃ a, v = u ++ [a] ∧ Live L v}

lemma lkey_le_iff (u v : List α) :
    lkey u ≤ lkey v ↔ u.length < v.length ∨ (u.length = v.length ∧ u ≤ v) := by
  simp [lkey, Prod.Lex.toLex_le_toLex]

lemma lkey_lt_of_length {u v : List α} (h : u.length < v.length) : lkey u < lkey v := by
  simp [lkey, Prod.Lex.toLex_lt_toLex, h]

lemma list_append_lt {u v : List α} (a : α) (h : u < v) (hl : u.length = v.length) :
    u ++ [a] < v ++ [a] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd h (lt_irrefl _)
    | cons y v => simp at hl
  | cons x u ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      simp only [List.cons_lt_cons_iff] at h
      simp only [List.cons_append, List.cons_lt_cons_iff]
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ih h (by simpa using hl)⟩

lemma lkey_append_mono {u v : List α} (h : lkey u ≤ lkey v) (a : α) :
    lkey (u ++ [a]) ≤ lkey (v ++ [a]) := by
  rw [lkey_le_iff] at h ⊢
  rcases h with h | ⟨hl, h⟩
  · left; simpa using h
  · right
    refine ⟨by simp [hl], ?_⟩
    rcases h.lt_or_eq with h | rfl
    · exact (list_append_lt a h hl).le
    · exact le_rfl

lemma lkey_append_lt {u v : List α} (h : lkey u < lkey v) (a : α) :
    lkey (u ++ [a]) < lkey (v ++ [a]) := by
  simp only [lkey, Prod.Lex.toLex_lt_toLex, List.length_append, List.length_singleton] at h ⊢
  rcases h with h | ⟨hl, h⟩
  · left; omega
  · right; exact ⟨by omega, list_append_lt a h hl⟩

lemma mr_unique {L : Set (ℕ → α)} {u v : List α} (hu : u ∈ MR L) (hv : v ∈ MR L)
    (h : canonRel L u v) : u = v :=
  lkey_injective (le_antisymm (hu.2 v h) (hv.2 u (canonRel_symm h)))

variable [Finite α]

open Classical in
lemma exists_mr {L : Set (ℕ → α)} {u : List α} (hu : Live L u) :
    ∃ m ∈ MR L, canonRel L u m ∧ lkey m ≤ lkey u := by
  let C : Set (List α) := {v | canonRel L u v}
  have hC : u ∈ C := (canonRel_isRightCong L).1.refl u
  let n := Nat.find (⟨u.length, u, hC, rfl⟩ : ∃ n, ∃ v ∈ C, v.length = n)
  obtain ⟨v0, hv0C, hv0n⟩ := Nat.find_spec (⟨u.length, u, hC, rfl⟩ : ∃ n, ∃ v ∈ C, v.length = n)
  have hmin : ∀ v ∈ C, n ≤ v.length := fun v hv => Nat.find_min' _ ⟨v, hv, rfl⟩
  have hfin : {v | v ∈ C ∧ v.length = n}.Finite :=
    (List.finite_length_eq α n).subset fun v hv => hv.2
  obtain ⟨m, ⟨hmC, hmn⟩, hm⟩ := Set.exists_min_image {v | v ∈ C ∧ v.length = n} lkey hfin
    ⟨v0, hv0C, hv0n⟩
  have hle : ∀ v ∈ C, lkey m ≤ lkey v := by
    intro v hv
    rcases (hmin v hv).lt_or_eq with h | h
    · exact (lkey_lt_of_length (by omega)).le
    · exact hm v ⟨hv, h.symm⟩
  refine ⟨m, ⟨(Live.congr hmC).1 hu, fun v hv => hle v (canonRel_trans hmC hv)⟩, hmC, hle u hC⟩

omit [Finite α] in
lemma MR_injOn (L : Set (ℕ → α)) : Set.InjOn (Cls.mk' L) (MR L) := fun _ hu _ hv h =>
  mr_unique hu hv (Cls.mk'_eq_iff.1 h)

omit [Finite α] in
lemma MR_finite {L : Set (ℕ → α)} (h : Finite (Cls L)) : (MR L).Finite :=
  Set.Finite.of_injOn (f := Cls.mk' L) (t := Set.univ) (fun _ _ => trivial) (MR_injOn L)
    Set.finite_univ

lemma MTR_finite {L : Set (ℕ → α)} (h : Finite (Cls L)) : (MTR L).Finite := by
  refine ((MR_finite h).prod Set.finite_univ |>.image fun p : List α × α => p.1 ++ [p.2]).subset ?_
  rintro v ⟨u, hu, a, rfl, -⟩
  exact ⟨(u, a), ⟨hu, trivial⟩, rfl⟩

omit [Finite α] in
/-- Prefix of a minimal representative is a minimal representative. -/
lemma MR_dropLast {L : Set (ℕ → α)} {u : List α} {a : α} (h : u ++ [a] ∈ MR L) : u ∈ MR L := by
  obtain ⟨⟨w, hw⟩, hmin⟩ := h
  have hlive : Live L u := ⟨Stream'.cons a w, by rwa [prepend_append_singleton] at hw⟩
  refine ⟨hlive, fun v hv => ?_⟩
  by_contra hlt
  have := lkey_append_lt (not_le.1 hlt) a
  exact absurd (hmin _ (canonRel_append hv a)) (not_le.2 this)

end Sprout

end Papers.arxiv_2108_03735
