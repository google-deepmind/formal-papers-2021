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

public import Papers.arxiv_2108_03735.SproutPer
public import Papers.arxiv_2108_03735.AccExt
public import Papers.arxiv_2108_03735.Consistency

/-!
# Sprout: `Extend` (corrected gadget) and its basic runs

Once the threshold is exceeded, every positive word still escaping `T` does so with an exit string
`x` that is purely periodic.  `Extend` attaches to each state `q` a deterministic gadget accepting
exactly the exit strings `E(q)` of the escaping positive words.

*Deviation from the paper.*  The paper's gadget (prefix tree with returns to `ε`) is not
deterministic-correct for e.g. `E(q) = {aω, (aab)ω}`: `(aab)ω` would return to `ε` after the first
`a`.  Here gadget states are triples `(q, A, r)`: `A ⊆ E(q)` is the set of exit strings consistent
with the letters read so far and `r` the position modulo `P`, a common period of all exit strings.
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*}

/-- Gadget states `(q, A, r)`. -/
abbrev GS (α : Type*) := List α × Set (ℕ → α) × ℕ

open Classical in
/-- `Extend(T)`: the original transition system with the gadgets attached. -/
@[expose] noncomputable def extTS (T : TS (List α) α) (E : List α → Set (ℕ → α)) (P : ℕ) :
    TS (List α ⊕ GS α) α where
  q0 := Sum.inl T.q0
  δ s c := match s with
    | Sum.inl q =>
      match T.δ q c with
      | some q' => some (Sum.inl q')
      | none => if {x ∈ E q | x 0 = c}.Nonempty
          then some (Sum.inr (q, {x ∈ E q | x 0 = c}, 1 % P)) else none
    | Sum.inr (q, A, r) =>
      if {x ∈ A | x r = c}.Nonempty
      then some (Sum.inr (q, {x ∈ A | x r = c}, (r + 1) % P)) else none

section Ext
variable (T : TS (List α) α) (E : List α → Set (ℕ → α)) (P : ℕ)

/-- Before the escape, the extension runs like `T`. -/
lemma extTS_reach_of_T (w : ℕ → α) :
    ∀ n r, T.reach w n = some r → (extTS T E P).reach w n = some (Sum.inl r) := by
  intro n
  induction n with
  | zero => intro r h; simp [TS.reach_zero] at h; simp [TS.reach_zero, extTS, h]
  | succ n ih =>
    intro r h
    rw [TS.reach_succ] at h
    rcases hr : T.reach w n with _ | r0
    · simp [hr] at h
    · simp [hr] at h
      rw [TS.reach_succ, ih r0 hr]
      simp [extTS, h]

/-- Exit strings read inside the gadget: `A j` = exit strings of `q` agreeing with `x` on
`[0, j)`. -/
@[expose] def Aset (Eq : Set (ℕ → α)) (x : ℕ → α) (j : ℕ) : Set (ℕ → α) :=
  {y | y ∈ Eq ∧ ∀ i < j, y i = x i}

lemma Aset_succ_subset (Eq : Set (ℕ → α)) (x : ℕ → α) (j : ℕ) :
    Aset Eq x (j + 1) ⊆ Aset Eq x j := fun _ ⟨h1, h2⟩ => ⟨h1, fun i hi => h2 i (by omega)⟩

variable {T E P}

open Classical in
/-- The gadget run of a word escaping `T` at step `n` from `q`. -/
lemma gadget_reach (w : ℕ → α) {n : ℕ} {q : List α} (hq : T.reach w n = some q)
    (hesc : T.δ q (w n) = none) (hP : ∀ y ∈ E q, ∀ i, y (i % P) = y i) :
    ∀ j, 1 ≤ j → (extTS T E P).reach w (n + j) =
      if (Aset (E q) (fun k => w (n + k)) j).Nonempty
      then some (Sum.inr (q, Aset (E q) (fun k => w (n + k)) j, j % P)) else none := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [TS.reach_succ, extTS_reach_of_T T E P w n q hq]
    simp only [Option.bind_some, extTS, hesc]
    have : {x ∈ E q | x 0 = w n} = Aset (E q) (fun k => w (n + k)) 1 := by
      ext y; simp [Aset]
    simp [this]
  | succ j hj ih =>
    rw [← add_assoc, TS.reach_succ, ih]
    by_cases hne : (Aset (E q) (fun k => w (n + k)) j).Nonempty
    · simp only [hne, ↓reduceIte, Option.bind_some, extTS]
      have hset : {x ∈ Aset (E q) (fun k => w (n + k)) j | x (j % P) = w (n + j)} =
          Aset (E q) (fun k => w (n + k)) (j + 1) := by
        ext y
        simp only [Set.mem_ofPred_eq, Aset]
        constructor
        · rintro ⟨⟨hy, h1⟩, h2⟩
          refine ⟨hy, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact h1 i hi
          · rw [← hP y hy, h2]
        · rintro ⟨hy, h1⟩
          exact ⟨⟨hy, fun i hi => h1 i (by omega)⟩, by rw [hP y hy]; exact h1 j (by omega)⟩
      rw [hset]
      have hmod : (j % P + 1) % P = (j + 1) % P := by simp [Nat.add_mod]
      simp [hmod]
    · have hne' : ¬ (Aset (E q) (fun k => w (n + k)) (j + 1)).Nonempty := fun ⟨y, hy⟩ =>
        hne ⟨y, Aset_succ_subset _ _ _ hy⟩
      simp [hne, hne']

end Ext

section Props
variable [Finite α] (T : TS (List α) α) (S : Sample α)

/-- Exit strings of the escaping positive words at `q`. -/
@[expose] def exitSet (q : List α) : Set (ℕ → α) := {x | ∃ w ∈ S.pos, T.Escapes w q x}

omit [Finite α] in
lemma exitSet_finite (q : List α) : (exitSet T S q).Finite := by
  have : exitSet T S q ⊆ ⋃ w ∈ S.pos, {x | T.Escapes w q x} := fun x ⟨w, hw, h⟩ => by
    simp only [Set.mem_iUnion]; exact ⟨w, hw, h⟩
  refine (S.pos_finite.biUnion fun w _ => Set.Subsingleton.finite ?_).subset this
  rintro x ⟨n, h1, h2, rfl⟩ y ⟨n', h1', h2', rfl⟩
  have := EscAt.unique (T := T) ⟨q, h1, h2⟩ ⟨q, h1', h2'⟩
  subst this; rfl

lemma exists_inf_of_finite {β : Type*} (f : ℕ → β) (hf : (Set.range f).Finite) :
    ∃ y, ∀ N, ∃ j ≥ N, f j = y := by
  have : Finite (Set.range f) := hf.to_subtype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun j : ℕ => (⟨f j, j, rfl⟩ : Set.range f))
  refine ⟨y.1, fun N => ?_⟩
  obtain ⟨j, hj, hjN⟩ := (Set.infinite_coe_iff.1 hy).exists_gt N
  exact ⟨j, hjN.le, congrArg Subtype.val (show _ = y from hj)⟩

variable {T S}

omit [Finite α] in
/-- The gadget run of a negative word whose exit string is not in `E(q)` dies. -/
lemma gadget_dies {E : Set (ℕ → α)} (hE : E.Finite) {x : ℕ → α} (hx : x ∉ E) :
    ∃ j, 1 ≤ j ∧ ¬ (Aset E x j).Nonempty := by
  have hdiff : ∀ y ∈ E, ∃ i, y i ≠ x i := fun y hy => by
    by_contra h; push Not at h
    exact hx (funext h ▸ hy)
  choose! f hf using hdiff
  refine ⟨hE.toFinset.sup f + 1, by omega, fun ⟨y, hy, h⟩ => ?_⟩
  have : f y ≤ hE.toFinset.sup f := Finset.le_sup (f := f) (by simpa using hy)
  exact hf y hy (h (f y) (by omega))

end Props

section Main
variable [Finite α] {T : TS (List α) α} {S : Sample α} {P : ℕ}

/-- The embedding of old transitions. -/
@[expose] def embT : List α × α → (List α ⊕ GS α) × α := fun t => (Sum.inl t.1, t.2)

omit [Finite α] in
lemma embT_injective : Function.Injective (embT (α := α)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simp [embT] at h; simp [h]

omit [Finite α] in
/-- Non-escaping words run the same in the extension. -/
lemma ext_nonesc {w : ℕ → α} (hw : T.HasRun w) :
    (extTS T (exitSet T S) P).HasRun w ∧
      (extTS T (exitSet T S) P).inf w = embT '' T.inf w := by
  have hr : ∀ n, ∃ r, T.reach w n = some r := fun n => Option.isSome_iff_exists.1 (hw n)
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨r, hr'⟩ := hr n
    rw [extTS_reach_of_T T _ P w n r hr']; rfl
  · ext ⟨s, b⟩
    constructor
    · intro h
      obtain ⟨n, -, hn, hb⟩ := h 0
      obtain ⟨r, hr'⟩ := hr n
      rw [extTS_reach_of_T T _ P w n r hr'] at hn
      cases hn
      refine ⟨(r, b), fun N => ?_, rfl⟩
      obtain ⟨m, hm, hm1, hm2⟩ := h N
      obtain ⟨r', hr''⟩ := hr m
      rw [extTS_reach_of_T T _ P w m r' hr''] at hm1
      cases hm1
      exact ⟨m, hm, hr'', hm2⟩
    · rintro ⟨⟨r, b'⟩, hin, he⟩ N
      simp only [embT, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨m, hm, h1, h2⟩ := hin N
      exact ⟨m, hm, extTS_reach_of_T T _ P w m r h1, h2⟩

/-- A positive word escaping `T` has an infinite run inside a gadget, with nonempty infinity set. -/
lemma ext_esc_pos (hP0 : 0 < P) (hP : ∀ q, ∀ y ∈ exitSet T S q, ∀ i, y (i % P) = y i)
    {w : ℕ → α} (hw : w ∈ S.pos) {n : ℕ} {q : List α} (hq : T.reach w n = some q)
    (hesc : T.δ q (w n) = none) :
    (extTS T (exitSet T S) P).HasRun w ∧ ((extTS T (exitSet T S) P).inf w).Nonempty ∧
      (extTS T (exitSet T S) P).inf w ⊆ (Set.range embT)ᶜ := by
  have hx : (fun k => w (n + k)) ∈ exitSet T S q := ⟨w, hw, n, hq, hesc, rfl⟩
  have hG := gadget_reach (E := exitSet T S) (P := P) w hq hesc (hP q)
  have hne : ∀ j, (Aset (exitSet T S q) (fun k => w (n + k)) j).Nonempty := fun j =>
    ⟨_, hx, fun i _ => rfl⟩
  have hstate : ∀ j, 1 ≤ j → (extTS T (exitSet T S) P).reach w (n + j) =
      some (Sum.inr (q, Aset (exitSet T S q) (fun k => w (n + k)) j, j % P)) := fun j hj => by
    rw [hG j hj]; simp [hne j]
  have hrun : (extTS T (exitSet T S) P).HasRun w := by
    intro m
    by_cases hm : m ≤ n
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1
        (reach_isSome_le T (w := w) (m := n) (by simp [hq]) m hm)
      rw [extTS_reach_of_T T _ P w m r hr]; rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (show n < m by omega)
      rw [show n + j + 1 = n + (j + 1) by ring, hstate (j + 1) (by omega)]; rfl
  refine ⟨hrun, ?_, ?_⟩
  · -- pigeonhole on the visited gadget states
    let f : ℕ → Set (ℕ → α) × ℕ × α := fun j =>
      (Aset (exitSet T S q) (fun k => w (n + k)) (j + 1), (j + 1) % P, w (n + (j + 1)))
    have hfin : (Set.range f).Finite := by
      have h1 : (Set.range f) ⊆ (𝒫 (exitSet T S q)) ×ˢ ((Set.Iio P) ×ˢ Set.univ) := by
        rintro _ ⟨j, rfl⟩
        exact ⟨fun y hy => hy.1, Nat.mod_lt _ hP0, trivial⟩
      exact (((exitSet_finite T S q).powerset).prod
        ((Set.finite_Iio P).prod Set.finite_univ)).subset h1
    obtain ⟨y, hy⟩ := exists_inf_of_finite f hfin
    refine ⟨(Sum.inr (q, y.1, y.2.1), y.2.2), fun N => ?_⟩
    obtain ⟨j, hj, hfj⟩ := hy N
    refine ⟨n + (j + 1), by omega, ?_, ?_⟩
    · rw [hstate (j + 1) (by omega)]
      simp only [f] at hfj
      rw [← hfj]
    · simp only [f] at hfj
      rw [← hfj]
  · rintro ⟨s, b⟩ ht ⟨⟨r, b'⟩, h⟩
    obtain ⟨m, hm, hm1, -⟩ := ht (n + 1)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show n + 1 + j = n + (j + 1) by ring, hstate (j + 1) (by omega)] at hm1
    simp only [embT, Prod.mk.injEq, Option.some.injEq] at h hm1
    rw [← hm1] at h
    simp at h

omit [Finite α] in
/-- A negative word whose escape exit string is not an exit string of a positive word dies. -/
lemma ext_esc_neg (hP : ∀ q, ∀ y ∈ exitSet T S q, ∀ i, y (i % P) = y i)
    {w : ℕ → α} {n : ℕ} {q : List α} (hq : T.reach w n = some q)
    (hesc : T.δ q (w n) = none) (hx : (fun k => w (n + k)) ∉ exitSet T S q) :
    ¬ (extTS T (exitSet T S) P).HasRun w := by
  intro hrun
  obtain ⟨j, hj, hj'⟩ := gadget_dies (exitSet_finite T S q) hx
  have := gadget_reach (E := exitSet T S) (P := P) w hq hesc (hP q) j hj
  simp only [hj', ↓reduceIte] at this
  have := hrun (n + j)
  simp_all

end Main

section Spec
variable [Finite α] {T : TS (List α) α} {S : Sample α} {P : ℕ}

omit [Finite α] in
lemma escaping_data {w : ℕ → α} (h : T.Escaping w) :
    ∃ n q, T.reach w n = some q ∧ T.δ q (w n) = none := by
  obtain ⟨q, x, n, h1, h2, -⟩ := h
  exact ⟨n, q, h1, h2⟩

/-- **`Extend` works**: no positive word escapes any more, and an `Ω`-condition accepting the
positive and rejecting the negative words exists. -/
theorem extend_spec (κ : AccKind) (hc : T.OmegaConsistent (κ.type (List α × α)) S)
    (hP0 : 0 < P) (hP : ∀ q, ∀ y ∈ exitSet T S q, ∀ i, y (i % P) = y i) :
    (∀ w ∈ S.pos, ¬ (extTS T (exitSet T S) P).Escaping w) ∧
    ∃ sat' ∈ κ.type ((List α ⊕ GS α) × α),
      S.pos ⊆ (extTS T (exitSet T S) P).lang sat' ∧
        Disjoint S.neg ((extTS T (exitSet T S) P).lang sat') := by
  obtain ⟨⟨sat, hΩ, hpos, hneg⟩, hind⟩ := hc
  obtain ⟨sat', hΩ', hext, hnew⟩ := κ.extend embT_injective hΩ
  have hnoesc : ∀ w ∈ S.pos, (extTS T (exitSet T S) P).HasRun w := by
    intro w hw
    by_cases hesc : T.Escaping w
    · obtain ⟨n, q, hq, hd⟩ := escaping_data hesc
      exact (ext_esc_pos hP0 hP hw hq hd).1
    · exact (ext_nonesc ((TS.hasRun_iff_not_escaping T w).2 hesc)).1
  refine ⟨fun w hw => (TS.hasRun_iff_not_escaping _ w).1 (hnoesc w hw), sat', hΩ', ?_, ?_⟩
  · intro w hw
    refine ⟨hnoesc w hw, ?_⟩
    by_cases hesc : T.Escaping w
    · obtain ⟨n, q, hq, hd⟩ := escaping_data hesc
      obtain ⟨-, hne, hsub⟩ := ext_esc_pos hP0 hP hw hq hd
      exact hnew _ hsub hne
    · have hrun := (TS.hasRun_iff_not_escaping T w).2 hesc
      obtain ⟨-, hinf⟩ := ext_nonesc (S := S) (P := P) hrun
      rw [hinf, hext]
      exact (hpos ⟨hw, hesc⟩).2
  · refine Set.disjoint_left.2 fun w hw ⟨hrun, hs⟩ => ?_
    by_cases hesc : T.Escaping w
    · obtain ⟨n, q, hq, hd⟩ := escaping_data hesc
      refine ext_esc_neg hP hq hd (fun hx => hind ?_) hrun
      obtain ⟨w1, h1, hE⟩ := hx
      exact ⟨w1, h1, w, hw, q, _, hE, ⟨n, hq, hd, rfl⟩⟩
    · have hrun' := (TS.hasRun_iff_not_escaping T w).2 hesc
      obtain ⟨-, hinf⟩ := ext_nonesc (S := S) (P := P) hrun'
      rw [hinf, hext] at hs
      exact Set.disjoint_left.1 hneg hw ⟨hrun', hs⟩

end Spec
end Sprout

end Papers.arxiv_2108_03735
