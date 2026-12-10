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

public import Papers.arxiv_2108_03735.ThmChar
public import Papers.arxiv_2108_03735.SproutProp8

/-!
# Theorem 9 (core), part 5: homomorphisms into the congruence automaton (Lemma 27 machinery)
-/

public section

namespace Papers.arxiv_2108_03735

/-- Acceptance types are closed under pulling a condition back along any map of transitions. -/
theorem AccKind.comap (κ : AccKind) {γ γ' : Type*} (φ : γ → γ') {sat : Set γ' → Prop}
    (h : sat ∈ κ.type γ') : (fun X : Set γ => sat (φ '' X)) ∈ κ.type γ := by
  cases κ with
  | buchi =>
    obtain ⟨F, rfl⟩ := h
    refine ⟨φ ⁻¹' F, ?_⟩
    funext X
    refine propext ⟨fun ⟨_, ⟨x, hx, rfl⟩, hF⟩ => ⟨x, hx, hF⟩,
      fun ⟨x, hx, hF⟩ => ⟨φ x, ⟨x, hx, rfl⟩, hF⟩⟩
  | genBuchi =>
    obtain ⟨B, hB, rfl⟩ := h
    refine ⟨(fun F => φ ⁻¹' F) '' B, hB.image _, ?_⟩
    funext X
    refine propext ⟨fun h G ⟨F, hF, hG⟩ => ?_, fun h F hF => ?_⟩
    · subst hG
      obtain ⟨_, ⟨x, hx, rfl⟩, hF'⟩ := h F hF
      exact ⟨x, hx, hF'⟩
    · obtain ⟨x, hx, hF'⟩ := h (φ ⁻¹' F) ⟨F, hF, rfl⟩
      exact ⟨φ x, ⟨x, hx, rfl⟩, hF'⟩
  | parity =>
    obtain ⟨κ, rfl⟩ := h
    refine ⟨κ ∘ φ, ?_⟩
    funext X
    refine propext ⟨fun ⟨_, ⟨p, hp, rfl⟩, he, hm⟩ => ⟨p, hp, he, fun q hq => hm _ ⟨q, hq, rfl⟩⟩,
      fun ⟨p, hp, he, hm⟩ => ⟨φ p, ⟨p, hp, rfl⟩, he, ?_⟩⟩
    rintro _ ⟨q, hq, rfl⟩; exact hm q hq
  | rabin =>
    obtain ⟨R, hR, rfl⟩ := h
    refine ⟨(fun EF => (φ ⁻¹' EF.1, φ ⁻¹' EF.2)) '' R, hR.image _, ?_⟩
    funext X
    refine propext ⟨fun ⟨EF, hEF, hd, _, ⟨x, hx, rfl⟩, hF⟩ => ⟨_, ⟨EF, hEF, rfl⟩, ?_, x, hx, hF⟩,
      fun ⟨_, ⟨EF, hEF, rfl⟩, hd, x, hx, hF⟩ => ⟨EF, hEF, ?_, φ x, ⟨x, hx, rfl⟩, hF⟩⟩
    · exact Set.disjoint_left.2 fun y hy hyE => Set.disjoint_left.1 hd ⟨y, hy, rfl⟩ hyE
    · exact Set.disjoint_left.2 fun _ ⟨y, hy, hy'⟩ hyE => by
        subst hy'; exact Set.disjoint_left.1 hd hy hyE

namespace Sprout
variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
lemma deltaStar_snoc {Q : Type*} (T : TS Q α) (q : Q) (u : List α) (b : α) :
    T.deltaStar q (u ++ [b]) = (T.deltaStar q u).bind (fun r => T.δ r b) := by
  simp [TS.deltaStar, List.foldlM_append]

/-- Data of an injective-on-`Q` homomorphism into the congruence automaton. -/
structure HomData (L : Set (ℕ → α)) (T : TS (List α) α) (Q : Set (List α)) : Prop where
  q0 : T.q0 = []
  q0mem : [] ∈ Q
  closed : ∀ r b r', T.δ r b = some r' → r ∈ Q ∧ r' ∈ Q
  hom : ∀ r b r', T.δ r b = some r' → canonRel L (r ++ [b]) r'
  mr : ∀ q ∈ Q, q ∈ MR L

section Hom
variable {L : Set (ℕ → α)} {T : TS (List α) α} {Q : Set (List α)} (H : HomData L T Q)
include H

lemma HomData.star : ∀ (u : List α) {r : List α}, T.deltaStar T.q0 u = some r →
    canonRel L u r ∧ r ∈ Q := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro r h
    simp only [TS.deltaStar, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rw [H.q0]
    exact ⟨(canonRel_isRightCong L).1.refl _, H.q0mem⟩
  | append_singleton u b ih =>
    intro r h
    rw [deltaStar_snoc] at h
    rcases hu : T.deltaStar T.q0 u with _ | r0
    · simp [hu] at h
    · simp only [hu, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := ih hu
      exact ⟨canonRel_trans (canonRel_append h1 b) (H.hom _ _ _ h), (H.closed _ _ _ h).2⟩

lemma HomData.reach {w : ℕ → α} {n : ℕ} {r : List α} (h : T.reach w n = some r) :
    canonRel L (pfx w n) r ∧ r ∈ Q := H.star _ h

/-- The map of transitions into the congruence automaton. -/
@[expose] def phi (L : Set (ℕ → α)) (t : List α × α) : Cls L × α := (Cls.mk' L t.1, t.2)

lemma HomData.inf_subset {w : ℕ → α} {t : List α × α} (ht : t ∈ T.inf w) : t.1 ∈ Q := by
  obtain ⟨n, -, h1, -⟩ := ht 0
  exact (H.reach h1).2

lemma HomData.inf_eq {w : ℕ → α} (hw : T.HasRun w) : phi L '' T.inf w = (TL L).inf w := by
  ext ⟨c, a⟩
  constructor
  · rintro ⟨⟨r, b⟩, hrb, he⟩ N
    simp only [phi, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨n, hn, h1, h2⟩ := hrb N
    refine ⟨n, hn, ?_, h2⟩
    rw [TL_reach]
    exact congrArg some (Cls.mk'_eq_iff.2 (H.reach h1).1)
  · intro h
    obtain ⟨n0, -, h0, -⟩ := h 0
    rw [TL_reach] at h0
    have h0' : Cls.mk' L (pfx w n0) = c := Option.some.inj h0
    have hr := fun n => Option.isSome_iff_exists.1 (hw n)
    obtain ⟨r, hr0⟩ := hr n0
    refine ⟨(r, a), fun N => ?_, ?_⟩
    · obtain ⟨n, hn, h1, h2⟩ := h N
      rw [TL_reach] at h1
      have h1' : Cls.mk' L (pfx w n) = c := Option.some.inj h1
      obtain ⟨r', hr'⟩ := hr n
      have e : canonRel L (pfx w n0) (pfx w n) := Cls.mk'_eq_iff.1 (h0'.trans h1'.symm)
      have : canonRel L r r' := canonRel_trans (canonRel_symm (H.reach hr0).1)
        (canonRel_trans e (H.reach hr').1)
      have := mr_unique (H.mr _ (H.reach hr0).2) (H.mr _ (H.reach hr').2) this
      subst this
      exact ⟨n, hn, hr', h2⟩
    · show phi L (r, a) = (c, a)
      simp only [phi]
      rw [← h0']
      congr 1
      exact Cls.mk'_eq_iff.2 (canonRel_symm (H.reach hr0).1)

lemma HomData.inf_inj {w1 w2 : ℕ → α} (h1 : T.HasRun w1) (h2 : T.HasRun w2)
    (h : (TL L).inf w1 = (TL L).inf w2) : T.inf w1 = T.inf w2 := by
  rw [← H.inf_eq h1, ← H.inf_eq h2] at h
  have key : ∀ {A B : Set (List α × α)}, (∀ t ∈ A, t.1 ∈ Q) → (∀ t ∈ B, t.1 ∈ Q) →
      phi L '' A = phi L '' B → A ⊆ B := by
    intro A B hA hB hAB t ht
    obtain ⟨t', ht', he⟩ : phi L t ∈ phi L '' B := hAB ▸ ⟨t, ht, rfl⟩
    obtain ⟨r, b⟩ := t
    obtain ⟨r', b'⟩ := t'
    simp only [phi, Prod.mk.injEq] at he
    obtain ⟨he1, rfl⟩ := he
    have := mr_unique (H.mr _ (hB _ ht')) (H.mr _ (hA _ ht)) (Cls.mk'_eq_iff.1 he1)
    subst this
    exact ht'
  exact Set.Subset.antisymm (key (fun t ht => H.inf_subset ht) (fun t ht => H.inf_subset ht) h)
    (key (fun t ht => H.inf_subset ht) (fun t ht => H.inf_subset ht) h.symm)

end Hom

section Cons
variable {L : Set (ℕ → α)} {T : TS (List α) α} {Q : Set (List α)}

/-- **Lemma E**: a homomorphic transition system is `Ω`-consistent with every sample consistent
with `L`. -/
theorem HomData.consistent {κ : AccKind} {satL : Set (Cls L × α) → Prop}
    (hsat : (TL L).lang satL = L) (hΩ : satL ∈ κ.type (Cls L × α)) (H : HomData L T Q)
    {S : Sample α} (hS : S.ConsistentWith L) :
    T.OmegaConsistent (κ.type (List α × α)) S := by
  have hΩ' := κ.comap (phi L) hΩ
  have key : ∀ w, T.HasRun w → (satL (phi L '' T.inf w) ↔ w ∈ L) := by
    intro w hw
    rw [H.inf_eq hw]
    have hmem := Set.ext_iff.1 hsat w
    exact ⟨fun h => hmem.1 ⟨TL_hasRun L w, h⟩, fun h => (hmem.2 h).2⟩
  refine ⟨⟨_, hΩ', ?_, ?_⟩, ?_⟩
  · rintro w ⟨hw, hne⟩
    have hr := (TS.hasRun_iff_not_escaping T w).2 hne
    exact ⟨hr, (key w hr).2 (hS.1 hw)⟩
  · refine Set.disjoint_left.2 fun w hw ⟨hr, hs⟩ => ?_
    exact (Set.disjoint_left.1 hS.2 hw) ((key w hr).1 hs)
  · rintro ⟨w1, h1, w2, h2, p, x, ⟨n1, hn1, -, hx1⟩, ⟨n2, hn2, -, hx2⟩⟩
    subst hx1
    have e1 : canonRel L (pfx w1 n1) p := (H.reach hn1).1
    have e2 : canonRel L (pfx w2 n2) p := (H.reach hn2).1
    have hA : prepend (pfx w1 n1) (fun k => w1 (n1 + k)) = w1 := prepend_pfx w1 n1
    have hB : prepend (pfx w2 n2) (fun k => w1 (n1 + k)) = w2 := by
      rw [hx2]; exact prepend_pfx w2 n2
    have := (canonRel_trans e1 (canonRel_symm e2)) (fun k => w1 (n1 + k))
    rw [hA, hB] at this
    exact Set.disjoint_left.1 hS.2 h2 (this.1 (hS.1 h1))

end Cons

/-! ### two prefixes reaching the same state cannot have opposite classes -/

section NC
variable {Q : Type*} (T : TS Q α)

/-- `T` started in `q`. -/
@[expose] def _root_.Papers.arxiv_2108_03735.TS.withStart (T : TS Q α) (q : Q) : TS Q α :=
  { T with q0 := q }

omit [LinearOrder α] in
lemma reach_isSome_le' {w : ℕ → α} {m : ℕ} (h : (T.reach w m).isSome) :
    ∀ n ≤ m, (T.reach w n).isSome := by
  intro n hn
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m hnm ih =>
    refine ih ?_
    rw [TS.reach_succ] at h
    cases hm : T.reach w m <;> simp_all

variable {T}

omit [LinearOrder α] in
lemma reach_prepend {s : List α} {q : Q} (h : T.deltaStar T.q0 s = some q) (w : ℕ → α) (n : ℕ) :
    T.reach (prepend s w) (s.length + n) = (T.withStart q).reach w n := by
  induction n with
  | zero =>
    have : T.reach (prepend s w) s.length = T.deltaStar T.q0 s := by
      change T.deltaStar T.q0 (pfx (prepend s w) s.length) = _
      rw [pfx_prepend]
    rw [add_zero, this, h]; simp [TS.reach_zero, TS.withStart]
  | succ n ih =>
    rw [← add_assoc, TS.reach_succ, TS.reach_succ, ih, prepend_ge]; rfl

omit [LinearOrder α] in
lemma hasRun_prepend {s : List α} {q : Q} (h : T.deltaStar T.q0 s = some q) (w : ℕ → α) :
    T.HasRun (prepend s w) ↔ (T.withStart q).HasRun w := by
  constructor
  · intro hr n; rw [← reach_prepend h]; exact hr _
  · intro hr m
    by_cases hm : m ≤ s.length
    · refine reach_isSome_le' T ?_ m hm
      have := hr 0
      rw [← reach_prepend h w 0, add_zero] at this; exact this
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hm).le
      rw [reach_prepend h]; exact hr n

omit [LinearOrder α] in
lemma inf_prepend {s : List α} {q : Q} (h : T.deltaStar T.q0 s = some q) (w : ℕ → α) :
    T.inf (prepend s w) = (T.withStart q).inf w := by
  ext ⟨r, a⟩
  constructor
  · intro hi N
    obtain ⟨n, hn, h1, h2⟩ := hi (N + s.length)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show s.length ≤ n by omega)
    refine ⟨m, by omega, ?_, ?_⟩
    · rw [← reach_prepend h]; exact h1
    · change prepend s w _ = a at h2; rwa [prepend_ge] at h2
  · intro hi N
    obtain ⟨m, hm, h1, h2⟩ := hi N
    refine ⟨s.length + m, by omega, ?_, ?_⟩
    · rw [reach_prepend h]; exact h1
    · change prepend s w _ = a; rwa [prepend_ge]

omit [LinearOrder α] in
lemma escapes_prepend {s : List α} {q : Q} (h : T.deltaStar T.q0 s = some q) {w : ℕ → α} {p : Q}
    {x : ℕ → α} (he : (T.withStart q).Escapes w p x) : T.Escapes (prepend s w) p x := by
  obtain ⟨n, h1, h2, rfl⟩ := he
  refine ⟨s.length + n, by rw [reach_prepend h]; exact h1, ?_, ?_⟩
  · rw [prepend_ge]; exact h2
  · funext k; rw [add_assoc, prepend_ge]

omit [LinearOrder α] in
theorem _root_.Papers.arxiv_2108_03735.TS.OmegaConsistent.no_same_state
    {Ω : AccType (Q × α)} {S : Sample α}
    (hc : T.OmegaConsistent Ω S) {s1 s2 : List α} {q : Q} (h1 : T.deltaStar T.q0 s1 = some q)
    (h2 : T.deltaStar T.q0 s2 = some q) {w : ℕ → α} (hp : prepend s1 w ∈ S.pos)
    (hn : prepend s2 w ∈ S.neg) : False := by
  obtain ⟨⟨sat, -, hpos, hneg⟩, hind⟩ := hc
  by_cases hr : (T.withStart q).HasRun w
  · have r1 := (hasRun_prepend h1 w).2 hr
    have r2 := (hasRun_prepend h2 w).2 hr
    have p1 := hpos ⟨hp, (TS.hasRun_iff_not_escaping T _).1 r1⟩
    have : prepend s2 w ∈ T.lang sat :=
      ⟨r2, by rw [inf_prepend h2, ← inf_prepend h1]; exact p1.2⟩
    exact Set.disjoint_left.1 hneg hn this
  · have : (T.withStart q).Escaping w := not_not.1 (mt (TS.hasRun_iff_not_escaping _ w).2 hr)
    obtain ⟨p, x, he⟩ := this
    exact hind ⟨_, hp, _, hn, p, x, escapes_prepend h1 he, escapes_prepend h2 he⟩

end NC
end Sprout

end Papers.arxiv_2108_03735
