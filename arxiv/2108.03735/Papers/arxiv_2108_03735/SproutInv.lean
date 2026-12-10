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

public import Papers.arxiv_2108_03735.Sprout

/-!
# Sprout: adding a transition to a fresh state preserves `Ω`-consistency

This is the step in Proposition 8 that the paper leaves implicit: the new state `ûa` is added
without a consistency check.
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*}

section Runs
variable (T : TS (List α) α) (p : List α) (a : α) (q : List α)

lemma reach_isSome_pred {w : ℕ → α} {n : ℕ} (h : (T.reach w (n + 1)).isSome) :
    (T.reach w n).isSome := by
  rw [TS.reach_succ] at h
  cases hn : T.reach w n <;> simp_all

lemma reach_isSome_le {w : ℕ → α} {m : ℕ} (h : (T.reach w m).isSome) :
    ∀ n ≤ m, (T.reach w n).isSome := by
  intro n hn
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m hnm ih => exact ih (reach_isSome_pred T h)

/-- Before the new edge is used, the runs coincide. -/
lemma addEdge_reach (w : ℕ → α) (n : ℕ) (h : ∀ k < n, ¬ (T.reach w k = some p ∧ w k = a)) :
    (addEdge T p a q).reach w n = T.reach w n := by
  induction n with
  | zero => simp [TS.reach_zero, addEdge]
  | succ n ih =>
    have ih' := ih fun k hk => h k (by omega)
    rw [TS.reach_succ, TS.reach_succ, ih']
    rcases hr : T.reach w n with _ | r
    · rfl
    · have := h n (by omega)
      have hne : ¬ (r = p ∧ w n = a) := fun ⟨h1, h2⟩ => this ⟨hr ▸ h1 ▸ rfl, h2⟩
      simp [addEdge, hne]

/-- A word that never uses `(p, a)` has the same run in `T` and `T.addEdge p a q`. -/
lemma addEdge_reach_of_not_hit (w : ℕ → α) (h : ¬ ∃ k, T.reach w k = some p ∧ w k = a) (n : ℕ) :
    (addEdge T p a q).reach w n = T.reach w n :=
  addEdge_reach T p a q w n fun k _ hk => h ⟨k, hk⟩

end Runs

section Fresh
variable {T : TS (List α) α} {p f : List α} {a : α}

/-- Hypotheses on the fresh state `f`: it is not touched by `T`, and `p -a→` is undefined. -/
structure FreshHyp (T : TS (List α) α) (p : List α) (a : α) (f : List α) : Prop where
  undef : T.δ p a = none
  notin : ∀ r b r', T.δ r b = some r' → r ≠ f ∧ r' ≠ f
  q0 : T.q0 ≠ f
  pne : p ≠ f

lemma FreshHyp.reach_ne (H : FreshHyp T p a f) (w : ℕ → α) (n : ℕ) {r : List α}
    (h : T.reach w n = some r) : r ≠ f := by
  induction n generalizing r with
  | zero => simp only [TS.reach_zero, Option.some.injEq] at h; exact h ▸ H.q0
  | succ n ih =>
    rw [TS.reach_succ] at h
    rcases hr : T.reach w n with _ | r0
    · simp [hr] at h
    · simp only [hr, Option.bind_some] at h
      exact (H.notin _ _ _ h).2

lemma FreshHyp.out_none (H : FreshHyp T p a f) (b : α) : (addEdge T p a f).δ f b = none := by
  have hc : ¬ (f = p ∧ b = a) := fun h => H.pne h.1.symm
  simp only [addEdge, hc, ↓reduceIte]
  by_contra h
  obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 h
  exact (H.notin _ _ _ hr').1 rfl

open Classical in
/-- If `w` hits `(p, a)`, take the first hit `k`. -/
lemma first_hit {w : ℕ → α} (h : ∃ k, T.reach w k = some p ∧ w k = a) :
    ∃ k, (T.reach w k = some p ∧ w k = a) ∧ ∀ j < k, ¬ (T.reach w j = some p ∧ w j = a) :=
  ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩

variable (H : FreshHyp T p a f)
include H

/-- Run of a hitting word in `T' = T.addEdge p a f`. -/
lemma hit_run {w : ℕ → α} {k : ℕ} (hk : T.reach w k = some p ∧ w k = a)
    (hmin : ∀ j < k, ¬ (T.reach w j = some p ∧ w j = a)) :
    (∀ j ≤ k, (addEdge T p a f).reach w j = T.reach w j) ∧
    (addEdge T p a f).reach w (k + 1) = some f ∧
    ∀ i, (addEdge T p a f).reach w (k + 2 + i) = none := by
  have e : ∀ j ≤ k, (addEdge T p a f).reach w j = T.reach w j := fun j hj =>
    addEdge_reach T p a f w j fun i hi => hmin i (by omega)
  have s : (addEdge T p a f).reach w (k + 1) = some f := by
    rw [TS.reach_succ, e k le_rfl, hk.1]; simp [addEdge, hk.2]
  refine ⟨e, s, fun i => ?_⟩
  induction i with
  | zero => rw [show k + 2 + 0 = (k + 1) + 1 by rfl, TS.reach_succ, s]; simpa using H.out_none _
  | succ i ih =>
    rw [← add_assoc, show k + 2 + i + 1 = (k + 2 + i) + 1 by rfl, TS.reach_succ, ih]; rfl

/-- Escapes of a hitting word in `T'` and in `T`. -/
lemma hit_escapes {w : ℕ → α} {k : ℕ} (hk : T.reach w k = some p ∧ w k = a)
    (hmin : ∀ j < k, ¬ (T.reach w j = some p ∧ w j = a)) :
    (∀ r x, (addEdge T p a f).Escapes w r x → r = f ∧ x = fun j => w (k + 1 + j)) ∧
    (addEdge T p a f).Escapes w f (fun j => w (k + 1 + j)) ∧
    T.Escapes w p (fun j => w (k + j)) := by
  obtain ⟨e, s, z⟩ := hit_run H hk hmin
  refine ⟨?_, ⟨k + 1, s, H.out_none _, rfl⟩, ⟨k, hk.1, hk.2 ▸ H.undef, rfl⟩⟩
  rintro r x ⟨n, hn, hδ, rfl⟩
  rcases lt_trichotomy n (k + 1) with h | rfl | h
  · exfalso
    rcases Nat.lt_or_ge n k with h' | h'
    · have hs := reach_isSome_le T (w := w) (m := k) (by simp [hk.1]) (n + 1) (by omega)
      have : (addEdge T p a f).reach w (n + 1) = none := by
        rw [TS.reach_succ, hn]; simpa using hδ
      rw [← e (n + 1) (by omega), this] at hs
      simp at hs
    · have hnk : n = k := by omega
      subst hnk
      rw [e n le_rfl, hk.1] at hn
      simp only [Option.some.injEq] at hn; subst hn
      simp [addEdge, hk.2] at hδ
  · rw [s] at hn; simp at hn; exact ⟨hn.symm, rfl⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k + 2 ≤ n by omega)
    rw [z] at hn; simp at hn

omit H in
/-- A word that never uses `(p, a)` behaves identically in `T` and `T'`. -/
lemma nohit_escapes {w : ℕ → α} (h : ¬ ∃ k, T.reach w k = some p ∧ w k = a) (r : List α)
    (x : ℕ → α) : (addEdge T p a f).Escapes w r x ↔ T.Escapes w r x := by
  have e := addEdge_reach_of_not_hit T p a f w h
  constructor
  · rintro ⟨n, hn, hδ, rfl⟩
    rw [e] at hn
    refine ⟨n, hn, ?_, rfl⟩
    by_cases hc : r = p ∧ w n = a
    · exact absurd ⟨n, hc.1 ▸ hn, hc.2⟩ h
    · simpa [addEdge, hc] using hδ
  · rintro ⟨n, hn, hδ, rfl⟩
    refine ⟨n, by rw [e]; exact hn, ?_, rfl⟩
    by_cases hc : r = p ∧ w n = a
    · exact absurd ⟨n, hc.1 ▸ hn, hc.2⟩ h
    · simpa [addEdge, hc] using hδ


lemma escapes_cases (w : ℕ → α) (r : List α) (x : ℕ → α) (h : (addEdge T p a f).Escapes w r x) :
    (r ≠ f ∧ T.Escapes w r x) ∨ (r = f ∧ T.Escapes w p (Stream'.cons a x)) := by
  by_cases hit : ∃ k, T.reach w k = some p ∧ w k = a
  · obtain ⟨k, hk, hmin⟩ := first_hit hit
    obtain ⟨h1, -, h3⟩ := hit_escapes H hk hmin
    obtain ⟨rfl, rfl⟩ := h1 r x h
    refine Or.inr ⟨rfl, ?_⟩
    have e : Stream'.cons a (fun j => w (k + 1 + j)) = fun j => w (k + j) := by
      funext j
      cases j with
      | zero => simp [Stream'.cons, hk.2]
      | succ j => simp [Stream'.cons, add_comm, add_left_comm]
    rw [e]; exact h3
  · have h' := (nohit_escapes hit r x).1 h
    refine Or.inl ⟨?_, h'⟩
    obtain ⟨n, hn, -⟩ := h'
    exact H.reach_ne w n hn

omit H in
lemma not_escaping_iff (w : ℕ → α) (hit : ¬ ∃ k, T.reach w k = some p ∧ w k = a) :
    (addEdge T p a f).Escaping w ↔ T.Escaping w := by
  unfold TS.Escaping
  constructor
  · rintro ⟨r, x, h⟩; exact ⟨r, x, (nohit_escapes hit r x).1 h⟩
  · rintro ⟨r, x, h⟩; exact ⟨r, x, (nohit_escapes hit r x).2 h⟩

lemma hit_escaping (w : ℕ → α) (hit : ∃ k, T.reach w k = some p ∧ w k = a) :
    (addEdge T p a f).Escaping w := by
  obtain ⟨k, hk, hmin⟩ := first_hit hit
  exact ⟨f, _, (hit_escapes H hk hmin).2.1⟩

omit H in
lemma inf_addEdge (w : ℕ → α) (hit : ¬ ∃ k, T.reach w k = some p ∧ w k = a) :
    (addEdge T p a f).inf w = T.inf w := by
  have e := addEdge_reach_of_not_hit T p a f w hit
  ext t; simp only [TS.inf, Set.mem_ofPred_eq, e]

/-- **Adding a transition to a fresh state preserves `Ω`-consistency.** -/
theorem consistent_addEdge_fresh {Ω : AccType (List α × α)} {S : Sample α}
    (hc : T.OmegaConsistent Ω S) : (addEdge T p a f).OmegaConsistent Ω S := by
  obtain ⟨⟨sat, hΩ, hpos, hneg⟩, hind⟩ := hc
  -- a word with a run in `T'` is a non-hitting word and has the same run in `T`
  have key : ∀ w, ¬ (addEdge T p a f).Escaping w →
      ¬ T.Escaping w ∧ (addEdge T p a f).inf w = T.inf w := by
    intro w hw
    have hit : ¬ ∃ k, T.reach w k = some p ∧ w k = a := fun h => hw (hit_escaping H w h)
    exact ⟨fun h => hw ((not_escaping_iff w hit).2 h), inf_addEdge w hit⟩
  refine ⟨⟨sat, hΩ, ?_, ?_⟩, ?_⟩
  · rintro w ⟨hw, hne⟩
    obtain ⟨hne', hinf⟩ := key w hne
    have := hpos ⟨hw, hne'⟩
    exact ⟨(TS.hasRun_iff_not_escaping _ w).2 hne, hinf ▸ this.2⟩
  · refine Set.disjoint_left.2 fun w hw ⟨hr, hs⟩ => ?_
    obtain ⟨hne', hinf⟩ := key w ((TS.hasRun_iff_not_escaping _ w).1 hr)
    exact Set.disjoint_left.1 hneg hw ⟨(TS.hasRun_iff_not_escaping _ w).2 hne', hinf ▸ hs⟩
  · rintro ⟨w1, h1, w2, h2, r, x, e1, e2⟩
    apply hind
    refine ⟨w1, h1, w2, h2, ?_⟩
    rcases escapes_cases H w1 r x e1 with ⟨hr1, t1⟩ | ⟨hr1, t1⟩ <;>
      rcases escapes_cases H w2 r x e2 with ⟨hr2, t2⟩ | ⟨hr2, t2⟩
    · exact ⟨r, x, t1, t2⟩
    · exact absurd hr2 hr1
    · exact absurd hr1 hr2
    · exact ⟨p, _, t1, t2⟩

end Fresh
end Sprout

namespace Sprout
variable {α : Type*} [LinearOrder α]

lemma minBy_some {β : Type*} {f : β → ℕ ×ₗ List α} {s : Set β} {b : β} (h : minBy f s = some b) :
    b ∈ s ∧ ∀ c ∈ s, f b ≤ f c := by
  unfold minBy at h
  split_ifs at h with hh
  cases h
  exact Classical.choose_spec (Set.exists_min_image s f hh.1 hh.2)

omit [LinearOrder α] in
lemma EscPrefix.spec {T : TS (List α) α} {w : ℕ → α} {ua : List α} (h : EscPrefix T w ua) :
    ∃ a û, ua.getLast? = some a ∧ T.deltaStar T.q0 ua.dropLast = some û ∧ T.δ û a = none := by
  obtain ⟨n, p, h1, h2, rfl⟩ := h
  have hl : (List.range (n + 1)).map w = (List.range n).map w ++ [w n] := by
    simp [List.range_succ]
  refine ⟨w n, p, ?_, ?_, h2⟩
  · rw [hl]; simp
  · rw [hl]; simpa [TS.reach] using h1

/-- Invariants of the configurations of Sprout. -/
structure Inv (Ω : AccType (List α × α)) (S : Sample α) (c : Cfg α) : Prop where
  q0 : c.T.q0 = [] ∧ [] ∈ c.Q
  closed : ∀ r b r', c.T.δ r b = some r' → r ∈ c.Q ∧ r' ∈ c.Q
  named : ∀ q ∈ c.Q, q ≠ [] → ∃ v b, q = v ++ [b] ∧ c.T.δ v b = some q
  cons : c.T.OmegaConsistent Ω S

omit [LinearOrder α] in
lemma Inv.deltaStar_mem {Ω S} {c : Cfg α} (H : Inv Ω S c) :
    ∀ (u : List α) (r : List α), c.T.deltaStar c.T.q0 u = some r → r ∈ c.Q := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro r h
           simp only [TS.deltaStar, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
           exact h ▸ H.q0.1 ▸ H.q0.2
  | append_singleton u b ih =>
    intro r h
    simp only [TS.deltaStar, List.foldlM_append] at h
    rcases hu : c.T.deltaStar c.T.q0 u with _ | r0
    · simp [TS.deltaStar] at hu; simp [hu] at h
    · simp [TS.deltaStar] at hu
      simp only [hu, List.foldlM_cons, List.foldlM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_fun_some, Option.bind_some] at h
      exact (H.closed _ _ _ h).2

omit [LinearOrder α] in
lemma Inv.init (Ω : AccType (List α × α)) (S : Sample α) (hΩ : Ω.Nonempty) :
    Inv Ω S (Cfg.init : Cfg α) := by
  have esc : ∀ w : ℕ → α, (initTS : TS (List α) α).Escaping w := fun w =>
    ⟨[], _, 0, by simp [TS.reach_zero, initTS], rfl, rfl⟩
  refine ⟨⟨rfl, by simp [Cfg.init]⟩, ?_, ?_, ?_⟩
  · intro r b r' h; simp [Cfg.init, initTS] at h
  · intro q hq hne; simp only [Cfg.init, Finset.mem_singleton] at hq; exact absurd hq hne
  · obtain ⟨sat, hsat⟩ := hΩ
    refine ⟨⟨sat, hsat, fun w hw => absurd (esc w) hw.2, Set.disjoint_left.2 fun w _ hl =>
      (TS.hasRun_iff_not_escaping _ w).1 hl.1 (esc w)⟩, ?_⟩
    rintro ⟨w1, h1, w2, h2, r, x, ⟨n1, hn1, hd1, rfl⟩, ⟨n2, hn2, hd2, hx⟩⟩
    have z : ∀ (w : ℕ → α) n r, (initTS : TS (List α) α).reach w n = some r → n = 0 := by
      intro w n r h
      rcases n with _ | n
      · rfl
      · exfalso
        rw [TS.reach_succ] at h
        rcases hr : (initTS : TS (List α) α).reach w n with _ | r' <;> simp [initTS] at h
    obtain rfl := z _ _ _ hn1
    obtain rfl := z _ _ _ hn2
    have : w1 = w2 := by
      funext k; have := congrFun hx k; simpa using this
    exact Set.disjoint_left.1 S.disjoint h1 (this ▸ h2)


omit [LinearOrder α] in
lemma addEdge_old {T : TS (List α) α} {û : List α} {a : α} {t v : List α} {b : α} {q : List α}
    (hu : T.δ û a = none) (h : T.δ v b = some q) : (addEdge T û a t).δ v b = some q := by
  have : ¬ (v = û ∧ b = a) := fun ⟨h1, h2⟩ => by subst h1; subst h2; simp [hu] at h
  simp [addEdge, this, h]

/-- One step preserves the invariants. -/
theorem Inv.step {Ω : AccType (List α × α)} {S : Sample α} {c : Cfg α} (H : Inv Ω S c) :
    Inv Ω S (step Ω S c) := by
  unfold Sprout.step
  split
  · exact H
  · rename_i ua hmin
    obtain ⟨hmem, -⟩ := minBy_some hmin
    obtain ⟨w, -, hw⟩ := hmem
    obtain ⟨a, û, hla, hds, hu⟩ := hw.spec
    split
    · exact H
    · rename_i a' ha'
      rw [hla] at ha'
      cases ha'
      split_ifs with hth
      · exact H
      · split
        · rename_i hnone; rw [hds] at hnone; simp at hnone
        · rename_i û' hû'
          rw [hds] at hû'; cases hû'
          have hûQ : û ∈ c.Q := H.deltaStar_mem _ _ hds
          split
          · rename_i q hq
            obtain ⟨⟨hqQ, hqc⟩, -⟩ := minBy_some hq
            refine ⟨H.q0, ?_, ?_, hqc⟩
            · intro r b r' h
              simp only [addEdge] at h
              split_ifs at h with hc
              · cases h; exact ⟨hc.1 ▸ hûQ, hqQ⟩
              · exact H.closed _ _ _ h
            · intro q' hq' hne
              obtain ⟨v, b, rfl, hd⟩ := H.named q' hq' hne
              exact ⟨v, b, rfl, addEdge_old hu hd⟩
          · -- fresh state `ûa`
            have hf : û ++ [a] ∉ c.Q := by
              intro hmemf
              obtain ⟨v, b, hvb, hd⟩ := H.named _ hmemf (by simp)
              obtain ⟨hv, hb⟩ := List.append_inj' hvb rfl
              have hb' := List.singleton_inj.1 hb
              subst hv; subst hb'
              simp [hu] at hd
            have FH : FreshHyp c.T û a (û ++ [a]) :=
              ⟨hu, fun r b r' h => ⟨fun e => hf (e ▸ (H.closed _ _ _ h).1),
                fun e => hf (e ▸ (H.closed _ _ _ h).2)⟩,
               by rw [H.q0.1]; simp, by simp⟩
            refine ⟨⟨H.q0.1, Finset.mem_insert_of_mem H.q0.2⟩, ?_, ?_,
              consistent_addEdge_fresh FH H.cons⟩
            · intro r b r' h
              simp only [addEdge] at h
              split_ifs at h with hc
              · cases h; exact ⟨Finset.mem_insert_of_mem (hc.1 ▸ hûQ), Finset.mem_insert_self _ _⟩
              · have := H.closed _ _ _ h
                exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
            · intro q' hq' hne
              rcases Finset.mem_insert.1 hq' with rfl | hq'
              · exact ⟨û, a, rfl, by simp [addEdge]⟩
              · obtain ⟨v, b, rfl, hd⟩ := H.named q' hq' hne
                exact ⟨v, b, rfl, addEdge_old hu hd⟩

lemma inv_run (Ω : AccType (List α × α)) (S : Sample α) (hΩ : Ω.Nonempty) (k : ℕ) :
    Inv Ω S (run Ω S k) := by
  induction k with
  | zero => exact Inv.init Ω S hΩ
  | succ k ih =>
    rw [run, Function.iterate_succ_apply']
    exact ih.step

end Sprout

end Papers.arxiv_2108_03735
