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

public import Papers.arxiv_2108_03735.Consistency

/-!
# Section 4: the Sprout algorithm (main loop)

States are words (`List α`), as in the paper.  We formalise the main loop of Algorithm 3
abstractly (classically): "`T` is `Ω`-consistent with `S`" is the proposition of Section 2.
`Extend` and `Aut` (the post-processing) are in `SproutFinish.lean`.
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*}

/-- Length-lexicographic order, as a key into a linear order. -/
@[expose] def lkey (u : List α) : ℕ ×ₗ List α := toLex (u.length, u)

lemma lkey_injective : Function.Injective (lkey (α := α)) := by
  intro u v h
  exact (by simpa [lkey] using h : _ ∧ _).2

open Classical in
/-- Adding the transition `p -a→ q`. -/
@[expose] noncomputable def addEdge (T : TS (List α) α) (p : List α) (a : α) (q : List α) :
    TS (List α) α where
  q0 := T.q0
  δ r b := if r = p ∧ b = a then some q else T.δ r b

/-- The initial transition system: one state `ε`, no transitions. -/
@[expose] def initTS : TS (List α) α := ⟨[], fun _ _ => none⟩

/-- `ua` is the escape-prefix of `w` in `T`. -/
@[expose] def EscPrefix (T : TS (List α) α) (w : ℕ → α) (ua : List α) : Prop :=
  ∃ n p, T.reach w n = some p ∧ T.δ p (w n) = none ∧ ua = (List.range (n + 1)).map w

/-- Escape-prefixes of the positive sample words (`Escapes(S₊, T)`). -/
@[expose] def escSet (T : TS (List α) α) (S : Sample α) : Set (List α) :=
  {ua | ∃ w ∈ S.pos, EscPrefix T w ua}

lemma TS.reach_eq_none_of_escape {T : TS (List α) α} {w : ℕ → α} {n : ℕ} {p : List α}
    (h1 : T.reach w n = some p) (h2 : T.δ p (w n) = none) : ∀ k, T.reach w (n + 1 + k) = none := by
  intro k
  induction k with
  | zero => simp [TS.reach_succ, h1, h2]
  | succ k ih => rw [← add_assoc, TS.reach_succ, ih]; rfl

lemma escPrefix_unique {T : TS (List α) α} {w : ℕ → α} {u v : List α}
    (hu : EscPrefix T w u) (hv : EscPrefix T w v) : u = v := by
  obtain ⟨n, p, h1, h2, rfl⟩ := hu
  obtain ⟨n', p', h1', h2', rfl⟩ := hv
  rcases lt_trichotomy n n' with h | rfl | h
  · have := TS.reach_eq_none_of_escape h1 h2 (n' - (n + 1))
    rw [show n + 1 + (n' - (n + 1)) = n' by omega, h1'] at this; simp at this
  · rfl
  · have := TS.reach_eq_none_of_escape h1' h2' (n - (n' + 1))
    rw [show n' + 1 + (n - (n' + 1)) = n by omega, h1] at this; simp at this

lemma escSet_finite (T : TS (List α) α) (S : Sample α) : (escSet T S).Finite := by
  have : escSet T S = ⋃ w ∈ S.pos, {ua | EscPrefix T w ua} := by
    ext; simp [escSet]
  rw [this]
  exact S.pos_finite.biUnion fun w _ =>
    Set.Subsingleton.finite fun u hu v hv => escPrefix_unique hu hv

variable [LinearOrder α]

open Classical in
/-- Pick a `lkey`-minimal element of a finite nonempty set. -/
@[expose] noncomputable def minBy {β : Type*} (f : β → ℕ ×ₗ List α) (s : Set β) : Option β :=
  if h : s.Finite ∧ s.Nonempty then some (Classical.choose (Set.exists_min_image s f h.1 h.2))
  else none

open Classical in
lemma minBy_spec {β : Type*} {f : β → ℕ ×ₗ List α} {s : Set β} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ b, minBy f s = some b ∧ b ∈ s ∧ ∀ c ∈ s, f b ≤ f c := by
  have h : s.Finite ∧ s.Nonempty := ⟨hs, hne⟩
  have := Classical.choose_spec (Set.exists_min_image s f hs hne)
  exact ⟨_, by simp [minBy, h], this.1, this.2⟩

/-- Maximal preperiod length over the sample. -/
@[expose] noncomputable def prefLen (w : ℕ → α) : ℕ :=
  sInf {k | ∃ u v, ∃ hv : v ≠ [], u.length = k ∧ w = upWord u v hv}
/-- Maximal period length over the sample. -/
@[expose] noncomputable def perLen (w : ℕ → α) : ℕ :=
  sInf {k | ∃ u v, ∃ hv : v ≠ [], v.length = k ∧ w = upWord u v hv}

/-- `Thres(S) = l_b + l_e² + 1`. -/
@[expose] noncomputable def thres (S : Sample α) : ℕ :=
  ((S.pos_finite.union S.neg_finite).toFinset.sup prefLen) +
    ((S.pos_finite.union S.neg_finite).toFinset.sup perLen) ^ 2 + 1

/-- Configuration of the main loop: the transition system and its state set. -/
structure Cfg (α : Type*) where
  /-- The current transition system. -/
  T : TS (List α) α
  /-- Its set of states. -/
  Q : Finset (List α)

/-- The initial configuration: the single state `ε` and no transitions. -/
@[expose] def Cfg.init : Cfg α := ⟨initTS, {[]}⟩

/-- One iteration of the main loop of Sprout (identity once the loop has stopped):
take the length-lex minimal escape-prefix `ua`; if `|u| ≤ Thres`, try the states in canonical
order as target of `û -a→ ·` and keep the first one that stays `Ω`-consistent, otherwise
add the new state `ûa`. -/
@[expose] noncomputable def step (Ω : AccType (List α × α)) (S : Sample α) (c : Cfg α) : Cfg α :=
  match minBy lkey (escSet c.T S) with
  | none => c
  | some ua =>
    match ua.getLast? with
    | none => c
    | some a =>
      if thres S < ua.dropLast.length then c else
      match c.T.deltaStar c.T.q0 ua.dropLast with
      | none => c
      | some û =>
        match minBy lkey {q | q ∈ c.Q ∧ (addEdge c.T û a q).OmegaConsistent Ω S} with
        | some q => ⟨addEdge c.T û a q, c.Q⟩
        | none => ⟨addEdge c.T û a (û ++ [a]), insert (û ++ [a]) c.Q⟩

/-- The configurations `T₀, T₁, …` of Sprout. -/
@[expose] noncomputable def run (Ω : AccType (List α × α)) (S : Sample α) (k : ℕ) : Cfg α :=
  (step Ω S)^[k] Cfg.init

end Sprout

end Papers.arxiv_2108_03735
