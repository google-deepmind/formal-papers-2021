module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.NFA
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Automata Definitions and Foundational Bridges (§2, §5.0)

Core definitions and foundational lemmas for partial deterministic finite automata, NFA paths,
Moore diagrams and adjacency matrices, ergodicity, language irreducibility, unambiguity,
subautomata, essentiality, bounded/homogeneous ambiguity, and minimal DFAs for
`"Finitely generated subgroups of free groups as formal languages and their cogrowth"`
(`arXiv:2106.11552v2`).

## Main declarations

- **Partial DFAs (§2)**: `PartialDFA`, `PartialDFA.evalFrom`, `PartialDFA.toNFA`,
  `PartialDFA.toDFA`, `PartialDFA.toDFA_accepts_eq`.
- **NFA paths and Moore diagrams (§2)**: `nfaAdmissiblePath`, `nfaAcceptsPaths`,
  `nfaPathAppend`, `nfaPathSplit`, `NFAIsDeterministic`, `NFAMooreEdge`, `nfaAdjMatrixNat`,
  `nfaAdjMatrixInt`, `nfaAdjMatrixReal`, `nfaAdjMatrixNat_pow_apply`,
  `nfaAdjMatrixReal_pow_apply`.
- **Ergodicity, ambiguity, and essentiality (§2, §5.0)**: `NFAIsErgodic`,
  `LanguageIsIrreducible`, `isIrreducible_accepts_of_isErgodic`,
  `isErgodic_iff_isIrreducible_adjMatrixReal`, `NFAIsUnambiguous`, `NFASubautomaton`,
  `NFAIsEssential`, `NFASubautomaton.IsEssentialPart`, `nfaEssentialStates`,
  `nfaEssentialSubautomaton`, `nfaEssentialSubautomaton_pathLift`,
  `NFAHasHomogeneousAmbiguity`, `NFAHasBoundedAmbiguity`, `IsMinimalDFA`,
  `PartialDFA.IsMinimalPartialDFA`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open scoped Matrix

/-! ### 1. Partial DFAs and NFA Bridges (§2) -/

section PartialDFABridge

/-- A partial deterministic finite automaton over alphabet `α` and state space `Q`, matching the
paper's deterministic transition convention `δ : Q × Σ → {∅} ∪ Q` with single initial state
`start : Q` and accepting state set `accept : Set Q`. -/
@[ext]
structure PartialDFA (α : Type*) (Q : Type*) where
  /-- Partial transition function; `none` denotes no outgoing `a`-transition from `q`. -/
  step : Q → α → Option Q
  /-- Distinguished initial state. -/
  start : Q
  /-- Set of accepting states. -/
  accept : Set Q

namespace PartialDFA

variable {α Q : Type*}

/-- Extended transition function `δ(q, w) ∈ Option Q` of a `PartialDFA`. -/
@[expose]
def evalFrom (M : PartialDFA α Q) (q : Q) : List α → Option Q
  | [] => some q
  | a :: w => (M.step q a).bind (fun q' ↦ M.evalFrom q' w)

@[simp]
theorem evalFrom_nil (M : PartialDFA α Q) (q : Q) : M.evalFrom q [] = some q := rfl

@[simp]
theorem evalFrom_cons (M : PartialDFA α Q) (q : Q) (a : α) (w : List α) :
    M.evalFrom q (a :: w) = (M.step q a).bind (fun q' ↦ M.evalFrom q' w) := rfl

theorem evalFrom_append (M : PartialDFA α Q) (q : Q) (u v : List α) :
    M.evalFrom q (u ++ v) = (M.evalFrom q u).bind (fun q' ↦ M.evalFrom q' v) := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases M.step q a with
    | none => simp
    | some q' => exact ih q'

/-- Underlying `NFA α Q` of a `PartialDFA`, with `step q a := {q' | M.step q a = some q'}` and
singleton initial set `{M.start}`. -/
def toNFA (M : PartialDFA α Q) : NFA α Q where
  step q a := {q' | M.step q a = some q'}
  start := {M.start}
  accept := M.accept

theorem toNFA_def (M : PartialDFA α Q) :
    M.toNFA = ⟨fun q a ↦ {q' | M.step q a = some q'}, {M.start}, M.accept⟩ := by rfl

@[simp]
theorem toNFA_start (M : PartialDFA α Q) : M.toNFA.start = {M.start} := by rfl

@[simp]
theorem toNFA_accept (M : PartialDFA α Q) : M.toNFA.accept = M.accept := by rfl

@[simp]
theorem mem_toNFA_step (M : PartialDFA α Q) (q q' : Q) (a : α) :
    q' ∈ M.toNFA.step q a ↔ M.step q a = some q' := by rfl

theorem toNFA_evalFrom_singleton (M : PartialDFA α Q) (q : Q) (w : List α) :
    M.toNFA.evalFrom {q} w = {q' | M.evalFrom q w = some q'} := by
  induction w generalizing q with
  | nil =>
    ext r
    simp
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton]
    cases h : M.step q a with
    | none =>
      have hem : M.toNFA.step q a = ∅ := by
        ext r; simp [h]
      rw [hem]
      ext r
      have h0 : M.toNFA.evalFrom (∅ : Set Q) w = ∅ := by
        rw [NFA.evalFrom_eq_biUnion_singleton]
        simp
      rw [h0]
      simp [h]
    | some q₁ =>
      have hs : M.toNFA.step q a = {q₁} := by
        ext r; simp [h, eq_comm]
      rw [hs, ih q₁]
      ext r
      simp [h]

/-- Totalized completion `DFA α (Option Q)` of a `PartialDFA`, using `none` as a sink state. -/
def toDFA (M : PartialDFA α Q) : DFA α (Option Q) where
  step
    | none, _ => none
    | some q, a => M.step q a
  start := some M.start
  accept := Option.some '' M.accept

theorem toDFA_def (M : PartialDFA α Q) :
    M.toDFA =
      { step := fun s a ↦ match s with | none => none | some q => M.step q a
        start := some M.start
        accept := Option.some '' M.accept } := by
  have hstep :
      (fun (s : Option Q) (a : α) ↦ match s with | none => none | some q => M.step q a) =
        M.toDFA.step := by
    funext s a
    cases s <;> rfl
  exact congrArg (fun f ↦ DFA.mk f (some M.start) (Option.some '' M.accept)) hstep.symm

@[simp]
theorem toDFA_start (M : PartialDFA α Q) : M.toDFA.start = some M.start := by rfl

@[simp]
theorem toDFA_step_none (M : PartialDFA α Q) (a : α) : M.toDFA.step none a = none := by rfl

@[simp]
theorem toDFA_step_some (M : PartialDFA α Q) (q : Q) (a : α) :
    M.toDFA.step (some q) a = M.step q a := by rfl

@[simp]
theorem some_mem_toDFA_accept_iff (M : PartialDFA α Q) (q : Q) :
    some q ∈ M.toDFA.accept ↔ q ∈ M.accept := by simp [toDFA]

@[simp]
theorem none_notMem_toDFA_accept (M : PartialDFA α Q) : none ∉ M.toDFA.accept := by
  simp [toDFA]

@[simp]
theorem toDFA_evalFrom_none (M : PartialDFA α Q) (w : List α) :
    M.toDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

@[simp]
theorem toDFA_evalFrom_some (M : PartialDFA α Q) (q : Q) (w : List α) :
    M.toDFA.evalFrom (some q) w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons, toDFA_step_some, evalFrom_cons]
    cases h : M.step q a with
    | none => simp
    | some q' => exact ih q'

/-- The completed DFA `M.toDFA` recognizes the exact same language as `M.toNFA`. -/
@[simp]
theorem toDFA_accepts_eq (M : PartialDFA α Q) : M.toDFA.accepts = M.toNFA.accepts := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, toDFA_start, toDFA_evalFrom_some,
    NFA.accepts_eq_acceptsFrom_start, NFA.mem_acceptsFrom, toNFA_start,
    toNFA_evalFrom_singleton, toNFA_accept]
  cases h : M.evalFrom M.start w with
  | none => simp [toDFA]
  | some q => simp [toDFA, eq_comm]

end PartialDFA

end PartialDFABridge

/-! ### 2. NFA Paths, Moore Diagrams, Ergodicity, Ambiguity, and Essentiality (§2, §5.0) -/

section AutomataTheory

variable {α Q : Type*}

/-- An admissible path in `M : NFA α Q` reading `w : List α` is a triple `(s, t, p)` where `s` is
an initial state, `t` is an accepting state, and `p : M.Path s t w`. -/
def nfaAdmissiblePath (M : NFA α Q) (w : List α) : Type _ :=
  {p : Σ s t : Q, M.Path s t w // p.1 ∈ M.start ∧ p.2.1 ∈ M.accept}

theorem nfaAdmissiblePath_def (M : NFA α Q) (w : List α) :
    nfaAdmissiblePath M w =
      {p : Σ s t : Q, M.Path s t w // p.1 ∈ M.start ∧ p.2.1 ∈ M.accept} := by rfl

/-- Number of admissible paths in `M` labeled by `w`. -/
noncomputable def nfaAcceptsPaths (M : NFA α Q) (w : List α) : ℕ :=
  Nat.card (nfaAdmissiblePath M w)

theorem nfaAcceptsPaths_def (M : NFA α Q) (w : List α) :
    nfaAcceptsPaths M w = Nat.card (nfaAdmissiblePath M w) := by rfl

/-- A word `w` is accepted by `M` iff `nfaAdmissiblePath M w` is nonempty. -/
theorem mem_accepts_iff_nonempty_admissiblePath (M : NFA α Q) (w : List α) :
    w ∈ M.accepts ↔ Nonempty (nfaAdmissiblePath M w) := by
  rw [NFA.accepts_iff_exists_path]
  exact ⟨fun ⟨s, hs, t, ht, ⟨p⟩⟩ ↦ ⟨⟨⟨s, t, p⟩, hs, ht⟩⟩,
    fun ⟨⟨⟨s, t, p⟩, hs, ht⟩⟩ ↦ ⟨s, hs, t, ht, ⟨p⟩⟩⟩

private theorem finite_list_length [Finite α] :
    ∀ n : ℕ, Finite {w : List α // w.length = n}
  | 0 => Finite.of_injective (fun _ : {w : List α // w.length = 0} ↦ ())
      fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ _ ↦ by
      cases w₁ with
      | nil =>
        cases w₂ with
        | nil => rfl
        | cons _ _ => simp at h₂
      | cons _ _ => simp at h₁
  | n + 1 => by
    have _ : Finite {w : List α // w.length = n} := finite_list_length n
    let f : {w : List α // w.length = n + 1} → α × {w : List α // w.length = n} :=
      fun ⟨w, hw⟩ ↦ match w, hw with
      | a :: u, hu => (a, ⟨u, Nat.succ.inj hu⟩)
    exact Finite.of_injective f fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ h ↦ by
      cases w₁ with
      | nil => simp at h₁
      | cons a₁ u₁ =>
        cases w₂ with
        | nil => simp at h₂
        | cons a₂ u₂ =>
          simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl

/-- For finite `α` and `Q`, the type `M.Path s t w` is finite. -/
theorem nfaPath_finite [Finite α] [Finite Q] (M : NFA α Q) :
    ∀ (w : List α) (s t : Q), Finite (M.Path s t w)
  | [], s, t => Finite.of_injective (fun _ : M.Path s t [] ↦ ()) fun p₁ p₂ _ ↦ by
      cases p₁; cases p₂; rfl
  | a :: w, s, t => by
    have _ : ∀ r : Q, Finite (M.Path r t w) := fun r ↦ nfaPath_finite M w r t
    let f : M.Path s t (a :: w) → Σ r : Q, M.Path r t w
      | NFA.Path.cons r _ _ _ _ _ p' => ⟨r, p'⟩
    exact Finite.of_injective f fun p₁ p₂ h ↦ by
      cases p₁; cases p₂; cases h; rfl

theorem finite_admissiblePath [Finite α] [Finite Q] (M : NFA α Q) (w : List α) :
    Finite (nfaAdmissiblePath M w) := by
  have _ : ∀ s t : Q, Finite (M.Path s t w) := nfaPath_finite M w
  rw [nfaAdmissiblePath_def]
  exact Subtype.finite

/-- For finite `α, Q`, `w ∈ M.accepts` iff `0 < nfaAcceptsPaths M w`. -/
theorem mem_accepts_iff_acceptsPaths_pos [Finite α] [Finite Q] (M : NFA α Q) (w : List α) :
    w ∈ M.accepts ↔ 0 < nfaAcceptsPaths M w := by
  have _ := finite_admissiblePath M w
  rw [mem_accepts_iff_nonempty_admissiblePath, nfaAcceptsPaths_def, Nat.card_pos_iff]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- Length-first-letter decomposition of `M.Path` along `a :: w`. -/
def nfaPathConsEquiv (M : NFA α Q) (s t : Q) (a : α) (w : List α) :
    M.Path s t (a :: w) ≃ Σ r : {r : Q // r ∈ M.step s a}, M.Path r.1 t w where
  toFun
    | NFA.Path.cons r _ _ _ _ hr p => ⟨⟨r, hr⟩, p⟩
  invFun x := NFA.Path.cons x.1.1 s t a w x.1.2 x.2
  left_inv p := by cases p; rfl
  right_inv _ := rfl

/-- Concatenation of two `NFA.Path`s. -/
def nfaPathAppend (M : NFA α Q) {s m t : Q} {u v : List α} :
    M.Path s m u → M.Path m t v → M.Path s t (u ++ v)
  | NFA.Path.nil _, q => q
  | NFA.Path.cons r s m a u hr p, q => NFA.Path.cons r s t a (u ++ v) hr (nfaPathAppend M p q)

@[simp]
theorem nfaPathAppend_nil_left (M : NFA α Q) {s t : Q} {v : List α} (q : M.Path s t v) :
    nfaPathAppend M (NFA.Path.nil s) q = q := by rfl

@[simp]
theorem nfaPathAppend_cons (M : NFA α Q) {r s m t : Q} {a : α} {u v : List α}
    (hr : r ∈ M.step s a) (p : M.Path r m u) (q : M.Path m t v) :
    nfaPathAppend M (NFA.Path.cons r s m a u hr p) q =
      NFA.Path.cons r s t a (u ++ v) hr (nfaPathAppend M p q) := by rfl

/-- Splitting a path along `u ++ v` into a midpoint state and a pair of paths. -/
def nfaPathSplit (M : NFA α Q) {s t : Q} :
    ∀ (u v : List α), M.Path s t (u ++ v) → Σ m : Q, M.Path s m u × M.Path m t v
  | [], _, p => ⟨s, NFA.Path.nil s, p⟩
  | a :: u, v, p =>
    match p with
    | NFA.Path.cons r _ _ _ _ hr p' =>
      let ⟨m, p₁, p₂⟩ := nfaPathSplit M u v p'
      ⟨m, NFA.Path.cons r s m a u hr p₁, p₂⟩

@[simp]
theorem nfaPathSplit_nil (M : NFA α Q) {s t : Q} (v : List α) (p : M.Path s t ([] ++ v)) :
    nfaPathSplit M [] v p = ⟨s, NFA.Path.nil s, p⟩ := by rfl

@[simp]
theorem nfaPathSplit_cons (M : NFA α Q) {r s t : Q} (a : α) (u v : List α)
    (hr : r ∈ M.step s a) (p' : M.Path r t (u ++ v)) :
    nfaPathSplit M (a :: u) v (NFA.Path.cons r s t a (u ++ v) hr p') =
      let sp := nfaPathSplit M u v p'
      ⟨sp.1, NFA.Path.cons r s sp.1 a u hr sp.2.1, sp.2.2⟩ := by rfl

@[simp]
theorem nfaPathSplit_nfaPathAppend (M : NFA α Q) {s m t : Q} (u v : List α)
    (p₁ : M.Path s m u) (p₂ : M.Path m t v) :
    nfaPathSplit M u v (nfaPathAppend M p₁ p₂) = ⟨m, p₁, p₂⟩ := by
  induction u generalizing s with
  | nil => cases p₁; rfl
  | cons a u ih =>
    cases p₁ with
    | cons r _ _ _ _ hr p₁' => rw [nfaPathAppend_cons, nfaPathSplit_cons, ih p₁']

@[simp]
theorem nfaPathAppend_nfaPathSplit (M : NFA α Q) {s t : Q} (u v : List α)
    (p : M.Path s t (u ++ v)) :
    nfaPathAppend M (nfaPathSplit M u v p).2.1 (nfaPathSplit M u v p).2.2 = p := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    cases p with
    | cons r _ _ _ _ hr p' =>
      change nfaPathAppend M
          (nfaPathSplit M (a :: u) v (NFA.Path.cons r s t a (u ++ v) hr p')).2.1
          (nfaPathSplit M (a :: u) v (NFA.Path.cons r s t a (u ++ v) hr p')).2.2 =
        NFA.Path.cons r s t a (u ++ v) hr p'
      rw [nfaPathSplit_cons, nfaPathAppend_cons, ih p']

/-- Path uniqueness in deterministic automata given the starting state and word. -/
theorem nfaPath_subsingleton_of_isDeterministic {M : NFA α Q}
    (hdet : ∀ q a, (M.step q a).Subsingleton) :
    ∀ (s t₁ t₂ : Q) (w : List α) (p₁ : M.Path s t₁ w) (p₂ : M.Path s t₂ w),
      (⟨t₁, p₁⟩ : Σ t, M.Path s t w) = ⟨t₂, p₂⟩
  | _, _, _, [], NFA.Path.nil _, NFA.Path.nil _ => rfl
  | s, t₁, t₂, a :: w, NFA.Path.cons r₁ _ _ _ _ h₁ p₁,
      NFA.Path.cons r₂ _ _ _ _ h₂ p₂ => by
    obtain rfl : r₁ = r₂ := hdet s a h₁ h₂
    cases nfaPath_subsingleton_of_isDeterministic hdet r₁ t₁ t₂ w p₁ p₂
    rfl

/-- An NFA `M` is deterministic if from every state `q` and every input symbol `a`, there is at
most one target state `q' ∈ M.step q a`. -/
def NFAIsDeterministic (M : NFA α Q) : Prop :=
  ∀ q a, (M.step q a).Subsingleton

theorem nfaIsDeterministic_def (M : NFA α Q) :
    NFAIsDeterministic M ↔ ∀ q a, (M.step q a).Subsingleton := Iff.rfl

theorem PartialDFA.toNFA_isDeterministic (M : PartialDFA α Q) :
    NFAIsDeterministic M.toNFA := fun q a q₁ h₁ q₂ h₂ ↦ by
  rw [M.mem_toNFA_step] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

theorem dfa_toNFA_isDeterministic (M : DFA α Q) : NFAIsDeterministic M.toNFA :=
  fun _ _ _ h₁ _ h₂ ↦ h₁.trans h₂.symm

/-- A directed labeled edge `(q, a, q')` in the Moore diagram `G_A` of `M : NFA α Q`. -/
@[expose]
def NFAMooreEdge (M : NFA α Q) : Type _ :=
  {e : Q × α × Q // e.2.2 ∈ M.step e.1 e.2.1}

theorem nfaMooreEdge_def (M : NFA α Q) :
    NFAMooreEdge M = {e : Q × α × Q // e.2.2 ∈ M.step e.1 e.2.1} := by rfl

/-- Adjacency matrix of the Moore diagram of `M` over `ℕ`. -/
noncomputable def nfaAdjMatrixNat [Fintype α] (M : NFA α Q) : Matrix Q Q ℕ := by
  classical
  exact Matrix.of fun q q' ↦ (Finset.univ.filter fun a : α ↦ q' ∈ M.step q a).card

theorem nfaAdjMatrixNat_def [Fintype α] (M : NFA α Q) :
    nfaAdjMatrixNat M = Matrix.of fun q q' ↦ by
      classical exact (Finset.univ.filter fun a : α ↦ q' ∈ M.step q a).card := by rfl

@[simp]
theorem nfaAdjMatrixNat_apply [Fintype α] (M : NFA α Q) (q q' : Q) :
    nfaAdjMatrixNat M q q' = Nat.card {a : α // q' ∈ M.step q a} := by
  classical
  rw [nfaAdjMatrixNat, Matrix.of_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Adjacency matrix of the Moore diagram of `M` over `ℤ`. -/
noncomputable def nfaAdjMatrixInt [Fintype α] (M : NFA α Q) : Matrix Q Q ℤ :=
  (nfaAdjMatrixNat M).map Nat.cast

theorem nfaAdjMatrixInt_def [Fintype α] (M : NFA α Q) :
    nfaAdjMatrixInt M = (nfaAdjMatrixNat M).map Nat.cast := by rfl

@[simp]
theorem nfaAdjMatrixInt_apply [Fintype α] (M : NFA α Q) (q q' : Q) :
    nfaAdjMatrixInt M q q' = (nfaAdjMatrixNat M q q' : ℤ) := by rfl

/-- Adjacency matrix of the Moore diagram of `M` over `ℝ`. -/
noncomputable def nfaAdjMatrixReal [Fintype α] (M : NFA α Q) : Matrix Q Q ℝ :=
  (nfaAdjMatrixNat M).map Nat.cast

theorem nfaAdjMatrixReal_def [Fintype α] (M : NFA α Q) :
    nfaAdjMatrixReal M = (nfaAdjMatrixNat M).map Nat.cast := by rfl

@[simp]
theorem nfaAdjMatrixReal_apply [Fintype α] (M : NFA α Q) (q q' : Q) :
    nfaAdjMatrixReal M q q' = (nfaAdjMatrixNat M q q' : ℝ) := by rfl

theorem nfaAdjMatrixReal_nonneg [Fintype α] (M : NFA α Q) (q q' : Q) :
    0 ≤ nfaAdjMatrixReal M q q' := by
  rw [nfaAdjMatrixReal_apply]
  exact Nat.cast_nonneg _

/-- Exact count of `M.Path q q' w` summed over all words of length `n` equals
`((nfaAdjMatrixNat M) ^ n) q q'`. -/
theorem nfaAdjMatrixNat_pow_apply [Fintype α] [Fintype Q] [DecidableEq Q] (M : NFA α Q) :
    ∀ (n : ℕ) (q q' : Q),
      ((nfaAdjMatrixNat M) ^ n) q q' =
        Nat.card (Σ w : {w : List α // w.length = n}, M.Path q q' w.1)
  | 0, q, q' => by
    rw [pow_zero, Matrix.one_apply]
    by_cases hqq' : q = q'
    · subst hqq'
      simp only [ite_true]
      let e : (Σ w : {w : List α // w.length = 0}, M.Path q q w.1) ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨⟨[], rfl⟩, NFA.Path.nil q⟩
          left_inv := fun ⟨⟨w, hw⟩, p⟩ ↦ by
            cases w with
            | nil => cases p; rfl
            | cons _ _ => simp at hw
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_unique]
    · simp only [hqq', ite_false]
      have hem : IsEmpty (Σ w : {w : List α // w.length = 0}, M.Path q q' w.1) := by
        refine ⟨fun ⟨⟨w, hw⟩, p⟩ ↦ ?_⟩
        cases w with
        | nil => cases p; exact hqq' rfl
        | cons _ _ => simp at hw
      exact Nat.card_of_isEmpty.symm
  | n + 1, q, q' => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [nfaAdjMatrixNat_pow_apply M n, nfaAdjMatrixNat_apply]
    have _ : Finite {w : List α // w.length = n} := finite_list_length n
    have _ : ∀ (r : Q) (w : {w : List α // w.length = n}), Finite (M.Path r q' w.1) :=
      fun r w ↦ nfaPath_finite M w.1 r q'
    have _ : ∀ r : Q, Finite (Σ w : {w : List α // w.length = n}, M.Path r q' w.1) :=
      fun r ↦ inferInstance
    let e : (Σ w : {w : List α // w.length = n + 1}, M.Path q q' w.1) ≃
        Σ r : Q, {a : α // r ∈ M.step q a} ×
          (Σ w : {w : List α // w.length = n}, M.Path r q' w.1) :=
      { toFun := fun ⟨⟨w, hw⟩, p⟩ ↦ match w, hw, p with
          | a :: u, hu, NFA.Path.cons r _ _ _ _ hr p' =>
            ⟨r, ⟨a, hr⟩, ⟨u, Nat.succ.inj hu⟩, p'⟩
        invFun := fun ⟨r, ⟨a, hr⟩, ⟨u, hu⟩, p'⟩ ↦
          ⟨⟨a :: u, congrArg Nat.succ hu⟩, NFA.Path.cons r q q' a u hr p'⟩
        left_inv := fun ⟨⟨w, hw⟩, p⟩ ↦ by
          cases p with
          | nil => simp at hw
          | cons _ _ _ _ _ _ _ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.card_prod]

/-- Entry `(q, q')` of `(nfaAdjMatrixInt M) ^ k` equals the integer coercion of
`((nfaAdjMatrixNat M) ^ k) q q'`. -/
theorem nfaAdjMatrixInt_pow_apply [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : NFA α Q) (k : ℕ) (q q' : Q) :
    ((nfaAdjMatrixInt M) ^ k) q q' = (((nfaAdjMatrixNat M) ^ k) q q' : ℤ) := by
  rw [nfaAdjMatrixInt_def]
  have hm : (nfaAdjMatrixNat M).map (Nat.castRingHom ℤ) = (nfaAdjMatrixNat M).map Nat.cast := rfl
  rw [← hm, ← Matrix.map_pow, Matrix.map_apply]
  rfl

/-- Entry `(q, q')` of `(nfaAdjMatrixReal M) ^ k` equals the real coercion of
`((nfaAdjMatrixNat M) ^ k) q q'`. -/
theorem nfaAdjMatrixReal_pow_apply [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : NFA α Q) (k : ℕ) (q q' : Q) :
    ((nfaAdjMatrixReal M) ^ k) q q' = (((nfaAdjMatrixNat M) ^ k) q q' : ℝ) := by
  rw [nfaAdjMatrixReal_def]
  have hm : (nfaAdjMatrixNat M).map (Nat.castRingHom ℝ) = (nfaAdjMatrixNat M).map Nat.cast := rfl
  rw [← hm, ← Matrix.map_pow, Matrix.map_apply]
  rfl

/-- An NFA `M` is ergodic if its state space is nonempty and its Moore diagram is strongly
connected. -/
def NFAIsErgodic (M : NFA α Q) : Prop :=
  Nonempty Q ∧ ∀ q q' : Q, ∃ w : List α, Nonempty (M.Path q q' w)

theorem nfaIsErgodic_def (M : NFA α Q) :
    NFAIsErgodic M ↔ Nonempty Q ∧ ∀ q q' : Q, ∃ w : List α, Nonempty (M.Path q q' w) := Iff.rfl

/-- A formal language `L` is irreducible if for any `w₁, w₂ ∈ L` there exists `w` with
`w₁ ++ w ++ w₂ ∈ L`. -/
def LanguageIsIrreducible (L : Language α) : Prop :=
  ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∃ w : List α, w₁ ++ w ++ w₂ ∈ L

theorem languageIsIrreducible_def (L : Language α) :
    LanguageIsIrreducible L ↔ ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∃ w : List α, w₁ ++ w ++ w₂ ∈ L := Iff.rfl

/-- An ergodic automaton recognizes an irreducible language. -/
theorem isIrreducible_accepts_of_isErgodic (M : NFA α Q) (herg : NFAIsErgodic M) :
    LanguageIsIrreducible M.accepts := by
  obtain ⟨_, herg⟩ := herg
  intro w₁ hw₁ w₂ hw₂
  rw [NFA.accepts_iff_exists_path] at hw₁ hw₂
  obtain ⟨s₁, hs₁, t₁, ht₁, ⟨p₁⟩⟩ := hw₁
  obtain ⟨s₂, hs₂, t₂, ht₂, ⟨p₂⟩⟩ := hw₂
  obtain ⟨w, ⟨pw⟩⟩ := herg t₁ s₂
  refine ⟨w, ?_⟩
  rw [NFA.accepts_iff_exists_path]
  exact ⟨s₁, hs₁, t₂, ht₂, ⟨nfaPathAppend M (nfaPathAppend M p₁ pw) p₂⟩⟩

/-- When `Q` is nontrivial, ergodicity of `M` is equivalent to irreducibility of
`nfaAdjMatrixReal M`. -/
theorem isErgodic_iff_isIrreducible_adjMatrixReal [Fintype α] [Finite Q] [Nontrivial Q]
    (M : NFA α Q) :
    NFAIsErgodic M ↔ (nfaAdjMatrixReal M).IsIrreducible := by
  classical
  have _ := Fintype.ofFinite Q
  rw [nfaIsErgodic_def, Matrix.isIrreducible_iff_exists_pow_pos (nfaAdjMatrixReal_nonneg M)]
  constructor
  · rintro ⟨_, herg⟩ q q'
    by_cases hqq' : q = q'
    · subst hqq'
      obtain ⟨r, hr⟩ := exists_ne q
      obtain ⟨w₁, ⟨p₁⟩⟩ := herg q r
      obtain ⟨w₂, ⟨p₂⟩⟩ := herg r q
      have hlen : 0 < (w₁ ++ w₂).length := by
        cases w₁ with
        | nil => cases p₁; exact absurd rfl hr
        | cons _ _ => simp
      refine ⟨(w₁ ++ w₂).length, hlen, ?_⟩
      have _ : Finite {w : List α // w.length = (w₁ ++ w₂).length} := finite_list_length _
      have _ : ∀ w : List α, Finite (M.Path q q w) := fun w ↦ nfaPath_finite M w q q
      rw [nfaAdjMatrixReal_pow_apply, nfaAdjMatrixNat_pow_apply, Nat.cast_pos, Nat.card_pos_iff]
      exact ⟨⟨⟨w₁ ++ w₂, rfl⟩, nfaPathAppend M p₁ p₂⟩, inferInstance⟩
    · obtain ⟨w, ⟨p⟩⟩ := herg q q'
      have hlen : 0 < w.length := by
        cases w with
        | nil => cases p; exact absurd rfl hqq'
        | cons _ _ => simp
      refine ⟨w.length, hlen, ?_⟩
      have _ : Finite {w' : List α // w'.length = w.length} := finite_list_length _
      have _ : ∀ w' : List α, Finite (M.Path q q' w') := fun w' ↦ nfaPath_finite M w' q q'
      rw [nfaAdjMatrixReal_pow_apply, nfaAdjMatrixNat_pow_apply, Nat.cast_pos, Nat.card_pos_iff]
      exact ⟨⟨⟨w, rfl⟩, p⟩, inferInstance⟩
  · intro hirr
    refine ⟨inferInstance, fun q q' ↦ ?_⟩
    obtain ⟨k, _, hk⟩ := hirr q q'
    rw [nfaAdjMatrixReal_pow_apply, Nat.cast_pos, nfaAdjMatrixNat_pow_apply] at hk
    obtain ⟨⟨w, _⟩, p⟩ := (Nat.card_pos_iff.mp hk).1
    exact ⟨w, ⟨p⟩⟩

/-- An NFA `M` is unambiguous if every word admits at most one admissible path. -/
def NFAIsUnambiguous (M : NFA α Q) : Prop :=
  ∀ w : List α, Subsingleton (nfaAdmissiblePath M w)

theorem nfaIsUnambiguous_def (M : NFA α Q) :
    NFAIsUnambiguous M ↔ ∀ w : List α, Subsingleton (nfaAdmissiblePath M w) := Iff.rfl

/-- Uniqueness of admissible paths `(s, t, p)` in an unambiguous NFA. -/
theorem NFAIsUnambiguous.path_eq {M : NFA α Q} (hu : NFAIsUnambiguous M) {w : List α}
    {s₁ s₂ t₁ t₂ : Q} (hs₁ : s₁ ∈ M.start) (ht₁ : t₁ ∈ M.accept)
    (hs₂ : s₂ ∈ M.start) (ht₂ : t₂ ∈ M.accept)
    (p₁ : M.Path s₁ t₁ w) (p₂ : M.Path s₂ t₂ w) :
    (⟨s₁, t₁, p₁⟩ : Σ s t : Q, M.Path s t w) = ⟨s₂, t₂, p₂⟩ :=
  congrArg Subtype.val (@Subsingleton.elim _ (hu w) ⟨⟨s₁, t₁, p₁⟩, hs₁, ht₁⟩
    ⟨⟨s₂, t₂, p₂⟩, hs₂, ht₂⟩)

/-- A deterministic NFA with at most one initial state is unambiguous. -/
theorem isUnambiguous_of_isDeterministic_subsingleton {M : NFA α Q}
    (hdet : NFAIsDeterministic M) (hinit : M.start.Subsingleton) : NFAIsUnambiguous M := by
  refine fun w ↦ ⟨fun ⟨⟨s₁, t₁, p₁⟩, hs₁, ht₁⟩ ⟨⟨s₂, t₂, p₂⟩, hs₂, ht₂⟩ ↦ ?_⟩
  obtain rfl : s₁ = s₂ := hinit hs₁ hs₂
  cases nfaPath_subsingleton_of_isDeterministic hdet s₁ t₁ t₂ w p₁ p₂
  rfl

/-- Subautomaton `S` of `M` over state subset `states ⊆ Q`, with `start ⊆ M.start ∩ states`,
`accept ⊆ M.accept ∩ states`, and induced transitions `M.step q a ∩ states` for `q ∈ states`. -/
@[ext]
structure NFASubautomaton (M : NFA α Q) where
  /-- Active subset of states. -/
  states : Set Q
  /-- Initial states, contained in `M.start ∩ states`. -/
  start : Set Q
  /-- Accepting states, contained in `M.accept ∩ states`. -/
  accept : Set Q
  start_subset : start ⊆ M.start ∩ states
  accept_subset : accept ⊆ M.accept ∩ states

namespace NFASubautomaton

/-- View a `NFASubautomaton` `S` of `M` as an `NFA α Q` whose transitions stay inside `S.states`. -/
noncomputable def toNFA {M : NFA α Q} (S : NFASubautomaton M) : NFA α Q where
  step q a := by classical exact if q ∈ S.states then M.step q a ∩ S.states else ∅
  start := S.start
  accept := S.accept

@[simp]
theorem toNFA_start {M : NFA α Q} (S : NFASubautomaton M) : S.toNFA.start = S.start := by rfl

@[simp]
theorem toNFA_accept {M : NFA α Q} (S : NFASubautomaton M) : S.toNFA.accept = S.accept := by rfl

@[simp]
theorem mem_toNFA_step_iff {M : NFA α Q} (S : NFASubautomaton M) (q r : Q) (a : α) :
    r ∈ S.toNFA.step q a ↔ q ∈ S.states ∧ r ∈ M.step q a ∧ r ∈ S.states := by
  classical
  change r ∈ (if q ∈ S.states then M.step q a ∩ S.states else ∅) ↔ _
  by_cases hq : q ∈ S.states <;> simp [hq]

/-- Embed a path in `S.toNFA` into a path in `M` with identical endpoints and label. -/
@[expose]
def pathToNFA {M : NFA α Q} (S : NFASubautomaton M) :
    ∀ {s t : Q} {w : List α}, S.toNFA.Path s t w → M.Path s t w
  | s, _, _, NFA.Path.nil _ => NFA.Path.nil s
  | s, t, a :: w, NFA.Path.cons r _ _ _ _ hr p =>
    NFA.Path.cons r s t a w ((S.mem_toNFA_step_iff s r a).mp hr).2.1 (pathToNFA S p)

@[simp]
theorem pathToNFA_nil {M : NFA α Q} (S : NFASubautomaton M) (s : Q) :
    S.pathToNFA (NFA.Path.nil s) = NFA.Path.nil s := rfl

theorem pathToNFA_append {M : NFA α Q} (S : NFASubautomaton M) {s m t : Q} {u v : List α}
    (p₁ : S.toNFA.Path s m u) (p₂ : S.toNFA.Path m t v) :
    S.pathToNFA (nfaPathAppend S.toNFA p₁ p₂) =
      nfaPathAppend M (S.pathToNFA p₁) (S.pathToNFA p₂) := by
  induction p₁ with
  | nil => rfl
  | cons r s m a u hr p₁ ih => simp [nfaPathAppend_cons, pathToNFA, ih]

/-- Every vertex on a path in `S.toNFA` (with `s ∈ S.states`) lies in `S.states`. -/
theorem target_mem_states_of_path {M : NFA α Q} (S : NFASubautomaton M) :
    ∀ {s t : Q} {w : List α}, s ∈ S.states → S.toNFA.Path s t w → t ∈ S.states
  | _, _, [], hs, NFA.Path.nil _ => hs
  | s, _, _ :: _, _, NFA.Path.cons r _ _ _ _ hr p =>
    target_mem_states_of_path S ((S.mem_toNFA_step_iff s r _).mp hr).2.2 p

end NFASubautomaton

/-- An NFA `M` is essential if every state `q : Q` lies on at least one admissible path. -/
def NFAIsEssential (M : NFA α Q) : Prop :=
  ∀ q : Q, ∃ s ∈ M.start, ∃ t ∈ M.accept, ∃ w₁ w₂ : List α,
    Nonempty (M.Path s q w₁) ∧ Nonempty (M.Path q t w₂)

theorem nfaIsEssential_def (M : NFA α Q) :
    NFAIsEssential M ↔
      ∀ q : Q, ∃ s ∈ M.start, ∃ t ∈ M.accept, ∃ w₁ w₂ : List α,
        Nonempty (M.Path s q w₁) ∧ Nonempty (M.Path q t w₂) := Iff.rfl

/-- Essentiality relative to the active state subset `S.states` of a subautomaton `S`, together
with language preservation `S.toNFA.accepts = M.accepts`. -/
def NFASubautomaton.IsEssentialPart {M : NFA α Q} (S : NFASubautomaton M) : Prop :=
  S.toNFA.accepts = M.accepts ∧
    ∀ q ∈ S.states, ∃ s ∈ S.start, ∃ t ∈ S.accept, ∃ w₁ w₂ : List α,
      Nonempty (S.toNFA.Path s q w₁) ∧ Nonempty (S.toNFA.Path q t w₂)

theorem NFASubautomaton.isEssentialPart_def {M : NFA α Q} (S : NFASubautomaton M) :
    S.IsEssentialPart ↔
      S.toNFA.accepts = M.accepts ∧
        ∀ q ∈ S.states, ∃ s ∈ S.start, ∃ t ∈ S.accept, ∃ w₁ w₂ : List α,
          Nonempty (S.toNFA.Path s q w₁) ∧ Nonempty (S.toNFA.Path q t w₂) := Iff.rfl

/-- Set of states of `M` lying on at least one admissible path. -/
def nfaEssentialStates (M : NFA α Q) : Set Q :=
  {q : Q | ∃ s ∈ M.start, ∃ t ∈ M.accept, ∃ w₁ w₂ : List α,
    Nonempty (M.Path s q w₁) ∧ Nonempty (M.Path q t w₂)}

@[simp]
theorem mem_nfaEssentialStates_iff (M : NFA α Q) (q : Q) :
    q ∈ nfaEssentialStates M ↔
      ∃ s ∈ M.start, ∃ t ∈ M.accept, ∃ w₁ w₂ : List α,
        Nonempty (M.Path s q w₁) ∧ Nonempty (M.Path q t w₂) := Iff.rfl

/-- Canonical essential part subautomaton of `M : NFA α Q` (§5 Lemma `lem-on-essential-part`). -/
def nfaEssentialSubautomaton (M : NFA α Q) : NFASubautomaton M where
  states := nfaEssentialStates M
  start := M.start ∩ nfaEssentialStates M
  accept := M.accept ∩ nfaEssentialStates M
  start_subset := fun _ h ↦ h
  accept_subset := fun _ h ↦ h

@[simp]
theorem nfaEssentialSubautomaton_states (M : NFA α Q) :
    (nfaEssentialSubautomaton M).states = nfaEssentialStates M := by rfl

@[simp]
theorem nfaEssentialSubautomaton_start (M : NFA α Q) :
    (nfaEssentialSubautomaton M).start = M.start ∩ nfaEssentialStates M := by rfl

@[simp]
theorem nfaEssentialSubautomaton_accept (M : NFA α Q) :
    (nfaEssentialSubautomaton M).accept = M.accept ∩ nfaEssentialStates M := by rfl

/-- Lift a path in `M` whose endpoints lie in `nfaEssentialStates M` to a path in
`(nfaEssentialSubautomaton M).toNFA`. -/
def nfaEssentialSubautomaton_pathLift {M : NFA α Q} :
    ∀ {s t : Q} {w : List α},
      M.Path s t w → s ∈ nfaEssentialStates M → t ∈ nfaEssentialStates M →
      (nfaEssentialSubautomaton M).toNFA.Path s t w
  | s, _, [], NFA.Path.nil _, _, _ => NFA.Path.nil s
  | s, t, a :: w, NFA.Path.cons r _ _ _ _ hr p, hs, ht => by
    have hr_ess : r ∈ nfaEssentialStates M := by
      obtain ⟨s₀, hs₀, _, _, u, _, ⟨pu⟩, _⟩ := hs
      obtain ⟨_, _, t₁, ht₁, _, v, _, ⟨pv⟩⟩ := ht
      refine ⟨s₀, hs₀, t₁, ht₁, u ++ [a], w ++ v, ?_, ?_⟩
      · exact ⟨nfaPathAppend M pu (NFA.Path.cons r s r a [] hr (NFA.Path.nil r))⟩
      · exact ⟨nfaPathAppend M p pv⟩
    have hr_step : r ∈ (nfaEssentialSubautomaton M).toNFA.step s a :=
      ((nfaEssentialSubautomaton M).mem_toNFA_step_iff s r a).mpr ⟨hs, hr, hr_ess⟩
    exact NFA.Path.cons r s t a w hr_step (nfaEssentialSubautomaton_pathLift p hr_ess ht)

/-- An automaton `M` has homogeneous ambiguity `k` (`k ≥ 1`) if every nonempty accepted word has
exactly `k` admissible paths. -/
def NFAHasHomogeneousAmbiguity (M : NFA α Q) (k : ℕ) : Prop :=
  0 < k ∧ ∀ w ∈ M.accepts, w ≠ [] → nfaAcceptsPaths M w = k

theorem nfaHasHomogeneousAmbiguity_def (M : NFA α Q) (k : ℕ) :
    NFAHasHomogeneousAmbiguity M k ↔
      0 < k ∧ ∀ w ∈ M.accepts, w ≠ [] → nfaAcceptsPaths M w = k := Iff.rfl

/-- An automaton `M` has bounded ambiguity if there exists `k > 0` bounding `nfaAcceptsPaths M w`
on all `w ∈ M.accepts`. -/
def NFAHasBoundedAmbiguity (M : NFA α Q) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ w ∈ M.accepts, nfaAcceptsPaths M w ≤ k

theorem nfaHasBoundedAmbiguity_def (M : NFA α Q) :
    NFAHasBoundedAmbiguity M ↔ ∃ k : ℕ, 0 < k ∧ ∀ w ∈ M.accepts, nfaAcceptsPaths M w ≤ k :=
  Iff.rfl

theorem hasBoundedAmbiguity_of_hasHomogeneousAmbiguity {M : NFA α Q} {k : ℕ}
    (hhom : NFAHasHomogeneousAmbiguity M k) : NFAHasBoundedAmbiguity M := by
  refine ⟨max k (nfaAcceptsPaths M []), lt_of_lt_of_le hhom.1 (le_max_left _ _), fun w hw ↦ ?_⟩
  by_cases hnil : w = []
  · subst hnil; exact le_max_right _ _
  · exact (hhom.2 w hw hnil).le.trans (le_max_left _ _)

theorem hasBoundedAmbiguity_of_isUnambiguous [Finite α] [Finite Q] {M : NFA α Q}
    (hu : NFAIsUnambiguous M) : NFAHasBoundedAmbiguity M := by
  refine ⟨1, zero_lt_one, fun w _ ↦ ?_⟩
  have _ := hu w
  have _ := finite_admissiblePath M w
  rw [nfaAcceptsPaths_def, Finite.card_le_one_iff_subsingleton]
  exact hu w

/-- A DFA `M : DFA α Q` is minimal if `Q` is finite and no finite DFA recognizing `M.accepts`
has fewer states. -/
def IsMinimalDFA {α Q : Type*} (M : DFA α Q) : Prop :=
  Finite Q ∧
    ∀ (Q' : Type) [Finite Q'] (M' : DFA α Q'), M'.accepts = M.accepts → Nat.card Q ≤ Nat.card Q'

theorem isMinimalDFA_def {α Q : Type*} (M : DFA α Q) :
    IsMinimalDFA M ↔
      Finite Q ∧
        ∀ (Q' : Type) [Finite Q'] (M' : DFA α Q'),
          M'.accepts = M.accepts → Nat.card Q ≤ Nat.card Q' := Iff.rfl

theorem IsMinimalDFA.finite {α Q : Type*} {M : DFA α Q} (hmin : IsMinimalDFA M) : Finite Q :=
  hmin.1

/-- Minimality of a finite DFA extends to comparison DFAs `M' : DFA α Q'` in any universe. -/
theorem IsMinimalDFA.le_card {α Q Q' : Type*} [Finite Q'] {M : DFA α Q}
    (hmin : IsMinimalDFA M) (M' : DFA α Q') (hM' : M'.accepts = M.accepts) :
    Nat.card Q ≤ Nat.card Q' := by
  have _ := Fintype.ofFinite Q'
  let e := Fintype.equivFin Q'
  have hle := hmin.2 (Fin (Fintype.card Q')) (M'.reindex e) (by rw [DFA.accepts_reindex, hM'])
  simpa [Nat.card_eq_fintype_card] using hle

/-- Minimal partial DFA: every state is reachable from `start`, lies on a path to an accepting
state, and distinct states have distinct accepted future languages. -/
def PartialDFA.IsMinimalPartialDFA (M : PartialDFA α Q) : Prop :=
  (∀ q : Q, ∃ w : List α, M.evalFrom M.start w = some q) ∧
    (∀ q : Q, ∃ w : List α, ∃ t ∈ M.accept, M.evalFrom q w = some t) ∧
    ∀ q₁ q₂ : Q,
      (∀ w : List α, (∃ t₁ ∈ M.accept, M.evalFrom q₁ w = some t₁) ↔
        (∃ t₂ ∈ M.accept, M.evalFrom q₂ w = some t₂)) → q₁ = q₂

theorem PartialDFA.isMinimalPartialDFA_def (M : PartialDFA α Q) :
    M.IsMinimalPartialDFA ↔
      (∀ q : Q, ∃ w : List α, M.evalFrom M.start w = some q) ∧
        (∀ q : Q, ∃ w : List α, ∃ t ∈ M.accept, M.evalFrom q w = some t) ∧
        ∀ q₁ q₂ : Q,
          (∀ w : List α, (∃ t₁ ∈ M.accept, M.evalFrom q₁ w = some t₁) ↔
            (∃ t₂ ∈ M.accept, M.evalFrom q₂ w = some t₂)) → q₁ = q₂ := Iff.rfl

end AutomataTheory

end Papers.arxiv_2106_11552
