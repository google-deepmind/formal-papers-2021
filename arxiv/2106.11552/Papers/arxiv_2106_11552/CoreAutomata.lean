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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2106_11552.AutomataDefs
public import Papers.arxiv_2106_11552.AutomataEntropy
public import Papers.arxiv_2106_11552.CoreAndStallings

import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Reduced-Word Product Automaton and Minimal Core DFA $\mathcal{D}_H$ (§5.1–§5.2)

Formalization of Sections 5.1 and 5.2 (and the state count formula of Section 6.2) of
Darbinyan, Grigorchuk, and Shaikh, *Finitely generated subgroups of free groups as formal
languages and their cogrowth* (`arXiv:2106.11552v2`):

- **Reduced-word automaton $\mathcal{A}_{F_m}$ (§5.1)**: `reducedWordsPartialDFA`,
  `reducedWordsNFA`, `reducedWordsDFA`, `reducedWordsPartialDFA_evalFrom_eq_some_iff`,
  `mem_reducedWordsNFA_accepts_iff`, `mem_reducedWordsDFA_accepts_iff`.
- **Product automaton $\mathcal{A}_H = \mathcal{A}_{\widehat{\Delta}_H} \times \mathcal{A}_{F_m}$
  (§5.1)**: `productCorePartialDFA`, `productCoreNFA`, `productCoreDFA`,
  `productCoreNFA_isDeterministic`, `productCoreNFA_isUnambiguous`, `productCoreNFA_accepts_eq`.
- **Essential core DFA $\mathcal{D}_H$ (§5.2)**: `coreDStateSet`, `CoreDState`, `lem_00_one`,
  `lem_00_two`, `corollary_admissible_path`, `coreDPartialDFA`, `coreDNFA`, `coreDDFA`,
  `coreDSubautomaton`, `coreDSubautomaton_eq_essential`, `coreDSubautomaton_isEssentialPart`,
  `coreDNFA_isEssential`, `coreDNFA_accepts_eq`.
- **State count formula (§6.2)**: `coreDStateEquivSumUnitDart`, `coreDState_finite_of_fg`,
  `natCard_coreDState_eq`, `natCard_coreDState_eq_one_add_sum_vertexDegree`,
  `fintypeCard_coreDState_eq_one_add_sum_vertexDegree`.
- **Minimality (§5.2.1)**: `coreDPartialDFA_isMinimalPartialDFA` and
  `coreDPartialDFA_toDFA_isMinimalDFA`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open TauCeti

/-! ### 1. Reduced-Word Automaton $\mathcal{A}_{F_m}$ (§5.1) -/

section ReducedWordsAutomaton

/-- Partial DFA $\mathcal{A}_{F_m}$ accepting precisely the freely reduced words over
`α × Bool`. State `none` represents $q_0$ and `some a` represents $q_i^\epsilon$. -/
def reducedWordsPartialDFA (α : Type*) [DecidableEq α] :
    PartialDFA (α × Bool) (Option (α × Bool)) where
  step
    | none, b => some (some b)
    | some a, b => if b = (a.1, !a.2) then none else some (some b)
  start := none
  accept := Set.univ

theorem reducedWordsPartialDFA_def (α : Type*) [DecidableEq α] :
    reducedWordsPartialDFA α = {
      step := fun q b ↦ match q with
        | none => some (some b)
        | some a => if b = (a.1, !a.2) then none else some (some b)
      start := none, accept := Set.univ } := by
  have hstep : (fun q b ↦ match q with
        | none => some (some b)
        | some a => if b = (a.1, !a.2) then none else some (some b)) =
        (reducedWordsPartialDFA α).step := by funext q b; cases q <;> rfl
  exact congrArg (fun f ↦ PartialDFA.mk f none Set.univ) hstep.symm

@[simp] theorem reducedWordsPartialDFA_start (α : Type*) [DecidableEq α] :
    (reducedWordsPartialDFA α).start = none := by rfl

@[simp] theorem reducedWordsPartialDFA_accept (α : Type*) [DecidableEq α] :
    (reducedWordsPartialDFA α).accept = Set.univ := by rfl

@[simp] theorem reducedWordsPartialDFA_step_none (α : Type*) [DecidableEq α] (b : α × Bool) :
    (reducedWordsPartialDFA α).step none b = some (some b) := by rfl

@[simp] theorem reducedWordsPartialDFA_step_some (α : Type*) [DecidableEq α] (a b : α × Bool) :
    (reducedWordsPartialDFA α).step (some a) b =
      if b = (a.1, !a.2) then none else some (some b) := by rfl

/-- NFA version of the reduced-word automaton $\mathcal{A}_{F_m}$. -/
def reducedWordsNFA (α : Type*) [DecidableEq α] : NFA (α × Bool) (Option (α × Bool)) :=
  (reducedWordsPartialDFA α).toNFA

theorem reducedWordsNFA_def (α : Type*) [DecidableEq α] :
    reducedWordsNFA α = (reducedWordsPartialDFA α).toNFA := by rfl

@[simp] theorem reducedWordsNFA_start (α : Type*) [DecidableEq α] :
    (reducedWordsNFA α).start = {none} := by
  rw [reducedWordsNFA_def, PartialDFA.toNFA_start, reducedWordsPartialDFA_start]

@[simp] theorem reducedWordsNFA_accept (α : Type*) [DecidableEq α] :
    (reducedWordsNFA α).accept = Set.univ := by
  rw [reducedWordsNFA_def, PartialDFA.toNFA_accept, reducedWordsPartialDFA_accept]

/-- Completed DFA version of the reduced-word automaton $\mathcal{A}_{F_m}$. -/
def reducedWordsDFA (α : Type*) [DecidableEq α] :
    DFA (α × Bool) (Option (Option (α × Bool))) :=
  (reducedWordsPartialDFA α).toDFA

theorem reducedWordsDFA_def (α : Type*) [DecidableEq α] :
    reducedWordsDFA α = (reducedWordsPartialDFA α).toDFA := by rfl

/-- Characterization of `evalFrom` on `reducedWordsPartialDFA` starting from `some a`. -/
theorem reducedWordsPartialDFA_evalFrom_some_eq_some_iff {α : Type*} [DecidableEq α]
    (a : α × Bool) (w : List (α × Bool)) (q : Option (α × Bool)) :
    (reducedWordsPartialDFA α).evalFrom (some a) w = some q ↔
      FreeGroup.IsReduced (a :: w) ∧ q = (a :: w).getLast? := by
  induction w generalizing a with
  | nil => simp [FreeGroup.IsReduced.singleton, eq_comm]
  | cons b w ih =>
    rw [PartialDFA.evalFrom_cons, reducedWordsPartialDFA_step_some]
    by_cases hinv : b = (a.1, !a.2)
    · subst hinv
      simp only [ite_true, Option.bind_none, reduceCtorEq, false_iff, not_and]
      exact fun hred ↦ False.elim (FreeGroup.ne_inv_of_isReduced_cons_cons hred rfl)
    · simp only [hinv, ite_false, Option.bind_some, ih b, List.getLast?_cons_cons,
        FreeGroup.isReduced_cons_cons]
      have hpair : a.1 = b.1 → a.2 = b.2 := by
        intro h1; by_contra h2; apply hinv
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        cases a2 <;> cases b2 <;> simp_all
      exact ⟨fun ⟨hr, hq⟩ ↦ ⟨⟨hpair, hr⟩, hq⟩, fun ⟨⟨_, hr⟩, hq⟩ ↦ ⟨hr, hq⟩⟩

/-- Characterization of `evalFrom` on `reducedWordsPartialDFA` starting from `none`. -/
theorem reducedWordsPartialDFA_evalFrom_none_eq_some_iff {α : Type*} [DecidableEq α]
    (w : List (α × Bool)) (q : Option (α × Bool)) :
    (reducedWordsPartialDFA α).evalFrom none w = some q ↔
      FreeGroup.IsReduced w ∧ q = w.getLast? := by
  cases w with
  | nil => simp [FreeGroup.IsReduced.nil, eq_comm]
  | cons b w =>
    rw [PartialDFA.evalFrom_cons, reducedWordsPartialDFA_step_none, Option.bind_some]
    exact reducedWordsPartialDFA_evalFrom_some_eq_some_iff b w q

/-- Unified characterization of `evalFrom` on `reducedWordsPartialDFA`. -/
theorem reducedWordsPartialDFA_evalFrom_eq_some_iff {α : Type*} [DecidableEq α]
    (r q : Option (α × Bool)) (w : List (α × Bool)) :
    (reducedWordsPartialDFA α).evalFrom r w = some q ↔
      match r with
      | none => FreeGroup.IsReduced w ∧ q = w.getLast?
      | some a => FreeGroup.IsReduced (a :: w) ∧ q = (a :: w).getLast? := by
  cases r with
  | none => exact reducedWordsPartialDFA_evalFrom_none_eq_some_iff w q
  | some a => exact reducedWordsPartialDFA_evalFrom_some_eq_some_iff a w q

/-- `reducedWordsNFA α` recognizes precisely the freely reduced words. -/
theorem mem_reducedWordsNFA_accepts_iff {α : Type*} [DecidableEq α] (w : List (α × Bool)) :
    w ∈ (reducedWordsNFA α).accepts ↔ FreeGroup.IsReduced w := by
  rw [reducedWordsNFA_def, NFA.mem_accepts, PartialDFA.toNFA_start,
    PartialDFA.toNFA_evalFrom_singleton, PartialDFA.toNFA_accept]
  simp only [reducedWordsPartialDFA_start, reducedWordsPartialDFA_accept, Set.mem_univ,
    Set.mem_ofPred_eq, reducedWordsPartialDFA_evalFrom_none_eq_some_iff]
  exact ⟨fun ⟨_, _, hr, _⟩ ↦ hr, fun hr ↦ ⟨w.getLast?, trivial, hr, rfl⟩⟩

/-- `reducedWordsDFA α` recognizes precisely the freely reduced words. -/
theorem mem_reducedWordsDFA_accepts_iff {α : Type*} [DecidableEq α] (w : List (α × Bool)) :
    w ∈ (reducedWordsDFA α).accepts ↔ FreeGroup.IsReduced w := by
  rw [reducedWordsDFA_def, PartialDFA.toDFA_accepts_eq, ← reducedWordsNFA_def]
  exact mem_reducedWordsNFA_accepts_iff w

end ReducedWordsAutomaton

/-! ### 2. Product Automaton $\mathcal{A}_H$ (§5.1) -/

section ProductCoreAutomaton

/-- Product partial DFA $\mathcal{A}_H = \mathcal{A}_{\widehat{\Delta}_H} \times
\mathcal{A}_{F_m}$. -/
noncomputable def productCorePartialDFA {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) :
    PartialDFA (α × Bool) (H.subgroupGraph.graph.V × Option (α × Bool)) where
  step q b :=
    match corePartialStep H q.1 b, (reducedWordsPartialDFA α).step q.2 b with
    | some v', some r' => some (v', r')
    | _, _ => none
  start := (H.subgroupGraph.base, none)
  accept := {q | q.1 = H.subgroupGraph.base}

theorem productCorePartialDFA_def {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    productCorePartialDFA H = {
      step := fun q b ↦
        match corePartialStep H q.1 b, (reducedWordsPartialDFA α).step q.2 b with
        | some v', some r' => some (v', r')
        | _, _ => none
      start := (H.subgroupGraph.base, none), accept := {q | q.1 = H.subgroupGraph.base} } :=
  by rfl

@[simp] theorem productCorePartialDFA_start {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) :
    (productCorePartialDFA H).start = (H.subgroupGraph.base, none) := by rfl

@[simp] theorem mem_productCorePartialDFA_accept_iff {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q : H.subgroupGraph.graph.V × Option (α × Bool)) :
    q ∈ (productCorePartialDFA H).accept ↔ q.1 = H.subgroupGraph.base := by rfl

@[simp] theorem productCorePartialDFA_step_eq_some_iff {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q q' : H.subgroupGraph.graph.V × Option (α × Bool))
    (b : α × Bool) :
    (productCorePartialDFA H).step q b = some q' ↔
      corePartialStep H q.1 b = some q'.1 ∧
        (reducedWordsPartialDFA α).step q.2 b = some q'.2 := by
  rw [productCorePartialDFA_def]; dsimp only
  cases h1 : corePartialStep H q.1 b <;>
    cases h2 : (reducedWordsPartialDFA α).step q.2 b <;>
    simp [Prod.ext_iff, eq_comm]

/-- NFA version of the product automaton $\mathcal{A}_H$. -/
noncomputable def productCoreNFA {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    NFA (α × Bool) (H.subgroupGraph.graph.V × Option (α × Bool)) :=
  (productCorePartialDFA H).toNFA

theorem productCoreNFA_def {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    productCoreNFA H = (productCorePartialDFA H).toNFA := by rfl

@[simp] theorem productCoreNFA_start {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    (productCoreNFA H).start = {(H.subgroupGraph.base, none)} := by
  rw [productCoreNFA_def, PartialDFA.toNFA_start, productCorePartialDFA_start]

@[simp] theorem productCoreNFA_accept {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    (productCoreNFA H).accept = {q | q.1 = H.subgroupGraph.base} := by
  rw [productCoreNFA_def, PartialDFA.toNFA_accept]
  ext q; exact mem_productCorePartialDFA_accept_iff H q

/-- Completed DFA version of the product automaton $\mathcal{A}_H$. -/
noncomputable def productCoreDFA {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    DFA (α × Bool) (Option (H.subgroupGraph.graph.V × Option (α × Bool))) :=
  (productCorePartialDFA H).toDFA

theorem productCoreDFA_def {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    productCoreDFA H = (productCorePartialDFA H).toDFA := by rfl

/-- Extended transition evaluation on `productCorePartialDFA H` splits into transitions on
`coreNFA H` and `reducedWordsPartialDFA α`. -/
theorem productCorePartialDFA_evalFrom_eq_some_iff {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q q' : H.subgroupGraph.graph.V × Option (α × Bool))
    (w : List (α × Bool)) :
    (productCorePartialDFA H).evalFrom q w = some q' ↔
      q'.1 ∈ (coreNFA H).evalFrom {q.1} w ∧
        (reducedWordsPartialDFA α).evalFrom q.2 w = some q'.2 := by
  induction w generalizing q with
  | nil => simp [Prod.ext_iff, eq_comm]
  | cons a w ih =>
    rw [PartialDFA.evalFrom_cons, NFA.evalFrom_cons, NFA.stepSet_singleton,
      PartialDFA.evalFrom_cons, Option.bind_eq_some_iff, Option.bind_eq_some_iff,
      NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨p, hp, hrem⟩
      rw [productCorePartialDFA_step_eq_some_iff] at hp
      obtain ⟨hcore, hred⟩ := (ih p).mp hrem
      exact ⟨⟨p.1, corePartialStep_eq_some_iff.mp hp.1, hcore⟩, ⟨p.2, hp.2, hred⟩⟩
    · rintro ⟨⟨v₁, hv₁, hcore⟩, ⟨r₁, hr₁, hred⟩⟩
      refine ⟨(v₁, r₁), ?_, (ih (v₁, r₁)).mpr ⟨hcore, hred⟩⟩
      exact (productCorePartialDFA_step_eq_some_iff H q (v₁, r₁) a).mpr
        ⟨corePartialStep_eq_some_iff.mpr hv₁, hr₁⟩

/-- Remark `rem:partial/complete_H` (determinism): `productCoreNFA H` is deterministic. -/
theorem productCoreNFA_isDeterministic {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) : NFAIsDeterministic (productCoreNFA H) :=
  (productCorePartialDFA H).toNFA_isDeterministic

/-- Remark `rem:partial/complete_H` (unambiguity): `productCoreNFA H` is unambiguous. -/
theorem productCoreNFA_isUnambiguous {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) : NFAIsUnambiguous (productCoreNFA H) :=
  isUnambiguous_of_isDeterministic_subsingleton (productCoreNFA_isDeterministic H)
    (by simp [Set.subsingleton_singleton])

/-- Proposition (§5.1): `productCoreNFA H` recognizes `subgroupLanguage H`. -/
theorem productCoreNFA_accepts_eq {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    (productCoreNFA H).accepts = subgroupLanguage H := by
  ext w
  rw [productCoreNFA_def, NFA.mem_accepts, PartialDFA.toNFA_start,
    PartialDFA.toNFA_evalFrom_singleton, PartialDFA.toNFA_accept,
    ← coreNFA_accepts_inter_isReduced H]
  simp only [productCorePartialDFA_start, Set.mem_ofPred_eq,
    mem_productCorePartialDFA_accept_iff, productCorePartialDFA_evalFrom_eq_some_iff,
    reducedWordsPartialDFA_evalFrom_none_eq_some_iff]
  change (∃ q : H.subgroupGraph.graph.V × Option (α × Bool), q.1 = H.subgroupGraph.base ∧
      q.1 ∈ (coreNFA H).evalFrom {H.subgroupGraph.base} w ∧ FreeGroup.IsReduced w ∧
      q.2 = w.getLast?) ↔
    w ∈ (coreNFA H).accepts ∧ FreeGroup.IsReduced w
  constructor
  · rintro ⟨q, hbase, hcore, hred, _⟩
    exact ⟨(NFA.mem_accepts).mpr ⟨q.1, by simp [hbase],
      by simpa [coreNFA_start] using hcore⟩, hred⟩
  · rintro ⟨hacc, hred⟩
    obtain ⟨t, ht, hcore⟩ := (NFA.mem_accepts).mp hacc
    rw [coreNFA_accept, Set.mem_singleton_iff] at ht
    rw [coreNFA_start] at hcore; subst ht
    exact ⟨(H.subgroupGraph.base, w.getLast?), rfl, hcore, hred, rfl⟩

/-- `productCoreDFA H` recognizes `subgroupLanguage H`. -/
theorem productCoreDFA_accepts_eq {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    (productCoreDFA H).accepts = subgroupLanguage H := by
  rw [productCoreDFA_def, PartialDFA.toDFA_accepts_eq, ← productCoreNFA_def]
  exact productCoreNFA_accepts_eq H

end ProductCoreAutomaton

/-! ### 3. Essential Automaton $\mathcal{D}_H$ (§5.2) -/

section CoreDAutomaton

/-- Local quiver instance for `H.subgroupGraph.graph`. -/
local instance instQuiverSubgroupGraphCoreAut {α : Type*} (H : Subgroup (FreeGroup α)) :
    Quiver H.subgroupGraph.graph.V :=
  H.subgroupGraph.graph.toQuiver

/-- State set $Q_{\mathcal{D}_H} \subseteq \widehat{V} \times Q_{F_m}$ (§5.2). -/
def coreDStateSet {α : Type*} (H : Subgroup (FreeGroup α)) :
    Set (H.subgroupGraph.graph.V × Option (α × Bool)) :=
  {(H.subgroupGraph.base, none)} ∪
    {q | ∃ (v : H.subgroupGraph.graph.V) (a : α × Bool), q = (v, some a) ∧
      ∃ e : H.subgroupGraph.graph.E,
        H.subgroupGraph.graph.tgt e = v ∧ H.subgroupGraph.label e = a}

theorem coreDStateSet_def {α : Type*} (H : Subgroup (FreeGroup α)) :
    coreDStateSet H =
      {(H.subgroupGraph.base, none)} ∪
        {q | ∃ (v : H.subgroupGraph.graph.V) (a : α × Bool), q = (v, some a) ∧
          ∃ e : H.subgroupGraph.graph.E,
            H.subgroupGraph.graph.tgt e = v ∧ H.subgroupGraph.label e = a} := by rfl

theorem mem_coreDStateSet_start {α : Type*} (H : Subgroup (FreeGroup α)) :
    (H.subgroupGraph.base, none) ∈ coreDStateSet H := Or.inl rfl

@[simp] theorem mem_coreDStateSet_none_iff {α : Type*} (H : Subgroup (FreeGroup α))
    (v : H.subgroupGraph.graph.V) :
    (v, none) ∈ coreDStateSet H ↔ v = H.subgroupGraph.base := by
  rw [coreDStateSet_def]; simp

@[simp] theorem mem_coreDStateSet_pair {α : Type*} (H : Subgroup (FreeGroup α))
    (v : H.subgroupGraph.graph.V) (a : α × Bool) :
    (v, some a) ∈ coreDStateSet H ↔
      ∃ e : H.subgroupGraph.graph.E,
        H.subgroupGraph.graph.tgt e = v ∧ H.subgroupGraph.label e = a := by
  rw [coreDStateSet_def]
  simp only [Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, and_false,
    Set.mem_ofPred_eq, Option.some.injEq, false_or]
  exact ⟨fun ⟨_, _, ⟨h1, h2⟩, e, he1, he2⟩ ↦ ⟨e, h1 ▸ he1, h2 ▸ he2⟩,
    fun ⟨e, he1, he2⟩ ↦ ⟨v, a, ⟨rfl, rfl⟩, e, he1, he2⟩⟩

/-- Subtype of states $Q_{\mathcal{D}_H}$ of $\mathcal{D}_H$. -/
@[expose] def CoreDState {α : Type*} (H : Subgroup (FreeGroup α)) : Type _ :=
  {q // q ∈ coreDStateSet H}

/-- Extensionality for `CoreDState H`. -/
@[ext] theorem CoreDState.ext {α : Type*} {H : Subgroup (FreeGroup α)} {q₁ q₂ : CoreDState H}
    (h : q₁.1 = q₂.1) : q₁ = q₂ := Subtype.ext h

/-- Constructor for `CoreDState H`. -/
def CoreDState.mk {α : Type*} {H : Subgroup (FreeGroup α)}
    (q : H.subgroupGraph.graph.V × Option (α × Bool)) (hq : q ∈ coreDStateSet H) :
    CoreDState H := ⟨q, hq⟩

/-- Projection from `CoreDState H` to the product state space. -/
def CoreDState.val {α : Type*} {H : Subgroup (FreeGroup α)} (q : CoreDState H) :
    H.subgroupGraph.graph.V × Option (α × Bool) := q.1

@[simp] theorem CoreDState.val_mk {α : Type*} {H : Subgroup (FreeGroup α)}
    (q : H.subgroupGraph.graph.V × Option (α × Bool)) (hq : q ∈ coreDStateSet H) :
    (CoreDState.mk q hq).val = q := by rfl

/-- Initial state $q^* = (v_0, q_0)$ in `CoreDState H`. -/
def CoreDState.mk_start {α : Type*} (H : Subgroup (FreeGroup α)) : CoreDState H :=
  ⟨(H.subgroupGraph.base, none), mem_coreDStateSet_start H⟩

@[simp] theorem CoreDState.val_mk_start {α : Type*} (H : Subgroup (FreeGroup α)) :
    (CoreDState.mk_start H).val = (H.subgroupGraph.base, none) := by rfl

/-- State `(tgt e, some (label e))` in `CoreDState H` associated to a dart `e`. -/
def CoreDState.mk_dart {α : Type*} (H : Subgroup (FreeGroup α))
    (e : H.subgroupGraph.graph.E) : CoreDState H :=
  ⟨(H.subgroupGraph.graph.tgt e, some (H.subgroupGraph.label e)),
    (mem_coreDStateSet_pair H _ _).mpr ⟨e, rfl, rfl⟩⟩

@[simp] theorem CoreDState.val_mk_dart {α : Type*} (H : Subgroup (FreeGroup α))
    (e : H.subgroupGraph.graph.E) :
    (CoreDState.mk_dart H e).val =
      (H.subgroupGraph.graph.tgt e, some (H.subgroupGraph.label e)) := by rfl

/-- Every step of `productCorePartialDFA H` lands inside `coreDStateSet H`. -/
theorem productCorePartialDFA_step_mem_coreDStateSet {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {q q' : H.subgroupGraph.graph.V × Option (α × Bool)}
    {b : α × Bool} (h : (productCorePartialDFA H).step q b = some q') :
    q' ∈ coreDStateSet H := by
  rw [productCorePartialDFA_step_eq_some_iff] at h
  obtain ⟨e, _, ht, hl⟩ := mem_coreNFA_step_iff.mp (corePartialStep_eq_some_iff.mp h.1)
  have hr : q'.2 = some b := by
    have h2 := h.2
    cases hq2 : q.2 with
    | none => rw [hq2, reducedWordsPartialDFA_step_none] at h2; exact (Option.some.inj h2).symm
    | some a =>
      rw [hq2, reducedWordsPartialDFA_step_some] at h2
      split_ifs at h2; exact (Option.some.inj h2).symm
  rcases q' with ⟨v', r'⟩; dsimp only at hr; subst hr
  exact (mem_coreDStateSet_pair H v' b).mpr ⟨e, ht, hl⟩

/-- Evaluation of any word from a state in `coreDStateSet H` remains in `coreDStateSet H`. -/
theorem productCorePartialDFA_evalFrom_mem_coreDStateSet {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {q q' : H.subgroupGraph.graph.V × Option (α × Bool)}
    (hq : q ∈ coreDStateSet H) :
    ∀ w : List (α × Bool), (productCorePartialDFA H).evalFrom q w = some q' →
      q' ∈ coreDStateSet H
  | [], h => Option.some.inj h ▸ hq
  | b :: w, h => by
    rw [PartialDFA.evalFrom_cons, Option.bind_eq_some_iff] at h
    obtain ⟨_, hp, hrem⟩ := h
    exact productCorePartialDFA_evalFrom_mem_coreDStateSet H
      (productCorePartialDFA_step_mem_coreDStateSet H hp) w hrem

private theorem subgroupGraph_word_cast {α : Type*} {H : Subgroup (FreeGroup α)}
    {a b a' b' : H.subgroupGraph.graph.V} (ha : a = a') (hb : b = b')
    (p : H.subgroupGraph.graph.Path a b) :
    H.subgroupGraph.word (p.cast ha hb) = H.subgroupGraph.word p := by subst ha hb; rfl

/-- **Lemma `lem-00` (1)** (§5.2): a reduced path in `coreNFA H` from `base` to `v` ending in
letter `a` puts `(v, some a)` in `coreDStateSet H` and evaluates to `(v, some a)` in
`productCorePartialDFA H`. -/
theorem lem_00_one {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α))
    {v : H.subgroupGraph.graph.V} {w : List (α × Bool)} {a : α × Bool}
    (hp : (coreNFA H).Path H.subgroupGraph.base v w)
    (hred : FreeGroup.IsReduced w) (hlast : w.getLast? = some a) :
    (v, some a) ∈ coreDStateSet H ∧
      (productCorePartialDFA H).evalFrom (H.subgroupGraph.base, none) w = some (v, some a) := by
  have heval_core : v ∈ (coreNFA H).evalFrom {H.subgroupGraph.base} w :=
    (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨hp⟩
  obtain ⟨q, hq⟩ := (coreNFA_evalFrom_iff_exists_path H H.subgroupGraph.base v w).mp heval_core
  have hmem : (v, some a) ∈ coreDStateSet H := by
    cases q with
    | nil => rw [H.subgroupGraph.word_nil] at hq; subst hq; simp at hlast
    | cons _ e =>
      rw [H.subgroupGraph.word_cons] at hq; subst hq
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        Option.some.injEq] at hlast
      exact (mem_coreDStateSet_pair H v a).mpr ⟨e.1, e.2.2, hlast⟩
  exact ⟨hmem, (productCorePartialDFA_evalFrom_eq_some_iff H _ _ w).mpr
    ⟨heval_core, (reducedWordsPartialDFA_evalFrom_none_eq_some_iff w (some a)).mpr
      ⟨hred, hlast.symm⟩⟩⟩

/-- **Lemma `lem-00` (2)** (§5.2): every `(v, some a) ∈ coreDStateSet H` is reached along some
reduced accepted word `w₁ ++ [a] ++ w₂ ∈ subgroupLanguage H` with prefix `w₁ ++ [a]` arriving at
`(v, some a)`. -/
theorem lem_00_two {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α))
    {v : H.subgroupGraph.graph.V} {a : α × Bool}
    (hv : (v, some a) ∈ coreDStateSet H) :
    ∃ w₁ w₂ : List (α × Bool),
      w₁ ++ [a] ++ w₂ ∈ subgroupLanguage H ∧
        (productCorePartialDFA H).evalFrom (H.subgroupGraph.base, none) (w₁ ++ [a]) =
          some (v, some a) := by
  obtain ⟨e, htgt, hlab⟩ := (mem_coreDStateSet_pair H v a).mp hv
  obtain ⟨p, _, _, hp_red, hdarts, _, _⟩ := exists_reduced_closed_path_mem_once H e
  have he_mem : e ∈ SerreGraph.Path.darts H.subgroupGraph.graph p := by rw [hdarts]; simp
  obtain ⟨p₁, p₂, hp_eq⟩ :=
    SerreGraph.Path.exists_eq_cons_comp_of_mem_darts H.subgroupGraph.graph p he_mem
  let w₁ := H.subgroupGraph.word p₁
  let w₂ := H.subgroupGraph.word p₂
  have hword : H.subgroupGraph.word p = w₁ ++ [a] ++ w₂ := by
    rw [hp_eq, H.subgroupGraph.word_comp, H.subgroupGraph.word_cons, SerreGraph.dart_val, hlab]
  have hword_red : FreeGroup.IsReduced (w₁ ++ [a] ++ w₂) :=
    hword ▸ H.subgroupGraph_isFolded.isReduced_word H.subgroupGraph p hp_red
  have hmem_H : FreeGroup.mk (w₁ ++ [a] ++ w₂) ∈ H := by
    have hsub := H.subgroupGraph.read_mem_subgroup p
    rwa [H.subgroupGraph_subgroup, H.subgroupGraph.read_eq_mk_word, hword] at hsub
  let p₁e : H.subgroupGraph.graph.Path H.subgroupGraph.base v :=
    (p₁.cons (H.subgroupGraph.graph.dart e)).cast rfl htgt
  have hp₁e_word : H.subgroupGraph.word p₁e = w₁ ++ [a] := by
    rw [subgroupGraph_word_cast rfl htgt, H.subgroupGraph.word_cons, SerreGraph.dart_val, hlab]
  obtain ⟨pnfa⟩ := (NFA.mem_evalFrom_iff_nonempty_path).mp
    ((coreNFA_evalFrom_iff_exists_path H H.subgroupGraph.base v (w₁ ++ [a])).mpr ⟨p₁e, hp₁e_word⟩)
  refine ⟨w₁, w₂, mem_subgroupLanguage_iff.mpr ⟨hword_red, hmem_H⟩,
    (lem_00_one H pnfa (hword_red.infix (List.prefix_append _ w₂).isInfix) ?_).2⟩
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]

/-- **Corollary `corollary-admissible-path`** (§5.2): `coreDStateSet H` is precisely the set of
essential states of `productCoreNFA H`. -/
theorem corollary_admissible_path {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α))
    (q : H.subgroupGraph.graph.V × Option (α × Bool)) :
    q ∈ coreDStateSet H ↔ q ∈ nfaEssentialStates (productCoreNFA H) := by
  constructor
  · intro hq
    rcases q with ⟨v, _ | a⟩
    · rw [mem_coreDStateSet_none_iff] at hq; subst hq
      exact (mem_nfaEssentialStates_iff _ _).mpr ⟨(H.subgroupGraph.base, none), by simp,
        (H.subgroupGraph.base, none), by simp, [], [], ⟨NFA.Path.nil _⟩, ⟨NFA.Path.nil _⟩⟩
    · obtain ⟨w₁, w₂, hL, heval⟩ := lem_00_two H hq
      have hacc : (w₁ ++ [a]) ++ w₂ ∈ (productCoreNFA H).accepts := by
        simpa [productCoreNFA_accepts_eq, List.append_assoc] using hL
      obtain ⟨s, hs, t, ht, ⟨p⟩⟩ := (NFA.accepts_iff_exists_path).mp hacc
      rw [productCoreNFA_start, Set.mem_singleton_iff] at hs; subst hs
      let sp := nfaPathSplit (productCoreNFA H) (w₁ ++ [a]) w₂ p
      have hm_eval : (productCorePartialDFA H).evalFrom (H.subgroupGraph.base, none) (w₁ ++ [a]) =
          some sp.1 := by
        have hm : sp.1 ∈ (productCorePartialDFA H).toNFA.evalFrom
            {(H.subgroupGraph.base, none)} (w₁ ++ [a]) :=
          (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨sp.2.1⟩
        rwa [PartialDFA.toNFA_evalFrom_singleton] at hm
      have hm_eq : sp.1 = (v, some a) := Option.some.inj (hm_eval.symm.trans heval)
      exact (mem_nfaEssentialStates_iff _ _).mpr ⟨(H.subgroupGraph.base, none), by simp, t, ht,
        w₁ ++ [a], w₂, ⟨hm_eq ▸ sp.2.1⟩, ⟨hm_eq ▸ sp.2.2⟩⟩
  · intro hq
    obtain ⟨s, hs, _, _, w₁, _, ⟨p₁⟩, _⟩ := (mem_nfaEssentialStates_iff _ _).mp hq
    rw [productCoreNFA_start, Set.mem_singleton_iff] at hs; subst hs
    have heval : (productCorePartialDFA H).evalFrom (H.subgroupGraph.base, none) w₁ = some q := by
      have hm := (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨p₁⟩
      rwa [productCoreNFA_def, PartialDFA.toNFA_evalFrom_singleton, Set.mem_ofPred_eq] at hm
    exact productCorePartialDFA_evalFrom_mem_coreDStateSet H (mem_coreDStateSet_start H) w₁ heval

/-- The essential core partial DFA $\mathcal{D}_H$ (§5.2). -/
noncomputable def coreDPartialDFA {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    PartialDFA (α × Bool) (CoreDState H) where
  step q b :=
    match h : (productCorePartialDFA H).step q.val b with
    | none => none
    | some q' => some ⟨q', productCorePartialDFA_step_mem_coreDStateSet H h⟩
  start := CoreDState.mk_start H
  accept := {q | q.val.1 = H.subgroupGraph.base}

theorem coreDPartialDFA_def {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    coreDPartialDFA H = {
      step := fun q b ↦ match h : (productCorePartialDFA H).step q.val b with
        | none => none
        | some q' => some ⟨q', productCorePartialDFA_step_mem_coreDStateSet H h⟩
      start := CoreDState.mk_start H, accept := {q | q.val.1 = H.subgroupGraph.base} } := by rfl

@[simp] theorem coreDPartialDFA_start {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    (coreDPartialDFA H).start = CoreDState.mk_start H := by rfl

@[simp] theorem mem_coreDPartialDFA_accept_iff {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q : CoreDState H) :
    q ∈ (coreDPartialDFA H).accept ↔ q.val.1 = H.subgroupGraph.base := by rfl

theorem coreDPartialDFA_step_val {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q : CoreDState H) (b : α × Bool) :
    ((coreDPartialDFA H).step q b).map CoreDState.val =
      (productCorePartialDFA H).step q.val b := by
  rw [coreDPartialDFA_def]; dsimp only
  split
  · rename_i heq; exact heq.symm
  · rename_i _ heq; exact heq.symm

@[simp] theorem coreDPartialDFA_step_start {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (b : α × Bool) :
    ((coreDPartialDFA H).step (CoreDState.mk_start H) b).map CoreDState.val =
      (corePartialStep H H.subgroupGraph.base b).map (fun v' ↦ (v', some b)) := by
  rw [coreDPartialDFA_step_val, CoreDState.val_mk_start, productCorePartialDFA_def]
  dsimp only [reducedWordsPartialDFA_step_none]
  cases corePartialStep H H.subgroupGraph.base b <;> rfl

@[simp] theorem coreDPartialDFA_step_pair {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (v : H.subgroupGraph.graph.V) (a : α × Bool)
    (hv : (v, some a) ∈ coreDStateSet H) (b : α × Bool) :
    ((coreDPartialDFA H).step (CoreDState.mk (v, some a) hv) b).map CoreDState.val =
      if b = (a.1, !a.2) then none
      else (corePartialStep H v b).map (fun v' ↦ (v', some b)) := by
  rw [coreDPartialDFA_step_val, CoreDState.val_mk, productCorePartialDFA_def]
  dsimp only; rw [reducedWordsPartialDFA_step_some]
  split_ifs <;> cases corePartialStep H v b <;> rfl

private theorem option_map_coreDState_eq_some_iff {α : Type*} {H : Subgroup (FreeGroup α)}
    {x : Option (CoreDState H)} {y : Option (H.subgroupGraph.graph.V × Option (α × Bool))}
    (h : x.map CoreDState.val = y) (q' : CoreDState H) :
    x = some q' ↔ y = some q'.val := by
  cases x with
  | none => rw [Option.map_none] at h; simp [← h]
  | some p =>
    rw [Option.map_some] at h; rw [← h]
    exact ⟨fun hp ↦ congrArg (fun z ↦ some z.val) (Option.some.inj hp),
      fun hp ↦ congrArg some (CoreDState.ext (Option.some.inj hp))⟩

theorem coreDPartialDFA_step_eq_some_iff {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q q' : CoreDState H) (b : α × Bool) :
    (coreDPartialDFA H).step q b = some q' ↔
      (productCorePartialDFA H).step q.val b = some q'.val :=
  option_map_coreDState_eq_some_iff (coreDPartialDFA_step_val H q b) q'

@[simp] theorem coreDPartialDFA_evalFrom_val {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q : CoreDState H) (w : List (α × Bool)) :
    ((coreDPartialDFA H).evalFrom q w).map CoreDState.val =
      (productCorePartialDFA H).evalFrom q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [PartialDFA.evalFrom_cons, PartialDFA.evalFrom_cons]
    cases hs : (coreDPartialDFA H).step q b with
    | none =>
      have h0 : (productCorePartialDFA H).step q.val b = none := by
        simpa [hs] using (coreDPartialDFA_step_val H q b).symm
      simp [h0]
    | some p =>
      have h1 : (productCorePartialDFA H).step q.val b = some p.val :=
        (coreDPartialDFA_step_eq_some_iff H q p b).mp hs
      simp [h1, ih p]

theorem coreDPartialDFA_evalFrom_eq_some_iff {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q q' : CoreDState H) (w : List (α × Bool)) :
    (coreDPartialDFA H).evalFrom q w = some q' ↔
      (productCorePartialDFA H).evalFrom q.val w = some q'.val :=
  option_map_coreDState_eq_some_iff (coreDPartialDFA_evalFrom_val H q w) q'

/-- NFA presentation of $\mathcal{D}_H$. -/
noncomputable def coreDNFA {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    NFA (α × Bool) (CoreDState H) := (coreDPartialDFA H).toNFA

theorem coreDNFA_def {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    coreDNFA H = (coreDPartialDFA H).toNFA := by rfl

/-- Completed DFA version of $\mathcal{D}_H$ with sink state `none`. -/
noncomputable def coreDDFA {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    DFA (α × Bool) (Option (CoreDState H)) := (coreDPartialDFA H).toDFA

theorem coreDDFA_def {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    coreDDFA H = (coreDPartialDFA H).toDFA := by rfl

/-- Subautomaton presentation of $\mathcal{D}_H$ inside `productCoreNFA H`. -/
noncomputable def coreDSubautomaton {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    NFASubautomaton (productCoreNFA H) where
  states := coreDStateSet H
  start := {(H.subgroupGraph.base, none)}
  accept := {q ∈ coreDStateSet H | q.1 = H.subgroupGraph.base}
  start_subset := fun _ hq ↦ by
    rw [Set.mem_singleton_iff] at hq; subst hq; exact ⟨by simp, mem_coreDStateSet_start H⟩
  accept_subset := fun _ ⟨hq, hbase⟩ ↦ ⟨by simp [hbase], hq⟩

theorem coreDSubautomaton_def {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    coreDSubautomaton H = {
      states := coreDStateSet H, start := {(H.subgroupGraph.base, none)},
      accept := {q ∈ coreDStateSet H | q.1 = H.subgroupGraph.base},
      start_subset := fun _ hq ↦ by
        rw [Set.mem_singleton_iff] at hq; subst hq; exact ⟨by simp, mem_coreDStateSet_start H⟩,
      accept_subset := fun _ ⟨hq, hbase⟩ ↦ ⟨by simp [hbase], hq⟩ } := by rfl

@[simp] theorem coreDSubautomaton_states {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) :
    (coreDSubautomaton H).states = coreDStateSet H := by rfl

@[simp] theorem coreDSubautomaton_start {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) :
    (coreDSubautomaton H).start = {(H.subgroupGraph.base, none)} := by rfl

@[simp] theorem coreDSubautomaton_accept {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) :
    (coreDSubautomaton H).accept = {q ∈ coreDStateSet H | q.1 = H.subgroupGraph.base} := by rfl

/-- `coreDSubautomaton H` coincides with `nfaEssentialSubautomaton (productCoreNFA H)`. -/
theorem coreDSubautomaton_eq_essential {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) :
    coreDSubautomaton H = nfaEssentialSubautomaton (productCoreNFA H) := by
  have hstates : coreDStateSet H = nfaEssentialStates (productCoreNFA H) :=
    Set.ext (corollary_admissible_path H)
  apply NFASubautomaton.ext
  · rw [coreDSubautomaton_states, nfaEssentialSubautomaton_states, hstates]
  · rw [coreDSubautomaton_start, nfaEssentialSubautomaton_start, productCoreNFA_start, ← hstates]
    ext q; simp only [Set.mem_singleton_iff, Set.mem_inter_iff]
    exact ⟨fun hq ↦ ⟨hq, hq ▸ mem_coreDStateSet_start H⟩, fun hq ↦ hq.1⟩
  · rw [coreDSubautomaton_accept, nfaEssentialSubautomaton_accept, productCoreNFA_accept, ← hstates]
    ext q; simp [and_comm]

/-- Proposition `prop-D_H-is-essntial` (§5.2): `coreDSubautomaton H` is the essential part of
`productCoreNFA H` (and is unique among essential parts). -/
theorem coreDSubautomaton_isEssentialPart {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) :
    (coreDSubautomaton H).IsEssentialPart ∧
      ∀ S : NFASubautomaton (productCoreNFA H), S.IsEssentialPart → S = coreDSubautomaton H := by
  rw [coreDSubautomaton_eq_essential]
  exact ⟨(lem_on_essential_part (productCoreNFA H)).1,
    (lem_on_essential_part (productCoreNFA H)).2 (productCoreNFA_isUnambiguous H)⟩

/-- `coreDNFA H` is essential: every state in `CoreDState H` lies on an admissible path. -/
theorem coreDNFA_isEssential {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    NFAIsEssential (coreDNFA H) := by
  rw [nfaIsEssential_def]; intro q
  obtain ⟨s, hs, t, ht, w₁, w₂, ⟨p₁⟩, ⟨p₂⟩⟩ :=
    (mem_nfaEssentialStates_iff _ _).mp ((corollary_admissible_path H q.val).mp q.2)
  rw [productCoreNFA_start, Set.mem_singleton_iff] at hs; subst hs
  rw [productCoreNFA_accept, Set.mem_ofPred_eq] at ht
  have hev1 : (productCorePartialDFA H).evalFrom (H.subgroupGraph.base, none) w₁ = some q.val := by
    have hm := (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨p₁⟩
    rwa [productCoreNFA_def, PartialDFA.toNFA_evalFrom_singleton, Set.mem_ofPred_eq] at hm
  have hev2 : (productCorePartialDFA H).evalFrom q.val w₂ = some t := by
    have hm := (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨p₂⟩
    rwa [productCoreNFA_def, PartialDFA.toNFA_evalFrom_singleton, Set.mem_ofPred_eq] at hm
  let tD : CoreDState H :=
    ⟨t, productCorePartialDFA_evalFrom_mem_coreDStateSet H q.2 w₂ hev2⟩
  refine ⟨CoreDState.mk_start H, ?_, tD, ?_, w₁, w₂, ?_, ?_⟩
  · rw [coreDNFA_def, PartialDFA.toNFA_start, coreDPartialDFA_start, Set.mem_singleton_iff]
  · rw [coreDNFA_def, PartialDFA.toNFA_accept, mem_coreDPartialDFA_accept_iff]; exact ht
  · rw [← NFA.mem_evalFrom_iff_nonempty_path, coreDNFA_def, PartialDFA.toNFA_evalFrom_singleton,
      Set.mem_ofPred_eq, coreDPartialDFA_evalFrom_eq_some_iff]; exact hev1
  · rw [← NFA.mem_evalFrom_iff_nonempty_path, coreDNFA_def, PartialDFA.toNFA_evalFrom_singleton,
      Set.mem_ofPred_eq, coreDPartialDFA_evalFrom_eq_some_iff]; exact hev2

/-- Remark `rem:partial/complete_H2` (determinism): `coreDNFA H` is deterministic. -/
theorem coreDNFA_isDeterministic {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    NFAIsDeterministic (coreDNFA H) := (coreDPartialDFA H).toNFA_isDeterministic

/-- Remark `rem:partial/complete_H2` (unambiguity): `coreDNFA H` is unambiguous. -/
theorem coreDNFA_isUnambiguous {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    NFAIsUnambiguous (coreDNFA H) :=
  isUnambiguous_of_isDeterministic_subsingleton (coreDNFA_isDeterministic H)
    (by simp [coreDNFA, Set.subsingleton_singleton])

/-- `coreDNFA H` recognizes `subgroupLanguage H`. -/
theorem coreDNFA_accepts_eq {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    (coreDNFA H).accepts = subgroupLanguage H := by
  rw [← productCoreNFA_accepts_eq H]; ext w
  simp only [coreDNFA_def, productCoreNFA_def, NFA.mem_accepts, PartialDFA.toNFA_start,
    PartialDFA.toNFA_evalFrom_singleton, PartialDFA.toNFA_accept, coreDPartialDFA_start,
    mem_coreDPartialDFA_accept_iff, Set.mem_ofPred_eq, coreDPartialDFA_evalFrom_eq_some_iff,
    CoreDState.val_mk_start, productCorePartialDFA_start, mem_productCorePartialDFA_accept_iff]
  exact ⟨fun ⟨t, hbase, heval⟩ ↦ ⟨t.val, hbase, heval⟩, fun ⟨t, hbase, heval⟩ ↦
    ⟨⟨t, productCorePartialDFA_evalFrom_mem_coreDStateSet H (mem_coreDStateSet_start H) w heval⟩,
      hbase, heval⟩⟩

/-- `coreDDFA H` recognizes `subgroupLanguage H`. -/
theorem coreDDFA_accepts_eq {α : Type*} [DecidableEq α] (H : Subgroup (FreeGroup α)) :
    (coreDDFA H).accepts = subgroupLanguage H := by
  rw [coreDDFA_def, PartialDFA.toDFA_accepts_eq, ← coreDNFA_def]; exact coreDNFA_accepts_eq H

end CoreDAutomaton

/-! ### 4. State Count Formula for $\mathcal{D}_H$ (§6.2, L802) -/

section StateCount

/-- Explicit equivalence between `CoreDState H` and `Unit ⊕ H.subgroupGraph.graph.E`, using
foldedness (`IsFolded.eq_of_tgt_label`) for uniqueness of the incoming dart with a given label at
each vertex. -/
noncomputable def coreDStateEquivSumUnitDart {α : Type*} (H : Subgroup (FreeGroup α)) :
    CoreDState H ≃ Unit ⊕ H.subgroupGraph.graph.E where
  toFun q := match hq : q.val.2 with
    | none => Sum.inl ()
    | some a => Sum.inr (Classical.choose ((mem_coreDStateSet_pair H q.val.1 a).mp (by
        have hq' : q.val ∈ coreDStateSet H := q.2; rw [← Prod.eta q.val, hq] at hq'; exact hq')))
  invFun
    | Sum.inl () => CoreDState.mk_start H
    | Sum.inr e => CoreDState.mk_dart H e
  left_inv q := by
    rcases q with ⟨⟨v, _ | a⟩, hr⟩
    · have hv : v = H.subgroupGraph.base := (mem_coreDStateSet_none_iff H v).mp hr
      subst hv; rfl
    · have hex := (mem_coreDStateSet_pair H v a).mp hr
      have hspec := Classical.choose_spec hex
      apply CoreDState.ext
      change (CoreDState.mk_dart H (Classical.choose hex)).val = (v, some a)
      rw [CoreDState.val_mk_dart]; exact Prod.ext hspec.1 (congrArg some hspec.2)
  right_inv x := by
    cases x with
    | inl u => cases u; rfl
    | inr e =>
      dsimp only
      have hspec := Classical.choose_spec (⟨e, rfl, rfl⟩ : ∃ e' : H.subgroupGraph.graph.E,
        H.subgroupGraph.graph.tgt e' = H.subgroupGraph.graph.tgt e ∧
          H.subgroupGraph.label e' = H.subgroupGraph.label e)
      exact congrArg Sum.inr
        (H.subgroupGraph_isFolded.eq_of_tgt_label H.subgroupGraph hspec.1 hspec.2)

/-- For a finitely generated subgroup `H`, `CoreDState H` is finite. -/
theorem coreDState_finite_of_fg {α : Type*} {H : Subgroup (FreeGroup α)} (hfg : H.FG) :
    Finite (CoreDState H) := by
  have _ : Finite H.subgroupGraph.graph.E := subgroupGraph_finite_dart_of_fg hfg
  exact Finite.of_equiv (Unit ⊕ H.subgroupGraph.graph.E) (coreDStateEquivSumUnitDart H).symm

/-- State count formula (L802): `Nat.card (CoreDState H) = 1 + Nat.card H.subgroupGraph.graph.E`. -/
theorem natCard_coreDState_eq {α : Type*} {H : Subgroup (FreeGroup α)} (hfg : H.FG) :
    Nat.card (CoreDState H) = 1 + Nat.card H.subgroupGraph.graph.E := by
  have _ : Finite H.subgroupGraph.graph.E := subgroupGraph_finite_dart_of_fg hfg
  rw [Nat.card_congr (coreDStateEquivSumUnitDart H), Nat.card_sum, Nat.card_unique]

private def dartEquivSigmaSrc {α : Type*} (H : Subgroup (FreeGroup α)) :
    H.subgroupGraph.graph.E ≃
      Σ v : H.subgroupGraph.graph.V,
        {e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v} where
  toFun e := ⟨H.subgroupGraph.graph.src e, ⟨e, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨v, ⟨e, rfl⟩⟩; rfl

/-- State count formula in terms of vertex degrees (§6.2, L802):
`|Q_{\mathcal{D}_H}| = 1 + \sum_{v \in \widehat{V}} \deg(v)` (`Nat.card` form). -/
theorem natCard_coreDState_eq_one_add_sum_vertexDegree {α : Type*}
    (H : Subgroup (FreeGroup α)) [Fintype H.subgroupGraph.graph.V] (hfg : H.FG) :
    Nat.card (CoreDState H) =
      1 + ∑ v : H.subgroupGraph.graph.V, vertexDegree H.subgroupGraph.graph v := by
  have _ : Finite H.subgroupGraph.graph.E := subgroupGraph_finite_dart_of_fg hfg
  have _ : ∀ v : H.subgroupGraph.graph.V,
      Finite {e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v} :=
    fun _ ↦ Subtype.finite
  rw [natCard_coreDState_eq hfg, Nat.card_congr (dartEquivSigmaSrc H), Nat.card_sigma]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [vertexDegree_def, outDegree_def]

/-- State count formula in terms of vertex degrees (§6.2, L802, `Fintype.card` form). -/
theorem fintypeCard_coreDState_eq_one_add_sum_vertexDegree {α : Type*}
    (H : Subgroup (FreeGroup α)) [Fintype (CoreDState H)] [Fintype H.subgroupGraph.graph.V] :
    Fintype.card (CoreDState H) =
      1 + ∑ v : H.subgroupGraph.graph.V, vertexDegree H.subgroupGraph.graph v := by
  have _ : Finite (Unit ⊕ H.subgroupGraph.graph.E) :=
    Finite.of_equiv (CoreDState H) (coreDStateEquivSumUnitDart H)
  have _ : Finite H.subgroupGraph.graph.E :=
    Finite.of_injective (Sum.inr : H.subgroupGraph.graph.E → Unit ⊕ H.subgroupGraph.graph.E)
      Sum.inr_injective
  have _ : ∀ v : H.subgroupGraph.graph.V,
      Finite {e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v} :=
    fun _ ↦ Subtype.finite
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (coreDStateEquivSumUnitDart H), Nat.card_sum,
    Nat.card_unique, Nat.card_congr (dartEquivSigmaSrc H), Nat.card_sigma]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [vertexDegree_def, outDegree_def]

end StateCount

/-! ### 5. Minimality of $\mathcal{D}_H$ (§5.2.1) -/

section Minimality

private theorem invRev_head?_eq_of_getLast?_eq_some {α : Type*} {w : List (α × Bool)}
    {b : α × Bool} (hb : w.getLast? = some b) :
    (FreeGroup.invRev w).head? = some (b.1, !b.2) := by
  rw [FreeGroup.invRev, List.head?_reverse, List.getLast?_map, hb]; rfl

private theorem coreDPartialDFA_step_inv_eq_none {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {q : CoreDState H} {b : α × Bool} (hq : q.val.2 = some b) :
    (coreDPartialDFA H).step q (b.1, !b.2) = none := by
  have h2 : q.val ∈ coreDStateSet H := q.2
  rw [← Prod.eta q.val, hq] at h2
  have hval := coreDPartialDFA_step_pair H q.val.1 b h2 (b.1, !b.2)
  have hq_eta : q = CoreDState.mk (q.val.1, some b) h2 := CoreDState.ext (Prod.ext rfl hq)
  simp only [ite_true] at hval
  cases hs : (coreDPartialDFA H).step q (b.1, !b.2) with
  | none => rfl
  | some _ => rw [← hq_eta, hs, Option.map_some] at hval; simp at hval

private theorem coreDPartialDFA_evalFrom_invRev_eq_none {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {q : CoreDState H} {b : α × Bool} (hq : q.val.2 = some b)
    {w₂ : List (α × Bool)} (hb : w₂.getLast? = some b) :
    (coreDPartialDFA H).evalFrom q (FreeGroup.invRev w₂) = none := by
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp (invRev_head?_eq_of_getLast?_eq_some hb)
  rw [hrest, PartialDFA.evalFrom_cons, coreDPartialDFA_step_inv_eq_none H hq, Option.bind_none]

private theorem coreDPartialDFA_reach_info {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {q : CoreDState H} {w : List (α × Bool)}
    (hw : (coreDPartialDFA H).evalFrom (CoreDState.mk_start H) w = some q) :
    (∃ p : H.subgroupGraph.graph.Path H.subgroupGraph.base q.val.1, H.subgroupGraph.word p = w) ∧
      FreeGroup.IsReduced w ∧ q.val.2 = w.getLast? := by
  rw [coreDPartialDFA_evalFrom_eq_some_iff, CoreDState.val_mk_start,
    productCorePartialDFA_evalFrom_eq_some_iff,
    reducedWordsPartialDFA_evalFrom_none_eq_some_iff] at hw
  exact ⟨(coreNFA_evalFrom_iff_exists_path H H.subgroupGraph.base q.val.1 w).mp hw.1, hw.2⟩

private theorem mem_subgroupLanguage_of_coreD_accepts {α : Type*} [DecidableEq α]
    {H : Subgroup (FreeGroup α)} {u : List (α × Bool)} (hu : u ∈ subgroupLanguage H) :
    ∃ t ∈ (coreDPartialDFA H).accept,
      (coreDPartialDFA H).evalFrom (CoreDState.mk_start H) u = some t := by
  rw [← coreDNFA_accepts_eq H, coreDNFA_def, NFA.mem_accepts, PartialDFA.toNFA_start,
    PartialDFA.toNFA_evalFrom_singleton, PartialDFA.toNFA_accept] at hu
  simpa [coreDPartialDFA_start] using hu

private theorem coreDPartialDFA_not_eq_of_none_some {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {q₁ q₂ : CoreDState H}
    (hq1 : q₁.val.2 = none) {b : α × Bool} (hq2 : q₂.val.2 = some b)
    (hreach : ∀ q : CoreDState H,
      ∃ w : List (α × Bool), (coreDPartialDFA H).evalFrom (coreDPartialDFA H).start w = some q)
    (hfut : ∀ w : List (α × Bool),
      (∃ t₁ ∈ (coreDPartialDFA H).accept, (coreDPartialDFA H).evalFrom q₁ w = some t₁) ↔
        (∃ t₂ ∈ (coreDPartialDFA H).accept, (coreDPartialDFA H).evalFrom q₂ w = some t₂)) :
    False := by
  have hq1_eq : q₁ = CoreDState.mk_start H := by
    apply CoreDState.ext; rcases q₁ with ⟨⟨v₁, r₁⟩, hr₁⟩
    change r₁ = none at hq1; subst hq1
    exact Prod.ext ((mem_coreDStateSet_none_iff H v₁).mp hr₁) rfl
  subst hq1_eq
  by_cases hv : q₂.val.1 = H.subgroupGraph.base
  · obtain ⟨w₂, hw₂⟩ := hreach q₂; rw [coreDPartialDFA_start] at hw₂
    obtain ⟨⟨p₂, hp₂w⟩, hw₂_red, hlast⟩ := coreDPartialDFA_reach_info H hw₂
    have hinv_mem : FreeGroup.invRev w₂ ∈ subgroupLanguage H := by
      rw [invRev_mem_subgroupLanguage_iff, ← coreNFA_accepts_inter_isReduced H]
      refine ⟨(mem_coreNFA_accepts_iff H w₂).mpr ⟨p₂.cast rfl hv, ?_⟩, hw₂_red⟩
      rw [subgroupGraph_word_cast rfl hv, hp₂w]
    obtain ⟨t₁, ht₁, hev₁⟩ := mem_subgroupLanguage_of_coreD_accepts hinv_mem
    obtain ⟨_, _, hev₂⟩ := (hfut (FreeGroup.invRev w₂)).mp ⟨t₁, ht₁, hev₁⟩
    rw [coreDPartialDFA_evalFrom_invRev_eq_none H hq2 (hq2 ▸ hlast).symm] at hev₂
    simp at hev₂
  · obtain ⟨t₂, ht₂, hev₂⟩ := (hfut []).mp ⟨CoreDState.mk_start H, rfl, rfl⟩
    rw [PartialDFA.evalFrom_nil, Option.some.injEq] at hev₂; subst hev₂; exact hv ht₂

/-- Theorem (§5.2.1): the partial DFA `coreDPartialDFA H` is minimal for every subgroup `H`
and every alphabet `α`. -/
theorem coreDPartialDFA_isMinimalPartialDFA {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) : (coreDPartialDFA H).IsMinimalPartialDFA := by
  rw [PartialDFA.isMinimalPartialDFA_def]
  have hess := (nfaIsEssential_def (coreDNFA H)).mp (coreDNFA_isEssential H)
  have hreach : ∀ q : CoreDState H,
      ∃ w : List (α × Bool), (coreDPartialDFA H).evalFrom (coreDPartialDFA H).start w = some q := by
    intro q; obtain ⟨s, hs, _, _, w₁, _, ⟨p₁⟩, _⟩ := hess q
    rw [coreDNFA_def, PartialDFA.toNFA_start, Set.mem_singleton_iff] at hs; subst hs
    have hm := (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨p₁⟩
    rw [coreDNFA_def, PartialDFA.toNFA_evalFrom_singleton, Set.mem_ofPred_eq] at hm; exact ⟨w₁, hm⟩
  have hcoreach : ∀ q : CoreDState H,
      ∃ w : List (α × Bool), ∃ t ∈ (coreDPartialDFA H).accept,
        (coreDPartialDFA H).evalFrom q w = some t := by
    intro q; obtain ⟨_, _, t, ht, _, w₂, _, ⟨p₂⟩⟩ := hess q
    rw [coreDNFA_def, PartialDFA.toNFA_accept] at ht
    have hm := (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨p₂⟩
    rw [coreDNFA_def, PartialDFA.toNFA_evalFrom_singleton, Set.mem_ofPred_eq] at hm
    exact ⟨w₂, t, ht, hm⟩
  refine ⟨hreach, hcoreach, fun q₁ q₂ hacc ↦ ?_⟩
  rcases hq1 : q₁.val.2 with _ | a <;> rcases hq2 : q₂.val.2 with _ | b
  · apply CoreDState.ext; rcases q₁ with ⟨⟨v₁, r₁⟩, hr₁⟩; rcases q₂ with ⟨⟨v₂, r₂⟩, hr₂⟩
    change r₁ = none at hq1; change r₂ = none at hq2; subst hq1 hq2
    exact Prod.ext (((mem_coreDStateSet_none_iff H v₁).mp hr₁).trans
      ((mem_coreDStateSet_none_iff H v₂).mp hr₂).symm) rfl
  · exact False.elim (coreDPartialDFA_not_eq_of_none_some H hq1 hq2 hreach hacc)
  · exact False.elim (coreDPartialDFA_not_eq_of_none_some H hq2 hq1 hreach fun w ↦ (hacc w).symm)
  · obtain ⟨w₁, hw₁⟩ := hreach q₁; obtain ⟨w₂, hw₂⟩ := hreach q₂
    rw [coreDPartialDFA_start] at hw₁ hw₂
    obtain ⟨⟨p₁, hp₁w⟩, hw₁_red, hlast₁⟩ := coreDPartialDFA_reach_info H hw₁
    obtain ⟨⟨p₂, hp₂w⟩, hw₂_red, hlast₂⟩ := coreDPartialDFA_reach_info H hw₂
    obtain ⟨w, t₁, ht₁, hq₁w⟩ := hcoreach q₁
    obtain ⟨t₂, ht₂, hq₂w⟩ := (hacc w).mp ⟨t₁, ht₁, hq₁w⟩
    have hacc_mem : ∀ {q : CoreDState H} {u v : List (α × Bool)} {t : CoreDState H},
        (coreDPartialDFA H).evalFrom (CoreDState.mk_start H) u = some q →
        (coreDPartialDFA H).evalFrom q v = some t → t ∈ (coreDPartialDFA H).accept →
        FreeGroup.mk (u ++ v) ∈ H := by
      intro q u v t hu hv ht
      have hu' : u ++ v ∈ (coreDNFA H).accepts := by
        rw [coreDNFA_def, NFA.mem_accepts, PartialDFA.toNFA_start,
          PartialDFA.toNFA_evalFrom_singleton, PartialDFA.toNFA_accept]
        refine ⟨t, ht, ?_⟩
        rw [Set.mem_ofPred_eq, coreDPartialDFA_start, PartialDFA.evalFrom_append, hu,
          Option.bind_some]; exact hv
      rw [coreDNFA_accepts_eq] at hu'; exact (mem_subgroupLanguage_iff.mp hu').2
    have hmul_mem : FreeGroup.mk w₁ * (FreeGroup.mk w₂)⁻¹ ∈ H := by
      have heq : FreeGroup.mk w₁ * (FreeGroup.mk w₂)⁻¹ =
          FreeGroup.mk (w₁ ++ w) * (FreeGroup.mk (w₂ ++ w))⁻¹ := by
        simp only [← FreeGroup.mul_mk, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      rw [heq]; exact H.mul_mem (hacc_mem hw₁ hq₁w ht₁) (H.inv_mem (hacc_mem hw₂ hq₂w ht₂))
    have hv_eq : q₁.val.1 = q₂.val.1 := by
      refine (H.subgroupGraph_isFolded.eq_tgt_iff_read_mul_inv_mem H.subgroupGraph p₁ p₂).mpr ?_
      rwa [H.subgroupGraph.read_eq_mk_word, H.subgroupGraph.read_eq_mk_word, hp₁w, hp₂w,
        H.subgroupGraph_subgroup]
    by_cases hab : a = b
    · exact CoreDState.ext (Prod.ext hv_eq (hq1.trans (hab ▸ hq2.symm)))
    · exfalso
      have hcomb_red : FreeGroup.IsReduced (w₁ ++ FreeGroup.invRev w₂) := by
        refine isReduced_append_of_getLast?_ne hw₁_red hw₂_red.invRev fun x hx y hy hinv ↦ ?_
        rw [← hlast₁, hq1, Option.mem_def, Option.some.injEq] at hx
        rw [invRev_head?_eq_of_getLast?_eq_some (hq2 ▸ hlast₂).symm, Option.mem_def,
          Option.some.injEq] at hy
        rw [← hx, ← hy] at hinv; apply hab
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases a2 <;> cases b2 <;> simp_all
      obtain ⟨s₁, hs₁, hs₁_eval⟩ := mem_subgroupLanguage_of_coreD_accepts
        (mem_subgroupLanguage_iff.mpr ⟨hcomb_red, by rwa [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]⟩)
      rw [PartialDFA.evalFrom_append, hw₁, Option.bind_some] at hs₁_eval
      obtain ⟨_, _, hs₂_eval⟩ := (hacc (FreeGroup.invRev w₂)).mp ⟨s₁, hs₁, hs₁_eval⟩
      rw [coreDPartialDFA_evalFrom_invRev_eq_none H hq2 (hq2 ▸ hlast₂).symm] at hs₂_eval
      simp at hs₂_eval

/-- Theorem (§5.2.1): when `α` is nonempty and `H` is finitely generated, the completed DFA
`coreDDFA H` is a minimal DFA (`IsMinimalDFA`). -/
theorem coreDPartialDFA_toDFA_isMinimalDFA {α : Type*} [DecidableEq α] [Nonempty α]
    {H : Subgroup (FreeGroup α)} (hfg : H.FG) : IsMinimalDFA (coreDDFA H) := by
  rw [isMinimalDFA_iff_accessible_distinguishable]
  have _ : Finite (CoreDState H) := coreDState_finite_of_fg hfg
  obtain ⟨hreach, hcoreach, hdist⟩ :=
    (PartialDFA.isMinimalPartialDFA_def (coreDPartialDFA H)).mp
      (coreDPartialDFA_isMinimalPartialDFA H)
  refine ⟨inferInstance, ?_, ?_⟩
  · rintro (_ | q)
    · obtain ⟨a₀⟩ := ‹Nonempty α›
      cases h0 : (coreDPartialDFA H).step (CoreDState.mk_start H) (a₀, true) with
      | none =>
        refine ⟨[(a₀, true)], ?_⟩
        rw [coreDDFA_def, DFA.eval, PartialDFA.toDFA_start, DFA.evalFrom_cons,
          PartialDFA.toDFA_step_some, coreDPartialDFA_start, h0, DFA.evalFrom_nil]
      | some q =>
        have hq2 : q.val.2 = some (a₀, true) := by
          have hs := (coreDPartialDFA_step_eq_some_iff H _ q (a₀, true)).mp h0
          rw [productCorePartialDFA_step_eq_some_iff, CoreDState.val_mk_start,
            reducedWordsPartialDFA_step_none, Option.some.injEq] at hs
          exact hs.2.symm
        have hstep_none : (coreDPartialDFA H).step q (a₀, false) = none :=
          coreDPartialDFA_step_inv_eq_none H hq2
        refine ⟨[(a₀, true), (a₀, false)], ?_⟩
        rw [coreDDFA_def, DFA.eval, PartialDFA.toDFA_start, DFA.evalFrom_cons,
          PartialDFA.toDFA_step_some, coreDPartialDFA_start, h0, DFA.evalFrom_cons,
          PartialDFA.toDFA_step_some, hstep_none, DFA.evalFrom_nil]
    · obtain ⟨w, hw⟩ := hreach q
      exact ⟨w, by
        rw [coreDDFA_def, DFA.eval, PartialDFA.toDFA_start, PartialDFA.toDFA_evalFrom_some, hw]⟩
  · intro s₁ s₂ hs
    have hnone_not : ∀ w, w ∉ (coreDDFA H).acceptsFrom none := by
      intro w hw; rw [coreDDFA_def, DFA.mem_acceptsFrom, PartialDFA.toDFA_evalFrom_none] at hw
      exact PartialDFA.none_notMem_toDFA_accept _ hw
    have hsome_ex : ∀ q : CoreDState H, ∃ w, w ∈ (coreDDFA H).acceptsFrom (some q) := by
      intro q; obtain ⟨w, _, ht, hev⟩ := hcoreach q
      exact ⟨w, by
        rw [coreDDFA_def, DFA.mem_acceptsFrom, PartialDFA.toDFA_evalFrom_some, hev,
          PartialDFA.some_mem_toDFA_accept_iff]; exact ht⟩
    cases s₁ with
    | none => cases s₂ with
      | none => rfl
      | some q₂ => obtain ⟨w, hw⟩ := hsome_ex q₂; rw [← hs] at hw; exact False.elim (hnone_not w hw)
    | some q₁ => cases s₂ with
      | none => obtain ⟨w, hw⟩ := hsome_ex q₁; rw [hs] at hw; exact False.elim (hnone_not w hw)
      | some q₂ =>
        congr 1; refine hdist q₁ q₂ fun w ↦ ?_
        have hw := congrArg (fun L : Language (α × Bool) ↦ w ∈ L) hs
        simp only [coreDDFA_def, DFA.mem_acceptsFrom, PartialDFA.toDFA_evalFrom_some,
          eq_iff_iff] at hw
        constructor <;> rintro ⟨_, ht, hev⟩
        · cases he : (coreDPartialDFA H).evalFrom q₂ w with
          | none =>
            rw [hev, he, PartialDFA.some_mem_toDFA_accept_iff] at hw
            exact False.elim ((PartialDFA.none_notMem_toDFA_accept _) (hw.mp ht))
          | some t₂ =>
            rw [hev, he, PartialDFA.some_mem_toDFA_accept_iff,
              PartialDFA.some_mem_toDFA_accept_iff] at hw; exact ⟨t₂, hw.mp ht, rfl⟩
        · cases he : (coreDPartialDFA H).evalFrom q₁ w with
          | none =>
            rw [he, hev, PartialDFA.some_mem_toDFA_accept_iff] at hw
            exact False.elim ((PartialDFA.none_notMem_toDFA_accept _) (hw.mpr ht))
          | some t₁ =>
            rw [he, hev, PartialDFA.some_mem_toDFA_accept_iff,
              PartialDFA.some_mem_toDFA_accept_iff] at hw; exact ⟨t₁, hw.mpr ht, rfl⟩

end Minimality

end Papers.arxiv_2106_11552
