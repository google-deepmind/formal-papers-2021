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

public import Papers.arxiv_2106_11552.AutomataDefs
public import Papers.arxiv_2106_11552.CoreAndStallings
public import Papers.arxiv_2106_11552.CoreAutomata

/-!
# The Automaton $\widehat{\mathcal{D}}_H$ and Conjugacy Reducedness (§5.3)

Formalization of Section 5.3 of Darbinyan, Grigorchuk, and Shaikh,
*Finitely generated subgroups of free groups as formal languages and their cogrowth*
(`arXiv:2106.11552v2`):

- **The automaton $\widehat{\mathcal{D}}_H$ (§5.3)**: `hatDStateSet`, `CoreDHatState`,
  `coreDHatStateEquivDart`, `coreDHatState_finite_of_fg`, `hatDNFA`, `hatDNFA_isDeterministic`,
  `hatDNFA_start_path_iff`, `natCard_hatDNFA_start_eq`, `hatDNFA_start_finite_of_finite`.
- **Conjugacy reducedness (§5.3)**: `IsConjugacyReduced`,
  `isConjugacyReduced_iff_nontrivial_start`, `isConjugacyReduced_iff_not_exists_conj_letter`,
  `prop_1`, `lem_essentiality_of_hatD`, `prop_hatD_H_equal_H`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open TauCeti

/-! ### 1. Definition and Basic Properties of $\widehat{\mathcal{D}}_H$ (§5.3) -/

section HatDAutomaton

variable {α : Type*}

/-- State set $Q_{\widehat{\mathcal{D}}_H}$ of $\widehat{\mathcal{D}}_H$ (§5.3, L558). -/
def hatDStateSet (H : Subgroup (FreeGroup α)) :
    Set (H.subgroupGraph.graph.V × (α × Bool)) :=
  {q | (q.1, some q.2) ∈ coreDStateSet H}

/-- Definitional characterization of `hatDStateSet`. -/
theorem hatDStateSet_def (H : Subgroup (FreeGroup α)) :
    hatDStateSet H = {q | (q.1, some q.2) ∈ coreDStateSet H} := by rfl

/-- Membership in `hatDStateSet H` is equivalent to the existence of an incoming dart with the
given target vertex and label. -/
@[simp]
theorem mem_hatDStateSet_iff (H : Subgroup (FreeGroup α))
    (q : H.subgroupGraph.graph.V × (α × Bool)) :
    q ∈ hatDStateSet H ↔
      ∃ e : H.subgroupGraph.graph.E,
        H.subgroupGraph.graph.tgt e = q.1 ∧ H.subgroupGraph.label e = q.2 :=
  mem_coreDStateSet_pair H q.1 q.2

/-- State type $Q_{\widehat{\mathcal{D}}_H}$ of $\widehat{\mathcal{D}}_H$. -/
@[expose]
def CoreDHatState (H : Subgroup (FreeGroup α)) : Type _ :=
  {q // q ∈ hatDStateSet H}

/-- Extensionality for `CoreDHatState H`. -/
@[ext]
theorem CoreDHatState.ext {H : Subgroup (FreeGroup α)} {q₁ q₂ : CoreDHatState H}
    (h : q₁.1 = q₂.1) : q₁ = q₂ := Subtype.ext h

/-- Constructor for `CoreDHatState H`. -/
@[expose]
def CoreDHatState.mk {H : Subgroup (FreeGroup α)}
    (q : H.subgroupGraph.graph.V × (α × Bool)) (hq : q ∈ hatDStateSet H) :
    CoreDHatState H := ⟨q, hq⟩

/-- Underlying vertex-label pair of a state in `CoreDHatState H`. -/
@[expose]
def CoreDHatState.val {H : Subgroup (FreeGroup α)} (q : CoreDHatState H) :
    H.subgroupGraph.graph.V × (α × Bool) := q.1

@[simp]
theorem CoreDHatState.val_mk {H : Subgroup (FreeGroup α)}
    (q : H.subgroupGraph.graph.V × (α × Bool)) (hq : q ∈ hatDStateSet H) :
    (CoreDHatState.mk q hq).val = q := by rfl

/-- State `(tgt e, label e)` in `CoreDHatState H` associated to a dart `e`. -/
def CoreDHatState.mk_dart (H : Subgroup (FreeGroup α))
    (e : H.subgroupGraph.graph.E) : CoreDHatState H :=
  ⟨(H.subgroupGraph.graph.tgt e, H.subgroupGraph.label e),
    (mem_hatDStateSet_iff H _).mpr ⟨e, rfl, rfl⟩⟩

@[simp]
theorem CoreDHatState.val_mk_dart (H : Subgroup (FreeGroup α))
    (e : H.subgroupGraph.graph.E) :
    (CoreDHatState.mk_dart H e).val =
      (H.subgroupGraph.graph.tgt e, H.subgroupGraph.label e) := by rfl

/-- Canonical embedding `CoreDHatState H → CoreDState H`. -/
def CoreDHatState.toCoreDState {H : Subgroup (FreeGroup α)} (q : CoreDHatState H) :
    CoreDState H :=
  CoreDState.mk (q.val.1, some q.val.2) q.2

@[simp]
theorem CoreDHatState.val_toCoreDState {H : Subgroup (FreeGroup α)} (q : CoreDHatState H) :
    q.toCoreDState.val = (q.val.1, some q.val.2) :=
  CoreDState.val_mk _ _

private theorem coreDState_eq_of_val_eq {H : Subgroup (FreeGroup α)}
    {q₁ q₂ : CoreDState H} (h : q₁.val = q₂.val) : q₁ = q₂ := by
  classical
  exact Option.some.inj
    ((coreDPartialDFA_evalFrom_eq_some_iff H q₁ q₂ []).mpr (congrArg some h))

theorem CoreDHatState.toCoreDState_injective (H : Subgroup (FreeGroup α)) :
    Function.Injective (CoreDHatState.toCoreDState (H := H)) := by
  intro q₁ q₂ h
  have hv := congrArg CoreDState.val h
  simp only [CoreDHatState.val_toCoreDState, Prod.mk.injEq, Option.some.injEq] at hv
  exact CoreDHatState.ext (Prod.ext hv.1 hv.2)

/-- Explicit bijection `CoreDHatState H ≃ H.subgroupGraph.graph.E`. -/
noncomputable def coreDHatStateEquivDart (H : Subgroup (FreeGroup α)) :
    CoreDHatState H ≃ H.subgroupGraph.graph.E where
  toFun q := Classical.choose ((mem_hatDStateSet_iff H q.val).mp q.2)
  invFun e := CoreDHatState.mk_dart H e
  left_inv q := by
    have hspec := Classical.choose_spec ((mem_hatDStateSet_iff H q.val).mp q.2)
    apply CoreDHatState.ext
    change (CoreDHatState.mk_dart H _).val = q.val
    rw [CoreDHatState.val_mk_dart]
    exact Prod.ext hspec.1 hspec.2
  right_inv e := by
    have hspec := Classical.choose_spec
      ((mem_hatDStateSet_iff H (CoreDHatState.mk_dart H e).val).mp
        (CoreDHatState.mk_dart H e).2)
    exact H.subgroupGraph_isFolded.eq_of_tgt_label H.subgroupGraph hspec.1 hspec.2

/-- If `H` is finitely generated, `CoreDHatState H` is finite. -/
theorem coreDHatState_finite_of_fg {H : Subgroup (FreeGroup α)} (hfg : H.FG) :
    Finite (CoreDHatState H) := by
  have _ : Finite H.subgroupGraph.graph.E := subgroupGraph_finite_dart_of_fg hfg
  exact Finite.of_equiv H.subgroupGraph.graph.E (coreDHatStateEquivDart H).symm

/-- The automaton $\widehat{\mathcal{D}}_H$ (§5.3, L555–560). -/
noncomputable def hatDNFA (H : Subgroup (FreeGroup α)) :
    NFA (α × Bool) (CoreDHatState H) where
  step q b :=
    {q' | b ≠ (q.val.2.1, !q.val.2.2) ∧ q'.val.2 = b ∧
      corePartialStep H q.val.1 b = some q'.val.1}
  start := {q | q.val.1 = H.subgroupGraph.base}
  accept := {q | q.val.1 = H.subgroupGraph.base}

/-- Definitional formula for `hatDNFA`. -/
theorem hatDNFA_def (H : Subgroup (FreeGroup α)) :
    hatDNFA H = {
      step := fun q b ↦
        {q' | b ≠ (q.val.2.1, !q.val.2.2) ∧ q'.val.2 = b ∧
          corePartialStep H q.val.1 b = some q'.val.1}
      start := {q | q.val.1 = H.subgroupGraph.base}
      accept := {q | q.val.1 = H.subgroupGraph.base} } := by rfl

@[simp]
theorem hatDNFA_start (H : Subgroup (FreeGroup α)) :
    (hatDNFA H).start = {q | q.val.1 = H.subgroupGraph.base} := by rfl

@[simp]
theorem hatDNFA_accept (H : Subgroup (FreeGroup α)) :
    (hatDNFA H).accept = {q | q.val.1 = H.subgroupGraph.base} := by rfl

@[simp]
theorem mem_hatDNFA_step_iff (H : Subgroup (FreeGroup α))
    (q q' : CoreDHatState H) (b : α × Bool) :
    q' ∈ (hatDNFA H).step q b ↔
      b ≠ (q.val.2.1, !q.val.2.2) ∧ q'.val.2 = b ∧
        corePartialStep H q.val.1 b = some q'.val.1 := by rfl

/-- `hatDNFA H` is deterministic (at most one target state per state and input letter). -/
theorem hatDNFA_isDeterministic (H : Subgroup (FreeGroup α)) :
    NFAIsDeterministic (hatDNFA H) := by
  rw [nfaIsDeterministic_def]
  intro q b q₁ h₁ q₂ h₂
  rw [mem_hatDNFA_step_iff] at h₁ h₂
  apply CoreDHatState.ext
  exact Prod.ext (Option.some.inj (h₁.2.2.symm.trans h₂.2.2)) (h₁.2.1.trans h₂.2.1.symm)

/-- Transitions in `hatDNFA H` coincide with transitions of `coreDPartialDFA H` on non-start
states. -/
theorem mem_hatDNFA_step_iff_coreDPartialDFA_step [DecidableEq α] (H : Subgroup (FreeGroup α))
    (q q' : CoreDHatState H) (b : α × Bool) :
    q' ∈ (hatDNFA H).step q b ↔
      (coreDPartialDFA H).step q.toCoreDState b = some q'.toCoreDState := by
  rw [mem_hatDNFA_step_iff, coreDPartialDFA_step_eq_some_iff,
    productCorePartialDFA_step_eq_some_iff, CoreDHatState.val_toCoreDState,
    CoreDHatState.val_toCoreDState]
  dsimp only
  rw [reducedWordsPartialDFA_step_some]
  by_cases hinv : b = (q.val.2.1, !q.val.2.2)
  · simp [hinv]
  · simp only [hinv, ite_false, Option.some.injEq, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩⟩

/-- Existence of a path in `hatDNFA H` is equivalent to evaluation in `coreDPartialDFA H`. -/
theorem hatDNFA_nonempty_path_iff_coreDPartialDFA_evalFrom [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (q₁ q₂ : CoreDHatState H) (w : List (α × Bool)) :
    Nonempty ((hatDNFA H).Path q₁ q₂ w) ↔
      (coreDPartialDFA H).evalFrom q₁.toCoreDState w = some q₂.toCoreDState := by
  induction w generalizing q₁ with
  | nil =>
    constructor
    · rintro ⟨p⟩; cases p; rfl
    · intro h
      have heq := CoreDHatState.toCoreDState_injective H (Option.some.inj h)
      subst heq; exact ⟨NFA.Path.nil q₁⟩
  | cons b w ih =>
    rw [PartialDFA.evalFrom_cons, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨p⟩
      cases p with
      | cons r _ _ _ _ hr p' =>
        exact ⟨r.toCoreDState,
          (mem_hatDNFA_step_iff_coreDPartialDFA_step H q₁ r b).mp hr, (ih r).mp ⟨p'⟩⟩
    · rintro ⟨p, hp, hrem⟩
      have hp_step : (productCorePartialDFA H).step q₁.toCoreDState.val b = some p.val :=
        (coreDPartialDFA_step_eq_some_iff H q₁.toCoreDState p b).mp hp
      have hp_mem : p.val ∈ coreDStateSet H :=
        productCorePartialDFA_step_mem_coreDStateSet H hp_step
      have hprod := hp_step
      rw [productCorePartialDFA_step_eq_some_iff, CoreDHatState.val_toCoreDState] at hprod
      dsimp only at hprod
      rw [reducedWordsPartialDFA_step_some] at hprod
      by_cases hinv : b = (q₁.val.2.1, !q₁.val.2.2)
      · simp [hinv] at hprod
      · simp only [hinv, ite_false, Option.some.injEq] at hprod
        have hp2 : p.val.2 = some b := hprod.2.symm
        have hmem : (p.val.1, b) ∈ hatDStateSet H := by
          rw [hatDStateSet_def, Set.mem_ofPred_eq, ← hp2]
          exact hp_mem
        let r : CoreDHatState H := ⟨(p.val.1, b), hmem⟩
        have hr_eq : r.toCoreDState = p := coreDState_eq_of_val_eq
          (by rw [CoreDHatState.val_toCoreDState]; exact Prod.ext rfl hp2.symm)
        rw [← hr_eq] at hp hrem
        obtain ⟨p'⟩ := (ih r).mpr hrem
        exact ⟨NFA.Path.cons r q₁ q₂ b w
          ((mem_hatDNFA_step_iff_coreDPartialDFA_step H q₁ r b).mpr hp) p'⟩

/-- Characterization of paths in `hatDNFA H` in terms of `coreNFA H` and reducedness. -/
theorem hatDNFA_nonempty_path_iff_coreNFA (H : Subgroup (FreeGroup α))
    (q₁ q₂ : CoreDHatState H) (w : List (α × Bool)) :
    Nonempty ((hatDNFA H).Path q₁ q₂ w) ↔
      q₂.val.1 ∈ (coreNFA H).evalFrom {q₁.val.1} w ∧
        FreeGroup.IsReduced (q₁.val.2 :: w) ∧
        some q₂.val.2 = (q₁.val.2 :: w).getLast? := by
  classical
  rw [hatDNFA_nonempty_path_iff_coreDPartialDFA_evalFrom,
    coreDPartialDFA_evalFrom_eq_some_iff, productCorePartialDFA_evalFrom_eq_some_iff,
    CoreDHatState.val_toCoreDState, CoreDHatState.val_toCoreDState]
  dsimp only
  rw [reducedWordsPartialDFA_evalFrom_some_eq_some_iff]

/-- For start/accept states `q₁, q₂ ∈ (hatDNFA H).start` and nonempty `w`, paths `q₁ ⟶ q₂`
reading `w` correspond precisely to `w ∈ subgroupLanguage H` not starting with `q₁.val.2⁻¹` and
ending with `q₂.val.2`. -/
theorem hatDNFA_start_path_iff {H : Subgroup (FreeGroup α)}
    {q₁ q₂ : CoreDHatState H} (hq₁ : q₁ ∈ (hatDNFA H).start) (hq₂ : q₂ ∈ (hatDNFA H).start)
    {w : List (α × Bool)} (hw : w ≠ []) :
    Nonempty ((hatDNFA H).Path q₁ q₂ w) ↔
      w ∈ subgroupLanguage H ∧
        w.head? ≠ some (q₁.val.2.1, !q₁.val.2.2) ∧
        w.getLast? = some q₂.val.2 := by
  classical
  cases w with
  | nil => exact absurd rfl hw
  | cons b u =>
    rw [hatDNFA_start, Set.mem_ofPred_eq] at hq₁ hq₂
    rw [hatDNFA_nonempty_path_iff_coreNFA, hq₁, hq₂, ← coreNFA_accepts_inter_isReduced H]
    simp only [List.head?_cons, ne_eq, Option.some.injEq, List.getLast?_cons_cons,
      FreeGroup.isReduced_cons_cons]
    have hacc : H.subgroupGraph.base ∈ (coreNFA H).evalFrom {H.subgroupGraph.base} (b :: u) ↔
        (b :: u) ∈ (coreNFA H).accepts := by
      rw [NFA.mem_accepts, coreNFA_start, coreNFA_accept]; simp
    have hmem_inf : (b :: u) ∈ (coreNFA H).accepts ⊓ {w | FreeGroup.IsReduced w} ↔
        (b :: u) ∈ (coreNFA H).accepts ∧ FreeGroup.IsReduced (b :: u) := Iff.rfl
    have hlast_comm : some q₂.val.2 = (b :: u).getLast? ↔
        (b :: u).getLast? = some q₂.val.2 := eq_comm
    have hpair : (q₁.val.2.1 = b.1 → q₁.val.2.2 = b.2) ↔ b ≠ (q₁.val.2.1, !q₁.val.2.2) := by
      rcases q₁.val.2 with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      cases a2 <;> cases b2 <;> simp [eq_comm]
    rw [hacc, hmem_inf, hlast_comm, hpair]
    tauto

/-- A basepair `(base, a)` belongs to `hatDStateSet H` iff some word in `subgroupLanguage H` ends
with `a`. -/
theorem mem_hatDStateSet_base_iff_exists_word (H : Subgroup (FreeGroup α))
    (a : α × Bool) :
    (H.subgroupGraph.base, a) ∈ hatDStateSet H ↔
      ∃ w ∈ subgroupLanguage H, w.getLast? = some a := by
  classical
  constructor
  · intro hmem
    obtain ⟨w₁, _, _, heval⟩ := lem_00_two H hmem
    have hacc : w₁ ++ [a] ∈ (productCoreNFA H).accepts := by
      rw [productCoreNFA_def, NFA.mem_accepts, PartialDFA.toNFA_start,
        PartialDFA.toNFA_evalFrom_singleton, PartialDFA.toNFA_accept,
        productCorePartialDFA_start]
      exact ⟨(H.subgroupGraph.base, some a),
        (mem_productCorePartialDFA_accept_iff H _).mpr rfl, heval⟩
    rw [productCoreNFA_accepts_eq] at hacc
    exact ⟨w₁ ++ [a], hacc, by simp⟩
  · rintro ⟨w, hw, hlast⟩
    have hacc : w ∈ (coreNFA H).accepts := (lang_extended_core H).1 hw
    obtain ⟨s, hs, t, ht, ⟨p⟩⟩ := (NFA.accepts_iff_exists_path).mp hacc
    rw [coreNFA_start, Set.mem_singleton_iff] at hs
    rw [coreNFA_accept, Set.mem_singleton_iff] at ht
    subst hs ht
    exact (lem_00_one H p (mem_subgroupLanguage_iff.mp hw).1 hlast).1

/-- For any nonempty `w = b :: u ∈ subgroupLanguage H`, the start state `(base, b⁻¹)` always
belongs to `hatDStateSet H`. -/
theorem inv_head_mem_hatDStateSet {H : Subgroup (FreeGroup α)}
    {b : α × Bool} {u : List (α × Bool)} (hw : b :: u ∈ subgroupLanguage H) :
    (H.subgroupGraph.base, (b.1, !b.2)) ∈ hatDStateSet H := by
  classical
  rw [mem_hatDStateSet_base_iff_exists_word]
  refine ⟨FreeGroup.invRev (b :: u), invRev_mem_subgroupLanguage_iff.mpr hw, ?_⟩
  simp [FreeGroup.invRev]

/-- The number of initial states of `hatDNFA H` equals the vertex degree of the base vertex of
`H.subgroupGraph`. -/
theorem natCard_hatDNFA_start_eq (H : Subgroup (FreeGroup α)) :
    Nat.card (hatDNFA H).start = vertexDegree H.subgroupGraph.graph H.subgroupGraph.base := by
  rw [vertexDegree_eq_inDegree, inDegree_def]
  refine Nat.card_congr ?_
  exact {
    toFun := fun ⟨q, hq⟩ ↦
      ⟨coreDHatStateEquivDart H q, by
        have hspec := Classical.choose_spec ((mem_hatDStateSet_iff H q.val).mp q.2)
        exact hspec.1.trans hq⟩
    invFun := fun ⟨e, he⟩ ↦ ⟨CoreDHatState.mk_dart H e, he⟩
    left_inv := fun ⟨q, _⟩ ↦ Subtype.ext ((coreDHatStateEquivDart H).left_inv q)
    right_inv := fun ⟨e, _⟩ ↦ Subtype.ext ((coreDHatStateEquivDart H).right_inv e) }

/-- Every state in `(hatDNFA H).start` is uniquely determined by its label letter; hence
`(hatDNFA H).start` is finite whenever `α` is finite. -/
theorem hatDNFA_start_finite_of_finite [Finite α]
    (H : Subgroup (FreeGroup α)) : Finite (hatDNFA H).start := by
  refine Finite.of_injective (fun q : (hatDNFA H).start ↦ q.1.val.2) ?_
  intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
  rw [hatDNFA_start, Set.mem_ofPred_eq] at hq₁ hq₂
  exact Subtype.ext (CoreDHatState.ext (Prod.ext (hq₁.trans hq₂.symm) h))

end HatDAutomaton

/-! ### 2. Conjugacy Reducedness and Properties of $\widehat{\mathcal{D}}_H$ (§5.3) -/

section ConjugacyReduced

variable {α : Type*}

/-- A subgroup `H ≤ FreeGroup α` is *conjugacy reduced* (§5.3, L566–567) if there exist two
words in `subgroupLanguage H` with different last letters. -/
def IsConjugacyReduced (H : Subgroup (FreeGroup α)) : Prop :=
  ∃ w₁ ∈ subgroupLanguage H, ∃ w₂ ∈ subgroupLanguage H, ∃ a b : α × Bool,
    w₁.getLast? = some a ∧ w₂.getLast? = some b ∧ a ≠ b

/-- Definitional characterization of `IsConjugacyReduced`. -/
theorem isConjugacyReduced_def (H : Subgroup (FreeGroup α)) :
    IsConjugacyReduced H ↔
      ∃ w₁ ∈ subgroupLanguage H, ∃ w₂ ∈ subgroupLanguage H, ∃ a b : α × Bool,
        w₁.getLast? = some a ∧ w₂.getLast? = some b ∧ a ≠ b := Iff.rfl

theorem IsConjugacyReduced.ne_bot {H : Subgroup (FreeGroup α)} (hcr : IsConjugacyReduced H) :
    H ≠ ⊥ := by
  classical
  rintro rfl
  obtain ⟨w₁, hw₁, _, _, a, _, hlast, _, _⟩ := hcr
  obtain ⟨hred, hbot⟩ := mem_subgroupLanguage_iff.mp hw₁
  have hw0 : w₁ = [] := by
    have h1 := FreeGroup.toWord_eq_nil_iff.mpr (Subgroup.mem_bot.mp hbot)
    rwa [FreeGroup.toWord_mk, hred.reduce_eq] at h1
  simp [hw0] at hlast

theorem exists_nonempty_word_of_ne_bot {H : Subgroup (FreeGroup α)}
    (hH : H ≠ ⊥) : ∃ w ∈ subgroupLanguage H, w ≠ [] := by
  classical
  obtain ⟨g, hgH, hg1⟩ : ∃ g ∈ H, g ≠ 1 := by
    by_contra h; push Not at h; apply hH; ext x
    exact ⟨fun hx ↦ Subgroup.mem_bot.mpr (h x hx), fun hx ↦ (Subgroup.mem_bot.mp hx) ▸ H.one_mem⟩
  refine ⟨g.toWord, mem_subgroupLanguage_iff.mpr
    ⟨FreeGroup.isReduced_toWord, by simpa [FreeGroup.mk_toWord] using hgH⟩,
    mt FreeGroup.toWord_eq_nil_iff.mp hg1⟩

/-- For `H ≠ ⊥`, `(hatDNFA H).start` is nonempty. -/
theorem hatDNFA_start_nonempty_of_ne_bot {H : Subgroup (FreeGroup α)}
    (hH : H ≠ ⊥) : ((hatDNFA H).start).Nonempty := by
  obtain ⟨w, hw, hne⟩ := exists_nonempty_word_of_ne_bot hH
  obtain ⟨a, ha⟩ : ∃ a, w.getLast? = some a := ⟨_, List.getLast?_eq_some_getLast hne⟩
  have hmem := (mem_hatDStateSet_base_iff_exists_word H a).mpr ⟨w, hw, ha⟩
  exact ⟨⟨(H.subgroupGraph.base, a), hmem⟩, rfl⟩

/-- `H` is conjugacy reduced iff `(hatDNFA H).start` has at least two distinct states. -/
theorem isConjugacyReduced_iff_nontrivial_start (H : Subgroup (FreeGroup α)) :
    IsConjugacyReduced H ↔ Nontrivial (hatDNFA H).start := by
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, a, b, ha, hb, hab⟩
    have hma := (mem_hatDStateSet_base_iff_exists_word H a).mpr ⟨w₁, hw₁, ha⟩
    have hmb := (mem_hatDStateSet_base_iff_exists_word H b).mpr ⟨w₂, hw₂, hb⟩
    refine ⟨⟨⟨(H.subgroupGraph.base, a), hma⟩, rfl⟩, ⟨⟨(H.subgroupGraph.base, b), hmb⟩, rfl⟩, ?_⟩
    intro heq
    exact hab (congrArg (fun x : (hatDNFA H).start ↦ x.1.val.2) heq)
  · rintro ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hne⟩
    rw [hatDNFA_start, Set.mem_ofPred_eq] at hq₁ hq₂
    have hab : q₁.val.2 ≠ q₂.val.2 := by
      intro h; apply hne
      exact Subtype.ext (CoreDHatState.ext (Prod.ext (hq₁.trans hq₂.symm) h))
    have hm1 : (H.subgroupGraph.base, q₁.val.2) ∈ hatDStateSet H := hq₁ ▸ q₁.2
    have hm2 : (H.subgroupGraph.base, q₂.val.2) ∈ hatDStateSet H := hq₂ ▸ q₂.2
    obtain ⟨w₁, hw₁, ha⟩ := (mem_hatDStateSet_base_iff_exists_word H q₁.val.2).mp hm1
    obtain ⟨w₂, hw₂, hb⟩ := (mem_hatDStateSet_base_iff_exists_word H q₂.val.2).mp hm2
    exact ⟨w₁, hw₁, w₂, hw₂, q₁.val.2, q₂.val.2, ha, hb, hab⟩

/-- Equivalent formulation of conjugacy reducedness for `H ≠ ⊥` (L566): there is no letter `a`
such that every nonempty word in `subgroupLanguage H` begins with `a⁻¹` and ends with `a`. -/
theorem isConjugacyReduced_iff_not_exists_conj_letter
    {H : Subgroup (FreeGroup α)} (hH : H ≠ ⊥) :
    IsConjugacyReduced H ↔
      ¬ ∃ a : α × Bool, ∀ w ∈ subgroupLanguage H, w ≠ [] →
        w.head? = some (a.1, !a.2) ∧ w.getLast? = some a := by
  classical
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, a, b, ha, hb, hab⟩ ⟨c, hc⟩
    have hne1 : w₁ ≠ [] := by intro h; simp [h] at ha
    have hne2 : w₂ ≠ [] := by intro h; simp [h] at hb
    have h1 := (hc w₁ hw₁ hne1).2
    have h2 := (hc w₂ hw₂ hne2).2
    exact hab (Option.some.inj (ha.symm.trans (h1.trans (h2.symm.trans hb))))
  · intro hnot
    by_contra hncr
    apply hnot
    obtain ⟨w₀, hw₀, hne₀⟩ := exists_nonempty_word_of_ne_bot hH
    obtain ⟨a, ha⟩ : ∃ a, w₀.getLast? = some a := ⟨_, List.getLast?_eq_some_getLast hne₀⟩
    refine ⟨a, fun w hw hne ↦ ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, w.getLast? = some b := ⟨_, List.getLast?_eq_some_getLast hne⟩
    have hba : b = a := by
      by_contra hne_ba
      exact hncr ⟨w₀, hw₀, w, hw, a, b, ha, hb, Ne.symm hne_ba⟩
    subst b
    have hinv_mem : FreeGroup.invRev w ∈ subgroupLanguage H :=
      invRev_mem_subgroupLanguage_iff.mpr hw
    have hinv_ne : FreeGroup.invRev w ≠ [] := by
      intro h0; exact hne (by simpa [FreeGroup.invRev] using h0)
    obtain ⟨c, hc⟩ : ∃ c, (FreeGroup.invRev w).getLast? = some c :=
      ⟨_, List.getLast?_eq_some_getLast hinv_ne⟩
    have hca : c = a := by
      by_contra hne_ca
      exact hncr ⟨w₀, hw₀, FreeGroup.invRev w, hinv_mem, a, c, ha, hc, Ne.symm hne_ca⟩
    subst c
    cases w with
    | nil => exact absurd rfl hne
    | cons d u =>
      simp only [FreeGroup.invRev, List.map_cons, List.getLast?_reverse, List.head?_cons,
        Option.some.injEq] at hc
      have hd : d = (a.1, !a.2) := by
        rw [← hc]
        simp
      exact ⟨by simp [hd], hb⟩

/-- **Proposition `prop-1` (§5.3, L569–572)**: For `H ≠ ⊥`, `hatDNFA H` has exactly one initial
state iff `H` is not conjugacy reduced; moreover, in that case the unique initial state has no
outgoing transitions in `hatDNFA H`. -/
theorem prop_1 {H : Subgroup (FreeGroup α)} (hH : H ≠ ⊥) :
    (Nat.card (hatDNFA H).start = 1 ↔ ¬ IsConjugacyReduced H) ∧
      (Nat.card (hatDNFA H).start = 1 →
        ∀ q₀ ∈ (hatDNFA H).start, ∀ (b : α × Bool) (q' : CoreDHatState H),
          q' ∉ (hatDNFA H).step q₀ b) := by
  classical
  have hne : Nonempty (hatDNFA H).start := (hatDNFA_start_nonempty_of_ne_bot hH).to_subtype
  constructor
  · rw [Nat.card_eq_one_iff_exists, isConjugacyReduced_iff_nontrivial_start,
      not_nontrivial_iff_subsingleton]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun y z ↦ (hx y).trans (hx z).symm⟩,
      fun hsub ↦ ⟨Classical.arbitrary _, fun y ↦ hsub.elim y _⟩⟩
  · intro hcard q₀ hq₀ b q' hstep
    obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp hcard
    rw [mem_hatDNFA_step_iff] at hstep
    obtain ⟨hneq, _, hcore⟩ := hstep
    rw [hatDNFA_start, Set.mem_ofPred_eq] at hq₀
    rw [hq₀, corePartialStep_eq_some_iff, mem_coreNFA_step_iff] at hcore
    obtain ⟨e, hsrc, _, hlab⟩ := hcore
    let q₁ : CoreDHatState H := CoreDHatState.mk_dart H (H.subgroupGraph.graph.rev e)
    have hq₁ : q₁ ∈ (hatDNFA H).start := by
      rw [hatDNFA_start, Set.mem_ofPred_eq, CoreDHatState.val_mk_dart]
      simpa [H.subgroupGraph.graph.tgt_rev] using hsrc
    have heq : (⟨q₁, hq₁⟩ : (hatDNFA H).start) = ⟨q₀, hq₀⟩ :=
      (hx ⟨q₁, hq₁⟩).trans (hx ⟨q₀, hq₀⟩).symm
    have hlab_eq : q₁.val.2 = q₀.val.2 := congrArg (fun z : (hatDNFA H).start ↦ z.1.val.2) heq
    rw [CoreDHatState.val_mk_dart, H.subgroupGraph.label_rev, hlab] at hlab_eq
    apply hneq
    rw [← hlab_eq]
    simp

/-- **Lemma `lem-essentiality-of-hadD` (§5.3, L579–582)**: If `H` is conjugacy reduced, then
`hatDNFA H` is essential and recognizes `subgroupLanguage H`. -/
theorem lem_essentiality_of_hatD {H : Subgroup (FreeGroup α)}
    (hcr : IsConjugacyReduced H) :
    NFAIsEssential (hatDNFA H) ∧ (hatDNFA H).accepts = subgroupLanguage H := by
  classical
  obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, hs_ne⟩ := (isConjugacyReduced_iff_nontrivial_start H).mp hcr
  have hs_lab_ne : s₁.val.2 ≠ s₂.val.2 := by
    intro h; apply hs_ne
    rw [hatDNFA_start, Set.mem_ofPred_eq] at hs₁ hs₂
    exact Subtype.ext (CoreDHatState.ext (Prod.ext (hs₁.trans hs₂.symm) h))
  have hex_start : ∀ b : α × Bool, ∃ s ∈ (hatDNFA H).start, b ≠ (s.val.2.1, !s.val.2.2) := by
    intro b
    by_cases h1 : b = (s₁.val.2.1, !s₁.val.2.2)
    · refine ⟨s₂, hs₂, fun h2 ↦ hs_lab_ne ?_⟩
      have h12 := h1.symm.trans h2
      have h12_fst := congrArg Prod.fst h12
      have h12_snd := congrArg Prod.snd h12
      dsimp only at h12_fst h12_snd
      exact Prod.ext h12_fst
        (by cases hs1 : s₁.val.2.2 <;> cases hs2 : s₂.val.2.2 <;> simp_all)
    · exact ⟨s₁, hs₁, h1⟩
  constructor
  · rw [nfaIsEssential_def]
    intro q
    obtain ⟨s0, hs0, t0, ht0, w₁, w₂, ⟨p₁⟩, ⟨p₂⟩⟩ :=
      (nfaIsEssential_def (coreDNFA H)).mp (coreDNFA_isEssential H) q.toCoreDState
    rw [coreDNFA_def, PartialDFA.toNFA_start, coreDPartialDFA_start, Set.mem_singleton_iff] at hs0
    subst hs0
    rw [coreDNFA_def, PartialDFA.toNFA_accept, mem_coreDPartialDFA_accept_iff] at ht0
    have hev1 : (coreDPartialDFA H).evalFrom (CoreDState.mk_start H) w₁ = some q.toCoreDState := by
      have hm := (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨p₁⟩
      rwa [coreDNFA_def, PartialDFA.toNFA_evalFrom_singleton, Set.mem_ofPred_eq] at hm
    have hev2 : (coreDPartialDFA H).evalFrom q.toCoreDState w₂ = some t0 := by
      have hm := (NFA.mem_evalFrom_iff_nonempty_path).mpr ⟨p₂⟩
      rwa [coreDNFA_def, PartialDFA.toNFA_evalFrom_singleton, Set.mem_ofPred_eq] at hm
    have hw₁_ne : w₁ ≠ [] := by
      intro hnil; subst hnil
      rw [PartialDFA.evalFrom_nil, Option.some.injEq] at hev1
      have hval := congrArg CoreDState.val hev1
      simp at hval
    cases w₁ with
    | nil => exact absurd rfl hw₁_ne
    | cons b u =>
      obtain ⟨s, hs, hbn⟩ := hex_start b
      have hp1_hat : Nonempty ((hatDNFA H).Path s q (b :: u)) := by
        rw [hatDNFA_nonempty_path_iff_coreNFA]
        rw [coreDPartialDFA_evalFrom_eq_some_iff, productCorePartialDFA_evalFrom_eq_some_iff,
          CoreDState.val_mk_start, CoreDHatState.val_toCoreDState] at hev1
        dsimp only at hev1
        rw [reducedWordsPartialDFA_evalFrom_none_eq_some_iff] at hev1
        rw [hatDNFA_start, Set.mem_ofPred_eq] at hs
        refine ⟨hs ▸ hev1.1, ?_, by simpa [List.getLast?_cons_cons] using hev1.2.2⟩
        rw [FreeGroup.isReduced_cons_cons]
        refine ⟨?_, hev1.2.1⟩
        intro h1; by_contra h2; apply hbn
        exact Prod.ext h1.symm (by cases hs2 : s.val.2.2 <;> cases hb2 : b.2 <;> simp_all)
      have ht0_some : ∃ c : α × Bool, t0.val.2 = some c := by
        rw [coreDPartialDFA_evalFrom_eq_some_iff, productCorePartialDFA_evalFrom_eq_some_iff,
          CoreDHatState.val_toCoreDState] at hev2
        dsimp only at hev2
        rw [reducedWordsPartialDFA_evalFrom_some_eq_some_iff] at hev2
        have hlast := hev2.2.2
        obtain ⟨c, hc⟩ : ∃ c, (q.val.2 :: w₂).getLast? = some c :=
          ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil q.val.2 w₂)⟩
        exact ⟨c, hlast.trans hc⟩
      obtain ⟨c, hc⟩ := ht0_some
      have hq_mem : q.toCoreDState.val ∈ coreDStateSet H := by
        rw [CoreDHatState.val_toCoreDState]
        exact q.2
      have ht0_mem : t0.val ∈ coreDStateSet H :=
        productCorePartialDFA_evalFrom_mem_coreDStateSet H hq_mem
          w₂ ((coreDPartialDFA_evalFrom_eq_some_iff H q.toCoreDState t0 w₂).mp hev2)
      have ht_mem : (t0.val.1, c) ∈ hatDStateSet H := by
        rw [hatDStateSet_def, Set.mem_ofPred_eq, ← hc]; exact ht0_mem
      let t : CoreDHatState H := ⟨(t0.val.1, c), ht_mem⟩
      have ht_eq : t.toCoreDState = t0 := coreDState_eq_of_val_eq
        (by rw [CoreDHatState.val_toCoreDState]; exact Prod.ext rfl hc.symm)
      have hp2_hat : Nonempty ((hatDNFA H).Path q t w₂) := by
        rw [hatDNFA_nonempty_path_iff_coreDPartialDFA_evalFrom, ht_eq]; exact hev2
      exact ⟨s, hs, t, ht0, b :: u, w₂, hp1_hat, hp2_hat⟩
  · ext w
    cases w with
    | nil =>
      rw [NFA.accepts_iff_exists_path]
      exact ⟨fun _ ↦ nil_mem_subgroupLanguage H,
        fun _ ↦ ⟨s₁, hs₁, s₁, hs₁, ⟨NFA.Path.nil s₁⟩⟩⟩
    | cons b u =>
      rw [NFA.accepts_iff_exists_path]
      constructor
      · rintro ⟨s, hs, t, ht, hp⟩
        exact ((hatDNFA_start_path_iff hs ht (List.cons_ne_nil b u)).mp hp).1
      · intro hw
        obtain ⟨s, hs, hbn⟩ := hex_start b
        obtain ⟨c, hc⟩ : ∃ c, (b :: u).getLast? = some c :=
          ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil b u)⟩
        have htc : (H.subgroupGraph.base, c) ∈ hatDStateSet H :=
          (mem_hatDStateSet_base_iff_exists_word H c).mpr ⟨b :: u, hw, hc⟩
        let t : CoreDHatState H := ⟨(H.subgroupGraph.base, c), htc⟩
        refine ⟨s, hs, t, rfl, (hatDNFA_start_path_iff hs rfl (List.cons_ne_nil b u)).mpr
          ⟨hw, by simpa using hbn, hc⟩⟩

/-- **Proposition `Prop:^D_H_equal_H` (§5.3, L589–591)**: If `α` is finite and `H` is conjugacy
reduced, then `hatDNFA H` is deterministic and has homogeneous ambiguity
`vertexDegree H.subgroupGraph.graph H.subgroupGraph.base - 1`. -/
theorem prop_hatD_H_equal_H [Finite α] {H : Subgroup (FreeGroup α)}
    (hcr : IsConjugacyReduced H) :
    NFAIsDeterministic (hatDNFA H) ∧
      NFAHasHomogeneousAmbiguity (hatDNFA H)
        (vertexDegree H.subgroupGraph.graph H.subgroupGraph.base - 1) := by
  classical
  refine ⟨hatDNFA_isDeterministic H, ?_⟩
  have _ : Finite (hatDNFA H).start := hatDNFA_start_finite_of_finite H
  have _ : Nontrivial (hatDNFA H).start := (isConjugacyReduced_iff_nontrivial_start H).mp hcr
  have hcard_ge : 2 ≤ Nat.card (hatDNFA H).start := by
    have _ := Fintype.ofFinite (hatDNFA H).start
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  rw [nfaHasHomogeneousAmbiguity_def]
  refine ⟨by rw [← natCard_hatDNFA_start_eq H]; omega, fun w hw hne ↦ ?_⟩
  rw [(lem_essentiality_of_hatD hcr).2] at hw
  cases w with
  | nil => exact absurd rfl hne
  | cons b u =>
    obtain ⟨c, hc⟩ : ∃ c, (b :: u).getLast? = some c :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil b u)⟩
    have ht_mem : (H.subgroupGraph.base, c) ∈ hatDStateSet H :=
      (mem_hatDStateSet_base_iff_exists_word H c).mpr ⟨b :: u, hw, hc⟩
    let t₀ : CoreDHatState H := ⟨(H.subgroupGraph.base, c), ht_mem⟩
    have hs_bad_mem : (H.subgroupGraph.base, (b.1, !b.2)) ∈ hatDStateSet H :=
      inv_head_mem_hatDStateSet hw
    let s_bad : (hatDNFA H).start := ⟨⟨(H.subgroupGraph.base, (b.1, !b.2)), hs_bad_mem⟩, rfl⟩
    have hpath_of_ne : ∀ s : (hatDNFA H).start, s ≠ s_bad →
        Nonempty ((hatDNFA H).Path s.1 t₀ (b :: u)) := by
      intro ⟨s, hs⟩ hne_s
      refine (hatDNFA_start_path_iff hs rfl (List.cons_ne_nil b u)).mpr ⟨hw, ?_, hc⟩
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      intro hEq
      apply hne_s
      rw [hatDNFA_start, Set.mem_ofPred_eq] at hs
      have hlab : s.val.2 = (b.1, !b.2) := by
        rw [hEq]
        simp
      exact Subtype.ext (CoreDHatState.ext (Prod.ext hs hlab))
    have hnot_bad : ∀ {s t : CoreDHatState H} (hs : s ∈ (hatDNFA H).start)
        (ht : t ∈ (hatDNFA H).accept) (p : (hatDNFA H).Path s t (b :: u)),
        (⟨s, hs⟩ : (hatDNFA H).start) ≠ s_bad := by
      intro s t hs ht p heq
      have hhead := ((hatDNFA_start_path_iff hs ht (List.cons_ne_nil b u)).mp ⟨p⟩).2.1
      have hlab : s.val.2 = (b.1, !b.2) :=
        congrArg (fun z : (hatDNFA H).start ↦ z.1.val.2) heq
      apply hhead
      simp [hlab]
    let e : {p : Σ s t : CoreDHatState H, (hatDNFA H).Path s t (b :: u) //
        p.1 ∈ (hatDNFA H).start ∧ p.2.1 ∈ (hatDNFA H).accept} ≃
        {s : (hatDNFA H).start // s ≠ s_bad} :=
      { toFun := fun ⟨⟨s, _, p⟩, hs, ht⟩ ↦ ⟨⟨s, hs⟩, hnot_bad hs ht p⟩
        invFun := fun ⟨s, hsne⟩ ↦
          ⟨⟨s.1, t₀, Classical.choice (hpath_of_ne s hsne)⟩, s.2, rfl⟩
        left_inv := fun ⟨⟨s, t, p⟩, hs, ht⟩ ↦ by
          have hdet := (nfaIsDeterministic_def (hatDNFA H)).mp (hatDNFA_isDeterministic H)
          have hsub := nfaPath_subsingleton_of_isDeterministic hdet s t₀ t (b :: u)
            (Classical.choice (hpath_of_ne ⟨s, hs⟩ (hnot_bad hs ht p))) p
          exact Subtype.ext (congrArg (fun x : Σ t', (hatDNFA H).Path s t' (b :: u) ↦
            (⟨s, x.1, x.2⟩ : Σ s' t', (hatDNFA H).Path s' t' (b :: u))) hsub)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [nfaAcceptsPaths_def, nfaAdmissiblePath_def, Nat.card_congr e,
      ← natCard_hatDNFA_start_eq H]
    have _ := Fintype.ofFinite (hatDNFA H).start
    classical
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_unique]

end ConjugacyReduced

end Papers.arxiv_2106_11552
