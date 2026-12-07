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

public import PaperLib.Computability.Automata.GeneratingSeries
public import PaperLib.Computability.Automata.MyhillNerode
public import PaperLib.LinearAlgebra.Matrix.PerronGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2106_11552.AutomataDefs

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Essential Parts, Myhill–Nerode, Ergodic NFAs, and Language Entropy (§2, §5, §5.5)

Formalization of the essential-part lemma (`lem-on-essential-part`), Myhill–Nerode minimality
(`NERODE:Theorem`), the factorial-language repair and counterexample for the §2 Lind–Marcus
Theorem 3.3.11 citation, the base automaton construction, and the Perron–Frobenius entropy
formula for `"Finitely generated subgroups of free groups as formal languages and their cogrowth"`
(`arXiv:2106.11552v2`).

## Main declarations

- **Essential part & Myhill–Nerode (§2, §5)**: `lem_on_essential_part`, `nerode_theorem`,
  `isMinimalDFA_iff_accessible_distinguishable`.
- **Ergodic NFAs & Lind–Marcus Thm 3.3.11 (§2)**: `erratum_irreducible_regular_not_ergodic`,
  `isIrreducible_iff_exists_ergodic_nfa`.
- **Language entropy & base automaton (§5.5)**: `langEntropy`, `baseAutomaton`,
  `baseAutomaton_adjMatrixNat_eq`, `lem_51`, `lem_52`, `lem_final_5`, `prop_aux`,
  `langEntropy_baseAutomaton_eq_log_perronRoot`,
  `langEntropy_baseAutomaton_eq_log_perronRoot_of_isErgodic`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open Filter
open scoped Matrix Topology

/-! ### 1. Essential Part and Myhill–Nerode Minimality (§2, §5) -/

section EssentialAndNerode

variable {α Q : Type*}

/-- **Lemma (`lem-on-essential-part`)**: Every `M : NFA α Q` has an essential part
`nfaEssentialSubautomaton M`. Moreover, if `M` is unambiguous, every essential part `S` of `M`
has the exact same states, initial states, and accepting states as `nfaEssentialSubautomaton M`. -/
theorem lem_on_essential_part (M : NFA α Q) :
    (nfaEssentialSubautomaton M).IsEssentialPart ∧
      (NFAIsUnambiguous M → ∀ S : NFASubautomaton M, S.IsEssentialPart →
        S = nfaEssentialSubautomaton M) := by
  constructor
  · rw [NFASubautomaton.isEssentialPart_def]
    constructor
    · ext w
      rw [NFA.accepts_iff_exists_path, NFA.accepts_iff_exists_path]
      constructor
      · rintro ⟨s, hs, t, ht, ⟨p⟩⟩
        rw [NFASubautomaton.toNFA_start, nfaEssentialSubautomaton_start] at hs
        rw [NFASubautomaton.toNFA_accept, nfaEssentialSubautomaton_accept] at ht
        exact ⟨s, hs.1, t, ht.1, ⟨(nfaEssentialSubautomaton M).pathToNFA p⟩⟩
      · rintro ⟨s, hs, t, ht, ⟨p⟩⟩
        have hs_ess : s ∈ nfaEssentialStates M :=
          (mem_nfaEssentialStates_iff M s).mpr ⟨s, hs, t, ht, [], w, ⟨NFA.Path.nil s⟩, ⟨p⟩⟩
        have ht_ess : t ∈ nfaEssentialStates M :=
          (mem_nfaEssentialStates_iff M t).mpr ⟨s, hs, t, ht, w, [], ⟨p⟩, ⟨NFA.Path.nil t⟩⟩
        rw [NFASubautomaton.toNFA_start, nfaEssentialSubautomaton_start,
          NFASubautomaton.toNFA_accept, nfaEssentialSubautomaton_accept]
        exact ⟨s, ⟨hs, hs_ess⟩, t, ⟨ht, ht_ess⟩,
          ⟨nfaEssentialSubautomaton_pathLift p hs_ess ht_ess⟩⟩
    · intro q hq
      rw [nfaEssentialSubautomaton_states] at hq
      have hq_ess : q ∈ nfaEssentialStates M := hq
      obtain ⟨s, hs, t, ht, w₁, w₂, ⟨p₁⟩, ⟨p₂⟩⟩ := (mem_nfaEssentialStates_iff M q).mp hq
      have hs_ess : s ∈ nfaEssentialStates M :=
        (mem_nfaEssentialStates_iff M s).mpr
          ⟨s, hs, t, ht, [], w₁ ++ w₂, ⟨NFA.Path.nil s⟩, ⟨nfaPathAppend M p₁ p₂⟩⟩
      have ht_ess : t ∈ nfaEssentialStates M :=
        (mem_nfaEssentialStates_iff M t).mpr
          ⟨s, hs, t, ht, w₁ ++ w₂, [], ⟨nfaPathAppend M p₁ p₂⟩, ⟨NFA.Path.nil t⟩⟩
      rw [nfaEssentialSubautomaton_start, nfaEssentialSubautomaton_accept]
      exact ⟨s, ⟨hs, hs_ess⟩, t, ⟨ht, ht_ess⟩, w₁, w₂,
        ⟨nfaEssentialSubautomaton_pathLift p₁ hs_ess hq_ess⟩,
        ⟨nfaEssentialSubautomaton_pathLift p₂ hq_ess ht_ess⟩⟩
  · intro hunamb S hSess
    rw [NFASubautomaton.isEssentialPart_def] at hSess
    obtain ⟨hL, hSess⟩ := hSess
    have hstates : S.states = nfaEssentialStates M := by
      ext q
      constructor
      · intro hq
        obtain ⟨s, hs, t, ht, w₁, w₂, ⟨p₁⟩, ⟨p₂⟩⟩ := hSess q hq
        exact (mem_nfaEssentialStates_iff M q).mpr
          ⟨s, (S.start_subset hs).1, t, (S.accept_subset ht).1, w₁, w₂,
            ⟨S.pathToNFA p₁⟩, ⟨S.pathToNFA p₂⟩⟩
      · intro hq
        obtain ⟨s, hs, t, ht, w₁, w₂, ⟨p₁⟩, ⟨p₂⟩⟩ := (mem_nfaEssentialStates_iff M q).mp hq
        have hw : w₁ ++ w₂ ∈ M.accepts := by
          rw [NFA.accepts_iff_exists_path]
          exact ⟨s, hs, t, ht, ⟨nfaPathAppend M p₁ p₂⟩⟩
        rw [← hL, NFA.accepts_iff_exists_path] at hw
        obtain ⟨s', hs', t', ht', ⟨p'⟩⟩ := hw
        rw [NFASubautomaton.toNFA_start] at hs'
        rw [NFASubautomaton.toNFA_accept] at ht'
        have hp_eq := hunamb.path_eq hs ht (S.start_subset hs').1 (S.accept_subset ht').1
          (nfaPathAppend M p₁ p₂) (S.pathToNFA p')
        have hs_eq : s = s' := congrArg Sigma.fst hp_eq
        subst hs_eq
        have hp1 : (⟨t, nfaPathAppend M p₁ p₂⟩ : Σ t₀, M.Path s t₀ (w₁ ++ w₂)) =
            ⟨t', S.pathToNFA p'⟩ := eq_of_heq (Sigma.mk.inj_iff.mp hp_eq).2
        have ht_eq : t = t' := congrArg Sigma.fst hp1
        subst ht_eq
        have hpath_eq : nfaPathAppend M p₁ p₂ = S.pathToNFA p' :=
          eq_of_heq (Sigma.mk.inj_iff.mp hp1).2
        have hsplit := congrArg (nfaPathSplit M w₁ w₂) hpath_eq
        rw [nfaPathSplit_nfaPathAppend] at hsplit
        have hm_eq : q = (nfaPathSplit M w₁ w₂ (S.pathToNFA p')).1 := congrArg Sigma.fst hsplit
        let spS := nfaPathSplit S.toNFA w₁ w₂ p'
        have hps : S.pathToNFA p' =
            nfaPathAppend M (S.pathToNFA spS.2.1) (S.pathToNFA spS.2.2) := by
          rw [← S.pathToNFA_append spS.2.1 spS.2.2, nfaPathAppend_nfaPathSplit]
        have hsp_eq := congrArg (nfaPathSplit M w₁ w₂) hps
        rw [nfaPathSplit_nfaPathAppend] at hsp_eq
        have hm_eq' : (nfaPathSplit M w₁ w₂ (S.pathToNFA p')).1 = spS.1 :=
          congrArg Sigma.fst hsp_eq
        rw [hm_eq, hm_eq']
        exact S.target_mem_states_of_path (S.start_subset hs').2 spS.2.1
    have hstart : S.start = M.start ∩ nfaEssentialStates M := by
      refine Set.Subset.antisymm (hstates ▸ S.start_subset) ?_
      rintro s ⟨hs, hs_ess⟩
      obtain ⟨_, _, t₀, ht₀, _, v, _, ⟨pv⟩⟩ := (mem_nfaEssentialStates_iff M s).mp hs_ess
      have hv : v ∈ M.accepts := by
        rw [NFA.accepts_iff_exists_path]
        exact ⟨s, hs, t₀, ht₀, ⟨pv⟩⟩
      rw [← hL, NFA.accepts_iff_exists_path] at hv
      obtain ⟨s₁, hs₁, t₁, ht₁, ⟨pv'⟩⟩ := hv
      rw [NFASubautomaton.toNFA_start] at hs₁
      rw [NFASubautomaton.toNFA_accept] at ht₁
      have hp_eq := hunamb.path_eq hs ht₀ (S.start_subset hs₁).1 (S.accept_subset ht₁).1
        pv (S.pathToNFA pv')
      have hs_eq : s = s₁ := congrArg Sigma.fst hp_eq
      exact hs_eq ▸ hs₁
    have haccept : S.accept = M.accept ∩ nfaEssentialStates M := by
      refine Set.Subset.antisymm (hstates ▸ S.accept_subset) ?_
      rintro t ⟨ht, ht_ess⟩
      obtain ⟨s₀, hs₀, _, _, u, _, ⟨pu⟩, _⟩ := (mem_nfaEssentialStates_iff M t).mp ht_ess
      have hu : u ∈ M.accepts := by
        rw [NFA.accepts_iff_exists_path]
        exact ⟨s₀, hs₀, t, ht, ⟨pu⟩⟩
      rw [← hL, NFA.accepts_iff_exists_path] at hu
      obtain ⟨s₁, hs₁, t₁, ht₁, ⟨pu'⟩⟩ := hu
      rw [NFASubautomaton.toNFA_start] at hs₁
      rw [NFASubautomaton.toNFA_accept] at ht₁
      have hp_eq := hunamb.path_eq hs₀ ht (S.start_subset hs₁).1 (S.accept_subset ht₁).1
        pu (S.pathToNFA pu')
      have ht_eq : t = t₁ := congrArg (fun x ↦ x.2.1) hp_eq
      exact ht_eq ▸ ht₁
    exact NFASubautomaton.ext (hstates.trans (nfaEssentialSubautomaton_states M).symm)
      (hstart.trans (nfaEssentialSubautomaton_start M).symm)
      (haccept.trans (nfaEssentialSubautomaton_accept M).symm)

/-- Myhill–Nerode minimality theorem (`NERODE:Theorem`): for a regular language `L`, `L.nerodeDFA`
recognizes `L`, is minimal, and every minimal DFA `M` for `L` is isomorphic to `L.nerodeDFA`
via `DFA.reindex`. -/
theorem nerode_theorem {α : Type*} {L : Language α} (hL : L.IsRegular) :
    L.nerodeDFA.accepts = L ∧
      ∃ _ : Finite L.NerodeQuotient,
        IsMinimalDFA L.nerodeDFA ∧
          ∀ {Q : Type*} (M : DFA α Q),
            M.accepts = L → IsMinimalDFA M →
              ∃ e : Q ≃ L.NerodeQuotient, M.reindex e = L.nerodeDFA := by
  have hfin : Finite L.NerodeQuotient := (Language.isRegular_iff_finite_nerodeQuotient L).mp hL
  refine ⟨L.nerodeDFA_accepts, hfin, ?_, ?_⟩
  · rw [isMinimalDFA_def]
    refine ⟨hfin, fun Q' _ M' hM' ↦ ?_⟩
    exact Language.natCard_nerodeQuotient_le_of_accepts_eq (hM'.trans L.nerodeDFA_accepts)
  · intro Q M hM hmin
    have _ := hmin.finite
    have hcard_le : Nat.card Q ≤ Nat.card L.NerodeQuotient :=
      hmin.le_card L.nerodeDFA (L.nerodeDFA_accepts.trans hM.symm)
    have hcard_ge : Nat.card L.NerodeQuotient ≤ Nat.card Q :=
      Language.natCard_nerodeQuotient_le_of_accepts_eq hM
    have hcard_eq : Nat.card Q = Nat.card L.NerodeQuotient := le_antisymm hcard_le hcard_ge
    have hinj : Function.Injective (Language.nerodeQuotientToState M (L := L)) :=
      Language.nerodeQuotientToState_injective hM
    have _ := Fintype.ofFinite Q
    have _ := Fintype.ofFinite L.NerodeQuotient
    have hbij : Function.Bijective (Language.nerodeQuotientToState M (L := L)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hcard_eq.symm⟩
    let eQ : L.NerodeQuotient ≃ Q := Equiv.ofBijective _ hbij
    let e : Q ≃ L.NerodeQuotient := eQ.symm
    have he_eval : ∀ w : List α, e (M.eval w) = L.nerodeQuotientMk w := by
      intro w
      apply eQ.injective
      simp only [e, eQ, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
      obtain ⟨q₀, hq₀⟩ := hbij.surjective (M.eval w)
      have hr : L.reachableToNerodeQuotient M
            ⟨Language.nerodeQuotientToState M q₀, Language.nerodeQuotientToState_mem_range M q₀⟩ =
          L.reachableToNerodeQuotient M ⟨M.eval w, ⟨w, rfl⟩⟩ := by
        congr 1; exact Subtype.ext hq₀
      rw [Language.reachableToNerodeQuotient_nerodeQuotientToState hM q₀,
        Language.reachableToNerodeQuotient_apply hM w ⟨w, rfl⟩] at hr
      rw [← hr]
      exact hq₀.symm
    refine ⟨e, DFA.ext ?_ ?_ ?_⟩
    · ext q a
      obtain ⟨w, hw⟩ := L.nerodeQuotientMk_surjective q
      rw [← hw]
      have he_symm : e.symm (L.nerodeQuotientMk w) = M.eval w := by
        rw [← he_eval w, e.symm_apply_apply]
      change e (M.step (e.symm (L.nerodeQuotientMk w)) a) =
        L.nerodeDFA.step (L.nerodeQuotientMk w) a
      rw [he_symm, ← DFA.eval_append_singleton, he_eval (w ++ [a]), Language.nerodeDFA_step]
    · change e M.start = L.nerodeDFA.start
      rw [← DFA.eval_nil, he_eval [], Language.nerodeDFA_start]
    · ext q'
      obtain ⟨w, hw⟩ := L.nerodeQuotientMk_surjective q'
      rw [← hw]
      change e.symm (L.nerodeQuotientMk w) ∈ M.accept ↔ L.nerodeQuotientMk w ∈ L.nerodeDFA.accept
      rw [Language.nerodeQuotientMk_mem_accept_nerodeDFA, ← he_eval w, e.symm_apply_apply,
        ← DFA.mem_accepts, hM]

/-- Accessibility and pairwise distinguishability criterion for DFA minimality. -/
theorem isMinimalDFA_iff_accessible_distinguishable {α Q : Type*} (M : DFA α Q) :
    IsMinimalDFA M ↔
      Finite Q ∧
        Function.Surjective M.eval ∧
          ∀ q₁ q₂ : Q, M.acceptsFrom q₁ = M.acceptsFrom q₂ → q₁ = q₂ := by
  constructor
  · intro hmin
    have _ := hmin.finite
    have hreg : M.accepts.IsRegular := by
      have _ := Fintype.ofFinite Q
      exact Language.isRegular_iff.mpr ⟨Q, ‹_›, M, rfl⟩
    obtain ⟨_, _, _, huniq⟩ := nerode_theorem hreg
    obtain ⟨e, he⟩ := huniq M rfl hmin
    have he_eval : ∀ w : List α, e (M.eval w) = M.accepts.nerodeQuotientMk w := by
      intro w
      have h1 := congrArg (fun D : DFA α M.accepts.NerodeQuotient ↦ D.eval w) he
      rw [DFA.eval_reindex, Language.nerodeDFA_eval] at h1
      exact h1
    refine ⟨hmin.finite, ?_, ?_⟩
    · intro q
      obtain ⟨w, hw⟩ := M.accepts.nerodeQuotientMk_surjective (e q)
      exact ⟨w, e.injective ((he_eval w).trans hw)⟩
    · intro q₁ q₂ hacc
      obtain ⟨u, rfl⟩ : ∃ u, q₁ = M.eval u := by
        obtain ⟨u, hu⟩ := M.accepts.nerodeQuotientMk_surjective (e q₁)
        exact ⟨u, (e.injective ((he_eval u).trans hu)).symm⟩
      obtain ⟨v, rfl⟩ : ∃ v, q₂ = M.eval v := by
        obtain ⟨v, hv⟩ := M.accepts.nerodeQuotientMk_surjective (e q₂)
        exact ⟨v, (e.injective ((he_eval v).trans hv)).symm⟩
      apply e.injective
      rw [he_eval u, he_eval v, Language.nerodeQuotientMk_eq_iff, Language.nerodeCongruence_iff]
      have h1 : M.acceptsFrom (M.eval u) = M.accepts.leftQuotient u := by
        change M.acceptsFrom (M.evalFrom M.start u) = (M.acceptsFrom M.start).leftQuotient u
        exact DFA.acceptsFrom_evalFrom M M.start u
      have h2 : M.acceptsFrom (M.eval v) = M.accepts.leftQuotient v := by
        change M.acceptsFrom (M.evalFrom M.start v) = (M.acceptsFrom M.start).leftQuotient v
        exact DFA.acceptsFrom_evalFrom M M.start v
      rw [← h1, ← h2, hacc]
  · rw [isMinimalDFA_def]
    rintro ⟨hfinQ, hsurj, hdist⟩
    refine ⟨hfinQ, fun Q' _ M' hM' ↦ ?_⟩
    have _ := Fintype.ofFinite Q
    have _ := Fintype.ofFinite Q'
    have hfinN : Finite M.accepts.NerodeQuotient :=
      Language.finite_nerodeQuotient_of_accepts_eq (M := M) rfl
    have _ := Fintype.ofFinite M.accepts.NerodeQuotient
    have hinj : Function.Injective (Language.nerodeQuotientToState M (L := M.accepts)) :=
      Language.nerodeQuotientToState_injective rfl
    have hsurj_n : Function.Surjective (Language.nerodeQuotientToState M (L := M.accepts)) := by
      intro q
      obtain ⟨w, rfl⟩ := hsurj q
      refine ⟨M.accepts.nerodeQuotientMk w, ?_⟩
      apply hdist
      rw [Language.nerodeQuotientToState_def]
      change M.acceptsFrom (M.evalFrom M.start (M.accepts.nerodeQuotientMk w).out) =
        M.acceptsFrom (M.evalFrom M.start w)
      rw [DFA.acceptsFrom_evalFrom, DFA.acceptsFrom_evalFrom]
      have hcon : M.accepts.NerodeCongruence (M.accepts.nerodeQuotientMk w).out w :=
        (M.accepts.nerodeQuotientMk_eq_iff).mp (Language.nerodeQuotientMk_out M.accepts _)
      exact (Language.nerodeCongruence_iff _).mp hcon
    have hcard_q : Nat.card Q = Nat.card M.accepts.NerodeQuotient := by
      simp only [Nat.card_eq_fintype_card]
      exact (Fintype.card_of_bijective ⟨hinj, hsurj_n⟩).symm
    rw [hcard_q]
    exact Language.natCard_nerodeQuotient_le_of_accepts_eq hM'

end EssentialAndNerode

/-! ### 2. Ergodic NFAs and Lind–Marcus Theorem 3.3.11 (§2) -/

section ErgodicRepresentation

private def counterexampleDFA : DFA Unit (Fin 5) where
  step q _ := match q with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 3
  start := 0
  accept := {1, 4}

private theorem counterexampleDFA_eval_eq (w : List Unit) :
    counterexampleDFA.eval w =
      if w.length = 0 then 0 else
      if w.length = 1 then 1 else
      if w.length = 2 then 2 else
      if Even w.length then 4 else 3 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    cases a
    rw [DFA.eval_append_singleton, ih, List.length_append, List.length_singleton]
    rcases hw : w.length with _ | _ | _ | m
    · simp [counterexampleDFA]
    · simp [counterexampleDFA]
    · simp [counterexampleDFA, show ¬ Even 3 by decide]
    · have h0 : m + 3 ≠ 0 := by omega
      have h1 : m + 3 ≠ 1 := by omega
      have h2 : m + 3 ≠ 2 := by omega
      have h0' : m + 3 + 1 ≠ 0 := by omega
      have h1' : m + 3 + 1 ≠ 1 := by omega
      have h2' : m + 3 + 1 ≠ 2 := by omega
      simp only [h0, h1, h2, h0', h1', h2', ↓reduceIte, Nat.even_add_one]
      split_ifs <;> simp [counterexampleDFA]

private theorem counterexampleDFA_eval_length (w : List Unit) :
    (counterexampleDFA.eval w = 1 ↔ w.length = 1) ∧
      (counterexampleDFA.eval w = 4 ↔ 4 ≤ w.length ∧ Even w.length) := by
  rw [counterexampleDFA_eval_eq]
  split_ifs with h0 h1 h2 hev
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · obtain ⟨k, hk⟩ := hev
    exact ⟨⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩,
      ⟨fun _ ↦ ⟨by omega, ⟨k, hk⟩⟩, fun _ ↦ rfl⟩⟩
  · exact ⟨⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩,
      ⟨fun h ↦ absurd h (by decide), fun ⟨_, h⟩ ↦ absurd h hev⟩⟩

/-- Counterexample to the unrestricted §2 claim citing Lind–Marcus Theorem 3.3.11:
`L = {w : List Unit | w.length = 1 ∨ (4 ≤ w.length ∧ Even w.length)}` is regular and
irreducible, yet is not recognized by any ergodic NFA. -/
theorem erratum_irreducible_regular_not_ergodic :
    ∃ L : Language Unit,
      L.IsRegular ∧ LanguageIsIrreducible L ∧
        ¬ ∃ (Q : Type) (_ : Finite Q) (M : NFA Unit Q), NFAIsErgodic M ∧ M.accepts = L := by
  let L : Language Unit := {w : List Unit | w.length = 1 ∨ (4 ≤ w.length ∧ Even w.length)}
  have hacc : counterexampleDFA.accepts = L := by
    ext w
    rw [DFA.mem_accepts]
    have hev := counterexampleDFA_eval_length w
    change (counterexampleDFA.eval w = 1 ∨ counterexampleDFA.eval w = 4) ↔
      (w.length = 1 ∨ (4 ≤ w.length ∧ Even w.length))
    rw [hev.1, hev.2]
  refine ⟨L, ⟨Fin 5, inferInstance, counterexampleDFA, hacc⟩, ?_, ?_⟩
  · rw [languageIsIrreducible_def]
    intro w₁ hw₁ w₂ hw₂
    have h1 : w₁.length = 1 ∨ (4 ≤ w₁.length ∧ Even w₁.length) := hw₁
    have h2 : w₂.length = 1 ∨ (4 ≤ w₂.length ∧ Even w₂.length) := hw₂
    have hlen12 : 2 ≤ w₁.length + w₂.length := by omega
    by_cases hev : Even (w₁.length + w₂.length)
    · refine ⟨[(), ()], Or.inr ⟨by simp; omega, ?_⟩⟩
      obtain ⟨k, hk⟩ := hev
      refine ⟨k + 1, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · refine ⟨[()], Or.inr ⟨?_, ?_⟩⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        have hodd : w₁.length + w₂.length ≠ 2 := by
          intro heq
          apply hev
          rw [heq]
          exact ⟨1, rfl⟩
        omega
      · have hmod : (w₁.length + w₂.length) % 2 = 1 := by
          by_contra h0
          apply hev
          exact ⟨(w₁.length + w₂.length) / 2, by omega⟩
        refine ⟨(w₁.length + w₂.length + 1) / 2, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
  · rintro ⟨Q, _, M, herg, hM⟩
    obtain ⟨_, herg⟩ := (nfaIsErgodic_def M).mp herg
    have hunit : [()] ∈ M.accepts := by
      rw [hM]
      exact Or.inl rfl
    rw [NFA.accepts_iff_exists_path] at hunit
    obtain ⟨s, hs, t, ht, ⟨p₁⟩⟩ := hunit
    obtain ⟨z, ⟨p₂⟩⟩ := herg t s
    have hp121 : [()] ++ z ++ [()] ∈ M.accepts := by
      rw [NFA.accepts_iff_exists_path]
      exact ⟨s, hs, t, ht, ⟨nfaPathAppend M (nfaPathAppend M p₁ p₂) p₁⟩⟩
    rw [hM] at hp121
    have hz_even : Even z.length := by
      rcases hp121 with h1 | ⟨_, ⟨k, hk⟩⟩
      · simp at h1
      · refine ⟨k - 1, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hk
        omega
    have hp3 : [()] ++ z ++ [()] ++ z ++ [()] ∈ M.accepts := by
      rw [NFA.accepts_iff_exists_path]
      exact ⟨s, hs, t, ht,
        ⟨nfaPathAppend M
          (nfaPathAppend M (nfaPathAppend M (nfaPathAppend M p₁ p₂) p₁) p₂) p₁⟩⟩
    rw [hM] at hp3
    rcases hp3 with h1 | ⟨_, ⟨k, hk⟩⟩
    · simp at h1
    · obtain ⟨m, hm⟩ := hz_even
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      omega

private def nerodeCoaccNFA {α : Type*} (L : Language α) :
    NFA α
      {q : L.NerodeQuotient // ∃ v : List α, L.nerodeDFA.evalFrom q v ∈ L.nerodeDFA.accept} where
  step q a := {q' | L.nerodeDFA.step q.1 a = q'.1}
  start := Set.univ
  accept := Set.univ

private theorem pathCoaccOfEvalFrom {α : Type*} (L : Language α) :
    ∀ (t : List α) (s : L.NerodeQuotient) (suf : List α),
      L.nerodeDFA.evalFrom (L.nerodeDFA.evalFrom s t) suf ∈ L.nerodeDFA.accept →
      ∃ (hs : ∃ v, L.nerodeDFA.evalFrom s v ∈ L.nerodeDFA.accept)
        (ht : ∃ v, L.nerodeDFA.evalFrom (L.nerodeDFA.evalFrom s t) v ∈ L.nerodeDFA.accept),
        Nonempty ((nerodeCoaccNFA L).Path ⟨s, hs⟩ ⟨L.nerodeDFA.evalFrom s t, ht⟩ t)
  | [], s, suf, hacc =>
    ⟨⟨suf, hacc⟩, ⟨suf, hacc⟩, ⟨NFA.Path.nil _⟩⟩
  | a :: t, s, suf, hacc => by
    have hs : ∃ v, L.nerodeDFA.evalFrom s v ∈ L.nerodeDFA.accept :=
      ⟨a :: (t ++ suf), by
        rw [DFA.evalFrom_cons, DFA.evalFrom_of_append]
        exact hacc⟩
    obtain ⟨hs', ht, ⟨p⟩⟩ := pathCoaccOfEvalFrom L t (L.nerodeDFA.step s a) suf hacc
    let s₀ : {q : L.NerodeQuotient // ∃ v, L.nerodeDFA.evalFrom q v ∈ L.nerodeDFA.accept} :=
      ⟨s, hs⟩
    let r₀ : {q : L.NerodeQuotient // ∃ v, L.nerodeDFA.evalFrom q v ∈ L.nerodeDFA.accept} :=
      ⟨L.nerodeDFA.step s a, hs'⟩
    let t₀ : {q : L.NerodeQuotient // ∃ v, L.nerodeDFA.evalFrom q v ∈ L.nerodeDFA.accept} :=
      ⟨L.nerodeDFA.evalFrom s (a :: t), ht⟩
    exact ⟨hs, ht, ⟨NFA.Path.cons r₀ s₀ t₀ a t rfl p⟩⟩

private theorem evalFrom_eq_of_sink_path {α Q : Type*} {L : Language α}
    (M : NFA α Q) (f : Q → L.NerodeQuotient)
    (hf : ∀ {q q' : Q} {a : α}, q' ∈ M.step q a → L.nerodeDFA.step (f q) a = f q') :
    ∀ {s t : Q} {w : List α}, M.Path s t w → L.nerodeDFA.evalFrom (f s) w = f t
  | _, _, [], NFA.Path.nil _ => rfl
  | s, t, a :: w, NFA.Path.cons r _ _ _ _ hr p => by
    rw [DFA.evalFrom_cons, hf hr]
    exact evalFrom_eq_of_sink_path M f hf p

/-- **Lind–Marcus Theorem 3.3.11 (repaired for factorial regular languages)**: a regular language
`L` closed under taking subwords (`u ++ v ++ w ∈ L → v ∈ L`) is irreducible if and only if it is
recognized by some finite ergodic NFA. -/
theorem isIrreducible_iff_exists_ergodic_nfa {α : Type*} {L : Language α}
    (hL : L.IsRegular) (hfac : ∀ u v w : List α, u ++ v ++ w ∈ L → v ∈ L) :
    LanguageIsIrreducible L ↔
      ∃ (Q : Type) (_ : Finite Q) (M : NFA α Q), NFAIsErgodic M ∧ M.accepts = L := by
  classical
  constructor
  · intro hirr
    rw [languageIsIrreducible_def] at hirr
    by_cases hne : ∃ w₀ : List α, w₀ ∈ L
    · obtain ⟨w₀, hw₀⟩ := hne
      have hfinN : Finite L.NerodeQuotient :=
        (Language.isRegular_iff_finite_nerodeQuotient L).mp hL
      let C := {q : L.NerodeQuotient // ∃ v : List α, L.nerodeDFA.evalFrom q v ∈ L.nerodeDFA.accept}
      have _ : Finite C := Subtype.finite
      have _ := Fintype.ofFinite C
      have hC_ne : Nonempty C := by
        refine ⟨⟨L.nerodeDFA.start, w₀, ?_⟩⟩
        change L.nerodeDFA.eval w₀ ∈ L.nerodeDFA.accept
        rwa [← DFA.mem_accepts, L.nerodeDFA_accepts]
      let Reaches (q₁ q₂ : C) : Prop := ∃ w : List α, Nonempty ((nerodeCoaccNFA L).Path q₁ q₂ w)
      have hR_refl : ∀ q : C, Reaches q q := fun q ↦ ⟨[], ⟨NFA.Path.nil q⟩⟩
      have hR_trans : ∀ {q₁ q₂ q₃ : C}, Reaches q₁ q₂ → Reaches q₂ q₃ → Reaches q₁ q₃ := by
        rintro q₁ q₂ q₃ ⟨u, ⟨pu⟩⟩ ⟨v, ⟨pv⟩⟩
        exact ⟨u ++ v, ⟨nfaPathAppend (nerodeCoaccNFA L) pu pv⟩⟩
      let reachFin (q : C) : Finset C := Finset.univ.filter fun q' ↦ Reaches q q'
      obtain ⟨q₀, _, hq₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset C)
        (fun q ↦ (reachFin q).card) Finset.univ_nonempty
      let K := {q : C // Reaches q₀ q}
      have _ : Finite K := Subtype.finite
      have _ := Fintype.ofFinite K
      have hK_scc : ∀ q₁ q₂ : K, Reaches q₁.1 q₂.1 := by
        intro ⟨q₁, hq₁⟩ ⟨q₂, _⟩
        have hsub : reachFin q₁ ⊆ reachFin q₀ := by
          intro x hx
          simp only [reachFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hR_trans hq₁ hx
        have heq : reachFin q₁ = reachFin q₀ :=
          Finset.eq_of_subset_of_card_le hsub (hq₀_min q₁ (Finset.mem_univ q₁))
        have hq₀_mem : q₀ ∈ reachFin q₁ := by
          rw [heq]
          simp only [reachFin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hR_refl q₀
        simp only [reachFin, Finset.mem_filter, Finset.mem_univ, true_and] at hq₀_mem
        exact hR_trans hq₀_mem ‹Reaches q₀ q₂›
      let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
      let M : NFA α (Fin (Fintype.card K)) :=
        { step := fun i a ↦ {j | L.nerodeDFA.step (e.symm i).1.1 a = (e.symm j).1.1}
          start := Set.univ
          accept := Set.univ }
      have hpath_lift : ∀ {q₁ q₂ : C} {w : List α} (hq₁ : Reaches q₀ q₁),
          (nerodeCoaccNFA L).Path q₁ q₂ w →
          ∃ hq₂ : Reaches q₀ q₂, Nonempty (M.Path (e ⟨q₁, hq₁⟩) (e ⟨q₂, hq₂⟩) w) := by
        intro q₁ q₂ w hq₁ p
        induction p with
        | nil s => exact ⟨hq₁, ⟨NFA.Path.nil _⟩⟩
        | cons r s t a u hr _ ih =>
          have hqr : Reaches q₀ r :=
            hR_trans hq₁ ⟨[a], ⟨NFA.Path.cons r s r a [] hr (NFA.Path.nil r)⟩⟩
          obtain ⟨ht, ⟨pt⟩⟩ := ih hqr
          have hm_step : e ⟨r, hqr⟩ ∈ M.step (e ⟨s, hq₁⟩) a := by
            change L.nerodeDFA.step (e.symm (e ⟨s, hq₁⟩)).1.1 a = (e.symm (e ⟨r, hqr⟩)).1.1
            rw [e.symm_apply_apply, e.symm_apply_apply]
            exact hr
          exact ⟨ht, ⟨NFA.Path.cons _ _ _ a u hm_step pt⟩⟩
      refine ⟨Fin (Fintype.card K), inferInstance, M,
        (nfaIsErgodic_def M).mpr ⟨⟨e ⟨q₀, hR_refl q₀⟩⟩, ?_⟩, ?_⟩
      · intro i j
        have h1 : Reaches (e.symm i).1 (e.symm j).1 := hK_scc (e.symm i) (e.symm j)
        obtain ⟨w, ⟨pw⟩⟩ := h1
        obtain ⟨hj, ⟨pm⟩⟩ := hpath_lift (e.symm i).2 pw
        have hj_eq : (⟨(e.symm j).1, hj⟩ : K) = e.symm j := Subtype.ext rfl
        rw [hj_eq, e.apply_symm_apply, e.apply_symm_apply] at pm
        exact ⟨w, ⟨pm⟩⟩
      · ext w
        constructor
        · intro hw
          rw [NFA.accepts_iff_exists_path] at hw
          obtain ⟨i, _, j, _, ⟨p⟩⟩ := hw
          have hev : L.nerodeDFA.evalFrom (e.symm i).1.1 w = (e.symm j).1.1 :=
            evalFrom_eq_of_sink_path M (fun k ↦ (e.symm k).1.1) (fun hr ↦ hr) p
          obtain ⟨u, hu⟩ := L.nerodeDFA_eval_surjective (e.symm i).1.1
          obtain ⟨v, hv⟩ := (e.symm j).1.2
          have huv : u ++ w ++ v ∈ L := by
            rw [← L.nerodeDFA_accepts, DFA.mem_accepts, DFA.eval_append, DFA.eval_append, hu, hev]
            exact hv
          exact hfac u w v huv
        · intro hw
          obtain ⟨u₀, hu₀⟩ := L.nerodeDFA_eval_surjective q₀.1
          obtain ⟨v₀, hv₀⟩ := q₀.2
          have hu₀v₀ : u₀ ++ v₀ ∈ L := by
            rw [← L.nerodeDFA_accepts, DFA.mem_accepts, DFA.eval_append, hu₀]
            exact hv₀
          obtain ⟨z, hz⟩ := hirr (u₀ ++ v₀) hu₀v₀ w hw
          have hz_acc : L.nerodeDFA.evalFrom (L.nerodeDFA.evalFrom q₀.1 ((v₀ ++ z) ++ w)) [] ∈
              L.nerodeDFA.accept := by
            rw [DFA.evalFrom_nil, ← hu₀, ← DFA.eval_append]
            have hassoc : u₀ ++ ((v₀ ++ z) ++ w) = (u₀ ++ v₀) ++ z ++ w := by
              simp [List.append_assoc]
            rw [hassoc, ← DFA.mem_accepts, L.nerodeDFA_accepts]
            exact hz
          obtain ⟨hq₀', hend, ⟨p_full⟩⟩ := pathCoaccOfEvalFrom L ((v₀ ++ z) ++ w) q₀.1 [] hz_acc
          have hq₀_eq : (⟨q₀.1, hq₀'⟩ : C) = q₀ := Subtype.ext rfl
          rw [hq₀_eq] at p_full
          let sp := nfaPathSplit (nerodeCoaccNFA L) (v₀ ++ z) w p_full
          have hm : Reaches q₀ sp.1 := ⟨v₀ ++ z, ⟨sp.2.1⟩⟩
          obtain ⟨hendK, ⟨pK⟩⟩ := hpath_lift hm sp.2.2
          rw [NFA.accepts_iff_exists_path]
          exact ⟨e ⟨sp.1, hm⟩, trivial, e ⟨_, hendK⟩, trivial, ⟨pK⟩⟩
    · let M0 : NFA α Unit := ⟨fun _ _ ↦ Set.univ, ∅, ∅⟩
      refine ⟨Unit, inferInstance, M0, (nfaIsErgodic_def M0).mpr ⟨⟨()⟩, ?_⟩, ?_⟩
      · intro q q'; cases q; cases q'; exact ⟨[], ⟨NFA.Path.nil ()⟩⟩
      · ext w
        simp only [M0, NFA.accepts_iff_exists_path, Set.mem_empty_iff_false, false_and,
          exists_false, false_iff]
        intro hw
        exact hne ⟨w, hw⟩
  · rintro ⟨Q, _, M, herg, rfl⟩
    exact isIrreducible_accepts_of_isErgodic M herg

end ErgodicRepresentation

/-! ### 3. Base Automaton, Language Entropy, and Perron–Frobenius Entropy (§5.5) -/

section EntropyTheory

variable {α Q : Type*}

/-- Language entropy `h(L) = limsup_{n → ∞} log |B_n(L)| / n` (`eqn:entropy_def`). -/
noncomputable def langEntropy (L : Language α) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ Real.log (Language.wordCount L n : ℝ) / (n : ℝ)) Filter.atTop

theorem langEntropy_def (L : Language α) :
    langEntropy L =
      Filter.limsup (fun n : ℕ ↦ Real.log (Language.wordCount L n : ℝ) / (n : ℝ)) Filter.atTop :=
  by rfl

/-- The base automaton `breve(A)` of `M : NFA α Q` (§5.5): same state space `Q`, alphabet
`NFAMooreEdge M`, all states both initial and accepting, and each edge `e = (q, a, q')` transitions
uniquely from `q` to `q'` under label `e`. -/
def baseAutomaton (M : NFA α Q) : NFA (NFAMooreEdge M) Q where
  step q e := {q' : Q | e.1.1 = q ∧ e.1.2.2 = q'}
  start := Set.univ
  accept := Set.univ

@[simp]
theorem baseAutomaton_start (M : NFA α Q) : (baseAutomaton M).start = Set.univ := by rfl

@[simp]
theorem baseAutomaton_accept (M : NFA α Q) : (baseAutomaton M).accept = Set.univ := by rfl

@[simp]
theorem mem_baseAutomaton_step_iff (M : NFA α Q) (q q' : Q) (e : NFAMooreEdge M) :
    q' ∈ (baseAutomaton M).step q e ↔ e.1.1 = q ∧ e.1.2.2 = q' := by rfl

/-- The adjacency matrix of `baseAutomaton M` coincides with the adjacency matrix of `M`. -/
theorem baseAutomaton_adjMatrixNat_eq [Fintype α] (M : NFA α Q) [Fintype (NFAMooreEdge M)] :
    nfaAdjMatrixNat (baseAutomaton M) = nfaAdjMatrixNat M := by
  classical
  ext q q'
  rw [nfaAdjMatrixNat_apply, nfaAdjMatrixNat_apply]
  refine Nat.card_congr
    { toFun := fun ⟨⟨⟨s, a, t⟩, hmem⟩, hs, ht⟩ ↦ ⟨a, by
        simp only at hs ht
        exact hs ▸ ht ▸ hmem⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨⟨⟨q, a, q'⟩, ha⟩, rfl, rfl⟩
      left_inv := fun ⟨⟨⟨s, a, t⟩, hmem⟩, hs, ht⟩ ↦ by
        simp only at hs ht
        subst hs ht; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private def baseWordMap (M : NFA α Q) (w : List (NFAMooreEdge M)) : List α :=
  w.map fun e ↦ e.1.2.1

private def basePathToM {M : NFA α Q} :
    ∀ {s t : Q} {w : List (NFAMooreEdge M)},
      (baseAutomaton M).Path s t w → M.Path s t (baseWordMap M w)
  | s, _, [], NFA.Path.nil _ => NFA.Path.nil s
  | s, t, e :: w, NFA.Path.cons r _ _ _ _ hr p => by
    have hsr : r ∈ M.step s e.1.2.1 := by
      obtain ⟨h1, h2⟩ := (mem_baseAutomaton_step_iff M s r e).mp hr
      exact h1 ▸ h2 ▸ e.2
    exact NFA.Path.cons r s t e.1.2.1 (baseWordMap M w) hsr (basePathToM p)

private def mPathToBase {M : NFA α Q} :
    ∀ {s t : Q} {w : List α},
      M.Path s t w →
        {wb : List (NFAMooreEdge M) //
          wb.length = w.length ∧ baseWordMap M wb = w ∧ Nonempty ((baseAutomaton M).Path s t wb)}
  | s, _, [], NFA.Path.nil _ => ⟨[], rfl, rfl, ⟨NFA.Path.nil s⟩⟩
  | s, t, a :: _, NFA.Path.cons r _ _ _ _ hr p =>
    let res := mPathToBase p
    let e : NFAMooreEdge M := ⟨(s, a, r), hr⟩
    ⟨e :: res.1, congrArg Nat.succ res.2.1, congrArg (a :: ·) res.2.2.1,
      res.2.2.2.elim fun pb ↦ ⟨NFA.Path.cons r s t e res.1 ⟨rfl, rfl⟩ pb⟩⟩

private theorem basePath_endpoints_of_mem {M : NFA α Q} :
    ∀ {w : List (NFAMooreEdge M)} (hne : w ≠ []) {s t : Q},
      (baseAutomaton M).Path s t w →
      s = (w.head hne).1.1 ∧ t = (w.getLast hne).1.2.2
  | [], hne, _, _, _ => absurd rfl hne
  | [e], _, s, t, NFA.Path.cons _ _ _ _ _ hr p => by
    cases p
    obtain ⟨hs, ht⟩ := (mem_baseAutomaton_step_iff M s t e).mp hr
    exact ⟨hs.symm, ht.symm⟩
  | e :: e' :: u, _, s, t, NFA.Path.cons _ _ _ _ _ hr p => by
    obtain ⟨hs, _⟩ := (mem_baseAutomaton_step_iff M s _ e).mp hr
    exact ⟨hs.symm, (basePath_endpoints_of_mem (List.cons_ne_nil e' u) p).2⟩

private theorem basePath_eq_of_basePathToM_heq {M : NFA α Q} :
    ∀ {s₁ t₁ : Q} {u₁ : List (NFAMooreEdge M)} (q₁ : (baseAutomaton M).Path s₁ t₁ u₁)
      {s₂ t₂ : Q} {u₂ : List (NFAMooreEdge M)} (q₂ : (baseAutomaton M).Path s₂ t₂ u₂),
      s₁ = s₂ → t₁ = t₂ → baseWordMap M u₁ = baseWordMap M u₂ →
      basePathToM q₁ ≍ basePathToM q₂ → u₁ = u₂
  | s₁, _, [], NFA.Path.nil _, s₂, t₂, _, q₂, hs, ht, hwu, _ => by
    subst hs ht
    cases q₂ with
    | nil => rfl
    | cons _ _ _ _ _ _ _ => simp [baseWordMap] at hwu
  | s₁, t₁, e₁ :: u₁, NFA.Path.cons r₁ _ _ _ _ hr₁ q₁', s₂, t₂, _, q₂, hs, ht, hwu, hq => by
    subst hs ht
    cases q₂ with
    | nil => simp [baseWordMap] at hwu
    | cons r₂ _ _ e₂ u₂ hr₂ q₂' =>
      simp only [baseWordMap, List.map_cons, List.cons.injEq] at hwu
      obtain ⟨ha, hwu'⟩ := hwu
      have hcons : ∀ {a₁ a₂ : α} {v₁ v₂ : List α}
          {m₁ : r₁ ∈ M.step s₁ a₁} {m₂ : r₂ ∈ M.step s₁ a₂}
          {b₁ : M.Path r₁ t₁ v₁} {b₂ : M.Path r₂ t₁ v₂},
          a₁ = a₂ → v₁ = v₂ →
          NFA.Path.cons r₁ s₁ t₁ a₁ v₁ m₁ b₁ ≍ NFA.Path.cons r₂ s₁ t₁ a₂ v₂ m₂ b₂ →
          r₁ = r₂ ∧ b₁ ≍ b₂ := by
        intro a₁ a₂ v₁ v₂ m₁ m₂ b₁ b₂ ha' hv' h
        subst ha' hv'
        have he := eq_of_heq h
        rw [NFA.Path.cons.injEq] at he
        exact he
      obtain ⟨hr_eq, hq'⟩ := hcons ha hwu' hq
      obtain ⟨hs₁, ht₁⟩ := (mem_baseAutomaton_step_iff M s₁ r₁ e₁).mp hr₁
      obtain ⟨hs₂, ht₂⟩ := (mem_baseAutomaton_step_iff M s₁ r₂ e₂).mp hr₂
      have he_eq : e₁ = e₂ := by
        apply Subtype.ext
        rcases e₁ with ⟨⟨a₁, b₁, c₁⟩, _⟩
        rcases e₂ with ⟨⟨a₂, b₂, c₂⟩, _⟩
        dsimp only at hs₁ ht₁ hs₂ ht₂ ha
        exact Prod.ext (hs₁.trans hs₂.symm) (Prod.ext ha ((ht₁.trans hr_eq).trans ht₂.symm))
      rw [he_eq, basePath_eq_of_basePathToM_heq q₁' q₂' hr_eq rfl hwu' hq']

private theorem baseWordMap_path_eq_of_concat_eq {M : NFA α Q}
    {s₀ u v₀ t₀ : Q} {pref suf y₁ y₂ v : List α}
    (ppref : M.Path s₀ u pref) (psuf : M.Path v₀ t₀ suf)
    (hy : y₁ = y₂) (pm₁ : M.Path u v₀ y₁) (pm₂ : M.Path u v₀ y₂)
    (heq₁ : pref ++ y₁ ++ suf = v) (heq₂ : pref ++ y₂ ++ suf = v)
    (h : (heq₁ ▸ nfaPathAppend M (nfaPathAppend M ppref pm₁) psuf) =
      (heq₂ ▸ nfaPathAppend M (nfaPathAppend M ppref pm₂) psuf)) :
    pm₁ ≍ pm₂ := by
  subst hy
  have heq : nfaPathAppend M (nfaPathAppend M ppref pm₁) psuf =
      nfaPathAppend M (nfaPathAppend M ppref pm₂) psuf := by
    have hcast : ∀ {a b : List α} (h₁ : a = b) (h₂ : a = b)
        (x₁ x₂ : M.Path s₀ t₀ a), h₁ ▸ x₁ = h₂ ▸ x₂ → x₁ = x₂ := by
      intro a b h₁ h₂ x₁ x₂ hcast
      subst h₁
      exact hcast
    exact hcast heq₁ heq₂ _ _ h
  have h1 := congrArg (nfaPathSplit M (pref ++ y₁) suf) heq
  rw [nfaPathSplit_nfaPathAppend, nfaPathSplit_nfaPathAppend] at h1
  have hmid : nfaPathAppend M ppref pm₁ = nfaPathAppend M ppref pm₂ :=
    (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)).1
  have h2 := congrArg (nfaPathSplit M pref y₁) hmid
  rw [nfaPathSplit_nfaPathAppend, nfaPathSplit_nfaPathAppend] at h2
  have hpm : pm₁ = pm₂ := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)).2
  rw [hpm]

private lemma wordCount_le_baseAutomaton [Finite α] [Finite Q] (M : NFA α Q) (n : ℕ) :
    Language.wordCount M.accepts n ≤ Language.wordCount (baseAutomaton M).accepts n := by
  classical
  have hfin_b :
      {wb : List (NFAMooreEdge M) | wb ∈ (baseAutomaton M).accepts ∧ wb.length = n}.Finite := by
    have _ : Finite (NFAMooreEdge M) := Subtype.finite
    exact Language.finite_words_of_length (baseAutomaton M).accepts n
  let g : {w : List α | w ∈ M.accepts ∧ w.length = n} →
      {wb : List (NFAMooreEdge M) | wb ∈ (baseAutomaton M).accepts ∧ wb.length = n} :=
    fun ⟨w, hw, hlen⟩ ↦ by
      have hex : ∃ s ∈ M.start, ∃ t ∈ M.accept, Nonempty (M.Path s t w) :=
        (NFA.accepts_iff_exists_path).mp hw
      let s := Classical.choose hex
      let t := Classical.choose (Classical.choose_spec hex).2
      let p : M.Path s t w :=
        Classical.choice (Classical.choose_spec (Classical.choose_spec hex).2).2
      let res := mPathToBase p
      exact ⟨res.1, (NFA.accepts_iff_exists_path).mpr ⟨s, trivial, t, trivial, res.2.2.2⟩,
        res.2.1.trans hlen⟩
  have hginj : Function.Injective g := by
    rintro ⟨w₁, hw₁, hlen₁⟩ ⟨w₂, hw₂, hlen₂⟩ hg
    have h1 := congrArg (fun x ↦ baseWordMap M x.1) hg
    dsimp only [g] at h1
    let p₁ := Classical.choice
      (Classical.choose_spec (Classical.choose_spec ((NFA.accepts_iff_exists_path).mp hw₁)).2).2
    let p₂ := Classical.choice
      (Classical.choose_spec (Classical.choose_spec ((NFA.accepts_iff_exists_path).mp hw₂)).2).2
    change baseWordMap M (mPathToBase p₁).1 = baseWordMap M (mPathToBase p₂).1 at h1
    rw [(mPathToBase p₁).2.2.1, (mPathToBase p₂).2.2.1] at h1
    exact Subtype.ext h1
  have _ : Finite {wb : List (NFAMooreEdge M) | wb ∈ (baseAutomaton M).accepts ∧ wb.length = n} :=
    hfin_b.to_subtype
  simpa [Language.wordCount_def] using Nat.card_le_card_of_injective g hginj

private lemma lem_aux_construction [Finite α] [Finite Q] [Nonempty Q] (M : NFA α Q)
    (hess : NFAIsEssential M) :
    ∃ (C : ℕ) (Λ : List (NFAMooreEdge M) → List α),
      (∀ w ∈ (baseAutomaton M).accepts,
        Λ w ∈ M.accepts ∧ w.length ≤ (Λ w).length ∧ (Λ w).length ≤ w.length + C) ∧
      (∀ K : ℕ, (∀ v ∈ M.accepts, nfaAcceptsPaths M v ≤ K) →
        ∀ v ∈ M.accepts,
          Nat.card {w : List (NFAMooreEdge M) // w ∈ (baseAutomaton M).accepts ∧ Λ w = v} ≤
            K * (Nat.card Q * Nat.card Q)) := by
  classical
  have _ := Fintype.ofFinite α
  have _ := Fintype.ofFinite Q
  rw [nfaIsEssential_def] at hess
  choose s_of hs_of t_of ht_of w1_of w2_of hp1_of hp2_of using hess
  let c₁ : ℕ := Finset.univ.sup fun q : Q ↦ (w1_of q).length
  let c₂ : ℕ := Finset.univ.sup fun q : Q ↦ (w2_of q).length
  let C : ℕ := c₁ + c₂
  let q₀ : Q := Classical.arbitrary Q
  let endpts : List (NFAMooreEdge M) → Q × Q := fun w ↦
    if hne : w ≠ [] then ((w.head hne).1.1, (w.getLast hne).1.2.2) else (q₀, q₀)
  let Λ : List (NFAMooreEdge M) → List α := fun w ↦
    let uv := endpts w
    w1_of uv.1 ++ baseWordMap M w ++ w2_of uv.2
  have midBasePath : ∀ (w : List (NFAMooreEdge M)),
      w ∈ (baseAutomaton M).accepts → w ≠ [] →
      Nonempty ((baseAutomaton M).Path (endpts w).1 (endpts w).2 w) := by
    intro w hw hne
    obtain ⟨s, _, t, _, ⟨p⟩⟩ := (NFA.accepts_iff_exists_path).mp hw
    have hend := basePath_endpoints_of_mem hne p
    simp only [endpts, ne_eq, hne, not_false_eq_true, ↓reduceDIte]
    exact ⟨hend.1 ▸ hend.2 ▸ p⟩
  let midPath (w : List (NFAMooreEdge M)) (hw : w ∈ (baseAutomaton M).accepts) :
      M.Path (endpts w).1 (endpts w).2 (baseWordMap M w) :=
    if hne : w = [] then by
      subst hne
      simp only [endpts, ne_eq, not_true_eq_false, ↓reduceDIte, baseWordMap, List.map_nil]
      exact NFA.Path.nil q₀
    else
      basePathToM (Classical.choice (midBasePath w hw hne))
  have hΛ : ∀ w ∈ (baseAutomaton M).accepts,
      Λ w ∈ M.accepts ∧ w.length ≤ (Λ w).length ∧ (Λ w).length ≤ w.length + C := by
    intro w hw
    let p_full : M.Path (s_of (endpts w).1) (t_of (endpts w).2) (Λ w) :=
      nfaPathAppend M (nfaPathAppend M (Classical.choice (hp1_of _)) (midPath w hw))
        (Classical.choice (hp2_of _))
    refine ⟨(NFA.accepts_iff_exists_path).mpr
      ⟨s_of _, hs_of _, t_of _, ht_of _, ⟨p_full⟩⟩, ?_, ?_⟩
    · simp only [Λ, baseWordMap, List.length_append, List.length_map]; omega
    · have h1 : (w1_of (endpts w).1).length ≤ c₁ :=
        Finset.le_sup (f := fun q ↦ (w1_of q).length) (Finset.mem_univ _)
      have h2 : (w2_of (endpts w).2).length ≤ c₂ :=
        Finset.le_sup (f := fun q ↦ (w2_of q).length) (Finset.mem_univ _)
      simp only [Λ, baseWordMap, List.length_append, List.length_map, C]
      omega
  refine ⟨C, Λ, hΛ, fun K hK v hv ↦ ?_⟩
  let S_v := {w : List (NFAMooreEdge M) // w ∈ (baseAutomaton M).accepts ∧ Λ w = v}
  have hfin_S : Finite S_v := by
    let g : S_v → {w : List (NFAMooreEdge M) // w.length ≤ v.length} :=
      fun ⟨w, hw, heq⟩ ↦ ⟨w, by simpa [heq] using (hΛ w hw).2.1⟩
    have hginj : Function.Injective g := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
    have _ : Finite (NFAMooreEdge M) := Subtype.finite
    have hsub_fin : {w : List (NFAMooreEdge M) | w.length ≤ v.length}.Finite := by
      have hu : {w : List (NFAMooreEdge M) | w.length ≤ v.length} =
          ⋃ n ∈ Finset.range (v.length + 1), {w : List (NFAMooreEdge M) | w.length = n} := by
        ext w; simp
      rw [hu]
      refine (Finset.finite_toSet _).biUnion fun n _ ↦ ?_
      exact (Language.finite_words_of_length (⊤ : Language (NFAMooreEdge M)) n).subset
        fun _ hw ↦ ⟨trivial, hw⟩
    have _ : Finite {w : List (NFAMooreEdge M) // w.length ≤ v.length} := hsub_fin.to_subtype
    exact Finite.of_injective g hginj
  let AdmSet := {p : Σ s t : Q, M.Path s t v // p.1 ∈ M.start ∧ p.2.1 ∈ M.accept}
  let mapF : S_v → AdmSet × (Q × Q) := fun ⟨w, hw, heq⟩ ↦
    let uv := endpts w
    let p_full : M.Path (s_of uv.1) (t_of uv.2) v :=
      heq ▸ nfaPathAppend M (nfaPathAppend M (Classical.choice (hp1_of uv.1)) (midPath w hw))
        (Classical.choice (hp2_of uv.2))
    (⟨⟨s_of uv.1, t_of uv.2, p_full⟩, hs_of uv.1, ht_of uv.2⟩, uv)
  have hfinj : Function.Injective mapF := by
    rintro ⟨w₁, hw₁, heq₁⟩ ⟨w₂, hw₂, heq₂⟩ hmap
    have huv : endpts w₁ = endpts w₂ := congrArg Prod.snd hmap
    have hΛ_eq : Λ w₁ = Λ w₂ := heq₁.trans heq₂.symm
    have hbm : baseWordMap M w₁ = baseWordMap M w₂ := by
      dsimp only [Λ] at hΛ_eq
      rw [huv] at hΛ_eq
      exact List.append_cancel_left (List.append_cancel_right hΛ_eq)
    by_cases hne₁ : w₁ = []
    · subst hne₁
      have hlen₂ : w₂.length = 0 := by
        simpa [baseWordMap] using congrArg List.length hbm.symm
      rw [List.length_eq_zero_iff] at hlen₂
      subst hlen₂
      rfl
    · have hne₂ : w₂ ≠ [] := by
        intro h0
        subst h0
        have hlen₁ : w₁.length = 0 := by
          simpa [baseWordMap] using congrArg List.length hbm
        exact hne₁ (List.length_eq_zero_iff.mp hlen₁)
      have hadm : (mapF ⟨w₁, hw₁, heq₁⟩).1 = (mapF ⟨w₂, hw₂, heq₂⟩).1 := congrArg Prod.fst hmap
      have hp_heq :
          (mapF ⟨w₁, hw₁, heq₁⟩).1.1.2.2 ≍ (mapF ⟨w₂, hw₂, heq₂⟩).1.1.2.2 := by
        rw [hadm]
      have hmid_heq : midPath w₁ hw₁ ≍ midPath w₂ hw₂ := by
        let u := (endpts w₁).1
        let v_end := (endpts w₁).2
        have heq₁' : w1_of u ++ baseWordMap M w₁ ++ w2_of v_end = v := heq₁
        have heq₂' : w1_of u ++ baseWordMap M w₂ ++ w2_of v_end = v := by
          dsimp only [Λ] at heq₂; rw [← huv] at heq₂; exact heq₂
        have hp_eq :
            (heq₁' ▸ nfaPathAppend M
              (nfaPathAppend M (Classical.choice (hp1_of u)) (midPath w₁ hw₁))
              (Classical.choice (hp2_of v_end))) =
            (heq₂' ▸ nfaPathAppend M
              (nfaPathAppend M (Classical.choice (hp1_of u)) (huv ▸ midPath w₂ hw₂))
              (Classical.choice (hp2_of v_end))) := by
          have heq_aux :
              (heq₁' ▸ nfaPathAppend M
                (nfaPathAppend M (Classical.choice (hp1_of u)) (midPath w₁ hw₁))
                (Classical.choice (hp2_of v_end))) ≍
              (heq₂' ▸ nfaPathAppend M
                (nfaPathAppend M (Classical.choice (hp1_of u)) (huv ▸ midPath w₂ hw₂))
                (Classical.choice (hp2_of v_end))) := by
            have h2_heq :
                nfaPathAppend M
                  (nfaPathAppend M (Classical.choice (hp1_of (endpts w₂).1)) (midPath w₂ hw₂))
                  (Classical.choice (hp2_of (endpts w₂).2)) ≍
                nfaPathAppend M
                  (nfaPathAppend M (Classical.choice (hp1_of u)) (huv ▸ midPath w₂ hw₂))
                  (Classical.choice (hp2_of v_end)) := by
              have hc : ∀ {x y : Q × Q} (hx : x = y)
                  (pm : M.Path y.1 y.2 (baseWordMap M w₂)),
                  nfaPathAppend M (nfaPathAppend M (Classical.choice (hp1_of y.1)) pm)
                    (Classical.choice (hp2_of y.2)) ≍
                  nfaPathAppend M (nfaPathAppend M (Classical.choice (hp1_of x.1)) (hx ▸ pm))
                    (Classical.choice (hp2_of x.2)) := by
                intro x y hx pm; subst hx; rfl
              exact hc huv (midPath w₂ hw₂)
            have hcast_heq : ∀ {a b : Q} {y : List α} (hy : y = v) (p : M.Path a b y),
                (hy ▸ p) ≍ p := by intro _ _ _ hy _; subst hy; rfl
            exact (hp_heq.trans (hcast_heq heq₂ _)).trans
              (h2_heq.trans (hcast_heq heq₂' _).symm)
          exact eq_of_heq heq_aux
        let pm₂ : M.Path (endpts w₁).1 (endpts w₁).2 (baseWordMap M w₂) :=
          huv ▸ midPath w₂ hw₂
        have hm := baseWordMap_path_eq_of_concat_eq
          (Classical.choice (hp1_of u)) (Classical.choice (hp2_of v_end)) hbm
          (midPath w₁ hw₁) pm₂ heq₁' heq₂' hp_eq
        have hm2 : pm₂ ≍ midPath w₂ hw₂ := by
          have hc : ∀ {x y : Q × Q} (hx : x = y) (pm : M.Path y.1 y.2 (baseWordMap M w₂)),
              (hx ▸ pm) ≍ pm := by intro x y hx pm; subst hx; rfl
          exact hc huv (midPath w₂ hw₂)
        exact hm.trans hm2
      have h1 : midPath w₁ hw₁ = basePathToM (Classical.choice (midBasePath w₁ hw₁ hne₁)) :=
        dite_eq_right hne₁
      have h2 : midPath w₂ hw₂ = basePathToM (Classical.choice (midBasePath w₂ hw₂ hne₂)) :=
        dite_eq_right hne₂
      have hmid_heq' : basePathToM (Classical.choice (midBasePath w₁ hw₁ hne₁)) ≍
          basePathToM (Classical.choice (midBasePath w₂ hw₂ hne₂)) := by
        rw [← h1, ← h2]
        exact hmid_heq
      exact Subtype.ext (basePath_eq_of_basePathToM_heq
        (Classical.choice (midBasePath w₁ hw₁ hne₁))
        (Classical.choice (midBasePath w₂ hw₂ hne₂))
        (congrArg Prod.fst huv) (congrArg Prod.snd huv) hbm hmid_heq')
  have hAdm : AdmSet = nfaAdmissiblePath M v := (nfaAdmissiblePath_def M v).symm
  have _ : Finite AdmSet := by rw [hAdm]; exact finite_admissiblePath M v
  calc Nat.card S_v
      ≤ Nat.card (AdmSet × (Q × Q)) :=
        Nat.card_le_card_of_injective mapF hfinj
    _ = nfaAcceptsPaths M v * (Nat.card Q * Nat.card Q) := by
        rw [Nat.card_prod, Nat.card_prod, hAdm, nfaAcceptsPaths_def]
    _ ≤ K * (Nat.card Q * Nat.card Q) := Nat.mul_le_mul_right _ (hK v hv)

/-- **Lemma (`lem-51`)**: For an essential finite automaton `M` with fixed prefix/suffix connecting
paths `u_q, v_q` per state `q`, the map `Λ` sends each word in `(baseAutomaton M).accepts` to a
word in `M.accepts` of length in `[|w|, |w| + C]`. -/
theorem lem_51 [Finite α] [Finite Q] [Nonempty Q] (M : NFA α Q) (hess : NFAIsEssential M) :
    ∃ C : ℕ, ∃ Λ : List (NFAMooreEdge M) → List α,
      ∀ w ∈ (baseAutomaton M).accepts,
        Λ w ∈ M.accepts ∧ w.length ≤ (Λ w).length ∧ (Λ w).length ≤ w.length + C := by
  obtain ⟨C, Λ, hΛ, _⟩ := lem_aux_construction M hess
  exact ⟨C, Λ, hΛ⟩

/-- **Lemma (`lem-52`)**: If `M` is essential and has bounded ambiguity, the fibers of `Λ` on
`M.accepts` have cardinality at most `D > 0`. -/
theorem lem_52 [Finite α] [Finite Q] [Nonempty Q] (M : NFA α Q) (hess : NFAIsEssential M)
    (hamb : NFAHasBoundedAmbiguity M) :
    ∃ C D : ℕ, 0 < D ∧ ∃ Λ : List (NFAMooreEdge M) → List α,
      (∀ w ∈ (baseAutomaton M).accepts,
        Λ w ∈ M.accepts ∧ w.length ≤ (Λ w).length ∧ (Λ w).length ≤ w.length + C) ∧
      (∀ v ∈ M.accepts,
        Nat.card {w : List (NFAMooreEdge M) // w ∈ (baseAutomaton M).accepts ∧ Λ w = v} ≤ D) := by
  rw [nfaHasBoundedAmbiguity_def] at hamb
  obtain ⟨K, hKpos, hK⟩ := hamb
  obtain ⟨C, Λ, hΛ, hfib⟩ := lem_aux_construction M hess
  have _ : Fintype Q := Fintype.ofFinite Q
  have hQpos : 0 < Nat.card Q := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  exact ⟨C, K * (Nat.card Q * Nat.card Q), by positivity, Λ, hΛ, hfib K hK⟩

/-- **Lemma (`lem-final-5`)**: Under essentiality and bounded ambiguity, for every `n`,
`|B_n(L(M))| ≤ |B_n(L(breve(M)))| ≤ (C + 1) * D * |B_{n + c_n}(L(M))|` for some `c_n ≤ C`. -/
theorem lem_final_5 [Finite α] [Finite Q] [Nonempty Q] (M : NFA α Q) (hess : NFAIsEssential M)
    (hamb : NFAHasBoundedAmbiguity M) :
    ∃ C D : ℕ, 0 < D ∧ ∀ n : ℕ, ∃ c ≤ C,
      Language.wordCount M.accepts n ≤ Language.wordCount (baseAutomaton M).accepts n ∧
      Language.wordCount (baseAutomaton M).accepts n ≤
        (C + 1) * D * Language.wordCount M.accepts (n + c) := by
  classical
  obtain ⟨C, D, hDpos, Λ, hΛ, hfib⟩ := lem_52 M hess hamb
  refine ⟨C, D, hDpos, fun n ↦ ?_⟩
  have hle_left := wordCount_le_baseAutomaton M n
  let B_base := {w : List (NFAMooreEdge M) | w ∈ (baseAutomaton M).accepts ∧ w.length = n}
  have _ : Finite (NFAMooreEdge M) := Subtype.finite
  have hfin_base : B_base.Finite := Language.finite_words_of_length (baseAutomaton M).accepts n
  let B_fin : Finset (List (NFAMooreEdge M)) := hfin_base.toFinset
  let F_i (i : ℕ) : Finset (List α) := (Language.finite_words_of_length M.accepts (n + i)).toFinset
  let targets : Finset (List α) := (Finset.range (C + 1)).biUnion F_i
  have hcover : ∀ w ∈ B_fin, ∃ v ∈ targets, Λ w = v := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    obtain ⟨hwacc, hwlen⟩ := hw
    obtain ⟨hLacc, hge, hle⟩ := hΛ w hwacc
    refine ⟨Λ w, Finset.mem_biUnion.mpr ⟨(Λ w).length - n, ?_, ?_⟩, rfl⟩
    · rw [Finset.mem_range]; omega
    · rw [Set.Finite.mem_toFinset]; exact ⟨hLacc, by omega⟩
  have hsum_le : Nat.card B_base ≤
      ∑ i ∈ Finset.range (C + 1), Language.wordCount M.accepts (n + i) * D := by
    have _ : Finite B_base := hfin_base.to_subtype
    have _ := Fintype.ofFinite B_base
    have hB_sub : B_fin ⊆ targets.biUnion fun v ↦ B_fin.filter fun w ↦ Λ w = v := by
      intro w hw
      obtain ⟨v, hv, hvw⟩ := hcover w hw
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hw, hvw⟩⟩
    have hcard_base : Nat.card B_base ≤ ∑ v ∈ targets, D := by
      have hcard_eq : Nat.card B_base = B_fin.card := by
        rw [Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset hfin_base]
      rw [hcard_eq]
      refine (Finset.card_le_card hB_sub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hv_acc : v ∈ M.accepts := by
        obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
        exact ((Set.Finite.mem_toFinset _).mp hvi).1
      let S_v := {w : List (NFAMooreEdge M) // w ∈ (baseAutomaton M).accepts ∧ Λ w = v}
      have hfin_Sv : Finite S_v := by
        let g : S_v → {w : List (NFAMooreEdge M) // w.length ≤ v.length} :=
          fun ⟨w, hw, heq⟩ ↦ ⟨w, by simpa [heq] using (hΛ w hw).2.1⟩
        have hsub : {w : List (NFAMooreEdge M) | w.length ≤ v.length}.Finite := by
          have hu : {w : List (NFAMooreEdge M) | w.length ≤ v.length} =
              ⋃ m ∈ Finset.range (v.length + 1), {w : List (NFAMooreEdge M) | w.length = m} := by
            ext w; simp
          rw [hu]
          exact (Finset.finite_toSet _).biUnion fun m _ ↦
            (Language.finite_words_of_length (⊤ : Language (NFAMooreEdge M)) m).subset
              fun _ hw ↦ ⟨trivial, hw⟩
        have _ := hsub.to_subtype
        exact Finite.of_injective g fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
      let inj : {w : List (NFAMooreEdge M) // w ∈ B_fin.filter fun w ↦ Λ w = v} → S_v :=
        fun ⟨w, hw⟩ ↦ by
          have hw' := Finset.mem_filter.mp hw
          exact ⟨w, ((Set.Finite.mem_toFinset hfin_base).mp hw'.1).1, hw'.2⟩
      have hinj : Function.Injective inj := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
      have hcard_f : (B_fin.filter fun w ↦ Λ w = v).card ≤ Nat.card S_v := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective inj hinj
      exact hcard_f.trans (hfib v hv_acc)
    refine hcard_base.trans ?_
    calc ∑ _ ∈ targets, D
        = targets.card * D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (∑ i ∈ Finset.range (C + 1), (F_i i).card) * D :=
        Nat.mul_le_mul_right D Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range (C + 1), Language.wordCount M.accepts (n + i) * D := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfin_i := Language.finite_words_of_length M.accepts (n + i)
        have _ := hfin_i.to_subtype
        have _ := Fintype.ofFinite {w | w ∈ M.accepts ∧ w.length = n + i}
        rw [Language.wordCount_def, Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset hfin_i]
  obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image (Finset.range (C + 1))
    (fun i ↦ Language.wordCount M.accepts (n + i)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ C)⟩
  refine ⟨c, Nat.lt_succ_iff.mp (Finset.mem_range.mp hc_mem), hle_left, ?_⟩
  refine hsum_le.trans ?_
  calc ∑ i ∈ Finset.range (C + 1), Language.wordCount M.accepts (n + i) * D
      ≤ ∑ _ ∈ Finset.range (C + 1), Language.wordCount M.accepts (n + c) * D :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right D (hc_max i hi)
    _ = (C + 1) * D * Language.wordCount M.accepts (n + c) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

private lemma wordCount_log_div_nonneg {β : Type*} (L : Language β) (n : ℕ) :
    0 ≤ Real.log (Language.wordCount L n : ℝ) / (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hw0 : Language.wordCount L n = 0
    · simp [hw0]
    · have h1 : (1 : ℝ) ≤ Language.wordCount L n := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hw0)
      exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)

private lemma wordCount_log_div_bdd {β : Type*} [Finite β] (L : Language β) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (Language.wordCount L n : ℝ) / (n : ℝ)) := by
  have _ := Fintype.ofFinite β
  refine ⟨Real.log (max (Fintype.card β : ℝ) 1), Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  simp only [Set.mem_ofPred_eq]
  have hwc : Language.wordCount L n ≤ Fintype.card β ^ n := Language.wordCount_le_card_pow L n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  by_cases hw0 : Language.wordCount L n = 0
  · simp only [hw0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Real.log_nonneg (le_max_right _ _)) hn_pos.le
  · have hw_pos : (0 : ℝ) < Language.wordCount L n :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
    have h1 : (Language.wordCount L n : ℝ) ≤ (max (Fintype.card β : ℝ) 1) ^ n := by
      calc (Language.wordCount L n : ℝ)
          ≤ (Fintype.card β : ℝ) ^ n := by exact_mod_cast hwc
        _ ≤ (max (Fintype.card β : ℝ) 1) ^ n := by gcongr; exact le_max_left _ _
    calc Real.log (Language.wordCount L n : ℝ)
        ≤ Real.log ((max (Fintype.card β : ℝ) 1) ^ n) := Real.log_le_log hw_pos h1
      _ = Real.log (max (Fintype.card β : ℝ) 1) * n := by rw [Real.log_pow]; ring

/-- **Proposition (`prop-aux`)**: If `M` is a finite essential NFA with bounded ambiguity, then
`langEntropy M.accepts = langEntropy (baseAutomaton M).accepts`. -/
theorem prop_aux [Finite α] [Finite Q] (M : NFA α Q) (hess : NFAIsEssential M)
    (hamb : NFAHasBoundedAmbiguity M) :
    langEntropy M.accepts = langEntropy (baseAutomaton M).accepts := by
  by_cases hQ : Nonempty Q
  · obtain ⟨C, D, hDpos, hbounds⟩ := lem_final_5 M hess hamb
    classical
    have _ := Fintype.ofFinite α
    have _ : Finite (NFAMooreEdge M) := Subtype.finite
    have _ := Fintype.ofFinite (NFAMooreEdge M)
    let f (n : ℕ) : ℝ := Real.log (Language.wordCount M.accepts n : ℝ) / (n : ℝ)
    let g (n : ℕ) : ℝ := Real.log (Language.wordCount (baseAutomaton M).accepts n : ℝ) / (n : ℝ)
    have hf_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := wordCount_log_div_bdd M.accepts
    have hg_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g :=
      wordCount_log_div_bdd (baseAutomaton M).accepts
    have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := wordCount_log_div_nonneg M.accepts
    have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := wordCount_log_div_nonneg (baseAutomaton M).accepts
    have hf_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
      Filter.isCoboundedUnder_le_of_le Filter.atTop hf_nonneg
    have hg_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g :=
      Filter.isCoboundedUnder_le_of_le Filter.atTop hg_nonneg
    have hle_fg : Filter.limsup f Filter.atTop ≤ Filter.limsup g Filter.atTop := by
      refine Filter.limsup_le_limsup ?_ hf_cobdd hg_bdd
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      obtain ⟨_, _, h1, _⟩ := hbounds n
      by_cases hw0 : Language.wordCount M.accepts n = 0
      · simp only [f, hw0, Nat.cast_zero, Real.log_zero, zero_div]
        exact hg_nonneg n
      · have hw_pos : (0 : ℝ) < Language.wordCount M.accepts n :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
        exact div_le_div_of_nonneg_right (Real.log_le_log hw_pos (by exact_mod_cast h1))
          (Nat.cast_nonneg n)
    have hge_gf : Filter.limsup g Filter.atTop ≤ Filter.limsup f Filter.atTop := by
      refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
      have hf_nonneg_lim : 0 ≤ Filter.limsup f Filter.atTop :=
        Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall hf_nonneg) hf_bdd
      let y' : ℝ := (Filter.limsup f Filter.atTop + y) / 2
      have hy'_lt : y' < y := by dsimp only [y']; linarith
      have hy'_pos : 0 < y' := by dsimp only [y']; linarith
      have hfy' : Filter.limsup f Filter.atTop < y' := by dsimp only [y']; linarith
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Filter.eventually_lt_of_limsup_lt hfy' hf_bdd)
      let K_real : ℝ := ((C + 1 : ℕ) * D : ℝ)
      have hK_pos : 0 < K_real := by dsimp only [K_real]; positivity
      have htend_rhs : Filter.Tendsto
          (fun n : ℕ ↦ Real.log K_real / (n : ℝ) + (1 + (C : ℝ) / (n : ℝ)) * y')
          Filter.atTop (nhds y') := by
        have h1 : Filter.Tendsto
            (fun n : ℕ ↦ Real.log K_real / (n : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h2 : Filter.Tendsto
            (fun n : ℕ ↦ 1 + (C : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa using h1.add (h2.mul_const y')
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (htend_rhs.eventually (eventually_lt_nhds hy'_lt))
      refine Filter.limsup_le_of_le hg_cobdd
        (Filter.eventually_atTop.mpr ⟨max N (max N₂ 1), fun n hn ↦ ?_⟩)
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hnN₂ : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      obtain ⟨c, hc, _, h2⟩ := hbounds n
      by_cases hwb : Language.wordCount (baseAutomaton M).accepts n = 0
      · have hg0 : g n = 0 := by simp [g, hwb]
        rw [hg0]
        exact (hy'_pos.trans hy'_lt).le
      · have hwb_pos : (0 : ℝ) < Language.wordCount (baseAutomaton M).accepts n :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwb)
        have hwc_pos_nat : 0 < Language.wordCount M.accepts (n + c) := by
          have hpos_prod : 0 < (C + 1) * D * Language.wordCount M.accepts (n + c) :=
            lt_of_lt_of_le (Nat.pos_of_ne_zero hwb) h2
          exact Nat.pos_of_mul_pos_left hpos_prod
        have hwc_pos : (0 : ℝ) < Language.wordCount M.accepts (n + c) :=
          Nat.cast_pos.mpr hwc_pos_nat
        have hlog_le : Real.log (Language.wordCount (baseAutomaton M).accepts n : ℝ) ≤
            Real.log K_real + Real.log (Language.wordCount M.accepts (n + c) : ℝ) := by
          have hle_real : (Language.wordCount (baseAutomaton M).accepts n : ℝ) ≤
              K_real * (Language.wordCount M.accepts (n + c) : ℝ) := by
            dsimp only [K_real]
            exact_mod_cast h2
          calc Real.log (Language.wordCount (baseAutomaton M).accepts n : ℝ)
              ≤ Real.log (K_real * (Language.wordCount M.accepts (n + c) : ℝ)) :=
                Real.log_le_log hwb_pos hle_real
            _ = Real.log K_real + Real.log (Language.wordCount M.accepts (n + c) : ℝ) :=
                Real.log_mul hK_pos.ne' hwc_pos.ne'
        have hf_nc : f (n + c) < y' := hN (n + c) (by omega)
        have hlog_nc : Real.log (Language.wordCount M.accepts (n + c) : ℝ) =
            (n + c : ℝ) * f (n + c) := by
          have hnc_pos : (0 : ℝ) < (n + c : ℕ) := Nat.cast_pos.mpr (by omega)
          simp only [f, Nat.cast_add]
          field_simp [hnc_pos.ne']
        have hnc_le : (n + c : ℝ) * f (n + c) ≤ (n + C : ℝ) * y' := by
          have hc_real : (c : ℝ) ≤ C := Nat.cast_le.mpr hc
          calc (n + c : ℝ) * f (n + c)
              ≤ (n + C : ℝ) * f (n + c) :=
                mul_le_mul_of_nonneg_right (by linarith) (hf_nonneg (n + c))
            _ ≤ (n + C : ℝ) * y' :=
                mul_le_mul_of_nonneg_left hf_nc.le (by positivity)
        have hg_bound : g n ≤ Real.log K_real / (n : ℝ) + (1 + (C : ℝ) / (n : ℝ)) * y' := by
          calc g n = Real.log (Language.wordCount (baseAutomaton M).accepts n : ℝ) / (n : ℝ) := rfl
            _ ≤ (Real.log K_real + Real.log (Language.wordCount M.accepts (n + c) : ℝ)) / (n : ℝ) :=
                div_le_div_of_nonneg_right hlog_le hn_pos.le
            _ = Real.log K_real / (n : ℝ) + ((n + c : ℝ) * f (n + c)) / (n : ℝ) := by
                rw [hlog_nc, add_div]
            _ ≤ Real.log K_real / (n : ℝ) + ((n + C : ℝ) * y') / (n : ℝ) := by
                gcongr
            _ = Real.log K_real / (n : ℝ) + (1 + (C : ℝ) / (n : ℝ)) * y' := by
                congr 1
                field_simp [hn_pos.ne']
        exact (hg_bound.trans_lt (hN₂ n hnN₂)).le
    exact le_antisymm hle_fg hge_gf
  · rw [not_nonempty_iff] at hQ
    have hM0 : ∀ n, Language.wordCount M.accepts n = 0 := fun n ↦ by
      rw [Language.wordCount_def]
      have _ : IsEmpty {w : List α | w ∈ M.accepts ∧ w.length = n} := by
        refine ⟨fun ⟨w, hw, _⟩ ↦ ?_⟩
        obtain ⟨s, _, _, _, _⟩ := (NFA.accepts_iff_exists_path).mp hw
        exact IsEmpty.false s
      exact Nat.card_of_isEmpty
    have hB0 : ∀ n, Language.wordCount (baseAutomaton M).accepts n = 0 := fun n ↦ by
      rw [Language.wordCount_def]
      have _ : IsEmpty {w : List (NFAMooreEdge M) |
          w ∈ (baseAutomaton M).accepts ∧ w.length = n} := by
        refine ⟨fun ⟨w, hw, _⟩ ↦ ?_⟩
        obtain ⟨s, _, _, _, _⟩ := (NFA.accepts_iff_exists_path).mp hw
        exact IsEmpty.false s
      exact Nat.card_of_isEmpty
    simp [langEntropy_def, hM0, hB0]

private theorem wordCount_baseAutomaton_eq_sum_adjMatrixNat_pow
    [Fintype α] [Fintype Q] [DecidableEq Q] (M : NFA α Q) {n : ℕ} (hn : 1 ≤ n) :
    Language.wordCount (baseAutomaton M).accepts n =
      ∑ q : Q, ∑ q' : Q, ((nfaAdjMatrixNat M) ^ n) q q' := by
  classical
  have _ : Finite (NFAMooreEdge M) := Subtype.finite
  have _ := Fintype.ofFinite (NFAMooreEdge M)
  let e : {w : List (NFAMooreEdge M) | w ∈ (baseAutomaton M).accepts ∧ w.length = n} ≃
      Σ (q : Q) (q' : Q) (w : {w : List (NFAMooreEdge M) // w.length = n}),
        (baseAutomaton M).Path q q' w.1 :=
    { toFun := fun ⟨w, hw, hlen⟩ ↦ by
        have hex := (NFA.accepts_iff_exists_path).mp hw
        exact ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex).2,
          ⟨w, hlen⟩, Classical.choice (Classical.choose_spec (Classical.choose_spec hex).2).2⟩
      invFun := fun ⟨q, q', ⟨w, hlen⟩, p⟩ ↦
        ⟨w, (NFA.accepts_iff_exists_path).mpr ⟨q, trivial, q', trivial, ⟨p⟩⟩, hlen⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨q, q', ⟨w, hlen⟩, p⟩ ↦ by
        have hne : w ≠ [] := List.ne_nil_of_length_pos (hlen ▸ hn)
        have hex := (NFA.accepts_iff_exists_path).mp
          ((NFA.accepts_iff_exists_path).mpr ⟨q, trivial, q', trivial, ⟨p⟩⟩)
        let s := Classical.choose hex
        let t := Classical.choose (Classical.choose_spec hex).2
        let p₀ : (baseAutomaton M).Path s t w :=
          Classical.choice (Classical.choose_spec (Classical.choose_spec hex).2).2
        have hend := basePath_endpoints_of_mem hne p
        have hend₀ := basePath_endpoints_of_mem hne p₀
        have hs : s = q := hend₀.1.trans hend.1.symm
        have ht : t = q' := hend₀.2.trans hend.2.symm
        have hdet : ∀ r a, ((baseAutomaton M).step r a).Subsingleton := fun r a x₁ h₁ x₂ h₂ ↦ by
          rw [mem_baseAutomaton_step_iff] at h₁ h₂
          exact h₁.2.symm.trans h₂.2
        have hsub : ∀ {s' t' : Q} (hs' : s' = q) (ht' : t' = q')
            (p' : (baseAutomaton M).Path s' t' w),
            (⟨s', t', ⟨w, hlen⟩, p'⟩ :
              Σ (q : Q) (q' : Q) (w : {w : List (NFAMooreEdge M) // w.length = n}),
                (baseAutomaton M).Path q q' w.1) =
              ⟨q, q', ⟨w, hlen⟩, p⟩ := by
          intro s' t' hs' ht' p'
          subst hs' ht'
          have hpp := nfaPath_subsingleton_of_isDeterministic hdet s' t' t' w p' p
          have hpeq : p' = p := eq_of_heq (Sigma.mk.inj_iff.mp hpp).2
          rw [hpeq]
        exact hsub hs ht p₀ }
  have _ : ∀ (q q' : Q) (w : {w : List (NFAMooreEdge M) // w.length = n}),
      Finite ((baseAutomaton M).Path q q' w.1) :=
    fun q q' w ↦ nfaPath_finite (baseAutomaton M) w.1 q q'
  have _ : Finite {w : List (NFAMooreEdge M) // w.length = n} :=
    (Language.finite_words_of_length (⊤ : Language (NFAMooreEdge M)) n).to_subtype.of_injective
      (fun ⟨w, hw⟩ ↦ ⟨w, trivial, hw⟩) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  rw [Language.wordCount_def, Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [← nfaAdjMatrixNat_pow_apply (baseAutomaton M) n q q', baseAutomaton_adjMatrixNat_eq M]

/-- **Perron–Frobenius entropy formula for the base automaton (§5.5)**: for a finite NFA `M`
with `0 < (nfaAdjMatrixReal M).perronRoot`, the entropy of `(baseAutomaton M).accepts` equals
`Real.log (nfaAdjMatrixReal M).perronRoot`. -/
theorem langEntropy_baseAutomaton_eq_log_perronRoot [Fintype α] [Fintype Q]
    (M : NFA α Q) (hρ : 0 < (nfaAdjMatrixReal M).perronRoot) :
    langEntropy (baseAutomaton M).accepts = Real.log (nfaAdjMatrixReal M).perronRoot := by
  classical
  let A : Matrix Q Q ℝ := nfaAdjMatrixReal M
  have hA_nn : ∀ q q', 0 ≤ A q q' := nfaAdjMatrixReal_nonneg M
  have htend_raw := Matrix.tendsto_inv_mul_log_dotProduct_pow_mulVec_one hA_nn hρ
    (fun _ ↦ zero_lt_one)
  rw [Matrix.perronRoot_eq_max_selfComm_inessentialReach hA_nn] at htend_raw
  have htend_shift : Filter.Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log ((1 : Q → ℝ) ⬝ᵥ (A ^ n *ᵥ 1)))
      Filter.atTop (nhds (Real.log A.perronRoot)) :=
    htend_raw.comp (Filter.tendsto_add_atTop_nat 1)
  have hratio : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hn_ne]
  have htend_pow : Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((1 : Q → ℝ) ⬝ᵥ (A ^ n *ᵥ 1)) / (n : ℝ))
      Filter.atTop (nhds (Real.log A.perronRoot)) := by
    have hmul := hratio.mul htend_shift
    rw [one_mul] at hmul
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    field_simp [hn1_ne]
  have heq : ∀ n ≥ 1,
      Real.log (Language.wordCount (baseAutomaton M).accepts n : ℝ) / (n : ℝ) =
        Real.log ((1 : Q → ℝ) ⬝ᵥ (A ^ n *ᵥ 1)) / (n : ℝ) := by
    intro n hn
    have hwc : (Language.wordCount (baseAutomaton M).accepts n : ℝ) =
        (1 : Q → ℝ) ⬝ᵥ (A ^ n *ᵥ 1) := by
      rw [wordCount_baseAutomaton_eq_sum_adjMatrixNat_pow M hn, Nat.cast_sum]
      simp_rw [Nat.cast_sum, ← nfaAdjMatrixReal_pow_apply M n]
      simp [A, dotProduct, Matrix.mulVec]
    rw [hwc]
  have htend' : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Language.wordCount (baseAutomaton M).accepts n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.log A.perronRoot)) :=
    htend_pow.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (heq n hn).symm⟩)
  exact htend'.limsup_eq

/-- **Perron–Frobenius entropy formula for an ergodic base automaton (§5.5)**: for a finite
ergodic NFA `M` with nontrivial state space `Q`, the entropy of `(baseAutomaton M).accepts`
equals `Real.log (nfaAdjMatrixReal M).perronRoot`. -/
theorem langEntropy_baseAutomaton_eq_log_perronRoot_of_isErgodic
    [Fintype α] [Fintype Q] [Nontrivial Q] (M : NFA α Q) (herg : NFAIsErgodic M) :
    langEntropy (baseAutomaton M).accepts = Real.log (nfaAdjMatrixReal M).perronRoot :=
  langEntropy_baseAutomaton_eq_log_perronRoot M
    (Matrix.perronRoot_pos_of_isIrreducible ((isErgodic_iff_isIrreducible_adjMatrixReal M).mp herg))

end EntropyTheory

end Papers.arxiv_2106_11552
