module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albert T. Schmitz, Nicolas P. D. Sawaya,
Sonika Johri, and A.Y. Matsuura, "Graph Optimization Perspective for Low-Depth Trotter-Suzuki
Decomposition", arXiv:2103.08602 (v2), https://arxiv.org/abs/2103.08602.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08602.PoprSynthesis
public import Papers.arxiv_2103_08602.UltraGreedy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Retracing Trotter Cycles and Exact Four-Qubit Circuit Synthesis

This module completes the formalization of `arXiv:2103.08602v2` by establishing:
1. **Section 5.1 (`\label{sec:retrace}`, line 463 & Footnote 7)** — completing a Trotter cycle via
   retracing:
   - Gate-list retracing `retraceGates`, exact frame-return identity `applyGateList_retraceGates`,
     cycle completion `isTrotterCycle_retraceGates` from any `IsTrotterPath` without a separate
     origin-return search, and shopper-tour cost `2 * gates.length`;
   - Reverse-pass PoPR synthesis schedule `retraceRawSchedule`, synthesizing the symmetric
     second-order Suzuki-Trotter product `terms ++ terms.reverse` (`poprUnitary_retrace` and
     `exists_signs_retrace_circuit_eq_secondOrderTrotter`);
   - Commuting angle-doubling law `poprUnitary_retrace_eq_double_of_commute` and concrete
     non-cancellation theorem `poprUnitary_retrace_singleton_ne_one` (Footnote 7: retracing
     without negating rotation angles does not undo the forward Trotter step, whereas negating the
     angle yields the identity `poprUnitary_neg_angle_eq_one`).
2. **Section 5 & Section 5.1 (`\label{sec:greedy}`, `\label{sec:retrace}`, lines 453–463)** —
   bridging `ultraGreedyRun` to $\mathrm{PFG}_N$ walks, Trotter paths, and PoPR circuits:
   - Concrete $\mathrm{PFG}_N$ decompositions `controlConjugateGates`, `targetConjugateGates`,
     `tqeMoveToPfgGates`, and `axisToPfgGates`, plus full trace compilation
     `greedyActionToPfgGates`, `greedyActionsToPfgGates`, and `ultraGreedyPfgPath`;
   - Unconditional Trotter-path, retraced Trotter-cycle, and Traveling Shopper tour theorems
     (`isTrotterPath_ultraGreedyPfgPath`, `isTrotterCycle_retrace_ultraGreedyPfgPath`,
     `isValidShopperTour_retrace_ultraGreedyPfgPath`);
   - Weighted-Hamiltonian schedule compilation `ultraGreedyRawSchedule` with permutation coverage
     `forwardSynthesizedTerms_ultraGreedyRawSchedule_perm` and closed-cycle second-order PoPR
     and commuting exponential synthesis (`exists_signs_ultraGreedy_retrace_circuit`,
     `exists_signs_ultraGreedy_retrace_exp_of_commute`).
3. **Section 2 & Figure 1 (`\label{sec:ex}`, `circeg.tex`, Eqs. 1–2, lines 120–139)** — the
   complete 4-qubit commuting Hamiltonian and 8-CNOT / depth-8 $\mathrm{PFG}_4$ synthesis circuit:
   - Five $Z$-type Pauli operators `exZ01`, `exZ12`, `exZ23`, `exZ03`, `exZall`, linear dependence
     `exZall_eq_exZ01_add_exZ23`, mutual commutation, and permutation invariance
     `poprUnitary_perm_of_commute`;
   - All five Figure 1 Pauli frames (`originFrame 4`, `exFrame1`, `exFrame2`, `exFrame3`, and return
     to `originFrame 4`), exact Trotter-cycle verification `isTrotterCycle_exAllGates`, exact
     `8`-CNOT gate count, exact parallel ASAP circuit depth `8` (`circuitDepth_exSchedule`), and
     exact Banach-algebra operator-exponential synthesis
     `poprCircuitCLM_ex_eq_exp_pauliHamiltonianCLM` on `QubitSpace 4`;
   - Exact frame expansions and relative supports in `exFrame1` (`not_mem_pauliZ_two_exFrame1`,
     `exZ12_eq_sum_exFrame1`, `relSupport_exZ12_exFrame1`, `exZ03_eq_sum_exFrame1`,
     `relSupport_exZ03_exFrame1`, `exZall_eq_sum_exFrame1`, `relSupport_exZall_exFrame1`).

## Main declarations

- `Papers.«arxiv-2103.08602».retraceGates`,
  `Papers.«arxiv-2103.08602».isTrotterCycle_retraceGates`,
  `Papers.«arxiv-2103.08602».retraceRawSchedule`,
  `Papers.«arxiv-2103.08602».poprUnitary_retrace`,
  `Papers.«arxiv-2103.08602».exists_signs_retrace_circuit_eq_secondOrderTrotter`,
  `Papers.«arxiv-2103.08602».poprUnitary_retrace_eq_double_of_commute`,
  `Papers.«arxiv-2103.08602».poprUnitary_retrace_singleton_ne_one`
- `Papers.«arxiv-2103.08602».controlConjugateGates`,
  `Papers.«arxiv-2103.08602».targetConjugateGates`,
  `Papers.«arxiv-2103.08602».tqeMoveToPfgGates`,
  `Papers.«arxiv-2103.08602».axisToPfgGates`,
  `Papers.«arxiv-2103.08602».greedyActionToPfgGates`,
  `Papers.«arxiv-2103.08602».greedyActionsToPfgGates`,
  `Papers.«arxiv-2103.08602».ultraGreedyPfgPath`,
  `Papers.«arxiv-2103.08602».isTrotterPath_ultraGreedyPfgPath`,
  `Papers.«arxiv-2103.08602».isTrotterCycle_retrace_ultraGreedyPfgPath`,
  `Papers.«arxiv-2103.08602».isValidShopperTour_retrace_ultraGreedyPfgPath`,
  `Papers.«arxiv-2103.08602».ultraGreedyRawSchedule`,
  `Papers.«arxiv-2103.08602».forwardSynthesizedTerms_ultraGreedyRawSchedule_perm`,
  `Papers.«arxiv-2103.08602».exists_signs_ultraGreedy_retrace_circuit`,
  `Papers.«arxiv-2103.08602».exists_signs_ultraGreedy_retrace_exp_of_commute`
- `Papers.«arxiv-2103.08602».poprUnitary_perm_of_commute`,
  `Papers.«arxiv-2103.08602».exHamiltonianTerms`, `Papers.«arxiv-2103.08602».exCircuitSteps`,
  `Papers.«arxiv-2103.08602».exClosingGates`, `Papers.«arxiv-2103.08602».isTrotterCycle_exAllGates`,
  `Papers.«arxiv-2103.08602».circuitDepth_exSchedule`,
  `Papers.«arxiv-2103.08602».poprCircuitCLM_ex_eq_exp_pauliHamiltonianCLM`
- `Papers.«arxiv-2103.08602».exists_nondegenerate_isTrotterCycle`,
  `Papers.«arxiv-2103.08602».exists_nondegenerate_realizesSignedFrame`,
  `Papers.«arxiv-2103.08602».exists_nondegenerate_tspToShopperInstance`

## Source correspondence

- `circsynth_paper.tex` & `circeg.tex` (`arXiv:2103.08602v2`):
  - Section 2, Eqs. (1)–(2), lines 120–139, and Figure 1 (`circeg.tex`): `exZ01`, `exZ12`,
    `exZ23`, `exZ03`, `exZall`, `exZall_eq_exZ01_add_exZ23`, `exFrame1`, `exFrame2`, `exFrame3`,
    `exCircuitSteps`, `exClosingGates`, `isTrotterCycle_exAllGates`, `circuitDepth_exSchedule`,
    `poprCircuitCLM_ex_eq_exp_pauliHamiltonianCLM`
  - Section 5 (`\label{sec:greedy}`, lines 453–460): `controlConjugateGates`,
    `targetConjugateGates`, `tqeMoveToPfgGates`, `axisToPfgGates`, `greedyActionToPfgGates`,
    `greedyActionsToPfgGates`, `ultraGreedyPfgPath`, `isTrotterPath_ultraGreedyPfgPath`,
    `ultraGreedyRawSchedule`, `forwardSynthesizedTerms_ultraGreedyRawSchedule_perm`
  - Section 5.1 (`\label{sec:retrace}`), line 463 & Footnote 7: `retraceGates`,
    `applyGateList_retraceGates`, `isTrotterCycle_retraceGates`, `retraceRawSchedule`,
    `poprUnitary_retrace`, `exists_signs_retrace_circuit_eq_secondOrderTrotter`,
    `poprUnitary_retrace_eq_double_of_commute`, `poprUnitary_retrace_singleton_ne_one`,
    `isTrotterCycle_retrace_ultraGreedyPfgPath`, `isValidShopperTour_retrace_ultraGreedyPfgPath`,
    `exists_signs_ultraGreedy_retrace_circuit`, `exists_signs_ultraGreedy_retrace_exp_of_commute`

## Source notes

- Section 2, line 137 of `circsynth_paper.tex` (`arXiv:2103.08602v2`): after the first parallel
  step of Figure 1, the stabilizer frame is `exFrame1` with stabilizers
  $(Z_0, Z_0 Z_1, Z_2 Z_3, Z_3)$. The inline prose writes
  $Z_1 Z_2 = Z_0 \times Z_0 Z_1 \times Z_2$ and $Z_0 Z_3 = Z_0 \times Z_2 \times Z_2 Z_3$ using the
  un-updated operator $Z_2$, which is not a member of `exFrame1` (`not_mem_pauliZ_two_exFrame1`).
  In `exFrame1`, the unique stabilizer expansions are
  $Z_1 Z_2 = Z_0 \cdot (Z_0 Z_1) \cdot (Z_2 Z_3) \cdot Z_3$ of support $4$ (`exZ12_eq_sum_exFrame1`,
  `relSupport_exZ12_exFrame1`) and $Z_0 Z_3 = Z_0 \cdot Z_3$ of support $2$
  (`exZ03_eq_sum_exFrame1`, `relSupport_exZ03_exFrame1`, matching the subsequent sentence that one
  CX gate suffices to compute $Z_0 Z_3$). See `Papers/arxiv-2103.08602/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_08602

open QuantumInformation

/-! ### 1. Completing a Trotter Cycle via Retracing and Second-Order Suzuki-Trotter Synthesis -/

/-- Gate-list retracing `gates ++ gates.reverse`, traversing a forward $\mathrm{PFG}_N$ path
followed by the same elementary Clifford gates in reverse order. -/
@[expose] def retraceGates {N : ℕ} (gates : List (PfgGate N)) : List (PfgGate N) :=
  gates ++ gates.reverse

@[simp] theorem length_retraceGates {N : ℕ} (gates : List (PfgGate N)) :
    (retraceGates gates).length = 2 * gates.length := by
  simp [retraceGates, two_mul]

/-- Retracing any gate list returns every Pauli frame `B` to itself. -/
@[simp] theorem applyGateList_retraceGates {N : ℕ} (gates : List (PfgGate N)) (B : PauliFrame N) :
    applyGateList (retraceGates gates) B = B := by
  simp [retraceGates]

private lemma mem_gateListVisitedFrames_append_left {N : ℕ} (gs₁ gs₂ : List (PfgGate N))
    (B B' : PauliFrame N) (h : B' ∈ gateListVisitedFrames gs₁ B) :
    B' ∈ gateListVisitedFrames (gs₁ ++ gs₂) B := by
  induction gs₁ generalizing B with
  | nil =>
    simp only [gateListVisitedFrames_nil, List.mem_singleton] at h
    subst h
    cases gs₂ <;> simp
  | cons g rest ih =>
    simp only [List.cons_append, gateListVisitedFrames_cons, List.mem_cons] at h ⊢
    rcases h with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (ih (g.apply B) hrest)

/-- Retracing any Trotter path `gates` from `B₀` automatically completes a Trotter cycle returning
to `B₀` without a separate origin-return search. -/
theorem isTrotterCycle_retraceGates {N : ℕ} {targets : List (PauliSpace N)}
    {B₀ : PauliFrame N} {gates : List (PfgGate N)}
    (hpath : IsTrotterPath targets B₀ gates) :
    IsTrotterCycle targets B₀ (retraceGates gates) := by
  rw [isTrotterCycle_iff]
  rw [isTrotterPath_iff] at hpath ⊢
  refine ⟨applyGateList_retraceGates gates B₀, fun p hp ↦ ?_⟩
  rcases hpath p hp with ⟨B, hB, hpB⟩
  exact ⟨B, mem_gateListVisitedFrames_append_left gates gates.reverse B₀ B hB, hpB⟩

/-- Every Trotter path `gates` from `originFrame N` induces via `retraceGates` a valid Traveling
Shopper tour on `pfgShopperInstance targets` of exact travel cost `2 * gates.length`. -/
theorem isValidShopperTour_retraceGates {N : ℕ} {targets : List (PauliSpace N)}
    {gates : List (PfgGate N)} (hpath : IsTrotterPath targets (originFrame N) gates) :
    IsValidShopperTour (pfgShopperInstance targets)
        (gateListVisitedFrames (retraceGates gates) (originFrame N)) ∧
      shopperTourCost (pfgShopperInstance targets)
        (gateListVisitedFrames (retraceGates gates) (originFrame N)) = 2 * gates.length := by
  rcases isValidShopperTour_pfgShopperInstance_of_isTrotterCycle
    (isTrotterCycle_retraceGates hpath) with ⟨hvalid, hcost⟩
  exact ⟨hvalid, by rw [hcost, length_retraceGates]⟩

/-- Symmetric second-order Suzuki-Trotter PoPR factorization: executing `terms` followed by
`terms.reverse` multiplies the forward PoPR unitary `poprUnitary terms` on the left by the reverse
sweep `poprUnitary terms.reverse`. -/
theorem poprUnitary_retrace {N : ℕ} (terms : List (PauliSpace N × ℝ)) :
    poprUnitary (terms ++ terms.reverse) = poprUnitary terms.reverse * poprUnitary terms :=
  poprUnitary_append terms terms.reverse

/-- Target `(PauliSpace N × ℝ)` rotation sequence synthesized along a raw forward PoPR schedule
`rawSteps` starting from frame `B`. -/
@[expose] def forwardSynthesizedTerms {N : ℕ} :
    PauliFrame N → List (List (PfgGate N) × Fin N × ℝ) → List (PauliSpace N × ℝ)
  | _, [] => []
  | B, (gs, j, θ) :: rs =>
    let B₁ := applyGateList gs B
    (B₁.s j, θ) :: forwardSynthesizedTerms B₁ rs

private lemma synthesizedPoprTerms_eq_forwardSynthesizedTerms {N : ℕ} :
    ∀ (steps : List (PoprCircuitStep N)) (rawSteps : List (List (PfgGate N) × Fin N × ℝ))
      (B : PauliFrame N),
      steps.map (fun s ↦ (s.gates, s.wire, s.angle)) = rawSteps →
      synthesizedPoprTerms B steps = forwardSynthesizedTerms B rawSteps
  | [], [], _, _ => rfl
  | s :: ss, (gs, j, θ) :: rs, B, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl, rfl⟩, hrest⟩
    simp [forwardSynthesizedTerms,
      synthesizedPoprTerms_eq_forwardSynthesizedTerms ss rs _ hrest]

private lemma forwardSynthesizedTerms_append {N : ℕ}
    (r₁ r₂ : List (List (PfgGate N) × Fin N × ℝ)) (B : PauliFrame N) :
    forwardSynthesizedTerms B (r₁ ++ r₂) =
      forwardSynthesizedTerms B r₁ ++
        forwardSynthesizedTerms (applyGateList (r₁.map Prod.fst).flatten B) r₂ := by
  induction r₁ generalizing B with
  | nil => simp [forwardSynthesizedTerms]
  | cons a rs ih =>
    rcases a with ⟨gs, j, θ⟩
    simp [forwardSynthesizedTerms, ih (applyGateList gs B)]

/-- Reverse-pass PoPR schedule and final closing gate list obtained by retracing a forward PoPR
schedule `rawSteps`. -/
@[expose] def retraceRawSchedule {N : ℕ} :
    List (List (PfgGate N) × Fin N × ℝ) →
      List (List (PfgGate N) × Fin N × ℝ) × List (PfgGate N)
  | [] => ([], [])
  | (gs, j, θ) :: rest =>
    let r := retraceRawSchedule rest
    (r.1 ++ [(r.2, j, θ)], gs.reverse)

/-- Total Clifford gate list of `retraceRawSchedule rawSteps` equals the reverse of the forward
Clifford gate list `(rawSteps.map Prod.fst).flatten`. -/
theorem retraceRawSchedule_gates_eq_reverse {N : ℕ}
    (rawSteps : List (List (PfgGate N) × Fin N × ℝ)) :
    ((retraceRawSchedule rawSteps).1.map Prod.fst).flatten ++ (retraceRawSchedule rawSteps).2 =
      (rawSteps.map Prod.fst).flatten.reverse := by
  induction rawSteps with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨gs, j, θ⟩
    simp only [retraceRawSchedule, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, ih,
      List.reverse_append]

private lemma forwardSynthesizedTerms_retraceRawSchedule {N : ℕ}
    (rawSteps : List (List (PfgGate N) × Fin N × ℝ)) (B : PauliFrame N) :
    forwardSynthesizedTerms (applyGateList (rawSteps.map Prod.fst).flatten B)
        (retraceRawSchedule rawSteps).1 =
      (forwardSynthesizedTerms B rawSteps).reverse := by
  induction rawSteps generalizing B with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨gs, j, θ⟩
    let B₁ := applyGateList gs B
    have hflat : applyGateList (((gs, j, θ) :: rest).map Prod.fst).flatten B =
        applyGateList (rest.map Prod.fst).flatten B₁ := by
      simp [B₁]
    rw [hflat]
    dsimp only [retraceRawSchedule]
    rw [forwardSynthesizedTerms_append, ih B₁]
    have hland : applyGateList ((retraceRawSchedule rest).2)
        (applyGateList ((retraceRawSchedule rest).1.map Prod.fst).flatten
          (applyGateList (rest.map Prod.fst).flatten B₁)) = B₁ := by
      rw [← applyGateList_append, retraceRawSchedule_gates_eq_reverse,
        applyGateList_reverse_applyGateList]
    simp [forwardSynthesizedTerms, hland, B₁]

/-- Closed-cycle second-order Suzuki-Trotter circuit synthesis via retracing: for any forward PoPR
schedule `rawSteps` starting at `originFrame N` (without requiring `rawSteps` itself to return to
`originFrame N`), appending `retraceRawSchedule rawSteps` closes the frame walk via `retraceGates`
and synthesizes the symmetric second-order PoPR product `terms ++ terms.reverse` up to a unique
residual Pauli operator and unit phase. -/
theorem exists_signs_retrace_circuit_eq_secondOrderTrotter {N : ℕ}
    (rawSteps : List (List (PfgGate N) × Fin N × ℝ)) :
    let rev := retraceRawSchedule rawSteps
    let terms := forwardSynthesizedTerms (originFrame N) rawSteps
    ∃ (steps : List (PoprCircuitStep N)) (pRes : PauliSpace N) (ω : ℂ),
      steps.map (fun s ↦ (s.gates, s.wire, s.angle)) = rawSteps ++ rev.1 ∧
      poprStepsGates steps ++ rev.2 = retraceGates (rawSteps.map Prod.fst).flatten ∧
      ‖ω‖ = 1 ∧
      poprUnitary (terms ++ terms.reverse) =
        (starRingEnd ℂ ω) • (pauliHermitianCLM pRes * poprCircuitCLM steps rev.2) := by
  intro rev terms
  have hgates :
      (((rawSteps ++ rev.1).map Prod.fst).flatten ++ rev.2) =
        retraceGates (rawSteps.map Prod.fst).flatten := by
    simp only [List.map_append, List.flatten_append, List.append_assoc, rev,
      retraceRawSchedule_gates_eq_reverse, retraceGates]
  have hcycle :
      applyGateList (((rawSteps ++ rev.1).map Prod.fst).flatten ++ rev.2) (originFrame N) =
        originFrame N := by
    rw [hgates, applyGateList_retraceGates]
  rcases exists_signs_poprUnitary_eq_residualPauli_mul_circuit (rawSteps ++ rev.1) rev.2 hcycle with
    ⟨steps, pRes, ω, hmap, hω, _, heq⟩
  have hstepsGates : poprStepsGates steps = ((rawSteps ++ rev.1).map Prod.fst).flatten := by
    rw [← hmap]
    suffices ∀ st : List (PoprCircuitStep N),
        poprStepsGates st = ((st.map fun s ↦ (s.gates, s.wire, s.angle)).map Prod.fst).flatten from
      this steps
    intro st
    induction st with
    | nil => rfl
    | cons s rs ih =>
      rw [poprStepsGates_cons, List.map_cons, List.map_cons, List.flatten_cons, ih]
  have hsynth : synthesizedPoprTerms (originFrame N) steps = terms ++ terms.reverse := by
    rw [synthesizedPoprTerms_eq_forwardSynthesizedTerms steps _ _ hmap,
      forwardSynthesizedTerms_append, forwardSynthesizedTerms_retraceRawSchedule]
  refine ⟨steps, pRes, ω, hmap, ?_, hω, ?_⟩
  · rw [hstepsGates, hgates]
  · rwa [hsynth] at heq

/-! ### 2. Commuting Permutation Invariance, Angle Doubling, and Non-Cancellation of Retracing -/

private lemma commute_pauliRotationCLM_poprUnitary {N : ℕ} (p : PauliSpace N) (θ : ℝ)
    (terms : List (PauliSpace N × ℝ))
    (hcomm : ∀ t ∈ terms, symplecticForm p t.1 = 0) :
    Commute (pauliRotationCLM p θ) (poprUnitary terms) := by
  induction terms with
  | nil => simp [Commute, SemiconjBy]
  | cons a rest ih =>
    rcases a with ⟨q, φ⟩
    rw [poprUnitary_cons]
    exact (ih fun t ht ↦ hcomm t (List.mem_cons_of_mem _ ht)).mul_right
      (commute_pauliRotationCLM_of_symplecticForm_eq_zero
        (hcomm (q, φ) List.mem_cons_self) θ φ)

/-- Reordering mutually commuting Pauli rotation terms preserves `poprUnitary`. -/
theorem poprUnitary_perm_of_commute {N : ℕ} {l₁ l₂ : List (PauliSpace N × ℝ)}
    (hperm : l₁.Perm l₂)
    (hcomm : ∀ t₁ ∈ l₁, ∀ t₂ ∈ l₁, symplecticForm t₁.1 t₂.1 = 0) :
    poprUnitary l₁ = poprUnitary l₂ := by
  induction hperm with
  | nil => rfl
  | @cons x l₁' l₂' _ ih =>
    rcases x with ⟨p, θ⟩
    rw [poprUnitary_cons, poprUnitary_cons,
      ih fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
  | @swap x y l =>
    rcases x with ⟨px, θx⟩
    rcases y with ⟨py, θy⟩
    have hxy : symplecticForm px py = 0 :=
      hcomm (px, θx) (List.mem_cons_of_mem _ List.mem_cons_self) (py, θy) List.mem_cons_self
    have hc : pauliRotationCLM px θx * pauliRotationCLM py θy =
        pauliRotationCLM py θy * pauliRotationCLM px θx :=
      commute_pauliRotationCLM_of_symplecticForm_eq_zero hxy θx θy
    simp only [poprUnitary_cons, mul_assoc, hc]
  | @trans a b c h₁ _ ih₁ ih₂ =>
    exact (ih₁ hcomm).trans
      (ih₂ fun u hu v hv ↦ hcomm u (h₁.mem_iff.mpr hu) v (h₁.mem_iff.mpr hv))

/-- On mutually commuting Pauli terms, retracing `terms ++ terms.reverse` doubles every rotation
angle rather than cancelling the forward Trotter step. -/
theorem poprUnitary_retrace_eq_double_of_commute {N : ℕ}
    (terms : List (PauliSpace N × ℝ))
    (hcomm : ∀ t₁ ∈ terms, ∀ t₂ ∈ terms, symplecticForm t₁.1 t₂.1 = 0) :
    poprUnitary (terms ++ terms.reverse) =
      poprUnitary (terms.map fun t ↦ (t.1, 2 * t.2)) := by
  induction terms with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨p, θ⟩
    have hcomm_rest : ∀ t₁ ∈ rest, ∀ t₂ ∈ rest, symplecticForm t₁.1 t₂.1 = 0 :=
      fun t₁ h1 t₂ h2 ↦ hcomm t₁ (List.mem_cons_of_mem _ h1) t₂ (List.mem_cons_of_mem _ h2)
    have hcomm_p : ∀ t ∈ rest ++ rest.reverse, symplecticForm p t.1 = 0 := by
      intro t ht
      rcases List.mem_append.mp ht with h1 | h2
      · exact hcomm (p, θ) List.mem_cons_self t (List.mem_cons_of_mem _ h1)
      · exact hcomm (p, θ) List.mem_cons_self t (List.mem_cons_of_mem _ (List.mem_reverse.mp h2))
    have hc : pauliRotationCLM p θ * poprUnitary (rest ++ rest.reverse) =
        poprUnitary (rest ++ rest.reverse) * pauliRotationCLM p θ :=
      commute_pauliRotationCLM_poprUnitary p θ (rest ++ rest.reverse) hcomm_p
    have hdouble : pauliRotationCLM p θ * pauliRotationCLM p θ = pauliRotationCLM p (2 * θ) := by
      rw [← pauliRotationCLM_add, two_mul]
    calc
      poprUnitary ((p, θ) :: rest ++ ((p, θ) :: rest).reverse)
        = (pauliRotationCLM p θ * poprUnitary (rest ++ rest.reverse)) * pauliRotationCLM p θ := by
          simp [mul_assoc]
      _ = poprUnitary (rest ++ rest.reverse) * (pauliRotationCLM p θ * pauliRotationCLM p θ) := by
          rw [hc, mul_assoc]
      _ = poprUnitary (((p, θ) :: rest).map fun t ↦ (t.1, 2 * t.2)) := by
          rw [ih hcomm_rest, hdouble, List.map_cons, poprUnitary_cons]

/-- Concrete non-cancellation witness: retracing a single $\pi / 2$ Pauli-$Z$ rotation without
reversing the angle sign produces `-i Z₀ ≠ 1`, confirming that retracing does not undo the
preceding Trotter step. -/
theorem poprUnitary_retrace_singleton_ne_one :
    let terms : List (PauliSpace 1 × ℝ) := [(pauliZ 0, Real.pi / 2)]
    poprUnitary (terms ++ terms.reverse) ≠ 1 := by
  intro terms h
  have hdouble : poprUnitary (terms ++ terms.reverse) = pauliRotationCLM (pauliZ 0) Real.pi := by
    rw [poprUnitary_retrace_eq_double_of_commute terms (by simp [terms])]
    simp [terms]
    ring_nf
  rw [hdouble] at h
  have happ := DFunLike.congr_fun h (ket (fun _ : Fin 1 ↦ false))
  rw [pauliRotationCLM_eq_cos_sub_sin] at happ
  have hZ : pauliHermitianCLM (pauliZ (0 : Fin 1)) (ket (fun _ : Fin 1 ↦ false)) =
      ket (fun _ : Fin 1 ↦ false) := by
    refine PiLp.ext fun x ↦ ?_
    simp only [pauliHermitianCLM_apply, pauliHermitianOp_pauliZ, pauliZOp_apply, ket_apply]
    by_cases hx : x = (fun _ ↦ false)
    · subst hx; simp [bitSpin_false]
    · simp [hx]
  have hone : (1 : QubitSpace 1 →L[ℂ] QubitSpace 1) (ket (fun _ : Fin 1 ↦ false)) =
      ket (fun _ : Fin 1 ↦ false) := rfl
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    zero_smul, zero_sub, mul_one, smul_apply, hone, hZ, ← neg_smul] at happ
  have hscalar : (-Complex.I : ℂ) = 1 :=
    smul_left_injective ℂ (ket_ne_zero (fun _ : Fin 1 ↦ false)) (by simpa using happ)
  have hre := congrArg Complex.re hscalar
  norm_num at hre

/-- By contrast, reversing the rotation angle sign cancels the forward rotation to `1`. -/
theorem poprUnitary_neg_angle_eq_one {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    poprUnitary [(p, θ), (p, -θ)] = 1 := by
  simp [pauliRotationCLM_neg_mul_self]

/-! ### 3. Section 2 & Figure 1: Exact Four-Qubit Synthesis, Depth 8, and Frame Expansions -/

/-- Four-qubit Pauli operator $Z_0 Z_1 \in \mathcal{P}_4$. -/
def exZ01 : PauliSpace 4 := pauliZ 0 + pauliZ 1

/-- Four-qubit Pauli operator $Z_1 Z_2 \in \mathcal{P}_4$. -/
def exZ12 : PauliSpace 4 := pauliZ 1 + pauliZ 2

/-- Four-qubit Pauli operator $Z_2 Z_3 \in \mathcal{P}_4$. -/
def exZ23 : PauliSpace 4 := pauliZ 2 + pauliZ 3

/-- Four-qubit Pauli operator $Z_0 Z_3 \in \mathcal{P}_4$. -/
def exZ03 : PauliSpace 4 := pauliZ 0 + pauliZ 3

/-- Four-qubit Pauli operator $Z_0 Z_1 Z_2 Z_3 \in \mathcal{P}_4$. -/
def exZall : PauliSpace 4 := pauliZ 0 + pauliZ 1 + pauliZ 2 + pauliZ 3

/-- List of the five target Pauli operators of the four-qubit example Hamiltonian. -/
@[expose] def exTargets : List (PauliSpace 4) :=
  [exZ01, exZ12, exZ23, exZ03, exZall]

/-- Linear dependence identity $Z_0 Z_1 Z_2 Z_3 = (Z_0 Z_1) + (Z_2 Z_3)$ in `PauliSpace 4`,
allowing the four-qubit synthesis circuit to synthesize `exZall` without uncomputing `exZ01` and
`exZ23`. -/
theorem exZall_eq_exZ01_add_exZ23 : exZall = exZ01 + exZ23 := by
  simp only [exZall, exZ01, exZ23, add_assoc]

/-- Complementary linear dependence identity $Z_0 Z_1 Z_2 Z_3 = (Z_1 Z_2) + (Z_0 Z_3)$ in
`PauliSpace 4`. -/
theorem exZall_eq_exZ12_add_exZ03 : exZall = exZ12 + exZ03 := by
  ext k <;> fin_cases k <;> decide

/-- All five operators in `exTargets` mutually commute (`symplecticForm p q = 0`). -/
theorem symplecticForm_eq_zero_of_mem_exTargets {p q : PauliSpace 4}
    (hp : p ∈ exTargets) (hq : q ∈ exTargets) :
    symplecticForm p q = 0 := by
  have hp2 : p.2 = 0 := by
    simp only [exTargets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [exZ01, exZ12, exZ23, exZ03, exZall]
  have hq2 : q.2 = 0 := by
    simp only [exTargets, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [exZ01, exZ12, exZ23, exZ03, exZall]
  simp [symplecticForm_def, hp2, hq2]

/-- Four-qubit example Hamiltonian term list
$H = \theta_{01} Z_0 Z_1 + \theta_{12} Z_1 Z_2 + \theta_{23} Z_2 Z_3 + \theta_{03} Z_0 Z_3 +
\theta_{\mathrm{all}} Z_0 Z_1 Z_2 Z_3$. -/
@[expose] def exHamiltonianTerms (θ01 θ12 θ23 θ03 θall : ℝ) : List (PauliSpace 4 × ℝ) :=
  [(exZ01, θ01), (exZ12, θ12), (exZ23, θ23), (exZ03, θ03), (exZall, θall)]

/-- Five PoPR circuit steps of the four-qubit commuting synthesis circuit, applying 5 CNOT gates
and 5 single-qubit $Z$-rotations with angles $2 T \theta_\alpha$. -/
@[expose] def exCircuitSteps (T θ01 θ12 θ23 θ03 θall : ℝ) : List (PoprCircuitStep 4) :=
  [ ⟨[.cx 0 1 (by decide)], 1, 0, 2 * T * θ01⟩,
    ⟨[.cx 3 2 (by decide)], 2, 0, 2 * T * θ23⟩,
    ⟨[.cx 1 2 (by decide)], 2, 0, 2 * T * θall⟩,
    ⟨[.cx 3 0 (by decide)], 0, 0, 2 * T * θ03⟩,
    ⟨[.cx 0 2 (by decide)], 2, 0, 2 * T * θ12⟩ ]

/-- Three closing CNOT gates returning the four-qubit synthesis walk to `originFrame 4`. -/
@[expose] def exClosingGates : List (PfgGate 4) :=
  [.cx 3 0 (by decide), .cx 0 1 (by decide), .cx 1 2 (by decide)]

/-- Complete 8-CNOT gate sequence of the four-qubit commuting synthesis circuit. -/
@[expose] def exAllGates : List (PfgGate 4) :=
  [.cx 0 1 (by decide), .cx 3 2 (by decide), .cx 1 2 (by decide), .cx 3 0 (by decide),
   .cx 0 2 (by decide), .cx 3 0 (by decide), .cx 0 1 (by decide), .cx 1 2 (by decide)]

/-- `exAllGates` uses exactly `8` CNOT gates. -/
@[simp] theorem length_exAllGates : exAllGates.length = 8 := rfl

lemma poprStepsGates_exCircuitSteps (T θ01 θ12 θ23 θ03 θall : ℝ) :
    poprStepsGates (exCircuitSteps T θ01 θ12 θ23 θ03 θall) ++ exClosingGates = exAllGates := rfl

/-- Pauli frame after the first parallel CNOT layer (`cx 0 1`, `cx 3 2`) of `exAllGates`. -/
def exFrame1 : PauliFrame 4 :=
  applyGateList [.cx 0 1 (by decide), .cx 3 2 (by decide)] (originFrame 4)

/-- Pauli frame after the second CNOT layer (`cx 1 2`, `cx 3 0`) of `exAllGates`. -/
def exFrame2 : PauliFrame 4 :=
  applyGateList [.cx 1 2 (by decide), .cx 3 0 (by decide)] exFrame1

/-- Pauli frame after the fifth CNOT (`cx 0 2`) of `exAllGates`, prior to `exClosingGates`. -/
def exFrame3 : PauliFrame 4 :=
  applyGateList [.cx 0 2 (by decide)] exFrame2

/-- Stabilizer tuple `(Z₀, Z₀ + Z₁, Z₂ + Z₃, Z₃)` of `exFrame1`. -/
theorem exFrame1_s :
    exFrame1.s 0 = pauliZ 0 ∧
    exFrame1.s 1 = exZ01 ∧
    exFrame1.s 2 = exZ23 ∧
    exFrame1.s 3 = pauliZ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    fin_cases k <;> decide

/-- Stabilizer tuple `(Z₀ + Z₃, Z₀ + Z₁, Z₀ + Z₁ + Z₂ + Z₃, Z₃)` of `exFrame2`. -/
theorem exFrame2_s :
    exFrame2.s 0 = exZ03 ∧
    exFrame2.s 1 = exZ01 ∧
    exFrame2.s 2 = exZall ∧
    exFrame2.s 3 = pauliZ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    fin_cases k <;> decide

/-- Stabilizer tuple `(Z₀ + Z₃, Z₀ + Z₁, Z₁ + Z₂, Z₃)` of `exFrame3`. -/
theorem exFrame3_s :
    exFrame3.s 0 = exZ03 ∧
    exFrame3.s 1 = exZ01 ∧
    exFrame3.s 2 = exZ12 ∧
    exFrame3.s 3 = pauliZ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    fin_cases k <;> decide

/-- The 8-CNOT walk `exAllGates` returns both the stabilizers and destabilizers of `originFrame 4`
to `originFrame 4`. -/
@[simp] theorem applyGateList_exAllGates :
    applyGateList exAllGates (originFrame 4) = originFrame 4 := by
  refine PauliFrame.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;>
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
      fin_cases k <;> decide
  · fin_cases i <;>
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
      fin_cases k <;> decide

/-- `exAllGates` is a valid Trotter cycle for `exTargets` starting and ending at `originFrame 4`. -/
theorem isTrotterCycle_exAllGates :
    IsTrotterCycle exTargets (originFrame 4) exAllGates := by
  rw [isTrotterCycle_iff, isTrotterPath_iff]
  refine ⟨applyGateList_exAllGates, fun p hp ↦ ?_⟩
  have hmem1 : exFrame1 ∈ gateListVisitedFrames exAllGates (originFrame 4) := by
    simp [exAllGates, exFrame1]
  have hmem2 : exFrame2 ∈ gateListVisitedFrames exAllGates (originFrame 4) := by
    simp [exAllGates, exFrame1, exFrame2]
  have hmem3 : exFrame3 ∈ gateListVisitedFrames exAllGates (originFrame 4) := by
    simp [exAllGates, exFrame1, exFrame2, exFrame3]
  simp only [exTargets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨exFrame1, hmem1, (PauliFrame.mem_iff _ _).mpr (Or.inl ⟨1, exFrame1_s.2.1⟩)⟩
  · exact ⟨exFrame3, hmem3, (PauliFrame.mem_iff _ _).mpr (Or.inl ⟨2, exFrame3_s.2.2.1⟩)⟩
  · exact ⟨exFrame1, hmem1, (PauliFrame.mem_iff _ _).mpr (Or.inl ⟨2, exFrame1_s.2.2.1⟩)⟩
  · exact ⟨exFrame2, hmem2, (PauliFrame.mem_iff _ _).mpr (Or.inl ⟨0, exFrame2_s.1⟩)⟩
  · exact ⟨exFrame2, hmem2, (PauliFrame.mem_iff _ _).mpr (Or.inl ⟨2, exFrame2_s.2.2.1⟩)⟩

/-- Exact synthesized `(PauliSpace 4 × ℝ)` rotation sequence along `exCircuitSteps`. -/
theorem synthesizedPoprTerms_exCircuitSteps (T θ01 θ12 θ23 θ03 θall : ℝ) :
    synthesizedPoprTerms (originFrame 4) (exCircuitSteps T θ01 θ12 θ23 θ03 θall) =
      [(exZ01, 2 * T * θ01), (exZ23, 2 * T * θ23), (exZall, 2 * T * θall),
       (exZ03, 2 * T * θ03), (exZ12, 2 * T * θ12)] := by
  have hs1 : (cxGate 0 1 (by decide) (originFrame 4)).s 1 = exZ01 := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;> fin_cases k <;> decide
  have hs2 : exFrame1.s 2 = exZ23 := exFrame1_s.2.2.1
  have hs3 : (cxGate 1 2 (by decide) exFrame1).s 2 = exZall := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;> fin_cases k <;> decide
  have hs4 : exFrame2.s 0 = exZ03 := exFrame2_s.1
  have hs5 : exFrame3.s 2 = exZ12 := exFrame3_s.2.2.1
  simp only [exCircuitSteps, synthesizedPoprTerms_cons, synthesizedPoprTerms_nil,
    applyGateList_cons, applyGateList_nil]
  change ((cxGate 0 1 (by decide) (originFrame 4)).s 1, 2 * T * θ01) ::
    (exFrame1.s 2, 2 * T * θ23) ::
    ((cxGate 1 2 (by decide) exFrame1).s 2, 2 * T * θall) ::
    (exFrame2.s 0, 2 * T * θ03) ::
    (exFrame3.s 2, 2 * T * θ12) :: [] = _
  rw [hs1, hs2, hs3, hs4, hs5]

/-- Exact Hilbert-space unitary synthesis theorem for the four-qubit five-term commuting
Hamiltonian circuit: for all real couplings
$\theta_{01}, \theta_{12}, \theta_{23}, \theta_{03}, \theta_{\mathrm{all}}$ and evolution time
$T \in \mathbb{R}$, the 8-CNOT + 5-$R_Z$ circuit operator
`poprCircuitCLM (exCircuitSteps T θ01 θ12 θ23 θ03 θall) exClosingGates` on `QubitSpace 4` equals
the exact Banach-algebra time-evolution unitary $\exp(-i T H)$. -/
theorem poprCircuitCLM_ex_eq_exp_pauliHamiltonianCLM (T θ01 θ12 θ23 θ03 θall : ℝ) :
    poprCircuitCLM (exCircuitSteps T θ01 θ12 θ23 θ03 θall) exClosingGates =
      NormedSpace.exp ((-Complex.I * (T : ℂ)) •
        pauliHamiltonianCLM (exHamiltonianTerms θ01 θ12 θ23 θ03 θall)) := by
  rw [poprUnitary_eq_poprCircuitCLM_of_cnot_cycle
    (exCircuitSteps T θ01 θ12 θ23 θ03 θall) exClosingGates
    (by simp [exCircuitSteps])
    (by
      intro s hs g hg
      simp only [exCircuitSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_singleton] at hg <;>
        exact ⟨_, _, _, hg⟩)
    (by
      intro g hg
      simp only [exClosingGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩)
    (by rw [poprStepsGates_exCircuitSteps, applyGateList_exAllGates])]
  rw [synthesizedPoprTerms_exCircuitSteps]
  have hcomm_ham : ∀ t₁ ∈ exHamiltonianTerms θ01 θ12 θ23 θ03 θall,
      ∀ t₂ ∈ exHamiltonianTerms θ01 θ12 θ23 θ03 θall, symplecticForm t₁.1 t₂.1 = 0 := by
    intro t₁ ht₁ t₂ ht₂
    have hm₁ : t₁.1 ∈ exTargets := by
      simp only [exHamiltonianTerms, List.mem_cons, List.not_mem_nil, or_false] at ht₁
      rcases ht₁ with rfl | rfl | rfl | rfl | rfl <;> simp [exTargets]
    have hm₂ : t₂.1 ∈ exTargets := by
      simp only [exHamiltonianTerms, List.mem_cons, List.not_mem_nil, or_false] at ht₂
      rcases ht₂ with rfl | rfl | rfl | rfl | rfl <;> simp [exTargets]
    exact symplecticForm_eq_zero_of_mem_exTargets hm₁ hm₂
  rw [exp_pauliHamiltonianCLM_eq_poprUnitary _ T hcomm_ham]
  symm
  refine poprUnitary_perm_of_commute ?_ ?_
  · dsimp only [exHamiltonianTerms, List.map]
    refine List.Perm.cons _ ?_
    have hp1 :
        [(exZ12, 2 * T * θ12), (exZ23, 2 * T * θ23), (exZ03, 2 * T * θ03),
         (exZall, 2 * T * θall)].Perm
        [(exZ23, 2 * T * θ23), (exZ12, 2 * T * θ12), (exZ03, 2 * T * θ03),
         (exZall, 2 * T * θall)] := List.Perm.swap _ _ _
    refine hp1.trans (List.Perm.cons _ ?_)
    have hp2 :
        [(exZ12, 2 * T * θ12), (exZ03, 2 * T * θ03), (exZall, 2 * T * θall)].Perm
        [(exZ03, 2 * T * θ03), (exZ12, 2 * T * θ12), (exZall, 2 * T * θall)] :=
      List.Perm.swap _ _ _
    have hp3 :
        [(exZ03, 2 * T * θ03), (exZ12, 2 * T * θ12), (exZall, 2 * T * θall)].Perm
        [(exZ03, 2 * T * θ03), (exZall, 2 * T * θall), (exZ12, 2 * T * θ12)] :=
      List.Perm.cons _ (List.Perm.swap _ _ _)
    have hp4 :
        [(exZ03, 2 * T * θ03), (exZall, 2 * T * θall), (exZ12, 2 * T * θ12)].Perm
        [(exZall, 2 * T * θall), (exZ03, 2 * T * θ03), (exZ12, 2 * T * θ12)] :=
      List.Perm.swap _ _ _
    exact hp2.trans (hp3.trans hp4)
  · intro t₁ ht₁ t₂ ht₂
    rcases List.mem_map.mp ht₁ with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨b, hb, rfl⟩
    exact hcomm_ham a ha b hb

/-! ### 4. Parallel ASAP Circuit Depth 8 and Exact `exFrame1` Expansions -/

/-- Updated ASAP qubit schedule after scheduling one `PfgGate N`. -/
@[expose] def schedulePfgGate {N : ℕ} (sched : QubitSchedule N) (g : PfgGate N) :
    QubitSchedule N :=
  match g with
  | .cx i j _ => scheduleTwoQubitGate sched i j
  | .h i => scheduleSingleQubitGate sched i
  | .p i => scheduleSingleQubitGate sched i

/-- Updated ASAP qubit schedule after scheduling a complete closed-cycle PoPR circuit (`steps`
followed by `closingGates`, counting both Clifford gates and single-qubit $R_Z$ rotations as
unit-duration operations). -/
@[expose] def schedulePoprCircuit {N : ℕ} (steps : List (PoprCircuitStep N))
    (closingGates : List (PfgGate N)) : QubitSchedule N :=
  let schedAfterSteps := steps.foldl
    (fun sched step ↦
      scheduleSingleQubitGate (step.gates.foldl schedulePfgGate sched) step.wire)
    (emptySchedule N)
  closingGates.foldl schedulePfgGate schedAfterSteps

/-- Under ASAP parallel scheduling (sliding `cx 3 0` into the second temporal layer alongside the
first single-qubit rotations), the complete 13-gate four-qubit synthesis circuit (`8` CNOTs + `5`
$R_Z$ rotations) achieves exact circuit depth `8`. -/
theorem circuitDepth_exSchedule (T θ01 θ12 θ23 θ03 θall : ℝ) :
    circuitDepth (schedulePoprCircuit (exCircuitSteps T θ01 θ12 θ23 θ03 θall) exClosingGates) =
      8 := by
  have hfun : schedulePoprCircuit (exCircuitSteps T θ01 θ12 θ23 θ03 θall) exClosingGates =
      fun k : Fin 4 ↦ match k with | 0 => 7 | 1 => 8 | 2 => 8 | 3 => 6 := by
    funext k
    fin_cases k <;> rfl
  rw [hfun]
  decide

/-- `pauliZ 2` is not a member of `exFrame1` (neither a stabilizer nor a destabilizer), refuting
the inline use of $Z_2$ as a frame generator of `exFrame1`. -/
theorem not_mem_pauliZ_two_exFrame1 : ¬ exFrame1.Mem (pauliZ 2) := by
  rw [PauliFrame.mem_iff]
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · fin_cases i
    · exact absurd (congrFun (congrArg Prod.fst hi) 2) (by decide)
    · exact absurd (congrFun (congrArg Prod.fst hi) 2) (by decide)
    · exact absurd (congrFun (congrArg Prod.fst hi) 3) (by decide)
    · exact absurd (congrFun (congrArg Prod.fst hi) 2) (by decide)
  · fin_cases i <;>
      exact absurd (congrFun (congrArg Prod.fst hi) 2) (by decide)

/-- Unique stabilizer expansion of $Z_1 Z_2$ in `exFrame1`:
`exZ12 = exFrame1.s 0 + exFrame1.s 1 + exFrame1.s 2 + exFrame1.s 3`. -/
theorem exZ12_eq_sum_exFrame1 :
    exZ12 = exFrame1.s 0 + exFrame1.s 1 + exFrame1.s 2 + exFrame1.s 3 := by
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;> fin_cases k <;> decide

/-- In `exFrame1`, `exZ12` has relative support `4` (not `3`). -/
theorem relSupport_exZ12_exFrame1 : relSupport exZ12 exFrame1 = 4 := by
  have hfin : relSupportFinset exZ12 exFrame1 = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true, mem_relSupportFinset_iff]
    fin_cases i <;> right <;> decide
  rw [relSupport_def, hfin, Finset.card_univ, Fintype.card_fin]

/-- Unique stabilizer expansion of $Z_0 Z_3$ in `exFrame1`:
`exZ03 = exFrame1.s 0 + exFrame1.s 3`. -/
theorem exZ03_eq_sum_exFrame1 :
    exZ03 = exFrame1.s 0 + exFrame1.s 3 := by
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;> fin_cases k <;> decide

/-- In `exFrame1`, `exZ03` has relative support `2` (requiring `2 - 1 = 1` CNOT gate, not `2`). -/
theorem relSupport_exZ03_exFrame1 : relSupport exZ03 exFrame1 = 2 := by
  have hfin : relSupportFinset exZ03 exFrame1 = ({0, 3} : Finset (Fin 4)) := by
    ext i
    rw [mem_relSupportFinset_iff]
    fin_cases i <;> decide
  rw [relSupport_def, hfin]
  decide

/-- Unique stabilizer expansion of $Z_0 Z_1 Z_2 Z_3$ in `exFrame1`:
`exZall = exFrame1.s 1 + exFrame1.s 2`. -/
theorem exZall_eq_sum_exFrame1 :
    exZall = exFrame1.s 1 + exFrame1.s 2 := by
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;> fin_cases k <;> decide

/-- In `exFrame1`, `exZall` has relative support `2` (requiring `2 - 1 = 1` CNOT gate). -/
theorem relSupport_exZall_exFrame1 : relSupport exZall exFrame1 = 2 := by
  have hfin : relSupportFinset exZall exFrame1 = ({1, 2} : Finset (Fin 4)) := by
    ext i
    rw [mem_relSupportFinset_iff]
    fin_cases i <;> decide
  rw [relSupport_def, hfin]
  decide

/-! ### 5. Ultra-Greedy Search to $\mathrm{PFG}_N$ Trotter-Path and Second-Order PoPR Synthesis -/

/-- $\mathrm{PFG}_N$ gate sequence implementing `controlConjugate τ i` (Section 4.0.1 / Fig. 3):
`[.h i]` for row $A$ ($X$), `[.h i, .p i, .h i]` ($\mathrm{K}_i$) for row $B$ ($Y$), and `[]` for
row $C$ ($Z$). -/
def controlConjugateGates {N : ℕ} (τ : PauliAxisType) (i : Fin N) : List (PfgGate N) :=
  match τ with
  | .X => [.h i]
  | .Y => [.h i, .p i, .h i]
  | .Z => []

@[simp, grind =] lemma controlConjugateGates_X {N : ℕ} (i : Fin N) :
    controlConjugateGates .X i = [.h i] := by rfl

@[simp, grind =] lemma controlConjugateGates_Y {N : ℕ} (i : Fin N) :
    controlConjugateGates .Y i = [.h i, .p i, .h i] := by rfl

@[simp, grind =] lemma controlConjugateGates_Z {N : ℕ} (i : Fin N) :
    controlConjugateGates .Z i = [] := by rfl

/-- Applying `controlConjugateGates τ i` via `applyGateList` reproduces `controlConjugate τ i`. -/
@[simp] theorem applyGateList_controlConjugateGates {N : ℕ} (τ : PauliAxisType) (i : Fin N)
    (B : PauliFrame N) :
    applyGateList (controlConjugateGates τ i) B = controlConjugate τ i B := by
  cases τ <;> rfl

/-- $\mathrm{PFG}_N$ gate sequence implementing `targetConjugate τ j` (Section 4.0.1 / Fig. 3):
`[]` for column $X$, `[.p j]` for column $Y$, and `[.h j]` for column $Z$. -/
def targetConjugateGates {N : ℕ} (τ : PauliAxisType) (j : Fin N) : List (PfgGate N) :=
  match τ with
  | .X => []
  | .Y => [.p j]
  | .Z => [.h j]

@[simp, grind =] lemma targetConjugateGates_X {N : ℕ} (j : Fin N) :
    targetConjugateGates .X j = [] := by rfl

@[simp, grind =] lemma targetConjugateGates_Y {N : ℕ} (j : Fin N) :
    targetConjugateGates .Y j = [.p j] := by rfl

@[simp, grind =] lemma targetConjugateGates_Z {N : ℕ} (j : Fin N) :
    targetConjugateGates .Z j = [.h j] := by rfl

/-- Applying `targetConjugateGates τ j` via `applyGateList` reproduces `targetConjugate τ j`. -/
@[simp] theorem applyGateList_targetConjugateGates {N : ℕ} (τ : PauliAxisType) (j : Fin N)
    (B : PauliFrame N) :
    applyGateList (targetConjugateGates τ j) B = targetConjugate τ j B := by
  cases τ <;> rfl

/-- $\mathrm{PFG}_N$ gate sequence realizing a canonical two-qubit entangling move `m : TqeMove N`
by conjugating $\mathrm{CX}_{ij}$ with `controlConjugateGates` and `targetConjugateGates`. -/
def tqeMoveToPfgGates {N : ℕ} (m : TqeMove N) : List (PfgGate N) :=
  controlConjugateGates m.2.1 m.1.1.1 ++ targetConjugateGates m.2.2 m.1.1.2 ++
    [.cx m.1.1.1 m.1.1.2 (ne_of_lt m.1.2)] ++
    targetConjugateGates m.2.2 m.1.1.2 ++ controlConjugateGates m.2.1 m.1.1.1

lemma tqeMoveToPfgGates_def {N : ℕ} (m : TqeMove N) :
    tqeMoveToPfgGates m =
      controlConjugateGates m.2.1 m.1.1.1 ++ targetConjugateGates m.2.2 m.1.1.2 ++
        [.cx m.1.1.1 m.1.1.2 (ne_of_lt m.1.2)] ++
        targetConjugateGates m.2.2 m.1.1.2 ++ controlConjugateGates m.2.1 m.1.1.1 := by rfl

/-- Applying `tqeMoveToPfgGates m` via `applyGateList` equals `m.apply`. -/
@[simp] theorem applyGateList_tqeMoveToPfgGates {N : ℕ} (m : TqeMove N) (B : PauliFrame N) :
    applyGateList (tqeMoveToPfgGates m) B = m.apply B := by
  simp [tqeMoveToPfgGates_def, TqeMove.apply_def, tqeGate_def]

/-- Single-qubit basis-change $\mathrm{PFG}_N$ gates mapping stabilizer `s k` onto `axisPauli B k τ`
so that a single-qubit $Z$-rotation on wire `k` synthesizes an arbitrary local axis rotation
(`[]` for $Z$, `[.h k]` for $X$, and `[.p k, .h k]` for $Y$). -/
def axisToPfgGates {N : ℕ} (k : Fin N) : PauliAxisType → List (PfgGate N)
  | .Z => []
  | .X => [.h k]
  | .Y => [.p k, .h k]

@[simp, grind =] lemma axisToPfgGates_Z {N : ℕ} (k : Fin N) : axisToPfgGates k .Z = [] := by rfl
@[simp, grind =] lemma axisToPfgGates_X {N : ℕ} (k : Fin N) :
    axisToPfgGates k .X = [.h k] := by rfl
@[simp, grind =] lemma axisToPfgGates_Y {N : ℕ} (k : Fin N) :
    axisToPfgGates k .Y = [.p k, .h k] := by rfl

/-- Applying `axisToPfgGates k τ` places `axisPauli B k τ` in the `k`-th stabilizer slot. -/
@[simp] theorem applyGateList_axisToPfgGates_s {N : ℕ} (k : Fin N) (τ : PauliAxisType)
    (B : PauliFrame N) :
    (applyGateList (axisToPfgGates k τ) B).s k = axisPauli B k τ := by
  cases τ <;> simp

/-- The frame reached by `axisToPfgGates k τ` from `B` contains `axisPauli B k τ`. -/
theorem applyGateList_axisToPfgGates_mem {N : ℕ} (k : Fin N) (τ : PauliAxisType)
    (B : PauliFrame N) :
    (applyGateList (axisToPfgGates k τ) B).Mem (axisPauli B k τ) :=
  (PauliFrame.mem_iff _ _).mpr (Or.inl ⟨k, applyGateList_axisToPfgGates_s k τ B⟩)

/-- Applying `axisToPfgGates k τ` followed by its reverse restores the Pauli frame `B`. -/
theorem applyGateList_axisToPfgGates_retrace {N : ℕ} (k : Fin N) (τ : PauliAxisType)
    (B : PauliFrame N) :
    applyGateList (axisToPfgGates k τ ++ (axisToPfgGates k τ).reverse) B = B := by
  rw [applyGateList_append, applyGateList_reverse_applyGateList]

/-- Compile one `GreedyAction N` into an equivalent sequence of $\mathrm{PFG}_N$ generators:
`tqeMoveToPfgGates m` for `.tqe m`, and the basis-change pair
`axisToPfgGates k τ ++ (axisToPfgGates k τ).reverse` for `.rotate _ k τ`. -/
def greedyActionToPfgGates {N : ℕ} : GreedyAction N → List (PfgGate N)
  | .tqe m => tqeMoveToPfgGates m
  | .rotate _ k τ => axisToPfgGates k τ ++ (axisToPfgGates k τ).reverse

@[simp, grind =] lemma greedyActionToPfgGates_tqe {N : ℕ} (m : TqeMove N) :
    greedyActionToPfgGates (.tqe m) = tqeMoveToPfgGates m := by rfl

@[simp, grind =] lemma greedyActionToPfgGates_rotate {N : ℕ} (p : PauliSpace N) (k : Fin N)
    (τ : PauliAxisType) :
    greedyActionToPfgGates (.rotate p k τ) =
      axisToPfgGates k τ ++ (axisToPfgGates k τ).reverse := by rfl

/-- Compile a sequence of ultra-greedy actions into a $\mathrm{PFG}_N$ gate list. -/
def greedyActionsToPfgGates {N : ℕ} : List (GreedyAction N) → List (PfgGate N)
  | [] => []
  | a :: rest => greedyActionToPfgGates a ++ greedyActionsToPfgGates rest

@[simp, grind =] lemma greedyActionsToPfgGates_nil {N : ℕ} :
    greedyActionsToPfgGates ([] : List (GreedyAction N)) = [] := by rfl

@[simp, grind =] lemma greedyActionsToPfgGates_cons {N : ℕ} (a : GreedyAction N)
    (rest : List (GreedyAction N)) :
    greedyActionsToPfgGates (a :: rest) =
      greedyActionToPfgGates a ++ greedyActionsToPfgGates rest := by rfl

@[simp] lemma greedyActionsToPfgGates_append {N : ℕ} (xs ys : List (GreedyAction N)) :
    greedyActionsToPfgGates (xs ++ ys) =
      greedyActionsToPfgGates xs ++ greedyActionsToPfgGates ys := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [ih, List.append_assoc]

/-- Executing `greedyActionsToPfgGates actions` via `applyGateList` agrees with
`applyGreedyActions actions`. -/
@[simp] theorem applyGateList_greedyActionsToPfgGates {N : ℕ} (actions : List (GreedyAction N))
    (B : PauliFrame N) :
    applyGateList (greedyActionsToPfgGates actions) B = applyGreedyActions actions B := by
  induction actions generalizing B with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | tqe m => simp [ih]
    | rotate p k τ =>
      rw [greedyActionsToPfgGates_cons, greedyActionToPfgGates_rotate, applyGateList_append,
        applyGateList_axisToPfgGates_retrace, applyGreedyActions_cons_rotate, ih]

/-- Forward $\mathrm{PFG}_N$ gate sequence compiled from `ultraGreedyRun` starting at
`originFrame N` and `emptySchedule N`. -/
noncomputable def ultraGreedyPfgPath {N : ℕ} (c : ℝ) (targets : List (PauliSpace N)) :
    List (PfgGate N) :=
  greedyActionsToPfgGates (ultraGreedyRun c targets (originFrame N) (emptySchedule N))

lemma ultraGreedyPfgPath_def {N : ℕ} (c : ℝ) (targets : List (PauliSpace N)) :
    ultraGreedyPfgPath c targets =
      greedyActionsToPfgGates
        (ultraGreedyRun c targets (originFrame N) (emptySchedule N)) := by rfl

private lemma applyGateList_mem_gateListVisitedFrames {N : ℕ} (gs : List (PfgGate N))
    (B : PauliFrame N) :
    applyGateList gs B ∈ gateListVisitedFrames gs B := by
  induction gs generalizing B with
  | nil => simp
  | cons g rest ih =>
    rw [applyGateList_cons, gateListVisitedFrames_cons]
    exact List.mem_cons_of_mem B (ih (g.apply B))

private lemma mem_gateListVisitedFrames_append_right {N : ℕ} (gs₁ gs₂ : List (PfgGate N))
    (B B' : PauliFrame N) (h : B' ∈ gateListVisitedFrames gs₂ (applyGateList gs₁ B)) :
    B' ∈ gateListVisitedFrames (gs₁ ++ gs₂) B := by
  induction gs₁ generalizing B with
  | nil => simpa using h
  | cons g rest ih =>
    rw [List.cons_append, gateListVisitedFrames_cons]
    exact List.mem_cons_of_mem B (ih (g.apply B) h)

/-- Any valid `IsUltraGreedyTrace` starting at frame `B₀` compiles via `greedyActionsToPfgGates`
to a valid `IsTrotterPath targets B₀`. -/
theorem isTrotterPath_greedyActionsToPfgGates_of_isUltraGreedyTrace {N : ℕ} {c : ℝ}
    {targets : List (PauliSpace N)} {B₀ : PauliFrame N} {sched : QubitSchedule N}
    {actions : List (GreedyAction N)} (h : IsUltraGreedyTrace c targets B₀ sched actions) :
    IsTrotterPath targets B₀ (greedyActionsToPfgGates actions) := by
  rw [isTrotterPath_iff]
  intro p hp
  rcases h.exists_prefix_rotate_of_mem hp with ⟨pre, suf, k, τ, hsplit, _, _, _, haxis, _⟩
  let gPre := greedyActionsToPfgGates pre
  let gAx := axisToPfgGates k τ
  let gPost := (axisToPfgGates k τ).reverse ++ greedyActionsToPfgGates suf
  let B₁ := applyGreedyActions pre B₀
  let B₂ := applyGateList gAx B₁
  have hgates : greedyActionsToPfgGates actions = gPre ++ (gAx ++ gPost) := by
    rw [hsplit, greedyActionsToPfgGates_append, greedyActionsToPfgGates_cons,
      greedyActionToPfgGates_rotate]
    simp only [gPre, gAx, gPost, List.append_assoc]
  have hB₁ : applyGateList gPre B₀ = B₁ := applyGateList_greedyActionsToPfgGates pre B₀
  have hmem₂ : B₂ ∈ gateListVisitedFrames gAx B₁ :=
    applyGateList_mem_gateListVisitedFrames gAx B₁
  have hmemPost : B₂ ∈ gateListVisitedFrames (gAx ++ gPost) (applyGateList gPre B₀) := by
    rw [hB₁]
    exact mem_gateListVisitedFrames_append_left gAx gPost B₁ B₂ hmem₂
  refine ⟨B₂, ?_, haxis ▸ applyGateList_axisToPfgGates_mem k τ B₁⟩
  rw [hgates]
  exact mem_gateListVisitedFrames_append_right gPre (gAx ++ gPost) B₀ B₂ hmemPost

/-- Soundness and completeness bridge from `ultraGreedyRun` to `IsTrotterPath`: for every
parallelization credit `c` and every list of nonzero target Pauli operators `targets`,
`ultraGreedyPfgPath c targets` is a valid Trotter path from `originFrame N`. -/
theorem isTrotterPath_ultraGreedyPfgPath {N : ℕ} (c : ℝ) {targets : List (PauliSpace N)}
    (hnz : ∀ p ∈ targets, p ≠ 0) :
    IsTrotterPath targets (originFrame N) (ultraGreedyPfgPath c targets) :=
  isTrotterPath_greedyActionsToPfgGates_of_isUltraGreedyTrace
    (isUltraGreedyTrace_ultraGreedyRun c hnz (originFrame N) (emptySchedule N))

/-- Retracing `ultraGreedyPfgPath c targets` automatically completes a valid Trotter cycle at
`originFrame N`. -/
theorem isTrotterCycle_retrace_ultraGreedyPfgPath {N : ℕ} (c : ℝ) {targets : List (PauliSpace N)}
    (hnz : ∀ p ∈ targets, p ≠ 0) :
    IsTrotterCycle targets (originFrame N) (retraceGates (ultraGreedyPfgPath c targets)) :=
  isTrotterCycle_retraceGates (isTrotterPath_ultraGreedyPfgPath c hnz)

/-- Retracing `ultraGreedyPfgPath c targets` produces a valid Traveling Shopper tour on
`pfgShopperInstance targets` of exact cost `2 * (ultraGreedyPfgPath c targets).length`. -/
theorem isValidShopperTour_retrace_ultraGreedyPfgPath {N : ℕ} (c : ℝ)
    {targets : List (PauliSpace N)} (hnz : ∀ p ∈ targets, p ≠ 0) :
    IsValidShopperTour (pfgShopperInstance targets)
        (gateListVisitedFrames (retraceGates (ultraGreedyPfgPath c targets)) (originFrame N)) ∧
      shopperTourCost (pfgShopperInstance targets)
        (gateListVisitedFrames (retraceGates (ultraGreedyPfgPath c targets)) (originFrame N)) =
          2 * (ultraGreedyPfgPath c targets).length :=
  isValidShopperTour_retraceGates (isTrotterPath_ultraGreedyPfgPath c hnz)

private def extractTermAngle {N : ℕ} (p : PauliSpace N) :
    List (PauliSpace N × ℝ) → Option (ℝ × List (PauliSpace N × ℝ))
  | [] => none
  | (q, θ) :: rest =>
    if q = p then some (θ, rest)
    else (extractTermAngle p rest).map fun (θ', rest') ↦ (θ', (q, θ) :: rest')

private lemma exists_extractTermAngle_of_mem {N : ℕ} {p : PauliSpace N} :
    ∀ {pending : List (PauliSpace N × ℝ)}, p ∈ pending.map Prod.fst →
      ∃ θ : ℝ, ∃ pending' : List (PauliSpace N × ℝ),
        extractTermAngle p pending = some (θ, pending') ∧
        pending.Perm ((p, θ) :: pending') ∧
        pending'.map Prod.fst = (pending.map Prod.fst).erase p
  | [], hp => by simp at hp
  | (q, θ) :: rest, hp => by
    by_cases hqp : q = p
    · subst hqp
      exact ⟨θ, rest, by simp [extractTermAngle], List.Perm.refl _, by simp⟩
    · simp only [List.map_cons, List.mem_cons] at hp
      rcases hp with hEq | hpRest
      · exact False.elim (hqp hEq.symm)
      · rcases exists_extractTermAngle_of_mem hpRest with ⟨θ', rest', hex, hperm, herase⟩
        refine ⟨θ', (q, θ) :: rest', ?_, ?_, ?_⟩
        · simp [extractTermAngle, hqp, hex]
        · exact (hperm.cons (q, θ)).trans (List.Perm.swap (p, θ') (q, θ) rest')
        · rw [List.map_cons, List.map_cons, List.erase_cons]
          split_ifs with heq
          · exact False.elim (hqp (beq_iff_eq.mp heq))
          · simp [herase]

private def compileGreedyRawSchedule {N : ℕ} :
    List (PfgGate N) → List (PauliSpace N × ℝ) → List (GreedyAction N) →
      List (List (PfgGate N) × Fin N × ℝ)
  | _, _, [] => []
  | acc, pending, .tqe m :: rest =>
    compileGreedyRawSchedule (acc ++ tqeMoveToPfgGates m) pending rest
  | acc, pending, .rotate p k τ :: rest =>
    match extractTermAngle p pending with
    | some (θ, pending') =>
      (acc ++ axisToPfgGates k τ, k, θ) ::
        compileGreedyRawSchedule (axisToPfgGates k τ).reverse pending' rest
    | none => []

/-- Compile `ultraGreedyRun` on the Pauli axes of `terms` into a raw PoPR schedule paired with
the rotation angles from `terms`. -/
noncomputable def ultraGreedyRawSchedule {N : ℕ} (c : ℝ) (terms : List (PauliSpace N × ℝ)) :
    List (List (PfgGate N) × Fin N × ℝ) :=
  compileGreedyRawSchedule [] terms
    (ultraGreedyRun c (terms.map Prod.fst) (originFrame N) (emptySchedule N))

private lemma forwardSynthesizedTerms_compileGreedyRawSchedule {N : ℕ} {c : ℝ} :
    ∀ {ts : List (PauliSpace N)} {B_log : PauliFrame N} {sched : QubitSchedule N}
      {actions : List (GreedyAction N)},
      IsUltraGreedyTrace c ts B_log sched actions →
      ∀ (pending : List (PauliSpace N × ℝ)) (acc : List (PfgGate N)) (B_cur : PauliFrame N),
        ts = pending.map Prod.fst →
        applyGateList acc B_cur = B_log →
        (forwardSynthesizedTerms B_cur (compileGreedyRawSchedule acc pending actions)).Perm
          pending
  | _, _, _, _, .nil B_log sched, pending, acc, B_cur, hts, _ => by
    have hnil : pending = [] := List.map_eq_nil_iff.mp hts.symm
    subst hnil
    simp [compileGreedyRawSchedule, forwardSynthesizedTerms]
  | _, _, _, _, .rotate (terms := ts) (B := B_log) (p := p) (k := k) (τ := τ)
      hp _ _ _ haxis _ hrest, pending, acc, B_cur, hts, hB => by
    have hp' : p ∈ pending.map Prod.fst := hts ▸ hp
    rcases exists_extractTermAngle_of_mem hp' with ⟨θ, pending', hex, hperm, herase⟩
    have hts' : ts.erase p = pending'.map Prod.fst := by rw [herase, ← hts]
    let B₁ := applyGateList (acc ++ axisToPfgGates k τ) B_cur
    have hB₁_eq : B₁ = applyGateList (axisToPfgGates k τ) B_log := by
      rw [← hB, ← applyGateList_append]
    have hB₁_s : B₁.s k = p := by
      rw [hB₁_eq, applyGateList_axisToPfgGates_s, ← haxis]
    have hrev : applyGateList (axisToPfgGates k τ).reverse B₁ = B_log := by
      rw [hB₁_eq, applyGateList_reverse_applyGateList]
    have ih := forwardSynthesizedTerms_compileGreedyRawSchedule hrest pending'
      (axisToPfgGates k τ).reverse B₁ hts' hrev
    rw [compileGreedyRawSchedule, hex, forwardSynthesizedTerms,
      show applyGateList (acc ++ axisToPfgGates k τ) B_cur = B₁ from rfl, hB₁_s]
    exact (ih.cons (p, θ)).trans hperm.symm
  | _, _, _, _, .tqe (terms := ts) (B := B_log) (m := m) _ _ _ hrest,
      pending, acc, B_cur, hts, hB => by
    have hB' : applyGateList (acc ++ tqeMoveToPfgGates m) B_cur = m.apply B_log := by
      rw [applyGateList_append, hB, applyGateList_tqeMoveToPfgGates]
    exact forwardSynthesizedTerms_compileGreedyRawSchedule hrest pending
      (acc ++ tqeMoveToPfgGates m) B_cur hts hB'

/-- Along `ultraGreedyRawSchedule c terms` starting from `originFrame N`, the synthesized
`(PauliSpace N × ℝ)` rotation sequence `forwardSynthesizedTerms` is a `List.Perm` of `terms`. -/
theorem forwardSynthesizedTerms_ultraGreedyRawSchedule_perm {N : ℕ} (c : ℝ)
    {terms : List (PauliSpace N × ℝ)} (hnz : ∀ t ∈ terms, t.1 ≠ 0) :
    (forwardSynthesizedTerms (originFrame N) (ultraGreedyRawSchedule c terms)).Perm terms := by
  have hnz' : ∀ p ∈ terms.map Prod.fst, p ≠ 0 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
    exact hnz t ht
  rw [ultraGreedyRawSchedule]
  exact forwardSynthesizedTerms_compileGreedyRawSchedule
    (isUltraGreedyTrace_ultraGreedyRun c hnz' (originFrame N) (emptySchedule N))
    terms [] (originFrame N) rfl rfl

private lemma isTrotterPath_forwardSynthesizedTerms {N : ℕ} :
    ∀ (rawSteps : List (List (PfgGate N) × Fin N × ℝ)) (B : PauliFrame N),
      IsTrotterPath ((forwardSynthesizedTerms B rawSteps).map Prod.fst) B
        (rawSteps.map Prod.fst).flatten
  | [], B => by
    rw [isTrotterPath_iff]
    intro p hp
    simp [forwardSynthesizedTerms] at hp
  | (gs, j, θ) :: rs, B => by
    rw [isTrotterPath_iff]
    intro p hp
    simp only [forwardSynthesizedTerms, List.map_cons, List.mem_cons, List.flatten_cons]
      at hp ⊢
    let B₁ := applyGateList gs B
    rcases hp with rfl | hrest
    · exact ⟨B₁, mem_gateListVisitedFrames_append_left gs (rs.map Prod.fst).flatten B B₁
        (applyGateList_mem_gateListVisitedFrames gs B),
        (PauliFrame.mem_iff _ _).mpr (Or.inl ⟨j, rfl⟩)⟩
    · rcases (isTrotterPath_iff _ _ _).mp
        (isTrotterPath_forwardSynthesizedTerms rs B₁) p hrest with ⟨B', hB', hpB'⟩
      exact ⟨B', mem_gateListVisitedFrames_append_right gs (rs.map Prod.fst).flatten B B' hB',
        hpB'⟩

/-- End-to-end weighted-Hamiltonian synthesis bridge combining `ultraGreedyRun` with retracing:
for any `terms : List (PauliSpace N × ℝ)` with nonzero Pauli operators and any credit `c`,
`ultraGreedyRawSchedule c terms` compiles via `retraceRawSchedule` and
`exists_signs_retrace_circuit_eq_secondOrderTrotter` into a closed-cycle `PoprCircuitStep` circuit
whose Clifford gates form a Trotter cycle, whose forward terms permute `terms`, and whose
unitary realizes the second-order Suzuki-Trotter PoPR product (matching the angle-doubled product
`poprUnitary (terms.map fun t ↦ (t.1, 2 * t.2))` when all terms mutually commute). -/
theorem exists_signs_ultraGreedy_retrace_circuit {N : ℕ} (c : ℝ)
    (terms : List (PauliSpace N × ℝ)) (hnz : ∀ t ∈ terms, t.1 ≠ 0) :
    let rawSteps := ultraGreedyRawSchedule c terms
    let rev := retraceRawSchedule rawSteps
    let synthTerms := forwardSynthesizedTerms (originFrame N) rawSteps
    ∃ (steps : List (PoprCircuitStep N)) (pRes : PauliSpace N) (ω : ℂ),
      steps.map (fun s ↦ (s.gates, s.wire, s.angle)) = rawSteps ++ rev.1 ∧
      poprStepsGates steps ++ rev.2 = retraceGates (rawSteps.map Prod.fst).flatten ∧
      ‖ω‖ = 1 ∧
      synthTerms.Perm terms ∧
      IsTrotterCycle (terms.map Prod.fst) (originFrame N) (poprStepsGates steps ++ rev.2) ∧
      poprUnitary (synthTerms ++ synthTerms.reverse) =
        (starRingEnd ℂ ω) • (pauliHermitianCLM pRes * poprCircuitCLM steps rev.2) ∧
      ((∀ t₁ ∈ terms, ∀ t₂ ∈ terms, symplecticForm t₁.1 t₂.1 = 0) →
        poprUnitary (terms.map fun t ↦ (t.1, 2 * t.2)) =
          (starRingEnd ℂ ω) • (pauliHermitianCLM pRes * poprCircuitCLM steps rev.2)) := by
  intro rawSteps rev synthTerms
  rcases exists_signs_retrace_circuit_eq_secondOrderTrotter rawSteps with
    ⟨steps, pRes, ω, hmap, hgates, hω, hunit⟩
  have hperm : synthTerms.Perm terms :=
    forwardSynthesizedTerms_ultraGreedyRawSchedule_perm c hnz
  have hpath : IsTrotterPath (terms.map Prod.fst) (originFrame N)
      (rawSteps.map Prod.fst).flatten := by
    rw [isTrotterPath_iff]
    intro p hp
    have hp' : p ∈ synthTerms.map Prod.fst := (hperm.map Prod.fst).mem_iff.mpr hp
    exact (isTrotterPath_iff _ _ _).mp
      (isTrotterPath_forwardSynthesizedTerms rawSteps (originFrame N)) p hp'
  have hcyc : IsTrotterCycle (terms.map Prod.fst) (originFrame N)
      (poprStepsGates steps ++ rev.2) := by
    rw [hgates]
    exact isTrotterCycle_retraceGates hpath
  refine ⟨steps, pRes, ω, hmap, hgates, hω, hperm, hcyc, hunit, fun hcomm ↦ ?_⟩
  have hcomm_synth : ∀ t₁ ∈ synthTerms, ∀ t₂ ∈ synthTerms, symplecticForm t₁.1 t₂.1 = 0 :=
    fun t₁ h1 t₂ h2 ↦ hcomm t₁ (hperm.mem_iff.mp h1) t₂ (hperm.mem_iff.mp h2)
  have hperm2 : (synthTerms.map fun t ↦ (t.1, 2 * t.2)).Perm
      (terms.map fun t ↦ (t.1, 2 * t.2)) := hperm.map _
  have hcomm_double : ∀ t₁ ∈ synthTerms.map (fun t ↦ (t.1, 2 * t.2)),
      ∀ t₂ ∈ synthTerms.map (fun t ↦ (t.1, 2 * t.2)), symplecticForm t₁.1 t₂.1 = 0 := by
    intro t₁ h1 t₂ h2
    rcases List.mem_map.mp h1 with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp h2 with ⟨b, hb, rfl⟩
    exact hcomm_synth a ha b hb
  rw [← hunit, poprUnitary_retrace_eq_double_of_commute synthTerms hcomm_synth,
    poprUnitary_perm_of_commute hperm2 hcomm_double]

/-- For any mutually commuting Pauli Hamiltonian `terms` (with nonzero Pauli operators), evolution
time `T : ℝ`, and credit `c : ℝ`, `ultraGreedyRun` + retracing produces a closed-cycle PoPR
circuit realizing the exact time-evolution unitary $\exp(-i T H)$ up to a residual Pauli operator
and unit scalar phase. -/
theorem exists_signs_ultraGreedy_retrace_exp_of_commute {N : ℕ} (c T : ℝ)
    (terms : List (PauliSpace N × ℝ)) (hnz : ∀ t ∈ terms, t.1 ≠ 0)
    (hcomm : ∀ t₁ ∈ terms, ∀ t₂ ∈ terms, symplecticForm t₁.1 t₂.1 = 0) :
    let scaled := terms.map fun t ↦ (t.1, T * t.2)
    let rawSteps := ultraGreedyRawSchedule c scaled
    let rev := retraceRawSchedule rawSteps
    ∃ (steps : List (PoprCircuitStep N)) (pRes : PauliSpace N) (ω : ℂ),
      steps.map (fun s ↦ (s.gates, s.wire, s.angle)) = rawSteps ++ rev.1 ∧
      ‖ω‖ = 1 ∧
      NormedSpace.exp ((-Complex.I * (T : ℂ)) • pauliHamiltonianCLM terms) =
        (starRingEnd ℂ ω) • (pauliHermitianCLM pRes * poprCircuitCLM steps rev.2) := by
  intro scaled rawSteps rev
  have hnz_scaled : ∀ t ∈ scaled, t.1 ≠ 0 := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨a, ha, rfl⟩
    exact hnz a ha
  have hcomm_scaled : ∀ t₁ ∈ scaled, ∀ t₂ ∈ scaled, symplecticForm t₁.1 t₂.1 = 0 := by
    intro t₁ h1 t₂ h2
    rcases List.mem_map.mp h1 with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp h2 with ⟨b, hb, rfl⟩
    exact hcomm a ha b hb
  rcases exists_signs_ultraGreedy_retrace_circuit c scaled hnz_scaled with
    ⟨steps, pRes, ω, hmap, _, hω, _, _, _, hdouble⟩
  refine ⟨steps, pRes, ω, hmap, hω, ?_⟩
  have hmap_eq : (scaled.map fun t ↦ (t.1, 2 * t.2)) =
      (terms.map fun t ↦ (t.1, 2 * T * t.2)) := by
    simp [scaled, List.map_map, Function.comp_def, mul_assoc]
  rw [exp_pauliHamiltonianCLM_eq_poprUnitary terms T hcomm, ← hmap_eq]
  exact hdouble hcomm_scaled

/-! ### 6. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate joint-hypothesis witness for `IsTrotterCycle` and
`IsValidShopperTour` on the 4-qubit synthesis circuit `exAllGates`. -/
theorem exists_nondegenerate_isTrotterCycle :
    ∃ (targets : List (PauliSpace 4)) (gates : List (PfgGate 4)),
      targets.length = 5 ∧
      gates.length = 8 ∧
      IsTrotterCycle targets (originFrame 4) gates ∧
      IsValidShopperTour (pfgShopperInstance targets)
        (gateListVisitedFrames gates (originFrame 4)) ∧
      shopperTourCost (pfgShopperInstance targets)
        (gateListVisitedFrames gates (originFrame 4)) = 8 := by
  refine ⟨exTargets, exAllGates, rfl, length_exAllGates, isTrotterCycle_exAllGates, ?_⟩
  have htour := isValidShopperTour_pfgShopperInstance_of_isTrotterCycle isTrotterCycle_exAllGates
  rw [length_exAllGates] at htour
  exact htour

/-- Unconditional non-degenerate joint-hypothesis witness for `RealizesSignedFrame` with
non-trivial `residualPauli B ≠ 0`. -/
theorem exists_nondegenerate_realizesSignedFrame :
    ∃ (B : SignedPauliFrame 2) (V : QubitSpace 2 ≃ₗᵢ[ℂ] QubitSpace 2),
      B.frame = hGate 0 (originFrame 2) ∧
      residualPauli B ≠ 0 ∧
      RealizesSignedFrame V B := by
  let B : SignedPauliFrame 2 :=
    ⟨hGate 0 (originFrame 2), fun i ↦ if i = 0 then 1 else 0, fun _ ↦ 0⟩
  have hres_ne : residualPauli B ≠ 0 := by
    intro h0
    have hform := symplecticForm_s_residualPauli B 0
    rw [h0, symplecticForm_zero_right] at hform
    revert hform
    decide
  rcases exists_unsigned_realizesSignedFrame B.frame with ⟨V₀, hV₀⟩
  refine ⟨B, V₀ * pauliUnitary (residualPauli B), rfl, hres_ne,
    realizesSignedFrame_mul_residualPauli hV₀⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `tspToShopperInstance`,
`existsUnique_store_sells_tspToShopperInstance`, and `isValidShopperTour_tspToShopperInstance_iff`
on a 3-city metric graph. -/
theorem exists_nondegenerate_tspToShopperInstance :
    ∃ (dist : Fin 3 → Fin 3 → ℕ) (f : Fin 3 → Fin 3) (tour : List (Fin 3)),
      Function.Injective f ∧
      IsValidShopperTour (tspToShopperInstance 0 dist f) tour ∧
      IsValidSalesmanTour 0 (Set.range f) tour ∧
      shopperTourCost (tspToShopperInstance 0 dist f) tour = 3 := by
  let dist : Fin 3 → Fin 3 → ℕ := fun i j ↦ if i = j then 0 else 1
  let f : Fin 3 → Fin 3 := id
  let tour : List (Fin 3) := [0, 1, 2, 0]
  have hinj : Function.Injective f := Function.injective_id
  have hsales : IsValidSalesmanTour 0 (Set.range f) tour := by
    refine ⟨by simp [tour], by simp [tour], ?_⟩
    intro s _
    fin_cases s <;> simp [tour]
  have hshop : IsValidShopperTour (tspToShopperInstance 0 dist f) tour :=
    (isValidShopperTour_tspToShopperInstance_iff 0 dist f tour).mpr hsales
  have hcost : shopperTourCost (tspToShopperInstance 0 dist f) tour = 3 := by
    change tourDistance dist tour = 3
    simp [tour, dist]
  exact ⟨dist, f, tour, hinj, hshop, hsales, hcost⟩

end Papers.arxiv_2103_08602
