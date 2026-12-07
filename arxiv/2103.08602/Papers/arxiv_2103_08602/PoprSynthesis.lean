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

public import Papers.arxiv_2103_08602.CliffordCircuits

import Mathlib.Tactic.Ring

/-!
# PoPR Closed-Cycle Synthesis, Pauli Hamiltonians, and Trotter-Cycle Reduction to TShP

This module formalizes the product-of-Pauli-rotations (PoPR) closed-cycle circuit synthesis,
general Clifford$+R_Z$ to PoPR conversion, and the Trotter-cycle graph-optimization formulation from
Sections 3.1, 3.3, 3.3.1, 3.3.2, and 4 of `arXiv:2103.08602v2`:
1. Sequential PoPR unitaries `poprUnitary` (Eq. 17), closed-cycle synthesis circuits
   `PoprCircuitStep` and `poprCircuitCLM`, the general residual-Pauli cycle reduction theorem
   `exists_signs_poprUnitary_eq_residualPauli_mul_circuit` (Eq. 20), and the exact sign-free
   pure-CNOT cycle synthesis theorem `poprUnitary_eq_poprCircuitCLM_of_cnot_cycle`;
2. Multi-qubit Pauli Hamiltonians `pauliHamiltonianCLM` (Eq. 21) and exact Banach-algebra operator
   exponential factorization `exp_pauliHamiltonianCLM_eq_poprUnitary` for mutually commuting Pauli
   terms;
3. Clifford$+R_Z$ circuits (`CliffordRzGate`, `cliffordRzCircuitCLM`), signed Pauli frame
   realization and phase-uniqueness (`RealizesSignedFrame`, `realizesSignedFrame_unique`, Eqs.
   12–13), and general (non-cycle) conversion of any Clifford$+R_Z$ or `PoprCircuitStep` circuit to
   PoPR form (`exists_popr_and_signedFrame_of_cliffordRzCircuit`,
   `poprCircuitCLM_eq_signedFrame_mul_popr`, Section 3.3.2 Use-case II);
4. Visited-frame trajectories `gateListVisitedFrames`, `IsTrotterPath`, `IsTrotterCycle`, the
   $\mathrm{PFG}_N$ Traveling Shopper instance `pfgShopperInstance`, and the tour-validity and
   gate-count cost bounds on both `pfgShopperInstance` and `coarsePfgShopperInstance`.

## Main declarations

- `Papers.«arxiv-2103.08602».poprUnitary`, `Papers.«arxiv-2103.08602».PoprCircuitStep`,
  `Papers.«arxiv-2103.08602».poprCircuitCLM`,
  `Papers.«arxiv-2103.08602».exists_signs_poprUnitary_eq_residualPauli_mul_circuit`,
  `Papers.«arxiv-2103.08602».gateListQubitUnitary_eq_one_of_cnot_cycle`,
  `Papers.«arxiv-2103.08602».poprUnitary_eq_poprCircuitCLM_of_cnot_cycle`
- `Papers.«arxiv-2103.08602».pauliHamiltonianCLM`,
  `Papers.«arxiv-2103.08602».exp_pauliHamiltonianCLM_eq_poprUnitary`
- `Papers.«arxiv-2103.08602».CliffordRzGate`, `Papers.«arxiv-2103.08602».cliffordRzCircuitCLM`,
  `Papers.«arxiv-2103.08602».cliffordRzCliffordGates`,
  `Papers.«arxiv-2103.08602».cliffordRzRotations`,
  `Papers.«arxiv-2103.08602».RealizesSignedFrame`,
  `Papers.«arxiv-2103.08602».realizesSignedFrame_cliffordConj`,
  `Papers.«arxiv-2103.08602».realizesSignedFrame_mul_residualPauli`,
  `Papers.«arxiv-2103.08602».realizesSignedFrame_unique`,
  `Papers.«arxiv-2103.08602».exists_unsigned_realizesSignedFrame`,
  `Papers.«arxiv-2103.08602».exists_popr_and_signedFrame_of_cliffordRzCircuit`,
  `Papers.«arxiv-2103.08602».poprStepToCliffordRz`,
  `Papers.«arxiv-2103.08602».poprCircuitToCliffordRz`,
  `Papers.«arxiv-2103.08602».poprCircuitCLM_eq_signedFrame_mul_popr`
- `Papers.«arxiv-2103.08602».gateListVisitedFrames`,
  `Papers.«arxiv-2103.08602».IsTrotterPath`, `Papers.«arxiv-2103.08602».IsTrotterCycle`,
  `Papers.«arxiv-2103.08602».pfgShopperInstance`,
  `Papers.«arxiv-2103.08602».isValidShopperTour_pfgShopperInstance_of_isTrotterCycle`,
  `Papers.«arxiv-2103.08602».isValidShopperTour_coarsePfgShopperInstance_of_isTrotterCycle`
- `Papers.«arxiv-2103.08602».exists_signs_poprUnitary_and_circuit_eq_signedResidualPauli`,
  `Papers.«arxiv-2103.08602».norm_exp_pauliHamiltonianCLM_sub_firstOrderPopr_isBigO`,
  `Papers.«arxiv-2103.08602».norm_exp_pauliHamiltonianCLM_sub_secondOrderPopr_isBigO`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 3.1, Eqs. (12)–(13) (lines 246–259): `RealizesSignedFrame`,
    `realizesSignedFrame_cliffordConj`, `realizesSignedFrame_mul_residualPauli`,
    `realizesSignedFrame_unique`, `exists_unsigned_realizesSignedFrame`
  - Section 3.3, Eq. (17) (`\label{eq:uni1}`) and Eq. (20) (`\label{eq:circredux}`):
    `poprUnitary`, `PoprCircuitStep`, `poprCircuitCLM`,
    `exists_signs_poprUnitary_eq_residualPauli_mul_circuit`,
    `exists_signs_poprUnitary_and_circuit_eq_signedResidualPauli`,
    `gateListQubitUnitary_eq_one_of_cnot_cycle`, `poprUnitary_eq_poprCircuitCLM_of_cnot_cycle`
  - Section 3.3.1, Eq. (21) and lines 338–347: `pauliHamiltonianCLM`,
    `exp_pauliHamiltonianCLM_eq_poprUnitary`,
    `norm_exp_pauliHamiltonianCLM_sub_firstOrderPopr_isBigO`,
    `norm_exp_pauliHamiltonianCLM_sub_secondOrderPopr_isBigO`, `IsTrotterPath`, `IsTrotterCycle`
  - Section 3.3.2, line 350: `CliffordRzGate`, `cliffordRzCircuitCLM`,
    `cliffordRzCliffordGates`, `cliffordRzRotations`,
    `exists_popr_and_signedFrame_of_cliffordRzCircuit`, `poprStepToCliffordRz`,
    `poprCircuitToCliffordRz`, `poprCircuitCLM_eq_signedFrame_mul_popr`
  - Section 4, lines 352–355: `pfgShopperInstance`,
    `isValidShopperTour_pfgShopperInstance_of_isTrotterCycle`,
    `isValidShopperTour_coarsePfgShopperInstance_of_isTrotterCycle`
-/

public section

namespace Papers.arxiv_2103_08602

open QuantumInformation

/-! ### 1. Product-of-Pauli-Rotations (PoPR) Form and Closed-Cycle Circuit Reduction -/

/-- Product-of-Pauli-rotations unitary $\prod_\alpha \exp(-i \frac{\theta_\alpha}{2} P_{p_\alpha})$
executed sequentially along `terms : List (PauliSpace N × ℝ)` (`(p, θ)` acts first, followed by
the remaining terms). -/
noncomputable def poprUnitary {N : ℕ} :
    List (PauliSpace N × ℝ) → (QubitSpace N →L[ℂ] QubitSpace N)
  | [] => 1
  | (p, θ) :: rest => poprUnitary rest * pauliRotationCLM p θ

@[simp, grind =] lemma poprUnitary_nil {N : ℕ} :
    poprUnitary ([] : List (PauliSpace N × ℝ)) = 1 := by rfl

@[simp, grind =] lemma poprUnitary_cons {N : ℕ} (p : PauliSpace N) (θ : ℝ)
    (rest : List (PauliSpace N × ℝ)) :
    poprUnitary ((p, θ) :: rest) = poprUnitary rest * pauliRotationCLM p θ := by rfl

@[simp] lemma poprUnitary_append {N : ℕ} (t₁ t₂ : List (PauliSpace N × ℝ)) :
    poprUnitary (t₁ ++ t₂) = poprUnitary t₂ * poprUnitary t₁ := by
  induction t₁ with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨p, θ⟩
    simp [ih, mul_assoc]

/-- One segment of a $\mathrm{PFG}_N$ PoPR synthesis circuit: a Clifford gate list `gates`
transitioning to the current Pauli frame, followed by a single-qubit $Z$-rotation on `wire` with
sign bit `sign` and angle `angle`. -/
structure PoprCircuitStep (N : ℕ) where
  /-- Clifford gates applied before the single-qubit $Z$-rotation. -/
  gates : List (PfgGate N)
  /-- Qubit wire $j_\alpha$ on which the single-qubit $Z_{j_\alpha}$ rotation acts. -/
  wire : Fin N
  /-- Sign bit $s_\alpha \in \mathbb{F}_2$ adjusting the rotation angle by $(-1)^{s_\alpha}$. -/
  sign : ZMod 2
  /-- Rotation angle $\theta_\alpha \in \mathbb{R}$. -/
  angle : ℝ

/-- Bounded linear operator of a unitary `V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N`. -/
noncomputable def unitaryToCLM {N : ℕ} (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) :
    QubitSpace N →L[ℂ] QubitSpace N :=
  V.toLinearIsometry.toContinuousLinearMap

@[simp, grind =] lemma unitaryToCLM_apply {N : ℕ} (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
    (ψ : QubitSpace N) : unitaryToCLM V ψ = V ψ := by rfl

@[simp] lemma unitaryToCLM_one {N : ℕ} :
    unitaryToCLM (1 : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) = 1 := by
  ext ψ x; rfl

@[simp] lemma unitaryToCLM_mul {N : ℕ} (V₁ V₂ : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) :
    unitaryToCLM (V₁ * V₂) = unitaryToCLM V₁ * unitaryToCLM V₂ := by
  ext ψ x; rfl

/-- Sequential circuit operator of `steps : List (PoprCircuitStep N)` prior to the final closing
Clifford segment. -/
noncomputable def poprStepsCLM {N : ℕ} :
    List (PoprCircuitStep N) → (QubitSpace N →L[ℂ] QubitSpace N)
  | [] => 1
  | step :: rest =>
    poprStepsCLM rest *
      (pauliRotationCLM (pauliZ step.wire) ((-1 : ℝ) ^ step.sign.val * step.angle) *
        unitaryToCLM (gateListQubitUnitary step.gates))

@[simp, grind =] lemma poprStepsCLM_nil {N : ℕ} :
    poprStepsCLM ([] : List (PoprCircuitStep N)) = 1 := by rfl

@[simp, grind =] lemma poprStepsCLM_cons {N : ℕ} (step : PoprCircuitStep N)
    (rest : List (PoprCircuitStep N)) :
    poprStepsCLM (step :: rest) =
      poprStepsCLM rest *
        (pauliRotationCLM (pauliZ step.wire) ((-1 : ℝ) ^ step.sign.val * step.angle) *
          unitaryToCLM (gateListQubitUnitary step.gates)) := by rfl

/-- Complete closed-cycle PoPR circuit operator
$V_{B_0, B_M} (\prod_\alpha \exp(-i \frac{(-1)^{s_\alpha} \theta_\alpha}{2} Z_{j_\alpha})
V_{B_\alpha, B_{\alpha-1}})$. -/
noncomputable def poprCircuitCLM {N : ℕ} (steps : List (PoprCircuitStep N))
    (closingGates : List (PfgGate N)) : QubitSpace N →L[ℂ] QubitSpace N :=
  unitaryToCLM (gateListQubitUnitary closingGates) * poprStepsCLM steps

lemma poprCircuitCLM_def {N : ℕ} (steps : List (PoprCircuitStep N))
    (closingGates : List (PfgGate N)) :
    poprCircuitCLM steps closingGates =
      unitaryToCLM (gateListQubitUnitary closingGates) * poprStepsCLM steps := by rfl

/-- Sequence of `(PauliSpace N × ℝ)` rotation targets synthesized along `steps` starting from
frame `B`. -/
@[expose] def synthesizedPoprTerms {N : ℕ} :
    PauliFrame N → List (PoprCircuitStep N) → List (PauliSpace N × ℝ)
  | _, [] => []
  | B, step :: rest =>
    let B' := applyGateList step.gates B
    (B'.s step.wire, step.angle) :: synthesizedPoprTerms B' rest

@[simp, grind =] lemma synthesizedPoprTerms_nil {N : ℕ} (B : PauliFrame N) :
    synthesizedPoprTerms B [] = [] := by rfl

@[simp, grind =] lemma synthesizedPoprTerms_cons {N : ℕ} (B : PauliFrame N)
    (step : PoprCircuitStep N) (rest : List (PoprCircuitStep N)) :
    synthesizedPoprTerms B (step :: rest) =
      ((applyGateList step.gates B).s step.wire, step.angle) ::
        synthesizedPoprTerms (applyGateList step.gates B) rest := by rfl

/-- Concatenation of all Clifford gates in `steps`. -/
@[expose] def poprStepsGates {N : ℕ} : List (PoprCircuitStep N) → List (PfgGate N)
  | [] => []
  | step :: rest => step.gates ++ poprStepsGates rest

@[simp, grind =] lemma poprStepsGates_nil {N : ℕ} :
    poprStepsGates ([] : List (PoprCircuitStep N)) = [] := by rfl

@[simp, grind =] lemma poprStepsGates_cons {N : ℕ} (step : PoprCircuitStep N)
    (rest : List (PoprCircuitStep N)) :
    poprStepsGates (step :: rest) = step.gates ++ poprStepsGates rest := by rfl

private def rawSynthesizedTerms {N : ℕ} :
    PauliFrame N → List (List (PfgGate N) × Fin N × ℝ) → List (PauliSpace N × ℝ)
  | _, [] => []
  | B, (gs, j, θ) :: rs =>
    let B₁ := applyGateList gs B
    (B₁.s j, θ) :: rawSynthesizedTerms B₁ rs

private lemma poprStepsCLM_factor_clifford {N : ℕ} :
    ∀ (rawSteps : List (List (PfgGate N) × Fin N × ℝ))
      (B : PauliFrame N) (W : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N),
      CliffordConj W (frameEquivSymplecticAut N B) →
      ∃ steps : List (PoprCircuitStep N),
        steps.map (fun s ↦ (s.gates, s.wire, s.angle)) = rawSteps ∧
        poprStepsGates steps = (rawSteps.map Prod.fst).flatten ∧
        synthesizedPoprTerms B steps = rawSynthesizedTerms B rawSteps ∧
        poprStepsCLM steps * unitaryToCLM W =
          unitaryToCLM (gateListQubitUnitary (poprStepsGates steps) * W) *
            poprUnitary (synthesizedPoprTerms B steps)
  | [], _, _, _ => ⟨[], rfl, rfl, rfl, by simp [poprStepsGates, synthesizedPoprTerms]⟩
  | (gs, j, θ) :: rs, B, W, hW => by
    let B₁ := applyGateList gs B
    let W₁ := gateListQubitUnitary gs * W
    have hW₁ : CliffordConj W₁ (frameEquivSymplecticAut N B₁) :=
      cliffordConj_gateListQubitUnitary_mul gs hW
    rcases (cliffordConj_def W₁ _).mp hW₁ (pauliZ j) with ⟨s, hs⟩
    have hBj : (frameEquivSymplecticAut N B₁).1 (pauliZ j) = B₁.s j :=
      symplecticAutBetweenFrames_apply_s (originFrame N) B₁ j
    rw [hBj] at hs
    have hrot : pauliRotationCLM (pauliZ j) ((-1 : ℝ) ^ s.val * θ) * unitaryToCLM W₁ =
        unitaryToCLM W₁ * pauliRotationCLM (B₁.s j) θ := by
      ext ψ x
      have hc := conj_pauliRotationCLM W₁ hs θ ψ
      have happ := congrArg W₁ hc
      rw [W₁.apply_symm_apply] at happ
      exact congrFun (congrArg WithLp.ofLp happ) x
    rcases poprStepsCLM_factor_clifford rs B₁ W₁ hW₁ with ⟨restSteps, hmap, hgates, hterms, heq⟩
    let step₀ : PoprCircuitStep N := ⟨gs, j, s, θ⟩
    refine ⟨step₀ :: restSteps, by simp [step₀, hmap], by simp [poprStepsGates, step₀, hgates],
      by simp [synthesizedPoprTerms, rawSynthesizedTerms, step₀, B₁, hterms], ?_⟩
    calc
      poprStepsCLM (step₀ :: restSteps) * unitaryToCLM W
        = poprStepsCLM restSteps *
            (pauliRotationCLM (pauliZ j) ((-1 : ℝ) ^ s.val * θ) * unitaryToCLM W₁) := by
          simp [step₀, W₁, mul_assoc]
      _ = (poprStepsCLM restSteps * unitaryToCLM W₁) * pauliRotationCLM (B₁.s j) θ := by
          rw [hrot, mul_assoc]
      _ = unitaryToCLM (gateListQubitUnitary (poprStepsGates (step₀ :: restSteps)) * W) *
            poprUnitary (synthesizedPoprTerms B (step₀ :: restSteps)) := by
          rw [heq]
          simp [poprStepsGates, synthesizedPoprTerms, step₀, B₁, W₁, mul_assoc]

private lemma cliffordConj_one_originFrame (N : ℕ) :
    CliffordConj (1 : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
      (frameEquivSymplecticAut N (originFrame N)) := by
  have hf0 : frameEquivSymplecticAut N (originFrame N) = 1 :=
    (existsUnique_symplecticAut_smul_eq (originFrame N) (originFrame N)).unique
      (frameEquivSymplecticAut_smul_originFrame _) (one_smul _ _)
  exact hf0 ▸ cliffordConj_one

/-- Closed-cycle PoPR circuit reduction theorem: for any sequence of frame transitions and wire
rotations `rawSteps` starting at `originFrame N` together with `closingGates` returning the frame
walk to `originFrame N`, there exist sign bits on each single-qubit $Z$-rotation, a unique
residual Pauli operator `pRes : PauliSpace N`, and a unit scalar `ω : ℂ` (`‖ω‖ = 1`) such that
the total Clifford cycle unitary equals `ω • pauliUnitary pRes` and the target PoPR unitary equals
`starRingEnd ℂ ω • (pauliHermitianCLM pRes * poprCircuitCLM steps closingGates)`. -/
theorem exists_signs_poprUnitary_eq_residualPauli_mul_circuit {N : ℕ}
    (rawSteps : List (List (PfgGate N) × Fin N × ℝ))
    (closingGates : List (PfgGate N))
    (hcycle : applyGateList ((rawSteps.map Prod.fst).flatten ++ closingGates) (originFrame N) =
      originFrame N) :
    ∃ (steps : List (PoprCircuitStep N)) (pRes : PauliSpace N) (ω : ℂ),
      steps.map (fun s ↦ (s.gates, s.wire, s.angle)) = rawSteps ∧
      ‖ω‖ = 1 ∧
      (∀ ψ : QubitSpace N,
        gateListQubitUnitary (poprStepsGates steps ++ closingGates) ψ =
          ω • pauliHermitianOp pRes ψ) ∧
      poprUnitary (synthesizedPoprTerms (originFrame N) steps) =
        (starRingEnd ℂ ω) • (pauliHermitianCLM pRes * poprCircuitCLM steps closingGates) := by
  rcases poprStepsCLM_factor_clifford rawSteps (originFrame N) 1 (cliffordConj_one_originFrame N)
      with ⟨steps, hmap, hgates, _, hfac⟩
  simp only [unitaryToCLM_one, mul_one] at hfac
  let Wcycle := gateListQubitUnitary (poprStepsGates steps ++ closingGates)
  have hf0 : frameEquivSymplecticAut N (originFrame N) = 1 :=
    (existsUnique_symplecticAut_smul_eq (originFrame N) (originFrame N)).unique
      (frameEquivSymplecticAut_smul_originFrame _) (one_smul _ _)
  have hWcycle_conj : CliffordConj Wcycle 1 := by
    have hc := cliffordConj_gateListQubitUnitary_originFrame (poprStepsGates steps ++ closingGates)
    have hcycle' : applyGateList (poprStepsGates steps ++ closingGates) (originFrame N) =
        originFrame N := by rwa [hgates]
    rwa [hcycle', hf0] at hc
  rcases (existsUnique_pauli_of_cliffordConj_one hWcycle_conj).exists with ⟨⟨pRes, ω⟩, hω, hW_eq⟩
  refine ⟨steps, pRes, ω, hmap, hω, hW_eq, ?_⟩
  have hcircuit : poprCircuitCLM steps closingGates =
      unitaryToCLM Wcycle * poprUnitary (synthesizedPoprTerms (originFrame N) steps) := by
    rw [poprCircuitCLM, hfac, ← mul_assoc, ← unitaryToCLM_mul, ← gateListQubitUnitary_append]
  have hW_clm : unitaryToCLM Wcycle = ω • pauliHermitianCLM pRes := by
    ext ψ x
    exact congrFun (congrArg WithLp.ofLp (hW_eq ψ)) x
  have hω_conj : starRingEnd ℂ ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  rw [hcircuit, hW_clm, smul_mul_assoc, mul_smul_comm, ← mul_assoc, pauliHermitianCLM_mul_self,
    one_mul, smul_smul, hω_conj, one_smul]

private lemma cnot_gateList_css_invariant {N : ℕ} :
    ∀ (gs : List (PfgGate N)) (B : PauliFrame N) (W : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N),
      (∀ g ∈ gs, ∃ i j hij, g = PfgGate.cx i j hij) →
      (∀ k : Fin N, (B.s k).2 = 0 ∧ (B.sTilde k).1 = 0) →
      (∀ k : Fin N, ∀ ψ : QubitSpace N,
        W.symm (pauliHermitianOp (pauliZ k) (W ψ)) = pauliHermitianOp (B.s k) ψ) →
      (∀ k : Fin N, ∀ ψ : QubitSpace N,
        W.symm (pauliHermitianOp (pauliX k) (W ψ)) = pauliHermitianOp (B.sTilde k) ψ) →
      W (ket (fun _ ↦ false)) = ket (fun _ ↦ false) →
      (∀ k : Fin N, ((applyGateList gs B).s k).2 = 0 ∧ ((applyGateList gs B).sTilde k).1 = 0) ∧
      (∀ k : Fin N, ∀ ψ : QubitSpace N,
        (gateListQubitUnitary gs * W).symm
          (pauliHermitianOp (pauliZ k) ((gateListQubitUnitary gs * W) ψ)) =
          pauliHermitianOp ((applyGateList gs B).s k) ψ) ∧
      (∀ k : Fin N, ∀ ψ : QubitSpace N,
        (gateListQubitUnitary gs * W).symm
          (pauliHermitianOp (pauliX k) ((gateListQubitUnitary gs * W) ψ)) =
          pauliHermitianOp ((applyGateList gs B).sTilde k) ψ) ∧
      (gateListQubitUnitary gs * W) (ket (fun _ ↦ false)) = ket (fun _ ↦ false)
  | [], B, W, _, hcss, hZ, hX, hket => by
    refine ⟨hcss, fun k ψ ↦ ?_, fun k ψ ↦ ?_, by simpa using hket⟩
    · simpa using hZ k ψ
    · simpa using hX k ψ
  | g :: rest, B, W, hgs, hcss, hZ, hX, hket => by
    rcases hgs g List.mem_cons_self with ⟨a, b, hab, rfl⟩
    let B₁ := cxGate a b hab B
    let W₁ := cxQubitUnitary a b hab * W
    have hcss₁ : ∀ k : Fin N, (B₁.s k).2 = 0 ∧ (B₁.sTilde k).1 = 0 := fun k ↦ by
      constructor
      · by_cases hkb : k = b
        · subst hkb; simp [B₁, (hcss k).1, (hcss a).1]
        · simp [B₁, hkb, (hcss k).1]
      · by_cases hka : k = a
        · subst hka; simp [B₁, (hcss k).2, (hcss b).2]
        · simp [B₁, hka, (hcss k).2]
    have hZ₁ : ∀ k : Fin N, ∀ ψ : QubitSpace N,
        W₁.symm (pauliHermitianOp (pauliZ k) (W₁ ψ)) = pauliHermitianOp (B₁.s k) ψ := by
      intro k ψ
      change W.symm ((cxQubitUnitary a b hab).symm
        (pauliHermitianOp (pauliZ k) (cxQubitUnitary a b hab (W ψ)))) = _
      rw [cxQubitUnitary_conj_pauliZ]
      have hcxAut : (cxAut a b hab).1 (pauliZ k) = (cxGate a b hab (originFrame N)).s k :=
        symplecticAutBetweenFrames_apply_s (originFrame N) (cxGate a b hab (originFrame N)) k
      rw [hcxAut]
      by_cases hkb : k = b
      · subst hkb
        have hs0 : (cxGate a k hab (originFrame N)).s k = pauliZ k + pauliZ a := by simp
        have hsB : B₁.s k = B.s k + B.s a := by simp [B₁]
        rw [hs0, hsB, pauliHermitianOp_add_of_snd_eq_zero (by simp) (by simp),
          pauliHermitianOp_add_of_snd_eq_zero (hcss k).1 (hcss a).1,
          ← W.apply_symm_apply (pauliHermitianOp (pauliZ a) (W ψ)), hZ k, hZ a]
      · have hs0 : (cxGate a b hab (originFrame N)).s k = pauliZ k := by simp [hkb]
        have hsB : B₁.s k = B.s k := by simp [B₁, hkb]
        rw [hs0, hsB, hZ k]
    have hX₁ : ∀ k : Fin N, ∀ ψ : QubitSpace N,
        W₁.symm (pauliHermitianOp (pauliX k) (W₁ ψ)) = pauliHermitianOp (B₁.sTilde k) ψ := by
      intro k ψ
      change W.symm ((cxQubitUnitary a b hab).symm
        (pauliHermitianOp (pauliX k) (cxQubitUnitary a b hab (W ψ)))) = _
      rw [cxQubitUnitary_conj_pauliX]
      have hcxAut : (cxAut a b hab).1 (pauliX k) = (cxGate a b hab (originFrame N)).sTilde k :=
        symplecticAutBetweenFrames_apply_sTilde (originFrame N) (cxGate a b hab (originFrame N)) k
      rw [hcxAut]
      by_cases hka : k = a
      · subst hka
        have hT0 : (cxGate k b hab (originFrame N)).sTilde k = pauliX k + pauliX b := by simp
        have hTB : B₁.sTilde k = B.sTilde k + B.sTilde b := by simp [B₁]
        rw [hT0, hTB, pauliHermitianOp_add_of_fst_eq_zero (by simp) (by simp),
          pauliHermitianOp_add_of_fst_eq_zero (hcss k).2 (hcss b).2,
          ← W.apply_symm_apply (pauliHermitianOp (pauliX b) (W ψ)), hX k, hX b]
      · have hT0 : (cxGate a b hab (originFrame N)).sTilde k = pauliX k := by simp [hka]
        have hTB : B₁.sTilde k = B.sTilde k := by simp [B₁, hka]
        rw [hT0, hTB, hX k]
    have hket₁ : W₁ (ket (fun _ ↦ false)) = ket (fun _ ↦ false) := by
      change cxQubitUnitary a b hab (W (ket (fun _ ↦ false))) = _
      rw [hket, cxQubitUnitary_ket_false]
    have hrest := cnot_gateList_css_invariant rest B₁ W₁
      (fun x hx ↦ hgs x (List.mem_cons_of_mem _ hx)) hcss₁ hZ₁ hX₁ hket₁
    simpa only [applyGateList_cons, PfgGate.apply_cx, gateListQubitUnitary_cons,
      PfgGate.toQubitUnitary_cx, mul_assoc] using hrest

/-- Every closed CNOT cycle returning `originFrame N` to `originFrame N` realizes the exact
identity unitary `1` on `QubitSpace N` (zero residual Pauli and global phase $1$). -/
theorem gateListQubitUnitary_eq_one_of_cnot_cycle {N : ℕ} (gates : List (PfgGate N))
    (hcnot : ∀ g ∈ gates, ∃ i j hij, g = PfgGate.cx i j hij)
    (hcycle : applyGateList gates (originFrame N) = originFrame N) :
    gateListQubitUnitary gates = 1 := by
  have hinv := cnot_gateList_css_invariant gates (originFrame N) 1 hcnot
    (fun k ↦ by simp) (fun k ψ ↦ rfl) (fun k ψ ↦ rfl) rfl
  simp only [mul_one, hcycle] at hinv
  rcases hinv with ⟨_, hZ, hX, hket⟩
  let W := gateListQubitUnitary gates
  have hcommZ : ∀ i : Fin N, ∀ ψ : QubitSpace N, W (pauliZOp i ψ) = pauliZOp i (W ψ) := by
    intro i ψ
    have h1 := congrArg W (hZ i ψ)
    rw [W.apply_symm_apply] at h1
    simpa [W] using h1.symm
  have hcommX : ∀ i : Fin N, ∀ ψ : QubitSpace N, W (pauliXOp i ψ) = pauliXOp i (W ψ) := by
    intro i ψ
    have h1 := congrArg W (hX i ψ)
    rw [W.apply_symm_apply] at h1
    simpa [W] using h1.symm
  rcases exists_unit_smul_of_commute_pauliZ_pauliX W hcommZ hcommX with ⟨ω, _, hW⟩
  have hω1 : ω = 1 := by
    have h0 := hW (ket (fun _ ↦ false))
    rw [hket] at h0
    have hne := ket_ne_zero (fun _ : Fin N ↦ false)
    exact smul_left_injective ℂ hne (by simpa using h0.symm)
  exact LinearIsometryEquiv.ext fun ψ ↦ by simpa [hω1] using hW ψ

/-- Exact sign-free PoPR synthesis theorem for pure-CNOT cycles: when every step uses only CNOT
gates with `sign = 0` and the total CNOT walk closes back at `originFrame N`, the circuit operator
`poprCircuitCLM steps closingGates` equals
`poprUnitary (synthesizedPoprTerms (originFrame N) steps)` with zero residual Pauli and unit
phase. -/
theorem poprUnitary_eq_poprCircuitCLM_of_cnot_cycle {N : ℕ}
    (steps : List (PoprCircuitStep N)) (closingGates : List (PfgGate N))
    (hsigns : ∀ s ∈ steps, s.sign = 0)
    (hcnotSteps : ∀ s ∈ steps, ∀ g ∈ s.gates, ∃ i j hij, g = PfgGate.cx i j hij)
    (hcnotClose : ∀ g ∈ closingGates, ∃ i j hij, g = PfgGate.cx i j hij)
    (hcycle : applyGateList (poprStepsGates steps ++ closingGates) (originFrame N) =
      originFrame N) :
    poprCircuitCLM steps closingGates =
      poprUnitary (synthesizedPoprTerms (originFrame N) steps) := by
  have hsteps_fac : ∀ (st : List (PoprCircuitStep N)) (B : PauliFrame N)
      (W : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N),
      (∀ s ∈ st, s.sign = 0) →
      (∀ s ∈ st, ∀ g ∈ s.gates, ∃ i j hij, g = PfgGate.cx i j hij) →
      (∀ k : Fin N, (B.s k).2 = 0 ∧ (B.sTilde k).1 = 0) →
      (∀ k : Fin N, ∀ ψ : QubitSpace N,
        W.symm (pauliHermitianOp (pauliZ k) (W ψ)) = pauliHermitianOp (B.s k) ψ) →
      (∀ k : Fin N, ∀ ψ : QubitSpace N,
        W.symm (pauliHermitianOp (pauliX k) (W ψ)) = pauliHermitianOp (B.sTilde k) ψ) →
      W (ket (fun _ ↦ false)) = ket (fun _ ↦ false) →
      poprStepsCLM st * unitaryToCLM W =
        unitaryToCLM (gateListQubitUnitary (poprStepsGates st) * W) *
          poprUnitary (synthesizedPoprTerms B st) := by
    intro st
    induction st with
    | nil => intro B W _ _ _ _ _ _; simp [poprStepsGates, synthesizedPoprTerms]
    | cons s₀ rest ih =>
      intro B W hsg hcn hcss hZ hX hket
      have hs₀_sign : s₀.sign = 0 := hsg s₀ List.mem_cons_self
      have hs₀_cnot := hcn s₀ List.mem_cons_self
      rcases cnot_gateList_css_invariant s₀.gates B W hs₀_cnot hcss hZ hX hket with
        ⟨hcss₁, hZ₁, hX₁, hket₁⟩
      let B₁ := applyGateList s₀.gates B
      let W₁ := gateListQubitUnitary s₀.gates * W
      have hZ₁_zero : ∀ ψ : QubitSpace N,
          W₁.symm (pauliHermitianOp (pauliZ s₀.wire) (W₁ ψ)) =
            ((-1 : ℂ) ^ (0 : ZMod 2).val) • pauliHermitianOp (B₁.s s₀.wire) ψ := fun ψ ↦ by
        simp only [ZMod.val_zero, pow_zero, one_smul]
        exact hZ₁ s₀.wire ψ
      have hrot : pauliRotationCLM (pauliZ s₀.wire) ((-1 : ℝ) ^ s₀.sign.val * s₀.angle) *
          unitaryToCLM W₁ = unitaryToCLM W₁ * pauliRotationCLM (B₁.s s₀.wire) s₀.angle := by
        rw [hs₀_sign]
        ext ψ x
        have hc := conj_pauliRotationCLM W₁ hZ₁_zero s₀.angle ψ
        have happ := congrArg W₁ hc
        rw [W₁.apply_symm_apply] at happ
        exact congrFun (congrArg WithLp.ofLp happ) x
      have hrest := ih B₁ W₁ (fun x hx ↦ hsg x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hcn x (List.mem_cons_of_mem _ hx)) hcss₁ hZ₁ hX₁ hket₁
      calc
        poprStepsCLM (s₀ :: rest) * unitaryToCLM W
          = poprStepsCLM rest *
              (pauliRotationCLM (pauliZ s₀.wire) ((-1 : ℝ) ^ s₀.sign.val * s₀.angle) *
                unitaryToCLM W₁) := by
            simp [W₁, mul_assoc]
        _ = (poprStepsCLM rest * unitaryToCLM W₁) *
              pauliRotationCLM (B₁.s s₀.wire) s₀.angle := by
            rw [hrot, mul_assoc]
        _ = unitaryToCLM (gateListQubitUnitary (poprStepsGates (s₀ :: rest)) * W) *
              poprUnitary (synthesizedPoprTerms B (s₀ :: rest)) := by
            rw [hrest]
            simp [poprStepsGates, synthesizedPoprTerms, B₁, W₁, mul_assoc]
  have hfac := hsteps_fac steps (originFrame N) 1 hsigns hcnotSteps
    (fun k ↦ by simp) (fun k ψ ↦ rfl) (fun k ψ ↦ rfl) rfl
  simp only [unitaryToCLM_one, mul_one] at hfac
  have hcnotAll : ∀ g ∈ poprStepsGates steps ++ closingGates,
      ∃ i j hij, g = PfgGate.cx i j hij := by
    have hsteps_cnot : ∀ st : List (PoprCircuitStep N),
        (∀ s ∈ st, ∀ g ∈ s.gates, ∃ i j hij, g = PfgGate.cx i j hij) →
        ∀ g ∈ poprStepsGates st, ∃ i j hij, g = PfgGate.cx i j hij := by
      intro st
      induction st with
      | nil => intro _ g hg; cases hg
      | cons s₀ rs ih =>
        intro h g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact h s₀ List.mem_cons_self g h1
        · exact ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) g h2
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hsteps_cnot steps hcnotSteps g h1
    · exact hcnotClose g h2
  have hW1 := gateListQubitUnitary_eq_one_of_cnot_cycle _ hcnotAll hcycle
  rw [poprCircuitCLM, hfac, ← mul_assoc, ← unitaryToCLM_mul, ← gateListQubitUnitary_append,
    hW1, unitaryToCLM_one, one_mul]

/-! ### 2. Multi-Qubit Pauli Hamiltonians and Exact Commuting Exponential Factorization -/

/-- Multi-qubit Hamiltonian expanded in the Hermitian Pauli operator basis:
$H = \sum_{(p, \theta) \in \mathrm{terms}} \theta\,P_p$. -/
noncomputable def pauliHamiltonianCLM {N : ℕ} :
    List (PauliSpace N × ℝ) → (QubitSpace N →L[ℂ] QubitSpace N)
  | [] => 0
  | (p, θ) :: rest => (θ : ℂ) • pauliHermitianCLM p + pauliHamiltonianCLM rest

@[simp, grind =] lemma pauliHamiltonianCLM_nil {N : ℕ} :
    pauliHamiltonianCLM ([] : List (PauliSpace N × ℝ)) = 0 := by rfl

@[simp, grind =] lemma pauliHamiltonianCLM_cons {N : ℕ} (p : PauliSpace N) (θ : ℝ)
    (rest : List (PauliSpace N × ℝ)) :
    pauliHamiltonianCLM ((p, θ) :: rest) =
      (θ : ℂ) • pauliHermitianCLM p + pauliHamiltonianCLM rest := by rfl

/-- Exact time-evolution factorization for mutually commuting Pauli Hamiltonians: when all Pauli
axes in `terms` have vanishing pairwise symplectic form, the Banach-algebra time-evolution unitary
$\exp(-i T H)$ equals `poprUnitary (terms.map fun t ↦ (t.1, 2 * T * t.2))`. -/
theorem exp_pauliHamiltonianCLM_eq_poprUnitary {N : ℕ}
    (terms : List (PauliSpace N × ℝ)) (T : ℝ)
    (hcomm : ∀ t₁ ∈ terms, ∀ t₂ ∈ terms, symplecticForm t₁.1 t₂.1 = 0) :
    NormedSpace.exp ((-Complex.I * (T : ℂ)) • pauliHamiltonianCLM terms) =
      poprUnitary (terms.map fun t ↦ (t.1, 2 * T * t.2)) := by
  induction terms with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨p, θ⟩
    have hcomm_rest : ∀ t₁ ∈ rest, ∀ t₂ ∈ rest, symplecticForm t₁.1 t₂.1 = 0 :=
      fun t₁ h1 t₂ h2 ↦ hcomm t₁ (List.mem_cons_of_mem _ h1) t₂ (List.mem_cons_of_mem _ h2)
    have hcomm_head_sum : Commute ((-Complex.I * (T : ℂ)) • pauliHamiltonianCLM rest)
        ((-Complex.I * (T : ℂ)) • ((θ : ℂ) • pauliHermitianCLM p)) := by
      suffices ∀ rs : List (PauliSpace N × ℝ),
          (∀ t ∈ rs, symplecticForm t.1 p = 0) →
          Commute (pauliHamiltonianCLM rs) (pauliHermitianCLM p) from
        (this rest fun t ht ↦
          hcomm t (List.mem_cons_of_mem _ ht) (p, θ) List.mem_cons_self).smul_left _
          |>.smul_right _ |>.smul_right _
      intro rs
      induction rs with
      | nil => intro _; simp [Commute, SemiconjBy]
      | cons b rs' ih' =>
        rcases b with ⟨q, φ⟩
        intro hrs
        have hqp : symplecticForm q p = 0 := hrs (q, φ) List.mem_cons_self
        have hPq : Commute (pauliHermitianCLM q) (pauliHermitianCLM p) := by
          change pauliHermitianCLM q * pauliHermitianCLM p =
            pauliHermitianCLM p * pauliHermitianCLM q
          rw [pauliHermitianCLM_mul_comm, hqp, ZMod.val_zero, pow_zero, one_smul]
        exact (hPq.smul_left (φ : ℂ)).add_left
          (ih' fun t ht ↦ hrs t (List.mem_cons_of_mem _ ht))
    have hterm_eq : (-Complex.I * (T : ℂ)) • ((θ : ℂ) • pauliHermitianCLM p) =
        (-Complex.I * (((2 * T * θ : ℝ) : ℂ) / 2)) • pauliHermitianCLM p := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have hsplit : (-Complex.I * (T : ℂ)) • pauliHamiltonianCLM ((p, θ) :: rest) =
        (-Complex.I * (T : ℂ)) • pauliHamiltonianCLM rest +
          (-Complex.I * (((2 * T * θ : ℝ) : ℂ) / 2)) • pauliHermitianCLM p := by
      rw [pauliHamiltonianCLM_cons, smul_add, add_comm, hterm_eq]
    rw [hsplit, exp_add_of_commute_clm (hterm_eq ▸ hcomm_head_sum),
      ih hcomm_rest, List.map_cons, poprUnitary_cons, pauliRotationCLM_def]

/-! ### 3. General Clifford+$R_Z$ to PoPR Conversion and Signed Pauli Frame Realization -/

/-- Elementary gate in the universal $\mathrm{Clifford} + R_Z$ gate set on $N$ qubits: either a
$\mathrm{PFG}_N$ Clifford generator `g : PfgGate N` or a single-qubit $Z$-rotation
$R_Z(\theta) = \exp(-i \frac{\theta}{2} Z_j)$ on `wire : Fin N`. -/
inductive CliffordRzGate (N : ℕ) : Type
  | clifford (g : PfgGate N) : CliffordRzGate N
  | rz (wire : Fin N) (angle : ℝ) : CliffordRzGate N

/-- Sequential unitary operator on `QubitSpace N` executed along a $\mathrm{Clifford} + R_Z$
circuit `circuit : List (CliffordRzGate N)` (`g` acts first, followed by `rest`). -/
noncomputable def cliffordRzCircuitCLM {N : ℕ} :
    List (CliffordRzGate N) → (QubitSpace N →L[ℂ] QubitSpace N)
  | [] => 1
  | .clifford g :: rest =>
    cliffordRzCircuitCLM rest * unitaryToCLM g.toQubitUnitary
  | .rz j θ :: rest =>
    cliffordRzCircuitCLM rest * pauliRotationCLM (pauliZ j) θ

@[simp, grind =] lemma cliffordRzCircuitCLM_nil {N : ℕ} :
    cliffordRzCircuitCLM ([] : List (CliffordRzGate N)) = 1 := by rfl

@[simp, grind =] lemma cliffordRzCircuitCLM_cons_clifford {N : ℕ} (g : PfgGate N)
    (rest : List (CliffordRzGate N)) :
    cliffordRzCircuitCLM (.clifford g :: rest) =
      cliffordRzCircuitCLM rest * unitaryToCLM g.toQubitUnitary := by rfl

@[simp, grind =] lemma cliffordRzCircuitCLM_cons_rz {N : ℕ} (j : Fin N) (θ : ℝ)
    (rest : List (CliffordRzGate N)) :
    cliffordRzCircuitCLM (.rz j θ :: rest) =
      cliffordRzCircuitCLM rest * pauliRotationCLM (pauliZ j) θ := by rfl

@[simp] lemma cliffordRzCircuitCLM_append {N : ℕ} (c₁ c₂ : List (CliffordRzGate N)) :
    cliffordRzCircuitCLM (c₁ ++ c₂) = cliffordRzCircuitCLM c₂ * cliffordRzCircuitCLM c₁ := by
  induction c₁ with
  | nil => simp
  | cons g rest ih =>
    cases g <;> simp [ih, mul_assoc]

/-- Ordered list of all Clifford generators appearing in a $\mathrm{Clifford} + R_Z$ circuit. -/
@[expose] def cliffordRzCliffordGates {N : ℕ} : List (CliffordRzGate N) → List (PfgGate N) :=
  List.filterMap fun g ↦ match g with | .clifford c => some c | .rz _ _ => none

@[simp, grind =] lemma cliffordRzCliffordGates_nil {N : ℕ} :
    cliffordRzCliffordGates ([] : List (CliffordRzGate N)) = [] := by rfl

@[simp, grind =] lemma cliffordRzCliffordGates_cons_clifford {N : ℕ} (g : PfgGate N)
    (rest : List (CliffordRzGate N)) :
    cliffordRzCliffordGates (.clifford g :: rest) = g :: cliffordRzCliffordGates rest := by rfl

@[simp, grind =] lemma cliffordRzCliffordGates_cons_rz {N : ℕ} (j : Fin N) (θ : ℝ)
    (rest : List (CliffordRzGate N)) :
    cliffordRzCliffordGates (.rz j θ :: rest) = cliffordRzCliffordGates rest := by rfl

@[simp] lemma cliffordRzCliffordGates_append {N : ℕ} (c₁ c₂ : List (CliffordRzGate N)) :
    cliffordRzCliffordGates (c₁ ++ c₂) =
      cliffordRzCliffordGates c₁ ++ cliffordRzCliffordGates c₂ := by
  induction c₁ with
  | nil => rfl
  | cons g rest ih =>
    cases g <;> simp [ih]

/-- Ordered list of `(wire, angle)` pairs of all $R_Z$ rotations appearing in a
$\mathrm{Clifford} + R_Z$ circuit. -/
@[expose] def cliffordRzRotations {N : ℕ} : List (CliffordRzGate N) → List (Fin N × ℝ) :=
  List.filterMap fun g ↦ match g with | .clifford _ => none | .rz j θ => some (j, θ)

@[simp, grind =] lemma cliffordRzRotations_nil {N : ℕ} :
    cliffordRzRotations ([] : List (CliffordRzGate N)) = [] := by rfl

@[simp, grind =] lemma cliffordRzRotations_cons_clifford {N : ℕ} (g : PfgGate N)
    (rest : List (CliffordRzGate N)) :
    cliffordRzRotations (.clifford g :: rest) = cliffordRzRotations rest := by rfl

@[simp, grind =] lemma cliffordRzRotations_cons_rz {N : ℕ} (j : Fin N) (θ : ℝ)
    (rest : List (CliffordRzGate N)) :
    cliffordRzRotations (.rz j θ :: rest) = (j, θ) :: cliffordRzRotations rest := by rfl

@[simp] lemma cliffordRzRotations_append {N : ℕ} (c₁ c₂ : List (CliffordRzGate N)) :
    cliffordRzRotations (c₁ ++ c₂) = cliffordRzRotations c₁ ++ cliffordRzRotations c₂ := by
  induction c₁ with
  | nil => rfl
  | cons g rest ih =>
    cases g <;> simp [ih]

/-- Heisenberg realization of a signed Pauli frame $\underline{B}$ by a Clifford unitary $V$
(Eq. 12): $V^\dagger Z_i V = (-1)^{\mathrm{sgn}(\underline{s}_i)} P_{s_i}$ and
$V^\dagger X_i V = (-1)^{\mathrm{sgn}(\underline{\tilde{s}}_i)} P_{\tilde{s}_i}$ for all
$i : \mathrm{Fin}\,N$. -/
def RealizesSignedFrame {N : ℕ} (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
    (B : SignedPauliFrame N) : Prop :=
  (∀ i : Fin N, ∀ ψ : QubitSpace N,
    V.symm (pauliHermitianOp (pauliZ i) (V ψ)) =
      ((-1 : ℂ) ^ (B.signS i).val) • pauliHermitianOp (B.frame.s i) ψ) ∧
  (∀ i : Fin N, ∀ ψ : QubitSpace N,
    V.symm (pauliHermitianOp (pauliX i) (V ψ)) =
      ((-1 : ℂ) ^ (B.signSTilde i).val) • pauliHermitianOp (B.frame.sTilde i) ψ)

lemma realizesSignedFrame_def {N : ℕ} (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
    (B : SignedPauliFrame N) :
    RealizesSignedFrame V B ↔
      (∀ i : Fin N, ∀ ψ : QubitSpace N,
        V.symm (pauliHermitianOp (pauliZ i) (V ψ)) =
          ((-1 : ℂ) ^ (B.signS i).val) • pauliHermitianOp (B.frame.s i) ψ) ∧
      (∀ i : Fin N, ∀ ψ : QubitSpace N,
        V.symm (pauliHermitianOp (pauliX i) (V ψ)) =
          ((-1 : ℂ) ^ (B.signSTilde i).val) • pauliHermitianOp (B.frame.sTilde i) ψ) :=
  Iff.rfl

/-- Every unitary `V` realizing a signed Pauli frame `B` satisfies
`CliffordConj V (frameEquivSymplecticAut N B.frame)`. -/
theorem realizesSignedFrame_cliffordConj {N : ℕ} {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    {B : SignedPauliFrame N} (hV : RealizesSignedFrame V B) :
    CliffordConj V (frameEquivSymplecticAut N B.frame) := by
  refine cliffordConj_of_pauliZ_pauliX (fun i ↦ ?_) (fun i ↦ ?_)
  · refine ⟨B.signS i, fun ψ ↦ ?_⟩
    have hBs : (frameEquivSymplecticAut N B.frame).1 (pauliZ i) = B.frame.s i :=
      symplecticAutBetweenFrames_apply_s (originFrame N) B.frame i
    rw [hBs]
    exact hV.1 i ψ
  · refine ⟨B.signSTilde i, fun ψ ↦ ?_⟩
    have hBT : (frameEquivSymplecticAut N B.frame).1 (pauliX i) = B.frame.sTilde i :=
      symplecticAutBetweenFrames_apply_sTilde (originFrame N) B.frame i
    rw [hBT]
    exact hV.2 i ψ

/-- If `V` realizes the unsigned frame `⟨B.frame, 0, 0⟩`, then `V * pauliUnitary (residualPauli B)`
realizes the signed Pauli frame `B` (Eqs. 12–13). -/
theorem realizesSignedFrame_mul_residualPauli {N : ℕ}
    {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N} {B : SignedPauliFrame N}
    (hV : RealizesSignedFrame V ⟨B.frame, fun _ ↦ 0, fun _ ↦ 0⟩) :
    RealizesSignedFrame (V * pauliUnitary (residualPauli B)) B := by
  have hZ : ∀ i : Fin N, ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp (pauliZ i) (V ψ)) = pauliHermitianOp (B.frame.s i) ψ := fun i ψ ↦ by
    have hi := hV.1 i ψ
    simpa only [ZMod.val_zero, pow_zero, one_smul] using hi
  have hX : ∀ i : Fin N, ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp (pauliX i) (V ψ)) =
        pauliHermitianOp (B.frame.sTilde i) ψ := fun i ψ ↦ by
    have hi := hV.2 i ψ
    simpa only [ZMod.val_zero, pow_zero, one_smul] using hi
  exact ⟨signedFrame_conj_pauliZ B V hZ, signedFrame_conj_pauliX B V hX⟩

/-- Every Clifford unitary `V` implementing `frameEquivSymplecticAut N F` realizes a signed Pauli
frame with underlying frame `F`. -/
private lemma exists_realizesSignedFrame_of_cliffordConj {N : ℕ}
    {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N} {F : PauliFrame N}
    (hV : CliffordConj V (frameEquivSymplecticAut N F)) :
    ∃ B : SignedPauliFrame N, B.frame = F ∧ RealizesSignedFrame V B := by
  have hZ : ∀ i : Fin N, ∃ s : ZMod 2, ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp (pauliZ i) (V ψ)) =
        ((-1 : ℂ) ^ s.val) • pauliHermitianOp (F.s i) ψ := fun i ↦ by
    rcases (cliffordConj_def V _).mp hV (pauliZ i) with ⟨s, hs⟩
    have hFs : (frameEquivSymplecticAut N F).1 (pauliZ i) = F.s i :=
      symplecticAutBetweenFrames_apply_s (originFrame N) F i
    exact ⟨s, fun ψ ↦ by simpa [hFs] using hs ψ⟩
  have hX : ∀ i : Fin N, ∃ s : ZMod 2, ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp (pauliX i) (V ψ)) =
        ((-1 : ℂ) ^ s.val) • pauliHermitianOp (F.sTilde i) ψ := fun i ↦ by
    rcases (cliffordConj_def V _).mp hV (pauliX i) with ⟨s, hs⟩
    have hFT : (frameEquivSymplecticAut N F).1 (pauliX i) = F.sTilde i :=
      symplecticAutBetweenFrames_apply_sTilde (originFrame N) F i
    exact ⟨s, fun ψ ↦ by simpa [hFT] using hs ψ⟩
  obtain ⟨sZ, hsZ⟩ := Classical.axiomOfChoice hZ
  obtain ⟨sX, hsX⟩ := Classical.axiomOfChoice hX
  exact ⟨⟨F, sZ, sX⟩, rfl, hsZ, hsX⟩

/-- Phase uniqueness of signed Pauli frame realization (Eq. 12): any two Clifford unitaries
`V₁` and `V₂` realizing the same `SignedPauliFrame N` differ solely by a global unit-modulus scalar
phase `ω : ℂ` (`‖ω‖ = 1`). -/
theorem realizesSignedFrame_unique {N : ℕ} {V₁ V₂ : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    {B : SignedPauliFrame N} (h₁ : RealizesSignedFrame V₁ B) (h₂ : RealizesSignedFrame V₂ B) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ ψ : QubitSpace N, V₂ ψ = ω • V₁ ψ := by
  have hc₁ : CliffordConj V₁ (frameEquivSymplecticAut N B.frame) :=
    realizesSignedFrame_cliffordConj h₁
  have hc₂ : CliffordConj V₂ (frameEquivSymplecticAut N B.frame) :=
    realizesSignedFrame_cliffordConj h₂
  rcases (cliffordConj_same_iff_exists_pauli hc₁).mp hc₂ with ⟨r, ω, hω, hV₂⟩
  have hω_conj : starRingEnd ℂ ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  have hV₂_symm : ∀ ψ : QubitSpace N,
      V₂.symm ψ = starRingEnd ℂ ω • pauliHermitianOp r (V₁.symm ψ) := fun ψ ↦ by
    apply V₂.injective
    rw [V₂.apply_symm_apply, hV₂, map_smul, pauliHermitianOp_apply_pauliHermitianOp,
      map_smul, V₁.apply_symm_apply, smul_smul, mul_comm, hω_conj, one_smul]
  have hr_conj : ∀ (p : PauliSpace N) (ψ : QubitSpace N),
      V₂.symm (pauliHermitianOp p (V₂ ψ)) =
        (V₁ * pauliUnitary r).symm (pauliHermitianOp p ((V₁ * pauliUnitary r) ψ)) := by
    intro p ψ
    have hL : (V₁ * pauliUnitary r) ψ = V₁ (pauliHermitianOp r ψ) :=
      congrArg V₁ (pauliUnitary_apply r ψ)
    have hR : ∀ φ : QubitSpace N,
        (V₁ * pauliUnitary r).symm φ = pauliHermitianOp r (V₁.symm φ) := by
      intro φ
      apply (V₁ * pauliUnitary r).injective
      rw [(V₁ * pauliUnitary r).apply_symm_apply]
      calc
        φ = V₁ (V₁.symm φ) := (V₁.apply_symm_apply φ).symm
        _ = V₁ (pauliUnitary r (pauliHermitianOp r (V₁.symm φ))) := by
            rw [pauliUnitary_apply, pauliHermitianOp_apply_pauliHermitianOp]
        _ = (V₁ * pauliUnitary r) (pauliHermitianOp r (V₁.symm φ)) := rfl
    rw [hL, hR, hV₂ ψ, map_smul, hV₂_symm, map_smul, map_smul, smul_smul, hω_conj, one_smul]
  have hzmod : ∀ z : ZMod 2, (-1 : ℂ) ^ z.val = 1 → z = 0 := by
    intro z hz
    rcases (by fin_cases z <;> [left; right] <;> rfl : z = 0 ∨ z = 1) with rfl | rfl
    · rfl
    · have hv : (1 : ZMod 2).val = 1 := by decide
      rw [hv] at hz
      norm_num at hz
  have hsympZ : ∀ i : Fin N,
      symplecticForm (pauliZ i) ((frameEquivSymplecticAut N B.frame)⁻¹.1 r) = 0 := by
    intro i
    let x₀ : Fin N → Bool := fun _ ↦ false
    have hmul := conj_mul_pauliUnitary hc₁ (pauliZ i) r (ket x₀)
    rw [← hr_conj (pauliZ i) (ket x₀), h₂.1 i (ket x₀), h₁.1 i (ket x₀), smul_smul] at hmul
    have hp_ne : pauliHermitianOp (B.frame.s i) (ket x₀) ≠ 0 := by
      intro h0
      have hn := congrArg norm h0
      simp [norm_ket] at hn
    have hpow : (-1 : ℂ) ^ (B.signS i).val =
        (-1 : ℂ) ^ (symplecticForm (pauliZ i)
            ((frameEquivSymplecticAut N B.frame)⁻¹.1 r)).val *
          (-1 : ℂ) ^ (B.signS i).val :=
      smul_left_injective ℂ hp_ne hmul
    have hpow1 : (-1 : ℂ) ^ (symplecticForm (pauliZ i)
        ((frameEquivSymplecticAut N B.frame)⁻¹.1 r)).val = 1 := by
      have hc : (-1 : ℂ) ^ (B.signS i).val ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_left_cancel₀ hc (by simpa using hpow.symm)
    exact hzmod _ hpow1
  have hsympX : ∀ i : Fin N,
      symplecticForm (pauliX i) ((frameEquivSymplecticAut N B.frame)⁻¹.1 r) = 0 := by
    intro i
    let x₀ : Fin N → Bool := fun _ ↦ false
    have hmul := conj_mul_pauliUnitary hc₁ (pauliX i) r (ket x₀)
    rw [← hr_conj (pauliX i) (ket x₀), h₂.2 i (ket x₀), h₁.2 i (ket x₀), smul_smul] at hmul
    have hp_ne : pauliHermitianOp (B.frame.sTilde i) (ket x₀) ≠ 0 := by
      intro h0
      have hn := congrArg norm h0
      simp [norm_ket] at hn
    have hpow : (-1 : ℂ) ^ (B.signSTilde i).val =
        (-1 : ℂ) ^ (symplecticForm (pauliX i)
            ((frameEquivSymplecticAut N B.frame)⁻¹.1 r)).val *
          (-1 : ℂ) ^ (B.signSTilde i).val :=
      smul_left_injective ℂ hp_ne hmul
    have hpow1 : (-1 : ℂ) ^ (symplecticForm (pauliX i)
        ((frameEquivSymplecticAut N B.frame)⁻¹.1 r)).val = 1 := by
      have hc : (-1 : ℂ) ^ (B.signSTilde i).val ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_left_cancel₀ hc (by simpa using hpow.symm)
    exact hzmod _ hpow1
  have hr_inv0 : (frameEquivSymplecticAut N B.frame)⁻¹.1 r = 0 := by
    rw [pauli_eq_sum_frame_expansion (originFrame N)
      ((frameEquivSymplecticAut N B.frame)⁻¹.1 r)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [originFrame_s, originFrame_sTilde, hsympZ i, hsympX i, zero_smul, add_zero]
  have hr0 : r = 0 := by
    have hmul : ((frameEquivSymplecticAut N B.frame) *
        (frameEquivSymplecticAut N B.frame)⁻¹).1 r = r := by
      rw [mul_inv_cancel]
      rfl
    rw [← hmul]
    change (frameEquivSymplecticAut N B.frame).1
      ((frameEquivSymplecticAut N B.frame)⁻¹.1 r) = 0
    rw [hr_inv0, map_zero]
  refine ⟨ω, hω, fun ψ ↦ ?_⟩
  simpa [hr0] using hV₂ ψ

/-- Existence of an unsigned Clifford unitary realizing any target `PauliFrame N` with all `+1`
signs. -/
theorem exists_unsigned_realizesSignedFrame {N : ℕ} (F : PauliFrame N) :
    ∃ V₀ : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N,
      RealizesSignedFrame V₀ ⟨F, fun _ ↦ 0, fun _ ↦ 0⟩ := by
  rcases exists_gateList_applyGateList_eq (originFrame N) F with ⟨gates, hgates⟩
  have hc : CliffordConj (gateListQubitUnitary gates) (frameEquivSymplecticAut N F) := by
    rw [← hgates]
    exact cliffordConj_gateListQubitUnitary_originFrame gates
  rcases exists_realizesSignedFrame_of_cliffordConj hc with ⟨B, rfl, hB⟩
  let V₀ := gateListQubitUnitary gates * pauliUnitary (residualPauli B)
  have hL : ∀ ψ : QubitSpace N,
      V₀ ψ = gateListQubitUnitary gates (pauliHermitianOp (residualPauli B) ψ) := fun ψ ↦
    congrArg (gateListQubitUnitary gates) (pauliUnitary_apply (residualPauli B) ψ)
  have hR : ∀ φ : QubitSpace N,
      V₀.symm φ = pauliHermitianOp (residualPauli B) ((gateListQubitUnitary gates).symm φ) := by
    intro φ
    apply V₀.injective
    rw [V₀.apply_symm_apply]
    calc
      φ = gateListQubitUnitary gates ((gateListQubitUnitary gates).symm φ) :=
          ((gateListQubitUnitary gates).apply_symm_apply φ).symm
      _ = gateListQubitUnitary gates
            (pauliUnitary (residualPauli B)
              (pauliHermitianOp (residualPauli B) ((gateListQubitUnitary gates).symm φ))) := by
          rw [pauliUnitary_apply, pauliHermitianOp_apply_pauliHermitianOp]
      _ = V₀ (pauliHermitianOp (residualPauli B) ((gateListQubitUnitary gates).symm φ)) := rfl
  refine ⟨V₀, fun i ψ ↦ ?_, fun i ψ ↦ ?_⟩
  · have hZ := hB.1 i (pauliHermitianOp (residualPauli B) ψ)
    have hres := DFunLike.congr_fun (pauliHermitianOp_conj_s_residualPauli B i) ψ
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hres
    rw [hL, hR, hZ, map_smul, hres, smul_smul, neg_one_pow_zmod_mul, CharTwo.add_self_eq_zero,
      ZMod.val_zero, pow_zero, one_smul]
  · have hX := hB.2 i (pauliHermitianOp (residualPauli B) ψ)
    have hres := DFunLike.congr_fun (pauliHermitianOp_conj_sTilde_residualPauli B i) ψ
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hres
    rw [hL, hR, hX, map_smul, hres, smul_smul, neg_one_pow_zmod_mul, CharTwo.add_self_eq_zero,
      ZMod.val_zero, pow_zero, one_smul]

/-- Helper induction proving general $\mathrm{Clifford} + R_Z$ to PoPR conversion starting from any
intermediate frame `F` and Clifford unitary `W` implementing `frameEquivSymplecticAut N F`. -/
private lemma cliffordRzCircuitCLM_factor_clifford {N : ℕ} :
    ∀ (circuit : List (CliffordRzGate N)) (F : PauliFrame N)
      (W : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N),
      CliffordConj W (frameEquivSymplecticAut N F) →
      ∃ terms : List (PauliSpace N × ℝ),
        terms.length = (cliffordRzRotations circuit).length ∧
        cliffordRzCircuitCLM circuit * unitaryToCLM W =
          unitaryToCLM (gateListQubitUnitary (cliffordRzCliffordGates circuit) * W) *
            poprUnitary terms
  | [], _, _, _ => ⟨[], rfl, by simp⟩
  | .clifford g :: rest, F, W, hW => by
    let F₁ := g.apply F
    let W₁ := g.toQubitUnitary * W
    have hW₁ : CliffordConj W₁ (frameEquivSymplecticAut N F₁) := by
      have hc := cliffordConj_gateListQubitUnitary_mul [g] hW
      simpa [F₁, W₁] using hc
    rcases cliffordRzCircuitCLM_factor_clifford rest F₁ W₁ hW₁ with ⟨terms, hlen, hfac⟩
    refine ⟨terms, by simp [hlen], ?_⟩
    calc
      cliffordRzCircuitCLM (.clifford g :: rest) * unitaryToCLM W
        = cliffordRzCircuitCLM rest * unitaryToCLM W₁ := by
          simp [W₁, mul_assoc]
      _ = unitaryToCLM (gateListQubitUnitary (cliffordRzCliffordGates rest) * W₁) *
            poprUnitary terms := hfac
      _ = unitaryToCLM (gateListQubitUnitary (cliffordRzCliffordGates (.clifford g :: rest)) * W) *
            poprUnitary terms := by
          rw [cliffordRzCliffordGates_cons_clifford, gateListQubitUnitary_cons, mul_assoc]
  | .rz j θ :: rest, F, W, hW => by
    rcases (cliffordConj_def W _).mp hW (pauliZ j) with ⟨s, hs⟩
    have hFj : (frameEquivSymplecticAut N F).1 (pauliZ j) = F.s j :=
      symplecticAutBetweenFrames_apply_s (originFrame N) F j
    rw [hFj] at hs
    have hrot : pauliRotationCLM (pauliZ j) θ * unitaryToCLM W =
        unitaryToCLM W * pauliRotationCLM (F.s j) ((-1 : ℝ) ^ s.val * θ) := by
      have hs' : ∀ ψ : QubitSpace N,
          W.symm (pauliHermitianOp (pauliZ j) (W ψ)) =
            ((-1 : ℂ) ^ s.val) • pauliHermitianOp (F.s j) ψ := hs
      have hθ : θ = (-1 : ℝ) ^ s.val * ((-1 : ℝ) ^ s.val * θ) := by
        rcases (by fin_cases s <;> [left; right] <;> rfl : s = 0 ∨ s = 1) with rfl | rfl
        · simp
        · have hv : (1 : ZMod 2).val = 1 := by decide
          rw [hv]; norm_num
      ext ψ x
      have hc := conj_pauliRotationCLM W hs' ((-1 : ℝ) ^ s.val * θ) ψ
      rw [← hθ] at hc
      have happ := congrArg W hc
      rw [W.apply_symm_apply] at happ
      exact congrFun (congrArg WithLp.ofLp happ) x
    rcases cliffordRzCircuitCLM_factor_clifford rest F W hW with ⟨terms, hlen, hfac⟩
    refine ⟨(F.s j, (-1 : ℝ) ^ s.val * θ) :: terms, by simp [hlen], ?_⟩
    calc
      cliffordRzCircuitCLM (.rz j θ :: rest) * unitaryToCLM W
        = cliffordRzCircuitCLM rest * (pauliRotationCLM (pauliZ j) θ * unitaryToCLM W) := by
          simp [mul_assoc]
      _ = (cliffordRzCircuitCLM rest * unitaryToCLM W) *
            pauliRotationCLM (F.s j) ((-1 : ℝ) ^ s.val * θ) := by
          rw [hrot, mul_assoc]
      _ = unitaryToCLM (gateListQubitUnitary (cliffordRzCliffordGates (.rz j θ :: rest)) * W) *
            poprUnitary ((F.s j, (-1 : ℝ) ^ s.val * θ) :: terms) := by
          rw [hfac]
          simp [mul_assoc]

/-- General $\mathrm{Clifford} + R_Z$ to PoPR conversion theorem (Section 3.3.2, Use-case II):
every $\mathrm{Clifford} + R_Z$ circuit (with no closed-cycle hypothesis) factors as a PoPR
unitary `poprUnitary terms` with the same number of Pauli rotations followed by the residual
Clifford operation `V_res = gateListQubitUnitary (cliffordRzCliffordGates circuit)`. Moreover,
`V_res` uniquely (up to global unit phase) realizes an ending `SignedPauliFrame N` whose
underlying frame is `applyGateList (cliffordRzCliffordGates circuit) (originFrame N)`, and
every other Clifford realization `V` of `B` yields the same PoPR factorization up to a global
unit-modulus scalar phase, including the canonical decomposition into an unsigned realization `V₀`
and `pauliUnitary (residualPauli B)`. -/
theorem exists_popr_and_signedFrame_of_cliffordRzCircuit {N : ℕ}
    (circuit : List (CliffordRzGate N)) :
    ∃ (terms : List (PauliSpace N × ℝ)) (B : SignedPauliFrame N),
      B.frame = applyGateList (cliffordRzCliffordGates circuit) (originFrame N) ∧
      terms.length = (cliffordRzRotations circuit).length ∧
      RealizesSignedFrame (gateListQubitUnitary (cliffordRzCliffordGates circuit)) B ∧
      cliffordRzCircuitCLM circuit =
        unitaryToCLM (gateListQubitUnitary (cliffordRzCliffordGates circuit)) *
          poprUnitary terms ∧
      (∀ V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N,
        RealizesSignedFrame V B →
        ∃ ω : ℂ, ‖ω‖ = 1 ∧
          cliffordRzCircuitCLM circuit = ω • (unitaryToCLM V * poprUnitary terms)) ∧
      (∃ (V₀ : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) (ω : ℂ), ‖ω‖ = 1 ∧
        RealizesSignedFrame V₀ ⟨B.frame, fun _ ↦ 0, fun _ ↦ 0⟩ ∧
        cliffordRzCircuitCLM circuit =
          ω • (unitaryToCLM (V₀ * pauliUnitary (residualPauli B)) * poprUnitary terms)) := by
  have hf0 : frameEquivSymplecticAut N (originFrame N) = 1 :=
    (existsUnique_symplecticAut_smul_eq (originFrame N) (originFrame N)).unique
      (frameEquivSymplecticAut_smul_originFrame _) (one_smul _ _)
  have h1 : CliffordConj (1 : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
      (frameEquivSymplecticAut N (originFrame N)) := hf0 ▸ cliffordConj_one
  rcases cliffordRzCircuitCLM_factor_clifford circuit (originFrame N) 1 h1 with
    ⟨terms, hlen, hfac⟩
  simp only [unitaryToCLM_one, mul_one] at hfac
  let gates := cliffordRzCliffordGates circuit
  let F := applyGateList gates (originFrame N)
  have hc : CliffordConj (gateListQubitUnitary gates) (frameEquivSymplecticAut N F) :=
    cliffordConj_gateListQubitUnitary_originFrame gates
  rcases exists_realizesSignedFrame_of_cliffordConj hc with ⟨B, hBF, hB⟩
  have huniq : ∀ V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N, RealizesSignedFrame V B →
      ∃ ω : ℂ, ‖ω‖ = 1 ∧
        cliffordRzCircuitCLM circuit = ω • (unitaryToCLM V * poprUnitary terms) := by
    intro V hV
    rcases realizesSignedFrame_unique hV hB with ⟨ω, hω, hVeq⟩
    have hVclm : unitaryToCLM (gateListQubitUnitary gates) = ω • unitaryToCLM V := by
      ext ψ x
      exact congrFun (congrArg WithLp.ofLp (hVeq ψ)) x
    refine ⟨ω, hω, ?_⟩
    rw [hfac, hVclm, smul_mul_assoc]
  rcases exists_unsigned_realizesSignedFrame B.frame with ⟨V₀, hV₀⟩
  rcases huniq (V₀ * pauliUnitary (residualPauli B))
    (realizesSignedFrame_mul_residualPauli hV₀) with ⟨ω₀, hω₀, hdecom⟩
  exact ⟨terms, B, hBF, hlen, hB, hfac, huniq, ⟨V₀, ω₀, hω₀, hV₀, hdecom⟩⟩

/-- Embedding of a single `PoprCircuitStep N` into `List (CliffordRzGate N)`. -/
@[expose] def poprStepToCliffordRz {N : ℕ} (step : PoprCircuitStep N) :
    List (CliffordRzGate N) :=
  step.gates.map CliffordRzGate.clifford ++
    [.rz step.wire ((-1 : ℝ) ^ step.sign.val * step.angle)]

/-- Embedding of an arbitrary `PoprCircuitStep` circuit together with `closingGates` (with no
closed-cycle assumption) into `List (CliffordRzGate N)`. -/
@[expose] def poprCircuitToCliffordRz {N : ℕ} (steps : List (PoprCircuitStep N))
    (closingGates : List (PfgGate N)) : List (CliffordRzGate N) :=
  (steps.map poprStepToCliffordRz).flatten ++ closingGates.map CliffordRzGate.clifford

private lemma cliffordRzCircuitCLM_map_clifford {N : ℕ} (gs : List (PfgGate N)) :
    cliffordRzCircuitCLM (gs.map CliffordRzGate.clifford) =
      unitaryToCLM (gateListQubitUnitary gs) := by
  induction gs with
  | nil => simp
  | cons g rest ih => simp [ih]

private lemma cliffordRzCliffordGates_map_clifford {N : ℕ} (gs : List (PfgGate N)) :
    cliffordRzCliffordGates (gs.map CliffordRzGate.clifford) = gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih => simp [ih]

private lemma cliffordRzRotations_map_clifford {N : ℕ} (gs : List (PfgGate N)) :
    cliffordRzRotations (gs.map CliffordRzGate.clifford) = [] := by
  induction gs with
  | nil => rfl
  | cons g rest ih => simp [ih]

private lemma cliffordRzCircuitCLM_poprCircuitToCliffordRz {N : ℕ}
    (steps : List (PoprCircuitStep N)) (closingGates : List (PfgGate N)) :
    cliffordRzCircuitCLM (poprCircuitToCliffordRz steps closingGates) =
      poprCircuitCLM steps closingGates := by
  rw [poprCircuitToCliffordRz, cliffordRzCircuitCLM_append, cliffordRzCircuitCLM_map_clifford,
    poprCircuitCLM_def]
  congr 1
  induction steps with
  | nil => simp
  | cons step rest ih =>
    simp only [List.map_cons, List.flatten_cons, cliffordRzCircuitCLM_append,
      poprStepToCliffordRz, cliffordRzCircuitCLM_map_clifford, cliffordRzCircuitCLM_cons_rz,
      cliffordRzCircuitCLM_nil, one_mul, poprStepsCLM_cons, ih]

private lemma cliffordRzCliffordGates_poprCircuitToCliffordRz {N : ℕ}
    (steps : List (PoprCircuitStep N)) (closingGates : List (PfgGate N)) :
    cliffordRzCliffordGates (poprCircuitToCliffordRz steps closingGates) =
      poprStepsGates steps ++ closingGates := by
  rw [poprCircuitToCliffordRz, cliffordRzCliffordGates_append, cliffordRzCliffordGates_map_clifford]
  congr 1
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    simp [poprStepToCliffordRz, cliffordRzCliffordGates_map_clifford, ih]

private lemma length_cliffordRzRotations_poprCircuitToCliffordRz {N : ℕ}
    (steps : List (PoprCircuitStep N)) (closingGates : List (PfgGate N)) :
    (cliffordRzRotations (poprCircuitToCliffordRz steps closingGates)).length = steps.length := by
  rw [poprCircuitToCliffordRz, cliffordRzRotations_append, cliffordRzRotations_map_clifford,
    List.append_nil]
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    simp [poprStepToCliffordRz, cliffordRzRotations_map_clifford, ih]

/-- General (non-cycle) conversion of an arbitrary `PoprCircuitStep` circuit with `closingGates`
into PoPR form with a residual Clifford unitary uniquely encoded by an ending
`SignedPauliFrame N`. -/
theorem poprCircuitCLM_eq_signedFrame_mul_popr {N : ℕ}
    (steps : List (PoprCircuitStep N)) (closingGates : List (PfgGate N)) :
    ∃ (terms : List (PauliSpace N × ℝ)) (B : SignedPauliFrame N),
      B.frame = applyGateList (poprStepsGates steps ++ closingGates) (originFrame N) ∧
      terms.length = steps.length ∧
      RealizesSignedFrame (gateListQubitUnitary (poprStepsGates steps ++ closingGates)) B ∧
      poprCircuitCLM steps closingGates =
        unitaryToCLM (gateListQubitUnitary (poprStepsGates steps ++ closingGates)) *
          poprUnitary terms ∧
      (∀ V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N,
        RealizesSignedFrame V B →
        ∃ ω : ℂ, ‖ω‖ = 1 ∧
          poprCircuitCLM steps closingGates = ω • (unitaryToCLM V * poprUnitary terms)) := by
  rcases exists_popr_and_signedFrame_of_cliffordRzCircuit
      (poprCircuitToCliffordRz steps closingGates) with
    ⟨terms, B, hBF, hlen, hB, hfac, huniq, _⟩
  rw [cliffordRzCliffordGates_poprCircuitToCliffordRz] at hBF hB hfac
  rw [length_cliffordRzRotations_poprCircuitToCliffordRz] at hlen
  rw [cliffordRzCircuitCLM_poprCircuitToCliffordRz] at hfac huniq
  exact ⟨terms, B, hBF, hlen, hB, hfac, huniq⟩

/-! ### 4. Trotter Paths, Trotter Cycles, and Traveling Shopper Tours on $\mathrm{PFG}_N$ -/

/-- Sequence of all Pauli frames visited along `gates : List (PfgGate N)` starting from `B`. -/
@[expose] def gateListVisitedFrames {N : ℕ} :
    List (PfgGate N) → PauliFrame N → List (PauliFrame N)
  | [], B => [B]
  | g :: gs, B => B :: gateListVisitedFrames gs (g.apply B)

@[simp, grind =] lemma gateListVisitedFrames_nil {N : ℕ} (B : PauliFrame N) :
    gateListVisitedFrames [] B = [B] := by rfl

@[simp, grind =] lemma gateListVisitedFrames_cons {N : ℕ} (g : PfgGate N) (gs : List (PfgGate N))
    (B : PauliFrame N) :
    gateListVisitedFrames (g :: gs) B = B :: gateListVisitedFrames gs (g.apply B) := by rfl

@[simp] lemma head?_gateListVisitedFrames {N : ℕ} (gates : List (PfgGate N)) (B : PauliFrame N) :
    (gateListVisitedFrames gates B).head? = some B := by
  cases gates <;> rfl

@[simp] lemma getLast?_gateListVisitedFrames {N : ℕ} (gates : List (PfgGate N))
    (B : PauliFrame N) :
    (gateListVisitedFrames gates B).getLast? = some (applyGateList gates B) := by
  induction gates generalizing B with
  | nil => rfl
  | cons g gs ih =>
    have hne : gateListVisitedFrames gs (g.apply B) ≠ [] := by
      cases gs <;> simp [gateListVisitedFrames]
    rw [gateListVisitedFrames, List.getLast?_cons_of_ne_nil hne, ih (g.apply B),
      applyGateList_cons]

/-- A gate list `gates` starting at `B₀` is a Trotter path for `targets` if every target Pauli
operator appears in at least one frame visited along `gates`. -/
def IsTrotterPath {N : ℕ} (targets : List (PauliSpace N)) (B₀ : PauliFrame N)
    (gates : List (PfgGate N)) : Prop :=
  ∀ p ∈ targets, ∃ B ∈ gateListVisitedFrames gates B₀, B.Mem p

lemma isTrotterPath_iff {N : ℕ} (targets : List (PauliSpace N)) (B₀ : PauliFrame N)
    (gates : List (PfgGate N)) :
    IsTrotterPath targets B₀ gates ↔
      ∀ p ∈ targets, ∃ B ∈ gateListVisitedFrames gates B₀, B.Mem p := Iff.rfl

/-- A gate list `gates` starting at `B₀` is a Trotter cycle for `targets` if it returns to `B₀`
and visits at least one frame containing each target Pauli operator. -/
def IsTrotterCycle {N : ℕ} (targets : List (PauliSpace N)) (B₀ : PauliFrame N)
    (gates : List (PfgGate N)) : Prop :=
  applyGateList gates B₀ = B₀ ∧ IsTrotterPath targets B₀ gates

lemma isTrotterCycle_iff {N : ℕ} (targets : List (PauliSpace N)) (B₀ : PauliFrame N)
    (gates : List (PfgGate N)) :
    IsTrotterCycle targets B₀ gates ↔
      applyGateList gates B₀ = B₀ ∧ IsTrotterPath targets B₀ gates := Iff.rfl

/-- Traveling Shopper Problem instance on the full Pauli Frame Graph `pauliFrameGraph N`, with
`home = originFrame N`, store-item availability `B.Mem p.1`, and graph distance
`(pauliFrameGraph N).dist`. -/
noncomputable def pfgShopperInstance {N : ℕ} (targets : List (PauliSpace N)) :
    TravelingShopperInstance (PauliFrame N) { p // p ∈ targets } where
  home := originFrame N
  sells B p := @decide (B.Mem p.1) (Classical.propDecidable _)
  dist B₁ B₂ := (pauliFrameGraph N).dist B₁ B₂

@[simp, grind =]
lemma pfgShopperInstance_home {N : ℕ} (targets : List (PauliSpace N)) :
    (pfgShopperInstance targets).home = originFrame N := by rfl

@[simp, grind =]
lemma pfgShopperInstance_sells {N : ℕ} (targets : List (PauliSpace N)) (B : PauliFrame N)
    (p : { p // p ∈ targets }) :
    (pfgShopperInstance targets).sells B p = true ↔ B.Mem p.1 := by
  simp [pfgShopperInstance]

@[simp, grind =]
lemma pfgShopperInstance_dist {N : ℕ} (targets : List (PauliSpace N)) :
    (pfgShopperInstance targets).dist = (pauliFrameGraph N).dist := by rfl

/-- Every Trotter cycle `gates` at `originFrame N` induces a valid shopper tour on
`pfgShopperInstance targets` whose travel cost equals `gates.length`. -/
theorem isValidShopperTour_pfgShopperInstance_of_isTrotterCycle {N : ℕ}
    {targets : List (PauliSpace N)} {gates : List (PfgGate N)}
    (hc : IsTrotterCycle targets (originFrame N) gates) :
    IsValidShopperTour (pfgShopperInstance targets)
        (gateListVisitedFrames gates (originFrame N)) ∧
      shopperTourCost (pfgShopperInstance targets)
        (gateListVisitedFrames gates (originFrame N)) = gates.length := by
  refine ⟨⟨by simp, ?_, fun ⟨p, hp⟩ ↦
    let ⟨B, hB, hpB⟩ := hc.2 p hp
    ⟨B, hB, (pfgShopperInstance_sells targets B ⟨p, hp⟩).mpr hpB⟩⟩, ?_⟩
  · rw [getLast?_gateListVisitedFrames, hc.1, pfgShopperInstance_home]
  · rw [shopperTourCost_def, pfgShopperInstance_dist]
    suffices ∀ (gs : List (PfgGate N)) (B : PauliFrame N),
        tourDistance (pauliFrameGraph N).dist (gateListVisitedFrames gs B) = gs.length from
      this gates (originFrame N)
    intro gs
    induction gs with
    | nil => intro B; rfl
    | cons g rest ih =>
      intro B
      have hadj : (pauliFrameGraph N).Adj B (g.apply B) := pauliFrameGraph_adj_apply g B
      have hd1 : (pauliFrameGraph N).dist B (g.apply B) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      cases rest with
      | nil =>
        simp [gateListVisitedFrames, hd1]
      | cons g' rs =>
        change (pauliFrameGraph N).dist B (g.apply B) +
          tourDistance (pauliFrameGraph N).dist (gateListVisitedFrames (g' :: rs) (g.apply B)) =
          (g :: g' :: rs).length
        rw [hd1, ih (g.apply B)]
        simp [Nat.add_comm]

/-- Every Trotter cycle `gates` at `originFrame N` projects via `toEEF` to a valid shopper tour on
`coarsePfgShopperInstance targets` whose coarse travel cost is at most `gates.length`. -/
theorem isValidShopperTour_coarsePfgShopperInstance_of_isTrotterCycle {N : ℕ}
    {targets : List (PauliSpace N)} {gates : List (PfgGate N)}
    (hc : IsTrotterCycle targets (originFrame N) gates) :
    IsValidShopperTour (coarsePfgShopperInstance targets)
        ((gateListVisitedFrames gates (originFrame N)).map toEEF) ∧
      shopperTourCost (coarsePfgShopperInstance targets)
        ((gateListVisitedFrames gates (originFrame N)).map toEEF) ≤ gates.length := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.head?_map, head?_gateListVisitedFrames, coarsePfgShopperInstance_home]
    rfl
  · rw [List.getLast?_map, getLast?_gateListVisitedFrames, hc.1, coarsePfgShopperInstance_home]
    rfl
  · rintro ⟨p, hp⟩
    rcases hc.2 p hp with ⟨B, hBmem, hpB⟩
    exact ⟨toEEF B, List.mem_map_of_mem hBmem,
      (coarsePfgShopperInstance_sells targets (toEEF B) ⟨p, hp⟩).mpr (eefContainsPauli_of_mem hpB)⟩
  · have hdist : (coarsePfgShopperInstance targets).dist = (coarsePFG N).dist :=
      funext₂ (coarsePfgShopperInstance_dist targets)
    rw [shopperTourCost_def, hdist]
    suffices ∀ (gs : List (PfgGate N)) (B : PauliFrame N),
        tourDistance (coarsePFG N).dist ((gateListVisitedFrames gs B).map toEEF) ≤ gs.length from
      this gates (originFrame N)
    intro gs
    induction gs with
    | nil => intro B; simp [gateListVisitedFrames]
    | cons g rest ih =>
      intro B
      have hd_le : (coarsePFG N).dist (toEEF B) (toEEF (g.apply B)) ≤ 1 := by
        cases g with
        | cx i j hij =>
          by_cases heq : toEEF B = toEEF (cxGate i j hij B)
          · simp [heq]
          · have hadj := coarsePFG_adj_of_cxGate i j hij (EquallyEntangled.refl B) heq
            exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)
        | h i => simp
        | p i => simp
      cases rest with
      | nil =>
        simpa [gateListVisitedFrames] using hd_le
      | cons g' rs =>
        change (coarsePFG N).dist (toEEF B) (toEEF (g.apply B)) +
          tourDistance (coarsePFG N).dist
            ((gateListVisitedFrames (g' :: rs) (g.apply B)).map toEEF) ≤
          (g :: g' :: rs).length
        have hrec := ih (g.apply B)
        simp only [List.length_cons] at hrec ⊢
        omega

/-! ### 5. Explicit Eq. (20)–Eq. (13) `residualPauli` Linkage & General Hamiltonian Bounds -/

/-- Explicit Eq. (20)–Eq. (13) linkage: in `exists_signs_poprUnitary_eq_residualPauli_mul_circuit`,
the residual Pauli operator `pRes` equals `residualPauli B_signed` for the unique ending
`SignedPauliFrame N` realized by the closed cycle `poprStepsGates steps ++ closingGates`, and
both the target PoPR unitary factorization and the circuit factorization
`poprCircuitCLM steps closingGates = ω • (pauliHermitianCLM pRes * poprUnitary terms)` hold. -/
theorem exists_signs_poprUnitary_and_circuit_eq_signedResidualPauli {N : ℕ}
    (rawSteps : List (List (PfgGate N) × Fin N × ℝ))
    (closingGates : List (PfgGate N))
    (hcycle : applyGateList ((rawSteps.map Prod.fst).flatten ++ closingGates) (originFrame N) =
      originFrame N) :
    ∃ (steps : List (PoprCircuitStep N)) (B_signed : SignedPauliFrame N) (ω : ℂ),
      steps.map (fun s ↦ (s.gates, s.wire, s.angle)) = rawSteps ∧
      B_signed.frame = originFrame N ∧
      ‖ω‖ = 1 ∧
      RealizesSignedFrame (gateListQubitUnitary (poprStepsGates steps ++ closingGates)) B_signed ∧
      poprUnitary (synthesizedPoprTerms (originFrame N) steps) =
        (starRingEnd ℂ ω) •
          (pauliHermitianCLM (residualPauli B_signed) * poprCircuitCLM steps closingGates) ∧
      poprCircuitCLM steps closingGates =
        ω • (pauliHermitianCLM (residualPauli B_signed) *
          poprUnitary (synthesizedPoprTerms (originFrame N) steps)) := by
  rcases poprStepsCLM_factor_clifford rawSteps (originFrame N) 1 (cliffordConj_one_originFrame N)
      with ⟨steps, hmap, hgates, _, hfac⟩
  simp only [unitaryToCLM_one, mul_one] at hfac
  let Wcycle := gateListQubitUnitary (poprStepsGates steps ++ closingGates)
  have hcycle' : applyGateList (poprStepsGates steps ++ closingGates) (originFrame N) =
      originFrame N := by rwa [hgates]
  have hWcycle_conj : CliffordConj Wcycle (frameEquivSymplecticAut N (originFrame N)) := by
    have hc := cliffordConj_gateListQubitUnitary_originFrame (poprStepsGates steps ++ closingGates)
    rwa [hcycle'] at hc
  rcases exists_realizesSignedFrame_of_cliffordConj hWcycle_conj with ⟨B_signed, hBF, hB⟩
  have hV₀ : RealizesSignedFrame (1 : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
      ⟨B_signed.frame, fun _ ↦ 0, fun _ ↦ 0⟩ := by
    rw [realizesSignedFrame_def, hBF]
    refine ⟨fun i ψ ↦ ?_, fun i ψ ↦ ?_⟩ <;> (simp; rfl)
  have hres : RealizesSignedFrame (1 * pauliUnitary (residualPauli B_signed)) B_signed :=
    realizesSignedFrame_mul_residualPauli hV₀
  rcases realizesSignedFrame_unique hres hB with ⟨ω, hω, hW_eq⟩
  have hW_pauli : ∀ ψ : QubitSpace N,
      Wcycle ψ = ω • pauliHermitianOp (residualPauli B_signed) ψ := by
    intro ψ
    simpa using hW_eq ψ
  have hcircuit : poprCircuitCLM steps closingGates =
      unitaryToCLM Wcycle * poprUnitary (synthesizedPoprTerms (originFrame N) steps) := by
    rw [poprCircuitCLM, hfac, ← mul_assoc, ← unitaryToCLM_mul, ← gateListQubitUnitary_append]
  have hW_clm : unitaryToCLM Wcycle = ω • pauliHermitianCLM (residualPauli B_signed) := by
    ext ψ x
    exact congrFun (congrArg WithLp.ofLp (hW_pauli ψ)) x
  have hcirc_eq : poprCircuitCLM steps closingGates =
      ω • (pauliHermitianCLM (residualPauli B_signed) *
        poprUnitary (synthesizedPoprTerms (originFrame N) steps)) := by
    rw [hcircuit, hW_clm, smul_mul_assoc]
  have hω_conj : starRingEnd ℂ ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  have hpopr_eq : poprUnitary (synthesizedPoprTerms (originFrame N) steps) =
      (starRingEnd ℂ ω) •
        (pauliHermitianCLM (residualPauli B_signed) * poprCircuitCLM steps closingGates) := by
    rw [hcirc_eq, mul_smul_comm, ← mul_assoc, pauliHermitianCLM_mul_self, one_mul, smul_smul,
      hω_conj, one_smul]
  exact ⟨steps, B_signed, ω, hmap, hBF, hω, hB, hpopr_eq, hcirc_eq⟩

private noncomputable def termOperators {N : ℕ} :
    List (PauliSpace N × ℝ) → List (QubitSpace N →L[ℂ] QubitSpace N)
  | [] => []
  | (p, θ) :: rest => (θ : ℂ) • pauliHermitianCLM p :: termOperators rest

private lemma sum_termOperators {N : ℕ} (terms : List (PauliSpace N × ℝ)) :
    (termOperators terms).sum = pauliHamiltonianCLM terms := by
  induction terms with
  | nil => simp [termOperators]
  | cons a rest ih =>
    rcases a with ⟨p, θ⟩
    simp [termOperators, ih]

private lemma termOperators_eq_map {N : ℕ} (terms : List (PauliSpace N × ℝ)) :
    termOperators terms = terms.map fun x ↦ (x.2 : ℂ) • pauliHermitianCLM x.1 := by
  induction terms with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨p, θ⟩
    simp [termOperators, ih]

private lemma prod_map_exp_termOperators_eq_poprUnitary {N : ℕ}
    (terms : List (PauliSpace N × ℝ)) (t : ℝ) :
    ((termOperators terms).map fun A ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)).prod =
      poprUnitary (terms.map fun x ↦ (x.1, 2 * t * x.2)).reverse := by
  induction terms with
  | nil => simp [termOperators]
  | cons a rest ih =>
    rcases a with ⟨p, θ⟩
    have hsmul : (-Complex.I * (t : ℂ)) • ((θ : ℂ) • pauliHermitianCLM p) =
        (-Complex.I * (((2 * t * θ : ℝ) : ℂ) / 2)) • pauliHermitianCLM p := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    simp only [termOperators, List.map_cons, List.prod_cons, List.reverse_cons, poprUnitary_append,
      poprUnitary_cons, poprUnitary_nil, one_mul, ih, pauliRotationCLM_def, hsmul]

/-- General non-commuting first-order Lie–Trotter error bound for `pauliHamiltonianCLM terms`:
for any list `terms` of Pauli Hamiltonian terms (without assuming mutual commutation),
$\|\exp(-i t H) - U_{\mathrm{PoPR}}^{(1)}(t)\| = \mathcal{O}(|t|^2)$ as $t \to 0$. -/
theorem norm_exp_pauliHamiltonianCLM_sub_firstOrderPopr_isBigO {N : ℕ}
    (terms : List (PauliSpace N × ℝ)) :
    (fun t : ℝ ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliHamiltonianCLM terms) -
        poprUnitary (terms.map fun x ↦ (x.1, 2 * t * x.2)).reverse)
      =O[nhds (0 : ℝ)] fun t ↦ |t| ^ 2 := by
  have hbase := norm_exp_neg_I_smul_sum_sub_list_prod_isBigO_order1 (termOperators terms)
  refine hbase.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [sum_termOperators, prod_map_exp_termOperators_eq_poprUnitary]

/-- General non-commuting second-order symmetric Suzuki–Trotter error bound for
`pauliHamiltonianCLM terms`: for any list `terms` of Pauli Hamiltonian terms (without assuming
mutual commutation), the symmetric forward-then-reverse PoPR product `forward ++ forward.reverse`
with angles $t \theta_\alpha$ satisfies
$\|\exp(-i t H) - U_{\mathrm{PoPR}}^{(2)}(t)\| = \mathcal{O}(|t|^3)$ as $t \to 0$. -/
theorem norm_exp_pauliHamiltonianCLM_sub_secondOrderPopr_isBigO {N : ℕ}
    (terms : List (PauliSpace N × ℝ)) :
    (fun t : ℝ ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliHamiltonianCLM terms) -
        poprUnitary
          ((terms.map fun x ↦ (x.1, t * x.2)) ++
            (terms.map fun x ↦ (x.1, t * x.2)).reverse))
      =O[nhds (0 : ℝ)] fun t ↦ |t| ^ 3 := by
  have hbase := norm_exp_neg_I_smul_sum_sub_symmetric_prod_isBigO_order2 (termOperators terms)
  refine hbase.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [sum_termOperators]
  have hrev1 : (termOperators terms).reverse = termOperators terms.reverse := by
    rw [termOperators_eq_map, termOperators_eq_map, List.map_reverse]
  have hprod1 :
      ((termOperators terms).map fun A ↦ NormedSpace.exp ((-Complex.I * ((t : ℂ) / 2)) • A)).prod =
        poprUnitary (terms.map fun x ↦ (x.1, t * x.2)).reverse := by
    have hp := prod_map_exp_termOperators_eq_poprUnitary terms (t / 2)
    have hmul : ∀ x : PauliSpace N × ℝ, 2 * (t / 2) * x.2 = t * x.2 := fun x ↦ by ring
    simpa [hmul] using hp
  have hprod2 :
      ((termOperators terms).reverse.map fun A ↦
          NormedSpace.exp ((-Complex.I * ((t : ℂ) / 2)) • A)).prod =
        poprUnitary (terms.map fun x ↦ (x.1, t * x.2)) := by
    rw [hrev1]
    have hp := prod_map_exp_termOperators_eq_poprUnitary terms.reverse (t / 2)
    have hmul : ∀ x : PauliSpace N × ℝ, 2 * (t / 2) * x.2 = t * x.2 := fun x ↦ by ring
    simpa [hmul, List.map_reverse] using hp
  rw [hprod1, hprod2, ← poprUnitary_append]

end Papers.arxiv_2103_08602
