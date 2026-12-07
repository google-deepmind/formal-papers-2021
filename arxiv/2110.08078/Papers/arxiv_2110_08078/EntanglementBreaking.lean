module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryus Chandra, Marcello Caleffi, Angela
   Sara Cacciapuoti, "The Entanglement-Assisted Communication Capacity over Quantum
   Trajectories", arXiv:2110.08078 (v2), https://arxiv.org/abs/2110.08078. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08078.QuantumSwitch

/-!
# Entanglement-Assisted Capacity of Entanglement-Breaking Trajectories

This module formalizes Section V.A.2, Corollaries 3–4, Remark 6, and Figures 8–9 of
`arXiv:2110.08078v2` under standard Lean axioms:

1. **Separability and entanglement-breaking Pauli channels**:
   separable bipartite quantum states (`IsSeparableBipartiteState`), entanglement-breaking test on
   the maximally entangled EPR state $|\Phi^+\rangle\langle\Phi^+|$ (`IsEntanglementBreakingOnEPR`),
   partially entanglement-breaking Pauli channels (`partEntBreakingProb`,
   `partEntBreakingChannel`), and explicit verification that $p = 1 / 2$ yields an
   entanglement-breaking channel (`isEntanglementBreakingOnEPR_partEntBreakingProb_half`).
2. **Corollaries 3 & 4 and Remark 6**:
   bottleneck capacity $2 - \max\{H(p), H(q)\}$, classical-trajectory capacity
   (`partEntBreakingSerialEACapacity`, $C_{\mathrm{E, C}} = 2 - H(p + q - 2 p q)$), perfect
   $2$-bit quantum-trajectory capacity $C_{\mathrm{E, Q}}(p, q) = 2$ for all $p, q \in [0, 1]$,
   and full bottleneck violation $V(p, q) = \max\{H(p), H(q)\} > 0$ on $(0, 1)^2$.

## Main declarations

- `Papers.arxiv_2110_08078.IsSeparableBipartiteState`,
  `Papers.arxiv_2110_08078.IsEntanglementBreakingOnEPR`,
  `Papers.arxiv_2110_08078.partEntBreakingProb`,
  `Papers.arxiv_2110_08078.partEntBreakingChannel`,
  `Papers.arxiv_2110_08078.isEntanglementBreakingOnEPR_partEntBreakingProb_half`.
- `Papers.arxiv_2110_08078.partEntBreakingSerialEACapacity`,
  `Papers.arxiv_2110_08078.pauliSwitchEAClassicalCapacity_partEntBreakingProb`,
  `Papers.arxiv_2110_08078.pauliEACapacityGain_partEntBreakingProb`,
  `Papers.arxiv_2110_08078.pauliEABottleneckViolation_partEntBreakingProb`,
  `Papers.arxiv_2110_08078.partEntBreaking_at_half_half`.

## Source correspondence

In `main.tex` (Section V.A.2, lines 504–586):
- Eqs. (38)–(41): `IsSeparableBipartiteState`, `IsEntanglementBreakingOnEPR`,
  `partEntBreakingProb`, `partEntBreakingChannel`,
  `extendedPauliChannel_partEntBreakingProb_half_bellDensity_zero`,
  `isEntanglementBreakingOnEPR_partEntBreakingProb_half`.
- Corollary 3 (``, Eq. 42): `partEntBreakingSerialEACapacity`,
  `pauliSerialEAClassicalCapacity_partEntBreakingProb`,
  `partEntBreakingSerialEACapacity_eq_two_sub_binEntropyLog2`.
- Corollary 4 (``, Eq. 43) and Remark 6:
  `pauliSwitchEAClassicalCapacity_partEntBreakingProb`,
  `pauliEACapacityGain_partEntBreakingProb`, `pauliEABottleneckViolation_partEntBreakingProb`,
  `pauliEABottleneckViolation_partEntBreakingProb_pos`, `partEntBreaking_at_half_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2110_08078

section EntanglementBreakingChannels

/-- A bipartite matrix $\sigma \in \mathrm{Mat}_{(m \times n) \times (m \times n)}(\mathbb{C})$ is
a separable bipartite quantum state if it can be written as a convex combination $\sum_i p_i
(\rho_{A, i} \otimes \rho_{B, i})$ of tensor products of subsystem density matrices. -/
def IsSeparableBipartiteState {m n : Type*} [Fintype m] [Fintype n]
    (σ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (ρA : Fin k → Matrix m m ℂ) (ρB : Fin k → Matrix n n ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i : Fin k, p i = 1 ∧
      (∀ i, (ρA i).IsDensityMatrix) ∧ (∀ i, (ρB i).IsDensityMatrix) ∧
      σ = ∑ i : Fin k, (p i : ℂ) • (ρA i ⊗ₖ ρB i)

/-- Definitional unfolding of `IsSeparableBipartiteState`. -/
lemma isSeparableBipartiteState_def {m n : Type*} [Fintype m] [Fintype n]
    (σ : Matrix (m × n) (m × n) ℂ) :
    IsSeparableBipartiteState σ =
      (∃ (k : ℕ) (p : Fin k → ℝ) (ρA : Fin k → Matrix m m ℂ) (ρB : Fin k → Matrix n n ℂ),
        (∀ i, 0 ≤ p i) ∧ ∑ i : Fin k, p i = 1 ∧
          (∀ i, (ρA i).IsDensityMatrix) ∧ (∀ i, (ρB i).IsDensityMatrix) ∧
          σ = ∑ i : Fin k, (p i : ℂ) • (ρA i ⊗ₖ ρB i)) := by rfl

/-- A single-qubit Pauli channel with error distribution $p$ is entanglement-breaking on the EPR
pair $|\Phi^+\rangle\langle\Phi^+|$ (`bellDensity 0`) if $(\mathcal{N}_A \otimes
I_B)(|\Phi^+\rangle\langle\Phi^+|)$ is a separable bipartite state. -/
def IsEntanglementBreakingOnEPR (p : Fin 4 → ℝ) : Prop :=
  IsSeparableBipartiteState (extendedPauliChannel p (bellDensity 0))

/-- Definitional unfolding of `IsEntanglementBreakingOnEPR`. -/
lemma isEntanglementBreakingOnEPR_def (p : Fin 4 → ℝ) :
    IsEntanglementBreakingOnEPR p =
      IsSeparableBipartiteState (extendedPauliChannel p (bellDensity 0)) := by rfl

/-- Four-component Pauli probability vector $(0, 1 - p, p, 0)$ of a partially
entanglement-breaking Pauli channel $\mathcal{D}_p(\rho) = (1 - p) X\rho X + p Y\rho Y$. -/
def partEntBreakingProb (p : ℝ) : Fin 4 → ℝ := ![0, 1 - p, p, 0]

/-- Definitional unfolding of `partEntBreakingProb`. -/
lemma partEntBreakingProb_def (p : ℝ) : partEntBreakingProb p = ![0, 1 - p, p, 0] := by rfl

/-- `partEntBreakingProb p 0 = 0`. -/
@[simp, grind =] theorem partEntBreakingProb_zero (p : ℝ) : partEntBreakingProb p 0 = 0 := by rfl
/-- `partEntBreakingProb p 1 = 1 - p`. -/
@[simp, grind =] theorem partEntBreakingProb_one (p : ℝ) :
    partEntBreakingProb p 1 = 1 - p := by rfl
/-- `partEntBreakingProb p 2 = p`. -/
@[simp, grind =] theorem partEntBreakingProb_two (p : ℝ) : partEntBreakingProb p 2 = p := by rfl
/-- `partEntBreakingProb p 3 = 0`. -/
@[simp, grind =] theorem partEntBreakingProb_three (p : ℝ) : partEntBreakingProb p 3 = 0 := by rfl

/-- For $p \in [0, 1]$, `partEntBreakingProb p` satisfies `IsPauliProb`. -/
theorem isPauliProb_partEntBreakingProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPauliProb (partEntBreakingProb p) := by
  rw [isPauliProb_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp <;> linarith, ?_⟩
  rw [Fin.sum_univ_four]; simp

/-- Partially entanglement-breaking Pauli channel $\mathcal{D}_p(\rho) = (1 - p) X\rho X + p Y\rho
Y$. -/
def partEntBreakingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (partEntBreakingProb p) ρ

/-- Definitional unfolding of `partEntBreakingChannel`. -/
lemma partEntBreakingChannel_def (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    partEntBreakingChannel p ρ = pauliChannel (partEntBreakingProb p) ρ := by rfl

/-- Explicit operator expansion $\mathcal{D}_p(\rho) = (1 - p) X\rho X + p Y\rho Y$. -/
theorem partEntBreakingChannel_eq (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    partEntBreakingChannel p ρ =
      ((1 - p : ℝ) : ℂ) • (pauliMatrix 1 * ρ * pauliMatrix 1) +
        (p : ℂ) • (pauliMatrix 2 * ρ * pauliMatrix 2) := by
  rw [partEntBreakingChannel_def, pauliChannel_eq_four_sum]; simp

/-- At $p = 1 / 2$, `partEntBreakingChannel (1 / 2)` reduces to the entanglement-breaking channel
$\mathcal{N}(\rho) = \frac{1}{2}(X\rho X + Y\rho Y)$. -/
theorem partEntBreakingChannel_one_half (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    partEntBreakingChannel (1 / 2) ρ =
      (1 / 2 : ℂ) • (pauliMatrix 1 * ρ * pauliMatrix 1 + pauliMatrix 2 * ρ * pauliMatrix 2) := by
  rw [partEntBreakingChannel_eq, smul_add]; norm_num

/-- Explicit separable tensor-product decomposition of the action of the entanglement-breaking
channel $\mathcal{N}(\rho) = \frac{1}{2}(X\rho X + Y\rho Y)$ on the EPR pair $|\Phi^+\rangle\langle
\Phi^+|$:
$(\mathcal{N}_A \otimes I_B)(|\Phi^+\rangle\langle\Phi^+|) = \frac{1}{2}(|0\rangle\langle 0| \otimes
|1\rangle\langle 1| + |1\rangle\langle 1| \otimes |0\rangle\langle 0|)$. -/
theorem extendedPauliChannel_partEntBreakingProb_half_bellDensity_zero :
    extendedPauliChannel (partEntBreakingProb (1 / 2)) (bellDensity 0) =
      (1 / 2 : ℂ) • (pureStateDensity ![1, 0] ⊗ₖ pureStateDensity ![0, 1]) +
        (1 / 2 : ℂ) • (pureStateDensity ![0, 1] ⊗ₖ pureStateDensity ![1, 0]) := by
  rw [extendedPauliChannel_bellDensity_zero]
  simp only [partEntBreakingProb_zero, partEntBreakingProb_one, partEntBreakingProb_two,
    partEntBreakingProb_three, Complex.ofReal_zero, zero_smul, zero_add, add_zero]
  have h1 : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have h2 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [h1, h2, ← smul_add, bellDensity_one_add_bellDensity_three, smul_add]

/-- The Pauli channel $\mathcal{N}(\rho) = \frac{1}{2}(X\rho X + Y\rho Y)$ (`partEntBreakingProb
(1 / 2)`) is entanglement-breaking on the EPR state (`IsEntanglementBreakingOnEPR`). -/
theorem isEntanglementBreakingOnEPR_partEntBreakingProb_half :
    IsEntanglementBreakingOnEPR (partEntBreakingProb (1 / 2)) := by
  refine ⟨2, ![1 / 2, 1 / 2], ![pureStateDensity ![1, 0], pureStateDensity ![0, 1]],
    ![pureStateDensity ![0, 1], pureStateDensity ![1, 0]],
    fun i ↦ by fin_cases i <;> simp, by rw [Fin.sum_univ_two]; norm_num,
    fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;>
      simp [isDensityMatrix_pureStateDensity_iff, isPureStateVector_iff, Fin.sum_univ_two]
  · fin_cases i <;>
      simp [isDensityMatrix_pureStateDensity_iff, isPureStateVector_iff, Fin.sum_univ_two]
  · rw [Fin.sum_univ_two, extendedPauliChannel_partEntBreakingProb_half_bellDensity_zero]
    norm_num

end EntanglementBreakingChannels

section TrajectoriesAndCorollaries

/-- Single-channel entanglement-assisted classical capacity of `partEntBreakingProb p`:
$C_E(\mathcal{D}_p) = 2 - H(p)$. -/
@[simp, grind =] theorem pauliEAClassicalCapacity_partEntBreakingProb (p : ℝ) :
    pauliEAClassicalCapacity (partEntBreakingProb p) = 2 - binEntropyLog2 p := by
  rw [pauliEAClassicalCapacity_def, binEntropyLog2_def]; simp; ring

/-- Bottleneck entanglement-assisted classical capacity of two partially entanglement-breaking
channels: $C_{\mathrm{E, B}}(p, q) = 2 - \max\{H(p), H(q)\}$. -/
theorem pauliBottleneckEACapacity_partEntBreakingProb (p q : ℝ) :
    pauliBottleneckEACapacity (partEntBreakingProb p) (partEntBreakingProb q) =
      2 - max (binEntropyLog2 p) (binEntropyLog2 q) := by
  rw [pauliBottleneckEACapacity_def, bottleneckCapacity_def,
    pauliEAClassicalCapacity_partEntBreakingProb, pauliEAClassicalCapacity_partEntBreakingProb]
  rcases le_total (binEntropyLog2 p) (binEntropyLog2 q) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- Serial Pauli coefficient $A_0 = 1 - p - q + 2 p q$ for two partially entanglement-breaking
channels. -/
theorem serialPauliCoeff_partEntBreakingProb_zero (p q : ℝ) :
    serialPauliCoeff (partEntBreakingProb p) (partEntBreakingProb q) 0 =
      1 - p - q + 2 * p * q := by simp; ring
/-- Serial Pauli coefficient $A_1 = 0$ for two partially entanglement-breaking channels. -/
theorem serialPauliCoeff_partEntBreakingProb_one (p q : ℝ) :
    serialPauliCoeff (partEntBreakingProb p) (partEntBreakingProb q) 1 = 0 := by simp
/-- Serial Pauli coefficient $A_2 = 0$ for two partially entanglement-breaking channels. -/
theorem serialPauliCoeff_partEntBreakingProb_two (p q : ℝ) :
    serialPauliCoeff (partEntBreakingProb p) (partEntBreakingProb q) 2 = 0 := by simp
/-- Serial Pauli coefficient $A_3 = p + q - 2 p q$ for two partially entanglement-breaking
channels. -/
theorem serialPauliCoeff_partEntBreakingProb_three (p q : ℝ) :
    serialPauliCoeff (partEntBreakingProb p) (partEntBreakingProb q) 3 =
      p + q - 2 * p * q := by simp; ring

/-- Closed-form entanglement-assisted classical capacity $C_{\mathrm{E, C}}(p, q) = 2 + (1 - p - q +
2 p q)\log_2(1 - p - q + 2 p q) + (p + q - 2 p q)\log_2(p + q - 2 p q)$ of two partially
entanglement-breaking channels over a classical trajectory. -/
def partEntBreakingSerialEACapacity (p q : ℝ) : ℝ :=
  2 + (1 - p - q + 2 * p * q) * Real.logb 2 (1 - p - q + 2 * p * q) +
    (p + q - 2 * p * q) * Real.logb 2 (p + q - 2 * p * q)

/-- Definitional unfolding of `partEntBreakingSerialEACapacity`. -/
lemma partEntBreakingSerialEACapacity_def (p q : ℝ) :
    partEntBreakingSerialEACapacity p q =
      2 + (1 - p - q + 2 * p * q) * Real.logb 2 (1 - p - q + 2 * p * q) +
        (p + q - 2 * p * q) * Real.logb 2 (p + q - 2 * p * q) := by rfl

/-- Entanglement-assisted classical communication capacity of two partially entanglement-breaking
channels over a classical trajectory equals `partEntBreakingSerialEACapacity p q`. -/
@[simp, grind =] theorem pauliSerialEAClassicalCapacity_partEntBreakingProb (p q : ℝ) :
    pauliSerialEAClassicalCapacity (partEntBreakingProb p) (partEntBreakingProb q) =
      partEntBreakingSerialEACapacity p q := by
  rw [pauliSerialEAClassicalCapacity_def, partEntBreakingSerialEACapacity_def]
  simp only [serialPauliCoeff_partEntBreakingProb_zero,
    serialPauliCoeff_partEntBreakingProb_one,
    serialPauliCoeff_partEntBreakingProb_two,
    serialPauliCoeff_partEntBreakingProb_three, zero_mul]
  ring

/-- Binary-entropy representation $C_{\mathrm{E, C}}(p, q) = 2 - H(p + q - 2 p q)$ for two
partially entanglement-breaking channels over a classical trajectory. -/
theorem partEntBreakingSerialEACapacity_eq_two_sub_binEntropyLog2 (p q : ℝ) :
    partEntBreakingSerialEACapacity p q = 2 - binEntropyLog2 (p + q - 2 * p * q) := by
  rw [partEntBreakingSerialEACapacity_def, binEntropyLog2_def,
    show 1 - (p + q - 2 * p * q) = 1 - p - q + 2 * p * q by ring]
  ring

/-- Quantum-switch commuting coefficient $A_0^+ = 1 - p - q + 2 p q$ for two partially
entanglement-breaking channels. -/
theorem switchPauliPlusCoeff_partEntBreakingProb_zero (p q : ℝ) :
    switchPauliPlusCoeff (partEntBreakingProb p) (partEntBreakingProb q) 0 =
      1 - p - q + 2 * p * q := by simp; ring
/-- Quantum-switch commuting coefficient $A_1^+ = 0$ for two partially entanglement-breaking
channels. -/
theorem switchPauliPlusCoeff_partEntBreakingProb_one (p q : ℝ) :
    switchPauliPlusCoeff (partEntBreakingProb p) (partEntBreakingProb q) 1 = 0 := by simp
/-- Quantum-switch commuting coefficient $A_2^+ = 0$ for two partially entanglement-breaking
channels. -/
theorem switchPauliPlusCoeff_partEntBreakingProb_two (p q : ℝ) :
    switchPauliPlusCoeff (partEntBreakingProb p) (partEntBreakingProb q) 2 = 0 := by simp
/-- Quantum-switch commuting coefficient $A_3^+ = 0$ for two partially entanglement-breaking
channels. -/
theorem switchPauliPlusCoeff_partEntBreakingProb_three (p q : ℝ) :
    switchPauliPlusCoeff (partEntBreakingProb p) (partEntBreakingProb q) 3 = 0 := by simp
/-- Quantum-switch anticommuting coefficient $A_1^- = 0$ for two partially entanglement-breaking
channels. -/
theorem switchPauliMinusCoeff_partEntBreakingProb_one (p q : ℝ) :
    switchPauliMinusCoeff (partEntBreakingProb p) (partEntBreakingProb q) 1 = 0 := by simp
/-- Quantum-switch anticommuting coefficient $A_2^- = 0$ for two partially entanglement-breaking
channels. -/
theorem switchPauliMinusCoeff_partEntBreakingProb_two (p q : ℝ) :
    switchPauliMinusCoeff (partEntBreakingProb p) (partEntBreakingProb q) 2 = 0 := by simp
/-- Quantum-switch anticommuting coefficient $A_3^- = p + q - 2 p q$ for two partially
entanglement-breaking channels. -/
theorem switchPauliMinusCoeff_partEntBreakingProb_three (p q : ℝ) :
    switchPauliMinusCoeff (partEntBreakingProb p) (partEntBreakingProb q) 3 =
      p + q - 2 * p * q := by simp; ring

/-- Control-qubit $|+\rangle\langle+|$ measurement probability $\alpha = 1 - p - q + 2 p q$ for
two partially entanglement-breaking channels. -/
@[simp, grind =] theorem switchAlpha_partEntBreakingProb (p q : ℝ) :
    switchAlpha (partEntBreakingProb p) (partEntBreakingProb q) = 1 - p - q + 2 * p * q := by
  rw [switchAlpha_def]; simp; ring

/-- Entanglement-assisted classical communication capacity of two partially entanglement-breaking
channels over a quantum trajectory is identically equal to $2$ bits ($C_{\mathrm{E, Q}}(p, q) = 2$).
-/
@[simp, grind =] theorem pauliSwitchEAClassicalCapacity_partEntBreakingProb (p q : ℝ) :
    pauliSwitchEAClassicalCapacity (partEntBreakingProb p) (partEntBreakingProb q) = 2 := by
  rw [pauliSwitchEAClassicalCapacity_def]
  simp only [switchAlpha_partEntBreakingProb,
    switchPauliPlusCoeff_partEntBreakingProb_zero,
    switchPauliPlusCoeff_partEntBreakingProb_one,
    switchPauliPlusCoeff_partEntBreakingProb_two,
    switchPauliPlusCoeff_partEntBreakingProb_three,
    switchPauliMinusCoeff_partEntBreakingProb_one,
    switchPauliMinusCoeff_partEntBreakingProb_two,
    switchPauliMinusCoeff_partEntBreakingProb_three,
    binEntropyLog2_def, zero_mul,
    show 1 - (1 - p - q + 2 * p * q) = p + q - 2 * p * q by ring]
  ring

/-- Branch-state justification: upon measuring $|+\rangle\langle +|$ (resp. $|-\rangle\langle -|$),
the quantum switch of two partially entanglement-breaking channels collapses to the unitary identity
channel (resp. pure Pauli-$Z$ channel) whenever the branch probability is nonzero, each attaining
$2$-bit capacity. -/
theorem pauliSwitchCollapsed_partEntBreakingProb {p q : ℝ}
    (hα0 : switchAlpha (partEntBreakingProb p) (partEntBreakingProb q) ≠ 0)
    (hα1 : 1 - switchAlpha (partEntBreakingProb p) (partEntBreakingProb q) ≠ 0)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliSwitchCollapsedPlus (partEntBreakingProb p) (partEntBreakingProb q) ρ = ρ ∧
      pauliSwitchCollapsedMinus (partEntBreakingProb p) (partEntBreakingProb q) ρ =
        pauliMatrix 3 * ρ * pauliMatrix 3 := by
  have hα_val : switchAlpha (partEntBreakingProb p) (partEntBreakingProb q) =
      1 - p - q + 2 * p * q := switchAlpha_partEntBreakingProb p q
  have h1α_val : 1 - switchAlpha (partEntBreakingProb p) (partEntBreakingProb q) =
      p + q - 2 * p * q := by rw [hα_val]; ring
  rw [hα_val] at hα0
  rw [h1α_val] at hα1
  have hp_dist : switchCollapsedPlusProb (partEntBreakingProb p) (partEntBreakingProb q) =
      ![1, 0, 0, 0] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, switchCollapsedPlusProb_apply,
        switchPauliPlusCoeff_partEntBreakingProb_zero, hα_val]
      exact div_self hα0
    · simp
    · simp
    · simp
  have hm_dist : switchCollapsedMinusProb (partEntBreakingProb p) (partEntBreakingProb q) =
      ![0, 0, 0, 1] := by
    ext i; fin_cases i
    · simp
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
        switchCollapsedMinusProb_apply, switchPauliMinusCoeff_partEntBreakingProb_three, h1α_val]
      exact div_self hα1
  rw [pauliSwitchCollapsedPlus_eq_pauliChannel, hp_dist, pauliChannel_eq_four_sum,
    pauliSwitchCollapsedMinus_eq_pauliChannel, hm_dist, pauliChannel_eq_four_sum]
  simp

/-- Capacity gain $G(p, q) = H(p + q - 2 p q)$ for two partially entanglement-breaking channels
over a quantum trajectory. -/
@[simp, grind =] theorem pauliEACapacityGain_partEntBreakingProb (p q : ℝ) :
    pauliEACapacityGain (partEntBreakingProb p) (partEntBreakingProb q) =
      binEntropyLog2 (p + q - 2 * p * q) := by
  rw [pauliEACapacityGain_def, pauliSwitchEAClassicalCapacity_partEntBreakingProb,
    pauliSerialEAClassicalCapacity_partEntBreakingProb,
    partEntBreakingSerialEACapacity_eq_two_sub_binEntropyLog2]
  ring

/-- For all $p, q \in (0, 1)$, two partially entanglement-breaking channels over a quantum
trajectory obtain strictly positive capacity gain ($G(p, q) > 0$). -/
theorem pauliEACapacityGain_partEntBreakingProb_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 < pauliEACapacityGain (partEntBreakingProb p) (partEntBreakingProb q) := by
  rw [pauliEACapacityGain_partEntBreakingProb]
  have hpos : 0 < p + q - 2 * p * q := by
    have : p + q - 2 * p * q = p * (1 - q) + q * (1 - p) := by ring
    nlinarith
  have hlt : p + q - 2 * p * q < 1 := by
    have : 1 - (p + q - 2 * p * q) = (1 - p) * (1 - q) + p * q := by ring
    nlinarith
  exact binEntropyLog2_pos hpos hlt

/-- For $p \in [0, 1]$, the bottleneck violation of two partially entanglement-breaking channels
over a quantum trajectory equals $\max\{H(p), H(q)\}$. -/
theorem pauliEABottleneckViolation_partEntBreakingProb {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pauliEABottleneckViolation (partEntBreakingProb p) (partEntBreakingProb q) =
      max (binEntropyLog2 p) (binEntropyLog2 q) := by
  rw [pauliEABottleneckViolation_def, pauliSwitchEAClassicalCapacity_partEntBreakingProb,
    pauliBottleneckEACapacity_partEntBreakingProb, sub_sub_cancel]
  exact max_eq_right (le_max_of_le_left (binEntropyLog2_nonneg hp0 hp1))

/-- Full violation of the bottleneck capacity on $(0, 1)^2$: for every $p \in (0, 1)$ and $q :
\mathbb{R}$ (and symmetrically for $q \in (0, 1)$), two partially entanglement-breaking channels
over a quantum trajectory strictly violate the bottleneck capacity ($V(p, q) > 0$). -/
theorem pauliEABottleneckViolation_partEntBreakingProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (q : ℝ) : 0 < pauliEABottleneckViolation (partEntBreakingProb p) (partEntBreakingProb q) := by
  rw [pauliEABottleneckViolation_partEntBreakingProb hp0.le hp1.le]
  exact lt_max_of_lt_left (binEntropyLog2_pos hp0 hp1)

/-- At $p = q = 1 / 2$ (two fully entanglement-breaking Pauli channels), $C_{\mathrm{E, B}} = 1$,
$C_{\mathrm{E, C}} = 1$, $C_{\mathrm{E, Q}} = 2$, $G = 1$, and $V = 1$. -/
theorem partEntBreaking_at_half_half :
    pauliBottleneckEACapacity (partEntBreakingProb (1 / 2)) (partEntBreakingProb (1 / 2)) = 1 ∧
      partEntBreakingSerialEACapacity (1 / 2) (1 / 2) = 1 ∧
      pauliEACapacityGain (partEntBreakingProb (1 / 2)) (partEntBreakingProb (1 / 2)) = 1 ∧
      pauliEABottleneckViolation (partEntBreakingProb (1 / 2)) (partEntBreakingProb (1 / 2)) = 1 :=
  by
  rw [pauliBottleneckEACapacity_partEntBreakingProb,
    partEntBreakingSerialEACapacity_eq_two_sub_binEntropyLog2,
    pauliEACapacityGain_partEntBreakingProb,
    pauliEABottleneckViolation_partEntBreakingProb (by norm_num) (by norm_num),
    max_self, show (1 / 2 : ℝ) + 1 / 2 - 2 * (1 / 2) * (1 / 2) = 1 / 2 by norm_num,
    binEntropyLog2_one_half]
  norm_num

end TrajectoriesAndCorollaries

end Papers.arxiv_2110_08078
end
