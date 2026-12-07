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

public import Papers.arxiv_2110_08078.SwitchCapacity
public import Papers.arxiv_2110_08078.BitPhaseFlip

/-!
# Entanglement-Assisted Quantum Capacity over Classical and Quantum Trajectories

This module formalizes Section V.B, Corollaries 7–8, and Figures 12–13 of `arXiv:2110.08078v2`
under standard Lean axioms:

1. **Superdense coding vs. quantum teleportation trade-off (Eq. 48)**:
   $Q_E = C_E / 2$ (`eaQuantumFromClassicalCapacity`), induced single-channel quantum capacity
   (`pauliEAQuantumCapacity`), bottleneck quantum capacity (`pauliBottleneckEAQuantumCapacity`),
   quantum gain $G_Q = G / 2$ (`pauliEAQuantumCapacityGain`), and quantum bottleneck violation
   $V_Q = V / 2$ (`pauliEAQuantumBottleneckViolation`).
2. **Corollaries 7 & 8 (Eqs. 49–50) and general ordering**:
   classical-trajectory capacity `pauliSerialEAQuantumCapacity`, quantum-trajectory capacity
   `pauliSwitchEAQuantumCapacity`, and $Q_{\mathrm{E, C}}(p, q) \le
   \min\{Q_{\mathrm{E, B}}(p, q), Q_{\mathrm{E, Q}}(p, q)\}$.
3. **Bit-flip / phase-flip quantum capacity bounds and violation regions (Eqs. 51–54, Figs.
   12–13)**:
   symmetric quantum-switch capacity `bitPhaseFlipSwitchEAQuantumCapacitySym`, unassisted lower
   bound `bitPhaseFlipQuantumCapacityLowerBound`, two-way entanglement-assisted upper bound
   `bitPhaseFlipQuantumCapacityUpperBound`, full chain $Q_{LB}(p) \le Q_{\mathrm{E, Q}}(p) \le
   Q_{UB}(p)$ on $[0, 1]$, symmetric golden-ratio violation region $(\sqrt{5} - 1) / 2 < p < 1$,
   and maxima $G_Q = 1 / 2$ (iff $p q = 1 / 2$) and $V_Q = 1 / 2$ (at $(1 / 2, 1)$ and $(1, 1 /
   2)$).

## Main declarations

- `Papers.arxiv_2110_08078.eaQuantumFromClassicalCapacity`,
  `Papers.arxiv_2110_08078.pauliEAQuantumCapacity`,
  `Papers.arxiv_2110_08078.pauliBottleneckEAQuantumCapacity`,
  `Papers.arxiv_2110_08078.pauliSerialEAQuantumCapacity`,
  `Papers.arxiv_2110_08078.pauliSwitchEAQuantumCapacity`.
- `Papers.arxiv_2110_08078.pauliEAQuantumCapacityGain`,
  `Papers.arxiv_2110_08078.pauliEAQuantumBottleneckViolation`.
- `Papers.arxiv_2110_08078.bitPhaseFlipSwitchEAQuantumCapacitySym`,
  `Papers.arxiv_2110_08078.bitPhaseFlipQuantumCapacityLowerBound`,
  `Papers.arxiv_2110_08078.bitPhaseFlipQuantumCapacityUpperBound`,
  `Papers.arxiv_2110_08078.bitPhaseFlipQuantumCapacityLowerBound_le`,
  `Papers.arxiv_2110_08078.bitPhaseFlipSwitchEAQuantumCapacitySym_le_upperBound`.

## Source correspondence

In `main.tex` (Section V.B, lines 666–756):
- Eq. (48): `eaQuantumFromClassicalCapacity`, `pauliEAQuantumCapacity`.
- Corollary 7 (``, Eq. 49): `pauliSerialEAQuantumCapacity`,
  `pauliSerialEAQuantumCapacity_eq`.
- Corollary 8 (``, Eq. 50): `pauliSwitchEAQuantumCapacity`,
  `pauliSwitchEAQuantumCapacity_eq`.
- Eqs. (51)–(54), Fig. 12: `bitPhaseFlipSwitchEAQuantumCapacitySym`,
  `bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub`,
  `bitPhaseFlipQuantumCapacityLowerBound`, `bitPhaseFlipQuantumCapacityUpperBound`,
  `bitPhaseFlipBottleneckEAQuantumCapacitySym`, `bitPhaseFlipQuantumCapacityLowerBound_le`,
  `bitPhaseFlipSwitchEAQuantumCapacitySym_le_upperBound`,
  `pauliEAQuantumBottleneckViolation_bitPhaseFlip_self_pos_iff_goldenRatio`.
- Fig. 13: `pauliEAQuantumCapacityGain`, `pauliEAQuantumCapacityGain_eq_half`,
  `pauliEAQuantumBottleneckViolation`, `pauliEAQuantumBottleneckViolation_eq_div_two`,
  `pauliEAQuantumCapacityGain_bitFlipProb_phaseFlipProb_le_half`,
  `bitPhaseFlipQuantum_at_half_one_and_one_half`.

## Formalization Notes

In `main.tex` (Section V.B, Corollary 7, line 678,
`arXiv:2110.08078v2`), the prose sentence mislabels $Q_{\mathrm{E, C}}$ as $Q_{\mathrm{E, Q}}$,
whereas Eq. (49) (line 680) writes $Q_{\mathrm{E, C}} = C_{\mathrm{E, C}} / 2$.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2110_08078

section GeneralQuantumCapacity

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma mul_div_logb_div {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    α * ((x / α) * Real.logb 2 (x / α)) = x * Real.logb 2 x - x * Real.logb 2 α := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.logb_div hx hα, ← mul_assoc, mul_div_cancel₀ _ hα]; ring

private lemma sub_one_le_mul_log {x : ℝ} (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)) hx.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at h
  linarith

/-- Superdense coding vs. quantum teleportation trade-off converting an entanglement-assisted
classical capacity $C_E$ into the corresponding entanglement-assisted quantum capacity $Q_E =
C_E / 2$. -/
def eaQuantumFromClassicalCapacity (cE : ℝ) : ℝ := cE / 2

/-- Definitional unfolding of `eaQuantumFromClassicalCapacity`. -/
lemma eaQuantumFromClassicalCapacity_def (cE : ℝ) :
    eaQuantumFromClassicalCapacity cE = cE / 2 := by rfl

/-- Entanglement-assisted quantum communication capacity $Q_E(p) = C_E(p) / 2$ of a single Pauli
channel. -/
def pauliEAQuantumCapacity (p : Fin 4 → ℝ) : ℝ :=
  eaQuantumFromClassicalCapacity (pauliEAClassicalCapacity p)

/-- Definitional unfolding of `pauliEAQuantumCapacity`. -/
lemma pauliEAQuantumCapacity_def (p : Fin 4 → ℝ) :
    pauliEAQuantumCapacity p = pauliEAClassicalCapacity p / 2 := by rfl

/-- Bottleneck entanglement-assisted quantum communication capacity $Q_{\mathrm{E, B}}(p, q) =
\min\{Q_E(p), Q_E(q)\} = C_{\mathrm{E, B}}(p, q) / 2$. -/
def pauliBottleneckEAQuantumCapacity (p q : Fin 4 → ℝ) : ℝ :=
  eaQuantumFromClassicalCapacity (pauliBottleneckEACapacity p q)

/-- Definitional unfolding of `pauliBottleneckEAQuantumCapacity`. -/
lemma pauliBottleneckEAQuantumCapacity_def (p q : Fin 4 → ℝ) :
    pauliBottleneckEAQuantumCapacity p q = pauliBottleneckEACapacity p q / 2 := by rfl

/-- `pauliBottleneckEAQuantumCapacity p q` equals `bottleneckCapacity (pauliEAQuantumCapacity p)
(pauliEAQuantumCapacity q)`. -/
theorem pauliBottleneckEAQuantumCapacity_eq_bottleneckCapacity (p q : Fin 4 → ℝ) :
    pauliBottleneckEAQuantumCapacity p q =
      bottleneckCapacity (pauliEAQuantumCapacity p) (pauliEAQuantumCapacity q) := by
  simp only [pauliBottleneckEAQuantumCapacity_def, pauliBottleneckEACapacity_def,
    bottleneckCapacity_def, pauliEAQuantumCapacity_def]
  rcases le_total (pauliEAClassicalCapacity p) (pauliEAClassicalCapacity q) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]

/-- Entanglement-assisted quantum communication capacity $Q_{\mathrm{E, C}}(p, q) =
C_{\mathrm{E, C}}(p, q) / 2$ over a classical trajectory. -/
def pauliSerialEAQuantumCapacity (p q : Fin 4 → ℝ) : ℝ :=
  eaQuantumFromClassicalCapacity (pauliSerialEAClassicalCapacity p q)

/-- Definitional unfolding of `pauliSerialEAQuantumCapacity`. -/
lemma pauliSerialEAQuantumCapacity_def (p q : Fin 4 → ℝ) :
    pauliSerialEAQuantumCapacity p q = pauliSerialEAClassicalCapacity p q / 2 := by rfl

/-- Closed-form expansion of the entanglement-assisted quantum communication capacity over a
classical trajectory: $Q_{\mathrm{E, C}}(p, q) = 1 + \frac{1}{2}\sum_{i=0}^3 A_i \log_2 A_i$. -/
theorem pauliSerialEAQuantumCapacity_eq (p q : Fin 4 → ℝ) :
    pauliSerialEAQuantumCapacity p q =
      1 + (serialPauliCoeff p q 0 * Real.logb 2 (serialPauliCoeff p q 0) +
        serialPauliCoeff p q 1 * Real.logb 2 (serialPauliCoeff p q 1) +
        serialPauliCoeff p q 2 * Real.logb 2 (serialPauliCoeff p q 2) +
        serialPauliCoeff p q 3 * Real.logb 2 (serialPauliCoeff p q 3)) / 2 := by
  rw [pauliSerialEAQuantumCapacity_def, pauliSerialEAClassicalCapacity_def]; ring

/-- Entanglement-assisted quantum communication capacity $Q_{\mathrm{E, Q}}(p, q) =
C_{\mathrm{E, Q}}(p, q) / 2$ over a quantum trajectory. -/
def pauliSwitchEAQuantumCapacity (p q : Fin 4 → ℝ) : ℝ :=
  eaQuantumFromClassicalCapacity (pauliSwitchEAClassicalCapacity p q)

/-- Definitional unfolding of `pauliSwitchEAQuantumCapacity`. -/
lemma pauliSwitchEAQuantumCapacity_def (p q : Fin 4 → ℝ) :
    pauliSwitchEAQuantumCapacity p q = pauliSwitchEAClassicalCapacity p q / 2 := by rfl

/-- Closed-form expansion of the entanglement-assisted quantum communication capacity over a
quantum trajectory: $Q_{\mathrm{E, Q}}(p, q) = 1 + \frac{1}{2}\big[H(\alpha) + A_0 \log_2 A_0 +
\sum_{i=1}^3 A_i^+ \log_2 A_i^+ + \sum_{i=1}^3 A_i^- \log_2 A_i^-\big]$. -/
theorem pauliSwitchEAQuantumCapacity_eq (p q : Fin 4 → ℝ) :
    pauliSwitchEAQuantumCapacity p q =
      1 + (binEntropyLog2 (switchAlpha p q) +
        switchPauliPlusCoeff p q 0 * Real.logb 2 (switchPauliPlusCoeff p q 0) +
        switchPauliPlusCoeff p q 1 * Real.logb 2 (switchPauliPlusCoeff p q 1) +
        switchPauliPlusCoeff p q 2 * Real.logb 2 (switchPauliPlusCoeff p q 2) +
        switchPauliPlusCoeff p q 3 * Real.logb 2 (switchPauliPlusCoeff p q 3) +
        switchPauliMinusCoeff p q 1 * Real.logb 2 (switchPauliMinusCoeff p q 1) +
        switchPauliMinusCoeff p q 2 * Real.logb 2 (switchPauliMinusCoeff p q 2) +
        switchPauliMinusCoeff p q 3 * Real.logb 2 (switchPauliMinusCoeff p q 3)) / 2 := by
  rw [pauliSwitchEAQuantumCapacity_def, pauliSwitchEAClassicalCapacity_def]; ring

/-- Bottleneck upper bound for entanglement-assisted quantum communication over a classical
trajectory: $Q_{\mathrm{E, C}}(p, q) \le Q_{\mathrm{E, B}}(p, q)$. -/
theorem pauliSerialEAQuantumCapacity_le_bottleneck {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSerialEAQuantumCapacity p q ≤ pauliBottleneckEAQuantumCapacity p q := by
  rw [pauliSerialEAQuantumCapacity_def, pauliBottleneckEAQuantumCapacity_def]
  exact div_le_div_of_nonneg_right
    (pauliSerialEAClassicalCapacity_le_pauliBottleneckEACapacity hp hq) (by norm_num)

/-- Quantum-trajectory dominance for entanglement-assisted quantum communication:
$Q_{\mathrm{E, C}}(p, q) \le Q_{\mathrm{E, Q}}(p, q)$. -/
theorem pauliSerialEAQuantumCapacity_le_switch {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSerialEAQuantumCapacity p q ≤ pauliSwitchEAQuantumCapacity p q := by
  rw [pauliSerialEAQuantumCapacity_def, pauliSwitchEAQuantumCapacity_def]
  exact div_le_div_of_nonneg_right
    (pauliSerialEAClassicalCapacity_le_pauliSwitchEAClassicalCapacity hp hq) (by norm_num)

/-- Entanglement-assisted quantum capacity gain $G_Q(p, q) = Q_{\mathrm{E, Q}}(p, q) -
Q_{\mathrm{E, C}}(p, q) = G(p, q) / 2$. -/
def pauliEAQuantumCapacityGain (p q : Fin 4 → ℝ) : ℝ :=
  pauliSwitchEAQuantumCapacity p q - pauliSerialEAQuantumCapacity p q

/-- Definitional unfolding of `pauliEAQuantumCapacityGain`. -/
lemma pauliEAQuantumCapacityGain_def (p q : Fin 4 → ℝ) :
    pauliEAQuantumCapacityGain p q =
      pauliSwitchEAQuantumCapacity p q - pauliSerialEAQuantumCapacity p q := by rfl

/-- The entanglement-assisted quantum capacity gain is half the classical capacity gain:
$G_Q(p, q) = G(p, q) / 2$. -/
theorem pauliEAQuantumCapacityGain_eq_half (p q : Fin 4 → ℝ) :
    pauliEAQuantumCapacityGain p q = pauliEACapacityGain p q / 2 := by
  rw [pauliEAQuantumCapacityGain_def, pauliSwitchEAQuantumCapacity_def,
    pauliSerialEAQuantumCapacity_def, pauliEACapacityGain_def]; ring

/-- Entanglement-assisted quantum bottleneck violation $V_Q(p, q) = \max\{0, Q_{\mathrm{E, Q}}(p,
q) - Q_{\mathrm{E, B}}(p, q)\} = V(p, q) / 2$. -/
def pauliEAQuantumBottleneckViolation (p q : Fin 4 → ℝ) : ℝ :=
  max 0 (pauliSwitchEAQuantumCapacity p q - pauliBottleneckEAQuantumCapacity p q)

/-- Definitional unfolding of `pauliEAQuantumBottleneckViolation`. -/
lemma pauliEAQuantumBottleneckViolation_def (p q : Fin 4 → ℝ) :
    pauliEAQuantumBottleneckViolation p q =
      max 0 (pauliSwitchEAQuantumCapacity p q - pauliBottleneckEAQuantumCapacity p q) := by rfl

/-- The entanglement-assisted quantum bottleneck violation is half the classical bottleneck
violation: $V_Q(p, q) = V(p, q) / 2$. -/
theorem pauliEAQuantumBottleneckViolation_eq_div_two (p q : Fin 4 → ℝ) :
    pauliEAQuantumBottleneckViolation p q = pauliEABottleneckViolation p q / 2 := by
  rw [pauliEAQuantumBottleneckViolation_def, pauliEABottleneckViolation_def,
    pauliSwitchEAQuantumCapacity_def, pauliBottleneckEAQuantumCapacity_def]
  rcases le_total 0
      (pauliSwitchEAClassicalCapacity p q - pauliBottleneckEACapacity p q) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

end GeneralQuantumCapacity

section BitPhaseFlipQuantumComparison

/-- Symmetric entanglement-assisted quantum capacity $Q_{\mathrm{E, Q}}(p)$ of bit-flip and
phase-flip channels over a quantum trajectory for $p = q$:
$Q_{\mathrm{E, Q}}(p) = 1 + \frac{1}{2}\big[H(1 - p^2) + (1 - p)^2 \log_2(1 - p)^2 + (2 p - 2
p^2)\log_2(p - p^2) + p^2 \log_2(p^2)\big]$. -/
def bitPhaseFlipSwitchEAQuantumCapacitySym (p : ℝ) : ℝ :=
  1 + (binEntropyLog2 (1 - p ^ 2) +
    (1 - p) ^ 2 * Real.logb 2 ((1 - p) ^ 2) +
    (2 * p - 2 * p ^ 2) * Real.logb 2 (p - p ^ 2) +
    p ^ 2 * Real.logb 2 (p ^ 2)) / 2

/-- Definitional unfolding of `bitPhaseFlipSwitchEAQuantumCapacitySym`. -/
lemma bitPhaseFlipSwitchEAQuantumCapacitySym_def (p : ℝ) :
    bitPhaseFlipSwitchEAQuantumCapacitySym p =
      1 + (binEntropyLog2 (1 - p ^ 2) +
        (1 - p) ^ 2 * Real.logb 2 ((1 - p) ^ 2) +
        (2 * p - 2 * p ^ 2) * Real.logb 2 (p - p ^ 2) +
        p ^ 2 * Real.logb 2 (p ^ 2)) / 2 := by rfl

/-- Specializing `pauliSwitchEAQuantumCapacity` to `bitFlipProb p` and `phaseFlipProb p` yields
`bitPhaseFlipSwitchEAQuantumCapacitySym p`. -/
@[simp, grind =] theorem pauliSwitchEAQuantumCapacity_bitFlipProb_phaseFlipProb_self (p : ℝ) :
    pauliSwitchEAQuantumCapacity (bitFlipProb p) (phaseFlipProb p) =
      bitPhaseFlipSwitchEAQuantumCapacitySym p := by
  rw [pauliSwitchEAQuantumCapacity_def, pauliSwitchEAClassicalCapacity_bitFlipProb_phaseFlipProb,
    bitPhaseFlipSwitchEACapacity_def, bitPhaseFlipSwitchEAQuantumCapacitySym_def,
    show (1 - p) * (1 - p) = (1 - p) ^ 2 by ring,
    show p * (1 - p) = p - p ^ 2 by ring,
    show (1 - p) * p = p - p ^ 2 by ring,
    show p * p = p ^ 2 by ring]
  ring

/-- Binary-entropy simplification $Q_{\mathrm{E, Q}}(p) = 1 - H(p) + \frac{1}{2} H(p^2)$ for
bit-flip and phase-flip channels with $p = q$. -/
theorem bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub (p : ℝ) :
    bitPhaseFlipSwitchEAQuantumCapacitySym p =
      1 - binEntropyLog2 p + binEntropyLog2 (p ^ 2) / 2 := by
  rw [← pauliSwitchEAQuantumCapacity_bitFlipProb_phaseFlipProb_self,
    pauliSwitchEAQuantumCapacity_def, pauliSwitchEAClassicalCapacity_bitFlipProb_phaseFlipProb,
    bitPhaseFlipSwitchEACapacity_eq_two_sub_binEntropyLog2, sq]
  ring

/-- Unassisted quantum communication capacity lower bound $Q_{LB}(p) = p^2 + \max\{0, 1 - p^2 -
2 H(p) + H(p^2)\}$ for bit-flip and phase-flip channels over a quantum trajectory with $p = q$. -/
def bitPhaseFlipQuantumCapacityLowerBound (p : ℝ) : ℝ :=
  p ^ 2 + max 0 (1 - p ^ 2 - 2 * binEntropyLog2 p + binEntropyLog2 (p ^ 2))

/-- Definitional unfolding of `bitPhaseFlipQuantumCapacityLowerBound`. -/
lemma bitPhaseFlipQuantumCapacityLowerBound_def (p : ℝ) :
    bitPhaseFlipQuantumCapacityLowerBound p =
      p ^ 2 + max 0 (1 - p ^ 2 - 2 * binEntropyLog2 p + binEntropyLog2 (p ^ 2)) := by rfl

/-- Two-way entanglement-assisted quantum capacity upper bound $Q_{UB}(p) = 1 - (1 - p) H(p)$ for
bit-flip and phase-flip channels over a quantum trajectory with $p = q$. -/
def bitPhaseFlipQuantumCapacityUpperBound (p : ℝ) : ℝ :=
  1 - (1 - p) * binEntropyLog2 p

/-- Definitional unfolding of `bitPhaseFlipQuantumCapacityUpperBound`. -/
lemma bitPhaseFlipQuantumCapacityUpperBound_def (p : ℝ) :
    bitPhaseFlipQuantumCapacityUpperBound p = 1 - (1 - p) * binEntropyLog2 p := by rfl

/-- Symmetric bottleneck entanglement-assisted quantum communication capacity $Q_{\mathrm{E, B}}(p)
= 1 - H(p) / 2$ for bit-flip and phase-flip channels with $p = q$. -/
def bitPhaseFlipBottleneckEAQuantumCapacitySym (p : ℝ) : ℝ :=
  1 - binEntropyLog2 p / 2

/-- Definitional unfolding of `bitPhaseFlipBottleneckEAQuantumCapacitySym`. -/
lemma bitPhaseFlipBottleneckEAQuantumCapacitySym_def (p : ℝ) :
    bitPhaseFlipBottleneckEAQuantumCapacitySym p = 1 - binEntropyLog2 p / 2 := by rfl

/-- Specializing `pauliBottleneckEAQuantumCapacity` to `bitFlipProb p` and `phaseFlipProb p`
yields `bitPhaseFlipBottleneckEAQuantumCapacitySym p`. -/
@[simp, grind =] theorem pauliBottleneckEAQuantumCapacity_bitFlipProb_phaseFlipProb_self (p : ℝ) :
    pauliBottleneckEAQuantumCapacity (bitFlipProb p) (phaseFlipProb p) =
      bitPhaseFlipBottleneckEAQuantumCapacitySym p := by
  rw [pauliBottleneckEAQuantumCapacity_def, pauliBottleneckEACapacity_bitFlipProb_phaseFlipProb,
    bitPhaseFlipBottleneckEACapacity_self, bitPhaseFlipBottleneckEAQuantumCapacitySym_def]
  ring

/-- Conditional $|+\rangle$-branch Pauli distribution of the quantum switch of a bit-flip channel
and a phase-flip channel with equal error parameter $p$. -/
def bitPhaseFlipSwitchPlusProbSym (p : ℝ) : Fin 4 → ℝ :=
  ![(1 - p) / (1 + p), p / (1 + p), 0, p / (1 + p)]

/-- `bitPhaseFlipSwitchPlusProbSym p 0 = (1 - p) / (1 + p)`. -/
@[simp, grind =] theorem bitPhaseFlipSwitchPlusProbSym_zero (p : ℝ) :
    bitPhaseFlipSwitchPlusProbSym p 0 = (1 - p) / (1 + p) := by rfl
/-- `bitPhaseFlipSwitchPlusProbSym p 1 = p / (1 + p)`. -/
@[simp, grind =] theorem bitPhaseFlipSwitchPlusProbSym_one (p : ℝ) :
    bitPhaseFlipSwitchPlusProbSym p 1 = p / (1 + p) := by rfl
/-- `bitPhaseFlipSwitchPlusProbSym p 2 = 0`. -/
@[simp, grind =] theorem bitPhaseFlipSwitchPlusProbSym_two (p : ℝ) :
    bitPhaseFlipSwitchPlusProbSym p 2 = 0 := by rfl
/-- `bitPhaseFlipSwitchPlusProbSym p 3 = p / (1 + p)`. -/
@[simp, grind =] theorem bitPhaseFlipSwitchPlusProbSym_three (p : ℝ) :
    bitPhaseFlipSwitchPlusProbSym p 3 = p / (1 + p) := by rfl

/-- For $p \in [0, 1]$, `bitPhaseFlipSwitchPlusProbSym p` satisfies `IsPauliProb`. -/
theorem isPauliProb_bitPhaseFlipSwitchPlusProbSym {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPauliProb (bitPhaseFlipSwitchPlusProbSym p) := by
  have hpos : 0 < 1 + p := by linarith
  have h1mp : 0 ≤ 1 - p := by linarith
  rw [isPauliProb_iff]
  refine ⟨fun i ↦ by
    fin_cases i
    · change 0 ≤ (1 - p) / (1 + p); positivity
    · change 0 ≤ p / (1 + p); positivity
    · change (0 : ℝ) ≤ 0; exact le_rfl
    · change 0 ≤ p / (1 + p); positivity, ?_⟩
  rw [Fin.sum_univ_four]
  simp only [bitPhaseFlipSwitchPlusProbSym_zero, bitPhaseFlipSwitchPlusProbSym_one,
    bitPhaseFlipSwitchPlusProbSym_two, bitPhaseFlipSwitchPlusProbSym_three]
  field_simp [hpos.ne']; ring

/-- Convex-branch decomposition of `bitPhaseFlipSwitchEACapacity p p` for $p \in [0, 1)$:
$C_{\mathrm{E, Q}}(p, p) = (1 - p^2) C_E(p^+) + 2 p^2$. -/
theorem bitPhaseFlipSwitchEACapacity_self_eq_branch_sum {p : ℝ} (hp1 : p ≠ 1) (hpneg : p ≠ -1) :
    bitPhaseFlipSwitchEACapacity p p =
      (1 - p ^ 2) * pauliEAClassicalCapacity (bitPhaseFlipSwitchPlusProbSym p) + 2 * p ^ 2 := by
  set α := 1 - p ^ 2
  have hα : α ≠ 0 := by
    intro h
    have hfac : (1 - p) * (1 + p) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hp1 (by linarith)
    · exact hpneg (by linarith)
  have h0 : (1 - p) / (1 + p) = (1 - p) ^ 2 / α := by
    change (1 - p) / (1 + p) = (1 - p) ^ 2 / (1 - p ^ 2)
    have hfac : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
    rw [hfac, sq, mul_div_mul_left _ _ (sub_ne_zero.mpr hp1.symm)]
  have h1 : p / (1 + p) = (p - p ^ 2) / α := by
    change p / (1 + p) = (p - p ^ 2) / (1 - p ^ 2)
    have hfac1 : p - p ^ 2 = (1 - p) * p := by ring
    have hfac2 : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
    rw [hfac1, hfac2, mul_div_mul_left _ _ (sub_ne_zero.mpr hp1.symm)]
  rw [pauliEAClassicalCapacity_def]
  simp only [bitPhaseFlipSwitchPlusProbSym_zero, bitPhaseFlipSwitchPlusProbSym_one,
    bitPhaseFlipSwitchPlusProbSym_two, bitPhaseFlipSwitchPlusProbSym_three,
    zero_mul, add_zero, h0, h1]
  have hmul0 := mul_div_logb_div hα ((1 - p) ^ 2)
  have hmul1 := mul_div_logb_div hα (p - p ^ 2)
  have hlhs : (1 - p ^ 2) * (2 + ((1 - p) ^ 2 / α * Real.logb 2 ((1 - p) ^ 2 / α) +
        (p - p ^ 2) / α * Real.logb 2 ((p - p ^ 2) / α) +
        (p - p ^ 2) / α * Real.logb 2 ((p - p ^ 2) / α))) =
      2 * α + α * ((1 - p) ^ 2 / α * Real.logb 2 ((1 - p) ^ 2 / α)) +
        2 * (α * ((p - p ^ 2) / α * Real.logb 2 ((p - p ^ 2) / α))) := by
    change α * _ = _; ring
  rw [hlhs, hmul0, hmul1, bitPhaseFlipSwitchEACapacity_def, binEntropyLog2_def,
    show p * p = p ^ 2 by ring,
    show 1 - (1 - p ^ 2) = p ^ 2 by ring,
    show (1 - p) * (1 - p) = (1 - p) ^ 2 by ring,
    show p * (1 - p) = p - p ^ 2 by ring,
    show (1 - p) * p = p - p ^ 2 by ring]
  have hsum_α : (1 - p) ^ 2 * Real.logb 2 α + 2 * ((p - p ^ 2) * Real.logb 2 α) =
      α * Real.logb 2 α := by ring
  dsimp only [α] at hsum_α ⊢
  linarith [hsum_α]

/-- Lower bound $Q_{LB}(p) \le Q_{\mathrm{E, Q}}(p)$ for the quantum communication capacity of
bit-flip and phase-flip channels over a quantum trajectory for all $p \in [0, 1]$. -/
theorem bitPhaseFlipQuantumCapacityLowerBound_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bitPhaseFlipQuantumCapacityLowerBound p ≤ bitPhaseFlipSwitchEAQuantumCapacitySym p := by
  rcases hp1.eq_or_lt with rfl | hp_lt
  · simp [bitPhaseFlipQuantumCapacityLowerBound_def,
      bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub]
  have hα : 0 < 1 - p ^ 2 := by nlinarith
  have hprob := isPauliProb_bitPhaseFlipSwitchPlusProbSym hp0 hp_lt.le
  have h0 := hprob.pauliEAClassicalCapacity_nonneg
  have h2 := hprob.pauliEAClassicalCapacity_le_two
  have hbranch := bitPhaseFlipSwitchEACapacity_self_eq_branch_sum hp_lt.ne (by linarith)
  have hcap_eq : bitPhaseFlipSwitchEACapacity p p =
      2 * bitPhaseFlipSwitchEAQuantumCapacitySym p := by
    rw [bitPhaseFlipSwitchEACapacity_eq_two_sub_binEntropyLog2,
      bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub, sq]
    ring
  have hge_p2 : p ^ 2 ≤ bitPhaseFlipSwitchEAQuantumCapacitySym p := by
    linarith [mul_nonneg hα.le h0]
  have hle_one : bitPhaseFlipSwitchEAQuantumCapacitySym p ≤ 1 := by
    have : (1 - p ^ 2) * pauliEAClassicalCapacity (bitPhaseFlipSwitchPlusProbSym p) ≤
        (1 - p ^ 2) * 2 := mul_le_mul_of_nonneg_left h2 hα.le
    linarith
  rw [bitPhaseFlipQuantumCapacityLowerBound_def]
  rcases le_total 0 (1 - p ^ 2 - 2 * binEntropyLog2 p + binEntropyLog2 (p ^ 2)) with
    hmax | hmax
  · rw [max_eq_right hmax, bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub]
    rw [bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub] at hle_one
    linarith
  · rw [max_eq_left hmax, add_zero]
    exact hge_p2

/-- Upper bound $Q_{\mathrm{E, Q}}(p) \le Q_{UB}(p)$ for the quantum communication capacity of
bit-flip and phase-flip channels over a quantum trajectory for all $p \in [0, 1]$. -/
theorem bitPhaseFlipSwitchEAQuantumCapacitySym_le_upperBound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bitPhaseFlipSwitchEAQuantumCapacitySym p ≤ bitPhaseFlipQuantumCapacityUpperBound p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp [bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub,
      bitPhaseFlipQuantumCapacityUpperBound_def]
  rcases hp1.eq_or_lt with rfl | hp_lt
  · simp [bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub,
      bitPhaseFlipQuantumCapacityUpperBound_def]
  rw [bitPhaseFlipSwitchEAQuantumCapacitySym_eq_one_sub,
    bitPhaseFlipQuantumCapacityUpperBound_def]
  have h1mp : 0 < 1 - p := by linarith
  have h1pp : 0 < 1 + p := by linarith
  have hlog_p2 : Real.logb 2 (p ^ 2) = 2 * Real.logb 2 p := by
    rw [sq, Real.logb_mul hp_pos.ne' hp_pos.ne']; ring
  have hlog_1mp2 : Real.logb 2 (1 - p ^ 2) = Real.logb 2 (1 - p) + Real.logb 2 (1 + p) := by
    rw [show 1 - p ^ 2 = (1 - p) * (1 + p) by ring, Real.logb_mul h1mp.ne' h1pp.ne']
  have hdiff : (p * binEntropyLog2 p - binEntropyLog2 (p ^ 2) / 2) * (2 * Real.log 2) =
      (1 - p) * ((1 - p) * Real.log (1 - p) + (1 + p) * Real.log (1 + p)) := by
    rw [binEntropyLog2_def, binEntropyLog2_def, hlog_p2, hlog_1mp2]
    simp only [Real.logb]
    field_simp [log_two_pos.ne']
    ring
  have hsum_log : 0 ≤ (1 - p) * Real.log (1 - p) + (1 + p) * Real.log (1 + p) := by
    linarith [sub_one_le_mul_log h1mp, sub_one_le_mul_log h1pp]
  have hprod_nonneg : 0 ≤ (p * binEntropyLog2 p - binEntropyLog2 (p ^ 2) / 2) *
      (2 * Real.log 2) := by
    rw [hdiff]; exact mul_nonneg h1mp.le hsum_log
  have hsub_nonneg : 0 ≤ p * binEntropyLog2 p - binEntropyLog2 (p ^ 2) / 2 :=
    nonneg_of_mul_nonneg_left hprod_nonneg (by linarith [log_two_pos])
  linarith

/-- Symmetric $p = q \in [0, 1]$ quantum bottleneck violation region: $V_Q(p, p) > 0$ if and only
if $(\sqrt{5} - 1) / 2 < p < 1$. -/
theorem pauliEAQuantumBottleneckViolation_bitPhaseFlip_self_pos_iff_goldenRatio
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < pauliEAQuantumBottleneckViolation (bitFlipProb p) (phaseFlipProb p) ↔
      (Real.sqrt 5 - 1) / 2 < p ∧ p < 1 := by
  rw [pauliEAQuantumBottleneckViolation_eq_div_two, div_pos_iff_of_pos_right (by norm_num),
    ← bitPhaseFlipBottleneckViolation_def]
  exact bitPhaseFlipBottleneckViolation_self_pos_iff_goldenRatio hp0 hp1

/-- For all $p, q \in (0, 1)$, the bit-flip/phase-flip quantum capacity gain is strictly positive
($G_Q(p, q) > 0$). -/
theorem pauliEAQuantumCapacityGain_bitFlipProb_phaseFlipProb_pos {p q : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < pauliEAQuantumCapacityGain (bitFlipProb p) (phaseFlipProb q) := by
  rw [pauliEAQuantumCapacityGain_eq_half, ← bitPhaseFlipCapacityGain_def]
  exact div_pos (bitPhaseFlipCapacityGain_pos hp0 hp1 hq0 hq1) (by norm_num)

/-- For all $p, q \in [0, 1]$, the bit-flip/phase-flip quantum capacity gain is at most $1 / 2$
($G_Q(p, q) \le 1 / 2$), with equality if and only if $p q = 1 / 2$. -/
theorem pauliEAQuantumCapacityGain_bitFlipProb_phaseFlipProb_le_half {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pauliEAQuantumCapacityGain (bitFlipProb p) (phaseFlipProb q) ≤ 1 / 2 ∧
      (pauliEAQuantumCapacityGain (bitFlipProb p) (phaseFlipProb q) = 1 / 2 ↔ p * q = 1 / 2) := by
  rw [pauliEAQuantumCapacityGain_eq_half, ← bitPhaseFlipCapacityGain_def]
  have hle := bitPhaseFlipCapacityGain_le_one hp0 hp1 hq0 hq1
  have hiff := bitPhaseFlipCapacityGain_eq_one_iff hp0 hp1 hq0 hq1
  refine ⟨by linarith, ?_⟩
  rw [← hiff]
  constructor <;> intro h <;> linarith

/-- For $p, q \in [0, 1]$, the bit-flip/phase-flip quantum bottleneck violation satisfies
$V_Q(p, q) \le 1 / 2$, attains $V_Q = 1 / 2$ iff $(p, q) \in \{(1 / 2, 1), (1, 1 / 2)\}$, and
strictly positive $V_Q(p, q) > 0$ implies $1 < p + q$. -/
theorem pauliEAQuantumBottleneckViolation_bitFlipProb_phaseFlipProb_region {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pauliEAQuantumBottleneckViolation (bitFlipProb p) (phaseFlipProb q) ≤ 1 / 2 ∧
      (pauliEAQuantumBottleneckViolation (bitFlipProb p) (phaseFlipProb q) = 1 / 2 ↔
        (p = 1 / 2 ∧ q = 1) ∨ (p = 1 ∧ q = 1 / 2)) ∧
      (0 < pauliEAQuantumBottleneckViolation (bitFlipProb p) (phaseFlipProb q) → 1 < p + q) := by
  rw [pauliEAQuantumBottleneckViolation_eq_div_two, ← bitPhaseFlipBottleneckViolation_def]
  have hle := bitPhaseFlipBottleneckViolation_le_one hp0 hp1 hq0 hq1
  have hiff := bitPhaseFlipBottleneckViolation_eq_one_iff hp0 hp1 hq0 hq1
  refine ⟨by linarith, ?_, fun hpos ↦ ?_⟩
  · rw [← hiff]
    constructor <;> intro h <;> linarith
  · exact one_lt_add_of_bitPhaseFlipBottleneckViolation_pos hp0 hp1 hq0 hq1
      (by linarith)

/-- At $(p, q) = (1 / 2, 1)$ and $(1, 1 / 2)$, the bit-flip/phase-flip bottleneck quantum capacity
is $Q_{\mathrm{E, B}} = 1 / 2$, the quantum-trajectory quantum capacity is $Q_{\mathrm{E, Q}} = 1$
(perfect entanglement-assisted quantum communication), and the quantum bottleneck violation attains
its maximum $V_Q = 1 / 2$. -/
theorem bitPhaseFlipQuantum_at_half_one_and_one_half :
    pauliBottleneckEAQuantumCapacity (bitFlipProb (1 / 2)) (phaseFlipProb 1) = 1 / 2 ∧
      pauliSwitchEAQuantumCapacity (bitFlipProb (1 / 2)) (phaseFlipProb 1) = 1 ∧
      pauliEAQuantumBottleneckViolation (bitFlipProb (1 / 2)) (phaseFlipProb 1) = 1 / 2 ∧
      pauliBottleneckEAQuantumCapacity (bitFlipProb 1) (phaseFlipProb (1 / 2)) = 1 / 2 ∧
      pauliSwitchEAQuantumCapacity (bitFlipProb 1) (phaseFlipProb (1 / 2)) = 1 ∧
      pauliEAQuantumBottleneckViolation (bitFlipProb 1) (phaseFlipProb (1 / 2)) = 1 / 2 := by
  have ⟨hB1, hQ1, hV1⟩ := bitPhaseFlip_at_half_one
  have ⟨hB2, hQ2, hV2⟩ := bitPhaseFlip_at_one_half
  rw [pauliBottleneckEAQuantumCapacity_def, pauliSwitchEAQuantumCapacity_def,
    pauliEAQuantumBottleneckViolation_eq_div_two,
    pauliBottleneckEAQuantumCapacity_def, pauliSwitchEAQuantumCapacity_def,
    pauliEAQuantumBottleneckViolation_eq_div_two,
    pauliBottleneckEACapacity_bitFlipProb_phaseFlipProb,
    pauliSwitchEAClassicalCapacity_bitFlipProb_phaseFlipProb,
    ← bitPhaseFlipBottleneckViolation_def,
    pauliBottleneckEACapacity_bitFlipProb_phaseFlipProb,
    pauliSwitchEAClassicalCapacity_bitFlipProb_phaseFlipProb,
    ← bitPhaseFlipBottleneckViolation_def,
    hB1, hQ1, hV1, hB2, hQ2, hV2]
  norm_num

end BitPhaseFlipQuantumComparison

end Papers.arxiv_2110_08078
end
