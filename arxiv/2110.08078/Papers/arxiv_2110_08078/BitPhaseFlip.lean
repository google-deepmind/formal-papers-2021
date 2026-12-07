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
# Entanglement-Assisted Capacity of Bit-Flip and Phase-Flip Trajectories

This module formalizes Section V.A.1, Corollaries 1–2, Remark 5, and Figures 6–7 of
`arXiv:2110.08078v2` under standard Lean axioms:

1. **Bit-flip and phase-flip channels**: probability distributions (`bitFlipProb`,
   `phaseFlipProb`), Kraus operators and quantum channels (`bitFlipChannel`, `phaseFlipChannel`),
   and single-channel capacity $C_E = 2 - H(\cdot)$.
2. **Corollaries 1 & 2 and Remark 5**: bottleneck capacity (`bitPhaseFlipBottleneckEACapacity`),
   classical-trajectory capacity (`bitPhaseFlipSerialEACapacity`), quantum-trajectory capacity
   (`bitPhaseFlipSwitchEACapacity`), perfect recovery on the $|-\rangle$ branch, and violation of
   the bottleneck capacity.
3. **Capacity gain and bottleneck violation regions (Figs. 6–7)**:
   $G(p, q) = H(p q)$ (`bitPhaseFlipCapacityGain`), positivity on $(0, 1)^2$, maximum $G = 1$
   iff $p q = 1 / 2$, symmetric golden-ratio violation threshold $(\sqrt{5} - 1) / 2 < p < 1$,
   necessity of $p + q > 1$ for violation on $[0, 1]^2$, upper bound $V(p, q) \le 1$, and exact
   maxima at $(1 / 2, 1)$ and $(1, 1 / 2)$.

## Main declarations

- `Papers.arxiv_2110_08078.bitFlipProb`, `Papers.arxiv_2110_08078.bitFlipChannel`,
  `Papers.arxiv_2110_08078.phaseFlipProb`, `Papers.arxiv_2110_08078.phaseFlipChannel`.
- `Papers.arxiv_2110_08078.bitPhaseFlipBottleneckEACapacity`,
  `Papers.arxiv_2110_08078.bitPhaseFlipSerialEACapacity`,
  `Papers.arxiv_2110_08078.bitPhaseFlipSwitchEACapacity`,
  `Papers.arxiv_2110_08078.bitPhaseFlipCapacityGain`,
  `Papers.arxiv_2110_08078.bitPhaseFlipBottleneckViolation`.
- `Papers.arxiv_2110_08078.bitPhaseFlipBottleneckViolation_self_pos_iff_goldenRatio`,
  `Papers.arxiv_2110_08078.one_lt_add_of_bitPhaseFlipBottleneckViolation_pos`,
  `Papers.arxiv_2110_08078.bitPhaseFlipBottleneckViolation_eq_one_iff`.

## Source correspondence

In `main.tex` (Section V.A.1, lines 410–503):
- Eqs. (32)–(33): `bitFlipProb`, `bitFlipChannel`, `phaseFlipProb`, `phaseFlipChannel`.
- Corollary 1 (``, Eq. 34): `bitPhaseFlipSerialEACapacity`,
  `pauliSerialEAClassicalCapacity_bitFlipProb_phaseFlipProb`,
  `bitPhaseFlipSerialEACapacity_eq_two_sub_binEntropyLog2`,
  `bitPhaseFlipSerialEACapacity_le_bottleneck`.
- Corollary 2 (``, Eq. 35) and Remark 5: `bitPhaseFlipSwitchEACapacity`,
  `pauliSwitchEAClassicalCapacity_bitFlipProb_phaseFlipProb`,
  `bitPhaseFlipSwitchEACapacity_eq_add_binEntropyLog2`,
  `pauliMatrix_three_mul_one_conj_pauliSwitchCollapsedMinus_bitPhaseFlip`.
- Figs. 6–7: `bitPhaseFlipCapacityGain_eq_binEntropyLog2_mul`,
  `bitPhaseFlipCapacityGain_eq_one_iff`,
  `bitPhaseFlipBottleneckViolation_self_pos_iff_goldenRatio`,
  `one_lt_add_of_bitPhaseFlipBottleneckViolation_pos`, `bitPhaseFlipBottleneckViolation_eq_one_iff`,
  `bitPhaseFlip_at_half_one`, `bitPhaseFlip_at_one_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2110_08078

section ChannelsAndCorollaries

private lemma mul_logb_mul (b a c : ℝ) :
    (a * c) * Real.logb b (a * c) = c * (a * Real.logb b a) + a * (c * Real.logb b c) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hc : c = 0
    · subst hc; simp
    · rw [Real.logb_mul ha hc]; ring

/-- Four-component Pauli probability vector $(1 - p, p, 0, 0)$ of a quantum bit-flip channel. -/
def bitFlipProb (p : ℝ) : Fin 4 → ℝ := ![1 - p, p, 0, 0]

/-- Definitional unfolding of `bitFlipProb`. -/
lemma bitFlipProb_def (p : ℝ) : bitFlipProb p = ![1 - p, p, 0, 0] := by rfl

/-- `bitFlipProb p 0 = 1 - p`. -/
@[simp, grind =] theorem bitFlipProb_zero (p : ℝ) : bitFlipProb p 0 = 1 - p := by rfl
/-- `bitFlipProb p 1 = p`. -/
@[simp, grind =] theorem bitFlipProb_one (p : ℝ) : bitFlipProb p 1 = p := by rfl
/-- `bitFlipProb p 2 = 0`. -/
@[simp, grind =] theorem bitFlipProb_two (p : ℝ) : bitFlipProb p 2 = 0 := by rfl
/-- `bitFlipProb p 3 = 0`. -/
@[simp, grind =] theorem bitFlipProb_three (p : ℝ) : bitFlipProb p 3 = 0 := by rfl

/-- For $p \in [0, 1]$, `bitFlipProb p` satisfies `IsPauliProb`. -/
theorem isPauliProb_bitFlipProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPauliProb (bitFlipProb p) := by
  rw [isPauliProb_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp <;> linarith, ?_⟩
  rw [Fin.sum_univ_four]; simp

/-- Quantum bit-flip channel $\mathcal{D}_p(\rho) = (1 - p)\rho + p X\rho X$. -/
def bitFlipChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (bitFlipProb p) ρ

/-- Definitional unfolding of `bitFlipChannel`. -/
lemma bitFlipChannel_def (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    bitFlipChannel p ρ = pauliChannel (bitFlipProb p) ρ := by rfl

/-- Explicit operator expansion $\mathcal{D}_p(\rho) = (1 - p)\rho + p X\rho X$. -/
theorem bitFlipChannel_eq (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    bitFlipChannel p ρ =
      ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (pauliMatrix 1 * ρ * pauliMatrix 1) := by
  rw [bitFlipChannel_def, pauliChannel_eq_four_sum]; simp

/-- Four-component Pauli probability vector $(1 - q, 0, 0, q)$ of a quantum phase-flip channel. -/
def phaseFlipProb (q : ℝ) : Fin 4 → ℝ := ![1 - q, 0, 0, q]

/-- Definitional unfolding of `phaseFlipProb`. -/
lemma phaseFlipProb_def (q : ℝ) : phaseFlipProb q = ![1 - q, 0, 0, q] := by rfl

/-- `phaseFlipProb q 0 = 1 - q`. -/
@[simp, grind =] theorem phaseFlipProb_zero (q : ℝ) : phaseFlipProb q 0 = 1 - q := by rfl
/-- `phaseFlipProb q 1 = 0`. -/
@[simp, grind =] theorem phaseFlipProb_one (q : ℝ) : phaseFlipProb q 1 = 0 := by rfl
/-- `phaseFlipProb q 2 = 0`. -/
@[simp, grind =] theorem phaseFlipProb_two (q : ℝ) : phaseFlipProb q 2 = 0 := by rfl
/-- `phaseFlipProb q 3 = q`. -/
@[simp, grind =] theorem phaseFlipProb_three (q : ℝ) : phaseFlipProb q 3 = q := by rfl

/-- For $q \in [0, 1]$, `phaseFlipProb q` satisfies `IsPauliProb`. -/
theorem isPauliProb_phaseFlipProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsPauliProb (phaseFlipProb q) := by
  rw [isPauliProb_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp <;> linarith, ?_⟩
  rw [Fin.sum_univ_four]; simp

/-- Quantum phase-flip channel $\mathcal{E}_q(\rho) = (1 - q)\rho + q Z\rho Z$. -/
def phaseFlipChannel (q : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (phaseFlipProb q) ρ

/-- Definitional unfolding of `phaseFlipChannel`. -/
lemma phaseFlipChannel_def (q : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseFlipChannel q ρ = pauliChannel (phaseFlipProb q) ρ := by rfl

/-- Explicit operator expansion $\mathcal{E}_q(\rho) = (1 - q)\rho + q Z\rho Z$. -/
theorem phaseFlipChannel_eq (q : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseFlipChannel q ρ =
      ((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (pauliMatrix 3 * ρ * pauliMatrix 3) := by
  rw [phaseFlipChannel_def, pauliChannel_eq_four_sum]; simp

/-- Entanglement-assisted classical capacity of a single bit-flip channel: $C_E(\mathcal{D}_p) = 2
- H(p)$. -/
@[simp, grind =] theorem pauliEAClassicalCapacity_bitFlipProb (p : ℝ) :
    pauliEAClassicalCapacity (bitFlipProb p) = 2 - binEntropyLog2 p := by
  rw [pauliEAClassicalCapacity_def, binEntropyLog2_def]; simp; ring

/-- Entanglement-assisted classical capacity of a single phase-flip channel: $C_E(\mathcal{E}_q) =
2 - H(q)$. -/
@[simp, grind =] theorem pauliEAClassicalCapacity_phaseFlipProb (q : ℝ) :
    pauliEAClassicalCapacity (phaseFlipProb q) = 2 - binEntropyLog2 q := by
  rw [pauliEAClassicalCapacity_def, binEntropyLog2_def]; simp; ring

/-- Closed-form bottleneck entanglement-assisted classical capacity $C_{\mathrm{E, B}}(p, q) =
\min\{2 - H(p), 2 - H(q)\}$ of a bit-flip channel and a phase-flip channel. -/
def bitPhaseFlipBottleneckEACapacity (p q : ℝ) : ℝ :=
  min (2 - binEntropyLog2 p) (2 - binEntropyLog2 q)

/-- Definitional unfolding of `bitPhaseFlipBottleneckEACapacity`. -/
lemma bitPhaseFlipBottleneckEACapacity_def (p q : ℝ) :
    bitPhaseFlipBottleneckEACapacity p q =
      min (2 - binEntropyLog2 p) (2 - binEntropyLog2 q) := by rfl

/-- Specializing `pauliBottleneckEACapacity` to `bitFlipProb p` and `phaseFlipProb q` yields
`bitPhaseFlipBottleneckEACapacity p q`. -/
@[simp, grind =] theorem pauliBottleneckEACapacity_bitFlipProb_phaseFlipProb (p q : ℝ) :
    pauliBottleneckEACapacity (bitFlipProb p) (phaseFlipProb q) =
      bitPhaseFlipBottleneckEACapacity p q := by
  rw [pauliBottleneckEACapacity_def, bottleneckCapacity_def, pauliEAClassicalCapacity_bitFlipProb,
    pauliEAClassicalCapacity_phaseFlipProb, bitPhaseFlipBottleneckEACapacity_def]

/-- Expression of `bitPhaseFlipBottleneckEACapacity p q` as $2 - \max\{H(p), H(q)\}$. -/
theorem bitPhaseFlipBottleneckEACapacity_eq_two_sub_max (p q : ℝ) :
    bitPhaseFlipBottleneckEACapacity p q = 2 - max (binEntropyLog2 p) (binEntropyLog2 q) := by
  rw [bitPhaseFlipBottleneckEACapacity_def]
  rcases le_total (binEntropyLog2 p) (binEntropyLog2 q) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- Symmetric evaluation $C_{\mathrm{E, B}}(p, p) = 2 - H(p)$ for $p = q$. -/
@[simp, grind =] theorem bitPhaseFlipBottleneckEACapacity_self (p : ℝ) :
    bitPhaseFlipBottleneckEACapacity p p = 2 - binEntropyLog2 p :=
  min_self (2 - binEntropyLog2 p)

/-- Serial Pauli coefficient $A_0 = (1 - p)(1 - q)$ for bit-flip and phase-flip channels. -/
theorem serialPauliCoeff_bitFlipProb_phaseFlipProb_zero (p q : ℝ) :
    serialPauliCoeff (bitFlipProb p) (phaseFlipProb q) 0 = (1 - p) * (1 - q) := by simp
/-- Serial Pauli coefficient $A_1 = p(1 - q)$ for bit-flip and phase-flip channels. -/
theorem serialPauliCoeff_bitFlipProb_phaseFlipProb_one (p q : ℝ) :
    serialPauliCoeff (bitFlipProb p) (phaseFlipProb q) 1 = p * (1 - q) := by simp
/-- Serial Pauli coefficient $A_2 = p q$ for bit-flip and phase-flip channels. -/
theorem serialPauliCoeff_bitFlipProb_phaseFlipProb_two (p q : ℝ) :
    serialPauliCoeff (bitFlipProb p) (phaseFlipProb q) 2 = p * q := by simp
/-- Serial Pauli coefficient $A_3 = (1 - p) q$ for bit-flip and phase-flip channels. -/
theorem serialPauliCoeff_bitFlipProb_phaseFlipProb_three (p q : ℝ) :
    serialPauliCoeff (bitFlipProb p) (phaseFlipProb q) 3 = (1 - p) * q := by simp

/-- Closed-form entanglement-assisted classical capacity $C_{\mathrm{E, C}}(p, q)$ of a bit-flip
channel and a phase-flip channel over a classical trajectory. -/
def bitPhaseFlipSerialEACapacity (p q : ℝ) : ℝ :=
  2 + ((1 - p) * (1 - q)) * Real.logb 2 ((1 - p) * (1 - q)) +
    (p * (1 - q)) * Real.logb 2 (p * (1 - q)) +
    ((1 - p) * q) * Real.logb 2 ((1 - p) * q) +
    (p * q) * Real.logb 2 (p * q)

/-- Definitional unfolding of `bitPhaseFlipSerialEACapacity`. -/
lemma bitPhaseFlipSerialEACapacity_def (p q : ℝ) :
    bitPhaseFlipSerialEACapacity p q =
      2 + ((1 - p) * (1 - q)) * Real.logb 2 ((1 - p) * (1 - q)) +
        (p * (1 - q)) * Real.logb 2 (p * (1 - q)) +
        ((1 - p) * q) * Real.logb 2 ((1 - p) * q) +
        (p * q) * Real.logb 2 (p * q) := by rfl

/-- Entanglement-assisted classical communication capacity of a bit-flip channel and a phase-flip
channel over a classical trajectory equals `bitPhaseFlipSerialEACapacity p q`. -/
@[simp, grind =] theorem pauliSerialEAClassicalCapacity_bitFlipProb_phaseFlipProb (p q : ℝ) :
    pauliSerialEAClassicalCapacity (bitFlipProb p) (phaseFlipProb q) =
      bitPhaseFlipSerialEACapacity p q := by
  rw [pauliSerialEAClassicalCapacity_def, bitPhaseFlipSerialEACapacity_def]
  simp only [serialPauliCoeff_bitFlipProb_phaseFlipProb_zero,
    serialPauliCoeff_bitFlipProb_phaseFlipProb_one,
    serialPauliCoeff_bitFlipProb_phaseFlipProb_two,
    serialPauliCoeff_bitFlipProb_phaseFlipProb_three]
  ring

/-- Additive binary-entropy decomposition $C_{\mathrm{E, C}}(p, q) = 2 - H(p) - H(q)$ for bit-flip
and phase-flip channels. -/
theorem bitPhaseFlipSerialEACapacity_eq_two_sub_binEntropyLog2 (p q : ℝ) :
    bitPhaseFlipSerialEACapacity p q = 2 - binEntropyLog2 p - binEntropyLog2 q := by
  rw [bitPhaseFlipSerialEACapacity_def, mul_logb_mul 2 (1 - p) (1 - q),
    mul_logb_mul 2 p (1 - q), mul_logb_mul 2 (1 - p) q, mul_logb_mul 2 p q,
    binEntropyLog2_def, binEntropyLog2_def]
  ring

/-- For $p, q \in [0, 1]$, the classical-trajectory capacity of bit-flip and phase-flip channels
cannot exceed the bottleneck capacity ($C_{\mathrm{E, C}}(p, q) \le C_{\mathrm{E, B}}(p, q)$). -/
theorem bitPhaseFlipSerialEACapacity_le_bottleneck {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bitPhaseFlipSerialEACapacity p q ≤ bitPhaseFlipBottleneckEACapacity p q := by
  rw [bitPhaseFlipSerialEACapacity_eq_two_sub_binEntropyLog2, bitPhaseFlipBottleneckEACapacity_def]
  exact le_min (by linarith [binEntropyLog2_nonneg hq0 hq1])
    (by linarith [binEntropyLog2_nonneg hp0 hp1])

/-- Quantum-switch commuting coefficient $A_0^+ = (1 - p)(1 - q)$ for bit-flip and phase-flip
channels. -/
theorem switchPauliPlusCoeff_bitFlipProb_phaseFlipProb_zero (p q : ℝ) :
    switchPauliPlusCoeff (bitFlipProb p) (phaseFlipProb q) 0 = (1 - p) * (1 - q) := by simp
/-- Quantum-switch commuting coefficient $A_1^+ = p(1 - q)$ for bit-flip and phase-flip channels.
-/
theorem switchPauliPlusCoeff_bitFlipProb_phaseFlipProb_one (p q : ℝ) :
    switchPauliPlusCoeff (bitFlipProb p) (phaseFlipProb q) 1 = p * (1 - q) := by simp
/-- Quantum-switch commuting coefficient $A_2^+ = 0$ for bit-flip and phase-flip channels. -/
theorem switchPauliPlusCoeff_bitFlipProb_phaseFlipProb_two (p q : ℝ) :
    switchPauliPlusCoeff (bitFlipProb p) (phaseFlipProb q) 2 = 0 := by simp
/-- Quantum-switch commuting coefficient $A_3^+ = (1 - p) q$ for bit-flip and phase-flip
channels. -/
theorem switchPauliPlusCoeff_bitFlipProb_phaseFlipProb_three (p q : ℝ) :
    switchPauliPlusCoeff (bitFlipProb p) (phaseFlipProb q) 3 = (1 - p) * q := by simp
/-- Quantum-switch anticommuting coefficient $A_1^- = 0$ for bit-flip and phase-flip channels. -/
theorem switchPauliMinusCoeff_bitFlipProb_phaseFlipProb_one (p q : ℝ) :
    switchPauliMinusCoeff (bitFlipProb p) (phaseFlipProb q) 1 = 0 := by simp
/-- Quantum-switch anticommuting coefficient $A_2^- = p q$ for bit-flip and phase-flip channels.
-/
theorem switchPauliMinusCoeff_bitFlipProb_phaseFlipProb_two (p q : ℝ) :
    switchPauliMinusCoeff (bitFlipProb p) (phaseFlipProb q) 2 = p * q := by simp
/-- Quantum-switch anticommuting coefficient $A_3^- = 0$ for bit-flip and phase-flip channels. -/
theorem switchPauliMinusCoeff_bitFlipProb_phaseFlipProb_three (p q : ℝ) :
    switchPauliMinusCoeff (bitFlipProb p) (phaseFlipProb q) 3 = 0 := by simp

/-- Control-qubit $|+\rangle\langle+|$ measurement probability $\alpha = 1 - p q$ for bit-flip and
phase-flip channels. -/
@[simp, grind =] theorem switchAlpha_bitFlipProb_phaseFlipProb (p q : ℝ) :
    switchAlpha (bitFlipProb p) (phaseFlipProb q) = 1 - p * q := by
  rw [switchAlpha_def]; simp; ring

/-- Whenever $p q \ne 0$, measuring $|-\rangle\langle -|$ on the control qubit collapses the
bit-flip/phase-flip quantum switch to a pure $Y$ Pauli channel, so applying $X Z = -i Y$ recovers
$\rho$ identically and yields full $2$-bit entanglement-assisted capacity. -/
theorem pauliMatrix_three_mul_one_conj_pauliSwitchCollapsedMinus_bitPhaseFlip {p q : ℝ}
    (hpq : p * q ≠ 0) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliMatrix 1 * pauliMatrix 3) *
        pauliSwitchCollapsedMinus (bitFlipProb p) (phaseFlipProb q) ρ *
        (pauliMatrix 1 * pauliMatrix 3)ᴴ = ρ ∧
      pauliEAClassicalCapacity
          (switchCollapsedMinusProb (bitFlipProb p) (phaseFlipProb q)) = 2 := by
  have hprob : switchCollapsedMinusProb (bitFlipProb p) (phaseFlipProb q) = ![0, 0, 1, 0] := by
    ext i; fin_cases i
    · simp [switchCollapsedMinusProb_apply]
    · simp [switchCollapsedMinusProb_apply]
    · simp [switchCollapsedMinusProb_apply, div_self hpq]
    · simp [switchCollapsedMinusProb_apply]
  have hch : pauliSwitchCollapsedMinus (bitFlipProb p) (phaseFlipProb q) ρ =
      pauliMatrix 2 * ρ * pauliMatrix 2 := by
    rw [pauliSwitchCollapsedMinus_eq_pauliChannel, hprob, pauliChannel_eq_four_sum]
    simp
  refine ⟨?_, ?_⟩
  · rw [hch, pauliMatrix_one_mul_three, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, Matrix.conjTranspose_smul, conjTranspose_pauliMatrix,
      RCLike.star_def, Complex.conj_I, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    calc pauliMatrix 2 * (pauliMatrix 2 * ρ * pauliMatrix 2) * pauliMatrix 2
      _ = (pauliMatrix 2 * pauliMatrix 2) * ρ * (pauliMatrix 2 * pauliMatrix 2) := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by rw [pauliMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
  · rw [hprob, pauliEAClassicalCapacity_def]; simp

/-- Closed-form entanglement-assisted classical capacity $C_{\mathrm{E, Q}}(p, q)$ of a bit-flip
channel and a phase-flip channel over a quantum trajectory. -/
def bitPhaseFlipSwitchEACapacity (p q : ℝ) : ℝ :=
  2 + binEntropyLog2 (1 - p * q) +
    ((1 - p) * (1 - q)) * Real.logb 2 ((1 - p) * (1 - q)) +
    (p * (1 - q)) * Real.logb 2 (p * (1 - q)) +
    ((1 - p) * q) * Real.logb 2 ((1 - p) * q) +
    (p * q) * Real.logb 2 (p * q)

/-- Definitional unfolding of `bitPhaseFlipSwitchEACapacity`. -/
lemma bitPhaseFlipSwitchEACapacity_def (p q : ℝ) :
    bitPhaseFlipSwitchEACapacity p q =
      2 + binEntropyLog2 (1 - p * q) +
        ((1 - p) * (1 - q)) * Real.logb 2 ((1 - p) * (1 - q)) +
        (p * (1 - q)) * Real.logb 2 (p * (1 - q)) +
        ((1 - p) * q) * Real.logb 2 ((1 - p) * q) +
        (p * q) * Real.logb 2 (p * q) := by rfl

/-- Entanglement-assisted classical communication capacity of a bit-flip channel and a phase-flip
channel over a quantum trajectory equals `bitPhaseFlipSwitchEACapacity p q`. -/
@[simp, grind =] theorem pauliSwitchEAClassicalCapacity_bitFlipProb_phaseFlipProb (p q : ℝ) :
    pauliSwitchEAClassicalCapacity (bitFlipProb p) (phaseFlipProb q) =
      bitPhaseFlipSwitchEACapacity p q := by
  rw [pauliSwitchEAClassicalCapacity_def, bitPhaseFlipSwitchEACapacity_def]
  simp only [switchAlpha_bitFlipProb_phaseFlipProb,
    switchPauliPlusCoeff_bitFlipProb_phaseFlipProb_zero,
    switchPauliPlusCoeff_bitFlipProb_phaseFlipProb_one,
    switchPauliPlusCoeff_bitFlipProb_phaseFlipProb_two,
    switchPauliPlusCoeff_bitFlipProb_phaseFlipProb_three,
    switchPauliMinusCoeff_bitFlipProb_phaseFlipProb_one,
    switchPauliMinusCoeff_bitFlipProb_phaseFlipProb_two,
    switchPauliMinusCoeff_bitFlipProb_phaseFlipProb_three, zero_mul]
  ring

/-- Relation $C_{\mathrm{E, Q}}(p, q) = C_{\mathrm{E, C}}(p, q) + H(1 - p q)$ for bit-flip and
phase-flip channels. -/
theorem bitPhaseFlipSwitchEACapacity_eq_add_binEntropyLog2 (p q : ℝ) :
    bitPhaseFlipSwitchEACapacity p q =
      bitPhaseFlipSerialEACapacity p q + binEntropyLog2 (1 - p * q) := by
  rw [bitPhaseFlipSwitchEACapacity_def, bitPhaseFlipSerialEACapacity_def]; ring

/-- Relation $C_{\mathrm{E, Q}}(p, q) = C_{\mathrm{E, C}}(p, q) + H(p q)$ for bit-flip and
phase-flip channels. -/
theorem bitPhaseFlipSwitchEACapacity_eq_add_binEntropyLog2_mul (p q : ℝ) :
    bitPhaseFlipSwitchEACapacity p q =
      bitPhaseFlipSerialEACapacity p q + binEntropyLog2 (p * q) := by
  rw [bitPhaseFlipSwitchEACapacity_eq_add_binEntropyLog2, binEntropyLog2_one_sub]

/-- Binary-entropy expansion $C_{\mathrm{E, Q}}(p, q) = 2 - H(p) - H(q) + H(p q)$ for bit-flip
and phase-flip channels. -/
theorem bitPhaseFlipSwitchEACapacity_eq_two_sub_binEntropyLog2 (p q : ℝ) :
    bitPhaseFlipSwitchEACapacity p q =
      2 - binEntropyLog2 p - binEntropyLog2 q + binEntropyLog2 (p * q) := by
  rw [bitPhaseFlipSwitchEACapacity_eq_add_binEntropyLog2_mul,
    bitPhaseFlipSerialEACapacity_eq_two_sub_binEntropyLog2]

end ChannelsAndCorollaries

section GainAndViolationRegions

/-- Capacity gain $G(p, q)$ of a bit-flip channel and a phase-flip channel over a quantum
trajectory against a classical trajectory. -/
def bitPhaseFlipCapacityGain (p q : ℝ) : ℝ :=
  pauliEACapacityGain (bitFlipProb p) (phaseFlipProb q)

/-- Definitional unfolding of `bitPhaseFlipCapacityGain`. -/
lemma bitPhaseFlipCapacityGain_def (p q : ℝ) :
    bitPhaseFlipCapacityGain p q =
      pauliEACapacityGain (bitFlipProb p) (phaseFlipProb q) := by rfl

/-- Closed-form capacity gain $G(p, q) = H(1 - p q)$ for bit-flip and phase-flip channels. -/
theorem bitPhaseFlipCapacityGain_eq_binEntropyLog2_one_sub (p q : ℝ) :
    bitPhaseFlipCapacityGain p q = binEntropyLog2 (1 - p * q) := by
  rw [bitPhaseFlipCapacityGain_def, pauliEACapacityGain_def,
    pauliSwitchEAClassicalCapacity_bitFlipProb_phaseFlipProb,
    pauliSerialEAClassicalCapacity_bitFlipProb_phaseFlipProb,
    bitPhaseFlipSwitchEACapacity_eq_add_binEntropyLog2, add_sub_cancel_left]

/-- Closed-form capacity gain $G(p, q) = H(p q)$ for bit-flip and phase-flip channels. -/
@[simp, grind =] theorem bitPhaseFlipCapacityGain_eq_binEntropyLog2_mul (p q : ℝ) :
    bitPhaseFlipCapacityGain p q = binEntropyLog2 (p * q) := by
  rw [bitPhaseFlipCapacityGain_eq_binEntropyLog2_one_sub, binEntropyLog2_one_sub]

/-- For all $p, q \in [0, 1]$, the bit-flip/phase-flip capacity gain is nonnegative ($0 \le G(p,
q)$). -/
theorem bitPhaseFlipCapacityGain_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 ≤ bitPhaseFlipCapacityGain p q := by
  rw [bitPhaseFlipCapacityGain_eq_binEntropyLog2_mul]
  exact binEntropyLog2_nonneg (mul_nonneg hp0 hq0) (by nlinarith)

/-- For all $p, q \in (0, 1)$, the bit-flip/phase-flip capacity gain is strictly positive ($0 <
G(p, q)$). -/
theorem bitPhaseFlipCapacityGain_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) : 0 < bitPhaseFlipCapacityGain p q := by
  rw [bitPhaseFlipCapacityGain_eq_binEntropyLog2_mul]
  exact binEntropyLog2_pos (mul_pos hp0 hq0) (by nlinarith)

/-- For all $p, q \in [0, 1]$, the bit-flip/phase-flip capacity gain is at most $1$ bit ($G(p, q)
\le 1$). -/
theorem bitPhaseFlipCapacityGain_le_one {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : bitPhaseFlipCapacityGain p q ≤ 1 := by
  rw [bitPhaseFlipCapacityGain_eq_binEntropyLog2_mul]
  exact binEntropyLog2_le_one (mul_nonneg hp0 hq0) (by nlinarith)

/-- For $p, q \in [0, 1]$, the maximum capacity gain $G(p, q) = 1$ is attained if and only if
$p q = 1 / 2$. -/
theorem bitPhaseFlipCapacityGain_eq_one_iff {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : bitPhaseFlipCapacityGain p q = 1 ↔ p * q = 1 / 2 := by
  rw [bitPhaseFlipCapacityGain_eq_binEntropyLog2_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, binEntropyLog2_one_half]⟩
  by_contra hne
  exact (binEntropyLog2_lt_one (mul_nonneg hp0 hq0) (by nlinarith) hne).ne h

/-- Bottleneck violation $V(p, q)$ of a bit-flip channel and a phase-flip channel over a quantum
trajectory. -/
def bitPhaseFlipBottleneckViolation (p q : ℝ) : ℝ :=
  pauliEABottleneckViolation (bitFlipProb p) (phaseFlipProb q)

/-- Definitional unfolding of `bitPhaseFlipBottleneckViolation`. -/
lemma bitPhaseFlipBottleneckViolation_def (p q : ℝ) :
    bitPhaseFlipBottleneckViolation p q =
      pauliEABottleneckViolation (bitFlipProb p) (phaseFlipProb q) := by rfl

/-- Exact excess of quantum-trajectory capacity over bottleneck capacity for bit-flip and
phase-flip channels: $C_{\mathrm{E, Q}}(p, q) - C_{\mathrm{E, B}}(p, q) = H(p q) - \min\{H(p),
H(q)\}$. -/
theorem bitPhaseFlipSwitchEACapacity_sub_bottleneck (p q : ℝ) :
    bitPhaseFlipSwitchEACapacity p q - bitPhaseFlipBottleneckEACapacity p q =
      binEntropyLog2 (p * q) - min (binEntropyLog2 p) (binEntropyLog2 q) := by
  rw [bitPhaseFlipSwitchEACapacity_eq_two_sub_binEntropyLog2,
    bitPhaseFlipBottleneckEACapacity_eq_two_sub_max]
  linarith [min_add_max (binEntropyLog2 p) (binEntropyLog2 q)]

/-- Closed-form expression $V(p, q) = \max\{0, H(p q) - \min\{H(p), H(q)\}\}$ for the bottleneck
violation of bit-flip and phase-flip channels. -/
theorem bitPhaseFlipBottleneckViolation_eq (p q : ℝ) :
    bitPhaseFlipBottleneckViolation p q =
      max 0 (binEntropyLog2 (p * q) - min (binEntropyLog2 p) (binEntropyLog2 q)) := by
  rw [bitPhaseFlipBottleneckViolation_def, pauliEABottleneckViolation_def,
    pauliSwitchEAClassicalCapacity_bitFlipProb_phaseFlipProb,
    pauliBottleneckEACapacity_bitFlipProb_phaseFlipProb,
    bitPhaseFlipSwitchEACapacity_sub_bottleneck]

/-- For $p = q$, $C_{\mathrm{E, Q}}(p, p) - C_{\mathrm{E, B}}(p, p) = H(p^2) - H(p)$. -/
theorem bitPhaseFlipSwitchEACapacity_sub_bottleneck_self (p : ℝ) :
    bitPhaseFlipSwitchEACapacity p p - bitPhaseFlipBottleneckEACapacity p p =
      binEntropyLog2 (p ^ 2) - binEntropyLog2 p := by
  rw [bitPhaseFlipSwitchEACapacity_sub_bottleneck, min_self, sq]

/-- For $p = q$, $V(p, p) = \max\{0, H(p^2) - H(p)\}$. -/
theorem bitPhaseFlipBottleneckViolation_self (p : ℝ) :
    bitPhaseFlipBottleneckViolation p p = max 0 (binEntropyLog2 (p ^ 2) - binEntropyLog2 p) := by
  rw [bitPhaseFlipBottleneckViolation_eq, min_self, sq]

/-- For $p, q \in [0, 1]$, $H(p) < H(p q)$ if and only if $1 - p < p q$ and $p q < p$. -/
theorem binEntropyLog2_lt_binEntropyLog2_mul_iff_left {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binEntropyLog2 p < binEntropyLog2 (p * q) ↔ 1 - p < p * q ∧ p * q < p := by
  have hpq0 : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hpq_le_p : p * q ≤ p := mul_le_of_le_one_right hp0 hq1
  have hpq1 : p * q ≤ 1 := hpq_le_p.trans hp1
  rw [binEntropyLog2_lt_iff_min_lt hp0 hp1 hpq0 hpq1, lt_min_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hmin : min p (1 - p) = 1 - p :=
      min_eq_right (by
        by_contra hlt
        linarith [min_eq_left (not_le.mp hlt).le])
    rw [hmin] at h1 h2
    exact ⟨h1, by linarith⟩
  · exact ⟨(min_le_right p (1 - p)).trans_lt h1,
      (min_le_right p (1 - p)).trans_lt (by linarith)⟩

/-- Exact characterization of the bottleneck violation region for bit-flip and phase-flip channels
on $[0, 1]^2$: $V(p, q) > 0$ if and only if $(1 - p < p q \land p q < p) \lor (1 - q < p q \land
p q < q)$. -/
theorem bitPhaseFlipBottleneckViolation_pos_iff {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < bitPhaseFlipBottleneckViolation p q ↔
      (1 - p < p * q ∧ p * q < p) ∨ (1 - q < p * q ∧ p * q < q) := by
  rw [bitPhaseFlipBottleneckViolation_eq, lt_max_iff, lt_self_iff_false, false_or, sub_pos,
    min_lt_iff, binEntropyLog2_lt_binEntropyLog2_mul_iff_left hp0 hp1 hq0 hq1,
    mul_comm p q, binEntropyLog2_lt_binEntropyLog2_mul_iff_left hq0 hq1 hp0 hp1, mul_comm q p]

/-- Every point $(p, q) \in [0, 1]^2$ with positive bottleneck violation $V(p, q) > 0$ lies in the
region $p + q > 1$ (and hence $p + q \ge 1$). -/
theorem one_lt_add_of_bitPhaseFlipBottleneckViolation_pos {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpos : 0 < bitPhaseFlipBottleneckViolation p q) :
    1 < p + q := by
  rcases (bitPhaseFlipBottleneckViolation_pos_iff hp0 hp1 hq0 hq1).mp hpos with
    ⟨hp, _⟩ | ⟨hq, _⟩
  · have hpq_le_q : p * q ≤ q := by nlinarith
    linarith
  · have hpq_le_p : p * q ≤ p := by nlinarith
    linarith

/-- Symmetric $p = q \in [0, 1]$ bottleneck violation characterization: $V(p, p) > 0$ if and only
if $1 - p < p^2$ and $p < 1$. -/
theorem bitPhaseFlipBottleneckViolation_self_pos_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < bitPhaseFlipBottleneckViolation p p ↔ 1 - p < p ^ 2 ∧ p < 1 := by
  rw [bitPhaseFlipBottleneckViolation_pos_iff hp0 hp1 hp0 hp1, or_self, ← sq]
  refine and_congr_right fun hsq ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge
    have hp_eq : p = 1 := le_antisymm hp1 (not_lt.mp hge)
    subst hp_eq; norm_num at hlt
  · have hp_pos : 0 < p := by nlinarith
    nlinarith

/-- Golden-ratio characterization of the symmetric $p = q \in [0, 1]$ bottleneck violation region:
$V(p, p) > 0$ if and only if $(\sqrt{5} - 1) / 2 < p < 1$. -/
theorem bitPhaseFlipBottleneckViolation_self_pos_iff_goldenRatio {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 < bitPhaseFlipBottleneckViolation p p ↔ (Real.sqrt 5 - 1) / 2 < p ∧ p < 1 := by
  rw [bitPhaseFlipBottleneckViolation_self_pos_iff hp0 hp1]
  refine and_congr_left fun _ ↦ ?_
  have h5 : ((Real.sqrt 5 / 2) ^ 2 : ℝ) = 5 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq : (1 - p < p ^ 2) ↔ (Real.sqrt 5 / 2) ^ 2 < (p + 1 / 2) ^ 2 := by
    rw [h5]; constructor <;> intro h <;> linarith
  rw [hsq, sq_lt_sq, abs_of_pos (by positivity), abs_of_pos (by linarith)]
  constructor <;> intro h <;> linarith

/-- Numerical golden-ratio threshold: for all $p \in [0.61804, 1)$, $V(p, p) > 0$
(in particular at $p = 3 / 4$). -/
theorem bitPhaseFlipBottleneckViolation_self_pos_of_gt_threshold {p : ℝ}
    (hp0 : (61804 / 100000 : ℝ) ≤ p) (hp1 : p < 1) :
    0 < bitPhaseFlipBottleneckViolation p p := by
  rw [bitPhaseFlipBottleneckViolation_self_pos_iff (by linarith) hp1.le]
  exact ⟨by nlinarith, hp1⟩

/-- For all $p, q \in [0, 1]$, the bit-flip/phase-flip bottleneck violation is at most $1$ bit
($V(p, q) \le 1$). -/
theorem bitPhaseFlipBottleneckViolation_le_one {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : bitPhaseFlipBottleneckViolation p q ≤ 1 := by
  rw [bitPhaseFlipBottleneckViolation_eq]
  have hmin : 0 ≤ min (binEntropyLog2 p) (binEntropyLog2 q) :=
    le_min (binEntropyLog2_nonneg hp0 hp1) (binEntropyLog2_nonneg hq0 hq1)
  have hmul : binEntropyLog2 (p * q) ≤ 1 :=
    binEntropyLog2_le_one (mul_nonneg hp0 hq0) (by nlinarith)
  exact max_le (by norm_num) (by linarith)

/-- For $p, q \in [0, 1]$, the maximum bottleneck violation $V(p, q) = 1$ is attained if and only
if $(p, q) = (1 / 2, 1)$ or $(p, q) = (1, 1 / 2)$. -/
theorem bitPhaseFlipBottleneckViolation_eq_one_iff {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bitPhaseFlipBottleneckViolation p q = 1 ↔ (p = 1 / 2 ∧ q = 1) ∨ (p = 1 ∧ q = 1 / 2) := by
  rw [bitPhaseFlipBottleneckViolation_eq]
  have hmin_ge : 0 ≤ min (binEntropyLog2 p) (binEntropyLog2 q) :=
    le_min (binEntropyLog2_nonneg hp0 hp1) (binEntropyLog2_nonneg hq0 hq1)
  have hmul_le : binEntropyLog2 (p * q) ≤ 1 :=
    binEntropyLog2_le_one (mul_nonneg hp0 hq0) (by nlinarith)
  constructor
  · intro hmax
    have hdiff : binEntropyLog2 (p * q) - min (binEntropyLog2 p) (binEntropyLog2 q) = 1 := by
      rcases max_cases (0 : ℝ)
          (binEntropyLog2 (p * q) - min (binEntropyLog2 p) (binEntropyLog2 q)) with
        ⟨h0, hle⟩ | ⟨h1, _⟩
      · exfalso; linarith
      · exact h1.symm.trans hmax
    have hmul_eq : binEntropyLog2 (p * q) = 1 := by linarith
    have hmin_eq : min (binEntropyLog2 p) (binEntropyLog2 q) = 0 := by linarith
    have hpq_half : p * q = 1 / 2 := by
      by_contra hne
      exact (binEntropyLog2_lt_one (mul_nonneg hp0 hq0) (by nlinarith) hne).ne hmul_eq
    rcases min_cases (binEntropyLog2 p) (binEntropyLog2 q) with ⟨hmp, _⟩ | ⟨hmq, _⟩
    · have hp_zero : binEntropyLog2 p = 0 := hmp.symm.trans hmin_eq
      have hp01 : p = 0 ∨ p = 1 := by
        by_contra hnot; push Not at hnot
        have hp_gt : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hnot.1)
        have hp_lt : p < 1 := lt_of_le_of_ne hp1 hnot.2
        exact (binEntropyLog2_pos hp_gt hp_lt).ne' hp_zero
      rcases hp01 with rfl | rfl
      · exfalso; linarith
      · exact Or.inr ⟨rfl, by linarith⟩
    · have hq_zero : binEntropyLog2 q = 0 := hmq.symm.trans hmin_eq
      have hq01 : q = 0 ∨ q = 1 := by
        by_contra hnot; push Not at hnot
        have hq_gt : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hnot.1)
        have hq_lt : q < 1 := lt_of_le_of_ne hq1 hnot.2
        exact (binEntropyLog2_pos hq_gt hq_lt).ne' hq_zero
      rcases hq01 with rfl | rfl
      · exfalso; linarith
      · exact Or.inl ⟨by linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [mul_one, binEntropyLog2_one_half, binEntropyLog2_one]; norm_num
    · rw [one_mul, binEntropyLog2_one_half, binEntropyLog2_one]; norm_num

/-- At $(p, q) = (1 / 2, 1)$, $C_{\mathrm{E, B}}(1 / 2, 1) = 1$, $C_{\mathrm{E, Q}}(1 / 2, 1) = 2$
(perfect entanglement-assisted communication), and $V(1 / 2, 1) = 1$. -/
theorem bitPhaseFlip_at_half_one :
    bitPhaseFlipBottleneckEACapacity (1 / 2) 1 = 1 ∧
      bitPhaseFlipSwitchEACapacity (1 / 2) 1 = 2 ∧
      bitPhaseFlipBottleneckViolation (1 / 2) 1 = 1 := by
  rw [bitPhaseFlipBottleneckEACapacity_def, bitPhaseFlipSwitchEACapacity_eq_two_sub_binEntropyLog2,
    bitPhaseFlipBottleneckViolation_eq, mul_one, binEntropyLog2_one_half, binEntropyLog2_one]
  norm_num

/-- At $(p, q) = (1, 1 / 2)$, $C_{\mathrm{E, B}}(1, 1 / 2) = 1$, $C_{\mathrm{E, Q}}(1, 1 / 2) = 2$
(perfect entanglement-assisted communication), and $V(1, 1 / 2) = 1$. -/
theorem bitPhaseFlip_at_one_half :
    bitPhaseFlipBottleneckEACapacity 1 (1 / 2) = 1 ∧
      bitPhaseFlipSwitchEACapacity 1 (1 / 2) = 2 ∧
      bitPhaseFlipBottleneckViolation 1 (1 / 2) = 1 := by
  rw [bitPhaseFlipBottleneckEACapacity_def, bitPhaseFlipSwitchEACapacity_eq_two_sub_binEntropyLog2,
    bitPhaseFlipBottleneckViolation_eq, one_mul, binEntropyLog2_one_half, binEntropyLog2_one]
  norm_num

end GainAndViolationRegions

end Papers.arxiv_2110_08078
end
