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

import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Quantum-Trajectory Superdense Coding Capacity, Proposition 2, and Remark 4

This module formalizes Proposition 2, the remainder of Appendix B, and the general comparison
between classical and quantum trajectories (including Remark 4) from `arXiv:2110.08078v2` under
standard Lean axioms:

1. **Extended switch channel and collapsed-branch capacity (Appendix B, Eqs. 57–58)**:
   extended bipartite switch decomposition (`extended_switchChannel_pauliMatrix_projPlus`),
   Bell-plus-Hadamard joint measurement probabilities (`pauliSwitchSuperdenseTransition`), and the
   probability-weighted sum `pauliSwitchEAClassicalCapacity_eq_weighted_sum` and
   `pauliSwitchEAClassicalCapacity_eq_weighted_infoCapacity`.
2. **Eight-outcome quantum-switch superdense coding channel (Proposition 2, Eq. 31)**:
   `pauliSwitchSuperdenseDiscreteChannel`, constant conditional entropy, uniform-input output
   marginals, optimality of `PMF.uniformFintype (Fin 4)`, and identification of
   `InformationTheory.infoCapacity` with `pauliSwitchEAClassicalCapacity`.
3. **Trajectory comparison and Remark 4**:
   the relative-entropy bound `C_{E, C}(p, q) \le C_{E, Q}(p, q)`
   (`pauliSerialEAClassicalCapacity_le_pauliSwitchEAClassicalCapacity`), unconditional necessity of
   a nonzero anticommuting Pauli error pair (`exists_anticomm_pauli_pos_of_serial_lt_switch`), and
   exact equality characterization under $0 < A_0$
   (`pauliSwitchEAClassicalCapacity_eq_pauliSerialEAClassicalCapacity_iff`).

## Main declarations

- `Papers.arxiv_2110_08078.pauliSwitchEAClassicalCapacity_eq_weighted_sum`,
  `Papers.arxiv_2110_08078.pauliSwitchEAClassicalCapacity_eq_weighted_infoCapacity`.
- `Papers.arxiv_2110_08078.pauliSwitchSuperdenseTransition`,
  `Papers.arxiv_2110_08078.pauliSwitchSuperdenseDiscreteChannel`,
  `Papers.arxiv_2110_08078.infoCapacity_pauliSwitchSuperdenseDiscreteChannel`,
  `uniformFintype_mem_optimalInputSet_pauliSwitchSuperdenseDiscreteChannel`.
- `Papers.arxiv_2110_08078.pauliSerialEAClassicalCapacity_le_pauliSwitchEAClassicalCapacity`,
  `Papers.arxiv_2110_08078.exists_anticomm_pauli_pos_of_serial_lt_switch`,
  `Papers.arxiv_2110_08078.pauliSerialEAClassicalCapacity_lt_pauliSwitchEAClassicalCapacity`,
  `Papers.arxiv_2110_08078.pauliSwitchEAClassicalCapacity_eq_pauliSerialEAClassicalCapacity_iff`.

## Source correspondence

In `main.tex` (lines 384–404 and 790–821):
- Appendix B, Eq. (58): `mul_pauliEAClassicalCapacity_switchCollapsedPlusProb`,
  `mul_pauliEAClassicalCapacity_switchCollapsedMinusProb`,
  `pauliSwitchEAClassicalCapacity_eq_weighted_sum`,
  `pauliSwitchEAClassicalCapacity_eq_weighted_infoCapacity`.
- Proposition 2 (``, Eq. 31): `pauliSwitchSuperdenseTransition`,
  `pauliSwitchSuperdenseDiscreteChannel`, `infoCapacity_pauliSwitchSuperdenseDiscreteChannel`.
- Lines 399–403 and Remark 4: `pauliSerialEAClassicalCapacity_le_pauliSwitchEAClassicalCapacity`,
  `pauliSwitchEAClassicalCapacity_eq_pauliSerialEAClassicalCapacity_of_minus_eq_zero`,
  `exists_anticomm_pauli_pos_of_serial_lt_switch`,
  `pauliSerialEAClassicalCapacity_lt_pauliSwitchEAClassicalCapacity`,
  `pauliSwitchEAClassicalCapacity_eq_pauliSerialEAClassicalCapacity_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2110_08078

section WeightedBranchCapacity

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma mul_div_logb_two {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    s * ((a / s) * Real.logb 2 (a / s)) =
      if s = 0 then 0 else a * Real.logb 2 a - a * Real.logb 2 s := by
  split_ifs with hs0
  · subst hs0; simp
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp
    · rw [← mul_assoc, mul_div_cancel₀ _ hs0, Real.logb, Real.log_div ha_pos.ne' hs0,
        Real.logb, Real.logb]
      ring

/-- Weighted capacity identity for the $|+\rangle$-collapsed channel:
$p_{|+\rangle} C_E(\mathcal{S}_{|+\rangle}) = 2\alpha - \alpha \log_2 \alpha +
\sum_{i=0}^3 A_i^+ \log_2 A_i^+$. -/
theorem mul_pauliEAClassicalCapacity_switchCollapsedPlusProb {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    switchAlpha p q * pauliEAClassicalCapacity (switchCollapsedPlusProb p q) =
      2 * switchAlpha p q - switchAlpha p q * Real.logb 2 (switchAlpha p q) +
        (switchPauliPlusCoeff p q 0 * Real.logb 2 (switchPauliPlusCoeff p q 0) +
          switchPauliPlusCoeff p q 1 * Real.logb 2 (switchPauliPlusCoeff p q 1) +
          switchPauliPlusCoeff p q 2 * Real.logb 2 (switchPauliPlusCoeff p q 2) +
          switchPauliPlusCoeff p q 3 * Real.logb 2 (switchPauliPlusCoeff p q 3)) := by
  have hα0 := hp.switchAlpha_nonneg hq
  have h0 := hp.switchPauliPlusCoeff_nonneg hq 0
  have h1 := hp.switchPauliPlusCoeff_nonneg hq 1
  have h2 := hp.switchPauliPlusCoeff_nonneg hq 2
  have h3 := hp.switchPauliPlusCoeff_nonneg hq 3
  rw [pauliEAClassicalCapacity_def]
  simp only [switchCollapsedPlusProb_apply]
  have hexpand : switchAlpha p q *
      (2 + (switchPauliPlusCoeff p q 0 / switchAlpha p q *
          Real.logb 2 (switchPauliPlusCoeff p q 0 / switchAlpha p q) +
        switchPauliPlusCoeff p q 1 / switchAlpha p q *
          Real.logb 2 (switchPauliPlusCoeff p q 1 / switchAlpha p q) +
        switchPauliPlusCoeff p q 2 / switchAlpha p q *
          Real.logb 2 (switchPauliPlusCoeff p q 2 / switchAlpha p q) +
        switchPauliPlusCoeff p q 3 / switchAlpha p q *
          Real.logb 2 (switchPauliPlusCoeff p q 3 / switchAlpha p q))) =
      2 * switchAlpha p q +
        switchAlpha p q * (switchPauliPlusCoeff p q 0 / switchAlpha p q *
          Real.logb 2 (switchPauliPlusCoeff p q 0 / switchAlpha p q)) +
        switchAlpha p q * (switchPauliPlusCoeff p q 1 / switchAlpha p q *
          Real.logb 2 (switchPauliPlusCoeff p q 1 / switchAlpha p q)) +
        switchAlpha p q * (switchPauliPlusCoeff p q 2 / switchAlpha p q *
          Real.logb 2 (switchPauliPlusCoeff p q 2 / switchAlpha p q)) +
        switchAlpha p q * (switchPauliPlusCoeff p q 3 / switchAlpha p q *
          Real.logb 2 (switchPauliPlusCoeff p q 3 / switchAlpha p q)) := by ring
  rw [hexpand, mul_div_logb_two h0 hα0, mul_div_logb_two h1 hα0, mul_div_logb_two h2 hα0,
    mul_div_logb_two h3 hα0]
  split_ifs with hα_zero
  · have hsum := switchAlpha_def p q
    have h0' : switchPauliPlusCoeff p q 0 = 0 := by linarith
    have h1' : switchPauliPlusCoeff p q 1 = 0 := by linarith
    have h2' : switchPauliPlusCoeff p q 2 = 0 := by linarith
    have h3' : switchPauliPlusCoeff p q 3 = 0 := by linarith
    simp [hα_zero, h0', h1', h2', h3']
  · have hsum := switchAlpha_def p q
    rw [hsum]; ring

/-- Weighted capacity identity for the $|-\rangle$-collapsed channel:
$p_{|-\rangle} C_E(\mathcal{S}_{|-\rangle}) = 2(1 - \alpha) - (1 - \alpha) \log_2 (1 - \alpha) +
\sum_{i=1}^3 A_i^- \log_2 A_i^-$. -/
theorem mul_pauliEAClassicalCapacity_switchCollapsedMinusProb {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    (1 - switchAlpha p q) * pauliEAClassicalCapacity (switchCollapsedMinusProb p q) =
      2 * (1 - switchAlpha p q) - (1 - switchAlpha p q) * Real.logb 2 (1 - switchAlpha p q) +
        (switchPauliMinusCoeff p q 1 * Real.logb 2 (switchPauliMinusCoeff p q 1) +
          switchPauliMinusCoeff p q 2 * Real.logb 2 (switchPauliMinusCoeff p q 2) +
          switchPauliMinusCoeff p q 3 * Real.logb 2 (switchPauliMinusCoeff p q 3)) := by
  have h1α : 0 ≤ 1 - switchAlpha p q := sub_nonneg.mpr (hp.switchAlpha_le_one hq)
  have h1 := hp.switchPauliMinusCoeff_nonneg hq 1
  have h2 := hp.switchPauliMinusCoeff_nonneg hq 2
  have h3 := hp.switchPauliMinusCoeff_nonneg hq 3
  rw [pauliEAClassicalCapacity_def]
  simp only [switchCollapsedMinusProb_apply, switchPauliMinusCoeff_zero, zero_div, zero_mul,
    zero_add]
  have hexpand : (1 - switchAlpha p q) *
      (2 + (switchPauliMinusCoeff p q 1 / (1 - switchAlpha p q) *
          Real.logb 2 (switchPauliMinusCoeff p q 1 / (1 - switchAlpha p q)) +
        switchPauliMinusCoeff p q 2 / (1 - switchAlpha p q) *
          Real.logb 2 (switchPauliMinusCoeff p q 2 / (1 - switchAlpha p q)) +
        switchPauliMinusCoeff p q 3 / (1 - switchAlpha p q) *
          Real.logb 2 (switchPauliMinusCoeff p q 3 / (1 - switchAlpha p q)))) =
      2 * (1 - switchAlpha p q) +
        (1 - switchAlpha p q) * (switchPauliMinusCoeff p q 1 / (1 - switchAlpha p q) *
          Real.logb 2 (switchPauliMinusCoeff p q 1 / (1 - switchAlpha p q))) +
        (1 - switchAlpha p q) * (switchPauliMinusCoeff p q 2 / (1 - switchAlpha p q) *
          Real.logb 2 (switchPauliMinusCoeff p q 2 / (1 - switchAlpha p q))) +
        (1 - switchAlpha p q) * (switchPauliMinusCoeff p q 3 / (1 - switchAlpha p q) *
          Real.logb 2 (switchPauliMinusCoeff p q 3 / (1 - switchAlpha p q))) := by ring
  rw [hexpand, mul_div_logb_two h1 h1α, mul_div_logb_two h2 h1α, mul_div_logb_two h3 h1α]
  have hsum := hp.one_sub_switchAlpha hq
  split_ifs with h1α_zero
  · have h1' : switchPauliMinusCoeff p q 1 = 0 := by linarith
    have h2' : switchPauliMinusCoeff p q 2 = 0 := by linarith
    have h3' : switchPauliMinusCoeff p q 3 = 0 := by linarith
    simp [h1α_zero, h1', h2', h3']
  · rw [hsum]; ring

/-- The entanglement-assisted classical capacity $C_{\mathrm{E, Q}}(p, q)$ equals the
probability-weighted sum of the capacities of the collapsed Hadamard-measurement branch channels:
$C_{\mathrm{E, Q}} = p_{|+\rangle} C_E(\mathcal{S}_{|+\rangle}) + p_{|-\rangle}
C_E(\mathcal{S}_{|-\rangle})$. -/
theorem pauliSwitchEAClassicalCapacity_eq_weighted_sum {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSwitchEAClassicalCapacity p q =
      switchAlpha p q * pauliEAClassicalCapacity (switchCollapsedPlusProb p q) +
        (1 - switchAlpha p q) * pauliEAClassicalCapacity (switchCollapsedMinusProb p q) := by
  rw [mul_pauliEAClassicalCapacity_switchCollapsedPlusProb hp hq,
    mul_pauliEAClassicalCapacity_switchCollapsedMinusProb hp hq,
    pauliSwitchEAClassicalCapacity_def, binEntropyLog2_def]
  ring

/-- When $0 < \alpha < 1$, `pauliSwitchEAClassicalCapacity p q` equals the $\alpha$-weighted sum of
the Shannon channel capacities of the two collapsed quaternary superdense coding channels. -/
theorem pauliSwitchEAClassicalCapacity_eq_weighted_infoCapacity {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q)
    (hα_pos : 0 < switchAlpha p q) (hα_lt : switchAlpha p q < 1) :
    pauliSwitchEAClassicalCapacity p q =
      switchAlpha p q * InformationTheory.infoCapacity
          (pauliSuperdenseDiscreteChannel (switchCollapsedPlusProb p q)
            (hp.switchCollapsedPlusProb hq hα_pos)) +
        (1 - switchAlpha p q) * InformationTheory.infoCapacity
          (pauliSuperdenseDiscreteChannel (switchCollapsedMinusProb p q)
            (hp.switchCollapsedMinusProb hq hα_lt)) := by
  rw [infoCapacity_pauliSuperdenseDiscreteChannel, infoCapacity_pauliSuperdenseDiscreteChannel]
  exact pauliSwitchEAClassicalCapacity_eq_weighted_sum hp hq

end WeightedBranchCapacity

section EightOutcomeSwitchChannel

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma smul_I_kron_conj (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((Complex.I • A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
        ((Complex.I • A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
        (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := by
  rw [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul]
  simp

private lemma neg_kron_one (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (-A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = -(A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp

private lemma neg_smul_I_kron_conj (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((-(Complex.I • A)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
        ((-(Complex.I • A)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
        (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := by
  rw [neg_kron_one, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, smul_I_kron_conj]

/-- Bipartite extended quantum-switch decomposition for two Pauli channels on $\rho_{AB} \otimes
|+\rangle\langle +|$:
$(\mathcal{S}_{|+\rangle\langle +|}(\mathcal{D}_A, \mathcal{E}_A) \otimes I_B)(\rho_{AB}) =
(\widetilde{\mathcal{S}}_{|+\rangle, A} \otimes I_B)(\rho_{AB}) \otimes |+\rangle\langle +| +
(\widetilde{\mathcal{S}}_{|-\rangle, A} \otimes I_B)(\rho_{AB}) \otimes |-\rangle\langle -|$. -/
theorem extended_switchChannel_pauliMatrix_projPlus {p q : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    switchChannel (extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix))
        (extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix)) projPlus ρ =
      extendedPauliChannel (switchPauliPlusCoeff p q) ρ ⊗ₖ projPlus +
        extendedPauliChannel (switchPauliMinusCoeff p q) ρ ⊗ₖ projMinus := by
  have hterm : ∀ (i j : Fin 4),
      switchKrausOp (extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix))
          (extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix)) (i, j) *
        (ρ ⊗ₖ projPlus) *
        (switchKrausOp (extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix))
          (extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix)) (i, j))ᴴ =
        ((p i * q j : ℝ) : ℂ) •
          ((((pauliMatrix (pauliMulIndex i j) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
            (pauliMatrix (pauliMulIndex i j) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ⊗ₖ
              if pauliCommutes i j then projPlus else projMinus)) := fun i j ↦ by
    rw [switchKrausOp_apply]
    have hscale1 : extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix) i *
          extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix) j =
        ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) •
          ((pauliMatrix i * pauliMatrix j) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      simp only [extendedKrausOp_apply, randomUnitaryKraus_apply, Matrix.smul_kronecker,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← Complex.ofReal_mul, mul_comm (Real.sqrt (q j))]
    have hscale2 : extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix) j *
          extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix) i =
        ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) •
          ((pauliMatrix j * pauliMatrix i) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      simp only [extendedKrausOp_apply, randomUnitaryKraus_apply, Matrix.smul_kronecker,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← Complex.ofReal_mul]
    have hsq : star ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) *
        ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) = ((p i * q j : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      calc (Real.sqrt (p i) * Real.sqrt (q j)) * (Real.sqrt (p i) * Real.sqrt (q j))
        _ = (Real.sqrt (p i) * Real.sqrt (p i)) * (Real.sqrt (q j) * Real.sqrt (q j)) := by ring
        _ = p i * q j := by rw [Real.mul_self_sqrt (hp i), Real.mul_self_sqrt (hq j)]
    have hconj_eq : ((pauliMatrix j * pauliMatrix i) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
          ((pauliMatrix j * pauliMatrix i) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
        (pauliMatrix (pauliMulIndex i j) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
          (pauliMatrix (pauliMulIndex i j) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      induction i using fin4_cases <;> induction j using fin4_cases
      all_goals
        try {
          simp only [pauliMulIndex_zero_left, pauliMulIndex_zero_right, pauliMulIndex_self,
            pauliMatrix_zero, Matrix.one_mul, Matrix.mul_one, pauliMatrix_mul_self,
            Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one]
          done
        }
      · rw [pauliMatrix_two_mul_one, pauliMulIndex_one_two, neg_smul_I_kron_conj,
          Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one]
      · rw [pauliMatrix_three_mul_one, pauliMulIndex_one_three, smul_I_kron_conj,
          Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one]
      · rw [pauliMatrix_one_mul_two, pauliMulIndex_two_one, smul_I_kron_conj,
          Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one]
      · rw [pauliMatrix_three_mul_two, pauliMulIndex_two_three, neg_smul_I_kron_conj,
          Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one]
      · rw [pauliMatrix_one_mul_three, pauliMulIndex_three_one, neg_smul_I_kron_conj,
          Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one]
      · rw [pauliMatrix_two_mul_three, pauliMulIndex_three_two, smul_I_kron_conj,
          Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one]
    cases hcomm : pauliCommutes i j
    · have hanti : extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix) i *
            extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix) j =
          -(extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix) j *
            extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix) i) := by
        rw [hscale1, hscale2, pauliMatrix_mul_anticomm_of_not_pauliCommutes hcomm]
        ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp
      rw [switchKrausOp_conj_projPlus_of_anticommute hanti, hscale2,
        Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
        hsq, hconj_eq, Matrix.smul_kronecker]
      rfl
    · have hcm : extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix) i *
            extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix) j =
          extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix) j *
            extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix) i := by
        rw [hscale1, hscale2, pauliMatrix_mul_comm_of_pauliCommutes hcomm]
      rw [switchKrausOp_conj_projPlus_of_commute hcm, hscale2,
        Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
        hsq, hconj_eq, Matrix.smul_kronecker]
      rfl
  rw [switchChannel_def, krausApply_def, Fintype.sum_prod_type]
  simp_rw [hterm]
  simp only [Fin.sum_univ_four, extendedPauliChannel_def, Matrix.add_kronecker,
    Matrix.smul_kronecker, pauliMulIndex_zero_left, pauliMulIndex_zero_right,
    pauliMulIndex_self, pauliMulIndex_one_two, pauliMulIndex_one_three, pauliMulIndex_two_one,
    pauliMulIndex_two_three, pauliMulIndex_three_one, pauliMulIndex_three_two,
    switchPauliPlusCoeff_zero, switchPauliPlusCoeff_one, switchPauliPlusCoeff_two,
    switchPauliPlusCoeff_three, switchPauliMinusCoeff_zero, switchPauliMinusCoeff_one,
    switchPauliMinusCoeff_two, switchPauliMinusCoeff_three, pauliCommutes_def, Fin.reduceEq,
    or_self, or_true, true_or, or_false, false_or, decide_true, decide_false, ↓reduceIte,
    Bool.false_eq_true]
  push_cast
  module

/-- Joint transition probability $P(b, y \mid x)$ for superdense coding over a quantum trajectory,
where $b \in \mathrm{Bool}$ records the control-qubit Hadamard measurement outcome (`true` for
$|+\rangle\langle +|$, `false` for $|-\rangle\langle -|$) and $y \in \mathrm{Fin}\,4$ records the
Bell-basis measurement outcome. -/
def pauliSwitchSuperdenseTransition (p q : Fin 4 → ℝ) (x : Fin 4) (by_out : Bool × Fin 4) : ℝ :=
  if by_out.1 then pauliSuperdenseTransition (switchPauliPlusCoeff p q) x by_out.2
  else pauliSuperdenseTransition (switchPauliMinusCoeff p q) x by_out.2

/-- Definitional unfolding of `pauliSwitchSuperdenseTransition`. -/
lemma pauliSwitchSuperdenseTransition_def (p q : Fin 4 → ℝ) (x : Fin 4)
    (by_out : Bool × Fin 4) :
    pauliSwitchSuperdenseTransition p q x by_out =
      if by_out.1 then pauliSuperdenseTransition (switchPauliPlusCoeff p q) x by_out.2
      else pauliSuperdenseTransition (switchPauliMinusCoeff p q) x by_out.2 := by rfl

/-- Evaluation of `pauliSwitchSuperdenseTransition p q x (true, y)` on the $|+\rangle$ branch. -/
@[simp, grind =] theorem pauliSwitchSuperdenseTransition_true (p q : Fin 4 → ℝ) (x y : Fin 4) :
    pauliSwitchSuperdenseTransition p q x (true, y) =
      switchPauliPlusCoeff p q (bellPauliSource x y) := by
  simp [pauliSwitchSuperdenseTransition_def]

/-- Evaluation of `pauliSwitchSuperdenseTransition p q x (false, y)` on the $|-\rangle$ branch. -/
@[simp, grind =] theorem pauliSwitchSuperdenseTransition_false (p q : Fin 4 → ℝ) (x y : Fin 4) :
    pauliSwitchSuperdenseTransition p q x (false, y) =
      switchPauliMinusCoeff p q (bellPauliSource x y) := by
  simp [pauliSwitchSuperdenseTransition_def]

/-- Physical Born-rule derivation: measuring `(bellDensity y) ⊗ (if b then projPlus else
projMinus)` after transmitting `bellDensity x` through the extended quantum switch yields
`pauliSwitchSuperdenseTransition p q x (b, y)`. -/
theorem re_trace_bellDensity_kronecker_hadamard_switch {p q : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (x : Fin 4) (b : Bool) (y : Fin 4) :
    RCLike.re (((bellDensity y ⊗ₖ if b then projPlus else projMinus) *
        switchChannel (extendedKrausOp (n := Fin 2) (randomUnitaryKraus p pauliMatrix))
          (extendedKrausOp (n := Fin 2) (randomUnitaryKraus q pauliMatrix))
          projPlus (bellDensity x)).trace) =
      pauliSwitchSuperdenseTransition p q x (b, y) := by
  rw [extended_switchChannel_pauliMatrix_projPlus hp hq, Matrix.mul_add, Matrix.trace_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    Matrix.trace_kronecker]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, projMinus_mul_projPlus, projMinus_mul_projMinus,
      Matrix.trace_zero, mul_zero, zero_add, trace_projMinus, mul_one]
    rw [← pauliSuperdenseTransition_def, pauliSuperdenseTransition_apply,
      pauliSwitchSuperdenseTransition_false]
  · simp only [↓reduceIte, projPlus_mul_projPlus, projPlus_mul_projMinus,
      Matrix.trace_zero, mul_zero, add_zero, trace_projPlus, mul_one]
    rw [← pauliSuperdenseTransition_def, pauliSuperdenseTransition_apply,
      pauliSwitchSuperdenseTransition_true]

/-- Under `IsPauliProb p` and `IsPauliProb q`, all joint transition probabilities
`pauliSwitchSuperdenseTransition p q x by_out` are nonnegative. -/
theorem pauliSwitchSuperdenseTransition_nonneg {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) (x : Fin 4) (by_out : Bool × Fin 4) :
    0 ≤ pauliSwitchSuperdenseTransition p q x by_out := by
  rcases by_out with ⟨b, y⟩
  cases b
  · rw [pauliSwitchSuperdenseTransition_false]; exact hp.switchPauliMinusCoeff_nonneg hq _
  · rw [pauliSwitchSuperdenseTransition_true]; exact hp.switchPauliPlusCoeff_nonneg hq _

/-- Summing any function $f$ over the eight outputs $(b, y) \in \mathrm{Bool} \times
\mathrm{Fin}\,4$ for a fixed input $x \in \mathrm{Fin}\,4$ evaluates to
$\sum_{i=0}^3 f(A_i^+) + \sum_{i=0}^3 f(A_i^-)$. -/
theorem sum_pauliSwitchSuperdenseTransition_comp {α : Type*} [AddCommMonoid α] (f : ℝ → α)
    (p q : Fin 4 → ℝ) (x : Fin 4) :
    (∑ by_out : Bool × Fin 4, f (pauliSwitchSuperdenseTransition p q x by_out)) =
      (∑ i : Fin 4, f (switchPauliPlusCoeff p q i)) +
        ∑ i : Fin 4, f (switchPauliMinusCoeff p q i) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  · exact sum_pauliSuperdenseTransition_comp f (switchPauliPlusCoeff p q) x
  · exact sum_pauliSuperdenseTransition_comp f (switchPauliMinusCoeff p q) x

/-- Row normalization $\sum_{b, y} P(b, y \mid x) = 1$ under `IsPauliProb p` and `IsPauliProb q`.
-/
theorem sum_pauliSwitchSuperdenseTransition_right {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) (x : Fin 4) :
    (∑ by_out : Bool × Fin 4, pauliSwitchSuperdenseTransition p q x by_out) = 1 := by
  rw [sum_pauliSwitchSuperdenseTransition_comp (fun t ↦ t), ← switchAlpha_eq_sum,
    Fin.sum_univ_four, switchPauliMinusCoeff_zero, zero_add, ← hp.one_sub_switchAlpha hq,
    add_sub_cancel]

/-- Eight-outcome discrete memoryless channel `DiscreteChannel (Fin 4) (Bool × Fin 4)` induced by
quantum superdense coding and joint Bell-plus-Hadamard measurement over the quantum switch of two
Pauli channels. -/
def pauliSwitchSuperdenseDiscreteChannel (p q : Fin 4 → ℝ)
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    InformationTheory.DiscreteChannel (Fin 4) (Bool × Fin 4) :=
  fun x ↦ PMF.ofFintype
    (fun by_out : Bool × Fin 4 ↦
      ENNReal.ofReal (pauliSwitchSuperdenseTransition p q x by_out)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun by_out _ ↦
        pauliSwitchSuperdenseTransition_nonneg hp hq x by_out,
        sum_pauliSwitchSuperdenseTransition_right hp hq x, ENNReal.ofReal_one])

/-- Definitional unfolding of `pauliSwitchSuperdenseDiscreteChannel`. -/
lemma pauliSwitchSuperdenseDiscreteChannel_def (p q : Fin 4 → ℝ)
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSwitchSuperdenseDiscreteChannel p q hp hq = fun x ↦ PMF.ofFintype
      (fun by_out : Bool × Fin 4 ↦
        ENNReal.ofReal (pauliSwitchSuperdenseTransition p q x by_out)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun by_out _ ↦
          pauliSwitchSuperdenseTransition_nonneg hp hq x by_out,
          sum_pauliSwitchSuperdenseTransition_right hp hq x, ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `pauliSwitchSuperdenseDiscreteChannel p q hp hq x by_out`. -/
@[simp, grind =] theorem pauliSwitchSuperdenseDiscreteChannel_apply (p q : Fin 4 → ℝ)
    (hp : IsPauliProb p) (hq : IsPauliProb q) (x : Fin 4) (by_out : Bool × Fin 4) :
    pauliSwitchSuperdenseDiscreteChannel p q hp hq x by_out =
      ENNReal.ofReal (pauliSwitchSuperdenseTransition p q x by_out) := by rfl

/-- Real-valued pointwise transition probability of `pauliSwitchSuperdenseDiscreteChannel`. -/
theorem toReal_pauliSwitchSuperdenseDiscreteChannel_apply (p q : Fin 4 → ℝ)
    (hp : IsPauliProb p) (hq : IsPauliProb q) (x : Fin 4) (by_out : Bool × Fin 4) :
    (pauliSwitchSuperdenseDiscreteChannel p q hp hq x by_out).toReal =
      pauliSwitchSuperdenseTransition p q x by_out := by
  rw [pauliSwitchSuperdenseDiscreteChannel_apply,
    ENNReal.toReal_ofReal (pauliSwitchSuperdenseTransition_nonneg hp hq x by_out)]

/-- Every input symbol $x \in \mathrm{Fin}\,4$ of `pauliSwitchSuperdenseDiscreteChannel` has the
same conditional output Shannon entropy
$\sum_{i=0}^3 \mathrm{negMulLog}(A_i^+) + \sum_{i=0}^3 \mathrm{negMulLog}(A_i^-)$. -/
theorem pmfShannonEntropyReal_pauliSwitchSuperdenseDiscreteChannel_apply (p q : Fin 4 → ℝ)
    (hp : IsPauliProb p) (hq : IsPauliProb q) (x : Fin 4) :
    InformationTheory.pmfShannonEntropyReal
        (pauliSwitchSuperdenseDiscreteChannel p q hp hq x) =
      (∑ i : Fin 4, Real.negMulLog (switchPauliPlusCoeff p q i)) +
        ∑ i : Fin 4, Real.negMulLog (switchPauliMinusCoeff p q i) := by
  rw [InformationTheory.pmfShannonEntropyReal_def]
  simp_rw [toReal_pauliSwitchSuperdenseDiscreteChannel_apply]
  exact sum_pauliSwitchSuperdenseTransition_comp Real.negMulLog p q x

private lemma sum_negMulLog_fin_four_le {r : Fin 4 → ℝ} (hr : ∀ y, 0 ≤ r y) :
    (∑ y : Fin 4, Real.negMulLog (r y)) ≤ 4 * Real.negMulLog ((∑ y : Fin 4, r y) / 4) := by
  set S := ∑ y : Fin 4, r y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ ↦ hr y
  rcases hS.eq_or_lt with hS0 | hS_pos
  · have hry : ∀ y : Fin 4, r y = 0 := fun y ↦
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ y)).trans_eq hS0.symm)
        (hr y)
    simp [← hS0, hry]
  · have hS4 : 0 < S / 4 := div_pos hS_pos (by norm_num)
    have hterm : ∀ y : Fin 4, r y - S / 4 ≤ r y * Real.log (r y) - r y * Real.log (S / 4) :=
      fun y ↦ Real.sub_le_mul_log_sub_mul_log (hr y) hS4.le
        (fun h ↦ False.elim (hS4.ne' h))
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hterm y
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_mul] at hsum
    have hS_eq : ∑ x : Fin 4, r x = S := rfl
    rw [hS_eq] at hsum
    have h4 : S - 4 * (S / 4) = 0 := by ring
    rw [h4] at hsum
    simp only [Real.negMulLog_def, neg_mul, Finset.sum_neg_distrib]
    linarith

private lemma four_mul_negMulLog_div_four_add {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (4 * Real.negMulLog (α / 4) + 4 * Real.negMulLog ((1 - α) / 4)) / Real.log 2 =
      2 + binEntropyLog2 α := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := log_two_pos.ne'
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow, Nat.cast_ofNat]
  have hpart : ∀ s : ℝ, 0 ≤ s →
      4 * Real.negMulLog (s / 4) = s * (2 * Real.log 2) - s * Real.log s := fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp
    · rw [Real.negMulLog_def]
      dsimp only
      rw [Real.log_div hs_pos.ne' (by norm_num), hlog4]
      ring
  rw [hpart α h0, hpart (1 - α) (sub_nonneg.mpr h1), binEntropyLog2_def, Real.logb, Real.logb]
  field_simp [hlog2]; ring

/-- For any input distribution $\mu \in \mathrm{PMF}(\mathrm{Fin}\,4)$, the $|+\rangle$-branch
output marginal of `pauliSwitchSuperdenseDiscreteChannel` sums to $\alpha =
\text{switchAlpha}\,p\,q$ and the $|-\rangle$-branch output marginal sums to $1 - \alpha$. -/
theorem sum_channelOutputPMF_pauliSwitchSuperdenseDiscreteChannel
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q) (μ : PMF (Fin 4)) :
    (∑ y : Fin 4, (InformationTheory.channelOutputPMF μ
        (pauliSwitchSuperdenseDiscreteChannel p q hp hq) (true, y)).toReal) = switchAlpha p q ∧
      (∑ y : Fin 4, (InformationTheory.channelOutputPMF μ
        (pauliSwitchSuperdenseDiscreteChannel p q hp hq) (false, y)).toReal) =
        1 - switchAlpha p q := by
  simp_rw [InformationTheory.toReal_channelOutputPMF_apply,
    toReal_pauliSwitchSuperdenseDiscreteChannel_apply]
  have hminus : (∑ i : Fin 4, switchPauliMinusCoeff p q i) = 1 - switchAlpha p q := by
    rw [Fin.sum_univ_four, switchPauliMinusCoeff_zero, zero_add, ← hp.one_sub_switchAlpha hq]
  constructor
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pauliSwitchSuperdenseTransition_true,
      ← pauliSuperdenseTransition_apply, sum_pauliSuperdenseTransition_right, ← switchAlpha_eq_sum,
      ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pauliSwitchSuperdenseTransition_false,
      ← pauliSuperdenseTransition_apply, sum_pauliSuperdenseTransition_right, hminus,
      ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]

/-- Under an equiprobable quaternary source `PMF.uniformFintype (Fin 4)`, the output distribution of
`pauliSwitchSuperdenseDiscreteChannel` evaluates to $\alpha / 4$ on every $(true, y)$ outcome and
$(1 - \alpha) / 4$ on every $(false, y)$ outcome. -/
theorem toReal_channelOutputPMF_uniformFintype_pauliSwitchSuperdenseDiscreteChannel
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q) (b : Bool) (y : Fin 4) :
    (InformationTheory.channelOutputPMF (PMF.uniformFintype (Fin 4))
        (pauliSwitchSuperdenseDiscreteChannel p q hp hq) (b, y)).toReal =
      if b then switchAlpha p q / 4 else (1 - switchAlpha p q) / 4 := by
  rw [InformationTheory.toReal_channelOutputPMF_apply]
  simp_rw [toReal_pauliSwitchSuperdenseDiscreteChannel_apply, PMF.uniformFintype_apply,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_ofNat,
    ← Finset.mul_sum]
  cases b
  · simp_rw [pauliSwitchSuperdenseTransition_false, ← pauliSuperdenseTransition_apply]
    rw [sum_pauliSuperdenseTransition_left, Fin.sum_univ_four, switchPauliMinusCoeff_zero,
      zero_add, ← hp.one_sub_switchAlpha hq]
    simp only [Bool.false_eq_true, ite_false]
    ring
  · simp_rw [pauliSwitchSuperdenseTransition_true, ← pauliSuperdenseTransition_apply]
    rw [sum_pauliSuperdenseTransition_left, ← switchAlpha_eq_sum]
    simp only [ite_true]
    ring

/-- For every input distribution $\mu \in \mathrm{PMF}(\mathrm{Fin}\,4)$, the mutual information
across `pauliSwitchSuperdenseDiscreteChannel p q hp hq` is at most
`pauliSwitchEAClassicalCapacity p q`. -/
theorem channelMutualInfo_pauliSwitchSuperdenseDiscreteChannel_le {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) (μ : PMF (Fin 4)) :
    InformationTheory.channelMutualInfo μ (pauliSwitchSuperdenseDiscreteChannel p q hp hq) ≤
      pauliSwitchEAClassicalCapacity p q := by
  rw [InformationTheory.channelMutualInfo_def]
  have hcond : (∑ x : Fin 4, (μ x).toReal *
      InformationTheory.pmfShannonEntropyReal
        (pauliSwitchSuperdenseDiscreteChannel p q hp hq x)) =
      (∑ i : Fin 4, Real.negMulLog (switchPauliPlusCoeff p q i)) +
        ∑ i : Fin 4, Real.negMulLog (switchPauliMinusCoeff p q i) := by
    simp_rw [pmfShannonEntropyReal_pauliSwitchSuperdenseDiscreteChannel_apply, ← Finset.sum_mul,
      μ.sum_toReal_eq_one, one_mul]
  set ν := InformationTheory.channelOutputPMF μ (pauliSwitchSuperdenseDiscreteChannel p q hp hq)
  have hout : InformationTheory.pmfShannonEntropyReal ν ≤
      4 * Real.negMulLog (switchAlpha p q / 4) +
        4 * Real.negMulLog ((1 - switchAlpha p q) / 4) := by
    rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool,
      add_comm]
    have hplus := sum_negMulLog_fin_four_le (r := fun y ↦ (ν (true, y)).toReal)
      (fun y ↦ ENNReal.toReal_nonneg)
    have hminus := sum_negMulLog_fin_four_le (r := fun y ↦ (ν (false, y)).toReal)
      (fun y ↦ ENNReal.toReal_nonneg)
    rw [(sum_channelOutputPMF_pauliSwitchSuperdenseDiscreteChannel hp hq μ).1] at hplus
    rw [(sum_channelOutputPMF_pauliSwitchSuperdenseDiscreteChannel hp hq μ).2] at hminus
    linarith
  rw [hcond]
  have hdiv := div_le_div_of_nonneg_right
    (sub_le_sub_right hout ((∑ i : Fin 4, Real.negMulLog (switchPauliPlusCoeff p q i)) +
      ∑ i : Fin 4, Real.negMulLog (switchPauliMinusCoeff p q i)))
    log_two_pos.le
  rw [sub_div, sub_div,
    four_mul_negMulLog_div_four_add (hp.switchAlpha_nonneg hq) (hp.switchAlpha_le_one hq)] at hdiv
  rw [sub_div]
  refine hdiv.trans_eq ?_
  rw [pauliSwitchEAClassicalCapacity_def, Fin.sum_univ_four, Fin.sum_univ_four,
    switchPauliMinusCoeff_zero, Real.negMulLog_zero]
  simp only [Real.negMulLog_def, Real.logb]
  ring

/-- An equiprobable quaternary source `PMF.uniformFintype (Fin 4)` achieves mutual information
`pauliSwitchEAClassicalCapacity p q` across `pauliSwitchSuperdenseDiscreteChannel p q hp hq`. -/
@[simp, grind =] theorem channelMutualInfo_uniformFintype_pauliSwitchSuperdenseDiscreteChannel
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q) :
    InformationTheory.channelMutualInfo (PMF.uniformFintype (Fin 4))
        (pauliSwitchSuperdenseDiscreteChannel p q hp hq) =
      pauliSwitchEAClassicalCapacity p q := by
  rw [InformationTheory.channelMutualInfo_def]
  have hcond : (∑ x : Fin 4, (PMF.uniformFintype (Fin 4) x).toReal *
      InformationTheory.pmfShannonEntropyReal
        (pauliSwitchSuperdenseDiscreteChannel p q hp hq x)) =
      (∑ i : Fin 4, Real.negMulLog (switchPauliPlusCoeff p q i)) +
        ∑ i : Fin 4, Real.negMulLog (switchPauliMinusCoeff p q i) := by
    simp_rw [pmfShannonEntropyReal_pauliSwitchSuperdenseDiscreteChannel_apply, ← Finset.sum_mul,
      (PMF.uniformFintype (Fin 4)).sum_toReal_eq_one, one_mul]
  have hout : InformationTheory.pmfShannonEntropyReal
      (InformationTheory.channelOutputPMF (PMF.uniformFintype (Fin 4))
        (pauliSwitchSuperdenseDiscreteChannel p q hp hq)) =
      4 * Real.negMulLog (switchAlpha p q / 4) +
        4 * Real.negMulLog ((1 - switchAlpha p q) / 4) := by
    rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [toReal_channelOutputPMF_uniformFintype_pauliSwitchSuperdenseDiscreteChannel,
      ite_true, Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hcond, hout, sub_div,
    four_mul_negMulLog_div_four_add (hp.switchAlpha_nonneg hq) (hp.switchAlpha_le_one hq),
    pauliSwitchEAClassicalCapacity_def, Fin.sum_univ_four, Fin.sum_univ_four,
    switchPauliMinusCoeff_zero, Real.negMulLog_zero]
  simp only [Real.negMulLog_def, Real.logb]
  ring

/-- The Shannon channel capacity `InformationTheory.infoCapacity` of the eight-outcome
quantum-switch superdense coding channel `pauliSwitchSuperdenseDiscreteChannel p q hp hq` equals
`pauliSwitchEAClassicalCapacity p q`. -/
@[simp, grind =] theorem infoCapacity_pauliSwitchSuperdenseDiscreteChannel
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q) :
    InformationTheory.infoCapacity (pauliSwitchSuperdenseDiscreteChannel p q hp hq) =
      pauliSwitchEAClassicalCapacity p q := by
  refine le_antisymm ?_ ?_
  · rw [InformationTheory.infoCapacity_def]
    exact csSup_le ⟨_, ⟨PMF.uniformFintype (Fin 4), rfl⟩⟩ fun _ ⟨μ, hμ⟩ ↦
      hμ ▸ channelMutualInfo_pauliSwitchSuperdenseDiscreteChannel_le hp hq μ
  · rw [← channelMutualInfo_uniformFintype_pauliSwitchSuperdenseDiscreteChannel hp hq]
    exact InformationTheory.channelMutualInfo_le_infoCapacity (PMF.uniformFintype (Fin 4)) _

/-- `PMF.uniformFintype (Fin 4)` is a capacity-achieving input distribution for
`pauliSwitchSuperdenseDiscreteChannel p q hp hq`. -/
theorem uniformFintype_mem_optimalInputSet_pauliSwitchSuperdenseDiscreteChannel
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q) :
    PMF.uniformFintype (Fin 4) ∈
      InformationTheory.optimalInputSet (pauliSwitchSuperdenseDiscreteChannel p q hp hq) := by
  rw [InformationTheory.mem_optimalInputSet_iff,
    channelMutualInfo_uniformFintype_pauliSwitchSuperdenseDiscreteChannel,
    infoCapacity_pauliSwitchSuperdenseDiscreteChannel]

/-- Under `IsPauliProb p` and `IsPauliProb q`, `pauliSwitchEAClassicalCapacity p q` is
nonnegative. -/
theorem IsPauliProb.pauliSwitchEAClassicalCapacity_nonneg {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    0 ≤ pauliSwitchEAClassicalCapacity p q := by
  rw [← infoCapacity_pauliSwitchSuperdenseDiscreteChannel hp hq]
  exact InformationTheory.infoCapacity_nonneg _

/-- Under `IsPauliProb p` and `IsPauliProb q`, `pauliSwitchEAClassicalCapacity p q` is at most $2$
bits. -/
theorem IsPauliProb.pauliSwitchEAClassicalCapacity_le_two {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSwitchEAClassicalCapacity p q ≤ 2 := by
  rw [← infoCapacity_pauliSwitchSuperdenseDiscreteChannel hp hq]
  refine (InformationTheory.infoCapacity_le_logb_card_left _).trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, Real.logb,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ log_two_pos.ne']

end EightOutcomeSwitchChannel

section CapacityComparisonAndRemark4

private lemma sub_mul_le_mul_log_sub {u α A : ℝ} (hu : 0 ≤ u) (hα : u ≤ α) (hA : u ≤ A) :
    u - α * A ≤ u * Real.log u - u * Real.log α - u * Real.log A := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · have : 0 - α * A ≤ 0 := by nlinarith
    simpa using this
  have hα_pos : 0 < α := lt_of_lt_of_le hu_pos hα
  have hA_pos : 0 < A := lt_of_lt_of_le hu_pos hA
  have hprod_pos : 0 < α * A := mul_pos hα_pos hA_pos
  have hkl := Real.sub_le_mul_log_sub_mul_log hu hprod_pos.le
    (fun h ↦ False.elim (hprod_pos.ne' h))
  rw [Real.log_mul hα_pos.ne' hA_pos.ne'] at hkl
  linarith

/-- Quantitative relative-entropy lower bound comparing the quantum-switch capacity and the
classical-trajectory capacity:
$(1 - \alpha) A_0 \le (C_{\mathrm{E, Q}}(p, q) - C_{\mathrm{E, C}}(p, q)) \log 2$. -/
theorem one_sub_switchAlpha_mul_serialPauliCoeff_zero_le_sub_mul_log_two
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q) :
    (1 - switchAlpha p q) * serialPauliCoeff p q 0 ≤
      (pauliSwitchEAClassicalCapacity p q - pauliSerialEAClassicalCapacity p q) * Real.log 2 := by
  have hp0 := hp.switchPauliPlusCoeff_nonneg hq 0
  have hp1 := hp.switchPauliPlusCoeff_nonneg hq 1
  have hp2 := hp.switchPauliPlusCoeff_nonneg hq 2
  have hp3 := hp.switchPauliPlusCoeff_nonneg hq 3
  have hm1 := hp.switchPauliMinusCoeff_nonneg hq 1
  have hm2 := hp.switchPauliMinusCoeff_nonneg hq 2
  have hm3 := hp.switchPauliMinusCoeff_nonneg hq 3
  have hα := switchAlpha_def p q
  have h1α := hp.one_sub_switchAlpha hq
  have hA0 := switchPauliPlusCoeff_add_switchPauliMinusCoeff p q 0
  have hA1 := switchPauliPlusCoeff_add_switchPauliMinusCoeff p q 1
  have hA2 := switchPauliPlusCoeff_add_switchPauliMinusCoeff p q 2
  have hA3 := switchPauliPlusCoeff_add_switchPauliMinusCoeff p q 3
  have hA0_zero : switchPauliMinusCoeff p q 0 = 0 := switchPauliMinusCoeff_zero p q
  have hk0 := sub_mul_le_mul_log_sub hp0 (α := switchAlpha p q)
    (A := serialPauliCoeff p q 0) (by linarith) (by linarith)
  have hk1p := sub_mul_le_mul_log_sub hp1 (α := switchAlpha p q)
    (A := serialPauliCoeff p q 1) (by linarith) (by linarith)
  have hk2p := sub_mul_le_mul_log_sub hp2 (α := switchAlpha p q)
    (A := serialPauliCoeff p q 2) (by linarith) (by linarith)
  have hk3p := sub_mul_le_mul_log_sub hp3 (α := switchAlpha p q)
    (A := serialPauliCoeff p q 3) (by linarith) (by linarith)
  have hk1m := sub_mul_le_mul_log_sub hm1 (α := 1 - switchAlpha p q)
    (A := serialPauliCoeff p q 1) (by linarith) (by linarith)
  have hk2m := sub_mul_le_mul_log_sub hm2 (α := 1 - switchAlpha p q)
    (A := serialPauliCoeff p q 2) (by linarith) (by linarith)
  have hk3m := sub_mul_le_mul_log_sub hm3 (α := 1 - switchAlpha p q)
    (A := serialPauliCoeff p q 3) (by linarith) (by linarith)
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := log_two_pos.ne'
  rw [pauliSwitchEAClassicalCapacity_def, pauliSerialEAClassicalCapacity_def, binEntropyLog2_def]
  simp only [Real.logb]
  generalize Real.log (switchAlpha p q) = Lα, Real.log (1 - switchAlpha p q) = L1α,
    Real.log (serialPauliCoeff p q 0) = LA0, Real.log (serialPauliCoeff p q 1) = LA1,
    Real.log (serialPauliCoeff p q 2) = LA2, Real.log (serialPauliCoeff p q 3) = LA3,
    Real.log (switchPauliPlusCoeff p q 0) = LP0, Real.log (switchPauliPlusCoeff p q 1) = LP1,
    Real.log (switchPauliPlusCoeff p q 2) = LP2, Real.log (switchPauliPlusCoeff p q 3) = LP3,
    Real.log (switchPauliMinusCoeff p q 1) = LM1, Real.log (switchPauliMinusCoeff p q 2) = LM2,
    Real.log (switchPauliMinusCoeff p q 3) = LM3 at hk0 hk1p hk2p hk3p hk1m hk2m hk3m ⊢
  have hlhs_sum : (1 - switchAlpha p q) * serialPauliCoeff p q 0 =
      (switchPauliPlusCoeff p q 0 - switchAlpha p q * serialPauliCoeff p q 0) +
        (switchPauliPlusCoeff p q 1 - switchAlpha p q * serialPauliCoeff p q 1) +
        (switchPauliPlusCoeff p q 2 - switchAlpha p q * serialPauliCoeff p q 2) +
        (switchPauliPlusCoeff p q 3 - switchAlpha p q * serialPauliCoeff p q 3) +
        (switchPauliMinusCoeff p q 1 - (1 - switchAlpha p q) * serialPauliCoeff p q 1) +
        (switchPauliMinusCoeff p q 2 - (1 - switchAlpha p q) * serialPauliCoeff p q 2) +
        (switchPauliMinusCoeff p q 3 - (1 - switchAlpha p q) * serialPauliCoeff p q 3) := by
    rw [hα, ← hA0, hA0_zero, ← hA1, ← hA2, ← hA3]; ring
  have hrhs_sum : ((2 + (-switchAlpha p q * (Lα / Real.log 2) -
        (1 - switchAlpha p q) * (L1α / Real.log 2)) +
      switchPauliPlusCoeff p q 0 * (LP0 / Real.log 2) +
      switchPauliPlusCoeff p q 1 * (LP1 / Real.log 2) +
      switchPauliPlusCoeff p q 2 * (LP2 / Real.log 2) +
      switchPauliPlusCoeff p q 3 * (LP3 / Real.log 2) +
      switchPauliMinusCoeff p q 1 * (LM1 / Real.log 2) +
      switchPauliMinusCoeff p q 2 * (LM2 / Real.log 2) +
      switchPauliMinusCoeff p q 3 * (LM3 / Real.log 2)) -
      (2 + serialPauliCoeff p q 0 * (LA0 / Real.log 2) +
        serialPauliCoeff p q 1 * (LA1 / Real.log 2) +
        serialPauliCoeff p q 2 * (LA2 / Real.log 2) +
        serialPauliCoeff p q 3 * (LA3 / Real.log 2))) * Real.log 2 =
      (switchPauliPlusCoeff p q 0 * LP0 - switchPauliPlusCoeff p q 0 * Lα -
          switchPauliPlusCoeff p q 0 * LA0) +
        (switchPauliPlusCoeff p q 1 * LP1 - switchPauliPlusCoeff p q 1 * Lα -
          switchPauliPlusCoeff p q 1 * LA1) +
        (switchPauliPlusCoeff p q 2 * LP2 - switchPauliPlusCoeff p q 2 * Lα -
          switchPauliPlusCoeff p q 2 * LA2) +
        (switchPauliPlusCoeff p q 3 * LP3 - switchPauliPlusCoeff p q 3 * Lα -
          switchPauliPlusCoeff p q 3 * LA3) +
        (switchPauliMinusCoeff p q 1 * LM1 - switchPauliMinusCoeff p q 1 * L1α -
          switchPauliMinusCoeff p q 1 * LA1) +
        (switchPauliMinusCoeff p q 2 * LM2 - switchPauliMinusCoeff p q 2 * L1α -
          switchPauliMinusCoeff p q 2 * LA2) +
        (switchPauliMinusCoeff p q 3 * LM3 - switchPauliMinusCoeff p q 3 * L1α -
          switchPauliMinusCoeff p q 3 * LA3) := by
    have hmul : ((2 + (-switchAlpha p q * (Lα / Real.log 2) -
          (1 - switchAlpha p q) * (L1α / Real.log 2)) +
        switchPauliPlusCoeff p q 0 * (LP0 / Real.log 2) +
        switchPauliPlusCoeff p q 1 * (LP1 / Real.log 2) +
        switchPauliPlusCoeff p q 2 * (LP2 / Real.log 2) +
        switchPauliPlusCoeff p q 3 * (LP3 / Real.log 2) +
        switchPauliMinusCoeff p q 1 * (LM1 / Real.log 2) +
        switchPauliMinusCoeff p q 2 * (LM2 / Real.log 2) +
        switchPauliMinusCoeff p q 3 * (LM3 / Real.log 2)) -
        (2 + serialPauliCoeff p q 0 * (LA0 / Real.log 2) +
          serialPauliCoeff p q 1 * (LA1 / Real.log 2) +
          serialPauliCoeff p q 2 * (LA2 / Real.log 2) +
          serialPauliCoeff p q 3 * (LA3 / Real.log 2))) * Real.log 2 =
        -switchAlpha p q * Lα - (1 - switchAlpha p q) * L1α +
          switchPauliPlusCoeff p q 0 * LP0 + switchPauliPlusCoeff p q 1 * LP1 +
          switchPauliPlusCoeff p q 2 * LP2 + switchPauliPlusCoeff p q 3 * LP3 +
          switchPauliMinusCoeff p q 1 * LM1 + switchPauliMinusCoeff p q 2 * LM2 +
          switchPauliMinusCoeff p q 3 * LM3 -
          (serialPauliCoeff p q 0 * LA0 + serialPauliCoeff p q 1 * LA1 +
            serialPauliCoeff p q 2 * LA2 + serialPauliCoeff p q 3 * LA3) := by
      field_simp [hlog2]; ring
    rw [hmul, h1α, hα, ← hA0, hA0_zero, ← hA1, ← hA2, ← hA3]; ring
  rw [hlhs_sum, hrhs_sum]
  linarith [hk0, hk1p, hk2p, hk3p, hk1m, hk2m, hk3m]

/-- For any two quantum Pauli channels with distributions $p$ and $q$, the entanglement-assisted
classical communication capacity over a quantum trajectory is at least as large as that over a
classical trajectory ($C_{\mathrm{E, C}}(p, q) \le C_{\mathrm{E, Q}}(p, q)$). -/
theorem pauliSerialEAClassicalCapacity_le_pauliSwitchEAClassicalCapacity
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSerialEAClassicalCapacity p q ≤ pauliSwitchEAClassicalCapacity p q := by
  have h1α : 0 ≤ 1 - switchAlpha p q := sub_nonneg.mpr (hp.switchAlpha_le_one hq)
  have hA0 : 0 ≤ serialPauliCoeff p q 0 := (hp.serialPauliCoeff hq).nonneg 0
  have hprod : 0 ≤ (pauliSwitchEAClassicalCapacity p q - pauliSerialEAClassicalCapacity p q) *
      Real.log 2 :=
    (mul_nonneg h1α hA0).trans
      (one_sub_switchAlpha_mul_serialPauliCoeff_zero_le_sub_mul_log_two hp hq)
  have hsub := nonneg_of_mul_nonneg_left hprod log_two_pos
  linarith

/-- Under `IsPauliProb p` and `IsPauliProb q`, the capacity gain $G(p, q)$ is always nonnegative.
-/
theorem IsPauliProb.pauliEACapacityGain_nonneg {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) : 0 ≤ pauliEACapacityGain p q := by
  rw [pauliEACapacityGain_def, sub_nonneg]
  exact pauliSerialEAClassicalCapacity_le_pauliSwitchEAClassicalCapacity hp hq

/-- Under `IsPauliProb p` and `IsPauliProb q`, $\alpha = \text{switchAlpha}\,p\,q = 1$ if and only
if all three anticommuting branch weights vanish ($A_1^- = A_2^- = A_3^- = 0$). -/
theorem IsPauliProb.switchAlpha_eq_one_iff_minus_eq_zero {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    switchAlpha p q = 1 ↔
      switchPauliMinusCoeff p q 1 = 0 ∧
        switchPauliMinusCoeff p q 2 = 0 ∧
        switchPauliMinusCoeff p q 3 = 0 := by
  have h1 := hp.switchPauliMinusCoeff_nonneg hq 1
  have h2 := hp.switchPauliMinusCoeff_nonneg hq 2
  have h3 := hp.switchPauliMinusCoeff_nonneg hq 3
  have hsum := hp.one_sub_switchAlpha hq
  constructor
  · intro hα; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h10, h20, h30⟩; linarith

/-- When $A_1^- = A_2^- = A_3^- = 0$, the commuting-branch coefficients `switchPauliPlusCoeff p q`
coincide with `serialPauliCoeff p q`. -/
theorem switchPauliPlusCoeff_eq_serialPauliCoeff_of_minus_eq_zero {p q : Fin 4 → ℝ}
    (h1 : switchPauliMinusCoeff p q 1 = 0)
    (h2 : switchPauliMinusCoeff p q 2 = 0)
    (h3 : switchPauliMinusCoeff p q 3 = 0) :
    switchPauliPlusCoeff p q = serialPauliCoeff p q := by
  ext i
  induction i using fin4_cases
  · rw [← switchPauliPlusCoeff_add_switchPauliMinusCoeff p q 0, switchPauliMinusCoeff_zero,
      add_zero]
  · rw [← switchPauliPlusCoeff_add_switchPauliMinusCoeff p q 1, h1, add_zero]
  · rw [← switchPauliPlusCoeff_add_switchPauliMinusCoeff p q 2, h2, add_zero]
  · rw [← switchPauliPlusCoeff_add_switchPauliMinusCoeff p q 3, h3, add_zero]

/-- When all three anticommuting branch weights vanish ($A_1^- = A_2^- = A_3^- = 0$), the quantum
trajectory provides no capacity advantage over the classical trajectory:
$C_{\mathrm{E, Q}}(p, q) = C_{\mathrm{E, C}}(p, q)$. -/
theorem pauliSwitchEAClassicalCapacity_eq_pauliSerialEAClassicalCapacity_of_minus_eq_zero
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q)
    (h1 : switchPauliMinusCoeff p q 1 = 0)
    (h2 : switchPauliMinusCoeff p q 2 = 0)
    (h3 : switchPauliMinusCoeff p q 3 = 0) :
    pauliSwitchEAClassicalCapacity p q = pauliSerialEAClassicalCapacity p q := by
  have hα : switchAlpha p q = 1 :=
    (hp.switchAlpha_eq_one_iff_minus_eq_zero hq).mpr ⟨h1, h2, h3⟩
  have hplus := switchPauliPlusCoeff_eq_serialPauliCoeff_of_minus_eq_zero h1 h2 h3
  rw [pauliSwitchEAClassicalCapacity_def, pauliSerialEAClassicalCapacity_def, hα,
    binEntropyLog2_one, hplus, h1, h2, h3]
  ring

/-- When $\alpha = \text{switchAlpha}\,p\,q = 1$, $C_{\mathrm{E, Q}}(p, q) =
C_{\mathrm{E, C}}(p, q)$. -/
theorem pauliSwitchEAClassicalCapacity_eq_serial_of_switchAlpha_eq_one
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q)
    (hα : switchAlpha p q = 1) :
    pauliSwitchEAClassicalCapacity p q = pauliSerialEAClassicalCapacity p q := by
  rcases (hp.switchAlpha_eq_one_iff_minus_eq_zero hq).mp hα with ⟨h1, h2, h3⟩
  exact pauliSwitchEAClassicalCapacity_eq_pauliSerialEAClassicalCapacity_of_minus_eq_zero
    hp hq h1 h2 h3

/-- Characterization of anticommuting Pauli index pairs: `pauliCommutes i j = false` if and only
if $i \ne 0$, $j \ne 0$, and $i \ne j$. -/
@[simp, grind =] theorem pauliCommutes_eq_false_iff {i j : Fin 4} :
    pauliCommutes i j = false ↔ i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j := by
  rw [pauliCommutes_def, decide_eq_false_iff_not, not_or, not_or]

/-- Unconditional necessity: whenever a quantum trajectory achieves a strict capacity advantage
$C_{\mathrm{E, C}}(p, q) < C_{\mathrm{E, Q}}(p, q)$ (without requiring $0 < A_0$), there exists a
non-commuting pair of non-identity Pauli matrices $\sigma_i, \sigma_j$ ($i, j \in \{1, 2, 3\}$,
$i \ne j$) with strictly positive weights $0 < p_i$ and $0 < q_j$. -/
theorem exists_anticomm_pauli_pos_of_serial_lt_switch {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q)
    (hlt : pauliSerialEAClassicalCapacity p q < pauliSwitchEAClassicalCapacity p q) :
    ∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
      pauliMatrix i * pauliMatrix j = -(pauliMatrix j * pauliMatrix i) ∧ 0 < p i ∧ 0 < q j := by
  have hα : switchAlpha p q ≠ 1 := fun h1 ↦
    hlt.ne' (pauliSwitchEAClassicalCapacity_eq_serial_of_switchAlpha_eq_one hp hq h1)
  have h1α_pos : 0 < 1 - switchAlpha p q :=
    sub_pos.mpr (lt_of_le_of_ne (hp.switchAlpha_le_one hq) hα)
  rw [hp.one_sub_switchAlpha hq] at h1α_pos
  have hp1 := hp.nonneg 1; have hp2 := hp.nonneg 2; have hp3 := hp.nonneg 3
  have hq1 := hq.nonneg 1; have hq2 := hq.nonneg 2; have hq3 := hq.nonneg 3
  simp only [switchPauliMinusCoeff_one, switchPauliMinusCoeff_two,
    switchPauliMinusCoeff_three] at h1α_pos
  have hpos_pair : ∀ i j : Fin 4, pauliCommutes i j = false → 0 < p i * q j →
      ∃ i' j' : Fin 4, i' ≠ 0 ∧ j' ≠ 0 ∧ i' ≠ j' ∧
        pauliMatrix i' * pauliMatrix j' = -(pauliMatrix j' * pauliMatrix i') ∧
        0 < p i' ∧ 0 < q j' := fun i j hc hm ↦
    let ⟨hi0, hj0, hij⟩ := pauliCommutes_eq_false_iff.mp hc
    ⟨i, j, hi0, hj0, hij, pauliMatrix_mul_anticomm_of_not_pauliCommutes hc,
      pos_of_mul_pos_left hm (hq.nonneg j), pos_of_mul_pos_right hm (hp.nonneg i)⟩
  by_contra hnone
  have hz : p 2 * q 3 = 0 ∧ p 3 * q 2 = 0 ∧ p 3 * q 1 = 0 ∧ p 1 * q 3 = 0 ∧
      p 1 * q 2 = 0 ∧ p 2 * q 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hne
      exact hnone (hpos_pair 2 3 (by simp) (lt_of_le_of_ne (mul_nonneg hp2 hq3) (Ne.symm hne)))
    · by_contra hne
      exact hnone (hpos_pair 3 2 (by simp) (lt_of_le_of_ne (mul_nonneg hp3 hq2) (Ne.symm hne)))
    · by_contra hne
      exact hnone (hpos_pair 3 1 (by simp) (lt_of_le_of_ne (mul_nonneg hp3 hq1) (Ne.symm hne)))
    · by_contra hne
      exact hnone (hpos_pair 1 3 (by simp) (lt_of_le_of_ne (mul_nonneg hp1 hq3) (Ne.symm hne)))
    · by_contra hne
      exact hnone (hpos_pair 1 2 (by simp) (lt_of_le_of_ne (mul_nonneg hp1 hq2) (Ne.symm hne)))
    · by_contra hne
      exact hnone (hpos_pair 2 1 (by simp) (lt_of_le_of_ne (mul_nonneg hp2 hq1) (Ne.symm hne)))
  linarith

/-- Strict quantum-trajectory capacity advantage: whenever
$0 < A_0 = \text{serialPauliCoeff}\,p\,q\,0$ and at least one anticommuting Pauli pair has positive
weight ($\text{switchAlpha}\,p\,q < 1$, equivalently $A_1^- + A_2^- + A_3^- > 0$),
$C_{\mathrm{E, C}}(p, q) < C_{\mathrm{E, Q}}(p, q)$. -/
theorem pauliSerialEAClassicalCapacity_lt_pauliSwitchEAClassicalCapacity
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q)
    (hA0 : 0 < serialPauliCoeff p q 0) (hα : switchAlpha p q < 1) :
    pauliSerialEAClassicalCapacity p q < pauliSwitchEAClassicalCapacity p q := by
  have hprod : 0 < (pauliSwitchEAClassicalCapacity p q - pauliSerialEAClassicalCapacity p q) *
      Real.log 2 :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hα) hA0)
      (one_sub_switchAlpha_mul_serialPauliCoeff_zero_le_sub_mul_log_two hp hq)
  have hsub := pos_of_mul_pos_left hprod log_two_pos.le
  linarith

/-- Whenever $0 < A_0 = \text{serialPauliCoeff}\,p\,q\,0$, the quantum-switch capacity equals the
classical-trajectory capacity if and only if all three anticommuting Pauli branch weights vanish
($A_1^- = 0 \land A_2^- = 0 \land A_3^- = 0$). -/
theorem pauliSwitchEAClassicalCapacity_eq_pauliSerialEAClassicalCapacity_iff
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q)
    (hA0 : 0 < serialPauliCoeff p q 0) :
    pauliSwitchEAClassicalCapacity p q = pauliSerialEAClassicalCapacity p q ↔
      switchPauliMinusCoeff p q 1 = 0 ∧
        switchPauliMinusCoeff p q 2 = 0 ∧
        switchPauliMinusCoeff p q 3 = 0 := by
  rw [← hp.switchAlpha_eq_one_iff_minus_eq_zero hq]
  constructor
  · intro heq
    by_contra hne
    have hlt : switchAlpha p q < 1 := lt_of_le_of_ne (hp.switchAlpha_le_one hq) hne
    exact (pauliSerialEAClassicalCapacity_lt_pauliSwitchEAClassicalCapacity hp hq hA0 hlt).ne' heq
  · exact pauliSwitchEAClassicalCapacity_eq_serial_of_switchAlpha_eq_one hp hq

end CapacityComparisonAndRemark4

end Papers.arxiv_2110_08078
end
