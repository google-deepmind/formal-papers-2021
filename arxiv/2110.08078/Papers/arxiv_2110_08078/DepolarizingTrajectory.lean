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

public import Papers.arxiv_2110_08078.TrajectoryDefs

import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Entanglement-Assisted Capacity of Depolarizing Trajectories and Causal Activation

This module formalizes Section V.A.3, Corollaries 5–6, Remarks 7–8, and Figures 10–11 of
`arXiv:2110.08078v2` under standard Lean axioms:

1. **Depolarizing classical and quantum trajectories (Corollaries 5–6, Eqs. 46–47)**:
   composition closure `serialPauliCoeff (depolarizingProb p) (depolarizingProb q) =
   depolarizingProb (p + q - 4 p q / 3)`, classical-trajectory capacity
   (`depolarizingSerialEACapacity`), and quantum-trajectory capacity
   (`depolarizingSwitchEACapacity`).
2. **Causal activation at $p = q = 3 / 4$ (Fig. 10)**:
   at the zero-capacity fully-depolarizing point $p = q = 3 / 4$, $C_{\mathrm{E, B}} = 0$ and
   $C_{\mathrm{E, C}} = 0$, whereas $C_{\mathrm{E, Q}}(3 / 4, 3 / 4) = 9 / 4 - \frac{5}{8}\log_2 5
   - \frac{3}{8}\log_2 3 \in (0.204, 0.205)$ strictly violates the bottleneck capacity.
3. **Strict positivity (Remark 7) and extrema (Remark 8, Fig. 11)**:
   convex-branch lower bound `depolarizingSwitchEACapacity_eq_branch_sum`, boundary
   counterexamples at $(0, 3 / 4)$ and $(3 / 4, 0)$ refuting universal $[0, 1]^2$ positivity,
   strict positivity $C_{\mathrm{E, Q}}(p, q) > 0$ on $(0, 1]^2$ and along $p = q \in [0, 1]$ (plus
   exact characterization on $[0, 1]^2$), and exact/numerical bounds at $(p, q) = (1, 1)$
   ($G(1, 1) \in (0.918, 0.919)$, $V(1, 1) \in (0.528, 0.529)$).

## Main declarations

- `Papers.arxiv_2110_08078.depolarizingSerialEACapacity`,
  `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity`,
  `Papers.arxiv_2110_08078.depolarizingSwitchPlusProb`.
- `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_three_fourths_eq`,
  `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_three_fourths_bounds`,
  `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_boundary_zero_witness`,
  `Papers.arxiv_2110_08078.not_forall_depolarizingSwitchEACapacity_pos`,
  `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_pos`,
  `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_self_pos`,
  `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_pos_iff`.
- `Papers.arxiv_2110_08078.depolarizing_at_one_one`,
  `Papers.arxiv_2110_08078.depolarizing_at_one_one_bounds`.

## Source correspondence

In `main.tex` (Section V.A.3, lines 587–665):
- Corollary 5 (``, Eq. 46): `serialPauliCoeff_depolarizingProb`,
  `depolarizingSerialEACapacity`, `pauliSerialEAClassicalCapacity_depolarizingProb`,
  `depolarizingSerialEACapacity_eq_depolarizingSymbolEACapacity`.
- Corollary 6 (``, Eq. 47): `depolarizingSwitchEACapacity`,
  `pauliSwitchEAClassicalCapacity_depolarizingProb`.
- Causal activation (Fig. 10, lines 636–637): `depolarizingSerialEACapacity_three_fourths`,
  `pauliBottleneckEACapacity_depolarizingProb_three_fourths`,
  `depolarizingSwitchEACapacity_three_fourths_eq`,
  `depolarizingSwitchEACapacity_three_fourths_bounds`,
  `pauliEABottleneckViolation_depolarizingProb_three_fourths_pos`.
- Remark 7 (`0 < C_{E,Q}`): `depolarizingSwitchEACapacity_boundary_zero_witness`,
  `not_forall_depolarizingSwitchEACapacity_pos`, `depolarizingSwitchEACapacity_pos`,
  `depolarizingSwitchEACapacity_self_pos`, `depolarizingSwitchEACapacity_pos_iff`.
- Fig. 11 and Remark 8 (`(1, 1)` bounds): `depolarizing_at_one_one`,
  `depolarizing_at_one_one_bounds`.

## Formalization Notes

- **Remark 7 (`main.tex:656–658`, `arXiv:2110.08078v2`)**: Remark 7
  states unconditionally that $C_{\mathrm{E, Q}}$ is always strictly positive, even when no
  classical information can be sent through an individual channel. On $[0, 1]^2$, both $(0, 3 / 4)$
  and $(3 / 4, 0)$ define valid `IsPauliProb` distributions with zero single-channel capacity
  $C_E(3 / 4) = 0$ and $C_{\mathrm{E, Q}} = 0$
  (`depolarizingSwitchEACapacity_boundary_zero_witness`,
  `not_forall_depolarizingSwitchEACapacity_pos`). The sharp repairs
  `depolarizingSwitchEACapacity_pos` (on $(0, 1]^2$), `depolarizingSwitchEACapacity_self_pos`
  (along $p = q \in [0, 1]$ in Fig. 10), and `depolarizingSwitchEACapacity_pos_iff` (on
  $[0, 1]^2 \setminus \{(0, 3 / 4), (3 / 4, 0)\}$) resolve this discrepancy.
- **Corollary 5 proof (`main.tex:610`, `arXiv:2110.08078v2`)**:
  the substitution sentence writes $p_0 = q_0 = 1 - p$ and
  $p_1 = p_2 = p_3 = q_1 = q_2 = q_3 = p / 3$ (repeating $p$ in place of $q$); Eq. (46)
  (`main.tex:604–607`) and `pauliSerialEAClassicalCapacity_depolarizingProb` use the intended
  asymmetric parameters `depolarizingProb p` and `depolarizingProb q`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2110_08078

section HelperBounds

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma mul_div_logb_div {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    α * ((x / α) * Real.logb 2 (x / α)) = x * Real.logb 2 x - x * Real.logb 2 α := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.logb_div hx hα, ← mul_assoc, mul_div_cancel₀ _ hα]; ring

private lemma logb_two_lt_div_of_pow_lt {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (hpow : x ^ b < (2 : ℝ) ^ a) : Real.logb 2 x < (a : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog := Real.log_lt_log (pow_pos hx b) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [Real.logb, div_lt_iff₀ log_two_pos, div_mul_eq_mul_div, lt_div_iff₀ hb_pos]
  linarith

private lemma div_lt_logb_two_of_lt_pow {x : ℝ} {a b : ℕ} (hb : 0 < b)
    (hpow : (2 : ℝ) ^ a < x ^ b) : (a : ℝ) / (b : ℝ) < Real.logb 2 x := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [Real.logb, lt_div_iff₀ log_two_pos, div_mul_eq_mul_div, div_lt_iff₀ hb_pos]
  linarith

private lemma logb_two_three_bounds :
    (84 / 53 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < (65 / 41 : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using div_lt_logb_two_of_lt_pow (x := 3) (a := 84) (b := 53) (by decide) (by norm_num)
  · simpa using logb_two_lt_div_of_pow_lt (x := 3) (by norm_num) (a := 65) (b := 41)
      (by decide) (by norm_num)

private lemma logb_two_five_bounds :
    (65 / 28 : ℝ) < Real.logb 2 5 ∧ Real.logb 2 5 < (137 / 59 : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using div_lt_logb_two_of_lt_pow (x := 5) (a := 65) (b := 28) (by decide) (by norm_num)
  · simpa using logb_two_lt_div_of_pow_lt (x := 5) (by norm_num) (a := 137) (b := 59)
      (by decide) (by norm_num)

private lemma logb_two_one_fourth : Real.logb 2 (1 / 4 : ℝ) = -2 := by
  rw [Real.logb, show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv,
    Real.log_pow, Nat.cast_ofNat]
  field_simp [log_two_pos.ne']

private lemma logb_two_one_eighth : Real.logb 2 (1 / 8 : ℝ) = -3 := by
  rw [Real.logb, show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.log_inv,
    Real.log_pow, Nat.cast_ofNat]
  field_simp [log_two_pos.ne']

end HelperBounds

section DepolarizingTrajectories

/-- Serial Pauli coefficient $A_0 = 1 - p - q + 4 p q / 3$ for two depolarizing channels. -/
theorem serialPauliCoeff_depolarizingProb_zero (p q : ℝ) :
    serialPauliCoeff (depolarizingProb p) (depolarizingProb q) 0 =
      1 - p - q + 4 * p * q / 3 := by simp; ring
/-- Serial Pauli coefficient $A_1 = (3 p + 3 q - 4 p q) / 9$ for two depolarizing channels. -/
theorem serialPauliCoeff_depolarizingProb_one (p q : ℝ) :
    serialPauliCoeff (depolarizingProb p) (depolarizingProb q) 1 =
      (3 * p + 3 * q - 4 * p * q) / 9 := by simp; ring
/-- Serial Pauli coefficient $A_2 = (3 p + 3 q - 4 p q) / 9$ for two depolarizing channels. -/
theorem serialPauliCoeff_depolarizingProb_two (p q : ℝ) :
    serialPauliCoeff (depolarizingProb p) (depolarizingProb q) 2 =
      (3 * p + 3 * q - 4 * p * q) / 9 := by simp; ring
/-- Serial Pauli coefficient $A_3 = (3 p + 3 q - 4 p q) / 9$ for two depolarizing channels. -/
theorem serialPauliCoeff_depolarizingProb_three (p q : ℝ) :
    serialPauliCoeff (depolarizingProb p) (depolarizingProb q) 3 =
      (3 * p + 3 * q - 4 * p * q) / 9 := by simp; ring

/-- Composition closure of depolarizing Pauli distributions under classical serial composition:
`serialPauliCoeff (depolarizingProb p) (depolarizingProb q) = depolarizingProb (p + q - 4 * p * q /
3)`. -/
theorem serialPauliCoeff_depolarizingProb (p q : ℝ) :
    serialPauliCoeff (depolarizingProb p) (depolarizingProb q) =
      depolarizingProb (p + q - 4 * p * q / 3) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Closed-form entanglement-assisted classical capacity $C_{\mathrm{E, C}}(p, q)$ of two quantum
depolarizing channels over a classical trajectory. -/
def depolarizingSerialEACapacity (p q : ℝ) : ℝ :=
  2 + (1 - p - q + 4 * p * q / 3) * Real.logb 2 (1 - p - q + 4 * p * q / 3) +
    (p + q - 4 * p * q / 3) * Real.logb 2 ((3 * p + 3 * q - 4 * p * q) / 9)

/-- Definitional unfolding of `depolarizingSerialEACapacity`. -/
lemma depolarizingSerialEACapacity_def (p q : ℝ) :
    depolarizingSerialEACapacity p q =
      2 + (1 - p - q + 4 * p * q / 3) * Real.logb 2 (1 - p - q + 4 * p * q / 3) +
        (p + q - 4 * p * q / 3) * Real.logb 2 ((3 * p + 3 * q - 4 * p * q) / 9) := by rfl

/-- Entanglement-assisted classical communication capacity of two quantum depolarizing channels over
a classical trajectory equals `depolarizingSerialEACapacity p q`. -/
@[simp, grind =] theorem pauliSerialEAClassicalCapacity_depolarizingProb (p q : ℝ) :
    pauliSerialEAClassicalCapacity (depolarizingProb p) (depolarizingProb q) =
      depolarizingSerialEACapacity p q := by
  rw [pauliSerialEAClassicalCapacity_def, depolarizingSerialEACapacity_def]
  simp only [serialPauliCoeff_depolarizingProb_zero,
    serialPauliCoeff_depolarizingProb_one,
    serialPauliCoeff_depolarizingProb_two,
    serialPauliCoeff_depolarizingProb_three]
  ring

/-- Identification of `depolarizingSerialEACapacity p q` with the single-channel capacity
`depolarizingSymbolEACapacity (p + q - 4 * p * q / 3)`. -/
theorem depolarizingSerialEACapacity_eq_depolarizingSymbolEACapacity (p q : ℝ) :
    depolarizingSerialEACapacity p q =
      depolarizingSymbolEACapacity (p + q - 4 * p * q / 3) := by
  rw [← pauliSerialEAClassicalCapacity_depolarizingProb,
    pauliSerialEAClassicalCapacity_eq_pauliEAClassicalCapacity,
    serialPauliCoeff_depolarizingProb, pauliEAClassicalCapacity_depolarizingProb]

/-- Quantum-switch commuting coefficient $A_0^+ = 1 - p - q + 4 p q / 3$ for two depolarizing
channels. -/
theorem switchPauliPlusCoeff_depolarizingProb_zero (p q : ℝ) :
    switchPauliPlusCoeff (depolarizingProb p) (depolarizingProb q) 0 =
      1 - p - q + 4 * p * q / 3 := by simp; ring
/-- Quantum-switch commuting coefficient $A_1^+ = (p + q - 2 p q) / 3$ for two depolarizing
channels. -/
theorem switchPauliPlusCoeff_depolarizingProb_one (p q : ℝ) :
    switchPauliPlusCoeff (depolarizingProb p) (depolarizingProb q) 1 =
      (p + q - 2 * p * q) / 3 := by simp; ring
/-- Quantum-switch commuting coefficient $A_2^+ = (p + q - 2 p q) / 3$ for two depolarizing
channels. -/
theorem switchPauliPlusCoeff_depolarizingProb_two (p q : ℝ) :
    switchPauliPlusCoeff (depolarizingProb p) (depolarizingProb q) 2 =
      (p + q - 2 * p * q) / 3 := by simp; ring
/-- Quantum-switch commuting coefficient $A_3^+ = (p + q - 2 p q) / 3$ for two depolarizing
channels. -/
theorem switchPauliPlusCoeff_depolarizingProb_three (p q : ℝ) :
    switchPauliPlusCoeff (depolarizingProb p) (depolarizingProb q) 3 =
      (p + q - 2 * p * q) / 3 := by simp; ring
/-- Quantum-switch anticommuting coefficient $A_1^- = 2 p q / 9$ for two depolarizing channels. -/
theorem switchPauliMinusCoeff_depolarizingProb_one (p q : ℝ) :
    switchPauliMinusCoeff (depolarizingProb p) (depolarizingProb q) 1 = 2 * p * q / 9 := by
  simp; ring
/-- Quantum-switch anticommuting coefficient $A_2^- = 2 p q / 9$ for two depolarizing channels. -/
theorem switchPauliMinusCoeff_depolarizingProb_two (p q : ℝ) :
    switchPauliMinusCoeff (depolarizingProb p) (depolarizingProb q) 2 = 2 * p * q / 9 := by
  simp; ring
/-- Quantum-switch anticommuting coefficient $A_3^- = 2 p q / 9$ for two depolarizing channels. -/
theorem switchPauliMinusCoeff_depolarizingProb_three (p q : ℝ) :
    switchPauliMinusCoeff (depolarizingProb p) (depolarizingProb q) 3 = 2 * p * q / 9 := by
  simp; ring

/-- Control-qubit $|+\rangle\langle+|$ measurement probability $\alpha = 1 - 2 p q / 3$ for two
depolarizing channels. -/
@[simp, grind =] theorem switchAlpha_depolarizingProb (p q : ℝ) :
    switchAlpha (depolarizingProb p) (depolarizingProb q) = 1 - 2 * p * q / 3 := by
  rw [switchAlpha_def]; simp; ring

/-- Closed-form entanglement-assisted classical capacity $C_{\mathrm{E, Q}}(p, q)$ of two quantum
depolarizing channels over a quantum trajectory. -/
def depolarizingSwitchEACapacity (p q : ℝ) : ℝ :=
  2 + binEntropyLog2 (1 - 2 * p * q / 3) +
    (1 - p - q + 4 * p * q / 3) * Real.logb 2 (1 - p - q + 4 * p * q / 3) +
    (p + q - 2 * p * q) * Real.logb 2 ((p + q - 2 * p * q) / 3) +
    (2 * p * q / 3) * Real.logb 2 (2 * p * q / 9)

/-- Definitional unfolding of `depolarizingSwitchEACapacity`. -/
lemma depolarizingSwitchEACapacity_def (p q : ℝ) :
    depolarizingSwitchEACapacity p q =
      2 + binEntropyLog2 (1 - 2 * p * q / 3) +
        (1 - p - q + 4 * p * q / 3) * Real.logb 2 (1 - p - q + 4 * p * q / 3) +
        (p + q - 2 * p * q) * Real.logb 2 ((p + q - 2 * p * q) / 3) +
        (2 * p * q / 3) * Real.logb 2 (2 * p * q / 9) := by rfl

/-- Entanglement-assisted classical communication capacity of two quantum depolarizing channels over
a quantum trajectory equals `depolarizingSwitchEACapacity p q`. -/
@[simp, grind =] theorem pauliSwitchEAClassicalCapacity_depolarizingProb (p q : ℝ) :
    pauliSwitchEAClassicalCapacity (depolarizingProb p) (depolarizingProb q) =
      depolarizingSwitchEACapacity p q := by
  rw [pauliSwitchEAClassicalCapacity_def, depolarizingSwitchEACapacity_def]
  simp only [switchAlpha_depolarizingProb,
    switchPauliPlusCoeff_depolarizingProb_zero,
    switchPauliPlusCoeff_depolarizingProb_one,
    switchPauliPlusCoeff_depolarizingProb_two,
    switchPauliPlusCoeff_depolarizingProb_three,
    switchPauliMinusCoeff_depolarizingProb_one,
    switchPauliMinusCoeff_depolarizingProb_two,
    switchPauliMinusCoeff_depolarizingProb_three]
  ring

end DepolarizingTrajectories

section CausalActivationAndPositivity

/-- At the fully-depolarizing point $p = q = 3 / 4$, the bottleneck entanglement-assisted classical
capacity vanishes ($C_{\mathrm{E, B}}(3 / 4, 3 / 4) = 0$). -/
@[simp, grind =] theorem pauliBottleneckEACapacity_depolarizingProb_three_fourths :
    pauliBottleneckEACapacity (depolarizingProb (3 / 4)) (depolarizingProb (3 / 4)) = 0 := by
  rw [pauliBottleneckEACapacity_def, bottleneckCapacity_def,
    pauliEAClassicalCapacity_depolarizingProb, depolarizingSymbolEACapacity_three_fourths,
    min_self]

/-- At the fully-depolarizing point $p = q = 3 / 4$, the classical-trajectory entanglement-assisted
capacity vanishes ($C_{\mathrm{E, C}}(3 / 4, 3 / 4) = 0$). -/
@[simp, grind =] theorem depolarizingSerialEACapacity_three_fourths :
    depolarizingSerialEACapacity (3 / 4) (3 / 4) = 0 := by
  rw [depolarizingSerialEACapacity_eq_depolarizingSymbolEACapacity,
    show (3 / 4 : ℝ) + 3 / 4 - 4 * (3 / 4) * (3 / 4) / 3 = 3 / 4 by norm_num,
    depolarizingSymbolEACapacity_three_fourths]

/-- Exact closed-form evaluation of the quantum-trajectory capacity at the fully-depolarizing point
$p = q = 3 / 4$: $C_{\mathrm{E, Q}}(3 / 4, 3 / 4) = 9 / 4 - (5 / 8)\log_2 5 - (3 / 8)\log_2 3$. -/
theorem depolarizingSwitchEACapacity_three_fourths_eq :
    depolarizingSwitchEACapacity (3 / 4) (3 / 4) =
      9 / 4 - (5 / 8) * Real.logb 2 5 - (3 / 8) * Real.logb 2 3 := by
  rw [depolarizingSwitchEACapacity_def, binEntropyLog2_def,
    show (1 : ℝ) - 2 * (3 / 4) * (3 / 4) / 3 = 5 / 8 by norm_num,
    show (1 : ℝ) - 5 / 8 = 3 / 8 by norm_num,
    show (1 : ℝ) - 3 / 4 - 3 / 4 + 4 * (3 / 4) * (3 / 4) / 3 = 1 / 4 by norm_num,
    show (3 / 4 : ℝ) + 3 / 4 - 2 * (3 / 4) * (3 / 4) = 3 / 8 by norm_num,
    show (3 / 8 : ℝ) / 3 = 1 / 8 by norm_num,
    show 2 * (3 / 4 : ℝ) * (3 / 4) / 3 = 3 / 8 by norm_num,
    show 2 * (3 / 4 : ℝ) * (3 / 4) / 9 = 1 / 8 by norm_num,
    show (5 / 8 : ℝ) = 5 * (1 / 8) by norm_num,
    show (3 / 8 : ℝ) = 3 * (1 / 8) by norm_num,
    Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num),
    logb_two_one_fourth, logb_two_one_eighth]
  ring

/-- Causal activation of two zero-capacity fully-depolarizing quantum channels ($p = q = 3 / 4$)
over a quantum trajectory: $0.204 < C_{\mathrm{E, Q}}(3 / 4, 3 / 4) < 0.205$. -/
theorem depolarizingSwitchEACapacity_three_fourths_bounds :
    (204 / 1000 : ℝ) < depolarizingSwitchEACapacity (3 / 4) (3 / 4) ∧
      depolarizingSwitchEACapacity (3 / 4) (3 / 4) < (205 / 1000 : ℝ) := by
  rw [depolarizingSwitchEACapacity_three_fourths_eq]
  have ⟨h3l, h3u⟩ := logb_two_three_bounds
  have ⟨h5l, h5u⟩ := logb_two_five_bounds
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of $C_{\mathrm{E, Q}}(3 / 4, 3 / 4)$ (causal activation at $p = q = 3 / 4$).
-/
theorem depolarizingSwitchEACapacity_three_fourths_pos :
    0 < depolarizingSwitchEACapacity (3 / 4) (3 / 4) := by
  linarith [depolarizingSwitchEACapacity_three_fourths_bounds.1]

/-- At $p = q = 3 / 4$, the two zero-capacity depolarizing channels strictly violate the
bottleneck capacity over a quantum trajectory ($0 < V(3 / 4, 3 / 4)$). -/
theorem pauliEABottleneckViolation_depolarizingProb_three_fourths_pos :
    0 < pauliEABottleneckViolation (depolarizingProb (3 / 4)) (depolarizingProb (3 / 4)) := by
  rw [pauliEABottleneckViolation_pos_iff, pauliBottleneckEACapacity_depolarizingProb_three_fourths,
    pauliSwitchEAClassicalCapacity_depolarizingProb]
  exact depolarizingSwitchEACapacity_three_fourths_pos

/-- Conditional $|+\rangle$-branch Pauli distribution of the quantum switch of two depolarizing
channels. -/
def depolarizingSwitchPlusProb (p q : ℝ) : Fin 4 → ℝ :=
  depolarizingProb ((p + q - 2 * p * q) / (1 - 2 * p * q / 3))

/-- Definitional unfolding of `depolarizingSwitchPlusProb`. -/
lemma depolarizingSwitchPlusProb_def (p q : ℝ) :
    depolarizingSwitchPlusProb p q =
      depolarizingProb ((p + q - 2 * p * q) / (1 - 2 * p * q / 3)) := by rfl

/-- For $p, q \in [0, 1]$, `depolarizingSwitchPlusProb p q` satisfies `IsPauliProb`. -/
theorem isPauliProb_depolarizingSwitchPlusProb {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : IsPauliProb (depolarizingSwitchPlusProb p q) := by
  have hpq : p * q ≤ 1 := by nlinarith
  have hα : 0 < 1 - 2 * p * q / 3 := by linarith
  have hnum0 : 0 ≤ p + q - 2 * p * q := by
    have : p + q - 2 * p * q = p * (1 - q) + q * (1 - p) := by ring
    rw [this]; positivity
  have hnum1 : p + q - 2 * p * q ≤ 1 - 2 * p * q / 3 := by
    have : (1 - 2 * p * q / 3) - (p + q - 2 * p * q) = (1 - p) * (1 - q) + p * q / 3 := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1), mul_nonneg hp0 hq0]
  exact isPauliProb_depolarizingProb (div_nonneg hnum0 hα.le) ((div_le_one hα).mpr hnum1)

/-- Convex-branch decomposition of `depolarizingSwitchEACapacity p q` into the $|+\rangle$ branch
capacity and the $|-\rangle$ branch contribution $\frac{2 p q}{3}(2 - \log_2 3)$. -/
theorem depolarizingSwitchEACapacity_eq_branch_sum {p q : ℝ}
    (hα : 1 - 2 * p * q / 3 ≠ 0) :
    depolarizingSwitchEACapacity p q =
      (1 - 2 * p * q / 3) * pauliEAClassicalCapacity (depolarizingSwitchPlusProb p q) +
        (2 * p * q / 3) * (2 - Real.logb 2 3) := by
  set α := 1 - 2 * p * q / 3
  have h0 : 1 - (p + q - 2 * p * q) / α = (1 - p - q + 4 * p * q / 3) / α := by
    rw [one_sub_div hα]; congr 1; ring
  have h1 : (p + q - 2 * p * q) / α / 3 = ((p + q - 2 * p * q) / 3) / α := by ring
  have hminus : -(1 - α) * Real.logb 2 (1 - α) + (2 * p * q / 3) * Real.logb 2 (2 * p * q / 9) =
      -(2 * p * q / 3) * Real.logb 2 3 := by
    have h1α : 1 - α = 2 * p * q / 3 := by ring
    rw [h1α]
    by_cases hpq : 2 * p * q / 3 = 0
    · have hpq9 : 2 * p * q / 9 = 0 := by linarith
      rw [hpq, hpq9]; simp
    · have h9 : (2 * p * q / 9 : ℝ) = (2 * p * q / 3) / 3 := by ring
      rw [h9, Real.logb_div hpq (by norm_num)]; ring
  rw [depolarizingSwitchPlusProb_def, pauliEAClassicalCapacity_depolarizingProb,
    depolarizingSymbolEACapacity_def, h0, h1]
  have hmul0 := mul_div_logb_div hα (1 - p - q + 4 * p * q / 3)
  have hmul1 := mul_div_logb_div hα ((p + q - 2 * p * q) / 3)
  have hlhs : (1 - 2 * p * q / 3) *
      (2 + (1 - p - q + 4 * p * q / 3) / α * Real.logb 2 ((1 - p - q + 4 * p * q / 3) / α) +
        (p + q - 2 * p * q) / α * Real.logb 2 ((p + q - 2 * p * q) / 3 / α)) =
      2 * α + α * ((1 - p - q + 4 * p * q / 3) / α *
        Real.logb 2 ((1 - p - q + 4 * p * q / 3) / α)) +
        3 * (α * (((p + q - 2 * p * q) / 3) / α *
          Real.logb 2 (((p + q - 2 * p * q) / 3) / α))) := by
    change α * _ = _; ring
  rw [hlhs, hmul0, hmul1, depolarizingSwitchEACapacity_def, binEntropyLog2_def]
  have hsum_α : (1 - p - q + 4 * p * q / 3) * Real.logb 2 α +
      3 * ((p + q - 2 * p * q) / 3 * Real.logb 2 α) = α * Real.logb 2 α := by ring
  dsimp only [α] at hminus hsum_α ⊢
  linarith [hminus, hsum_α]

/-- Lower bound $C_{\mathrm{E, Q}}(p, q) \ge \frac{2 p q}{3}(2 - \log_2 3)$ for two depolarizing
channels with $p, q \in [0, 1]$. -/
theorem mul_two_sub_logb_three_le_depolarizingSwitchEACapacity {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (2 * p * q / 3) * (2 - Real.logb 2 3) ≤ depolarizingSwitchEACapacity p q := by
  have hpq : p * q ≤ 1 := by nlinarith
  have hα : 0 < 1 - 2 * p * q / 3 := by linarith
  rw [depolarizingSwitchEACapacity_eq_branch_sum hα.ne']
  have hplus :=
    (isPauliProb_depolarizingSwitchPlusProb hp0 hp1 hq0 hq1).pauliEAClassicalCapacity_nonneg
  linarith [mul_nonneg hα.le hplus]

/-- Strict positivity of the quantum-trajectory capacity $C_{\mathrm{E, Q}}(p, q) > 0$ for all
$p, q \in (0, 1]$. -/
theorem depolarizingSwitchEACapacity_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) : 0 < depolarizingSwitchEACapacity p q := by
  refine lt_of_lt_of_le ?_ (mul_two_sub_logb_three_le_depolarizingSwitchEACapacity
    hp0.le hp1 hq0.le hq1)
  have hlog3 : Real.logb 2 3 < 2 := by linarith [logb_two_three_bounds.2]
  exact mul_pos (by positivity) (by linarith)

/-- Along the symmetric diagonal $p = q \in [0, 1]$, the quantum-trajectory capacity of two
depolarizing channels is always strictly positive ($0 < C_{\mathrm{E, Q}}(p, p)$ for all
$p \in [0, 1]$). -/
theorem depolarizingSwitchEACapacity_self_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < depolarizingSwitchEACapacity p p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp [depolarizingSwitchEACapacity_def]
  · exact depolarizingSwitchEACapacity_pos hp_pos hp1 hp_pos hp1

/-- Boundary reduction $C_{\mathrm{E, Q}}(0, q) = C_{E, s}(q)$ when the first depolarizing
channel is noiseless. -/
theorem depolarizingSwitchEACapacity_zero_left (q : ℝ) :
    depolarizingSwitchEACapacity 0 q = depolarizingSymbolEACapacity q := by
  simp [depolarizingSwitchEACapacity_def, depolarizingSymbolEACapacity_def]

/-- Boundary reduction $C_{\mathrm{E, Q}}(p, 0) = C_{E, s}(p)$ when the second depolarizing
channel is noiseless. -/
theorem depolarizingSwitchEACapacity_zero_right (p : ℝ) :
    depolarizingSwitchEACapacity p 0 = depolarizingSymbolEACapacity p := by
  simp [depolarizingSwitchEACapacity_def, depolarizingSymbolEACapacity_def]

/-- For $p \in [0, 1]$, the single-channel depolarizing entanglement-assisted capacity $C_{E, s}(p)$
is strictly positive if and only if $p \ne 3 / 4$. -/
theorem depolarizingSymbolEACapacity_pos_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < depolarizingSymbolEACapacity p ↔ p ≠ 3 / 4 := by
  constructor
  · rintro hpos rfl
    simp at hpos
  · intro hp34
    have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv,
        Real.log_pow, Nat.cast_ofNat]
    have hid : depolarizingSymbolEACapacity p * Real.log 2 =
        ((1 - p) * Real.log (1 - p) - (1 / 4 : ℝ) * Real.log (1 / 4) -
          (1 - p - 1 / 4) * (Real.log (1 / 4) + 1)) +
        3 * ((p / 3) * Real.log (p / 3) - (1 / 4 : ℝ) * Real.log (1 / 4) -
          (p / 3 - 1 / 4) * (Real.log (1 / 4) + 1)) := by
      rw [depolarizingSymbolEACapacity_def, hlog4]
      simp only [Real.logb]
      field_simp [log_two_pos.ne']
      ring
    have hk0 := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub
      (a := 1 / 4) (u := 1 - p) (by norm_num) (by linarith)
    have hk1 := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub
      (a := 1 / 4) (u := p / 3) (by norm_num) (by linarith)
    have hne : Real.sqrt (1 - p) - Real.sqrt (1 / 4) ≠ 0 := by
      intro h
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (sub_eq_zero.mp h)
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)] at hsq
      exact hp34 (by linarith)
    have hpos_sq : 0 < (Real.sqrt (1 - p) - Real.sqrt (1 / 4)) ^ 2 :=
      sq_pos_of_ne_zero hne
    have hprod : 0 < depolarizingSymbolEACapacity p * Real.log 2 := by
      rw [hid]; linarith [sq_nonneg (Real.sqrt (p / 3) - Real.sqrt (1 / 4))]
    exact pos_of_mul_pos_left hprod log_two_pos.le

/-- Exact positivity characterization on $[0, 1]^2$: for two depolarizing channels with
$p, q \in [0, 1]$, $0 < C_{\mathrm{E, Q}}(p, q)$ if and only if
$(p, q) \notin \{(0, 3 / 4), (3 / 4, 0)\}$. -/
theorem depolarizingSwitchEACapacity_pos_iff {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < depolarizingSwitchEACapacity p q ↔ ¬((p = 0 ∧ q = 3 / 4) ∨ (p = 3 / 4 ∧ q = 0)) := by
  constructor
  · rintro hpos (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [depolarizingSwitchEACapacity_zero_left,
        depolarizingSymbolEACapacity_three_fourths] at hpos
      exact lt_irrefl 0 hpos
    · rw [depolarizingSwitchEACapacity_zero_right,
        depolarizingSymbolEACapacity_three_fourths] at hpos
      exact lt_irrefl 0 hpos
  · intro hne
    rcases hp0.eq_or_lt with rfl | hp_pos
    · rw [depolarizingSwitchEACapacity_zero_left, depolarizingSymbolEACapacity_pos_iff hq0 hq1]
      exact fun hq34 ↦ hne (Or.inl ⟨rfl, hq34⟩)
    · rcases hq0.eq_or_lt with rfl | hq_pos
      · rw [depolarizingSwitchEACapacity_zero_right, depolarizingSymbolEACapacity_pos_iff hp0 hp1]
        exact fun hp34 ↦ hne (Or.inr ⟨hp34, rfl⟩)
      · exact depolarizingSwitchEACapacity_pos hp_pos hp1 hq_pos hq1

/-- Counterexample witness disproving the unconditional strict-positivity statement in Remark 7
(`main.tex:656–658`): both `(0, 3 / 4)` and `(3 / 4, 0)` in $[0, 1]^2$ satisfy `IsPauliProb`,
have vanishing single-channel capacity $C_E(3 / 4) = 0$, and give $C_{\mathrm{E, Q}} = 0$. -/
theorem depolarizingSwitchEACapacity_boundary_zero_witness :
    IsPauliProb (depolarizingProb 0) ∧
      IsPauliProb (depolarizingProb (3 / 4)) ∧
      pauliEAClassicalCapacity (depolarizingProb (3 / 4)) = 0 ∧
      pauliSwitchEAClassicalCapacity (depolarizingProb 0) (depolarizingProb (3 / 4)) = 0 ∧
      pauliSwitchEAClassicalCapacity (depolarizingProb (3 / 4)) (depolarizingProb 0) = 0 := by
  refine ⟨isPauliProb_depolarizingProb (by norm_num) (by norm_num),
    isPauliProb_depolarizingProb (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [pauliEAClassicalCapacity_depolarizingProb, depolarizingSymbolEACapacity_three_fourths]
  · rw [pauliSwitchEAClassicalCapacity_depolarizingProb,
      depolarizingSwitchEACapacity_zero_left, depolarizingSymbolEACapacity_three_fourths]
  · rw [pauliSwitchEAClassicalCapacity_depolarizingProb,
      depolarizingSwitchEACapacity_zero_right, depolarizingSymbolEACapacity_three_fourths]

/-- Direct negation of the universal $[0, 1]^2$ strict-positivity statement in Remark 7
(`main.tex:656–658`): it is false that $0 < C_{\mathrm{E, Q}}(p, q)$ for all
$p, q \in [0, 1]$. -/
theorem not_forall_depolarizingSwitchEACapacity_pos :
    ¬ ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      0 < depolarizingSwitchEACapacity p q := by
  intro h
  have h034 := h 0 ⟨by norm_num, by norm_num⟩ (3 / 4) ⟨by norm_num, by norm_num⟩
  rw [depolarizingSwitchEACapacity_zero_left,
    depolarizingSymbolEACapacity_three_fourths] at h034
  exact lt_irrefl 0 h034

/-- Values at $(p, q) = (1, 1)$ for two quantum depolarizing channels:
$C_{\mathrm{E, B}}(1, 1) = 2 - \log_2 3$,
$C_{\mathrm{E, C}}(1, 1) = \frac{8}{3} - \frac{5}{3}\log_2 3$,
$C_{\mathrm{E, Q}}(1, 1) = 2 - \frac{2}{3}\log_2 3$,
$G(1, 1) = \log_2 3 - \frac{2}{3}$, and $V(1, 1) = \frac{1}{3}\log_2 3$. -/
theorem depolarizing_at_one_one :
    pauliBottleneckEACapacity (depolarizingProb 1) (depolarizingProb 1) =
        2 - Real.logb 2 3 ∧
      depolarizingSerialEACapacity 1 1 = 8 / 3 - (5 / 3) * Real.logb 2 3 ∧
      depolarizingSwitchEACapacity 1 1 = 2 - (2 / 3) * Real.logb 2 3 ∧
      pauliEACapacityGain (depolarizingProb 1) (depolarizingProb 1) =
        Real.logb 2 3 - 2 / 3 ∧
      pauliEABottleneckViolation (depolarizingProb 1) (depolarizingProb 1) =
        (1 / 3) * Real.logb 2 3 := by
  have hlog2 : Real.logb 2 2 = 1 := by rw [Real.logb, div_self log_two_pos.ne']
  have hlog_third : Real.logb 2 (1 / 3 : ℝ) = -Real.logb 2 3 := by
    rw [one_div, Real.logb_inv]
  have hlog_two_thirds : Real.logb 2 (2 / 3 : ℝ) = 1 - Real.logb 2 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), hlog2]
  have hlog_two_ninths : Real.logb 2 (2 / 9 : ℝ) = 1 - 2 * Real.logb 2 3 := by
    have h9 : (2 / 9 : ℝ) = (2 / 3) * (1 / 3) := by norm_num
    rw [h9, Real.logb_mul (by norm_num) (by norm_num), hlog_two_thirds, hlog_third]; ring
  have hB : pauliBottleneckEACapacity (depolarizingProb 1) (depolarizingProb 1) =
      2 - Real.logb 2 3 := by
    rw [pauliBottleneckEACapacity_def, bottleneckCapacity_def, min_self,
      pauliEAClassicalCapacity_depolarizingProb, depolarizingSymbolEACapacity_def, hlog_third]
    ring
  have hC : depolarizingSerialEACapacity 1 1 = 8 / 3 - (5 / 3) * Real.logb 2 3 := by
    rw [depolarizingSerialEACapacity_def,
      show (1 : ℝ) - 1 - 1 + 4 * 1 * 1 / 3 = 1 / 3 by norm_num,
      show (1 : ℝ) + 1 - 4 * 1 * 1 / 3 = 2 / 3 by norm_num,
      show (3 * (1 : ℝ) + 3 * 1 - 4 * 1 * 1) / 9 = 2 / 9 by norm_num,
      hlog_third, hlog_two_ninths]
    ring
  have hQ : depolarizingSwitchEACapacity 1 1 = 2 - (2 / 3) * Real.logb 2 3 := by
    rw [depolarizingSwitchEACapacity_def, binEntropyLog2_def,
      show (1 : ℝ) - 2 * 1 * 1 / 3 = 1 / 3 by norm_num,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show (1 : ℝ) - 1 - 1 + 4 * 1 * 1 / 3 = 1 / 3 by norm_num,
      show (1 : ℝ) + 1 - 2 * 1 * 1 = 0 by norm_num,
      show 2 * (1 : ℝ) * 1 / 3 = 2 / 3 by norm_num,
      show 2 * (1 : ℝ) * 1 / 9 = 2 / 9 by norm_num,
      hlog_third, hlog_two_thirds, hlog_two_ninths]
    ring
  have hG : pauliEACapacityGain (depolarizingProb 1) (depolarizingProb 1) =
      Real.logb 2 3 - 2 / 3 := by
    rw [pauliEACapacityGain_def, pauliSwitchEAClassicalCapacity_depolarizingProb,
      pauliSerialEAClassicalCapacity_depolarizingProb, hQ, hC]
    ring
  have hV : pauliEABottleneckViolation (depolarizingProb 1) (depolarizingProb 1) =
      (1 / 3) * Real.logb 2 3 := by
    rw [pauliEABottleneckViolation_def, pauliSwitchEAClassicalCapacity_depolarizingProb, hQ, hB]
    have hpos : 0 ≤ 2 - (2 / 3) * Real.logb 2 3 - (2 - Real.logb 2 3) := by
      linarith [logb_two_three_bounds.1]
    rw [max_eq_right hpos]; ring
  exact ⟨hB, hC, hQ, hG, hV⟩

/-- Numerical bounds at $(p, q) = (1, 1)$ for two quantum depolarizing channels:
$0.918 < G(1, 1) < 0.919$ and $0.528 < V(1, 1) < 0.529$. -/
theorem depolarizing_at_one_one_bounds :
    (918 / 1000 : ℝ) < pauliEACapacityGain (depolarizingProb 1) (depolarizingProb 1) ∧
      pauliEACapacityGain (depolarizingProb 1) (depolarizingProb 1) < (919 / 1000 : ℝ) ∧
      (528 / 1000 : ℝ) < pauliEABottleneckViolation (depolarizingProb 1) (depolarizingProb 1) ∧
      pauliEABottleneckViolation (depolarizingProb 1) (depolarizingProb 1) < (529 / 1000 : ℝ) := by
  have ⟨_, _, _, hG, hV⟩ := depolarizing_at_one_one
  have ⟨h3l, h3u⟩ := logb_two_three_bounds
  rw [hG, hV]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end CausalActivationAndPositivity

end Papers.arxiv_2110_08078
end
