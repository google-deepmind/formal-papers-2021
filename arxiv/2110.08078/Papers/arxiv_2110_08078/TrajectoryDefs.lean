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

public import Papers.arxiv_2110_08078.SingleChannelCapacity

/-!
# Shared Quantum-Trajectory Coefficients, Bottleneck Capacity, and Performance Metrics

This module defines the shared trajectory coefficient functionals, bottleneck capacity, and
performance comparison metrics used across classical trajectories (Section IV.A), quantum
trajectories (Section IV.B), and Pauli channel families (Section V) of `arXiv:2110.08078v2`
under standard Lean axioms:

1. **Base-$2$ binary Shannon entropy**: `binEntropyLog2`, its equivalence with
   `Real.qaryEntropyBase 2`, boundary values, symmetry, and strict monotonicity/antitonicity.
2. **Trajectory Pauli coefficients**: classical-trajectory coefficients (`serialPauliCoeff`),
   quantum-switch commuting and anticommuting branch coefficients (`switchPauliPlusCoeff`,
   `switchPauliMinusCoeff`), and control-qubit $|+\rangle$-outcome probability (`switchAlpha`).
3. **Capacity and comparison metrics**: bottleneck capacity (`bottleneckCapacity`,
   `pauliBottleneckEACapacity`), classical- and quantum-trajectory entanglement-assisted classical
   capacities (`pauliSerialEAClassicalCapacity`, `pauliSwitchEAClassicalCapacity`), capacity gain
   (`pauliEACapacityGain`), and bottleneck violation (`pauliEABottleneckViolation`).

## Main declarations

- `Papers.arxiv_2110_08078.binEntropyLog2`.
- `Papers.arxiv_2110_08078.serialPauliCoeff`,
  `Papers.arxiv_2110_08078.switchPauliPlusCoeff`,
  `Papers.arxiv_2110_08078.switchPauliMinusCoeff`,
  `Papers.arxiv_2110_08078.switchAlpha`.
- `Papers.arxiv_2110_08078.bottleneckCapacity`,
  `Papers.arxiv_2110_08078.pauliBottleneckEACapacity`,
  `Papers.arxiv_2110_08078.pauliSerialEAClassicalCapacity`,
  `Papers.arxiv_2110_08078.pauliSwitchEAClassicalCapacity`,
  `Papers.arxiv_2110_08078.pauliEACapacityGain`,
  `Papers.arxiv_2110_08078.pauliEABottleneckViolation`.

## Source correspondence

In `main.tex`:
- Definition 4 (``, Eq. 23, line 316): `bottleneckCapacity`,
  `pauliBottleneckEACapacity`.
- Proposition 1 (``, Eq. 30, lines 371–378): `serialPauliCoeff`,
  `pauliSerialEAClassicalCapacity`.
- Proposition 2 (``, Eq. 31, lines 381–395): `binEntropyLog2`,
  `switchPauliPlusCoeff`, `switchPauliMinusCoeff`, `switchAlpha`,
  `pauliSwitchEAClassicalCapacity`.
- Section V.A.1 Definitions 5 & 6 (Eqs. 36–37, lines 468–482): `pauliEACapacityGain`,
  `pauliEABottleneckViolation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2110_08078

section BinaryEntropy

/-- Base-$2$ binary Shannon entropy $H(\alpha) = -\alpha \log_2 \alpha - (1 - \alpha)\log_2(1 -
\alpha)$. -/
def binEntropyLog2 (α : ℝ) : ℝ := -α * Real.logb 2 α - (1 - α) * Real.logb 2 (1 - α)

/-- Definitional unfolding of `binEntropyLog2`. -/
lemma binEntropyLog2_def (α : ℝ) :
    binEntropyLog2 α = -α * Real.logb 2 α - (1 - α) * Real.logb 2 (1 - α) := by rfl

/-- Identification of `binEntropyLog2 α` with `Real.qaryEntropyBase 2 α`. -/
theorem binEntropyLog2_eq_qaryEntropyBase_two (α : ℝ) :
    binEntropyLog2 α = Real.qaryEntropyBase 2 α := by
  rw [Real.qaryEntropyBase_eq_logb, binEntropyLog2_def]; norm_num

/-- `binEntropyLog2 0 = 0`. -/
@[simp, grind =] theorem binEntropyLog2_zero : binEntropyLog2 0 = 0 := by
  rw [binEntropyLog2_eq_qaryEntropyBase_two, Real.qaryEntropyBase_zero]

/-- `binEntropyLog2 1 = 0`. -/
@[simp, grind =] theorem binEntropyLog2_one : binEntropyLog2 1 = 0 := by simp [binEntropyLog2_def]

/-- `binEntropyLog2 (1 / 2) = 1`. -/
theorem binEntropyLog2_one_half : binEntropyLog2 (1 / 2) = 1 := by
  rw [binEntropyLog2_eq_qaryEntropyBase_two, Real.qaryEntropyBase_two_half]

/-- Symmetry of binary entropy: $H(1 - \alpha) = H(\alpha)$. -/
@[simp, grind =] theorem binEntropyLog2_one_sub (α : ℝ) :
    binEntropyLog2 (1 - α) = binEntropyLog2 α := by
  rw [binEntropyLog2_def, binEntropyLog2_def, sub_sub_cancel]; ring

/-- Nonnegativity of `binEntropyLog2 α` for $\alpha \in [0, 1]$. -/
theorem binEntropyLog2_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 ≤ binEntropyLog2 α := by
  rw [binEntropyLog2_eq_qaryEntropyBase_two]; exact Real.qaryEntropyBase_nonneg 2 h0 h1

/-- Strict positivity of `binEntropyLog2 α` for $\alpha \in (0, 1)$. -/
theorem binEntropyLog2_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < binEntropyLog2 α := by
  rw [binEntropyLog2_eq_qaryEntropyBase_two]; exact Real.qaryEntropyBase_pos (by decide) h0 h1

/-- Upper bound $H(\alpha) \le 1$ for $\alpha \in [0, 1]$. -/
theorem binEntropyLog2_le_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : binEntropyLog2 α ≤ 1 := by
  rw [binEntropyLog2_eq_qaryEntropyBase_two]; exact Real.qaryEntropyBase_le_one (by decide) h0 h1

/-- Strict upper bound $H(\alpha) < 1$ for $\alpha \in [0, 1]$ with $\alpha \ne 1 / 2$. -/
theorem binEntropyLog2_lt_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hne : α ≠ 1 / 2) :
    binEntropyLog2 α < 1 := by
  rw [binEntropyLog2_eq_qaryEntropyBase_two]
  exact Real.qaryEntropyBase_lt_one (by decide) h0 h1 (by norm_num; exact hne)

/-- `binEntropyLog2` is strictly increasing on $[0, 1 / 2]$. -/
theorem binEntropyLog2_strictMonoOn : StrictMonoOn binEntropyLog2 (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [binEntropyLog2_eq_qaryEntropyBase_two, binEntropyLog2_eq_qaryEntropyBase_two]
  have hhalf : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  exact Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
    (hhalf.symm ▸ hx) (hhalf.symm ▸ hy) hxy

/-- `binEntropyLog2` is strictly decreasing on $[1 / 2, 1]$. -/
theorem binEntropyLog2_strictAntiOn : StrictAntiOn binEntropyLog2 (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [binEntropyLog2_eq_qaryEntropyBase_two, binEntropyLog2_eq_qaryEntropyBase_two]
  have hhalf : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  exact Real.qaryEntropyBase_strictAntiOn (q := 2) (by decide)
    (hhalf.symm ▸ hx) (hhalf.symm ▸ hy) hxy

/-- Folded symmetry identity $H(\min(x, 1 - x)) = H(x)$. -/
@[simp, grind =] theorem binEntropyLog2_min_one_sub (x : ℝ) :
    binEntropyLog2 (min x (1 - x)) = binEntropyLog2 x := by
  rcases min_cases x (1 - x) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, binEntropyLog2_one_sub]

/-- For $x, y \in [0, 1]$, $H(x) < H(y)$ if and only if $\min(x, 1 - x) < \min(y, 1 - y)$. -/
theorem binEntropyLog2_lt_iff_min_lt {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) : binEntropyLog2 x < binEntropyLog2 y ↔ min x (1 - x) < min y (1 - y) := by
  have hmx : min x (1 - x) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨le_min hx0 (by linarith), by linarith [min_le_left x (1 - x), min_le_right x (1 - x)]⟩
  have hmy : min y (1 - y) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨le_min hy0 (by linarith), by linarith [min_le_left y (1 - y), min_le_right y (1 - y)]⟩
  rw [← binEntropyLog2_min_one_sub x, ← binEntropyLog2_min_one_sub y]
  exact binEntropyLog2_strictMonoOn.lt_iff_lt hmx hmy

end BinaryEntropy

section TrajectoryCoefficients

/-- Resultant Pauli error coefficients $(A_0, A_1, A_2, A_3)$ of two quantum Pauli channels with
distributions $p, q : \mathrm{Fin}\,4 \to \mathbb{R}$ traversed in a classical trajectory. -/
def serialPauliCoeff (p q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3
  | 1 => p 0 * q 1 + p 1 * q 0 + p 2 * q 3 + p 3 * q 2
  | 2 => p 0 * q 2 + p 2 * q 0 + p 3 * q 1 + p 1 * q 3
  | 3 => p 0 * q 3 + p 3 * q 0 + p 1 * q 2 + p 2 * q 1

/-- Definitional unfolding of `serialPauliCoeff`. -/
lemma serialPauliCoeff_def (p q : Fin 4 → ℝ) : serialPauliCoeff p q = fun
      | 0 => p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3
      | 1 => p 0 * q 1 + p 1 * q 0 + p 2 * q 3 + p 3 * q 2
      | 2 => p 0 * q 2 + p 2 * q 0 + p 3 * q 1 + p 1 * q 3
      | 3 => p 0 * q 3 + p 3 * q 0 + p 1 * q 2 + p 2 * q 1 := by rfl

/-- $A_0 = p_0 q_0 + p_1 q_1 + p_2 q_2 + p_3 q_3$. -/
@[simp, grind =] theorem serialPauliCoeff_zero (p q : Fin 4 → ℝ) :
    serialPauliCoeff p q 0 = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := by rfl

/-- $A_1 = p_0 q_1 + p_1 q_0 + p_2 q_3 + p_3 q_2$. -/
@[simp, grind =] theorem serialPauliCoeff_one (p q : Fin 4 → ℝ) :
    serialPauliCoeff p q 1 = p 0 * q 1 + p 1 * q 0 + p 2 * q 3 + p 3 * q 2 := by rfl

/-- $A_2 = p_0 q_2 + p_2 q_0 + p_3 q_1 + p_1 q_3$. -/
@[simp, grind =] theorem serialPauliCoeff_two (p q : Fin 4 → ℝ) :
    serialPauliCoeff p q 2 = p 0 * q 2 + p 2 * q 0 + p 3 * q 1 + p 1 * q 3 := by rfl

/-- $A_3 = p_0 q_3 + p_3 q_0 + p_1 q_2 + p_2 q_1$. -/
@[simp, grind =] theorem serialPauliCoeff_three (p q : Fin 4 → ℝ) :
    serialPauliCoeff p q 3 = p 0 * q 3 + p 3 * q 0 + p 1 * q 2 + p 2 * q 1 := by rfl

/-- Symmetry of `serialPauliCoeff` under exchanging $p$ and $q$. -/
theorem serialPauliCoeff_comm (p q : Fin 4 → ℝ) : serialPauliCoeff p q = serialPauliCoeff q p := by
  ext i; fin_cases i <;> simp <;> ring

/-- Total sum identity $\sum_{i=0}^3 A_i = (\sum_{i=0}^3 p_i)(\sum_{j=0}^3 q_j)$. -/
theorem sum_serialPauliCoeff (p q : Fin 4 → ℝ) :
    (∑ i : Fin 4, serialPauliCoeff p q i) = (∑ i : Fin 4, p i) * (∑ j : Fin 4, q j) := by
  simp only [Fin.sum_univ_four, serialPauliCoeff_zero, serialPauliCoeff_one,
    serialPauliCoeff_two, serialPauliCoeff_three]
  ring

/-- If $p$ and $q$ satisfy `IsPauliProb`, then `serialPauliCoeff p q` satisfies `IsPauliProb`. -/
theorem IsPauliProb.serialPauliCoeff {p q : Fin 4 → ℝ} (hp : IsPauliProb p)
    (hq : IsPauliProb q) : IsPauliProb (serialPauliCoeff p q) := by
  rw [isPauliProb_iff]
  refine ⟨fun i ↦ ?_, by rw [sum_serialPauliCoeff, hp.sum_eq_one, hq.sum_eq_one, mul_one]⟩
  have hp0 := hp.nonneg 0; have hp1 := hp.nonneg 1; have hp2 := hp.nonneg 2
  have hp3 := hp.nonneg 3; have hq0 := hq.nonneg 0; have hq1 := hq.nonneg 1
  have hq2 := hq.nonneg 2; have hq3 := hq.nonneg 3; fin_cases i
  · change 0 ≤ p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3; positivity
  · change 0 ≤ p 0 * q 1 + p 1 * q 0 + p 2 * q 3 + p 3 * q 2; positivity
  · change 0 ≤ p 0 * q 2 + p 2 * q 0 + p 3 * q 1 + p 1 * q 3; positivity
  · change 0 ≤ p 0 * q 3 + p 3 * q 0 + p 1 * q 2 + p 2 * q 1; positivity

/-- Commuting-branch Pauli coefficients $(A_0, A_1^+, A_2^+, A_3^+)$ associated with the
$|+\rangle\langle+|$ control outcome of a quantum switch of two Pauli channels. -/
def switchPauliPlusCoeff (p q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3
  | 1 => p 0 * q 1 + p 1 * q 0
  | 2 => p 0 * q 2 + p 2 * q 0
  | 3 => p 0 * q 3 + p 3 * q 0

/-- Definitional unfolding of `switchPauliPlusCoeff`. -/
lemma switchPauliPlusCoeff_def (p q : Fin 4 → ℝ) : switchPauliPlusCoeff p q = fun
      | 0 => p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3
      | 1 => p 0 * q 1 + p 1 * q 0
      | 2 => p 0 * q 2 + p 2 * q 0
      | 3 => p 0 * q 3 + p 3 * q 0 := by rfl

/-- $A_0^+ = A_0 = p_0 q_0 + p_1 q_1 + p_2 q_2 + p_3 q_3$. -/
@[simp, grind =] theorem switchPauliPlusCoeff_zero (p q : Fin 4 → ℝ) :
    switchPauliPlusCoeff p q 0 = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := by rfl

/-- $A_1^+ = p_0 q_1 + p_1 q_0$. -/
@[simp, grind =] theorem switchPauliPlusCoeff_one (p q : Fin 4 → ℝ) :
    switchPauliPlusCoeff p q 1 = p 0 * q 1 + p 1 * q 0 := by rfl

/-- $A_2^+ = p_0 q_2 + p_2 q_0$. -/
@[simp, grind =] theorem switchPauliPlusCoeff_two (p q : Fin 4 → ℝ) :
    switchPauliPlusCoeff p q 2 = p 0 * q 2 + p 2 * q 0 := by rfl

/-- $A_3^+ = p_0 q_3 + p_3 q_0$. -/
@[simp, grind =] theorem switchPauliPlusCoeff_three (p q : Fin 4 → ℝ) :
    switchPauliPlusCoeff p q 3 = p 0 * q 3 + p 3 * q 0 := by rfl

/-- Symmetry of `switchPauliPlusCoeff` under exchanging $p$ and $q$. -/
theorem switchPauliPlusCoeff_comm (p q : Fin 4 → ℝ) :
    switchPauliPlusCoeff p q = switchPauliPlusCoeff q p := by ext i; fin_cases i <;> simp <;> ring

/-- Nonnegativity of `switchPauliPlusCoeff p q i` under `IsPauliProb p` and `IsPauliProb q`. -/
theorem IsPauliProb.switchPauliPlusCoeff_nonneg {p q : Fin 4 → ℝ} (hp : IsPauliProb p)
    (hq : IsPauliProb q) (i : Fin 4) : 0 ≤ switchPauliPlusCoeff p q i := by
  have hp0 := hp.nonneg 0; have hp1 := hp.nonneg 1; have hp2 := hp.nonneg 2
  have hp3 := hp.nonneg 3; have hq0 := hq.nonneg 0; have hq1 := hq.nonneg 1
  have hq2 := hq.nonneg 2; have hq3 := hq.nonneg 3; fin_cases i
  · change 0 ≤ p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3; positivity
  · change 0 ≤ p 0 * q 1 + p 1 * q 0; positivity
  · change 0 ≤ p 0 * q 2 + p 2 * q 0; positivity
  · change 0 ≤ p 0 * q 3 + p 3 * q 0; positivity

/-- Anticommuting-branch Pauli coefficients $(0, A_1^-, A_2^-, A_3^-)$ associated with the
$|-\rangle\langle-|$ control outcome of a quantum switch of two Pauli channels. -/
def switchPauliMinusCoeff (p q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => p 2 * q 3 + p 3 * q 2
  | 2 => p 3 * q 1 + p 1 * q 3
  | 3 => p 1 * q 2 + p 2 * q 1

/-- Definitional unfolding of `switchPauliMinusCoeff`. -/
lemma switchPauliMinusCoeff_def (p q : Fin 4 → ℝ) : switchPauliMinusCoeff p q = fun
      | 0 => 0
      | 1 => p 2 * q 3 + p 3 * q 2
      | 2 => p 3 * q 1 + p 1 * q 3
      | 3 => p 1 * q 2 + p 2 * q 1 := by rfl

/-- $A_0^- = 0$. -/
@[simp, grind =] theorem switchPauliMinusCoeff_zero (p q : Fin 4 → ℝ) :
    switchPauliMinusCoeff p q 0 = 0 := by rfl

/-- $A_1^- = p_2 q_3 + p_3 q_2$. -/
@[simp, grind =] theorem switchPauliMinusCoeff_one (p q : Fin 4 → ℝ) :
    switchPauliMinusCoeff p q 1 = p 2 * q 3 + p 3 * q 2 := by rfl

/-- $A_2^- = p_3 q_1 + p_1 q_3$. -/
@[simp, grind =] theorem switchPauliMinusCoeff_two (p q : Fin 4 → ℝ) :
    switchPauliMinusCoeff p q 2 = p 3 * q 1 + p 1 * q 3 := by rfl

/-- $A_3^- = p_1 q_2 + p_2 q_1$. -/
@[simp, grind =] theorem switchPauliMinusCoeff_three (p q : Fin 4 → ℝ) :
    switchPauliMinusCoeff p q 3 = p 1 * q 2 + p 2 * q 1 := by rfl

/-- Symmetry of `switchPauliMinusCoeff` under exchanging $p$ and $q$. -/
theorem switchPauliMinusCoeff_comm (p q : Fin 4 → ℝ) :
    switchPauliMinusCoeff p q = switchPauliMinusCoeff q p := by ext i; fin_cases i <;> simp <;> ring

/-- Nonnegativity of `switchPauliMinusCoeff p q i` under `IsPauliProb p` and `IsPauliProb q`. -/
theorem IsPauliProb.switchPauliMinusCoeff_nonneg {p q : Fin 4 → ℝ} (hp : IsPauliProb p)
    (hq : IsPauliProb q) (i : Fin 4) : 0 ≤ switchPauliMinusCoeff p q i := by
  have hp1 := hp.nonneg 1; have hp2 := hp.nonneg 2; have hp3 := hp.nonneg 3
  have hq1 := hq.nonneg 1; have hq2 := hq.nonneg 2; have hq3 := hq.nonneg 3; fin_cases i
  · exact le_rfl
  · change 0 ≤ p 2 * q 3 + p 3 * q 2; positivity
  · change 0 ≤ p 3 * q 1 + p 1 * q 3; positivity
  · change 0 ≤ p 1 * q 2 + p 2 * q 1; positivity

/-- Decomposition $A_i^+ + A_i^- = A_i$ for all $i \in \mathrm{Fin}\,4$. -/
@[simp, grind =] theorem switchPauliPlusCoeff_add_switchPauliMinusCoeff (p q : Fin 4 → ℝ)
    (i : Fin 4) :
    switchPauliPlusCoeff p q i + switchPauliMinusCoeff p q i = serialPauliCoeff p q i := by
  fin_cases i <;> simp <;> ring

/-- Control-qubit $|+\rangle\langle+|$ measurement probability
$\alpha = p_{|+\rangle} = A_0 + A_1^+ + A_2^+ + A_3^+$. -/
def switchAlpha (p q : Fin 4 → ℝ) : ℝ :=
  switchPauliPlusCoeff p q 0 + switchPauliPlusCoeff p q 1 +
    switchPauliPlusCoeff p q 2 + switchPauliPlusCoeff p q 3

/-- Definitional unfolding of `switchAlpha`. -/
lemma switchAlpha_def (p q : Fin 4 → ℝ) : switchAlpha p q =
      switchPauliPlusCoeff p q 0 + switchPauliPlusCoeff p q 1 +
        switchPauliPlusCoeff p q 2 + switchPauliPlusCoeff p q 3 := by rfl

/-- Summation representation $\alpha = \sum_{i=0}^3 A_i^+$. -/
theorem switchAlpha_eq_sum (p q : Fin 4 → ℝ) :
    switchAlpha p q = ∑ i : Fin 4, switchPauliPlusCoeff p q i := by
  rw [switchAlpha_def, Fin.sum_univ_four]

/-- Symmetry of `switchAlpha` under exchanging $p$ and $q$. -/
theorem switchAlpha_comm (p q : Fin 4 → ℝ) : switchAlpha p q = switchAlpha q p := by
  simp only [switchAlpha_def, switchPauliPlusCoeff_comm]

/-- Sum of $|+\rangle$ and $|-\rangle$ branch weights equals
$(\sum_{i=0}^3 p_i)(\sum_{j=0}^3 q_j)$. -/
theorem switchAlpha_add_sum_minus (p q : Fin 4 → ℝ) : switchAlpha p q +
        (switchPauliMinusCoeff p q 1 + switchPauliMinusCoeff p q 2 + switchPauliMinusCoeff p q 3) =
      (∑ i : Fin 4, p i) * (∑ j : Fin 4, q j) := by
  rw [← sum_serialPauliCoeff, Fin.sum_univ_four, switchAlpha_def]
  simp only [switchPauliPlusCoeff_zero, switchPauliPlusCoeff_one, switchPauliPlusCoeff_two,
    switchPauliPlusCoeff_three, switchPauliMinusCoeff_one, switchPauliMinusCoeff_two,
    switchPauliMinusCoeff_three, serialPauliCoeff_zero, serialPauliCoeff_one,
    serialPauliCoeff_two, serialPauliCoeff_three]
  ring

/-- Nonnegativity of `switchAlpha p q` under `IsPauliProb p` and `IsPauliProb q`. -/
theorem IsPauliProb.switchAlpha_nonneg {p q : Fin 4 → ℝ} (hp : IsPauliProb p)
    (hq : IsPauliProb q) : 0 ≤ switchAlpha p q := by
  rw [switchAlpha_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ hp.switchPauliPlusCoeff_nonneg hq i

/-- Under `IsPauliProb p` and `IsPauliProb q`, $1 - \alpha = A_1^- + A_2^- + A_3^-$. -/
theorem IsPauliProb.one_sub_switchAlpha {p q : Fin 4 → ℝ} (hp : IsPauliProb p)
    (hq : IsPauliProb q) : 1 - switchAlpha p q =
      switchPauliMinusCoeff p q 1 + switchPauliMinusCoeff p q 2 + switchPauliMinusCoeff p q 3 := by
  have h := switchAlpha_add_sum_minus p q; rw [hp.sum_eq_one, hq.sum_eq_one, mul_one] at h; linarith

/-- Upper bound $\alpha \le 1$ under `IsPauliProb p` and `IsPauliProb q`. -/
theorem IsPauliProb.switchAlpha_le_one {p q : Fin 4 → ℝ} (hp : IsPauliProb p)
    (hq : IsPauliProb q) : switchAlpha p q ≤ 1 := by
  have h1 := hp.switchPauliMinusCoeff_nonneg hq 1; have h2 := hp.switchPauliMinusCoeff_nonneg hq 2
  have h3 := hp.switchPauliMinusCoeff_nonneg hq 3
  linarith [hp.one_sub_switchAlpha hq]

end TrajectoryCoefficients

section CapacityAndMetrics

/-- Bottleneck capacity $C_{\mathrm{B}} = \min\{C(\mathcal{D}), C(\mathcal{E})\}$. -/
def bottleneckCapacity (cD cE : ℝ) : ℝ := min cD cE

/-- Definitional unfolding of `bottleneckCapacity`. -/
lemma bottleneckCapacity_def (cD cE : ℝ) : bottleneckCapacity cD cE = min cD cE := by rfl

/-- Evaluation of `bottleneckCapacity cD cE`. -/
@[simp, grind =] theorem bottleneckCapacity_apply (cD cE : ℝ) :
    bottleneckCapacity cD cE = min cD cE := by rfl

/-- Symmetry of `bottleneckCapacity`. -/
theorem bottleneckCapacity_comm (cD cE : ℝ) :
    bottleneckCapacity cD cE = bottleneckCapacity cE cD := min_comm cD cE

/-- `bottleneckCapacity cD cE ≤ cD`. -/
theorem bottleneckCapacity_le_left (cD cE : ℝ) : bottleneckCapacity cD cE ≤ cD :=
  min_le_left cD cE

/-- `bottleneckCapacity cD cE ≤ cE`. -/
theorem bottleneckCapacity_le_right (cD cE : ℝ) : bottleneckCapacity cD cE ≤ cE :=
  min_le_right cD cE

/-- Entanglement-assisted bottleneck capacity $C_{\mathrm{E, B}}(p, q) = \min\{C_E(p), C_E(q)\}$.
-/
def pauliBottleneckEACapacity (p q : Fin 4 → ℝ) : ℝ :=
  bottleneckCapacity (pauliEAClassicalCapacity p) (pauliEAClassicalCapacity q)

/-- Definitional unfolding of `pauliBottleneckEACapacity`. -/
lemma pauliBottleneckEACapacity_def (p q : Fin 4 → ℝ) : pauliBottleneckEACapacity p q =
      bottleneckCapacity (pauliEAClassicalCapacity p) (pauliEAClassicalCapacity q) := by rfl

/-- Symmetry of `pauliBottleneckEACapacity`. -/
theorem pauliBottleneckEACapacity_comm (p q : Fin 4 → ℝ) :
    pauliBottleneckEACapacity p q = pauliBottleneckEACapacity q p := min_comm _ _

/-- `pauliBottleneckEACapacity p q ≤ pauliEAClassicalCapacity p`. -/
theorem pauliBottleneckEACapacity_le_left (p q : Fin 4 → ℝ) :
    pauliBottleneckEACapacity p q ≤ pauliEAClassicalCapacity p := min_le_left _ _

/-- `pauliBottleneckEACapacity p q ≤ pauliEAClassicalCapacity q`. -/
theorem pauliBottleneckEACapacity_le_right (p q : Fin 4 → ℝ) :
    pauliBottleneckEACapacity p q ≤ pauliEAClassicalCapacity q := min_le_right _ _

/-- Entanglement-assisted classical communication capacity $C_{\mathrm{E, C}}(p, q) = 2 +
\sum_{i=0}^3 A_i \log_2 A_i$ over a classical trajectory. -/
def pauliSerialEAClassicalCapacity (p q : Fin 4 → ℝ) : ℝ :=
  2 + serialPauliCoeff p q 0 * Real.logb 2 (serialPauliCoeff p q 0) +
    serialPauliCoeff p q 1 * Real.logb 2 (serialPauliCoeff p q 1) +
    serialPauliCoeff p q 2 * Real.logb 2 (serialPauliCoeff p q 2) +
    serialPauliCoeff p q 3 * Real.logb 2 (serialPauliCoeff p q 3)

/-- Definitional unfolding of `pauliSerialEAClassicalCapacity`. -/
lemma pauliSerialEAClassicalCapacity_def (p q : Fin 4 → ℝ) : pauliSerialEAClassicalCapacity p q =
      2 + serialPauliCoeff p q 0 * Real.logb 2 (serialPauliCoeff p q 0) +
        serialPauliCoeff p q 1 * Real.logb 2 (serialPauliCoeff p q 1) +
        serialPauliCoeff p q 2 * Real.logb 2 (serialPauliCoeff p q 2) +
        serialPauliCoeff p q 3 * Real.logb 2 (serialPauliCoeff p q 3) := by rfl

/-- Identification of `pauliSerialEAClassicalCapacity p q` with `pauliEAClassicalCapacity
(serialPauliCoeff p q)`. -/
theorem pauliSerialEAClassicalCapacity_eq_pauliEAClassicalCapacity (p q : Fin 4 → ℝ) :
    pauliSerialEAClassicalCapacity p q = pauliEAClassicalCapacity (serialPauliCoeff p q) := by
  rw [pauliSerialEAClassicalCapacity_def, pauliEAClassicalCapacity_def]; ring

/-- Symmetry of `pauliSerialEAClassicalCapacity` under exchanging $p$ and $q$. -/
theorem pauliSerialEAClassicalCapacity_comm (p q : Fin 4 → ℝ) :
    pauliSerialEAClassicalCapacity p q = pauliSerialEAClassicalCapacity q p := by
  simp only [pauliSerialEAClassicalCapacity_def, serialPauliCoeff_comm]

/-- Entanglement-assisted classical communication capacity $C_{\mathrm{E, Q}}(p, q) = 2 + H(\alpha)
+ A_0 \log_2 A_0 + \sum_{i=1}^3 A_i^+ \log_2 A_i^+ + \sum_{i=1}^3 A_i^- \log_2 A_i^-$ over a quantum
trajectory. -/
def pauliSwitchEAClassicalCapacity (p q : Fin 4 → ℝ) : ℝ :=
  2 + binEntropyLog2 (switchAlpha p q) +
    switchPauliPlusCoeff p q 0 * Real.logb 2 (switchPauliPlusCoeff p q 0) +
    switchPauliPlusCoeff p q 1 * Real.logb 2 (switchPauliPlusCoeff p q 1) +
    switchPauliPlusCoeff p q 2 * Real.logb 2 (switchPauliPlusCoeff p q 2) +
    switchPauliPlusCoeff p q 3 * Real.logb 2 (switchPauliPlusCoeff p q 3) +
    switchPauliMinusCoeff p q 1 * Real.logb 2 (switchPauliMinusCoeff p q 1) +
    switchPauliMinusCoeff p q 2 * Real.logb 2 (switchPauliMinusCoeff p q 2) +
    switchPauliMinusCoeff p q 3 * Real.logb 2 (switchPauliMinusCoeff p q 3)

/-- Definitional unfolding of `pauliSwitchEAClassicalCapacity`. -/
lemma pauliSwitchEAClassicalCapacity_def (p q : Fin 4 → ℝ) : pauliSwitchEAClassicalCapacity p q =
      2 + binEntropyLog2 (switchAlpha p q) +
        switchPauliPlusCoeff p q 0 * Real.logb 2 (switchPauliPlusCoeff p q 0) +
        switchPauliPlusCoeff p q 1 * Real.logb 2 (switchPauliPlusCoeff p q 1) +
        switchPauliPlusCoeff p q 2 * Real.logb 2 (switchPauliPlusCoeff p q 2) +
        switchPauliPlusCoeff p q 3 * Real.logb 2 (switchPauliPlusCoeff p q 3) +
        switchPauliMinusCoeff p q 1 * Real.logb 2 (switchPauliMinusCoeff p q 1) +
        switchPauliMinusCoeff p q 2 * Real.logb 2 (switchPauliMinusCoeff p q 2) +
        switchPauliMinusCoeff p q 3 * Real.logb 2 (switchPauliMinusCoeff p q 3) := by rfl

/-- Symmetry of `pauliSwitchEAClassicalCapacity` under exchanging $p$ and $q$. -/
theorem pauliSwitchEAClassicalCapacity_comm (p q : Fin 4 → ℝ) :
    pauliSwitchEAClassicalCapacity p q = pauliSwitchEAClassicalCapacity q p := by
  simp only [pauliSwitchEAClassicalCapacity_def, switchAlpha_comm, switchPauliPlusCoeff_comm,
    switchPauliMinusCoeff_comm]

/-- Entanglement-assisted classical capacity gain $G(p, q) = C_{\mathrm{E, Q}}(p, q) -
C_{\mathrm{E, C}}(p, q)$ of a quantum trajectory over a classical trajectory. -/
def pauliEACapacityGain (p q : Fin 4 → ℝ) : ℝ :=
  pauliSwitchEAClassicalCapacity p q - pauliSerialEAClassicalCapacity p q

/-- Definitional unfolding of `pauliEACapacityGain`. -/
lemma pauliEACapacityGain_def (p q : Fin 4 → ℝ) :
    pauliEACapacityGain p q =
      pauliSwitchEAClassicalCapacity p q - pauliSerialEAClassicalCapacity p q := by rfl

/-- Symmetry of `pauliEACapacityGain` under exchanging $p$ and $q$. -/
theorem pauliEACapacityGain_comm (p q : Fin 4 → ℝ) :
    pauliEACapacityGain p q = pauliEACapacityGain q p := by
  rw [pauliEACapacityGain_def, pauliEACapacityGain_def, pauliSwitchEAClassicalCapacity_comm,
    pauliSerialEAClassicalCapacity_comm]

/-- Entanglement-assisted classical bottleneck violation $V(p, q) = \max\{0, C_{\mathrm{E, Q}}(p, q)
- C_{\mathrm{E, B}}(p, q)\}$. -/
def pauliEABottleneckViolation (p q : Fin 4 → ℝ) : ℝ :=
  max 0 (pauliSwitchEAClassicalCapacity p q - pauliBottleneckEACapacity p q)

/-- Definitional unfolding of `pauliEABottleneckViolation`. -/
lemma pauliEABottleneckViolation_def (p q : Fin 4 → ℝ) :
    pauliEABottleneckViolation p q =
      max 0 (pauliSwitchEAClassicalCapacity p q - pauliBottleneckEACapacity p q) := by rfl

/-- Symmetry of `pauliEABottleneckViolation` under exchanging $p$ and $q$. -/
theorem pauliEABottleneckViolation_comm (p q : Fin 4 → ℝ) :
    pauliEABottleneckViolation p q = pauliEABottleneckViolation q p := by
  rw [pauliEABottleneckViolation_def, pauliEABottleneckViolation_def,
    pauliSwitchEAClassicalCapacity_comm, pauliBottleneckEACapacity_comm]

/-- The bottleneck violation $V(p, q)$ is always nonnegative. -/
theorem pauliEABottleneckViolation_nonneg (p q : Fin 4 → ℝ) :
    0 ≤ pauliEABottleneckViolation p q := le_max_left 0 _

/-- Strict positivity characterization of the bottleneck violation: $V(p, q) > 0$ if and only if
$C_{\mathrm{E, B}}(p, q) < C_{\mathrm{E, Q}}(p, q)$. -/
theorem pauliEABottleneckViolation_pos_iff (p q : Fin 4 → ℝ) :
    0 < pauliEABottleneckViolation p q ↔
      pauliBottleneckEACapacity p q < pauliSwitchEAClassicalCapacity p q := by
  rw [pauliEABottleneckViolation_def, lt_max_iff, lt_self_iff_false, false_or, sub_pos]

/-- When $C_{\mathrm{E, B}}(p, q) \le C_{\mathrm{E, Q}}(p, q)$, the bottleneck violation equals
$C_{\mathrm{E, Q}}(p, q) - C_{\mathrm{E, B}}(p, q)$. -/
theorem pauliEABottleneckViolation_eq_sub {p q : Fin 4 → ℝ}
    (h : pauliBottleneckEACapacity p q ≤ pauliSwitchEAClassicalCapacity p q) :
    pauliEABottleneckViolation p q =
      pauliSwitchEAClassicalCapacity p q - pauliBottleneckEACapacity p q :=
  max_eq_right (sub_nonneg.mpr h)

end CapacityAndMetrics

end Papers.arxiv_2110_08078
end
