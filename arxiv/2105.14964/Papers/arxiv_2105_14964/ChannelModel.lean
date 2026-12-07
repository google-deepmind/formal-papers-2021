module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Astrid Barreiro,
   Gabriele Liga, Alex Alvarado, "A Capacity Region Outer Bound for the Two-User Perturbative
   Nonlinear Fiber Optical Channel", arXiv:2105.14964 (v3), https://arxiv.org/abs/2105.14964.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-User Perturbative Nonlinear Fiber Optical Channel Model

This module formalizes the discrete-time first-order perturbative two-user wavelength-division
multiplexing (WDM) optical channel model (Equations (1)–(2)), per-symbol and block-average
transmitted power constraints (Equation (3)), the memoryless zero-lag cross-phase modulation (XPM)
approximation (Equations (5)–(6)), real/imaginary coordinate expansions (Equations (13)–(16)), and
2D/4D real Euclidean vector representations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_14964.perturbativeOutputY`,
  `Papers.arxiv_2105_14964.perturbativeOutputZ`: first-order regular perturbative discrete-time
  two-user WDM channel outputs with arbitrary finite lag sets.
* `Papers.arxiv_2105_14964.symbolPower`, `Papers.arxiv_2105_14964.blockAvgPower`,
  `Papers.arxiv_2105_14964.HasBlockPowerConstraint`: per-symbol second moment, block-average
  transmitted power, and two-user average power constraint.
* `Papers.arxiv_2105_14964.memlessOutputY`, `Papers.arxiv_2105_14964.memlessOutputZ`:
  memoryless zero-lag cross-phase modulation (XPM) approximated channel outputs and their exact
  reduction from the full perturbative model at lag `(0, 0, 0)`.
* `Papers.arxiv_2105_14964.memlessOutputY_re`, `Papers.arxiv_2105_14964.memlessOutputY_im`,
  `Papers.arxiv_2105_14964.memlessOutputZ_re`, `Papers.arxiv_2105_14964.memlessOutputZ_im`,
  `Papers.arxiv_2105_14964.effectiveGainSq`: real/imaginary coordinate expansions and effective
  squared gain factor $1 + 2 g^R |w|^2 + |g|^2 |w|^4$.
* `Papers.arxiv_2105_14964.complexToEuclidean2`,
  `Papers.arxiv_2105_14964.memlessOutputYVec`, `Papers.arxiv_2105_14964.memlessOutputZVec`,
  `Papers.arxiv_2105_14964.memlessJointOutputVec`: 2D and 4D real Euclidean representations of
  the memoryless channel outputs.

## Source correspondence

* Section II, Equations (1)–(2): `perturbativeOutputY`, `perturbativeOutputZ`.
* Section II, Equation (3): `symbolPower`, `blockAvgPower`, `HasBlockPowerConstraint`.
* Section III, Equations (5)–(6): `memlessOutputY`, `memlessOutputZ`,
  `perturbativeOutputY_singleton_zero`, `perturbativeOutputZ_singleton_zero`.
* Appendix A, Equations (13)–(16) (lines 254–260): `symbolPower_eq_re_add_im`,
  `memlessOutputY_re`, `memlessOutputY_im`, `memlessOutputZ_re`, `memlessOutputZ_im`,
  `effectiveGainSq`.
-/

public section

namespace Papers.arxiv_2105_14964

open MeasureTheory
open scoped Real

noncomputable section

/-! ### Section II: First-Order Regular Perturbative Discrete-Time WDM Channel Model -/

/-- Output symbol $Y_k$ at receiver 1 in the first-order regular perturbative discrete-time
two-user WDM channel model over a finite triple-lag index set $S \subset \mathbb{Z}^3$:
$Y_k = X_k + \sum_{(l, m, p) \in S} c_{l, m, p}^{(x)} W_{k - m} W_{k - p}^* X_{k - l} + N_k^{(x)}$.
Here `p.1` is the signal lag $l$, `p.2.1` is the first interferer lag $m$, and `p.2.2` is the
conjugated interferer lag $p$. -/
def perturbativeOutputY (S : Finset (ℤ × ℤ × ℤ)) (cX : ℤ × ℤ × ℤ → ℂ)
    (X W N_x : ℤ → ℂ) (k : ℤ) : ℂ :=
  X k + ∑ p ∈ S, cX p * W (k - p.2.1) * star (W (k - p.2.2)) * X (k - p.1) + N_x k

/-- Definitional unfolding of `perturbativeOutputY`. -/
theorem perturbativeOutputY_def (S : Finset (ℤ × ℤ × ℤ)) (cX : ℤ × ℤ × ℤ → ℂ)
    (X W N_x : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputY S cX X W N_x k =
      X k + ∑ p ∈ S, cX p * W (k - p.2.1) * star (W (k - p.2.2)) * X (k - p.1) + N_x k := by rfl

/-- Output symbol $Z_k$ at receiver 2 in the first-order regular perturbative discrete-time
two-user WDM channel model over a finite triple-lag index set $S \subset \mathbb{Z}^3$:
$Z_k = W_k + \sum_{(l, m, p) \in S} c_{l, m, p}^{(w)} X_{k - m} X_{k - p}^* W_{k - l} + N_k^{(w)}$.
-/
def perturbativeOutputZ (S : Finset (ℤ × ℤ × ℤ)) (cW : ℤ × ℤ × ℤ → ℂ)
    (X W N_w : ℤ → ℂ) (k : ℤ) : ℂ :=
  W k + ∑ p ∈ S, cW p * X (k - p.2.1) * star (X (k - p.2.2)) * W (k - p.1) + N_w k

/-- Definitional unfolding of `perturbativeOutputZ`. -/
theorem perturbativeOutputZ_def (S : Finset (ℤ × ℤ × ℤ)) (cW : ℤ × ℤ × ℤ → ℂ)
    (X W N_w : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputZ S cW X W N_w k =
      W k + ∑ p ∈ S, cW p * X (k - p.2.1) * star (X (k - p.2.2)) * W (k - p.1) + N_w k := by rfl

/-- User-swap symmetry between the two perturbative WDM receiver outputs: receiver 2's output
with input streams $(X, W)$ coincides with receiver 1's output with input streams $(W, X)$. -/
theorem perturbativeOutputZ_eq_perturbativeOutputY (S : Finset (ℤ × ℤ × ℤ))
    (cW : ℤ × ℤ × ℤ → ℂ) (X W N_w : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputZ S cW X W N_w k = perturbativeOutputY S cW W X N_w k := by rfl

/-- When the lag index set is empty, user 1's perturbative channel reduces to $X_k + N_k^{(x)}$. -/
@[simp, grind =]
theorem perturbativeOutputY_empty (cX : ℤ × ℤ × ℤ → ℂ) (X W N_x : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputY ∅ cX X W N_x k = X k + N_x k := by simp [perturbativeOutputY]

/-- When the lag index set is empty, user 2's perturbative channel reduces to $W_k + N_k^{(w)}$. -/
@[simp, grind =]
theorem perturbativeOutputZ_empty (cW : ℤ × ℤ × ℤ → ℂ) (X W N_w : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputZ ∅ cW X W N_w k = W k + N_w k := by simp [perturbativeOutputZ]

/-- When all nonlinear perturbation coefficients vanish, receiver 1's output is $X_k + N_k^{(x)}$.
-/
@[simp, grind =]
theorem perturbativeOutputY_zero_coeff (S : Finset (ℤ × ℤ × ℤ)) (X W N_x : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputY S 0 X W N_x k = X k + N_x k := by simp [perturbativeOutputY]

/-- When all nonlinear perturbation coefficients vanish, receiver 2's output is $W_k + N_k^{(w)}$.
-/
@[simp, grind =]
theorem perturbativeOutputZ_zero_coeff (S : Finset (ℤ × ℤ × ℤ)) (X W N_w : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputZ S 0 X W N_w k = W k + N_w k := by simp [perturbativeOutputZ]

/-- When user 1 transmits the zero waveform, receiver 1 observes only $N_k^{(x)}$. -/
@[simp, grind =]
theorem perturbativeOutputY_zero_inputX (S : Finset (ℤ × ℤ × ℤ)) (cX : ℤ × ℤ × ℤ → ℂ)
    (W N_x : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputY S cX 0 W N_x k = N_x k := by simp [perturbativeOutputY]

/-- When user 2 transmits the zero waveform, XPM vanishes and receiver 1 observes $X_k + N_k^{(x)}$.
-/
@[simp, grind =]
theorem perturbativeOutputY_zero_interfererW (S : Finset (ℤ × ℤ × ℤ)) (cX : ℤ × ℤ × ℤ → ℂ)
    (X N_x : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputY S cX X 0 N_x k = X k + N_x k := by simp [perturbativeOutputY]

/-- When user 2 transmits the zero waveform, receiver 2 observes only $N_k^{(w)}$. -/
@[simp, grind =]
theorem perturbativeOutputZ_zero_inputW (S : Finset (ℤ × ℤ × ℤ)) (cW : ℤ × ℤ × ℤ → ℂ)
    (X N_w : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputZ S cW X 0 N_w k = N_w k := by simp [perturbativeOutputZ]

/-- When user 1 transmits the zero waveform, XPM vanishes and receiver 2 observes $W_k + N_k^{(w)}$.
-/
@[simp, grind =]
theorem perturbativeOutputZ_zero_interfererX (S : Finset (ℤ × ℤ × ℤ)) (cW : ℤ × ℤ × ℤ → ℂ)
    (W N_w : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputZ S cW 0 W N_w k = W k + N_w k := by simp [perturbativeOutputZ]

/-- Time-shift covariance of `perturbativeOutputY`: shifting the input and noise sequences by
$d \in \mathbb{Z}$ shifts the output sequence by $d$. -/
theorem perturbativeOutputY_shift (S : Finset (ℤ × ℤ × ℤ)) (cX : ℤ × ℤ × ℤ → ℂ)
    (X W N_x : ℤ → ℂ) (k d : ℤ) :
    perturbativeOutputY S cX (fun t ↦ X (t - d)) (fun t ↦ W (t - d)) (fun t ↦ N_x (t - d)) k =
      perturbativeOutputY S cX X W N_x (k - d) := by
  simp only [perturbativeOutputY]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : k - p.2.1 - d = k - d - p.2.1 := by omega
  have h2 : k - p.2.2 - d = k - d - p.2.2 := by omega
  have h3 : k - p.1 - d = k - d - p.1 := by omega
  rw [h1, h2, h3]

/-- Time-shift covariance of `perturbativeOutputZ`. -/
theorem perturbativeOutputZ_shift (S : Finset (ℤ × ℤ × ℤ)) (cW : ℤ × ℤ × ℤ → ℂ)
    (X W N_w : ℤ → ℂ) (k d : ℤ) :
    perturbativeOutputZ S cW (fun t ↦ X (t - d)) (fun t ↦ W (t - d)) (fun t ↦ N_w (t - d)) k =
      perturbativeOutputZ S cW X W N_w (k - d) :=
  perturbativeOutputY_shift S cW W X N_w k d

/-! ### Per-Codeword Average Power Constraints -/

/-- Average symbol power $\mathbb{E}[|U|^2] = \int_\Omega \|U(\omega)\|^2 \, \mathrm{d}P(\omega)$
of a complex-valued random symbol $U$ under a measure $P$. -/
def symbolPower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℂ) : ℝ :=
  ∫ ω, ‖U ω‖ ^ 2 ∂P

/-- Definitional unfolding of `symbolPower`. -/
theorem symbolPower_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℂ) :
    symbolPower P U = ∫ ω, ‖U ω‖ ^ 2 ∂P := by rfl

/-- The second moment `symbolPower P U` is always nonnegative. -/
theorem symbolPower_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℂ) :
    0 ≤ symbolPower P U :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The symbol power of the identically zero signal is zero. -/
@[simp, grind =]
theorem symbolPower_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    symbolPower P (fun _ ↦ (0 : ℂ)) = 0 := by simp [symbolPower]

/-- On a probability space, a deterministic symbol $c \in \mathbb{C}$ has symbol power $\|c\|^2$. -/
@[simp]
theorem symbolPower_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) :
    symbolPower P (fun _ ↦ c) = ‖c‖ ^ 2 := by simp [symbolPower]

/-- Decomposition of a complex symbol's average power into the sum of its in-phase (real) and
quadrature (imaginary) component powers:
$\mathbb{E}[|U|^2] = \mathbb{E}[(U^R)^2] + \mathbb{E}[(U^I)^2]$. -/
theorem symbolPower_eq_re_add_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℂ}
    (hre : Integrable (fun ω ↦ (U ω).re ^ 2) P) (him : Integrable (fun ω ↦ (U ω).im ^ 2) P) :
    symbolPower P U = (∫ ω, (U ω).re ^ 2 ∂P) + (∫ ω, (U ω).im ^ 2 ∂P) := by
  unfold symbolPower
  have hnorm : (fun ω ↦ ‖U ω‖ ^ 2) = fun ω ↦ (U ω).re ^ 2 + (U ω).im ^ 2 := by
    ext ω; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm, integral_add hre him]

/-- Block-average transmitted power $\frac{1}{n} \sum_{k=1}^n \mathbb{E}[|U_k|^2]$ of a length-$n$
random codeword $U : \mathrm{Fin}\, n \to \Omega \to \mathbb{C}$. -/
def blockAvgPower {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) (U : Fin n → Ω → ℂ) : ℝ :=
  (∑ k : Fin n, symbolPower P (U k)) / (n : ℝ)

/-- Definitional unfolding of `blockAvgPower`. -/
theorem blockAvgPower_def {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) (U : Fin n → Ω → ℂ) :
    blockAvgPower n P U = (∑ k : Fin n, symbolPower P (U k)) / (n : ℝ) := by rfl

/-- The block-average power of any codeword is nonnegative. -/
theorem blockAvgPower_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) (U : Fin n → Ω → ℂ) :
    0 ≤ blockAvgPower n P U :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ symbolPower_nonneg P (U k)) (Nat.cast_nonneg n)

/-- For blocklength $n = 0$, `blockAvgPower` evaluates to $0$. -/
@[simp, grind =]
theorem blockAvgPower_zero_length {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Fin 0 → Ω → ℂ) :
    blockAvgPower 0 P U = 0 := by simp [blockAvgPower]

/-- If every symbol in a length-$n$ block has average power at most $P_{\max} \ge 0$, then the
block-average power is at most $P_{\max}$. -/
theorem blockAvgPower_le_of_symbolPower_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} {U : Fin n → Ω → ℂ} {P_max : ℝ}
    (hP : 0 ≤ P_max) (hU : ∀ k : Fin n, symbolPower P (U k) ≤ P_max) :
    blockAvgPower n P U ≤ P_max := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [blockAvgPower] using hP
  · unfold blockAvgPower
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    calc
      ∑ k : Fin n, symbolPower P (U k) ≤ ∑ _k : Fin n, P_max :=
        Finset.sum_le_sum fun k _ ↦ hU k
      _ = P_max * (n : ℝ) := by simp [mul_comm]

/-- Two-user average block power constraint (Equation (3)):
$\frac{1}{n} \sum_{k=1}^n \mathbb{E}[|X_k|^2] \le P_1$ and
$\frac{1}{n} \sum_{k=1}^n \mathbb{E}[|W_k|^2] \le P_2$. -/
def HasBlockPowerConstraint {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) (X W : Fin n → Ω → ℂ) (P₁ P₂ : ℝ) : Prop :=
  blockAvgPower n P X ≤ P₁ ∧ blockAvgPower n P W ≤ P₂

/-- Characterization of `HasBlockPowerConstraint`. -/
@[simp, grind =]
theorem hasBlockPowerConstraint_iff {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) (X W : Fin n → Ω → ℂ) (P₁ P₂ : ℝ) :
    HasBlockPowerConstraint n P X W P₁ P₂ ↔
      blockAvgPower n P X ≤ P₁ ∧ blockAvgPower n P W ≤ P₂ := Iff.rfl

/-- Per-symbol power bounds imply `HasBlockPowerConstraint`. -/
theorem HasBlockPowerConstraint.of_symbolPower_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} {X W : Fin n → Ω → ℂ} {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hX : ∀ k : Fin n, symbolPower P (X k) ≤ P₁)
    (hW : ∀ k : Fin n, symbolPower P (W k) ≤ P₂) :
    HasBlockPowerConstraint n P X W P₁ P₂ :=
  ⟨blockAvgPower_le_of_symbolPower_le hP₁ hX, blockAvgPower_le_of_symbolPower_le hP₂ hW⟩

/-! ### Section III & Appendix A: Memoryless Approximated Channel and Coordinate Decomposition -/

/-- Memoryless approximated channel output for user 1 (Equation (5)):
$\tilde{Y}_k = X_k + g_{(x)} |W_k|^2 X_k + N_k^{(x)}$, where $g_{(x)} = c_{0, 0, 0}^{(x)}$ is the
zero-lag cross-phase modulation coefficient. -/
def memlessOutputY (g_x x w n_x : ℂ) : ℂ :=
  x + g_x * (‖w‖ ^ 2 : ℂ) * x + n_x

/-- Definitional unfolding of `memlessOutputY`. -/
theorem memlessOutputY_def (g_x x w n_x : ℂ) :
    memlessOutputY g_x x w n_x = x + g_x * (‖w‖ ^ 2 : ℂ) * x + n_x := by rfl

/-- Memoryless approximated channel output for user 2 (Equation (6)):
$\tilde{Z}_k = W_k + g_{(w)} |X_k|^2 W_k + N_k^{(w)}$, where $g_{(w)} = c_{0, 0, 0}^{(w)}$ is the
zero-lag cross-phase modulation coefficient. -/
def memlessOutputZ (g_w x w n_w : ℂ) : ℂ :=
  w + g_w * (‖x‖ ^ 2 : ℂ) * w + n_w

/-- Definitional unfolding of `memlessOutputZ`. -/
theorem memlessOutputZ_def (g_w x w n_w : ℂ) :
    memlessOutputZ g_w x w n_w = w + g_w * (‖x‖ ^ 2 : ℂ) * w + n_w := by rfl

/-- User-swap symmetry between `memlessOutputZ` and `memlessOutputY`. -/
theorem memlessOutputZ_eq_memlessOutputY (g_w x w n_w : ℂ) :
    memlessOutputZ g_w x w n_w = memlessOutputY g_w w x n_w := by rfl

/-- Factored multiplicative-gain representation of receiver 1's memoryless output:
$\tilde{Y} = (1 + g_{(x)} |w|^2) x + n_x$. -/
theorem memlessOutputY_eq_mul_add (g_x x w n_x : ℂ) :
    memlessOutputY g_x x w n_x = (1 + g_x * (‖w‖ ^ 2 : ℂ)) * x + n_x := by
  unfold memlessOutputY; ring

/-- Factored multiplicative-gain representation of receiver 2's memoryless output:
$\tilde{Z} = (1 + g_{(w)} |x|^2) w + n_w$. -/
theorem memlessOutputZ_eq_mul_add (g_w x w n_w : ℂ) :
    memlessOutputZ g_w x w n_w = (1 + g_w * (‖x‖ ^ 2 : ℂ)) * w + n_w := by
  unfold memlessOutputZ; ring

/-- When $g_{(x)} = 0$, receiver 1's memoryless output reduces to $x + n_x$. -/
@[simp, grind =]
theorem memlessOutputY_zero_gain (x w n_x : ℂ) :
    memlessOutputY 0 x w n_x = x + n_x := by simp [memlessOutputY]

/-- When the interfering symbol $w = 0$, receiver 1's memoryless output reduces to $x + n_x$. -/
@[simp, grind =]
theorem memlessOutputY_zero_interferer (g_x x n_x : ℂ) :
    memlessOutputY g_x x 0 n_x = x + n_x := by simp [memlessOutputY]

/-- When the transmitted symbol $x = 0$, receiver 1's memoryless output is pure noise $n_x$. -/
@[simp, grind =]
theorem memlessOutputY_zero_input (g_x w n_x : ℂ) :
    memlessOutputY g_x 0 w n_x = n_x := by simp [memlessOutputY]

/-- When $g_{(w)} = 0$, receiver 2's memoryless output reduces to $w + n_w$. -/
@[simp, grind =]
theorem memlessOutputZ_zero_gain (x w n_w : ℂ) :
    memlessOutputZ 0 x w n_w = w + n_w := by simp [memlessOutputZ]

/-- When the interfering symbol $x = 0$, receiver 2's memoryless output reduces to $w + n_w$. -/
@[simp, grind =]
theorem memlessOutputZ_zero_interferer (g_w w n_w : ℂ) :
    memlessOutputZ g_w 0 w n_w = w + n_w := by simp [memlessOutputZ]

/-- When the transmitted symbol $w = 0$, receiver 2's memoryless output is pure noise $n_w$. -/
@[simp, grind =]
theorem memlessOutputZ_zero_input (g_w x n_w : ℂ) :
    memlessOutputZ g_w x 0 n_w = n_w := by simp [memlessOutputZ]

/-- Exact zero-lag reduction for user 1: restricting the full perturbative sum to the singleton
zero-lag index $\{(0, 0, 0)\}$ yields the memoryless approximated channel `memlessOutputY`. -/
theorem perturbativeOutputY_singleton_zero (cX : ℤ × ℤ × ℤ → ℂ) (X W N_x : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputY {(0, 0, 0)} cX X W N_x k =
      memlessOutputY (cX (0, 0, 0)) (X k) (W k) (N_x k) := by
  simp only [perturbativeOutputY, memlessOutputY, Finset.sum_singleton, sub_zero]
  have hmul : W k * star (W k) = (‖W k‖ ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  calc
    X k + cX (0, 0, 0) * W k * star (W k) * X k + N_x k =
        X k + cX (0, 0, 0) * (W k * star (W k)) * X k + N_x k := by ring
    _ = X k + cX (0, 0, 0) * (‖W k‖ ^ 2 : ℂ) * X k + N_x k := by rw [hmul]

/-- Exact zero-lag reduction for user 2: restricting the full perturbative sum to the singleton
zero-lag index $\{(0, 0, 0)\}$ yields the memoryless approximated channel `memlessOutputZ`. -/
theorem perturbativeOutputZ_singleton_zero (cW : ℤ × ℤ × ℤ → ℂ) (X W N_w : ℤ → ℂ) (k : ℤ) :
    perturbativeOutputZ {(0, 0, 0)} cW X W N_w k =
      memlessOutputZ (cW (0, 0, 0)) (X k) (W k) (N_w k) :=
  perturbativeOutputY_singleton_zero cW W X N_w k

/-- Real (in-phase) component of receiver 1's memoryless channel output (Equation (13)):
$\tilde{Y}^R = (1 + |W|^2 g_{(x)}^R) X^R - |W|^2 g_{(x)}^I X^I + N^{(x)R}$. -/
@[simp, grind =]
theorem memlessOutputY_re (g_x x w n_x : ℂ) :
    (memlessOutputY g_x x w n_x).re =
      (1 + ‖w‖ ^ 2 * g_x.re) * x.re - ‖w‖ ^ 2 * g_x.im * x.im + n_x.re := by
  unfold memlessOutputY
  norm_cast
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Imaginary (quadrature) component of receiver 1's memoryless channel output (Equation (14)):
$\tilde{Y}^I = (1 + |W|^2 g_{(x)}^R) X^I + |W|^2 g_{(x)}^I X^R + N^{(x)I}$. -/
@[simp, grind =]
theorem memlessOutputY_im (g_x x w n_x : ℂ) :
    (memlessOutputY g_x x w n_x).im =
      (1 + ‖w‖ ^ 2 * g_x.re) * x.im + ‖w‖ ^ 2 * g_x.im * x.re + n_x.im := by
  unfold memlessOutputY
  norm_cast
  simp only [Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Real (in-phase) component of receiver 2's memoryless channel output (Equation (15)):
$\tilde{Z}^R = (1 + |X|^2 g_{(w)}^R) W^R - |X|^2 g_{(w)}^I W^I + N^{(w)R}$. -/
@[simp, grind =]
theorem memlessOutputZ_re (g_w x w n_w : ℂ) :
    (memlessOutputZ g_w x w n_w).re =
      (1 + ‖x‖ ^ 2 * g_w.re) * w.re - ‖x‖ ^ 2 * g_w.im * w.im + n_w.re :=
  memlessOutputY_re g_w w x n_w

/-- Imaginary (quadrature) component of receiver 2's memoryless channel output (Equation (16)):
$\tilde{Z}^I = (1 + |X|^2 g_{(w)}^R) W^I + |X|^2 g_{(w)}^I W^R + N^{(w)I}$. -/
@[simp, grind =]
theorem memlessOutputZ_im (g_w x w n_w : ℂ) :
    (memlessOutputZ g_w x w n_w).im =
      (1 + ‖x‖ ^ 2 * g_w.re) * w.im + ‖x‖ ^ 2 * g_w.im * w.re + n_w.im :=
  memlessOutputY_im g_w w x n_w

/-- Effective squared gain factor $|1 + g |w|^2|^2 = 1 + 2 g^R |w|^2 + |g|^2 |w|^4$ arising in the
conditional covariance trace of the memoryless XPM channel. -/
def effectiveGainSq (g w : ℂ) : ℝ :=
  1 + 2 * g.re * ‖w‖ ^ 2 + ‖g‖ ^ 2 * ‖w‖ ^ 4

/-- Definitional unfolding of `effectiveGainSq`. -/
theorem effectiveGainSq_def (g w : ℂ) :
    effectiveGainSq g w = 1 + 2 * g.re * ‖w‖ ^ 2 + ‖g‖ ^ 2 * ‖w‖ ^ 4 := by rfl

/-- At zero XPM coupling $g = 0$, the effective squared gain is $1$. -/
@[simp, grind =]
theorem effectiveGainSq_zero_left (w : ℂ) : effectiveGainSq 0 w = 1 := by simp [effectiveGainSq]

/-- At zero interfering symbol $w = 0$, the effective squared gain is $1$. -/
@[simp, grind =]
theorem effectiveGainSq_zero_right (g : ℂ) : effectiveGainSq g 0 = 1 := by simp [effectiveGainSq]

/-- Sum-of-squares decomposition of `effectiveGainSq`:
$1 + 2 g^R |w|^2 + |g|^2 |w|^4 = (1 + |w|^2 g^R)^2 + (|w|^2 g^I)^2$. -/
theorem effectiveGainSq_eq_add_sq (g w : ℂ) :
    effectiveGainSq g w = (1 + ‖w‖ ^ 2 * g.re) ^ 2 + (‖w‖ ^ 2 * g.im) ^ 2 := by
  unfold effectiveGainSq
  have hg : ‖g‖ ^ 2 = g.re ^ 2 + g.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hg]; ring

/-- Complex norm-squared representation of `effectiveGainSq`:
$1 + 2 g^R |w|^2 + |g|^2 |w|^4 = |1 + g |w|^2|^2$. -/
theorem effectiveGainSq_eq_norm_sq (g w : ℂ) :
    effectiveGainSq g w = ‖(1 : ℂ) + g * (‖w‖ ^ 2 : ℂ)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, effectiveGainSq_eq_add_sq]
  have hre : ((1 : ℂ) + g * (‖w‖ ^ 2 : ℂ)).re = 1 + ‖w‖ ^ 2 * g.re := by
    norm_cast
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have him : ((1 : ℂ) + g * (‖w‖ ^ 2 : ℂ)).im = ‖w‖ ^ 2 * g.im := by
    norm_cast
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hre, him]; ring

/-- The effective squared gain factor `effectiveGainSq g w` is always nonnegative. -/
theorem effectiveGainSq_nonneg (g w : ℂ) : 0 ≤ effectiveGainSq g w := by
  rw [effectiveGainSq_eq_add_sq]; positivity

/-- Rotational energy identity for the noiseless real and imaginary parts of receiver 1's output. -/
theorem norm_sq_memlessOutputY_sub_noise (g_x x w : ℂ) :
    ((1 + ‖w‖ ^ 2 * g_x.re) * x.re - ‖w‖ ^ 2 * g_x.im * x.im) ^ 2 +
        ((1 + ‖w‖ ^ 2 * g_x.re) * x.im + ‖w‖ ^ 2 * g_x.im * x.re) ^ 2 =
      effectiveGainSq g_x w * (x.re ^ 2 + x.im ^ 2) := by
  rw [effectiveGainSq_eq_add_sq]; ring

/-- Rotational energy identity for the noiseless real and imaginary parts of receiver 2's output. -/
theorem norm_sq_memlessOutputZ_sub_noise (g_w x w : ℂ) :
    ((1 + ‖x‖ ^ 2 * g_w.re) * w.re - ‖x‖ ^ 2 * g_w.im * w.im) ^ 2 +
        ((1 + ‖x‖ ^ 2 * g_w.re) * w.im + ‖x‖ ^ 2 * g_w.im * w.re) ^ 2 =
      effectiveGainSq g_w x * (w.re ^ 2 + w.im ^ 2) :=
  norm_sq_memlessOutputY_sub_noise g_w w x

/-! ### 2D and 4D Real Euclidean Output Vector Representations -/

/-- Embedding of a complex symbol $z = z^R + j z^I \in \mathbb{C}$ into the 2-dimensional real
Euclidean space `EuclideanSpace ℝ (Fin 2)`. -/
def complexToEuclidean2 (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

/-- First coordinate (index `0`) of `complexToEuclidean2 z` is the real part `z.re`. -/
@[simp, grind =]
theorem complexToEuclidean2_apply_zero (z : ℂ) : complexToEuclidean2 z 0 = z.re := by rfl

/-- Second coordinate (index `1`) of `complexToEuclidean2 z` is the imaginary part `z.im`. -/
@[simp, grind =]
theorem complexToEuclidean2_apply_one (z : ℂ) : complexToEuclidean2 z 1 = z.im := by rfl

/-- `complexToEuclidean2` is continuous (and hence measurable). -/
theorem continuous_complexToEuclidean2 : Continuous complexToEuclidean2 := by
  have h : complexToEuclidean2 = fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im] := by
    ext z i; fin_cases i <;> rfl
  rw [h]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-- The squared Euclidean norm of `complexToEuclidean2 z` equals $\|z\|^2$. -/
theorem norm_sq_complexToEuclidean2 (z : ℂ) :
    ‖complexToEuclidean2 z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [complexToEuclidean2_apply_zero, complexToEuclidean2_apply_one, Real.norm_eq_abs,
    sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- 2D real Euclidean vector representation $(\tilde{Y}^R, \tilde{Y}^I)$ of receiver 1's memoryless
channel output. -/
def memlessOutputYVec (g_x x w n_x : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  complexToEuclidean2 (memlessOutputY g_x x w n_x)

/-- First coordinate of `memlessOutputYVec` is $\tilde{Y}^R$. -/
@[simp, grind =]
theorem memlessOutputYVec_apply_zero (g_x x w n_x : ℂ) :
    memlessOutputYVec g_x x w n_x 0 =
      (1 + ‖w‖ ^ 2 * g_x.re) * x.re - ‖w‖ ^ 2 * g_x.im * x.im + n_x.re := by
  simp [memlessOutputYVec]

/-- Second coordinate of `memlessOutputYVec` is $\tilde{Y}^I$. -/
@[simp, grind =]
theorem memlessOutputYVec_apply_one (g_x x w n_x : ℂ) :
    memlessOutputYVec g_x x w n_x 1 =
      (1 + ‖w‖ ^ 2 * g_x.re) * x.im + ‖w‖ ^ 2 * g_x.im * x.re + n_x.im := by
  simp [memlessOutputYVec]

/-- 2D real Euclidean vector representation $(\tilde{Z}^R, \tilde{Z}^I)$ of receiver 2's memoryless
channel output. -/
def memlessOutputZVec (g_w x w n_w : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  complexToEuclidean2 (memlessOutputZ g_w x w n_w)

/-- First coordinate of `memlessOutputZVec` is $\tilde{Z}^R$. -/
@[simp, grind =]
theorem memlessOutputZVec_apply_zero (g_w x w n_w : ℂ) :
    memlessOutputZVec g_w x w n_w 0 =
      (1 + ‖x‖ ^ 2 * g_w.re) * w.re - ‖x‖ ^ 2 * g_w.im * w.im + n_w.re := by
  simp [memlessOutputZVec]

/-- Second coordinate of `memlessOutputZVec` is $\tilde{Z}^I$. -/
@[simp, grind =]
theorem memlessOutputZVec_apply_one (g_w x w n_w : ℂ) :
    memlessOutputZVec g_w x w n_w 1 =
      (1 + ‖x‖ ^ 2 * g_w.re) * w.im + ‖x‖ ^ 2 * g_w.im * w.re + n_w.im := by
  simp [memlessOutputZVec]

/-- 4D real Euclidean vector representation $(\tilde{Y}^R, \tilde{Y}^I, \tilde{Z}^R, \tilde{Z}^I)$
of the joint two-receiver memoryless channel output used in the sum-rate covariance analysis. -/
def memlessJointOutputVec (g_x g_w x w n_x n_w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![(memlessOutputY g_x x w n_x).re, (memlessOutputY g_x x w n_x).im,
      (memlessOutputZ g_w x w n_w).re, (memlessOutputZ g_w x w n_w).im]

/-- Coordinate `0` of `memlessJointOutputVec` is $\tilde{Y}^R$. -/
@[simp, grind =]
theorem memlessJointOutputVec_apply_zero (g_x g_w x w n_x n_w : ℂ) :
    memlessJointOutputVec g_x g_w x w n_x n_w 0 =
      (1 + ‖w‖ ^ 2 * g_x.re) * x.re - ‖w‖ ^ 2 * g_x.im * x.im + n_x.re := by
  change (memlessOutputY g_x x w n_x).re = _; exact memlessOutputY_re g_x x w n_x

/-- Coordinate `1` of `memlessJointOutputVec` is $\tilde{Y}^I$. -/
@[simp, grind =]
theorem memlessJointOutputVec_apply_one (g_x g_w x w n_x n_w : ℂ) :
    memlessJointOutputVec g_x g_w x w n_x n_w 1 =
      (1 + ‖w‖ ^ 2 * g_x.re) * x.im + ‖w‖ ^ 2 * g_x.im * x.re + n_x.im := by
  change (memlessOutputY g_x x w n_x).im = _; exact memlessOutputY_im g_x x w n_x

/-- Coordinate `2` of `memlessJointOutputVec` is $\tilde{Z}^R$. -/
@[simp, grind =]
theorem memlessJointOutputVec_apply_two (g_x g_w x w n_x n_w : ℂ) :
    memlessJointOutputVec g_x g_w x w n_x n_w 2 =
      (1 + ‖x‖ ^ 2 * g_w.re) * w.re - ‖x‖ ^ 2 * g_w.im * w.im + n_w.re := by
  change (memlessOutputZ g_w x w n_w).re = _; exact memlessOutputZ_re g_w x w n_w

/-- Coordinate `3` of `memlessJointOutputVec` is $\tilde{Z}^I$. -/
@[simp, grind =]
theorem memlessJointOutputVec_apply_three (g_x g_w x w n_x n_w : ℂ) :
    memlessJointOutputVec g_x g_w x w n_x n_w 3 =
      (1 + ‖x‖ ^ 2 * g_w.re) * w.im + ‖x‖ ^ 2 * g_w.im * w.re + n_w.im := by
  change (memlessOutputZ g_w x w n_w).im = _; exact memlessOutputZ_im g_w x w n_w

end

end Papers.arxiv_2105_14964
