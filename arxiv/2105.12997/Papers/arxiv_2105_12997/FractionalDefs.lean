module
/-
Source paper attribution (adapted work):
  Title: "A unified explicit form for difference formulas for fractional and
    classical derivatives"
  Authors: W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera
  Source: arXiv:2105.12997 (v1), https://arxiv.org/abs/2105.12997
  Copyright © 2021 W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided
    without warranties — see Section 5 disclaimer of warranties).
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted
    and modified from the source preprint above; this adaptation does not imply
    endorsement by the original authors.
-/

public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import PaperLib.NumericalAnalysis.TimeIntegration.WSGD
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Whole-Line Fractional Derivatives and Shifted Grünwald-Type Difference Approximations

Formalizes the preliminary definitions and analytical infrastructure for whole-line
Riemann–Liouville, Caputo, and Grünwald–Letnikov fractional derivatives, shifted Grünwald-type
approximations (GTAs), Grünwald-type generators (GTGs), and order-$p$ convergence on $\mathbb{R}$.
The source denotes the left-tail $(-\infty, x)$ operator by ${}^{RL} D_{x-}^\alpha$ (approximated
by backward shifts $\delta_{+h}^\alpha$) and the right-tail $(x, \infty)$ operator by
${}^{RL} D_{x+}^\alpha$ (approximated by forward shifts $\delta_{-h}^\alpha$); we name these
`leftRLDeriv`/`gtaDiffLeft` and `rightRLDeriv`/`gtaDiffRight`.

## Main declarations

- `leftRLDeriv`, `rightRLDeriv`, `leftCaputoDeriv`, `rightCaputoDeriv`, `HasLeftGLDerivAt`,
  `HasRightGLDerivAt`, `leftGLDeriv`, `rightGLDeriv`: whole-line fractional derivatives.
- `gtaDiffLeft`, `gtaDiffRight`, `grunwaldApproxLeft`, `grunwaldApproxRight`,
  `shiftedGrunwaldApproxLeft`, `shiftedGrunwaldApproxRight`, `gtgSeries`, `gtgNormalizedSymbol`,
  `ApproximatesLeftAt`, `ApproximatesRightAt`, `ApproximatesLeftOrderAt`,
  `ApproximatesRightOrderAt`: shifted GTAs, generators, symbols, and order-$p$ predicates.
- `ofReal_leftRLDeriv_eq_weylComplexDifferintegral`,
  `ofReal_leftCaputoDeriv_eq_weylComplexCaputoDeriv`, `rightRLDeriv_eq_leftRLDeriv_comp_neg`,
  `rightCaputoDeriv_eq_leftCaputoDeriv_comp_neg`, `gtaDiffRight_eq_gtaDiffLeft_comp_neg`,
  `approximatesRightOrderAt_iff_left_comp_neg`: complex Weyl bridges and reflection duality.
- `abs_iteratedDeriv_le_integral_abs_succ`, `contDiff_weylRealIntegral`,
  `iteratedDeriv_weylRealIntegral`, `leftRLDeriv_eq_leftCaputoDeriv`,
  `rightRLDeriv_eq_rightCaputoDeriv`, `leftRLDeriv_natCast`, `rightRLDeriv_natCast`,
  `leftCaputoDeriv_natCast`, `integrable_leftRLDeriv`, `angularFourier_leftRLDeriv`,
  `integrable_gtaDiffLeft`, `angularFourier_gtaDiffLeft`: $C^n \cap W^{n,1}$ regularity, RL/Caputo
  coincidence, integer-order specialization, $L^1$ integrability, and angular Fourier multipliers.
- `cutoffExp`, `contDiff_cutoffExp`, `integrable_iteratedDeriv_cutoffExp`, `cutoffExp_of_le_one`,
  `cutoffExp_of_two_le`, `leftRLDeriv_cutoffExp_zero`, `gtaDiffLeft_cutoffExp_zero`: canonical
  smooth integrable cutoff-exponential witness.

## Source correspondence

- `arXiv:2105.12997v1`, Section 2: Eqs. (1)–(2) (`leftRLDeriv`, `rightRLDeriv`), Eq. (3)
  (`leftCaputoDeriv`, `rightCaputoDeriv`, `leftRLDeriv_eq_leftCaputoDeriv`,
  `rightRLDeriv_eq_rightCaputoDeriv`), Eq. (4) (`HasLeftGLDerivAt`, `HasRightGLDerivAt`,
  `leftGLDeriv`, `rightGLDeriv`, `gtgSeries_grunwaldCoeff`), Eqs. (5)–(6) (`grunwaldApproxLeft`,
  `grunwaldApproxRight`, `shiftedGrunwaldApproxLeft`, `shiftedGrunwaldApproxRight`), and
  Eqs. (7)–(9), (11) (`gtaDiffLeft`, `gtaDiffRight`, `gtgSeries`, `gtgNormalizedSymbol`,
  `ApproximatesLeftAt`, `ApproximatesRightAt`, `ApproximatesLeftOrderAt`,
  `ApproximatesRightOrderAt`).
-/

public section

open Asymptotics Complex Filter MeasureTheory NumericalAnalysis Set
open scoped Convolution ENNReal Topology

namespace Papers.arxiv_2105_12997

/-! ### Whole-Line Fractional Derivatives and Difference Approximations -/

/-- Whole-line left Riemann–Liouville fractional derivative of real order $\alpha$. -/
noncomputable def leftRLDeriv (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ * iteratedDeriv (⌊α⌋₊ + 1)
    (fun y ↦ ∫ η in Iio y, (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f η) x
lemma leftRLDeriv_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    leftRLDeriv α f x = (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ * iteratedDeriv (⌊α⌋₊ + 1)
      (fun y ↦ ∫ η in Iio y, (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f η) x := by rfl
@[simp, grind =] lemma leftRLDeriv_zero (α x : ℝ) : leftRLDeriv α (fun _ ↦ 0) x = 0 := by
  simp [leftRLDeriv_def]
/-- Whole-line right Riemann–Liouville fractional derivative of real order $\alpha$. -/
noncomputable def rightRLDeriv (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (⌊α⌋₊ + 1) * (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ * iteratedDeriv (⌊α⌋₊ + 1)
    (fun y ↦ ∫ η in Ioi y, (η - y) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f η) x
lemma rightRLDeriv_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightRLDeriv α f x = (-1 : ℝ) ^ (⌊α⌋₊ + 1) * (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
      iteratedDeriv (⌊α⌋₊ + 1)
        (fun y ↦ ∫ η in Ioi y, (η - y) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f η) x := by rfl
@[simp, grind =] lemma rightRLDeriv_zero (α x : ℝ) : rightRLDeriv α (fun _ ↦ 0) x = 0 := by
  simp [rightRLDeriv_def]

/-- Whole-line left Caputo fractional derivative of real order $\alpha$. -/
noncomputable def leftCaputoDeriv (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
    ∫ η in Iio x, (x - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * iteratedDeriv (⌊α⌋₊ + 1) f η
lemma leftCaputoDeriv_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    leftCaputoDeriv α f x = (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
      ∫ η in Iio x, (x - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * iteratedDeriv (⌊α⌋₊ + 1) f η := by
  rfl
@[simp, grind =] lemma leftCaputoDeriv_zero (α x : ℝ) : leftCaputoDeriv α (fun _ ↦ 0) x = 0 := by
  simp [leftCaputoDeriv_def]
/-- Whole-line right Caputo fractional derivative of real order $\alpha$. -/
noncomputable def rightCaputoDeriv (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (⌊α⌋₊ + 1) * (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
    ∫ η in Ioi x, (η - x) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * iteratedDeriv (⌊α⌋₊ + 1) f η
lemma rightCaputoDeriv_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightCaputoDeriv α f x = (-1 : ℝ) ^ (⌊α⌋₊ + 1) * (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
      ∫ η in Ioi x, (η - x) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * iteratedDeriv (⌊α⌋₊ + 1) f η := by
  rfl
@[simp, grind =] lemma rightCaputoDeriv_zero (α x : ℝ) : rightCaputoDeriv α (fun _ ↦ 0) x = 0 := by
  simp [rightCaputoDeriv_def]

/-- Left (backward-shifted) Grünwald-type difference operator. -/
noncomputable def gtaDiffLeft (α h r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  h ^ (-α) * ∑' k : ℕ, w k * f (x - ((k : ℝ) - r) * h)
lemma gtaDiffLeft_def (α h r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gtaDiffLeft α h r w f x = h ^ (-α) * ∑' k : ℕ, w k * f (x - ((k : ℝ) - r) * h) := by rfl
@[simp, grind =] lemma gtaDiffLeft_zero (α h r : ℝ) (w : ℕ → ℝ) (x : ℝ) :
    gtaDiffLeft α h r w (fun _ ↦ 0) x = 0 := by simp [gtaDiffLeft_def]
/-- Right (forward-shifted) Grünwald-type difference operator. -/
noncomputable def gtaDiffRight (α h r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  h ^ (-α) * ∑' k : ℕ, w k * f (x + ((k : ℝ) - r) * h)
lemma gtaDiffRight_def (α h r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gtaDiffRight α h r w f x = h ^ (-α) * ∑' k : ℕ, w k * f (x + ((k : ℝ) - r) * h) := by rfl
@[simp, grind =] lemma gtaDiffRight_zero (α h r : ℝ) (w : ℕ → ℝ) (x : ℝ) :
    gtaDiffRight α h r w (fun _ ↦ 0) x = 0 := by simp [gtaDiffRight_def]

/-- Unshifted left Grünwald difference approximation. -/
noncomputable def grunwaldApproxLeft (α h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  gtaDiffLeft α h 0 (grunwaldCoeff α) f x
lemma grunwaldApproxLeft_def (α h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    grunwaldApproxLeft α h f x = gtaDiffLeft α h 0 (grunwaldCoeff α) f x := by rfl
@[simp, grind =] lemma grunwaldApproxLeft_zero (α h x : ℝ) :
    grunwaldApproxLeft α h (fun _ ↦ 0) x = 0 := by simp [grunwaldApproxLeft_def]
/-- Unshifted right Grünwald difference approximation. -/
noncomputable def grunwaldApproxRight (α h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  gtaDiffRight α h 0 (grunwaldCoeff α) f x
lemma grunwaldApproxRight_def (α h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    grunwaldApproxRight α h f x = gtaDiffRight α h 0 (grunwaldCoeff α) f x := by rfl
@[simp, grind =] lemma grunwaldApproxRight_zero (α h x : ℝ) :
    grunwaldApproxRight α h (fun _ ↦ 0) x = 0 := by simp [grunwaldApproxRight_def]
/-- Shifted left Grünwald difference approximation with shift $r$. -/
noncomputable def shiftedGrunwaldApproxLeft (α h r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  gtaDiffLeft α h r (grunwaldCoeff α) f x
lemma shiftedGrunwaldApproxLeft_def (α h r : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    shiftedGrunwaldApproxLeft α h r f x = gtaDiffLeft α h r (grunwaldCoeff α) f x := by rfl
@[simp, grind =] lemma shiftedGrunwaldApproxLeft_zero_shift (α h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    shiftedGrunwaldApproxLeft α h 0 f x = grunwaldApproxLeft α h f x := by rfl
/-- Shifted right Grünwald difference approximation with shift $r$. -/
noncomputable def shiftedGrunwaldApproxRight (α h r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  gtaDiffRight α h r (grunwaldCoeff α) f x
lemma shiftedGrunwaldApproxRight_def (α h r : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    shiftedGrunwaldApproxRight α h r f x = gtaDiffRight α h r (grunwaldCoeff α) f x := by rfl
@[simp, grind =] lemma shiftedGrunwaldApproxRight_zero_shift (α h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    shiftedGrunwaldApproxRight α h 0 f x = grunwaldApproxRight α h f x := by rfl

/-- Generating power series $W(z) = \sum_{k=0}^\infty w_k z^k$ of a weight sequence $w$. -/
noncomputable def gtgSeries (w : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, w k * z ^ k
lemma gtgSeries_def (w : ℕ → ℝ) (z : ℝ) : gtgSeries w z = ∑' k : ℕ, w k * z ^ k := by rfl
@[simp, grind =] lemma gtgSeries_zero (w : ℕ → ℝ) : gtgSeries w 0 = w 0 := by
  rw [gtgSeries_def, tsum_eq_single 0]; · simp
  · intro k hk; simp [zero_pow hk]
/-- For $|z| < 1$, the Grünwald generating series equals $(1 - z)^\alpha$. -/
theorem gtgSeries_grunwaldCoeff {α z : ℝ} (hz : |z| < 1) :
    gtgSeries (grunwaldCoeff α) z = (1 - z) ^ α := (hasSum_grunwaldCoeff_real α hz).tsum_eq
/-- Normalized exponential symbol $G(z) = z^{-\alpha} W(\mathrm{e}^{-z}) \mathrm{e}^{rz}$. -/
noncomputable def gtgNormalizedSymbol (α r : ℝ) (w : ℕ → ℝ) (z : ℝ) : ℝ :=
  z ^ (-α) * gtgSeries w (Real.exp (-z)) * Real.exp (r * z)
lemma gtgNormalizedSymbol_def (α r : ℝ) (w : ℕ → ℝ) (z : ℝ) :
    gtgNormalizedSymbol α r w z = z ^ (-α) * gtgSeries w (Real.exp (-z)) * Real.exp (r * z) := by
  rfl
@[simp, grind =] lemma gtgNormalizedSymbol_zero_shift (α : ℝ) (w : ℕ → ℝ) (z : ℝ) :
    gtgNormalizedSymbol α 0 w z = z ^ (-α) * gtgSeries w (Real.exp (-z)) := by
  simp [gtgNormalizedSymbol_def]

/-- Predicate asserting that $f$ has left Grünwald–Letnikov derivative `val` at $x$. -/
def HasLeftGLDerivAt (α : ℝ) (f : ℝ → ℝ) (x val : ℝ) : Prop :=
  Tendsto (fun h ↦ grunwaldApproxLeft α h f x) (𝓝[>] 0) (𝓝 val)
lemma hasLeftGLDerivAt_def (α : ℝ) (f : ℝ → ℝ) (x val : ℝ) : HasLeftGLDerivAt α f x val ↔
    Tendsto (fun h ↦ grunwaldApproxLeft α h f x) (𝓝[>] 0) (𝓝 val) := Iff.rfl
/-- Predicate asserting that $f$ has right Grünwald–Letnikov derivative `val` at $x$. -/
def HasRightGLDerivAt (α : ℝ) (f : ℝ → ℝ) (x val : ℝ) : Prop :=
  Tendsto (fun h ↦ grunwaldApproxRight α h f x) (𝓝[>] 0) (𝓝 val)
lemma hasRightGLDerivAt_def (α : ℝ) (f : ℝ → ℝ) (x val : ℝ) : HasRightGLDerivAt α f x val ↔
    Tendsto (fun h ↦ grunwaldApproxRight α h f x) (𝓝[>] 0) (𝓝 val) := Iff.rfl
/-- Whole-line left Grünwald–Letnikov fractional derivative. -/
noncomputable def leftGLDeriv (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) (fun h ↦ grunwaldApproxLeft α h f x)
lemma leftGLDeriv_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    leftGLDeriv α f x = limUnder (𝓝[>] 0) (fun h ↦ grunwaldApproxLeft α h f x) := by rfl
/-- Whole-line right Grünwald–Letnikov fractional derivative. -/
noncomputable def rightGLDeriv (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) (fun h ↦ grunwaldApproxRight α h f x)
lemma rightGLDeriv_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightGLDeriv α f x = limUnder (𝓝[>] 0) (fun h ↦ grunwaldApproxRight α h f x) := by rfl
/-- Evaluation of `leftGLDeriv` from `HasLeftGLDerivAt`. -/
theorem HasLeftGLDerivAt.leftGLDeriv_eq {α : ℝ} {f : ℝ → ℝ} {x val : ℝ}
    (h : HasLeftGLDerivAt α f x val) : leftGLDeriv α f x = val := h.limUnder_eq
/-- Evaluation of `rightGLDeriv` from `HasRightGLDerivAt`. -/
theorem HasRightGLDerivAt.rightGLDeriv_eq {α : ℝ} {f : ℝ → ℝ} {x val : ℝ}
    (h : HasRightGLDerivAt α f x val) : rightGLDeriv α f x = val := h.limUnder_eq

/-- Pointwise convergence of `gtaDiffLeft α h r w f x` to `leftRLDeriv α f x` as $h \to 0^+$. -/
def ApproximatesLeftAt (α r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun h ↦ gtaDiffLeft α h r w f x) (𝓝[>] 0) (𝓝 (leftRLDeriv α f x))
lemma approximatesLeftAt_def (α r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ApproximatesLeftAt α r w f x ↔
      Tendsto (fun h ↦ gtaDiffLeft α h r w f x) (𝓝[>] 0) (𝓝 (leftRLDeriv α f x)) := Iff.rfl
/-- Pointwise convergence of `gtaDiffRight α h r w f x` to `rightRLDeriv α f x` as $h \to 0^+$. -/
def ApproximatesRightAt (α r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun h ↦ gtaDiffRight α h r w f x) (𝓝[>] 0) (𝓝 (rightRLDeriv α f x))
lemma approximatesRightAt_def (α r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ApproximatesRightAt α r w f x ↔
      Tendsto (fun h ↦ gtaDiffRight α h r w f x) (𝓝[>] 0) (𝓝 (rightRLDeriv α f x)) := Iff.rfl
/-- Order-$p$ approximation predicate for `gtaDiffLeft` at $x$ as $h \to 0^+$. -/
def ApproximatesLeftOrderAt (α r : ℝ) (p : ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (fun h ↦ gtaDiffLeft α h r w f x - leftRLDeriv α f x) =O[𝓝[>] 0] (fun h ↦ h ^ p)
lemma approximatesLeftOrderAt_def (α r : ℝ) (p : ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ApproximatesLeftOrderAt α r p w f x ↔
      (fun h ↦ gtaDiffLeft α h r w f x - leftRLDeriv α f x) =O[𝓝[>] 0] (fun h ↦ h ^ p) := Iff.rfl
/-- Order-$p$ approximation predicate for `gtaDiffRight` at $x$ as $h \to 0^+$. -/
def ApproximatesRightOrderAt (α r : ℝ) (p : ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (fun h ↦ gtaDiffRight α h r w f x - rightRLDeriv α f x) =O[𝓝[>] 0] (fun h ↦ h ^ p)
lemma approximatesRightOrderAt_def (α r : ℝ) (p : ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ApproximatesRightOrderAt α r p w f x ↔
      (fun h ↦ gtaDiffRight α h r w f x - rightRLDeriv α f x) =O[𝓝[>] 0] (fun h ↦ h ^ p) := Iff.rfl
/-! ### Bridges to Complex Whole-Line Weyl Operators and Reflection Duality -/
private lemma deriv_ofReal_comp (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (g y : ℂ)) x = ((deriv g x : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g x
  · simpa [Function.comp_def] using ((ofRealCLM.hasDerivAt (x := g x)).scomp x hg.hasDerivAt).deriv
  · have hng : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (g y : ℂ)) x := fun hd ↦ hg
      (by simpa [Function.comp_def] using (reCLM.differentiableAt (x := (g x : ℂ))).comp x hd)
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, ofReal_zero]
private lemma iteratedDeriv_ofReal_comp (m : ℕ) (g : ℝ → ℝ) :
    ∀ x : ℝ, iteratedDeriv m (fun y ↦ (g y : ℂ)) x = ((iteratedDeriv m g x : ℝ) : ℂ) := by
  induction m with
  | zero => intro x; simp
  | succ m ih => intro x; rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih, deriv_ofReal_comp]
private lemma ofReal_integral_Iio_eq_weylComplexIntegral (α : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    (((Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
        ∫ η in Iio y, (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * g η : ℝ) : ℂ) =
      weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun z ↦ (g z : ℂ)) y := by
  rw [weylComplexIntegral_eq_integral_Iio, ofReal_mul, ofReal_inv,
    show -((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) = ((((⌊α⌋₊ + 1 : ℕ) : ℝ) - α : ℝ) : ℂ) by
      push_cast; ring, Gamma_ofReal, ← integral_complex_ofReal]
  congr 1; refine setIntegral_congr_fun measurableSet_Iio fun η (hη : η < y) ↦ ?_
  rw [ofReal_mul, ofReal_cpow (sub_pos.mpr hη).le]; push_cast; rfl

/-- Coercion bridge identifying `leftRLDeriv` ($\alpha \ge 0$) with `weylComplexDifferintegral`. -/
theorem ofReal_leftRLDeriv_eq_weylComplexDifferintegral {α : ℝ} (hα : 0 ≤ α) (f : ℝ → ℝ) (x : ℝ) :
    ((leftRLDeriv α f x : ℝ) : ℂ) = weylComplexDifferintegral (α : ℂ) (fun y ↦ (f y : ℂ)) x := by
  have hre : ((α : ℂ)).re = α := ofReal_re α
  rw [weylComplexDifferintegral_of_re_nonneg (hre ▸ hα), hre,
    show weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (f y : ℂ)) =
      fun y ↦ (((Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ : ℝ) : ℂ) *
        ((∫ η in Iio y, (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f η : ℝ) : ℂ) from
      funext fun y ↦ by rw [← ofReal_mul, ofReal_integral_Iio_eq_weylComplexIntegral],
    iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_comp, ← ofReal_mul, leftRLDeriv_def]
/-- Coercion bridge identifying `leftCaputoDeriv` with `weylComplexCaputoDeriv`. -/
theorem ofReal_leftCaputoDeriv_eq_weylComplexCaputoDeriv (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ((leftCaputoDeriv α f x : ℝ) : ℂ) = weylComplexCaputoDeriv (α : ℂ) (fun y ↦ (f y : ℂ)) x := by
  rw [weylComplexCaputoDeriv_def, ofReal_re, leftCaputoDeriv_def,
    ofReal_integral_Iio_eq_weylComplexIntegral]
  congr 1; ext z; exact (iteratedDeriv_ofReal_comp (⌊α⌋₊ + 1) f z).symm

private lemma setIntegral_Ioi_rpow_eq_Iio_neg (β : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    (∫ η in Ioi y, (η - y) ^ β * g η) = ∫ u in Iio (-y), ((-y) - u) ^ β * g (-u) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
    ← integral_neg_eq_self (fun η : ℝ ↦ (Ioi y).indicator (fun s ↦ (s - y) ^ β * g s) η) volume]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); by_cases hu : u < -y
  · simp only [mem_Ioi, show y < -u by linarith, indicator_of_mem, mem_Iio, hu]; congr 2; ring
  · simp [mem_Ioi, show ¬ y < -u by linarith, mem_Iio, hu]

/-- Reflection duality expressing `rightRLDeriv` via `leftRLDeriv` of $y \mapsto f(-y)$ at $-x$. -/
theorem rightRLDeriv_eq_leftRLDeriv_comp_neg (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightRLDeriv α f x = leftRLDeriv α (fun y ↦ f (-y)) (-x) := by
  set n : ℕ := ⌊α⌋₊ + 1; let G : ℝ → ℝ := fun z ↦ ∫ u in Iio z, (z - u) ^ ((n : ℝ) - α - 1) * f (-u)
  have hfun : (fun y ↦ ∫ η in Ioi y, (η - y) ^ ((n : ℝ) - α - 1) * f η) = fun y ↦ G (-y) :=
    funext fun y ↦ setIntegral_Ioi_rpow_eq_Iio_neg ((n : ℝ) - α - 1) f y
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [rightRLDeriv_def, leftRLDeriv_def, hfun, iteratedDeriv_comp_neg]
  change (-1 : ℝ) ^ n * (Real.Gamma ((n : ℝ) - α))⁻¹ * ((-1 : ℝ) ^ n • iteratedDeriv n G (-x)) = _
  rw [smul_eq_mul]; linear_combination (Real.Gamma ((n : ℝ) - α))⁻¹ * iteratedDeriv n G (-x) * hsign
/-- Reflection duality expressing `rightCaputoDeriv` via `leftCaputoDeriv` of $y \mapsto f(-y)$. -/
theorem rightCaputoDeriv_eq_leftCaputoDeriv_comp_neg (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightCaputoDeriv α f x = leftCaputoDeriv α (fun y ↦ f (-y)) (-x) := by
  set n : ℕ := ⌊α⌋₊ + 1; have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [rightCaputoDeriv_def, leftCaputoDeriv_def,
    setIntegral_Ioi_rpow_eq_Iio_neg ((n : ℝ) - α - 1) (iteratedDeriv n f) x]
  have hint : (∫ u in Iio (-x), ((-x) - u) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f (-u)) =
      (-1 : ℝ) ^ n * ∫ u in Iio (-x),
        ((-x) - u) ^ ((n : ℝ) - α - 1) * iteratedDeriv n (fun y ↦ f (-y)) u := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Iio fun u _ ↦ ?_
    rw [show iteratedDeriv n f (-u) = (-1 : ℝ) ^ n * iteratedDeriv n (fun y ↦ f (-y)) u by
      rw [iteratedDeriv_comp_neg, smul_eq_mul, ← mul_assoc, hsign, one_mul]]; ring
  rw [hint]; linear_combination (Real.Gamma ((n : ℝ) - α))⁻¹ *
    (∫ u in Iio (-x), ((-x) - u) ^ ((n : ℝ) - α - 1) * iteratedDeriv n (fun y ↦ f (-y)) u) * hsign
/-- Reflection duality expressing `gtaDiffRight` via `gtaDiffLeft` of $y \mapsto f(-y)$ at $-x$. -/
theorem gtaDiffRight_eq_gtaDiffLeft_comp_neg (α h r : ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gtaDiffRight α h r w f x = gtaDiffLeft α h r w (fun y ↦ f (-y)) (-x) := by
  simp only [gtaDiffRight_def, gtaDiffLeft_def]
  congr 1; refine tsum_congr fun k ↦ ?_; congr 2; ring
/-- Reflection equivalence between right and left order-$p$ GTA approximation at $x$. -/
@[simp, grind =]
theorem approximatesRightOrderAt_iff_left_comp_neg (α r : ℝ) (p : ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ApproximatesRightOrderAt α r p w f x ↔
      ApproximatesLeftOrderAt α r p w (fun y ↦ f (-y)) (-x) := by
  simp_rw [approximatesRightOrderAt_def, approximatesLeftOrderAt_def,
    gtaDiffRight_eq_gtaDiffLeft_comp_neg, rightRLDeriv_eq_leftRLDeriv_comp_neg]

/-! ### $C^n \cap W^{n,1}$ Regularity, RL = Caputo Coincidence, $L^1$ Bounds & Fourier Symbols -/

private lemma beta_pos_and_le_one {α : ℝ} (hα : 0 ≤ α) :
    0 < ((⌊α⌋₊ + 1 : ℕ) : ℝ) - α ∧ ((⌊α⌋₊ + 1 : ℕ) : ℝ) - α ≤ 1 := by
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨by linarith [Nat.lt_floor_add_one α], by linarith [Nat.floor_le hα]⟩
private lemma contDiff_and_integrable_comp_neg {n : ℕ} {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ n f) (hf_int : ∀ j ≤ n, Integrable (iteratedDeriv j f) volume) :
    ContDiff ℝ n (fun y : ℝ ↦ f (-y)) ∧
      ∀ j ≤ n, Integrable (iteratedDeriv j (fun y : ℝ ↦ f (-y))) volume :=
  ⟨hf_cd.comp contDiff_neg, fun j hj ↦ by
    rw [show iteratedDeriv j (fun y : ℝ ↦ f (-y)) = fun y ↦ (-1 : ℝ) ^ j * iteratedDeriv j f (-y)
      from funext fun y ↦ by rw [iteratedDeriv_comp_neg, smul_eq_mul]]
    exact ((hf_int j hj).comp_neg).const_mul ((-1 : ℝ) ^ j)⟩
private lemma tendsto_zero_atBot_of_contDiff_one_integrable {u : ℝ → ℝ} (hu_cd : ContDiff ℝ 1 u)
    (hu : Integrable u volume) (hu' : Integrable (deriv u) volume) : Tendsto u atBot (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ ↦ (hu_cd.differentiable one_ne_zero x).hasDerivAt) hu'.integrableOn hu.integrableOn
private lemma contDiff_iteratedDeriv_of_le {m k n : ℕ} {f : ℝ → ℝ} (h : m + k ≤ n)
    (hf : ContDiff ℝ n f) : ContDiff ℝ m (iteratedDeriv k f) := by
  induction k generalizing f n with
  | zero => simpa using hf.of_le (by exact_mod_cast h)
  | succ k ih => obtain (_ | n) := n; · omega
                 simpa [iteratedDeriv_succ'] using ih (n := n) (by omega) hf.deriv'
private lemma integral_Iio_deriv_eq_self {u : ℝ → ℝ} (hu_cd : ContDiff ℝ 1 u)
    (hu_int : Integrable u volume) (hu'_int : Integrable (deriv u) volume) (x : ℝ) :
    ∫ η in Iio x, deriv u η = u x := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic, integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y _ ↦ (hu_cd.differentiable one_ne_zero y).hasDerivAt)
    hu'_int.integrableOn (tendsto_zero_atBot_of_contDiff_one_integrable hu_cd hu_int hu'_int),
    sub_zero]
private lemma abs_le_integral_abs_deriv {u : ℝ → ℝ} (hu_cd : ContDiff ℝ 1 u)
    (hu_int : Integrable u volume) (hu'_int : Integrable (deriv u) volume) (x : ℝ) :
    |u x| ≤ ∫ t : ℝ, |deriv u t| := by
  rw [← integral_Iio_deriv_eq_self hu_cd hu_int hu'_int x, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    (setIntegral_congr_fun measurableSet_Iio fun _ _ ↦ Real.norm_eq_abs _).trans_le <|
      setIntegral_le_integral hu'_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- Pointwise bound on lower derivatives in $C^n(\mathbb{R}) \cap W^{n,1}(\mathbb{R})$. -/
theorem abs_iteratedDeriv_le_integral_abs_succ {n k : ℕ} {f : ℝ → ℝ} (hk : k < n)
    (hf_cd : ContDiff ℝ n f) (hf_int : ∀ j ≤ n, Integrable (iteratedDeriv j f) volume) (x : ℝ) :
    |iteratedDeriv k f x| ≤ ∫ t : ℝ, |iteratedDeriv (k + 1) f t| := by
  have hk_cd : ContDiff ℝ 1 (iteratedDeriv k f) := contDiff_iteratedDeriv_of_le (by omega) hf_cd
  have hderiv : deriv (iteratedDeriv k f) = iteratedDeriv (k + 1) f := iteratedDeriv_succ.symm
  simpa only [hderiv] using
    abs_le_integral_abs_deriv hk_cd (hf_int k hk.le) (hderiv ▸ hf_int (k + 1) hk) x

private lemma setIntegral_Iio_rpow_eq_Ioi_sub (β : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    (∫ η in Iio y, (y - η) ^ β * g η) = ∫ t in Ioi (0 : ℝ), t ^ β * g (y - t) := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self
      (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ s ^ β * g (y - s)) t) volume y]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  by_cases hη : η < y <;> simp [hη, show 0 < y - η ↔ η < y from sub_pos]
private lemma integrableOn_and_bound_rpow_mul_sub_Ioi {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ volume) {a b M y : ℝ}
    (hM : ∀ u ∈ Icc (a - 1) b, ‖ψ u‖ ≤ M) (hy : y ∈ Icc a b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * ψ (y - t)) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), t ^ (β - 1) * ‖ψ (y - t)‖) ≤
        max M 0 * (∫ t in Ioc (0 : ℝ) 1, t ^ (β - 1)) + ∫ u : ℝ, ‖ψ u‖ := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (β - 1) * ψ (y - t)) volume :=
    ((measurable_id.pow_const (β - 1)).mul
      (hψ_cont.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
  have hI01 : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h1_le : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ (β - 1) * ‖ψ (y - t)‖ ≤ max M 0 * t ^ (β - 1) :=
    fun t ht ↦ mul_comm (max M 0) (t ^ (β - 1)) ▸ mul_le_mul_of_nonneg_left
      ((hM (y - t) ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.1]⟩).trans (le_max_left _ _))
      (Real.rpow_nonneg ht.1.le _)
  have h2_le : ∀ t ∈ Ioi (1 : ℝ), t ^ (β - 1) * ‖ψ (y - t)‖ ≤ ‖ψ (y - t)‖ :=
    fun t (ht : 1 < t) ↦ mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith))
  have hi1 : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * ψ (y - t)) (Ioc 0 1) volume :=
    (hI01.const_mul (max M 0)).mono' hm.restrict <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]; exact h1_le t ht
  have hi2 : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * ψ (y - t)) (Ioi 1) volume :=
    (hψ_int.norm.comp_sub_left y).integrableOn.mono' hm.restrict <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)]
      exact h2_le t ht
  have hi_all : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * ψ (y - t)) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hi1.union hi2
  have hin : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * ‖ψ (y - t)‖) (Ioi 0) volume :=
    IntegrableOn.congr_fun hi_all.norm (fun t (ht : 0 < t) ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]) measurableSet_Ioi
  refine ⟨hi_all, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (s := Ioc (0 : ℝ) 1) (t := Ioi (1 : ℝ))
    (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2) measurableSet_Ioi
    (hin.mono_set Ioc_subset_Ioi_self) (hin.mono_set (Ioi_subset_Ioi zero_le_one)),
    ← integral_const_mul]
  exact add_le_add (setIntegral_mono_on (hin.mono_set Ioc_subset_Ioi_self) (hI01.const_mul _)
    measurableSet_Ioc h1_le) ((setIntegral_mono_on (hin.mono_set (Ioi_subset_Ioi zero_le_one))
      (hψ_int.norm.comp_sub_left y).integrableOn measurableSet_Ioi h2_le).trans <|
      (setIntegral_le_integral (hψ_int.norm.comp_sub_left y)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans_eq
        (integral_sub_left_eq_self (fun u : ℝ ↦ ‖ψ u‖) volume y))
private lemma integrableOn_rpow_mul_sub_Ioi {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ volume) (y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * ψ (y - t)) (Ioi 0) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (y - 1) y) hψ_cont.continuousOn
  exact (integrableOn_and_bound_rpow_mul_sub_Ioi hβ₀ hβ₁ hψ_cont hψ_int hM ⟨le_rfl, le_rfl⟩).1
private lemma continuous_weylRealKernel {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ volume) :
    Continuous (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * ψ (y - t)) := by
  rw [continuous_iff_continuousAt]; intro x
  have hsplit : (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * ψ (y - t)) =
      fun y : ℝ ↦ (∫ t in Ioc (0 : ℝ) 1, t ^ (β - 1) * ψ (y - t)) +
        ∫ η : ℝ, (Iio (y - 1)).indicator (fun u ↦ (y - u) ^ (β - 1) * ψ u) η := by
    ext y; have hi := integrableOn_rpow_mul_sub_Ioi hβ₀ hβ₁ hψ_cont hψ_int y
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (s := Ioc (0 : ℝ) 1)
      (t := Ioi (1 : ℝ)) (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one))]
    congr 1; rw [← integral_indicator measurableSet_Ioi, ← integral_sub_left_eq_self
      (fun t : ℝ ↦ (Ioi (1 : ℝ)).indicator (fun s ↦ s ^ (β - 1) * ψ (y - s)) t) volume y]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_); by_cases hη : η < y - 1
    · simp [mem_Iio, hη, mem_Ioi, show 1 < y - η by linarith]
    · simp [mem_Iio, hη, mem_Ioi, show ¬ 1 < y - η by linarith]
  rw [hsplit]; refine ContinuousAt.add ?_ ?_
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (x - 2) (x + 1)) hψ_cont.continuousOn
    have hI01 : IntegrableOn (fun t : ℝ ↦ max M 0 * t ^ (β - 1)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (max M 0))
    refine continuousAt_of_dominated (bound := fun t : ℝ ↦ max M 0 * t ^ (β - 1))
      (Eventually.of_forall fun y ↦ (((measurable_id.pow_const (β - 1)).mul
        (hψ_cont.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable)
      ?_ hI01 (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _; fun_prop)
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hdist : |y - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM (y - t) ⟨by linarith [(abs_lt.mp hdist).1, ht.2],
      by linarith [(abs_lt.mp hdist).2, ht.1]⟩).trans (le_max_left _ _))
      (Real.rpow_nonneg ht.1.le _)
  · refine continuousAt_of_dominated (bound := fun η : ℝ ↦ ‖ψ η‖)
      (Eventually.of_forall fun y ↦ (((measurable_const.sub measurable_id).pow_const (β - 1) |>.mul
        hψ_cont.measurable).indicator measurableSet_Iio).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ Eventually.of_forall fun η ↦ ?_) hψ_int.norm ?_
    · by_cases hη : η < y - 1
      · have hyη : 1 < y - η := by linarith
        simp only [mem_Iio, hη, indicator_of_mem, norm_mul,
          Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hyη).le _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos hyη.le (by linarith))
      · simp [mem_Iio, hη]
    · filter_upwards [(show ∀ᵐ η : ℝ, η ≠ x - 1 by rw [ae_iff]; simp)] with η hη
      rcases lt_or_gt_of_ne hη with hlt | hgt
      · have hev : (fun y : ℝ ↦ (Iio (y - 1)).indicator (fun u ↦ (y - u) ^ (β - 1) * ψ u) η) =ᶠ[𝓝 x]
            fun y : ℝ ↦ (y - η) ^ (β - 1) * ψ η := by
          filter_upwards [Ioi_mem_nhds (by linarith : η + 1 < x)] with y (hy : η + 1 < y)
          exact indicator_of_mem (show η ∈ Iio (y - 1) by simp; linarith) _
        exact ((ContinuousAt.comp (g := fun u : ℝ ↦ u ^ (β - 1)) (f := fun y : ℝ ↦ y - η)
          (Real.continuousAt_rpow_const (x - η) (β - 1) (Or.inl (by linarith)))
          (by fun_prop)).mul continuousAt_const).congr hev.symm
      · have hev : (fun y : ℝ ↦ (Iio (y - 1)).indicator (fun u ↦ (y - u) ^ (β - 1) * ψ u) η) =ᶠ[𝓝 x]
            0 := by
          filter_upwards [Iio_mem_nhds (by linarith : x < η + 1)] with y (hy : y < η + 1)
          exact indicator_of_notMem (show η ∉ Iio (y - 1) by simp; linarith) _
        exact continuousAt_const.congr hev.symm
private lemma hasDerivAt_weylRealKernel {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_int : Integrable φ volume)
    (hφ'_int : Integrable (deriv φ) volume) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * φ (y - t))
      (∫ t in Ioi (0 : ℝ), t ^ (β - 1) * deriv φ (x - t)) x := by
  let G : ℝ → ℝ := fun y ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * φ (y - t)
  let G' : ℝ → ℝ := fun y ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * deriv φ (y - t)
  have hφ'_cont : Continuous (deriv φ) := hφ_cd.continuous_deriv le_rfl
  have hG'_cont : Continuous G' := continuous_weylRealKernel hβ₀ hβ₁ hφ'_cont hφ'_int
  have hftc_step : ∀ {a b : ℝ}, a ≤ b → ∫ y in a..b, G' y = G b - G a := fun {a b} hab ↦ by
    let μ₁ : Measure ℝ := volume.restrict (Ioc a b)
    let μ₂ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let F : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ (β - 1) * deriv φ (p.1 - p.2)
    have hF_meas : AEStronglyMeasurable F (μ₁.prod μ₂) :=
      (((measurable_snd.pow_const (β - 1)).mul
        (hφ'_cont.comp (continuous_fst.sub continuous_snd)).measurable)).aestronglyMeasurable
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (a - 1) b) hφ'_cont.continuousOn
    have hF_int : Integrable F (μ₁.prod μ₂) := by
      rw [integrable_prod_iff hF_meas]; refine ⟨Eventually.of_forall fun y ↦
        integrableOn_rpow_mul_sub_Ioi hβ₀ hβ₁ hφ'_cont hφ'_int y, ?_⟩
      have hnorm_fun : (fun y : ℝ ↦ ∫ t : ℝ, ‖F (y, t)‖ ∂μ₂) =
          fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * ‖deriv φ (y - t)‖ := by
        ext y; refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        dsimp only [F]; rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      refine (integrable_const
        (max M 0 * (∫ t in Ioc (0 : ℝ) 1, t ^ (β - 1)) + ∫ u : ℝ, ‖deriv φ u‖)).mono'
        (hnorm_fun ▸ (continuous_weylRealKernel hβ₀ hβ₁ hφ'_cont.norm
          hφ'_int.norm).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), congrFun hnorm_fun y]
      exact (integrableOn_and_bound_rpow_mul_sub_Ioi hβ₀ hβ₁ hφ'_cont hφ'_int hM ⟨hy.1.le, hy.2⟩).2
    rw [intervalIntegral.integral_of_le hab]
    change ∫ y : ℝ, (∫ t : ℝ, F (y, t) ∂μ₂) ∂μ₁ = G b - G a; rw [integral_integral_swap hF_int]
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        (∫ y : ℝ, F (y, t) ∂μ₁) = t ^ (β - 1) * φ (b - t) - t ^ (β - 1) * φ (a - t) := fun t _ ↦ by
      change ∫ y in Ioc a b, t ^ (β - 1) * deriv φ (y - t) = _
      rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
      have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun z : ℝ ↦ φ (z - t)) (deriv φ (y - t)) y :=
        fun y _ ↦ (((hφ_cd.differentiable one_ne_zero (y - t)).hasDerivAt.scomp y
          ((hasDerivAt_id y).sub_const t)).congr_deriv (one_smul ℝ _))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hφ'_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable a b), mul_sub]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner,
      integral_sub (integrableOn_rpow_mul_sub_Ioi hβ₀ hβ₁ hφ_cd.continuous hφ_int b)
        (integrableOn_rpow_mul_sub_Ioi hβ₀ hβ₁ hφ_cd.continuous hφ_int a)]
  have hev : G =ᶠ[𝓝 x] fun y : ℝ ↦ G (x - 1) + ∫ u in (x - 1)..y, G' u := by
    filter_upwards [Ioi_mem_nhds (by linarith : x - 1 < x)] with y hy
    rw [hftc_step hy.le, add_sub_cancel]
  have hd := (hasDerivAt_const x (G (x - 1))).add
    (intervalIntegral.integral_hasDerivAt_right (hG'_cont.intervalIntegrable (x - 1) x)
      (hG'_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hG'_cont.continuousAt)
  rw [zero_add] at hd; exact hd.congr_of_eventuallyEq hev
private lemma contDiff_and_iteratedDeriv_weylRealKernel {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (n : ℕ) : ∀ {f : ℝ → ℝ}, ContDiff ℝ n f → (∀ j ≤ n, Integrable (iteratedDeriv j f) volume) →
      ContDiff ℝ n (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * f (y - t)) ∧ ∀ k ≤ n, ∀ x : ℝ,
        iteratedDeriv k (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * f (y - t)) x =
          ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * iteratedDeriv k f (x - t) := by
  induction n with
  | zero => intro f hf_cd hf_int
            exact ⟨(Nat.cast_zero (R := WithTop ℕ∞)).symm ▸ contDiff_zero.mpr
              (continuous_weylRealKernel hβ₀ hβ₁ hf_cd.continuous (by simpa using hf_int 0 le_rfl)),
              fun k hk x ↦ by obtain rfl := Nat.le_zero.mp hk; simp⟩
  | succ n ih =>
    intro f hf_cd hf_int
    have hf1 : ContDiff ℝ 1 f := hf_cd.of_le (by exact_mod_cast Nat.succ_pos n)
    have hf0_int : Integrable f volume := by simpa using hf_int 0 (Nat.zero_le _)
    have hf'_int : Integrable (deriv f) volume := by
      simpa [iteratedDeriv_one] using hf_int 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hd_eq : deriv (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * f (y - t)) =
        fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * deriv f (y - t) :=
      funext fun y ↦ (hasDerivAt_weylRealKernel hβ₀ hβ₁ hf1 hf0_int hf'_int y).deriv
    have h_ih := ih (f := deriv f) hf_cd.deriv' fun j hj ↦ by
      simpa [iteratedDeriv_succ'] using hf_int (j + 1) (Nat.add_le_add_right hj 1)
    refine ⟨?_, fun k hk x ↦ ?_⟩
    · rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      exact ⟨fun y ↦ (hasDerivAt_weylRealKernel hβ₀ hβ₁ hf1 hf0_int hf'_int y).differentiableAt,
        by simp, hd_eq ▸ h_ih.1⟩
    · rcases k with _ | k; · simp
      rw [iteratedDeriv_succ', hd_eq, h_ih.2 k (Nat.le_of_succ_le_succ hk) x]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [iteratedDeriv_succ']

/-- For $\alpha \ge 0$ and $f \in C^n \cap W^{n,1}$ ($n = \lfloor \alpha \rfloor_+ + 1$), the
whole-line Weyl fractional integral is $C^n(\mathbb{R})$. -/
theorem contDiff_weylRealIntegral {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (⌊α⌋₊ + 1) f)
    (hf_int : ∀ k ≤ ⌊α⌋₊ + 1, Integrable (iteratedDeriv k f) volume) :
    ContDiff ℝ (⌊α⌋₊ + 1) (fun y : ℝ ↦ (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f (y - t)) := by
  obtain ⟨hβ₀, hβ₁⟩ := beta_pos_and_le_one hα
  exact contDiff_const.mul (contDiff_and_iteratedDeriv_weylRealKernel hβ₀ hβ₁ (⌊α⌋₊ + 1)
    (by exact_mod_cast hf_cd) hf_int).1
/-- For $\alpha \ge 0$, $f \in C^n \cap W^{n,1}$ ($n = \lfloor \alpha \rfloor_+ + 1$), and
$k \le n$, `iteratedDeriv k` commutes with the whole-line Weyl fractional integral. -/
theorem iteratedDeriv_weylRealIntegral {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (⌊α⌋₊ + 1) f)
    (hf_int : ∀ j ≤ ⌊α⌋₊ + 1, Integrable (iteratedDeriv j f) volume) {k : ℕ}
    (hk : k ≤ ⌊α⌋₊ + 1) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f (y - t)) x =
      (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * iteratedDeriv k f (x - t) := by
  obtain ⟨hβ₀, hβ₁⟩ := beta_pos_and_le_one hα
  rw [iteratedDeriv_const_mul_field, (contDiff_and_iteratedDeriv_weylRealKernel hβ₀ hβ₁ (⌊α⌋₊ + 1)
    (by exact_mod_cast hf_cd) hf_int).2 k hk x]

private lemma leftRLDeriv_eq_leftCaputoDeriv_of_nonneg {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (⌊α⌋₊ + 1) f)
    (hf_int : ∀ k ≤ ⌊α⌋₊ + 1, Integrable (iteratedDeriv k f) volume) (x : ℝ) :
    leftRLDeriv α f x = leftCaputoDeriv α f x := by
  obtain ⟨hβ₀, hβ₁⟩ := beta_pos_and_le_one hα; rw [leftRLDeriv_def, leftCaputoDeriv_def,
    funext (setIntegral_Iio_rpow_eq_Ioi_sub (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) f),
    (contDiff_and_iteratedDeriv_weylRealKernel hβ₀ hβ₁ (⌊α⌋₊ + 1)
      (by exact_mod_cast hf_cd) hf_int).2 (⌊α⌋₊ + 1) le_rfl x, setIntegral_Iio_rpow_eq_Ioi_sub]
/-- Coincidence of `leftRLDeriv` and `leftCaputoDeriv` on $C^n \cap W^{n,1}$ for $\alpha > 0$. -/
theorem leftRLDeriv_eq_leftCaputoDeriv {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (⌊α⌋₊ + 1) f)
    (hf_int : ∀ k ≤ ⌊α⌋₊ + 1, Integrable (iteratedDeriv k f) volume) (x : ℝ) :
    leftRLDeriv α f x = leftCaputoDeriv α f x :=
  leftRLDeriv_eq_leftCaputoDeriv_of_nonneg hα.le hf_cd hf_int x
/-- Coincidence of `rightRLDeriv` and `rightCaputoDeriv` on $C^n \cap W^{n,1}$ for $\alpha > 0$. -/
theorem rightRLDeriv_eq_rightCaputoDeriv {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (⌊α⌋₊ + 1) f)
    (hf_int : ∀ k ≤ ⌊α⌋₊ + 1, Integrable (iteratedDeriv k f) volume) (x : ℝ) :
    rightRLDeriv α f x = rightCaputoDeriv α f x := by
  obtain ⟨hg_cd, hg_int⟩ := contDiff_and_integrable_comp_neg (n := ⌊α⌋₊ + 1)
    (by exact_mod_cast hf_cd) hf_int
  rw [rightRLDeriv_eq_leftRLDeriv_comp_neg, rightCaputoDeriv_eq_leftCaputoDeriv_comp_neg]
  exact leftRLDeriv_eq_leftCaputoDeriv hα (by exact_mod_cast hg_cd) hg_int (-x)

/-- Classical integer-order specialization of `leftCaputoDeriv`. -/
theorem leftCaputoDeriv_natCast (k : ℕ) {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (k + 1) f)
    (hf_int : ∀ j ≤ k + 1, Integrable (iteratedDeriv j f) volume) (x : ℝ) :
    leftCaputoDeriv (k : ℝ) f x = iteratedDeriv k f x := by
  have hk_cd : ContDiff ℝ 1 (iteratedDeriv k f) :=
    contDiff_iteratedDeriv_of_le (n := k + 1) (by omega) (by exact_mod_cast hf_cd)
  rw [leftCaputoDeriv_def, Nat.floor_natCast, show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by
    push_cast; ring, Real.Gamma_one, inv_one, one_mul, sub_self]
  simp only [Real.rpow_zero, one_mul]; simp_rw [iteratedDeriv_succ]
  exact integral_Iio_deriv_eq_self hk_cd (hf_int k (Nat.le_succ k))
    (by simpa [iteratedDeriv_succ] using hf_int (k + 1) le_rfl) x
/-- Classical integer-order specialization of `leftRLDeriv`. -/
theorem leftRLDeriv_natCast (k : ℕ) {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (k + 1) f)
    (hf_int : ∀ j ≤ k + 1, Integrable (iteratedDeriv j f) volume) (x : ℝ) :
    leftRLDeriv (k : ℝ) f x = iteratedDeriv k f x := by
  rw [leftRLDeriv_eq_leftCaputoDeriv_of_nonneg (Nat.cast_nonneg k)
    (by simpa [Nat.floor_natCast] using hf_cd) (by simpa [Nat.floor_natCast] using hf_int) x,
    leftCaputoDeriv_natCast k hf_cd hf_int x]
/-- Classical integer-order specialization of `rightRLDeriv`. -/
theorem rightRLDeriv_natCast (k : ℕ) {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (k + 1) f)
    (hf_int : ∀ j ≤ k + 1, Integrable (iteratedDeriv j f) volume) (x : ℝ) :
    rightRLDeriv (k : ℝ) f x = (-1 : ℝ) ^ k * iteratedDeriv k f x := by
  obtain ⟨hg_cd, hg_int⟩ := contDiff_and_integrable_comp_neg (n := k + 1)
    (by exact_mod_cast hf_cd) hf_int
  rw [rightRLDeriv_eq_leftRLDeriv_comp_neg, leftRLDeriv_natCast k (by exact_mod_cast hg_cd) hg_int,
    iteratedDeriv_comp_neg, smul_eq_mul, neg_neg]

private lemma convolution_indicator_eq {s : Set ℝ} (hs : MeasurableSet s) (k g : ℝ → ℝ) (x : ℝ) :
    (s.indicator k ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = ∫ t in s, k t * g (x - t) := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply', ← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ s <;> simp [ht])
/-- $L^1(\mathbb{R})$ integrability of `leftRLDeriv α f` on $C^n \cap W^{n,1}$ for $\alpha > 0$. -/
theorem integrable_leftRLDeriv {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (⌊α⌋₊ + 1) f)
    (hf_int : ∀ k ≤ ⌊α⌋₊ + 1, Integrable (iteratedDeriv k f) volume) :
    Integrable (leftRLDeriv α f) volume := by
  set n : ℕ := ⌊α⌋₊ + 1; set β : ℝ := (n : ℝ) - α
  obtain ⟨hβ₀, hβ₁⟩ : 0 < β ∧ β ≤ 1 := beta_pos_and_le_one hα.le
  rcases hβ₁.eq_or_lt with hβ_eq | hβ_lt
  · have hα_nat : α = (⌊α⌋₊ : ℝ) := by
      dsimp [β, n] at hβ_eq; rw [Nat.cast_add, Nat.cast_one] at hβ_eq; linarith
    have heq : leftRLDeriv α f = iteratedDeriv ⌊α⌋₊ f := funext fun x ↦ by
      conv_lhs => rw [hα_nat]; exact leftRLDeriv_natCast ⌊α⌋₊ hf_cd hf_int x
    exact heq ▸ hf_int ⌊α⌋₊ (Nat.le_succ ⌊α⌋₊)
  · have hfn_cont : Continuous (iteratedDeriv n f) :=
      (show ContDiff ℝ n f by exact_mod_cast hf_cd).continuous_iteratedDeriv n le_rfl
    have hfn_int : Integrable (iteratedDeriv n f) volume := hf_int n le_rfl
    let m : ℕ := ⌊α⌋₊; have hfm_int : Integrable (iteratedDeriv m f) volume := hf_int m m.le_succ
    have hfm_cd : ContDiff ℝ 1 (iteratedDeriv m f) :=
      contDiff_iteratedDeriv_of_le (n := n) (by omega) (by exact_mod_cast hf_cd)
    have hfm_deriv : deriv (iteratedDeriv m f) = iteratedDeriv n f := iteratedDeriv_succ.symm
    let K₁ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun t ↦ t ^ (β - 1))
    let K₂ : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun t ↦ t ^ (β - 2))
    have hK₁ : Integrable K₁ volume := (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
    have hK₂ : Integrable K₂ volume := (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_iff (s := β - 2) zero_lt_one).mpr (by linarith))
    have hconv₁ := hK₁.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hfn_int
    have hconv₂ := hK₂.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hfm_int
    refine (((hconv₁.add (hfm_int.comp_sub_right 1)).add (hconv₂.const_mul (β - 1))).const_mul
      (Real.Gamma β)⁻¹).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [leftRLDeriv_eq_leftCaputoDeriv hα hf_cd hf_int x,
      leftCaputoDeriv_def, setIntegral_Iio_rpow_eq_Ioi_sub]
    change (Real.Gamma β)⁻¹ * (_ + _ + _) =
      (Real.Gamma β)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * iteratedDeriv n f (x - t)
    congr 1; have hi_all := integrableOn_rpow_mul_sub_Ioi hβ₀ hβ_lt.le hfn_cont hfn_int x
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (s := Ioc (0 : ℝ) 1)
      (t := Ioi (1 : ℝ)) (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2) measurableSet_Ioi
      (hi_all.mono_set Ioc_subset_Ioi_self) (hi_all.mono_set (Ioi_subset_Ioi zero_le_one))]
    let u : ℝ → ℝ := fun t ↦ t ^ (β - 1); let u' : ℝ → ℝ := fun t ↦ (β - 1) * t ^ (β - 2)
    let v : ℝ → ℝ := fun t ↦ iteratedDeriv m f (x - t)
    let v' : ℝ → ℝ := fun t ↦ -iteratedDeriv n f (x - t)
    have hu_d : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt u (u' t) t := fun t (ht : 1 < t) ↦ by
      simpa [u, u', show β - 1 - 1 = β - 2 by ring] using
        Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl (zero_lt_one.trans ht).ne')
    have hv_d : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt v (v' t) t := fun t _ ↦
      (((hfm_cd.differentiable one_ne_zero (x - t)).hasDerivAt.scomp t
        ((hasDerivAt_const t x).sub (hasDerivAt_id t))).congr_deriv (by simp [v', hfm_deriv]))
    have huv'_int : IntegrableOn (u * v') (Ioi 1) volume :=
      (hi_all.mono_set (Ioi_subset_Ioi zero_le_one)).neg.congr_fun
        (fun t _ ↦ by simp [u, v']) measurableSet_Ioi
    have hu'v_int : IntegrableOn (u' * v) (Ioi 1) volume := by
      let B : ℝ := ∫ s : ℝ, |iteratedDeriv n f s|
      refine (((integrableOn_Ioi_rpow_iff (s := β - 2) zero_lt_one).mpr (by linarith)).const_mul
        (|β - 1| * B)).mono' (((measurable_id.pow_const (β - 2)).const_mul (β - 1)).mul
          (hfm_cd.continuous.comp
            (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      simp only [Pi.mul_apply, u', v, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)]
      have hvb := abs_iteratedDeriv_le_integral_abs_succ (Nat.lt_succ_self m)
        (by exact_mod_cast hf_cd) hf_int (x - t)
      calc |β - 1| * t ^ (β - 2) * |iteratedDeriv m f (x - t)|
          ≤ |β - 1| * t ^ (β - 2) * B := mul_le_mul_of_nonneg_left hvb
            (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _))
        _ = |β - 1| * B * t ^ (β - 2) := by ring
    have h_zero : Tendsto (u * v) (𝓝[>] 1) (𝓝 (iteratedDeriv m f (x - 1))) := by
      have hc : ContinuousAt (u * v) 1 :=
        (Real.continuousAt_rpow_const 1 (β - 1) (Or.inl one_ne_zero)).mul
          (hfm_cd.continuous.comp (continuous_const.sub continuous_id)).continuousAt
      simpa [u, v] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
      have hu0 : Tendsto u atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(β - 1))).congr fun t ↦ by simp [u]
      have hsub_bot : Tendsto (fun t : ℝ ↦ x - t) atTop atBot := tendsto_atBot.mpr fun b ↦ by
        filter_upwards [tendsto_atTop.mp tendsto_id (x - b)] with t ht; dsimp at ht; linarith
      have hv0 : Tendsto v atTop (𝓝 0) := (tendsto_zero_atBot_of_contDiff_one_integrable
        hfm_cd hfm_int (hfm_deriv ▸ hfn_int)).comp hsub_bot
      change Tendsto (fun t : ℝ ↦ u t * v t) atTop (𝓝 0); simpa using hu0.mul hv0
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu_d hv_d huv'_int hu'v_int h_zero h_infty
    have hneg_lhs : (∫ t in Ioi (1 : ℝ), u t * v' t) =
        -∫ t in Ioi (1 : ℝ), t ^ (β - 1) * iteratedDeriv n f (x - t) := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [u, v']
    have hrhs_pull : (∫ t in Ioi (1 : ℝ), u' t * v t) =
        (β - 1) * ∫ t in Ioi (1 : ℝ), t ^ (β - 2) * iteratedDeriv m f (x - t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [u', v]; ring
    rw [hneg_lhs, hrhs_pull] at hibp
    rw [show K₁ = _ from rfl, convolution_indicator_eq measurableSet_Ioc,
      show K₂ = _ from rfl, convolution_indicator_eq measurableSet_Ioi]; linarith
/-- Angular Fourier multiplier identity for `leftRLDeriv α f` across all $\omega \in \mathbb{R}$. -/
theorem angularFourier_leftRLDeriv {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (⌊α⌋₊ + 1) f)
    (hf_int : ∀ k ≤ ⌊α⌋₊ + 1, Integrable (iteratedDeriv k f) volume) (ω : ℝ) :
    angularFourier (fun x ↦ (leftRLDeriv α f x : ℂ)) ω =
      (I * (ω : ℂ)) ^ (α : ℂ) * angularFourier (fun x ↦ (f x : ℂ)) ω := by
  let F : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hF_int : Integrable F volume := ofRealCLM.integrable_comp (hf_int 0 (Nat.zero_le _))
  have hRL_eq : (fun x ↦ (leftRLDeriv α f x : ℂ)) = weylComplexDifferintegral (α : ℂ) F :=
    funext fun x ↦ ofReal_leftRLDeriv_eq_weylComplexDifferintegral hα.le f x
  have hRL_int : Integrable (weylComplexDifferintegral (α : ℂ) F) volume :=
    hRL_eq ▸ ofRealCLM.integrable_comp (integrable_leftRLDeriv hα hf_cd hf_int)
  have hcd_weyl : ContDiff ℝ (⌊((α : ℂ)).re⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊((α : ℂ)).re⌋₊ + 1 : ℕ) : ℂ)) F) := by
    rw [ofReal_re, show weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) F =
      ofRealCLM ∘ fun y : ℝ ↦ (Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f (y - t) from funext fun y ↦ by
      change _ = (((Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * f (y - t) : ℝ) : ℂ)
      rw [← setIntegral_Iio_rpow_eq_Ioi_sub, ofReal_integral_Iio_eq_weylComplexIntegral]]
    exact ofRealCLM.contDiff.comp (contDiff_weylRealIntegral hα.le hf_cd hf_int)
  rw [hRL_eq]; exact angularFourier_weyl_multiplier_of_integrable_of_re_nonneg
    (by simp [hα.le]) hF_int hcd_weyl hRL_int ω

private lemma summable_gtaDiffLeft_term {w : ℕ → ℝ} {f : ℝ → ℝ} (h r : ℝ) (hw : Summable w)
    (hf_cd : ContDiff ℝ 1 f) (hf : Integrable f volume) (hf' : Integrable (deriv f) volume)
    (x : ℝ) : Summable fun k : ℕ ↦ w k * f (x - ((k : ℝ) - r) * h) :=
  Summable.of_norm_bounded (hw.abs.mul_right (∫ t : ℝ, |deriv f t|)) fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_integral_abs_deriv hf_cd hf hf' _) (abs_nonneg _)
/-- $L^1(\mathbb{R})$ integrability of `gtaDiffLeft α h r w f` for summable weights $w$. -/
theorem integrable_gtaDiffLeft (α h r : ℝ) {w : ℕ → ℝ} {f : ℝ → ℝ} (hw : Summable w)
    (hf_cd : ContDiff ℝ 1 f) (hf_int : Integrable f volume)
    (hf'_int : Integrable (deriv f) volume) : Integrable (gtaDiffLeft α h r w f) volume := by
  let F : ℕ → ℝ → ℝ := fun k x ↦ w k * f (x - ((k : ℝ) - r) * h)
  have hF_int : ∀ k : ℕ, Integrable (F k) volume := fun k ↦
    (hf_int.comp_sub_right (((k : ℝ) - r) * h)).const_mul (w k)
  have hsum_meas : AEStronglyMeasurable (fun x : ℝ ↦ ∑' k : ℕ, F k x) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun N x ↦ ∑ k ∈ Finset.range N, F k x)
      (fun N ↦ (Finset.aestronglyMeasurable_sum (Finset.range N)
        fun k _ ↦ (hF_int k).aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ Finset.sum_apply x _ _)) (Eventually.of_forall fun x ↦
        (summable_gtaDiffLeft_term h r hw hf_cd hf_int hf'_int x).hasSum.tendsto_sum_nat)
  have hsum_fin : HasFiniteIntegral (fun x : ℝ ↦ ∑' k : ℕ, F k x) volume := by
    refine (lintegral_mono fun x : ℝ ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
    rw [lintegral_tsum fun k ↦ (hF_int k).aestronglyMeasurable.eNorm]
    have hterm : ∀ k : ℕ, (∫⁻ x : ℝ, ‖F k x‖ₑ) = ‖w k‖ₑ * ∫⁻ y : ℝ, ‖f y‖ₑ := fun k ↦ by
      simp only [F, eNorm_mul]; rw [lintegral_const_mul'' _
        (hf_int.comp_sub_right (((k : ℝ) - r) * h)).aestronglyMeasurable.eNorm,
        lintegral_sub_right_eq_self (fun y : ℝ ↦ ‖f y‖ₑ) (((k : ℝ) - r) * h)]
    simp_rw [hterm, ENNReal.tsum_mul_right, eNorm_eq_nnNorm]
    exact ENNReal.mul_lt_top
      (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hw.norm)).lt_top hf_int.2
  exact (show Integrable (fun x : ℝ ↦ ∑' k : ℕ, F k x) volume from
    ⟨hsum_meas, hsum_fin⟩).const_mul (h ^ (-α))

private lemma norm_cexp_neg_I_mul_mul (ω x : ℝ) : ‖exp (-(I * (ω : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [show -(I * (ω : ℂ) * (x : ℂ)) = ((-ω * x : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I (-ω * x)
/-- Angular Fourier multiplier identity for `gtaDiffLeft` across all $\omega \in \mathbb{R}$. -/
theorem angularFourier_gtaDiffLeft {α h r : ℝ} {w : ℕ → ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hw : Summable w) (hf_cd : ContDiff ℝ 1 f) (hf_int : Integrable f volume)
    (hf'_int : Integrable (deriv f) volume) (ω : ℝ) :
    angularFourier (fun x ↦ (gtaDiffLeft α h r w f x : ℂ)) ω = ((h : ℂ) ^ (-(α : ℂ))) *
      (∑' k : ℕ, (w k : ℂ) * exp (-I * (ω : ℂ) * (((k : ℝ) - r : ℝ) : ℂ) * (h : ℂ))) *
      angularFourier (fun x ↦ (f x : ℂ)) ω := by
  let G : ℕ → ℝ → ℂ := fun k x ↦ exp (-(I * (ω : ℂ) * (x : ℂ))) *
    ((w k : ℂ) * (f (x - ((k : ℝ) - r) * h) : ℂ))
  have hG_int : ∀ k : ℕ, Integrable (G k) volume := fun k ↦ by
    have hf_sh : Integrable (fun x : ℝ ↦ (w k : ℂ) * (f (x - ((k : ℝ) - r) * h) : ℂ)) volume :=
      (ofRealCLM.integrable_comp (hf_int.comp_sub_right (((k : ℝ) - r) * h))).const_mul (w k : ℂ)
    refine hf_sh.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf_sh.aestronglyMeasurable) ?_
    filter_upwards with x; rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]
  have hG_sum : Summable fun k : ℕ ↦ ∫ x : ℝ, ‖G k x‖ := by
    have hnorm_eq : (fun k : ℕ ↦ ∫ x : ℝ, ‖G k x‖) = fun k : ℕ ↦ |w k| * ∫ y : ℝ, ‖f y‖ := by
      ext k; rw [show (fun x : ℝ ↦ ‖G k x‖) = fun x : ℝ ↦ |w k| * ‖f (x - ((k : ℝ) - r) * h)‖
        from funext fun x ↦ by simp [G, norm_cexp_neg_I_mul_mul], integral_const_mul,
        integral_sub_right_eq_self (fun y : ℝ ↦ ‖f y‖) (((k : ℝ) - r) * h)]
    rw [hnorm_eq]; exact hw.abs.mul_right _
  have hpt_sum : ∀ x : ℝ, exp (-(I * (ω : ℂ) * (x : ℂ))) * (gtaDiffLeft α h r w f x : ℂ) =
      ((h : ℂ) ^ (-(α : ℂ))) * ∑' k : ℕ, G k x := fun x ↦ by
    have hs_cplx : Summable (fun k : ℕ ↦ (w k : ℂ) * (f (x - ((k : ℝ) - r) * h) : ℂ)) := by
      simpa using ofRealCLM.summable (summable_gtaDiffLeft_term h r hw hf_cd hf_int hf'_int x)
    rw [gtaDiffLeft_def, ofReal_mul, ofReal_cpow hh.le, ofReal_neg, ofReal_tsum, ← mul_assoc,
      mul_comm (exp _) ((h : ℂ) ^ (-(α : ℂ))), mul_assoc]
    congr 1; simp_rw [ofReal_mul]; rw [← hs_cplx.tsum_mul_left]
  rw [angularFourier_def, integral_congr_ae (Eventually.of_forall hpt_sum), integral_const_mul,
    ← integral_tsum_of_summable_integral_norm hG_int hG_sum]
  have hk_int : ∀ k : ℕ, ∫ x : ℝ, G k x =
      ((w k : ℂ) * exp (-I * (ω : ℂ) * (((k : ℝ) - r : ℝ) : ℂ) * (h : ℂ))) *
        angularFourier (fun y ↦ (f y : ℂ)) ω := fun k ↦ by
    rw [← integral_add_right_eq_self (G k) (((k : ℝ) - r) * h), angularFourier_def,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only [G]
    rw [add_sub_cancel_right, show -(I * (ω : ℂ) * ((y + ((k : ℝ) - r) * h : ℝ) : ℂ)) =
      (-I * (ω : ℂ) * (((k : ℝ) - r : ℝ) : ℂ) * (h : ℂ)) + (-(I * (ω : ℂ) * (y : ℂ))) by
      push_cast; ring, exp_add]; ring
  simp_rw [hk_int, tsum_mul_right, mul_assoc]

/-! ### Canonical Cutoff-Exponential Test Function -/

/-- Canonical smooth integrable cutoff-exponential $\psi(y) = \mathrm{e}^y \,\chi(2 - y)$. -/
noncomputable def cutoffExp (y : ℝ) : ℝ := Real.exp y * Real.smoothTransition (2 - y)
lemma cutoffExp_def (y : ℝ) : cutoffExp y = Real.exp y * Real.smoothTransition (2 - y) := by rfl
/-- `cutoffExp` is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_cutoffExp : ContDiff ℝ (⊤ : ℕ∞) cutoffExp :=
  Real.contDiff_exp.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
/-- On $(-\infty, 1]$, `cutoffExp` agrees identically with `Real.exp`. -/
theorem cutoffExp_of_le_one {y : ℝ} (hy : y ≤ 1) : cutoffExp y = Real.exp y := by
  rw [cutoffExp_def, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
/-- On $[2, \infty)$, `cutoffExp` vanishes identically. -/
theorem cutoffExp_of_two_le {y : ℝ} (hy : 2 ≤ y) : cutoffExp y = 0 := by
  rw [cutoffExp_def, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
private lemma iteratedDeriv_exp_eq (k : ℕ) : iteratedDeriv k Real.exp = Real.exp := by
  induction k with | zero => ext x; simp | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
/-- Every iterated derivative `iteratedDeriv k cutoffExp` belongs to $L^1(\mathbb{R})$. -/
theorem integrable_iteratedDeriv_cutoffExp (k : ℕ) :
    Integrable (iteratedDeriv k cutoffExp) volume := by
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ (Ioc 0 3 ∪ Ioi 3) by
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 3), Iic_union_Ioi]]
  refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
  · refine (integrableOn_exp_Iic 0).congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    have hev : cutoffExp =ᶠ[𝓝 x] Real.exp := by
      filter_upwards [Iio_mem_nhds (by linarith [mem_Iic.mp hx] : x < 1)] with y hy
      exact cutoffExp_of_le_one hy.le
    rw [hev.iteratedDeriv_eq, iteratedDeriv_exp_eq]
  · exact (contDiff_cutoffExp.continuous_iteratedDeriv k
      (by simp : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuousOn
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine (integrableOn_zero (s := Ioi (3 : ℝ))).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hev : cutoffExp =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds (by linarith [mem_Ioi.mp hx] : 2 < x)] with y hy
      exact cutoffExp_of_two_le hy.le
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]; simp
/-- At $x = 0$, `leftRLDeriv α cutoffExp 0 = 1` for every $\alpha > 0$. -/
theorem leftRLDeriv_cutoffExp_zero {α : ℝ} (hα : 0 < α) : leftRLDeriv α cutoffExp 0 = 1 := by
  have hev : (fun y : ℝ ↦ ∫ η in Iio y, (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * cutoffExp η)
      =ᶠ[𝓝 0] fun y : ℝ ↦ ∫ η in Iio y, (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * Real.exp η := by
    filter_upwards [Iio_mem_nhds zero_lt_one] with y hy
    exact setIntegral_congr_fun measurableSet_Iio fun η hη ↦ by
      rw [cutoffExp_of_le_one (hη.trans hy).le]
  rw [leftRLDeriv_def, hev.iteratedDeriv_eq, ← leftRLDeriv_def]; apply ofReal_injective
  rw [ofReal_leftRLDeriv_eq_weylComplexDifferintegral hα.le,
    show (fun y : ℝ ↦ (Real.exp y : ℂ)) = fun y : ℝ ↦ exp (1 * (y : ℂ)) from
      funext fun y ↦ by rw [ofReal_exp, one_mul],
    weylComplexDifferintegral_cexp_mul (α : ℂ) (by simp : 0 < (1 : ℂ).re) 0]; simp
/-- At $x = 0$, when $h > 0$, $|r| h < 1$, and $\sum_{k=0}^\infty |w_k| \mathrm{e}^{-kh} < \infty$,
`gtaDiffLeft α h r w cutoffExp 0` evaluates directly to `gtgNormalizedSymbol α r w h`. -/
theorem gtaDiffLeft_cutoffExp_zero {α h r : ℝ} {w : ℕ → ℝ} (hh : 0 < h) (hrh : |r| * h < 1)
    (hw : Summable fun k : ℕ ↦ |w k| * (Real.exp (-h)) ^ k) :
    gtaDiffLeft α h r w cutoffExp 0 = gtgNormalizedSymbol α r w h := by
  have hw' : Summable fun k : ℕ ↦ w k * (Real.exp (-h)) ^ k := Summable.of_norm <| hw.congr
    fun k ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) k)]
  have hterm : (fun k : ℕ ↦ w k * cutoffExp (0 - ((k : ℝ) - r) * h)) =
      fun k : ℕ ↦ (w k * (Real.exp (-h)) ^ k) * Real.exp (r * h) := funext fun k ↦ by
    have hy : 0 - ((k : ℝ) - r) * h ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (le_abs_self r) hh.le
      have := mul_nonneg (Nat.cast_nonneg k) hh.le; linarith
    rw [cutoffExp_of_le_one hy, show 0 - ((k : ℝ) - r) * h = k * (-h) + r * h by ring,
      Real.exp_add, Real.exp_nat_mul]; ring
  rw [gtaDiffLeft_def, hterm, (hw'.hasSum.mul_right (Real.exp (r * h))).tsum_eq,
    gtgNormalizedSymbol_def, gtgSeries_def, mul_assoc]

end Papers.arxiv_2105_12997
