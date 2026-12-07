module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A novel second-order
   nonstandard finite difference method for solving one-dimensional autonomous dynamical
   systems", arXiv:2105.15196, https://arxiv.org/abs/2105.15196, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106654. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15196.ExpDenominator

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logistic Differential Equation Models for Second-Order NSFD Schemes

Formalization of Subsection 4.1 ("The logistic differential equation") of
Manh Tuan Hoang, *A novel second-order nonstandard finite difference method for solving
one-dimensional autonomous dynamical systems*
(`TuanHM_ver2.tex`, `arXiv:2105.15196v3`).

## Main declarations

* **Logistic differential equation (`y' = 2y - y^2`)**:
  `Papers.«arxiv-2105.15196».logisticEqRHS`,
  `Papers.«arxiv-2105.15196».logisticEqExactSol`,
  `Papers.«arxiv-2105.15196».logisticEqFlow`,
  `Papers.«arxiv-2105.15196».isGlobalForwardODESol_logisticEqFlow`,
  `Papers.«arxiv-2105.15196».logisticEqExactSol_eq_flow`,
  `Papers.«arxiv-2105.15196».isGlobalForwardODESol_logisticEqExactSol`,
  `Papers.«arxiv-2105.15196».logisticEqRHS_equilibria_Ici`,
  `Papers.«arxiv-2105.15196».logisticEqRHS_unstable_zero`,
  `Papers.«arxiv-2105.15196».logisticEqRHS_las_two`.
* **Table 1 second-order NSFD schemes (`sNSFD1`, `sNSFD2`, `sNSFD3`) and exactness**:
  `Papers.«arxiv-2105.15196».sNSFD1Step`,
  `Papers.«arxiv-2105.15196».sNSFD2Step`,
  `Papers.«arxiv-2105.15196».sNSFD3Step`,
  `Papers.«arxiv-2105.15196».expDenominator_sNSFD1`,
  `Papers.«arxiv-2105.15196».expDenominator_sNSFD2`,
  `Papers.«arxiv-2105.15196».expDenominator_sNSFD3`,
  `Papers.«arxiv-2105.15196».sNSFD1Step_pos_elementaryStable_secondOrder`,
  `Papers.«arxiv-2105.15196».sNSFD2Step_pos_elementaryStable_secondOrder`,
  `Papers.«arxiv-2105.15196».sNSFD3Step_pos_elementaryStable_secondOrder`,
  `Papers.«arxiv-2105.15196».sNSFD3Step_iterate_eq_logisticEqFlow`,
  `Papers.«arxiv-2105.15196».sNSFD3Step_iterate_eq_logisticEqExactSol`.
* **Logistic printed-denominator and Wood–Kojouharov comparisons**:
  `Papers.«arxiv-2105.15196».sNSFD1PrintedDenom`,
  `Papers.«arxiv-2105.15196».sNSFD2PrintedDenom`,
  `Papers.«arxiv-2105.15196».sNSFD3PrintedDenom`,
  `Papers.«arxiv-2105.15196».sNSFD1PrintedDenom_neg`,
  `Papers.«arxiv-2105.15196».not_isPositivityPreserving_sNSFD1Printed`,
  `Papers.«arxiv-2105.15196».not_isElementaryStableOn_sNSFD1Printed`,
  `Papers.«arxiv-2105.15196».sNSFD2Printed_pos_elementaryStable_orderOne`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_sNSFD2Printed`,
  `Papers.«arxiv-2105.15196».sNSFD3Printed_pos_elementaryStable_orderOne`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_sNSFD3Printed`,
  `Papers.«arxiv-2105.15196».sNSFD3Printed_not_exact`,
  `Papers.«arxiv-2105.15196».woodKojouharovStep`,
  `Papers.«arxiv-2105.15196».isPositivityPreserving_woodKojouharovStep`,
  `Papers.«arxiv-2105.15196».isElementaryStableOn_woodKojouharovStep`,
  `Papers.«arxiv-2105.15196».isOrderAccurateOn_one_woodKojouharovStep`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_woodKojouharovStep`.

## Source correspondence

* `TuanHM_ver2.tex`, Section 4 (`\label{sec4}`),
  Subsection 4.1 (`\label{subsec4.1}`, lines 476–571):
  - Logistic differential equation `\eqref{eq:18}` (`y' = 2y - y^2`) and exact solution at
    `y(0) = 1/2`: `Papers.«arxiv-2105.15196».logisticEqRHS`,
    `Papers.«arxiv-2105.15196».logisticEqExactSol`,
    `Papers.«arxiv-2105.15196».logisticEqFlow`,
    `Papers.«arxiv-2105.15196».logisticEqRHS_equilibria_Ici`,
    `Papers.«arxiv-2105.15196».logisticEqRHS_unstable_zero`,
    `Papers.«arxiv-2105.15196».logisticEqRHS_las_two`.
  - Table 1 (`\label{Table1new}`, lines 494–504) and exactness of `sNSFD3` (line 539):
    `Papers.«arxiv-2105.15196».sNSFD1Step`, `Papers.«arxiv-2105.15196».sNSFD2Step`,
    `Papers.«arxiv-2105.15196».sNSFD3Step`,
    `Papers.«arxiv-2105.15196».expDenominator_sNSFD1`,
    `Papers.«arxiv-2105.15196».expDenominator_sNSFD2`,
    `Papers.«arxiv-2105.15196».expDenominator_sNSFD3`,
    `Papers.«arxiv-2105.15196».sNSFD3Step_iterate_eq_logisticEqFlow`,
    `Papers.«arxiv-2105.15196».sNSFD1PrintedDenom`,
    `Papers.«arxiv-2105.15196».sNSFD2PrintedDenom`,
    `Papers.«arxiv-2105.15196».sNSFD3PrintedDenom`.
  - Wood & Kojouharov's PESNSFD scheme `\eqref{eq:19}` (lines 515–525):
    `Papers.«arxiv-2105.15196».woodKojouharovStep`,
    `Papers.«arxiv-2105.15196».isPositivityPreserving_woodKojouharovStep`,
    `Papers.«arxiv-2105.15196».isElementaryStableOn_woodKojouharovStep`,
    `Papers.«arxiv-2105.15196».isOrderAccurateOn_one_woodKojouharovStep`,
    `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_woodKojouharovStep`.

## Source discrepancies

* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, Table `\ref{Table1new}`, lines 497–502, and line 539),
  the three denominator formulas omit the minus sign in `-h\lambda(y)` inside
  `(1 - \exp(-h\lambda(y)))/\lambda(y)` from Proposition `\ref{Proposition1}` (`\eqref{eq:17}`):
  - For `sNSFD1`, `\lambda(y) = -(2 + y/2)` gives
    `expDenominator = (\exp((2 + y/2)h) - 1) / (2 + y/2)`, whereas the printed formula
    `(1 - \exp((2 + y/2)h)) / (2 + y/2)` is strictly negative for `h > 0, y \ge 0` and fails
    positivity preservation (`not_isPositivityPreserving_sNSFD1Printed`) and elementary stability
    (`not_isElementaryStableOn_sNSFD1Printed`).
  - For `sNSFD2` and `sNSFD3`, `\lambda(y) = -(2 + 3y)` and `\lambda(y) = -2`, so Proposition
    `\ref{Proposition1}` gives `(\exp((2 + 3y)h) - 1)/(2 + 3y)` and `(\exp(2h) - 1)/2`,
    respectively. The printed denominators `(1 - \exp(-(2 + 3y)h))/(2 + 3y)` and
    `(1 - \exp(-2h))/2` yield positivity-preserving, elementary stable, first-order schemes whose
    second `h`-derivative at `h = 0` has the opposite sign, so neither is second-order accurate
    (`not_isOrderAccurateOn_two_sNSFD2Printed`, `not_isOrderAccurateOn_two_sNSFD3Printed`), and
    the printed `sNSFD3` scheme is not exact (`sNSFD3Printed_not_exact`).
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open Filter Function Set Topology
open scoped ContDiff

/-! ### Part 1: Logistic Equation (`\eqref{eq:18}`) -/

/-- Right-hand side `f(y) = 2 * y - y ^ 2` of the logistic differential equation
`y' = 2 * y - y ^ 2`. -/
def logisticEqRHS (y : ℝ) : ℝ := 2 * y - y ^ 2

theorem logisticEqRHS_def (y : ℝ) : logisticEqRHS y = 2 * y - y ^ 2 := rfl
@[simp, grind =] theorem logisticEqRHS_apply (y : ℝ) : logisticEqRHS y = 2 * y - y ^ 2 := rfl

/-- Exact solution `y(t) = 1 / (1 / 2 + 3 / 2 * exp (-2 * t))` of the logistic IVP
`y' = 2 * y - y ^ 2`, `y(0) = 1 / 2`. -/
noncomputable def logisticEqExactSol (t : ℝ) : ℝ :=
  1 / ((1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.exp (-2 * t))

theorem logisticEqExactSol_def (t : ℝ) :
    logisticEqExactSol t = 1 / ((1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.exp (-2 * t)) := rfl
@[simp, grind =] theorem logisticEqExactSol_apply (t : ℝ) :
    logisticEqExactSol t = 1 / ((1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.exp (-2 * t)) := rfl

/-- Closed-form forward flow map `if y₀ = 0 then 0 else 2 * y₀ / (y₀ + (2 - y₀) * exp (-2 * t))`
for `y' = 2 * y - y ^ 2` on `[0, ∞)`. -/
noncomputable def logisticEqFlow (y₀ t : ℝ) : ℝ :=
  if y₀ = 0 then 0 else 2 * y₀ / (y₀ + (2 - y₀) * Real.exp (-2 * t))

theorem logisticEqFlow_def (y₀ t : ℝ) :
    logisticEqFlow y₀ t =
      if y₀ = 0 then 0 else 2 * y₀ / (y₀ + (2 - y₀) * Real.exp (-2 * t)) := rfl
@[simp, grind =] theorem logisticEqFlow_apply (y₀ t : ℝ) :
    logisticEqFlow y₀ t =
      if y₀ = 0 then 0 else 2 * y₀ / (y₀ + (2 - y₀) * Real.exp (-2 * t)) := rfl

private lemma logisticEqFlow_denom_pos {y₀ t : ℝ} (hy₀ : 0 < y₀) (ht : 0 ≤ t) :
    0 < y₀ + (2 - y₀) * Real.exp (-2 * t) := by
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [show y₀ + (2 - y₀) * Real.exp (-2 * t) =
    y₀ * (1 - Real.exp (-2 * t)) + 2 * Real.exp (-2 * t) by ring]
  nlinarith

private lemma hasDerivAt_logisticEqRHS (y : ℝ) :
    HasDerivAt logisticEqRHS (2 - 2 * y) y := by
  have h : HasDerivAt (fun x : ℝ ↦ 2 * x - x ^ 2) (2 * 1 - (2 : ℕ) * y ^ (2 - 1)) y :=
    ((hasDerivAt_id' y).const_mul 2).sub (hasDerivAt_pow 2 y)
  have h1 : (2 * 1 - (2 : ℕ) * y ^ (2 - 1) : ℝ) = 2 - 2 * y := by norm_num
  rw [h1] at h
  exact h

private lemma derivWithin_logisticEqRHS {y : ℝ} (hy : y ∈ Ici 0) :
    derivWithin logisticEqRHS (Ici 0) y = 2 - 2 * y :=
  (hasDerivAt_logisticEqRHS y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 y hy)

private lemma contDiff_logisticEqRHS : ContDiff ℝ ⊤ logisticEqRHS :=
  (contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2)

/-- For every `y₀ ≥ 0`, `t ↦ logisticEqFlow y₀ t` is a global forward ODE solution of
`y' = 2 * y - y ^ 2` in `[0, ∞)` with `logisticEqFlow y₀ 0 = y₀`. -/
theorem isGlobalForwardODESol_logisticEqFlow {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    ODE.IsGlobalForwardODESol logisticEqRHS (Ici 0) y₀ (logisticEqFlow y₀) := by
  rcases hy₀.eq_or_lt with rfl | hy₀_pos
  · refine ⟨by simp, fun _ _ ↦ by simp [logisticEqFlow_apply], fun t _ ↦ ?_⟩
    have h0 : logisticEqFlow 0 = fun _ ↦ (0 : ℝ) := funext fun s ↦ by simp
    rw [h0]
    simpa [logisticEqRHS_apply] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · refine ⟨by simp [logisticEqFlow_apply, hy₀_pos.ne'], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [logisticEqFlow_apply, ite_eq_right hy₀_pos.ne', mem_Ici]
      exact div_nonneg (by positivity) (logisticEqFlow_denom_pos hy₀_pos ht).le
    · have hflow_eq : logisticEqFlow y₀ =
          fun s ↦ 2 * y₀ / (y₀ + (2 - y₀) * Real.exp (-2 * s)) := funext fun s ↦ by
        simp [logisticEqFlow_apply, hy₀_pos.ne']
      rw [hflow_eq]
      set E : ℝ := Real.exp (-2 * t)
      set D : ℝ := y₀ + (2 - y₀) * E
      have hD_pos : 0 < D := logisticEqFlow_denom_pos hy₀_pos ht
      have hE_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * E) t := by
        simpa [E, mul_comm] using ((hasDerivAt_id' t).const_mul (-2)).exp
      have hD_d : HasDerivAt (fun s : ℝ ↦ y₀ + (2 - y₀) * Real.exp (-2 * s))
          ((2 - y₀) * (-2 * E)) t := (hE_d.const_mul (2 - y₀)).const_add y₀
      have hdiv := ((hasDerivAt_const t (2 * y₀)).div hD_d hD_pos.ne').congr_deriv (by
        change (0 * D - 2 * y₀ * ((2 - y₀) * (-2 * E))) / D ^ 2 =
          logisticEqRHS (2 * y₀ / D)
        simp only [logisticEqRHS_apply]
        field_simp [hD_pos.ne']; dsimp [D]; ring)
      exact hdiv.hasDerivWithinAt

/-- `logisticEqExactSol` agrees with `logisticEqFlow (1 / 2)` for all `t : ℝ`. -/
theorem logisticEqExactSol_eq_flow (t : ℝ) :
    logisticEqExactSol t = logisticEqFlow (1 / 2) t := by
  simp only [logisticEqExactSol_apply, logisticEqFlow_apply, one_div, inv_eq_zero,
    OfNat.ofNat_ne_zero, ↓reduceIte]
  ring

/-- `logisticEqExactSol` is a global forward ODE solution of `y' = 2 * y - y ^ 2` in `[0, ∞)`
starting at `logisticEqExactSol 0 = 1 / 2`. -/
theorem isGlobalForwardODESol_logisticEqExactSol :
    logisticEqExactSol 0 = 1 / 2 ∧
      ODE.IsGlobalForwardODESol logisticEqRHS (Ici 0) (1 / 2) logisticEqExactSol := by
  have heq : logisticEqExactSol = logisticEqFlow (1 / 2) := funext logisticEqExactSol_eq_flow
  rw [heq]
  exact ⟨by simp [logisticEqFlow_apply],
    isGlobalForwardODESol_logisticEqFlow (by norm_num)⟩

/-- The equilibrium set of `y' = 2 * y - y ^ 2` on `[0, ∞)` is `{0, 2}`. -/
theorem logisticEqRHS_equilibria_Ici :
    {y ∈ Ici (0 : ℝ) | logisticEqRHS y = 0} = {0, 2} := by
  ext y
  simp only [mem_Ici, logisticEqRHS_apply, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, hy⟩
    have hfac : y * (2 - y) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

private lemma logisticEqRHS_hyperbolic :
    ∀ yStar ∈ Ici (0 : ℝ), logisticEqRHS yStar = 0 →
      derivWithin logisticEqRHS (Ici 0) yStar ≠ 0 := by
  intro yStar hyStar heq
  have hmem : yStar ∈ ({0, 2} : Set ℝ) := by
    rw [← logisticEqRHS_equilibria_Ici]; exact ⟨hyStar, heq⟩
  rw [derivWithin_logisticEqRHS hyStar]
  rcases hmem with rfl | rfl <;> norm_num

/-- `0` is Lyapunov unstable relative to `[0, ∞)` for `y' = 2 * y - y ^ 2`. -/
theorem logisticEqRHS_unstable_zero :
    IsLyapunovUnstableOn logisticEqRHS (Ici 0) 0 :=
  isLyapunovUnstableOn_Ici_of_derivWithin_pos (contDiff_logisticEqRHS.contDiffOn.of_le le_top)
    (by simp) (le_rfl) (by simp)
    (by rw [derivWithin_logisticEqRHS le_rfl]; norm_num)

/-- `2` is locally asymptotically stable relative to `[0, ∞)` for `y' = 2 * y - y ^ 2`. -/
theorem logisticEqRHS_las_two :
    IsLocallyAsymptoticallyStableOn logisticEqRHS (Ici 0) 2 :=
  isLocallyAsymptoticallyStableOn_Ici_of_derivWithin_neg
    (contDiff_logisticEqRHS.contDiffOn.of_le le_top) (by simp) (by norm_num) (by norm_num)
    (by rw [derivWithin_logisticEqRHS (by norm_num)]; norm_num)

/-! ### Part 2: Table 1 NSFD Schemes (`sNSFD1`, `sNSFD2`, `sNSFD3`) -/

/-- Second-order NSFD step map `sNSFD1` for `logisticEqRHS`, using `fPos y = 2 * y`,
`fNeg y = -y`, weights `α = -1 / 4`, `β = 5 / 4`, and denominator
`expDenominator logisticEqRHS (fun y ↦ -y) (5 / 4)`. -/
noncomputable def sNSFD1Step (h y : ℝ) : ℝ :=
  nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y)
    (expDenominator logisticEqRHS (fun y ↦ -y) (5 / 4)) (-1 / 4) (5 / 4) h y

theorem sNSFD1Step_def (h y : ℝ) :
    sNSFD1Step h y = nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y)
      (expDenominator logisticEqRHS (fun y ↦ -y) (5 / 4)) (-1 / 4) (5 / 4) h y := rfl
@[simp, grind =] theorem sNSFD1Step_apply (h y : ℝ) :
    sNSFD1Step h y = nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y)
      (expDenominator logisticEqRHS (fun y ↦ -y) (5 / 4)) (-1 / 4) (5 / 4) h y := rfl

/-- Second-order NSFD step map `sNSFD2` for `logisticEqRHS`, using `fPos y = 2 * y + y ^ 2`,
`fNeg y = -2 * y`, weights `α = -1 / 4`, `β = 5 / 4`, and denominator
`expDenominator logisticEqRHS (fun y ↦ -2 * y) (5 / 4)`. -/
noncomputable def sNSFD2Step (h y : ℝ) : ℝ :=
  nsfdStep (fun y ↦ 2 * y + y ^ 2) (fun y ↦ -2 * y)
    (expDenominator logisticEqRHS (fun y ↦ -2 * y) (5 / 4)) (-1 / 4) (5 / 4) h y

theorem sNSFD2Step_def (h y : ℝ) :
    sNSFD2Step h y = nsfdStep (fun y ↦ 2 * y + y ^ 2) (fun y ↦ -2 * y)
      (expDenominator logisticEqRHS (fun y ↦ -2 * y) (5 / 4)) (-1 / 4) (5 / 4) h y := rfl
@[simp, grind =] theorem sNSFD2Step_apply (h y : ℝ) :
    sNSFD2Step h y = nsfdStep (fun y ↦ 2 * y + y ^ 2) (fun y ↦ -2 * y)
      (expDenominator logisticEqRHS (fun y ↦ -2 * y) (5 / 4)) (-1 / 4) (5 / 4) h y := rfl

/-- Second-order NSFD step map `sNSFD3` for `logisticEqRHS`, using `fPos y = 2 * y`,
`fNeg y = -y`, weights `α = 0`, `β = 1`, and denominator
`expDenominator logisticEqRHS (fun y ↦ -y) 1`. -/
noncomputable def sNSFD3Step (h y : ℝ) : ℝ :=
  nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y)
    (expDenominator logisticEqRHS (fun y ↦ -y) 1) 0 1 h y

theorem sNSFD3Step_def (h y : ℝ) :
    sNSFD3Step h y = nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y)
      (expDenominator logisticEqRHS (fun y ↦ -y) 1) 0 1 h y := rfl
@[simp, grind =] theorem sNSFD3Step_apply (h y : ℝ) :
    sNSFD3Step h y = nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y)
      (expDenominator logisticEqRHS (fun y ↦ -y) 1) 0 1 h y := rfl

/-- Closed-form denominator of `sNSFD1` on `y ≥ 0`:
`(exp ((2 + y / 2) * h) - 1) / (2 + y / 2)`. -/
theorem expDenominator_sNSFD1 (h : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expDenominator logisticEqRHS (fun y ↦ -y) (5 / 4) h y =
      (Real.exp ((2 + y / 2) * h) - 1) / (2 + y / 2) := by
  have hrate : expDenominatorRate logisticEqRHS (fun y ↦ -y) (5 / 4) y = -(2 + y / 2) := by
    rw [expDenominatorRate_apply, derivWithin_logisticEqRHS hy]; ring
  have hne : -(2 + y / 2) ≠ 0 := by linarith
  rw [expDenominator_apply, hrate, ite_eq_right hne]
  rw [show -h * -(2 + y / 2) = (2 + y / 2) * h by ring]
  field_simp [hne]; ring

/-- Closed-form denominator of `sNSFD2` on `y ≥ 0`:
`(exp ((2 + 3 * y) * h) - 1) / (2 + 3 * y)`. -/
theorem expDenominator_sNSFD2 (h : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expDenominator logisticEqRHS (fun y ↦ -2 * y) (5 / 4) h y =
      (Real.exp ((2 + 3 * y) * h) - 1) / (2 + 3 * y) := by
  have hrate : expDenominatorRate logisticEqRHS (fun y ↦ -2 * y) (5 / 4) y = -(2 + 3 * y) := by
    rw [expDenominatorRate_apply, derivWithin_logisticEqRHS hy]; ring
  have hne : -(2 + 3 * y) ≠ 0 := by linarith
  rw [expDenominator_apply, hrate, ite_eq_right hne]
  rw [show -h * -(2 + 3 * y) = (2 + 3 * y) * h by ring]
  field_simp [hne]; ring

/-- Closed-form denominator of `sNSFD3` on `y ≥ 0`:
`expDenominator logisticEqRHS (fun y ↦ -y) 1 h y = (exp (2 * h) - 1) / 2` (independent of `y`). -/
theorem expDenominator_sNSFD3 (h : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expDenominator logisticEqRHS (fun y ↦ -y) 1 h y = (Real.exp (2 * h) - 1) / 2 := by
  have hrate : expDenominatorRate logisticEqRHS (fun y ↦ -y) 1 y = -2 := by
    rw [expDenominatorRate_apply, derivWithin_logisticEqRHS hy]; ring
  have hne : (-2 : ℝ) ≠ 0 := by norm_num
  rw [expDenominator_apply, hrate, ite_eq_right hne]
  rw [show -h * -2 = 2 * h by ring]
  field_simp [hne]; ring

private lemma isPosMulNegDecomp_logistic_sNSFD1 :
    IsPosMulNegDecomp logisticEqRHS (fun y ↦ 2 * y) (fun y ↦ -y) :=
  ⟨contDiffOn_const.mul contDiffOn_id, contDiffOn_id.neg,
    fun y (hy : 0 ≤ y) ↦ by positivity,
    fun y (hy : 0 ≤ y) ↦ by linarith,
    fun y _ ↦ by simp only [logisticEqRHS_apply]; ring⟩

private lemma isPosMulNegDecomp_logistic_sNSFD2 :
    IsPosMulNegDecomp logisticEqRHS (fun y ↦ 2 * y + y ^ 2) (fun y ↦ -2 * y) :=
  ⟨(contDiffOn_const.mul contDiffOn_id).add (contDiffOn_id.pow 2),
    contDiffOn_const.mul contDiffOn_id,
    fun y (hy : 0 ≤ y) ↦ by positivity,
    fun y (hy : 0 ≤ y) ↦ by linarith,
    fun y _ ↦ by simp only [logisticEqRHS_apply]; ring⟩

/-- `sNSFD1Step` is positivity-preserving, elementary stable relative to `[0, ∞)`, and accurate
of order `2` for `y' = 2 * y - y ^ 2`. -/
theorem sNSFD1Step_pos_elementaryStable_secondOrder :
    IsPositivityPreserving sNSFD1Step ∧
      IsElementaryStableOn logisticEqRHS sNSFD1Step (Ici 0) ∧
      IsOrderAccurateOn 2 logisticEqRHS sNSFD1Step (Ici 0) :=
  nsfdStep_expDenominator_pos_elementaryStable_secondOrder
    (contDiff_logisticEqRHS.contDiffOn.of_le le_top) isPosMulNegDecomp_logistic_sNSFD1
    logisticEqRHS_hyperbolic (by norm_num) (by norm_num) (by norm_num)

/-- `sNSFD2Step` is positivity-preserving, elementary stable relative to `[0, ∞)`, and accurate
of order `2` for `y' = 2 * y - y ^ 2`. -/
theorem sNSFD2Step_pos_elementaryStable_secondOrder :
    IsPositivityPreserving sNSFD2Step ∧
      IsElementaryStableOn logisticEqRHS sNSFD2Step (Ici 0) ∧
      IsOrderAccurateOn 2 logisticEqRHS sNSFD2Step (Ici 0) :=
  nsfdStep_expDenominator_pos_elementaryStable_secondOrder
    (contDiff_logisticEqRHS.contDiffOn.of_le le_top) isPosMulNegDecomp_logistic_sNSFD2
    logisticEqRHS_hyperbolic (by norm_num) (by norm_num) (by norm_num)

/-- `sNSFD3Step` is positivity-preserving, elementary stable relative to `[0, ∞)`, and accurate
of order `2` for `y' = 2 * y - y ^ 2`. -/
theorem sNSFD3Step_pos_elementaryStable_secondOrder :
    IsPositivityPreserving sNSFD3Step ∧
      IsElementaryStableOn logisticEqRHS sNSFD3Step (Ici 0) ∧
      IsOrderAccurateOn 2 logisticEqRHS sNSFD3Step (Ici 0) :=
  nsfdStep_expDenominator_pos_elementaryStable_secondOrder
    (contDiff_logisticEqRHS.contDiffOn.of_le le_top) isPosMulNegDecomp_logistic_sNSFD1
    logisticEqRHS_hyperbolic (by norm_num) le_rfl zero_le_one

private lemma sNSFD3Step_eq_flow_step {h : ℝ} (hh : 0 ≤ h) {y : ℝ} (hy : 0 ≤ y) :
    sNSFD3Step h y = logisticEqFlow y h := by
  have hden_pos : 0 < 1 + ((Real.exp (2 * h) - 1) / 2) * y := by
    have hexp : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)
    nlinarith
  have hφ := expDenominator_sNSFD3 h hy
  rw [sNSFD3Step_apply, nsfdStep_apply, hφ]
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [logisticEqFlow_apply]
  · simp only [logisticEqFlow_apply, ite_eq_right hy_pos.ne']
    have hD_pos : 0 < y + (2 - y) * Real.exp (-2 * h) := logisticEqFlow_denom_pos hy_pos hh
    have hexp_mul : Real.exp (2 * h) * Real.exp (-2 * h) = 1 := by
      rw [← Real.exp_add, show 2 * h + -2 * h = 0 by ring, Real.exp_zero]
    have hden2 : 0 < 2 + (Real.exp (2 * h) - 1) * y := by linarith
    rw [show (y + (Real.exp (2 * h) - 1) / 2 * (2 * y) +
      (Real.exp (2 * h) - 1) / 2 * 0 * y * -y) /
      (1 - (Real.exp (2 * h) - 1) / 2 * 1 * -y) =
      (2 * y * Real.exp (2 * h)) / (2 + (Real.exp (2 * h) - 1) * y) by
        field_simp; ring]
    rw [div_eq_div_iff hden2.ne' hD_pos.ne']
    linear_combination 2 * y * (2 - y) * hexp_mul

private lemma logisticEqFlow_add {y₀ s t : ℝ} (hy₀ : 0 ≤ y₀) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    logisticEqFlow (logisticEqFlow y₀ s) t = logisticEqFlow y₀ (s + t) := by
  rcases hy₀.eq_or_lt with rfl | hy₀_pos
  · simp [logisticEqFlow_apply]
  · have hDs : 0 < y₀ + (2 - y₀) * Real.exp (-2 * s) := logisticEqFlow_denom_pos hy₀_pos hs
    have hs_pos : 0 < logisticEqFlow y₀ s := by
      simp only [logisticEqFlow_apply, ite_eq_right hy₀_pos.ne']
      exact div_pos (by positivity) hDs
    have hDst : 0 < y₀ + (2 - y₀) * Real.exp (-2 * (s + t)) :=
      logisticEqFlow_denom_pos hy₀_pos (add_nonneg hs ht)
    set Ds : ℝ := y₀ + (2 - y₀) * Real.exp (-2 * s)
    have h_flow_s : logisticEqFlow y₀ s = 2 * y₀ / Ds := by
      simp only [logisticEqFlow_apply, ite_eq_right hy₀_pos.ne', Ds]
    simp only [logisticEqFlow_apply, ite_eq_right hy₀_pos.ne']
    rw [← h_flow_s, ite_eq_right hs_pos.ne', h_flow_s]
    have hexp : Real.exp (-2 * s) * Real.exp (-2 * t) = Real.exp (-2 * (s + t)) := by
      rw [← Real.exp_add]; ring_nf
    rw [show 2 * (2 * y₀ / Ds) / (2 * y₀ / Ds + (2 - 2 * y₀ / Ds) * Real.exp (-2 * t)) =
        (4 * y₀) / (2 * y₀ + (2 * Ds - 2 * y₀) * Real.exp (-2 * t)) by
      field_simp [hDs.ne']; ring]
    have hD_prod : 0 < 2 * y₀ + (2 * Ds - 2 * y₀) * Real.exp (-2 * t) := by
      have hDs_eq : 2 * Ds - 2 * y₀ = 2 * (2 - y₀) * Real.exp (-2 * s) := by dsimp [Ds]; ring
      rw [hDs_eq]
      calc 0 < 2 * (y₀ + (2 - y₀) * Real.exp (-2 * (s + t))) := mul_pos two_pos hDst
        _ = 2 * y₀ + 2 * (2 - y₀) * Real.exp (-2 * s) * Real.exp (-2 * t) := by
          rw [← hexp]; ring
    rw [div_eq_div_iff hD_prod.ne' hDst.ne']
    dsimp [Ds]
    calc 4 * y₀ * (y₀ + (2 - y₀) * Real.exp (-2 * (s + t)))
        = 4 * y₀ * (y₀ + (2 - y₀) * (Real.exp (-2 * s) * Real.exp (-2 * t))) := by rw [hexp]
      _ = 2 * y₀ * (2 * y₀ + (2 * (y₀ + (2 - y₀) * Real.exp (-2 * s)) - 2 * y₀) *
          Real.exp (-2 * t)) := by ring

/-- **`sNSFD3Step` is an exact finite difference scheme for the logistic ODE**: for every step size
`h > 0`, initial value `y₀ ≥ 0`, and step count `n : ℕ`, the `n`-th iterate matches the exact
flow `logisticEqFlow y₀ (n * h)`. -/
theorem sNSFD3Step_iterate_eq_logisticEqFlow {h : ℝ} (hh : 0 < h) {y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (n : ℕ) : (sNSFD3Step h)^[n] y₀ = logisticEqFlow y₀ (n * h) := by
  induction n with
  | zero =>
    rcases hy₀.eq_or_lt with rfl | hy₀_pos
    · simp [logisticEqFlow_apply]
    · simp [logisticEqFlow_apply, hy₀_pos.ne']
  | succ k ih =>
    have hk_nn : 0 ≤ (sNSFD3Step h)^[k] y₀ :=
      sNSFD3Step_pos_elementaryStable_secondOrder.1 h hh y₀ hy₀ k
    rw [Function.iterate_succ_apply', ih,
      sNSFD3Step_eq_flow_step hh.le (by rw [← ih]; exact hk_nn),
      logisticEqFlow_add hy₀ (by positivity) hh.le]
    congr 1; push_cast; ring

/-- For every `h > 0` and `n : ℕ`, the `n`-th iterate of `sNSFD3Step h` from `y₀ = 1 / 2` equals
`logisticEqExactSol (n * h)`. -/
theorem sNSFD3Step_iterate_eq_logisticEqExactSol {h : ℝ} (hh : 0 < h) (n : ℕ) :
    (sNSFD3Step h)^[n] (1 / 2) = logisticEqExactSol (n * h) := by
  rw [sNSFD3Step_iterate_eq_logisticEqFlow hh (by norm_num) n, logisticEqExactSol_eq_flow]

/-! ### Part 3: Logistic Table 1 Discrepancies and Wood–Kojouharov Scheme (`\eqref{eq:19}`) -/

/-- Unnegated-exponent denominator function `(1 - Real.exp ((2 + y / 2) * h)) / (2 + y / 2)`
associated with `sNSFD1`. -/
noncomputable def sNSFD1PrintedDenom (h y : ℝ) : ℝ :=
  (1 - Real.exp ((2 + y / 2) * h)) / (2 + y / 2)

theorem sNSFD1PrintedDenom_def (h y : ℝ) :
    sNSFD1PrintedDenom h y = (1 - Real.exp ((2 + y / 2) * h)) / (2 + y / 2) := rfl
@[simp, grind =] theorem sNSFD1PrintedDenom_apply (h y : ℝ) :
    sNSFD1PrintedDenom h y = (1 - Real.exp ((2 + y / 2) * h)) / (2 + y / 2) := rfl

/-- Decaying-exponential denominator function `(1 - Real.exp (-h * (2 + 3 * y))) / (2 + 3 * y)`
associated with `sNSFD2`. -/
noncomputable def sNSFD2PrintedDenom (h y : ℝ) : ℝ :=
  (1 - Real.exp (-h * (2 + 3 * y))) / (2 + 3 * y)

theorem sNSFD2PrintedDenom_def (h y : ℝ) :
    sNSFD2PrintedDenom h y = (1 - Real.exp (-h * (2 + 3 * y))) / (2 + 3 * y) := rfl
@[simp, grind =] theorem sNSFD2PrintedDenom_apply (h y : ℝ) :
    sNSFD2PrintedDenom h y = (1 - Real.exp (-h * (2 + 3 * y))) / (2 + 3 * y) := rfl

/-- Decaying-exponential denominator function `(1 - Real.exp (-2 * h)) / 2` associated with
`sNSFD3`. -/
noncomputable def sNSFD3PrintedDenom (h _y : ℝ) : ℝ :=
  (1 - Real.exp (-2 * h)) / 2

theorem sNSFD3PrintedDenom_def (h y : ℝ) :
    sNSFD3PrintedDenom h y = (1 - Real.exp (-2 * h)) / 2 := rfl
@[simp, grind =] theorem sNSFD3PrintedDenom_apply (h y : ℝ) :
    sNSFD3PrintedDenom h y = (1 - Real.exp (-2 * h)) / 2 := rfl

/-- `sNSFD1PrintedDenom h y` is strictly negative for every `h > 0` and `y ≥ 0`. -/
theorem sNSFD1PrintedDenom_neg {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) :
    sNSFD1PrintedDenom h y < 0 := by
  have harg : 0 < (2 + y / 2) * h := mul_pos (by linarith) hh
  have hexp : 1 < Real.exp ((2 + y / 2) * h) := Real.one_lt_exp_iff.mpr harg
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- `nsfdStep` with denominator `sNSFD1PrintedDenom` and parameters `fPos y = 2 * y`,
`fNeg y = -y`, `α = -1 / 4`, `β = 5 / 4` fails positivity preservation. -/
theorem not_isPositivityPreserving_sNSFD1Printed :
    ¬ IsPositivityPreserving
      (nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y) sNSFD1PrintedDenom (-1 / 4) (5 / 4)) := by
  intro hpos
  have h1 := hpos (2 / 5) (by norm_num) 1 zero_le_one 1
  simp only [Function.iterate_one, nsfdStep_apply, sNSFD1PrintedDenom_apply] at h1
  have he_lo : (5 / 2 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have he_hi : Real.exp 1 < 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  have harg : (2 + 1 / 2 : ℝ) * (2 / 5) = 1 := by ring
  have hden_val : (2 + 1 / 2 : ℝ) = 5 / 2 := by ring
  rw [harg, hden_val] at h1
  set ψ : ℝ := (1 - Real.exp 1) / (5 / 2)
  have hψ_hi : ψ < -3 / 5 := by dsimp [ψ]; linarith
  have hψ_lo : -4 / 5 < ψ := by dsimp [ψ]; linarith
  have hden_pos : 0 < 1 - ψ * (5 / 4) * (-1) := by linarith
  have hnum_neg : 1 + ψ * (2 * 1) + ψ * (-1 / 4) * 1 * (-1) < 0 := by linarith
  have hdiv_neg := div_neg_of_neg_of_pos hnum_neg hden_pos
  linarith

private lemma not_discreteIsLyapunovStableOn_of_one_lt_abs {G : ℝ → ℝ} {S : Set ℝ} {yStar J : ℝ}
    (hray : Ici yStar ⊆ S) (hfix : IsFixedPt G yStar) (hderiv : HasDerivWithinAt G J S yStar)
    (hJ : 1 < |J|) : ¬ DiscreteIsLyapunovStableOn G S yStar := by
  intro hstab
  let c : ℝ := (|J| - 1) / 2
  let q : ℝ := (|J| + 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hq_gt : 1 < q := by dsimp [q]; linarith
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hderiv)) hc)
  have hexp_step : ∀ u ∈ S, |u - yStar| < ρ → q * |u - yStar| ≤ |G u - yStar| := by
    intro u hu hdist
    have h0 : ‖G u - G yStar - (u - yStar) • J‖ ≤ c * ‖u - yStar‖ :=
      hρ_ball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hu⟩
    have hrem : |G u - yStar - (u - yStar) * J| ≤ c * |u - yStar| := by
      simpa only [hfix.eq, smul_eq_mul, Real.norm_eq_abs] using h0
    have htri := abs_add_le (G u - yStar) ((u - yStar) * J - (G u - yStar))
    rw [add_sub_cancel, abs_sub_comm ((u - yStar) * J) (G u - yStar), abs_mul] at htri
    have h1 : |u - yStar| * |J| ≤ |G u - yStar| + c * |u - yStar| := htri.trans (by linarith)
    simpa only [show |J| - c = q by dsimp [c, q]; ring] using
      (show (|J| - c) * |u - yStar| ≤ |G u - yStar| by linarith)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 ρ hρ
  let s : ℝ := min (δ / 2) (ρ / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hρ)
  let y₀ : ℝ := yStar + s
  have hy₀_mem : y₀ ∈ S := hray (le_add_of_nonneg_right hs.le)
  have hy₀_dist : |y₀ - yStar| < δ := by
    rw [show y₀ - yStar = s by ring, abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hgrow : ∀ n : ℕ, q ^ n * s ≤ |G^[n] y₀ - yStar| := fun n ↦ by
    induction n with
    | zero => simp [y₀, abs_of_pos hs]
    | succ k ih =>
      have hk := hδ_stab y₀ hy₀_mem hy₀_dist k
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (hexp_step _ hk.1 hk.2)
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt).eventually_ge_atTop (ρ / s)).exists
  have hbd := (hδ_stab y₀ hy₀_mem hy₀_dist N).2
  linarith [(div_le_iff₀ hs).mp hN, hgrow N]

/-- `nsfdStep` with denominator `sNSFD1PrintedDenom` and parameters `fPos y = 2 * y`,
`fNeg y = -y`, `α = -1 / 4`, `β = 5 / 4` fails elementary stability on `[0, ∞)` for
`logisticEqRHS`. -/
theorem not_isElementaryStableOn_sNSFD1Printed :
    ¬ IsElementaryStableOn logisticEqRHS
      (nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y) sNSFD1PrintedDenom (-1 / 4) (5 / 4)) (Ici 0) := by
  intro hstab
  let G := nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y) sNSFD1PrintedDenom (-1 / 4) (5 / 4)
  let h : ℝ := 1 / 10
  have hh : 0 < h := by norm_num
  have h1 := (hstab h hh).2 2 (by norm_num) (by norm_num)
  have hG_stab : DiscreteIsLyapunovStableOn (G h) (Ici 0) 2 :=
    (h1.1.mp logisticEqRHS_las_two).1
  have hφ_cont : ContinuousWithinAt (sNSFD1PrintedDenom h) (Ici 0) 2 := by
    refine ContinuousWithinAt.div ?_ ?_ (by norm_num)
    · exact continuousWithinAt_const.sub (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (((continuousWithinAt_const.add (continuousWithinAt_id.div_const 2)).mul
          continuousWithinAt_const)))
    · exact continuousWithinAt_const.add (continuousWithinAt_id.div_const 2)
  have hφ_neg : sNSFD1PrintedDenom h 2 < 0 := sNSFD1PrintedDenom_neg hh (by norm_num)
  have hφ_low : -1 / 7 ≤ sNSFD1PrintedDenom h 2 := by
    have hexp_inv : Real.exp (3 / 10) ≤ 10 / 7 := by
      have hsub : (7 / 10 : ℝ) ≤ (Real.exp (3 / 10))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(3 / 10 : ℝ))]
      simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 10) hsub
    simp only [sNSFD1PrintedDenom_apply, h]
    rw [show (2 + 2 / 2) * (1 / 10 : ℝ) = 3 / 10 by ring,
      show (2 + 2 / 2 : ℝ) = 3 by ring]
    linarith
  have hden_pos : 0 < 1 - sNSFD1PrintedDenom h 2 * (5 / 4) * (-2) := by linarith
  let J : ℝ := 1 + sNSFD1PrintedDenom h 2 * (-2) /
    (1 - sNSFD1PrintedDenom h 2 * (5 / 4) * (-2))
  have hdJ : HasDerivWithinAt (G h) J (Ici 0) 2 := by
    let D : ℝ → ℝ := fun y ↦ 1 - sNSFD1PrintedDenom h y * (5 / 4) * (-y)
    have hD_cont : ContinuousWithinAt D (Ici 0) 2 :=
      continuousWithinAt_const.sub ((hφ_cont.mul continuousWithinAt_const).mul
        continuousWithinAt_id.neg)
    have hstep_eq : G h =ᶠ[𝓝[Ici 0] 2]
        fun y ↦ y + (sNSFD1PrintedDenom h y / D y) * logisticEqRHS y := by
      filter_upwards [self_mem_nhdsWithin, hD_cont.eventually_ne hden_pos.ne'] with y hy hDy
      rw [show G h y = nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y) sNSFD1PrintedDenom
          (-1 / 4) (5 / 4) h y from rfl]
      rw [nsfdStep_eq_add_div isPosMulNegDecomp_logistic_sNSFD1 (by norm_num) hy hDy]; ring
    have hf_diff : HasDerivWithinAt logisticEqRHS (-2) (Ici 0) 2 := by
      have hd := (hasDerivAt_logisticEqRHS 2).hasDerivWithinAt (s := Ici 0)
      norm_num at hd; exact hd
    have hQ_cont : ContinuousWithinAt (fun y ↦ sNSFD1PrintedDenom h y / D y) (Ici 0) 2 :=
      hφ_cont.div hD_cont hden_pos.ne'
    have hprod_d : HasDerivWithinAt (fun y ↦ (sNSFD1PrintedDenom h y / D y) * logisticEqRHS y)
        ((sNSFD1PrintedDenom h 2 / D 2) * (-2)) (Ici 0) 2 := by
      rw [hasDerivWithinAt_iff_isLittleO]
      have h0 : (fun y ↦ logisticEqRHS y - (y - 2) * (-2 : ℝ)) =o[𝓝[Ici 0] 2]
          (fun y ↦ y - 2) := by
        have hm := hasDerivWithinAt_iff_isLittleO.mp hf_diff
        refine hm.congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
        simp [logisticEqRHS_apply]; ring
      have h2 := (hQ_cont.tendsto.isBigO_one ℝ).mul_isLittleO h0
      have h3 : (fun y ↦ (sNSFD1PrintedDenom h y / D y - sNSFD1PrintedDenom h 2 / D 2) * (-2 : ℝ))
          =o[𝓝[Ici 0] 2] (fun _ ↦ (1 : ℝ)) := by
        rw [Asymptotics.isLittleO_one_iff]
        have hc : ContinuousWithinAt
            (fun y ↦ (sNSFD1PrintedDenom h y / D y - sNSFD1PrintedDenom h 2 / D 2) * (-2 : ℝ))
            (Ici 0) 2 :=
          (hQ_cont.sub continuousWithinAt_const).mul continuousWithinAt_const
        simpa using hc.tendsto
      have h4 := (Asymptotics.isBigO_refl (fun y ↦ y - 2) (𝓝[Ici 0] 2)).mul_isLittleO h3
      have h2' : (fun x ↦ sNSFD1PrintedDenom h x / D x * (logisticEqRHS x - (x - 2) * -2))
          =o[𝓝[Ici 0] 2] fun x ↦ x - 2 := by
        simpa only [one_mul] using h2
      have h4' : (fun x ↦ (x - 2) *
          ((sNSFD1PrintedDenom h x / D x - sNSFD1PrintedDenom h 2 / D 2) * -2))
          =o[𝓝[Ici 0] 2] fun x ↦ x - 2 := by
        simpa only [mul_one] using h4
      refine (h2'.add h4').congr' (Eventually.of_forall fun y ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      simp only [logisticEqRHS_apply, smul_eq_mul]; ring
    refine (((hasDerivWithinAt_id 2 (Ici 0)).fun_add hprod_d).congr_deriv
      (by dsimp [J, D]; ring)).congr_of_eventuallyEq hstep_eq ?_
    change nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y) sNSFD1PrintedDenom (-1 / 4) (5 / 4) h 2 =
      2 + (sNSFD1PrintedDenom h 2 / D 2) * logisticEqRHS 2
    rw [nsfdStep_eq_add_div isPosMulNegDecomp_logistic_sNSFD1
      (by norm_num) (by norm_num) hden_pos.ne']
    dsimp [D]; ring
  have hJ_gt : 1 < |J| := by
    have hq_pos : 0 < sNSFD1PrintedDenom h 2 * (-2) /
        (1 - sNSFD1PrintedDenom h 2 * (5 / 4) * (-2)) :=
      div_pos (mul_pos_of_neg_of_neg hφ_neg (by norm_num)) hden_pos
    have h1J : 1 < J := by change 1 < 1 + _ ; linarith
    exact h1J.trans_le (le_abs_self J)
  exact absurd hG_stab (not_discreteIsLyapunovStableOn_of_one_lt_abs
    (Ici_subset_Ici.mpr (by norm_num)) hG_stab.isFixedPt hdJ hJ_gt)

/-- Shared properties of the negated-rate exponential denominator `(1 - exp (-h * r y)) / r y` for
strictly positive `C¹` functions `r` on `[0, ∞)`. -/
lemma exp_neg_rate_denom_props {r : ℝ → ℝ} (hr_pos : ∀ y ∈ Ici 0, 0 < r y)
    (hr_c1 : ContDiffOn ℝ 1 r (Ici 0)) :
    let φ : ℝ → ℝ → ℝ := fun h y ↦ (1 - Real.exp (-h * r y)) / r y
    (∀ h > 0, ∀ y ∈ Ici 0, 0 < φ h y) ∧
    (∀ h > 0, ContinuousOn (φ h) (Ici 0)) ∧
    (∀ y ∈ Ici 0, ContDiffOn ℝ 3 (fun h ↦ φ h y) (Ici 0)) ∧
    (∀ y ∈ Ici 0, φ 0 y = 0) ∧
    (∀ y ∈ Ici 0, derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1) ∧
    (∀ y ∈ Ici 0, iteratedDerivWithin 2 (fun h ↦ φ h y) (Ici 0) 0 = -r y) := by
  intro φ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh y hy
    have hr := hr_pos y hy
    have hexp : Real.exp (-h * r y) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh) hr)
    exact div_pos (by linarith) hr
  · intro h _
    exact (continuousOn_const.sub (Real.continuous_exp.continuousOn.comp
      (continuousOn_const.mul hr_c1.continuousOn) fun _ _ ↦ mem_univ _)).div
      hr_c1.continuousOn fun y hy ↦ (hr_pos y hy).ne'
  · intro y _
    exact ((contDiffOn_const.sub ((contDiffOn_id.neg.mul contDiffOn_const).exp)).div_const (r y))
  · intro y _; simp [φ]
  · intro y hy
    have hr := (hr_pos y hy).ne'
    have harg : HasDerivAt (fun h : ℝ ↦ -h * r y) (-r y) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).neg.mul_const (r y)
    have h1 : HasDerivAt (fun h : ℝ ↦ (1 - Real.exp (-h * r y)) / r y) 1 0 := by
      have hsub : HasDerivAt (fun h : ℝ ↦ 1 - Real.exp (-h * r y)) (r y) 0 := by
        simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub harg.exp
      simpa [hr] using hsub.div_const (r y)
    exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  · intro y hy
    have hr := (hr_pos y hy).ne'
    have hu0 : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
    have hcd : ContDiff ℝ ⊤ (fun h : ℝ ↦ (1 - Real.exp (-h * r y)) / r y) :=
      (contDiff_const.sub (contDiff_id.neg.mul contDiff_const).exp).div_const (r y)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu0 (hcd.contDiffAt.of_le (by simp)) le_rfl,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
    have hd_all : ∀ h : ℝ,
        deriv (fun t : ℝ ↦ (1 - Real.exp (-t * r y)) / r y) h = Real.exp (-h * r y) := fun h ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ -t * r y) (-r y) h := by
        simpa using (hasDerivAt_id' h).neg.mul_const (r y)
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t * r y))
          (0 - Real.exp (-h * r y) * (-r y)) h :=
        (hasDerivAt_const h (1 : ℝ)).fun_sub harg.exp
      rw [(hsub.div_const (r y)).deriv]
      field_simp [hr]; ring
    rw [funext hd_all]
    have h2 : HasDerivAt (fun h : ℝ ↦ Real.exp (-h * r y))
        (Real.exp (-(0 : ℝ) * r y) * (-r y)) 0 := by
      have harg : HasDerivAt (fun h : ℝ ↦ -h * r y) (-r y) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).neg.mul_const (r y)
      exact harg.exp
    rw [h2.deriv]; simp

/-- `nsfdStep` with denominator `sNSFD2PrintedDenom` and parameters `fPos y = 2 * y + y ^ 2`,
`fNeg y = -2 * y`, `α = -1 / 4`, `β = 5 / 4` is positivity-preserving, elementary stable relative
to `[0, ∞)`, and accurate of order `1` on `[0, ∞)` for `logisticEqRHS`. -/
theorem sNSFD2Printed_pos_elementaryStable_orderOne :
    let step := nsfdStep (fun y ↦ 2 * y + y ^ 2) (fun y ↦ -2 * y)
      sNSFD2PrintedDenom (-1 / 4) (5 / 4)
    IsPositivityPreserving step ∧
      IsElementaryStableOn logisticEqRHS step (Ici 0) ∧
      IsOrderAccurateOn 1 logisticEqRHS step (Ici 0) := by
  dsimp only
  have hprops := exp_neg_rate_denom_props (r := fun y ↦ 2 + 3 * y)
    (fun y (hy : 0 ≤ y) ↦ by linarith) (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
  obtain ⟨hpos, hcont, hc3, h0, hd1, _⟩ := hprops
  refine ⟨isPositivityPreserving_nsfdStep isPosMulNegDecomp_logistic_sNSFD2.pos_mem_nonnegCone
      isPosMulNegDecomp_logistic_sNSFD2.neg_mem_nonposCone
      (fun h hh y hy ↦ (hpos h hh y hy).le) (by norm_num) (by norm_num),
    isElementaryStableOn_nsfdStep isPosMulNegDecomp_logistic_sNSFD2 logisticEqRHS_hyperbolic
      (by norm_num) (by norm_num) (by norm_num) hpos hcont (fun h hh yStar hyStar heq hd ↦ ?_),
    isOrderAccurateOn_one_nsfdStep isPosMulNegDecomp_logistic_sNSFD2 (by norm_num) (by norm_num)
      (fun h hh y hy ↦ (hpos h hh y hy).le) (fun y hy ↦ (hc3 y hy).of_le (by norm_num)) h0 hd1⟩
  have hmem : yStar ∈ ({0, 2} : Set ℝ) := by
    rw [← logisticEqRHS_equilibria_Ici]; exact ⟨hyStar, heq⟩
  rcases hmem with rfl | rfl
  · rw [derivWithin_logisticEqRHS le_rfl] at hd; norm_num at hd
  · rw [derivWithin_logisticEqRHS (by norm_num)]
    have hnn := hpos h hh 2 (by norm_num)
    simp only [sNSFD2PrintedDenom_apply] at hnn ⊢
    nlinarith

/-- `nsfdStep` with denominator `sNSFD2PrintedDenom` and parameters `fPos y = 2 * y + y ^ 2`,
`fNeg y = -2 * y`, `α = -1 / 4`, `β = 5 / 4` is not accurate of order `2` on `[0, ∞)` for
`logisticEqRHS`. -/
theorem not_isOrderAccurateOn_two_sNSFD2Printed :
    ¬ IsOrderAccurateOn 2 logisticEqRHS
      (nsfdStep (fun y ↦ 2 * y + y ^ 2) (fun y ↦ -2 * y)
        sNSFD2PrintedDenom (-1 / 4) (5 / 4)) (Ici 0) := by
  intro hacc
  obtain ⟨hpos, _, hc3, h0, hd1, hd2⟩ := exp_neg_rate_denom_props (r := fun y ↦ 2 + 3 * y)
    (fun y (hy : 0 ≤ y) ↦ by linarith) (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
  have hnec := iteratedDerivWithin_two_eq_of_isOrderAccurateOn_two
    (contDiff_logisticEqRHS.contDiffOn.of_le le_top) (by simp) isPosMulNegDecomp_logistic_sNSFD2
    (by norm_num) (by norm_num) (fun h hh y hy ↦ (hpos h hh y hy).le) hc3 h0 hd1 hacc
    (y₀ := 1) (by norm_num) (by simp [logisticEqRHS_apply]; norm_num)
  rw [hd2 1 (by norm_num), derivWithin_logisticEqRHS (by norm_num)] at hnec
  norm_num at hnec

/-- `nsfdStep` with denominator `sNSFD3PrintedDenom` and parameters `fPos y = 2 * y`,
`fNeg y = -y`, `α = 0`, `β = 1` is positivity-preserving, elementary stable relative to `[0, ∞)`,
and accurate of order `1` on `[0, ∞)` for `logisticEqRHS`. -/
theorem sNSFD3Printed_pos_elementaryStable_orderOne :
    let step := nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y) sNSFD3PrintedDenom 0 1
    IsPositivityPreserving step ∧
      IsElementaryStableOn logisticEqRHS step (Ici 0) ∧
      IsOrderAccurateOn 1 logisticEqRHS step (Ici 0) := by
  dsimp only
  obtain ⟨hpos, hcont, hc3, h0, hd1, _⟩ := exp_neg_rate_denom_props (r := fun _ ↦ (2 : ℝ))
    (fun _ _ ↦ by norm_num) contDiffOn_const
  have hφ_eq : sNSFD3PrintedDenom = fun h _ ↦ (1 - Real.exp (-h * 2)) / 2 := by
    ext h _; simp only [sNSFD3PrintedDenom_apply]; ring_nf
  rw [hφ_eq]
  refine ⟨isPositivityPreserving_nsfdStep isPosMulNegDecomp_logistic_sNSFD1.pos_mem_nonnegCone
      isPosMulNegDecomp_logistic_sNSFD1.neg_mem_nonposCone
      (fun h hh y hy ↦ (hpos h hh y hy).le) le_rfl zero_le_one,
    isElementaryStableOn_nsfdStep isPosMulNegDecomp_logistic_sNSFD1 logisticEqRHS_hyperbolic
      (by norm_num) le_rfl zero_le_one hpos hcont (fun h hh yStar hyStar heq hd ↦ ?_),
    isOrderAccurateOn_one_nsfdStep isPosMulNegDecomp_logistic_sNSFD1 (by norm_num) zero_le_one
      (fun h hh y hy ↦ (hpos h hh y hy).le) (fun y hy ↦ (hc3 y hy).of_le (by norm_num)) h0 hd1⟩
  have hmem : yStar ∈ ({0, 2} : Set ℝ) := by
    rw [← logisticEqRHS_equilibria_Ici]; exact ⟨hyStar, heq⟩
  rcases hmem with rfl | rfl
  · rw [derivWithin_logisticEqRHS le_rfl] at hd; norm_num at hd
  · rw [derivWithin_logisticEqRHS (by norm_num)]
    have hnn := hpos h hh 2 (by norm_num)
    simp only at hnn ⊢
    nlinarith

/-- `nsfdStep` with denominator `sNSFD3PrintedDenom` and parameters `fPos y = 2 * y`,
`fNeg y = -y`, `α = 0`, `β = 1` is not accurate of order `2` on `[0, ∞)` for `logisticEqRHS`. -/
theorem not_isOrderAccurateOn_two_sNSFD3Printed :
    ¬ IsOrderAccurateOn 2 logisticEqRHS
      (nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y) sNSFD3PrintedDenom 0 1) (Ici 0) := by
  intro hacc
  obtain ⟨hpos, _, hc3, h0, hd1, hd2⟩ := exp_neg_rate_denom_props (r := fun _ ↦ (2 : ℝ))
    (fun _ _ ↦ by norm_num) contDiffOn_const
  have hφ_eq : sNSFD3PrintedDenom = fun h _ ↦ (1 - Real.exp (-h * 2)) / 2 := by
    ext h _; simp only [sNSFD3PrintedDenom_apply]; ring_nf
  rw [hφ_eq] at hacc
  have hnec := iteratedDerivWithin_two_eq_of_isOrderAccurateOn_two
    (contDiff_logisticEqRHS.contDiffOn.of_le le_top) (by simp) isPosMulNegDecomp_logistic_sNSFD1
    (by norm_num) zero_le_one (fun h hh y hy ↦ (hpos h hh y hy).le) hc3 h0 hd1 hacc
    (y₀ := 1) (by norm_num) (by simp [logisticEqRHS_apply]; norm_num)
  rw [hd2 1 (by norm_num), derivWithin_logisticEqRHS (by norm_num)] at hnec
  norm_num at hnec

/-- `nsfdStep` with denominator `sNSFD3PrintedDenom` and parameters `fPos y = 2 * y`,
`fNeg y = -y`, `α = 0`, `β = 1` differs from `logisticEqExactSol (Real.log 2)` after one step of
size `h = Real.log 2` from `y₀ = 1 / 2`. -/
theorem sNSFD3Printed_not_exact :
    nsfdStep (fun y ↦ 2 * y) (fun y ↦ -y) sNSFD3PrintedDenom 0 1 (Real.log 2) (1 / 2) ≠
      logisticEqExactSol (Real.log 2) := by
  have hexp_neg : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = Real.log ((2 : ℝ) ^ (-2 : ℝ)) by
      rw [Real.log_rpow (by norm_num)], Real.exp_log (by positivity)]
    norm_num
  simp only [nsfdStep_apply, sNSFD3PrintedDenom_apply, logisticEqExactSol_apply, hexp_neg]
  norm_num

/-- Wood and Kojouharov's piecewise positivity- and elementary-stability-preserving NSFD step map
for `y' = 2 * y - y ^ 2` with denominator `φ(h) = 1 - Real.exp (-h)`. -/
noncomputable def woodKojouharovStep (h y : ℝ) : ℝ :=
  let φ := 1 - Real.exp (-h)
  if 0 ≤ 2 * y - y ^ 2 then y + φ * (2 * y - y ^ 2) else y ^ 2 / (y - φ * (2 * y - y ^ 2))

theorem woodKojouharovStep_def (h y : ℝ) :
    woodKojouharovStep h y =
      let φ := 1 - Real.exp (-h)
      if 0 ≤ 2 * y - y ^ 2 then y + φ * (2 * y - y ^ 2) else y ^ 2 / (y - φ * (2 * y - y ^ 2)) :=
  rfl
@[simp, grind =] theorem woodKojouharovStep_apply (h y : ℝ) :
    woodKojouharovStep h y =
      let φ := 1 - Real.exp (-h)
      if 0 ≤ 2 * y - y ^ 2 then y + φ * (2 * y - y ^ 2) else y ^ 2 / (y - φ * (2 * y - y ^ 2)) :=
  rfl

/-- `woodKojouharovStep` is unconditionally positivity-preserving. -/
theorem isPositivityPreserving_woodKojouharovStep :
    IsPositivityPreserving woodKojouharovStep := by
  rw [isPositivityPreserving_iff_step_nonneg]
  intro h hh y hy
  simp only [woodKojouharovStep_apply]
  have hφ_pos : 0 < 1 - Real.exp (-h) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)]
  split_ifs with hsign
  · exact add_nonneg hy (mul_nonneg hφ_pos.le hsign)
  · have hneg : 2 * y - y ^ 2 < 0 := not_le.mp hsign
    have hden : 0 < y - (1 - Real.exp (-h)) * (2 * y - y ^ 2) := by
      linarith [mul_neg_of_pos_of_neg hφ_pos hneg]
    exact div_nonneg (sq_nonneg y) hden.le

/-- `woodKojouharovStep` is elementary stable relative to `[0, ∞)` for `logisticEqRHS`. -/
theorem isElementaryStableOn_woodKojouharovStep :
    IsElementaryStableOn logisticEqRHS woodKojouharovStep (Ici 0) := by
  refine isElementaryStableOn_Ici_of_hyperbolic (contDiff_logisticEqRHS.contDiffOn.of_le le_top)
    (by simp) isPositivityPreserving_woodKojouharovStep logisticEqRHS_hyperbolic
    (fun h hh ↦ ?_) (fun h hh yStar hyStar heq ↦ ?_)
  · have hφ_pos : 0 < 1 - Real.exp (-h) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)]
    ext y
    simp only [mem_Ici, IsFixedPt, woodKojouharovStep_apply, logisticEqRHS_apply]
    refine ⟨fun ⟨hy, hfp⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hfy⟩ ↦ ⟨hy, ?_⟩⟩
    · split_ifs at hfp with hsign
      · have hmul : (1 - Real.exp (-h)) * (2 * y - y ^ 2) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hφ_pos.ne'
      · exfalso
        have hneg : 2 * y - y ^ 2 < 0 := not_le.mp hsign
        have hy_pos : 0 < y := by
          rcases hy.eq_or_lt with rfl | hpos
          · norm_num at hneg
          · exact hpos
        have hden : 0 < y - (1 - Real.exp (-h)) * (2 * y - y ^ 2) := by
          linarith [mul_neg_of_pos_of_neg hφ_pos hneg]
        have hmul := (eq_div_iff hden.ne').mp hfp.symm
        have h0 : y * (1 - Real.exp (-h)) * (2 * y - y ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h0' | h0'
        · rcases mul_eq_zero.mp h0' with rfl | hφ0
          · exact hy_pos.ne' rfl
          · exact hφ_pos.ne' hφ0
        · exact hneg.ne h0'
    · rw [hfy, ite_eq_left le_rfl]
      norm_num
  · have hφ_pos : 0 < 1 - Real.exp (-h) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)]
    have hφ_lt1 : 1 - Real.exp (-h) < 1 := by linarith [Real.exp_pos (-h)]
    have hmem : yStar ∈ ({0, 2} : Set ℝ) := by
      rw [← logisticEqRHS_equilibria_Ici]; exact ⟨hyStar, heq⟩
    rcases hmem with rfl | rfl
    · refine ⟨1 + 2 * (1 - Real.exp (-h)), ?_, fun hd ↦ ?_, fun _ ↦ ?_⟩
      · have h_ev : woodKojouharovStep h =ᶠ[𝓝[Ici 0] (0 : ℝ)]
            fun y ↦ y + (1 - Real.exp (-h)) * (2 * y - y ^ 2) := by
          have hball : Ico (0 : ℝ) 2 ∈ 𝓝[Ici 0] (0 : ℝ) := by
            rw [Metric.mem_nhdsWithin_iff]
            exact ⟨2, zero_lt_two, fun y ⟨hy1, hy2⟩ ↦
              ⟨hy2, by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hy1)).2]⟩⟩
          filter_upwards [hball] with y hy
          have hsign : 0 ≤ 2 * y - y ^ 2 := by nlinarith [hy.1, hy.2]
          simp [woodKojouharovStep_apply, hsign]
        have hd0 : HasDerivAt (fun y : ℝ ↦ y + (1 - Real.exp (-h)) * (2 * y - y ^ 2))
            (1 + 2 * (1 - Real.exp (-h))) 0 := by
          have h1 := (hasDerivAt_id' (0 : ℝ)).add
            ((hasDerivAt_logisticEqRHS 0).const_mul (1 - Real.exp (-h)))
          refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv (by ring)
          simp [logisticEqRHS_apply]
        exact hd0.hasDerivWithinAt.congr_of_eventuallyEq h_ev (by simp)
      · rw [derivWithin_logisticEqRHS le_rfl] at hd; norm_num at hd
      · have hgt : 1 < 1 + 2 * (1 - Real.exp (-h)) := by linarith
        exact hgt.trans_le (le_abs_self _)
    · have h2_deriv : derivWithin logisticEqRHS (Ici 0) 2 = -2 := by
        rw [derivWithin_logisticEqRHS (by norm_num)]; norm_num
      refine ⟨1 - 2 * (1 - Real.exp (-h)), ?_, fun _ ↦ ?_, fun hd ↦ ?_⟩
      · have hright : HasDerivWithinAt (woodKojouharovStep h)
            (1 - 2 * (1 - Real.exp (-h))) (Ici 2) 2 := by
          have h_ev : woodKojouharovStep h =ᶠ[𝓝[Ici 2] (2 : ℝ)]
              fun y ↦ y ^ 2 / (y - (1 - Real.exp (-h)) * (2 * y - y ^ 2)) := by
            filter_upwards [self_mem_nhdsWithin] with y (hy : 2 ≤ y)
            rcases hy.eq_or_lt with rfl | hgt
            · simp [woodKojouharovStep_apply]; norm_num
            · have hneg : 2 * y - y ^ 2 < 0 := by nlinarith
              simp [woodKojouharovStep_apply, not_le.mpr hneg]
          have hd_num : HasDerivAt (fun y : ℝ ↦ y ^ 2) 4 2 := by
            have := hasDerivAt_pow 2 (2 : ℝ); norm_num at this; exact this
          have hd_den : HasDerivAt (fun y : ℝ ↦ y - (1 - Real.exp (-h)) * (2 * y - y ^ 2))
              (1 + 2 * (1 - Real.exp (-h))) 2 := by
            have h1 := (hasDerivAt_id' (2 : ℝ)).sub
              ((hasDerivAt_logisticEqRHS 2).const_mul (1 - Real.exp (-h)))
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv
              (by ring)
            simp [logisticEqRHS_apply]
          have hden2 : (2 : ℝ) - (1 - Real.exp (-h)) * (2 * 2 - 2 ^ 2) ≠ 0 := by norm_num
          have hq := (hd_num.fun_div hd_den hden2).congr_deriv (by
            have h1 : (0 * (2 - (1 - Real.exp (-h)) * (2 * 2 - 2 ^ 2)) - 0) = 0 := by ring
            rw [show (4 * (2 - (1 - Real.exp (-h)) * (2 * 2 - 2 ^ 2)) -
                2 ^ 2 * (1 + 2 * (1 - Real.exp (-h)))) /
                (2 - (1 - Real.exp (-h)) * (2 * 2 - 2 ^ 2)) ^ 2 =
                1 - 2 * (1 - Real.exp (-h)) by ring_nf])
          refine hq.hasDerivWithinAt.congr_of_eventuallyEq h_ev ?_
          simp [woodKojouharovStep_apply]; norm_num
        have hleft : HasDerivWithinAt (woodKojouharovStep h)
            (1 - 2 * (1 - Real.exp (-h))) (Icc 0 2) 2 := by
          have h_ev : woodKojouharovStep h =ᶠ[𝓝[Icc 0 2] (2 : ℝ)]
              fun y ↦ y + (1 - Real.exp (-h)) * (2 * y - y ^ 2) := by
            filter_upwards [self_mem_nhdsWithin] with y hy
            have hsign : 0 ≤ 2 * y - y ^ 2 := by nlinarith [hy.1, hy.2]
            simp [woodKojouharovStep_apply, hsign]
          have hd_lin : HasDerivAt (fun y : ℝ ↦ y + (1 - Real.exp (-h)) * (2 * y - y ^ 2))
              (1 - 2 * (1 - Real.exp (-h))) 2 := by
            have h1 := (hasDerivAt_id' (2 : ℝ)).add
              ((hasDerivAt_logisticEqRHS 2).const_mul (1 - Real.exp (-h)))
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv
              (by ring)
            simp [logisticEqRHS_apply]
          exact hd_lin.hasDerivWithinAt.congr_of_eventuallyEq h_ev
            (by simp [woodKojouharovStep_apply]; norm_num)
        have hunion := hleft.union hright
        have hset : Icc (0 : ℝ) 2 ∪ Ici 2 = Ici 0 := Icc_union_Ici_eq_Ici zero_le_two
        rwa [hset] at hunion
      · rw [abs_lt]; constructor <;> linarith
      · rw [h2_deriv] at hd; norm_num at hd

/-- For any `G` that is `C²` on `[0, ∞)` with `G 0 = y₀` and `derivWithin G (Ici 0) 0 = d₁`,
`G h - (y₀ + h * d₁)` is `O(h ^ 2)` as `h → 0⁺`. -/
lemma isBigO_order_one_of_c2_Ici_zero {G : ℝ → ℝ} {y₀ d₁ : ℝ}
    (hG_c2 : ContDiffOn ℝ 2 G (Ici 0)) (hG0 : G 0 = y₀)
    (hG1 : derivWithin G (Ici 0) 0 = d₁) :
    (fun h ↦ G h - (y₀ + h * d₁)) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
  have hgt : (fun h ↦ G h - taylorWithinEval G 2 (Ici 0) 0 h) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
    have h0 := (taylor_isLittleO (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0) hG_c2).isBigO.mono
      (nhdsWithin_mono 0 fun _ hh ↦ (mem_Ioi.mp hh).le)
    simpa only [sub_zero] using h0
  have h2term : (fun h : ℝ ↦ (2 : ℝ)⁻¹ * h ^ 2 * iteratedDerivWithin 2 G (Ici 0) 0)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound |(2 : ℝ)⁻¹ * iteratedDerivWithin 2 G (Ici 0) 0| ?_
    filter_upwards with h
    simp only [Real.norm_eq_abs]
    rw [show (2 : ℝ)⁻¹ * h ^ 2 * iteratedDerivWithin 2 G (Ici 0) 0 =
      ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 G (Ici 0) 0) * h ^ 2 by ring, abs_mul]
  refine (hgt.add h2term).congr' (Eventually.of_forall fun h ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    iteratedDerivWithin_zero, smul_eq_mul, hG0, Nat.factorial_one, pow_one,
    iteratedDerivWithin_one, hG1, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- `woodKojouharovStep` is accurate of order `1` on `[0, ∞)` for `logisticEqRHS`. -/
theorem isOrderAccurateOn_one_woodKojouharovStep :
    IsOrderAccurateOn 1 logisticEqRHS woodKojouharovStep (Ici 0) := by
  intro T hT y hy t ht
  have huT : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hy_c1 : ContDiffOn ℝ 1 y (Icc 0 T) := by
    rw [contDiffOn_one_iff_derivWithin huT]
    exact ⟨fun s hs ↦ (hy.hasDerivWithinAt hs).differentiableWithinAt,
      (contDiff_logisticEqRHS.continuous.comp_continuousOn hy.continuousOn).congr
        fun s hs ↦ (hy.hasDerivWithinAt hs).derivWithin (huT s hs)⟩
  have hy_c2 : ContDiffOn ℝ 2 y (Icc 0 T) := by
    rw [show (2 : ℕ∞ω) = ((1 : ℕ∞ω) + 1) by norm_num, contDiffOn_succ_iff_derivWithin huT]
    exact ⟨fun s hs ↦ (hy.hasDerivWithinAt hs).differentiableWithinAt, fun h ↦ by simp at h,
      ((contDiff_logisticEqRHS.contDiffOn.of_le (by norm_num)).comp hy_c1
        fun s hs ↦ mem_univ _).congr
        fun s hs ↦ (hy.hasDerivWithinAt hs).derivWithin (huT s hs)⟩
  have hy_deriv : derivWithin y (Icc 0 T) t = logisticEqRHS (y t) :=
    (hy.hasDerivWithinAt (Ico_subset_Icc_self ht)).derivWithin (huT t (Ico_subset_Icc_self ht))
  have hy_taylor : (fun h ↦ y (t + h) - (y t + h * logisticEqRHS (y t))) =O[𝓝[>] (0 : ℝ)]
      fun h ↦ h ^ 2 := by
    have htend : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[Icc 0 T] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 (0 : ℝ)) (𝓝 (t + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
        exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    have hlt : (fun h ↦ y (t + h) - taylorWithinEval y 2 (Icc 0 T) t (t + h)) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ 2 := by
      have h0 := (taylor_isLittleO (convex_Icc 0 T)
        (Ico_subset_Icc_self ht) hy_c2).isBigO.comp_tendsto htend
      exact h0.congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun h ↦ by simp only [Function.comp_apply, add_sub_cancel_left])
    have h2term : (fun h : ℝ ↦ (2 : ℝ)⁻¹ * h ^ 2 * iteratedDerivWithin 2 y (Icc 0 T) t)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound |(2 : ℝ)⁻¹ * iteratedDerivWithin 2 y (Icc 0 T) t| ?_
      filter_upwards with h
      simp only [Real.norm_eq_abs]
      rw [show (2 : ℝ)⁻¹ * h ^ 2 * iteratedDerivWithin 2 y (Icc 0 T) t =
        ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 y (Icc 0 T) t) * h ^ 2 by ring, abs_mul]
    refine (hlt.add h2term).congr' (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, add_sub_cancel_left, Nat.factorial_one, pow_one,
      iteratedDerivWithin_one, hy_deriv, Nat.factorial_two, Nat.cast_ofNat]
    ring
  have hstep_taylor : (fun h ↦ woodKojouharovStep h (y t) - (y t + h * logisticEqRHS (y t)))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
    let y₀ := y t
    let φ : ℝ → ℝ := fun h ↦ 1 - Real.exp (-h)
    have hφ_c2 : ContDiff ℝ 2 φ := contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)
    have hφ0 : φ 0 = 0 := by simp [φ]
    by_cases hsign : 0 ≤ 2 * y₀ - y₀ ^ 2
    · let G : ℝ → ℝ := fun h ↦ y₀ + φ h * (2 * y₀ - y₀ ^ 2)
      have hG_c2 : ContDiffOn ℝ 2 G (Ici 0) :=
        contDiffOn_const.add (hφ_c2.contDiffOn.mul contDiffOn_const)
      have hG0 : G 0 = y₀ := by simp [G, hφ0]
      have hG1 : derivWithin G (Ici 0) 0 = logisticEqRHS y₀ := by
        have hd : HasDerivAt G (2 * y₀ - y₀ ^ 2) 0 := by
          have h1 := (hasDerivAt_const 0 y₀).add
            (((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ)).neg.exp).mul_const
              (2 * y₀ - y₀ ^ 2))
          refine h1.congr_deriv (by simp)
        simpa [logisticEqRHS_apply] using
          hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
      refine (isBigO_order_one_of_c2_Ici_zero hG_c2 hG0 hG1).congr' ?_
        (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards with h
      rw [woodKojouharovStep_apply, ite_eq_left hsign]
    · have hneg : 2 * y₀ - y₀ ^ 2 < 0 := not_le.mp hsign
      have hy₀_pos : 0 < y₀ := by
        rcases (hy.mem_domain (Ico_subset_Icc_self ht)).eq_or_lt with h0 | hp
        · change 0 = y₀ at h0; rw [← h0] at hneg; norm_num at hneg
        · exact hp
      let G : ℝ → ℝ := fun h ↦ y₀ ^ 2 / (y₀ - φ h * (2 * y₀ - y₀ ^ 2))
      have hden_pos : ∀ h ∈ Ici (0 : ℝ), 0 < y₀ - φ h * (2 * y₀ - y₀ ^ 2) :=
          fun h (hh : 0 ≤ h) ↦ by
        have hφ_nn : 0 ≤ φ h := by
          dsimp [φ]; linarith [Real.exp_le_one_iff.mpr (by linarith : -h ≤ 0)]
        linarith [mul_nonpos_of_nonneg_of_nonpos hφ_nn hneg.le]
      have hG_c2 : ContDiffOn ℝ 2 G (Ici 0) :=
        contDiffOn_const.div (contDiffOn_const.sub (hφ_c2.contDiffOn.mul contDiffOn_const))
          fun h hh ↦ (hden_pos h hh).ne'
      have hG0 : G 0 = y₀ := by
        simp only [G, hφ0, zero_mul, sub_zero, sq]
        exact mul_div_cancel_right₀ y₀ hy₀_pos.ne'
      have hG1 : derivWithin G (Ici 0) 0 = logisticEqRHS y₀ := by
        have hd_den : HasDerivAt (fun h : ℝ ↦ y₀ - φ h * (2 * y₀ - y₀ ^ 2))
            (-(2 * y₀ - y₀ ^ 2)) 0 := by
          have hd_φ : HasDerivAt φ 1 0 := by
            simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ)).neg.exp
          exact ((hasDerivAt_const 0 y₀).fun_sub (hd_φ.mul_const (2 * y₀ - y₀ ^ 2))).congr_deriv
            (by ring)
        have hd_G := ((hasDerivAt_const 0 (y₀ ^ 2)).fun_div hd_den
          (by simpa [hφ0] using hy₀_pos.ne')).congr_deriv (by
          simp only [hφ0, zero_mul, sub_zero]
          have h_eq : (0 - y₀ ^ 2 * -(2 * y₀ - y₀ ^ 2)) / y₀ ^ 2 = 2 * y₀ - y₀ ^ 2 := by
            field_simp [hy₀_pos.ne']; ring
          exact h_eq)
        rw [hd_G.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
        simp [logisticEqRHS_apply]
      refine (isBigO_order_one_of_c2_Ici_zero hG_c2 hG0 hG1).congr' ?_
        (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards with h
      rw [woodKojouharovStep_apply, ite_eq_right hsign]
  simpa only [sub_sub_sub_cancel_right] using hy_taylor.sub hstep_taylor

/-- `woodKojouharovStep` is not accurate of order `2` on `[0, ∞)` for `logisticEqRHS`. -/
theorem not_isOrderAccurateOn_two_woodKojouharovStep :
    ¬ IsOrderAccurateOn 2 logisticEqRHS woodKojouharovStep (Ici 0) := by
  intro hacc
  obtain ⟨h0_eq, hsol⟩ := isGlobalForwardODESol_logisticEqExactSol
  have hloc : ODE.IsLocalForwardODESol logisticEqRHS (Ici 0) (logisticEqExactSol 0) 1
      logisticEqExactSol := by
    rw [h0_eq]; exact hsol.restrict_Icc zero_le_one
  have hacc0 := hacc 1 zero_lt_one logisticEqExactSol hloc 0 ⟨le_rfl, zero_lt_one⟩
  rw [h0_eq] at hacc0
  simp only [zero_add] at hacc0
  have hsol_exp := taylor_two_localForwardODESol_Ici_zero
    (contDiff_logisticEqRHS.contDiffOn.of_le le_top) zero_lt_one hloc ⟨le_rfl, zero_lt_one⟩
  rw [h0_eq, derivWithin_logisticEqRHS (by norm_num)] at hsol_exp
  simp only [zero_add] at hsol_exp
  have hwk_exp : (fun h ↦ woodKojouharovStep h (1 / 2) -
      (1 / 2 + h * logisticEqRHS (1 / 2) + h ^ 2 / 2 * (-(3 / 4 : ℝ)))) =O[𝓝[>] (0 : ℝ)]
      fun h ↦ h ^ 3 := by
    let φ : ℝ → ℝ := fun h ↦ 1 - Real.exp (-h)
    have hφ_c3 : ContDiff ℝ 3 φ := contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)
    have hgt : (fun h ↦ φ h - taylorWithinEval φ 3 univ 0 h) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3 := by
      have h0 := (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hφ_c3).isBigO.mono
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa only [sub_zero] using h0
    have h3term : (fun h : ℝ ↦ (6 : ℝ)⁻¹ * h ^ 3 * iteratedDerivWithin 3 φ univ 0)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3 := by
      refine Asymptotics.IsBigO.of_bound |(6 : ℝ)⁻¹ * iteratedDerivWithin 3 φ univ 0| ?_
      filter_upwards with h
      simp only [Real.norm_eq_abs]
      rw [show (6 : ℝ)⁻¹ * h ^ 3 * iteratedDerivWithin 3 φ univ 0 =
        ((6 : ℝ)⁻¹ * iteratedDerivWithin 3 φ univ 0) * h ^ 3 by ring, abs_mul]
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : deriv φ 0 = 1 := by
      have hd : HasDerivAt φ 1 0 := by
        simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ)).neg.exp
      exact hd.deriv
    have hφ2 : iteratedDeriv 2 φ 0 = -1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd_all : ∀ h : ℝ, deriv φ h = Real.exp (-h) := fun h ↦ by
        have hd : HasDerivAt φ (0 - Real.exp (-h) * (-1)) h :=
          (hasDerivAt_const h (1 : ℝ)).fun_sub (hasDerivAt_id' h).neg.exp
        simpa using hd.deriv
      rw [funext hd_all]
      have h2 : HasDerivAt (fun h : ℝ ↦ Real.exp (-h)) (Real.exp (-0) * (-1)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).neg.exp
      simpa using h2.deriv
    have hφ_big : (fun h ↦ φ h - (h - h ^ 2 / 2)) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3 := by
      refine (hgt.add h3term).congr' (Eventually.of_forall fun h ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul, hφ0, hφ1,
        hφ2, Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat]
      have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [h3f]; ring
    refine (hφ_big.const_mul_left (3 / 4 : ℝ)).congr' (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    have hpos_val : (0 : ℝ) ≤ 2 * (1 / 2) - (1 / 2) ^ 2 := by norm_num
    rw [woodKojouharovStep_apply, ite_eq_left hpos_val]
    simp only [logisticEqRHS_apply]
    dsimp [φ]; ring
  have hdiff := hsol_exp.sub (hacc0.add hwk_exp)
  have hd0 : (-(3 / 2 : ℝ)) = 0 := eq_zero_of_mul_sq_isBigO_cube <| by
    refine hdiff.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [logisticEqRHS_apply]; ring
  norm_num at hd0

end Papers.arxiv_2105_15196
