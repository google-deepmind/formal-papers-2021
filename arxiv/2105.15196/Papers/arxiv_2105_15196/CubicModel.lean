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
import Papers.arxiv_2105_15196.LogisticModel

/-!
# Cubic and Power / Bernoulli Differential Equation Models for Second-Order NSFD Schemes

Formalization of Subsection 4.2 ("The cubic differential equation", including Proposition 2 on
power/Bernoulli ODEs) of Manh Tuan Hoang, *A novel second-order nonstandard finite difference
method for solving one-dimensional autonomous dynamical systems*
(`TuanHM_ver2.tex`, `arXiv:2105.15196v3`).

## Main declarations

* **Cubic differential equation (`y' = y(1 - y^2)`) and Mickens' symmetric scheme**:
  `Papers.«arxiv-2105.15196».cubicEqRHS`,
  `Papers.«arxiv-2105.15196».cubicEqRHS_equilibria_Ici`,
  `Papers.«arxiv-2105.15196».cubicEqRHS_unstable_zero`,
  `Papers.«arxiv-2105.15196».cubicEqRHS_las_one`,
  `Papers.«arxiv-2105.15196».cubicEqNSFDStep`,
  `Papers.«arxiv-2105.15196».expDenominator_cubicEq`,
  `Papers.«arxiv-2105.15196».cubicEqNSFDStep_eq`,
  `Papers.«arxiv-2105.15196».cubicEqNSFDStep_pos_elementaryStable_secondOrder`,
  `Papers.«arxiv-2105.15196».cubicEqPrintedStep`,
  `Papers.«arxiv-2105.15196».not_isElementaryStableOn_cubicEqPrintedStep`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_one_cubicEqPrintedStep`,
  `Papers.«arxiv-2105.15196».cubicEqExpNeg_pos_elementaryStable_orderOne`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_cubicEqExpNeg`,
  `Papers.«arxiv-2105.15196».mickensCubicStep`,
  `Papers.«arxiv-2105.15196».mickensCubicFNeg_notMem_nonposCone`,
  `Papers.«arxiv-2105.15196».isPositivityPreserving_mickensCubicStep`,
  `Papers.«arxiv-2105.15196».mickensCubicExp_pos_elementaryStable_orderOne`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_mickensCubicExp`,
  `Papers.«arxiv-2105.15196».mickensCubicRational_pos_elementaryStable_secondOrder`.
* **Power / Bernoulli ODE (Proposition 2, `y' = ay - by^m`, `a > 0, b > 0, m ≥ 2`)**:
  `Papers.«arxiv-2105.15196».powerBernoulliRHS`,
  `Papers.«arxiv-2105.15196».powerBernoulliStep`,
  `Papers.«arxiv-2105.15196».powerBernoulliStep_eq_iff`,
  `Papers.«arxiv-2105.15196».expDenominator_powerBernoulli`,
  `Papers.«arxiv-2105.15196».powerBernoulliStep_expDenominator_pos_elementaryStable_secondOrder`,
  `Papers.«arxiv-2105.15196».powerBernoulliStep_printed_pos_elementaryStable_orderOne`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_powerBernoulliStep_printed`.

## Source correspondence

* `TuanHM_ver2.tex`, Section 4 (`\label{sec4}`), Subsection 4.2
  (lines 572–631):
  - Cubic ODE `\eqref{eq:20}` (`y' = y(1 - y^2)`) and NSFD schemes `\eqref{eq:21a}`–`\eqref{eq:21b}`
    (lines 573–598): `Papers.«arxiv-2105.15196».cubicEqRHS`,
    `Papers.«arxiv-2105.15196».cubicEqNSFDStep`,
    `Papers.«arxiv-2105.15196».expDenominator_cubicEq`,
    `Papers.«arxiv-2105.15196».cubicEqPrintedStep`.
  - Mickens' symmetric scheme `\eqref{eq:21}`–`\eqref{eq:22}` (lines 600–618):
    `Papers.«arxiv-2105.15196».mickensCubicStep`,
    `Papers.«arxiv-2105.15196».mickensCubicFNeg_notMem_nonposCone`,
    `Papers.«arxiv-2105.15196».mickensCubicExp_pos_elementaryStable_orderOne`,
    `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_mickensCubicExp`,
    `Papers.«arxiv-2105.15196».mickensCubicRational_pos_elementaryStable_secondOrder`.
  - Proposition 2 (lines 622–631) and power/Bernoulli scheme `\eqref{eq:23a}`:
    `Papers.«arxiv-2105.15196».powerBernoulliRHS`,
    `Papers.«arxiv-2105.15196».powerBernoulliStep`,
    `Papers.«arxiv-2105.15196».powerBernoulliStep_eq_iff`,
    `Papers.«arxiv-2105.15196».expDenominator_powerBernoulli`,
    `Papers.«arxiv-2105.15196».powerBernoulliStep_expDenominator_pos_elementaryStable_secondOrder`,
    `Papers.«arxiv-2105.15196».powerBernoulliStep_printed_pos_elementaryStable_orderOne`,
    `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_powerBernoulliStep_printed`.

## Source discrepancies

* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 581, 589, 597), in Subsection 4.2 for
  `y' = y(1 - y^2)`:
  - Line 581 prints `f^-(y) = y^2` instead of `-y^2` (`\in \mathcal{F}^-`); the explicit
    difference equation on line 585 uses `f^-(y) = -y^2`.
  - Solving line 585 (`(y_{n+1} - y_n)/\varphi = y_n + (1/2)y_n^3 - (3/2)y_n^2 y_{n+1}`) for
    `y_{n+1}` yields `((2 + 2\varphi)y_n + \varphi y_n^3)/(2 + 3\varphi y_n^2)`, whereas
    `\eqref{eq:21a}` and `\eqref{eq:21b}` print `(2 + \varphi)y_n` in the numerator. The printed
    scheme `((2 + \varphi)y + \varphi y^3)/(2 + 3\varphi y^2)` has a spurious positive fixed point
    `1/\sqrt{2} \ne 1` and fails both elementary stability and first-order accuracy
    (`not_isElementaryStableOn_cubicEqPrintedStep`,
    `not_isOrderAccurateOn_one_cubicEqPrintedStep`).
  - Because `f'(y) - 2\beta f^-(y) = (1 - 3y^2) - 3(-y^2) = 1`, condition `(H3)` requires
    `\partial_h^2 \varphi(0, y) = 1` (satisfied by Proposition `\ref{Proposition1}`'s
    `\varphi(h) = e^h - 1`), whereas `\varphi(h) = 1 - e^{-h}` in `\eqref{eq:21b}` has
    `\varphi''(0) = -1` and achieves only order `1` (`not_isOrderAccurateOn_two_cubicEqExpNeg`).
* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, line 608 and line 618) for Mickens' symmetric scheme
  `\eqref{eq:21}`–`\eqref{eq:22}`:
  - Line 608 prints `f^+(y) = (1/2)y + (y)^3` instead of `(1/2)y + (1/2)y^3` (as used on line 612).
  - Line 618 states that `\varphi(h) = (1 - e^{-2h})/2` satisfies Theorem `\ref{Maintheorem}` and
    gives second-order accuracy. For `mickensCubicStep \varphi`, second-order accuracy holds if and
    only if `\varphi''(0) = 0`, whereas `\varphi(h) = (1 - e^{-2h})/2` has `\varphi''(0) = -2 \ne 0`
    and is only first-order accurate (`not_isOrderAccurateOn_two_mickensCubicExp`). Choosing a
    denominator with `\varphi'(0) = 1`, `\varphi''(0) = 0`, and `0 < \varphi(h) < 1/2` for `h > 0`,
    such as `\varphi(h) = h / (1 + 4h^2)`, simultaneously satisfies positivity, elementary
    stability, and second-order accuracy (`mickensCubicRational_pos_elementaryStable_secondOrder`).
* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, line 629, Eq. `\eqref{eq:23a}`), for `y' = ay - by^m`
  (`a, b > 0`, `m \ge 2`), `f^-(y) = -by^{m-1}` and `\beta = m/2` give
  `f'(y) - 2\beta f^-(y) = a`, so Proposition `\ref{Proposition1}` yields
  `\varphi(h) = (e^{ah} - 1)/a`, whereas the printed `\varphi(h) = (1 - e^{-ah})/a` satisfies
  `\varphi''(0) = -a \ne a` and is only first-order accurate
  (`not_isOrderAccurateOn_two_powerBernoulliStep_printed`).
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open Filter Function Set Topology
open scoped ContDiff

/-! ### Part 1: Cubic Differential Equation (`\eqref{eq:20}`) and Mickens' Symmetric Scheme -/

/-- Right-hand side `f(y) = y * (1 - y ^ 2)` of the cubic differential equation
`y' = y * (1 - y ^ 2)`. -/
def cubicEqRHS (y : ℝ) : ℝ := y * (1 - y ^ 2)

theorem cubicEqRHS_def (y : ℝ) : cubicEqRHS y = y * (1 - y ^ 2) := rfl
@[simp, grind =] theorem cubicEqRHS_apply (y : ℝ) : cubicEqRHS y = y * (1 - y ^ 2) := rfl

private lemma contDiff_cubicEqRHS : ContDiff ℝ ⊤ cubicEqRHS :=
  contDiff_id.mul (contDiff_const.sub (contDiff_id.pow 2))

private lemma hasDerivAt_cubicEqRHS (y : ℝ) : HasDerivAt cubicEqRHS (1 - 3 * y ^ 2) y := by
  have h : HasDerivAt (fun x : ℝ ↦ x - x ^ 3) (1 - (3 : ℕ) * y ^ (3 - 1)) y :=
    (hasDerivAt_id' y).sub (hasDerivAt_pow 3 y)
  have heq : cubicEqRHS = fun x : ℝ ↦ x - x ^ 3 := funext fun x ↦ by simp [cubicEqRHS_apply]; ring
  rw [heq]
  have h1 : (1 - (3 : ℕ) * y ^ (3 - 1) : ℝ) = 1 - 3 * y ^ 2 := by norm_num
  rwa [h1] at h

private lemma derivWithin_cubicEqRHS {y : ℝ} (hy : y ∈ Ici 0) :
    derivWithin cubicEqRHS (Ici 0) y = 1 - 3 * y ^ 2 :=
  (hasDerivAt_cubicEqRHS y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 y hy)

/-- The equilibrium set of `y' = y * (1 - y ^ 2)` on `[0, ∞)` is `{0, 1}`. -/
theorem cubicEqRHS_equilibria_Ici :
    {y ∈ Ici (0 : ℝ) | cubicEqRHS y = 0} = {0, 1} := by
  ext y
  simp only [mem_Ici, cubicEqRHS_apply, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hy, heq⟩
    rcases mul_eq_zero.mp heq with rfl | hsq
    · exact Or.inl rfl
    · have hfac : (1 - y) * (1 + y) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | hneg
      · exact Or.inr (by linarith)
      · linarith
  · rintro (rfl | rfl) <;> norm_num

private lemma cubicEqRHS_hyperbolic :
    ∀ yStar ∈ Ici (0 : ℝ), cubicEqRHS yStar = 0 → derivWithin cubicEqRHS (Ici 0) yStar ≠ 0 := by
  intro yStar hyStar heq
  have hmem : yStar ∈ ({0, 1} : Set ℝ) := by
    rw [← cubicEqRHS_equilibria_Ici]; exact ⟨hyStar, heq⟩
  rw [derivWithin_cubicEqRHS hyStar]
  rcases hmem with rfl | rfl <;> norm_num

/-- `0` is Lyapunov unstable relative to `[0, ∞)` for `y' = y * (1 - y ^ 2)`. -/
theorem cubicEqRHS_unstable_zero : IsLyapunovUnstableOn cubicEqRHS (Ici 0) 0 :=
  isLyapunovUnstableOn_Ici_of_derivWithin_pos (contDiff_cubicEqRHS.contDiffOn.of_le le_top)
    (by simp) le_rfl (by simp) (by rw [derivWithin_cubicEqRHS le_rfl]; norm_num)

/-- `1` is locally asymptotically stable relative to `[0, ∞)` for `y' = y * (1 - y ^ 2)`. -/
theorem cubicEqRHS_las_one : IsLocallyAsymptoticallyStableOn cubicEqRHS (Ici 0) 1 :=
  isLocallyAsymptoticallyStableOn_Ici_of_derivWithin_neg
    (contDiff_cubicEqRHS.contDiffOn.of_le le_top) (by simp) zero_le_one (by simp)
    (by rw [derivWithin_cubicEqRHS zero_le_one]; norm_num)

private lemma isPosMulNegDecomp_cubicEq :
    IsPosMulNegDecomp cubicEqRHS (fun y ↦ y) (fun y ↦ -y ^ 2) :=
  ⟨contDiffOn_id, (contDiffOn_id.pow 2).neg, id_mem_nonnegCone,
    fun y _ ↦ neg_nonpos.mpr (sq_nonneg y),
    fun y _ ↦ by simp only [cubicEqRHS_apply]; ring⟩

/-- Second-order NSFD step map for `cubicEqRHS` using `fPos y = y`, `fNeg y = -y ^ 2`,
weights `α = -1 / 2`, `β = 3 / 2`, and denominator
`expDenominator cubicEqRHS (fun y ↦ -y ^ 2) (3 / 2)`. -/
noncomputable def cubicEqNSFDStep (h y : ℝ) : ℝ :=
  nsfdStep (fun y ↦ y) (fun y ↦ -y ^ 2)
    (expDenominator cubicEqRHS (fun y ↦ -y ^ 2) (3 / 2)) (-1 / 2) (3 / 2) h y

theorem cubicEqNSFDStep_def (h y : ℝ) :
    cubicEqNSFDStep h y = nsfdStep (fun y ↦ y) (fun y ↦ -y ^ 2)
      (expDenominator cubicEqRHS (fun y ↦ -y ^ 2) (3 / 2)) (-1 / 2) (3 / 2) h y := rfl
@[simp, grind =] theorem cubicEqNSFDStep_apply (h y : ℝ) :
    cubicEqNSFDStep h y = nsfdStep (fun y ↦ y) (fun y ↦ -y ^ 2)
      (expDenominator cubicEqRHS (fun y ↦ -y ^ 2) (3 / 2)) (-1 / 2) (3 / 2) h y := rfl

/-- Closed-form exponential denominator for `cubicEqRHS` on `y ≥ 0`:
`expDenominator cubicEqRHS (fun y ↦ -y ^ 2) (3 / 2) h y = Real.exp h - 1` (independent of `y`). -/
theorem expDenominator_cubicEq (h : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expDenominator cubicEqRHS (fun y ↦ -y ^ 2) (3 / 2) h y = Real.exp h - 1 := by
  have hrate : expDenominatorRate cubicEqRHS (fun y ↦ -y ^ 2) (3 / 2) y = -1 := by
    rw [expDenominatorRate_apply, derivWithin_cubicEqRHS hy]; ring
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  rw [expDenominator_apply, hrate, ite_eq_right hne]
  rw [show -h * -1 = h by ring]; ring

/-- Closed-form explicit update for `cubicEqNSFDStep` on `y ≥ 0`:
`((2 + 2 * φ) * y + φ * y ^ 3) / (2 + 3 * φ * y ^ 2)` where `φ = Real.exp h - 1`. -/
theorem cubicEqNSFDStep_eq (h : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    cubicEqNSFDStep h y =
      ((2 + 2 * (Real.exp h - 1)) * y + (Real.exp h - 1) * y ^ 3) /
        (2 + 3 * (Real.exp h - 1) * y ^ 2) := by
  rw [cubicEqNSFDStep_apply, nsfdStep_apply, expDenominator_cubicEq h hy]
  rw [show (y + (Real.exp h - 1) * y + (Real.exp h - 1) * (-1 / 2) * y * -y ^ 2) =
      ((2 + 2 * (Real.exp h - 1)) * y + (Real.exp h - 1) * y ^ 3) / 2 by ring,
    show (1 - (Real.exp h - 1) * (3 / 2) * -y ^ 2) =
      (2 + 3 * (Real.exp h - 1) * y ^ 2) / 2 by ring]
  field_simp

/-- `cubicEqNSFDStep` is positivity-preserving, elementary stable relative to `[0, ∞)`, and
accurate of order `2` for `y' = y * (1 - y ^ 2)`. -/
theorem cubicEqNSFDStep_pos_elementaryStable_secondOrder :
    IsPositivityPreserving cubicEqNSFDStep ∧
      IsElementaryStableOn cubicEqRHS cubicEqNSFDStep (Ici 0) ∧
      IsOrderAccurateOn 2 cubicEqRHS cubicEqNSFDStep (Ici 0) :=
  nsfdStep_expDenominator_pos_elementaryStable_secondOrder
    (contDiff_cubicEqRHS.contDiffOn.of_le le_top) isPosMulNegDecomp_cubicEq
    cubicEqRHS_hyperbolic (by norm_num) (by norm_num) (by norm_num)

/-- Rational update map `((2 + φ) * y + φ * y ^ 3) / (2 + 3 * φ * y ^ 2)` with
`φ = 1 - Real.exp (-h)`. -/
noncomputable def cubicEqPrintedStep (h y : ℝ) : ℝ :=
  let φ := 1 - Real.exp (-h)
  ((2 + φ) * y + φ * y ^ 3) / (2 + 3 * φ * y ^ 2)

theorem cubicEqPrintedStep_def (h y : ℝ) :
    cubicEqPrintedStep h y =
      let φ := 1 - Real.exp (-h)
      ((2 + φ) * y + φ * y ^ 3) / (2 + 3 * φ * y ^ 2) := rfl
@[simp, grind =] theorem cubicEqPrintedStep_apply (h y : ℝ) :
    cubicEqPrintedStep h y =
      let φ := 1 - Real.exp (-h)
      ((2 + φ) * y + φ * y ^ 3) / (2 + 3 * φ * y ^ 2) := rfl

/-- `cubicEqPrintedStep` is not elementary stable relative to `[0, ∞)` for `cubicEqRHS` because
the equilibrium `1` of `cubicEqRHS` is not a fixed point of `cubicEqPrintedStep h` for `h > 0`. -/
theorem not_isElementaryStableOn_cubicEqPrintedStep :
    ¬ IsElementaryStableOn cubicEqRHS cubicEqPrintedStep (Ici 0) := by
  intro hstab
  have hfp := (hstab 1 zero_lt_one).1
  have h1_mem : (1 : ℝ) ∈ {y ∈ Ici (0 : ℝ) | cubicEqRHS y = 0} := by
    simp [cubicEqRHS_apply]
  rw [← hfp] at h1_mem
  have h1_fp : cubicEqPrintedStep 1 1 = 1 := h1_mem.2
  simp only [cubicEqPrintedStep_apply] at h1_fp
  have hφ_pos : 0 < 1 - Real.exp (-1 : ℝ) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hden_pos : 0 < 2 + 3 * (1 - Real.exp (-1 : ℝ)) * 1 ^ 2 := by linarith
  have hmul := (div_eq_iff hden_pos.ne').mp h1_fp
  linarith

/-- `cubicEqPrintedStep` is not accurate of order `1` on `[0, ∞)` for `cubicEqRHS`. -/
theorem not_isOrderAccurateOn_one_cubicEqPrintedStep :
    ¬ IsOrderAccurateOn 1 cubicEqRHS cubicEqPrintedStep (Ici 0) := by
  intro hacc
  have hsol : ODE.IsLocalForwardODESol cubicEqRHS (Ici 0) 1 1 (fun _ ↦ 1) :=
    ⟨zero_le_one, rfl, fun _ _ ↦ zero_le_one, fun t _ ↦ by
      simpa [cubicEqRHS_apply] using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt⟩
  have hacc0 := hacc 1 zero_lt_one (fun _ ↦ 1) hsol 0 ⟨le_rfl, zero_lt_one⟩
  let φ : ℝ → ℝ := fun h ↦ 1 - Real.exp (-h)
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hden_pos : ∀ h ∈ Ici (0 : ℝ), 0 < 2 + 3 * φ h := fun h (hh : 0 ≤ h) ↦ by
    have : 0 ≤ φ h := by dsimp [φ]; linarith [Real.exp_le_one_iff.mpr (by linarith : -h ≤ 0)]
    linarith
  let G : ℝ → ℝ := fun h ↦ (2 + 2 * φ h) / (2 + 3 * φ h)
  have hG_c2 : ContDiffOn ℝ 2 G (Ici 0) :=
    (contDiffOn_const.add (contDiffOn_const.mul hφ_c2.contDiffOn)).div
      (contDiffOn_const.add (contDiffOn_const.mul hφ_c2.contDiffOn)) fun h hh ↦ (hden_pos h hh).ne'
  have hG0 : G 0 = 1 := by simp [G, hφ0]
  have hG1 : derivWithin G (Ici 0) 0 = -1 / 2 := by
    have hnum : HasDerivAt (fun h : ℝ ↦ 2 + 2 * φ h) 2 0 := by
      have hd_φ : HasDerivAt φ 1 0 := by
        simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ)).neg.exp
      exact ((hasDerivAt_const 0 (2 : ℝ)).add (hd_φ.const_mul 2)).congr_deriv (by ring)
    have hden : HasDerivAt (fun h : ℝ ↦ 2 + 3 * φ h) 3 0 := by
      have hd_φ : HasDerivAt φ 1 0 := by
        simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ)).neg.exp
      exact ((hasDerivAt_const 0 (2 : ℝ)).add (hd_φ.const_mul 3)).congr_deriv (by ring)
    have hq := (hnum.fun_div hden (by simp [hφ0])).congr_deriv (by
      have h1 : 2 + 2 * φ 0 = 2 := by simp [hφ0]
      have h2 : 2 + 3 * φ 0 = 2 := by simp [hφ0]
      change (2 * (2 + 3 * φ 0) - (2 + 2 * φ 0) * 3) / (2 + 3 * φ 0) ^ 2 = -1 / 2
      rw [h1, h2]; norm_num)
    exact hq.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hG_exp := isBigO_order_one_of_c2_Ici_zero hG_c2 hG0 hG1
  have hlin : (fun h : ℝ ↦ (1 / 2 : ℝ) * h) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
    have hdiff := hacc0.add hG_exp
    refine hdiff.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    have hG_eq : cubicEqPrintedStep h 1 = G h := by
      simp only [cubicEqPrintedStep_apply, G, φ]; ring
    rw [hG_eq]; ring
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hlin
  have hlim : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ |C| * h := by
    filter_upwards [hC, self_mem_nhdsWithin] with h hbd (hh : 0 < h)
    have hbd' : |(1 / 2 : ℝ) * h| ≤ C * |h ^ 2| := by simpa only [Real.norm_eq_abs] using hbd
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hh,
      abs_of_pos (sq_pos_of_pos hh)] at hbd'
    have h1 : (1 / 2 : ℝ) * h ≤ (|C| * h) * h := by nlinarith [le_abs_self C, sq_pos_of_pos hh]
    exact (mul_le_mul_iff_left₀ hh).mp h1
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), |C| * h < 1 / 2 := by
    have ht : Tendsto (fun h : ℝ ↦ |C| * h) (𝓝[>] (0 : ℝ)) (𝓝 (|C| * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at ht
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨h, hh1, hh2⟩ := (hlim.and hmem).exists
  linarith

/-- `nsfdStep` for `cubicEqRHS` with `fPos y = y`, `fNeg y = -y ^ 2`, `α = -1 / 2`, `β = 3 / 2`,
and denominator `φ(h, y) = 1 - Real.exp (-h)` is positivity-preserving, elementary stable relative
to `[0, ∞)`, and accurate of order `1` on `[0, ∞)`. -/
theorem cubicEqExpNeg_pos_elementaryStable_orderOne :
    let step := nsfdStep (fun y ↦ y) (fun y ↦ -y ^ 2)
      (fun h _ ↦ 1 - Real.exp (-h)) (-1 / 2) (3 / 2)
    IsPositivityPreserving step ∧
      IsElementaryStableOn cubicEqRHS step (Ici 0) ∧
      IsOrderAccurateOn 1 cubicEqRHS step (Ici 0) := by
  dsimp only
  obtain ⟨hpos, hcont, hc3, h0, hd1, _⟩ := exp_neg_rate_denom_props (r := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ one_pos) contDiffOn_const
  have hφ_eq : (fun h _ : ℝ ↦ 1 - Real.exp (-h)) = fun h _ : ℝ ↦ (1 - Real.exp (-h * 1)) / 1 := by
    ext h y; simp
  rw [hφ_eq]
  refine ⟨isPositivityPreserving_nsfdStep isPosMulNegDecomp_cubicEq.pos_mem_nonnegCone
      isPosMulNegDecomp_cubicEq.neg_mem_nonposCone
      (fun h hh y hy ↦ (hpos h hh y hy).le) (by norm_num) (by norm_num),
    isElementaryStableOn_nsfdStep isPosMulNegDecomp_cubicEq cubicEqRHS_hyperbolic
      (by norm_num) (by norm_num) (by norm_num) hpos hcont (fun h hh yStar hyStar heq hd ↦ ?_),
    isOrderAccurateOn_one_nsfdStep isPosMulNegDecomp_cubicEq (by norm_num) (by norm_num)
      (fun h hh y hy ↦ (hpos h hh y hy).le) (fun y hy ↦ (hc3 y hy).of_le (by norm_num)) h0 hd1⟩
  have hmem : yStar ∈ ({0, 1} : Set ℝ) := by
    rw [← cubicEqRHS_equilibria_Ici]; exact ⟨hyStar, heq⟩
  rcases hmem with rfl | rfl
  · rw [derivWithin_cubicEqRHS le_rfl] at hd; norm_num at hd
  · rw [derivWithin_cubicEqRHS zero_le_one]
    have hnn := hpos h hh 1 zero_le_one
    simp only at hnn ⊢
    nlinarith

/-- `nsfdStep` for `cubicEqRHS` with `fPos y = y`, `fNeg y = -y ^ 2`, `α = -1 / 2`, `β = 3 / 2`,
and denominator `φ(h, y) = 1 - Real.exp (-h)` is not accurate of order `2` on `[0, ∞)`. -/
theorem not_isOrderAccurateOn_two_cubicEqExpNeg :
    ¬ IsOrderAccurateOn 2 cubicEqRHS
      (nsfdStep (fun y ↦ y) (fun y ↦ -y ^ 2)
        (fun h _ ↦ 1 - Real.exp (-h)) (-1 / 2) (3 / 2)) (Ici 0) := by
  intro hacc
  obtain ⟨hpos, _, hc3, h0, hd1, hd2⟩ := exp_neg_rate_denom_props (r := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ one_pos) contDiffOn_const
  have hφ_eq : (fun h _ : ℝ ↦ 1 - Real.exp (-h)) = fun h _ : ℝ ↦ (1 - Real.exp (-h * 1)) / 1 := by
    ext h y; simp
  rw [hφ_eq] at hacc
  have hnec := iteratedDerivWithin_two_eq_of_isOrderAccurateOn_two
    (contDiff_cubicEqRHS.contDiffOn.of_le le_top) (by simp) isPosMulNegDecomp_cubicEq
    (by norm_num) (by norm_num) (fun h hh y hy ↦ (hpos h hh y hy).le) hc3 h0 hd1 hacc
    (y₀ := 2) (by norm_num) (by simp [cubicEqRHS_apply]; norm_num)
  rw [hd2 2 (by norm_num), derivWithin_cubicEqRHS (by norm_num)] at hnec
  norm_num at hnec

/-- Mickens' symmetric NSFD step map for `y' = y * (1 - y ^ 2)` parameterized by a step-size
denominator `φ : ℝ → ℝ`: `((2 + φ h + φ h * y ^ 2) / (2 - φ h + 3 * φ h * y ^ 2)) * y`. -/
noncomputable def mickensCubicStep (φ : ℝ → ℝ) (h y : ℝ) : ℝ :=
  ((2 + φ h + φ h * y ^ 2) / (2 - φ h + 3 * φ h * y ^ 2)) * y

theorem mickensCubicStep_def (φ : ℝ → ℝ) (h y : ℝ) :
    mickensCubicStep φ h y =
      ((2 + φ h + φ h * y ^ 2) / (2 - φ h + 3 * φ h * y ^ 2)) * y := rfl
@[simp, grind =] theorem mickensCubicStep_apply (φ : ℝ → ℝ) (h y : ℝ) :
    mickensCubicStep φ h y =
      ((2 + φ h + φ h * y ^ 2) / (2 - φ h + 3 * φ h * y ^ 2)) * y := rfl

/-- The factor `fun y ↦ 1 / 2 - (3 / 2) * y ^ 2` does not belong to `nonposCone`. -/
theorem mickensCubicFNeg_notMem_nonposCone :
    (fun y : ℝ ↦ 1 / 2 - (3 / 2) * y ^ 2) ∉ nonposCone := by
  intro hmem
  have h0 := hmem 0 le_rfl
  norm_num at h0

/-- Whenever `0 ≤ φ h` and `φ h < 1 / 2` for all `h > 0`, `mickensCubicStep φ` is
positivity-preserving. -/
theorem isPositivityPreserving_mickensCubicStep {φ : ℝ → ℝ}
    (hφ : ∀ h > 0, 0 ≤ φ h ∧ φ h < 1 / 2) :
    IsPositivityPreserving (mickensCubicStep φ) := by
  rw [isPositivityPreserving_iff_step_nonneg]
  intro h hh y hy
  obtain ⟨_, _⟩ := hφ h hh
  have hnum : 0 ≤ 2 + φ h + φ h * y ^ 2 := by positivity
  have hden : 0 < 2 - φ h + 3 * φ h * y ^ 2 := by nlinarith [sq_nonneg y]
  exact mul_nonneg (div_nonneg hnum hden.le) hy

private lemma eq_zero_of_mul_sq_isBigO_cube' {d : ℝ}
    (hquad : (fun h : ℝ ↦ h ^ 2 / 2 * d) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3) : d = 0 := by
  by_contra hd_ne
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hquad
  have hlim : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), |d| / 2 ≤ |C| * h := by
    filter_upwards [hC, self_mem_nhdsWithin] with h hbd (hh : 0 < h)
    have hbd' : |h ^ 2 / 2 * d| ≤ C * |h ^ 3| := by simpa only [Real.norm_eq_abs] using hbd
    have h1 : (|d| / 2) * h ^ 2 ≤ (|C| * h) * h ^ 2 := by
      rw [show h ^ 2 / 2 * d = h ^ 2 * (d / 2) by ring, abs_mul,
        abs_of_pos (sq_pos_of_pos hh), abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
        show h ^ 3 = h * h ^ 2 by ring, abs_mul, abs_of_pos hh,
        abs_of_pos (sq_pos_of_pos hh)] at hbd'
      nlinarith [le_abs_self C, mul_pos hh (sq_pos_of_pos hh)]
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hh)).mp h1
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), |C| * h < |d| / 2 := by
    have ht : Tendsto (fun h : ℝ ↦ |C| * h) (𝓝[>] (0 : ℝ)) (𝓝 (|C| * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at ht
    exact ht.eventually (Iio_mem_nhds (half_pos (abs_pos.mpr hd_ne)))
  obtain ⟨h, hh1, hh2⟩ := (hlim.and hmem).exists
  linarith

private lemma mickensCubicStep_props {φ : ℝ → ℝ}
    (hφ_bd : ∀ h > 0, 0 < φ h ∧ φ h < 1 / 2) (hφ_c3 : ContDiffOn ℝ 3 φ (Ici 0))
    (hφ0 : φ 0 = 0) (hφ1 : derivWithin φ (Ici 0) 0 = 1) :
    IsPositivityPreserving (mickensCubicStep φ) ∧
      IsElementaryStableOn cubicEqRHS (mickensCubicStep φ) (Ici 0) ∧
      IsOrderAccurateOn 1 cubicEqRHS (mickensCubicStep φ) (Ici 0) ∧
      (IsOrderAccurateOn 2 cubicEqRHS (mickensCubicStep φ) (Ici 0) ↔
        iteratedDerivWithin 2 φ (Ici 0) 0 = 0) := by
  have hpos : IsPositivityPreserving (mickensCubicStep φ) :=
    isPositivityPreserving_mickensCubicStep fun h hh ↦ ⟨(hφ_bd h hh).1.le, (hφ_bd h hh).2⟩
  have helem : IsElementaryStableOn cubicEqRHS (mickensCubicStep φ) (Ici 0) := by
    refine isElementaryStableOn_Ici_of_hyperbolic (contDiff_cubicEqRHS.contDiffOn.of_le le_top)
      (by simp) hpos cubicEqRHS_hyperbolic (fun h hh ↦ ?_) (fun h hh yStar hyStar heq ↦ ?_)
    · obtain ⟨hφ_pos, hφ_lt⟩ := hφ_bd h hh
      ext y
      simp only [mem_Ici, IsFixedPt, mickensCubicStep_apply, cubicEqRHS_apply]
      refine ⟨fun ⟨hy, hfp⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hfy⟩ ↦ ⟨hy, ?_⟩⟩
      · have hden : 0 < 2 - φ h + 3 * φ h * y ^ 2 := by nlinarith [sq_nonneg y]
        have heq_mul : (2 + φ h + φ h * y ^ 2) * y = y * (2 - φ h + 3 * φ h * y ^ 2) := by
          have hmul := congrArg (· * (2 - φ h + 3 * φ h * y ^ 2)) hfp
          change ((2 + φ h + φ h * y ^ 2) / (2 - φ h + 3 * φ h * y ^ 2) * y) *
            (2 - φ h + 3 * φ h * y ^ 2) = y * (2 - φ h + 3 * φ h * y ^ 2) at hmul
          rw [mul_assoc, mul_comm y (2 - φ h + 3 * φ h * y ^ 2), ← mul_assoc,
            div_mul_cancel₀ _ hden.ne'] at hmul
          linarith
        have hfac : 2 * φ h * (y * (1 - y ^ 2)) = 0 := by linarith
        exact (mul_eq_zero.mp hfac).resolve_left (by positivity)
      · have hden : 0 < 2 - φ h + 3 * φ h * y ^ 2 := by nlinarith [sq_nonneg y]
        rcases mul_eq_zero.mp hfy with rfl | hsq
        · simp
        · have hy2 : y ^ 2 = 1 := by linarith
          have hden1 : 0 < 2 + 2 * φ h := by linarith
          rw [hy2, show 2 - φ h + 3 * φ h * 1 = 2 + 2 * φ h by ring]
          have hfac : (2 + φ h + φ h * 1) / (2 + 2 * φ h) = 1 := by
            field_simp [hden1.ne']; ring
          have hsimp : (2 + φ h + φ h * 1) / (2 + 2 * φ h) * y = y := by
            rw [hfac, one_mul]
          simpa only [mul_one, show (2 + φ h * 2 : ℝ) = 2 + 2 * φ h by ring] using hsimp
    · obtain ⟨hφ_pos, hφ_lt⟩ := hφ_bd h hh
      have hmem : yStar ∈ ({0, 1} : Set ℝ) := by
        rw [← cubicEqRHS_equilibria_Ici]; exact ⟨hyStar, heq⟩
      have hden_pos : ∀ y : ℝ, 0 < 2 - φ h + 3 * φ h * y ^ 2 := fun y ↦ by nlinarith [sq_nonneg y]
      have hd_all : ∀ y : ℝ,
          HasDerivAt (mickensCubicStep φ h)
            (((2 * φ h * y * (2 - φ h + 3 * φ h * y ^ 2) -
                (2 + φ h + φ h * y ^ 2) * (6 * φ h * y)) /
                (2 - φ h + 3 * φ h * y ^ 2) ^ 2) * y +
              ((2 + φ h + φ h * y ^ 2) / (2 - φ h + 3 * φ h * y ^ 2))) y := fun y ↦ by
        have hnum : HasDerivAt (fun u : ℝ ↦ 2 + φ h + φ h * u ^ 2) (2 * φ h * y) y := by
          have := (hasDerivAt_const y (2 + φ h)).add ((hasDerivAt_pow 2 y).const_mul (φ h))
          convert this using 1; ring
        have hden : HasDerivAt (fun u : ℝ ↦ 2 - φ h + 3 * φ h * u ^ 2) (6 * φ h * y) y := by
          have := (hasDerivAt_const y (2 - φ h)).add ((hasDerivAt_pow 2 y).const_mul (3 * φ h))
          convert this using 1; ring
        exact ((hnum.fun_div hden (hden_pos y).ne').fun_mul (hasDerivAt_id' y)).congr_deriv (by
          simp only [mul_one])
      rcases hmem with rfl | rfl
      · refine ⟨(2 + φ h) / (2 - φ h), ?_, fun hd ↦ ?_, fun _ ↦ ?_⟩
        · simpa using (hd_all 0).hasDerivWithinAt
        · rw [derivWithin_cubicEqRHS le_rfl] at hd; norm_num at hd
        · have hgt : 1 < (2 + φ h) / (2 - φ h) := (one_lt_div (by linarith)).mpr (by linarith)
          exact hgt.trans_le (le_abs_self _)
      · refine ⟨(2 - 2 * φ h) / (2 + 2 * φ h), ?_, fun _ ↦ ?_, fun hd ↦ ?_⟩
        · have h1 := (hd_all 1).hasDerivWithinAt (s := Ici 0)
          refine h1.congr_deriv ?_
          have hden2 : 0 < 2 + 2 * φ h := by linarith
          rw [show (2 - φ h + 3 * φ h * 1 ^ 2 : ℝ) = 2 + 2 * φ h by ring,
            show (2 + φ h + φ h * 1 ^ 2 : ℝ) = 2 + 2 * φ h by ring]
          field_simp [hden2.ne']; ring
        · rw [abs_lt]
          constructor
          · rw [lt_div_iff₀ (by linarith)]; nlinarith
          · rw [div_lt_one (by linarith)]; linarith
        · rw [derivWithin_cubicEqRHS zero_le_one] at hd; norm_num at hd
  have htaylor_step : ∀ y ∈ Ici (0 : ℝ),
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun h ↦ mickensCubicStep φ h y - (y + h * cubicEqRHS y +
          h ^ 2 / 2 * ((iteratedDerivWithin 2 φ (Ici 0) 0 + (1 - 3 * y ^ 2)) *
            cubicEqRHS y)))
        (fun h ↦ h ^ 3) := fun y _ ↦ by
    let D : ℝ → ℝ := fun h ↦ 2 - φ h + 3 * φ h * y ^ 2
    let Q : ℝ → ℝ := fun h ↦ φ h / D h
    let G : ℝ → ℝ := fun h ↦ y + 2 * cubicEqRHS y * Q h
    have hD_pos : ∀ h ∈ Ici (0 : ℝ), 0 < D h := fun h hh ↦ by
      rcases hh.eq_or_lt with rfl | hh_pos
      · simp [D, hφ0]
      · obtain ⟨_, hlt⟩ := hφ_bd h hh_pos
        dsimp [D]; nlinarith [sq_nonneg y]
    have hD_c3 : ContDiffOn ℝ 3 D (Ici 0) :=
      (contDiffOn_const.sub hφ_c3).add ((contDiffOn_const.mul hφ_c3).mul contDiffOn_const)
    have hQ_c3 : ContDiffOn ℝ 3 Q (Ici 0) := hφ_c3.div hD_c3 fun h hh ↦ (hD_pos h hh).ne'
    have hG_c3 : ContDiffOn ℝ 3 G (Ici 0) :=
      contDiffOn_const.add (contDiffOn_const.mul hQ_c3)
    have hu0 : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
    have hφ_diff : DifferentiableOn ℝ φ (Ici 0) := hφ_c3.differentiableOn (by norm_num)
    have hφ_d1_c1 : ContDiffOn ℝ 1 (derivWithin φ (Ici 0)) (Ici 0) :=
      ((contDiffOn_succ_iff_derivWithin hu0).mp (hφ_c3.of_le (by norm_num))).2.2
    have hQ0 : Q 0 = 0 := by simp [Q, D, hφ0]
    have hD_deriv : ∀ h ∈ Ici (0 : ℝ),
        derivWithin D (Ici 0) h = (3 * y ^ 2 - 1) * derivWithin φ (Ici 0) h := fun h hh ↦ by
      have hd_φ : HasDerivWithinAt φ (derivWithin φ (Ici 0) h) (Ici 0) h :=
        (hφ_diff h hh).hasDerivWithinAt
      have hd_D : HasDerivWithinAt D ((3 * y ^ 2 - 1) * derivWithin φ (Ici 0) h) (Ici 0) h := by
        have h1 := ((hasDerivWithinAt_const h (Ici 0) (2 : ℝ)).fun_sub hd_φ).fun_add
          ((hd_φ.const_mul 3).mul_const (y ^ 2))
        exact h1.congr_deriv (by ring)
      exact hd_D.derivWithin (hu0 h hh)
    have hQ_deriv : ∀ h ∈ Ici (0 : ℝ),
        derivWithin Q (Ici 0) h = 2 * derivWithin φ (Ici 0) h / (D h) ^ 2 := fun h hh ↦ by
      have hd_φ : HasDerivWithinAt φ (derivWithin φ (Ici 0) h) (Ici 0) h :=
        (hφ_diff h hh).hasDerivWithinAt
      have hd_D : HasDerivWithinAt D ((3 * y ^ 2 - 1) * derivWithin φ (Ici 0) h) (Ici 0) h := by
        have h1 := ((hasDerivWithinAt_const h (Ici 0) (2 : ℝ)).fun_sub hd_φ).fun_add
          ((hd_φ.const_mul 3).mul_const (y ^ 2))
        exact h1.congr_deriv (by ring)
      have hq := hd_φ.fun_div hd_D (hD_pos h hh).ne'
      rw [hq.derivWithin (hu0 h hh)]
      have hne := (hD_pos h hh).ne'
      field_simp [hne]; dsimp [D]; ring
    have hQ1 : derivWithin Q (Ici 0) 0 = 1 / 2 := by
      rw [hQ_deriv 0 le_rfl, hφ1]; simp [D, hφ0]; norm_num
    have hQ2 : iteratedDerivWithin 2 Q (Ici 0) 0 =
        (iteratedDerivWithin 2 φ (Ici 0) 0 + (1 - 3 * y ^ 2)) / 2 := by
      have h2_eq : iteratedDerivWithin 2 Q (Ici 0) 0 =
          derivWithin (derivWithin Q (Ici 0)) (Ici 0) 0 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rw [h2_eq]
      have heq : EqOn (derivWithin Q (Ici 0)) (fun h ↦ 2 * derivWithin φ (Ici 0) h / (D h) ^ 2)
          (Ici 0) := hQ_deriv
      rw [derivWithin_congr heq (hQ_deriv 0 le_rfl)]
      have hd_φ1 : HasDerivWithinAt (derivWithin φ (Ici 0)) (iteratedDerivWithin 2 φ (Ici 0) 0)
          (Ici 0) 0 := by
        have h2 : iteratedDerivWithin 2 φ (Ici 0) 0 =
            derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
        rw [h2]
        exact (hφ_d1_c1.differentiableOn one_ne_zero 0 le_rfl).hasDerivWithinAt
      have hd_D0 : HasDerivWithinAt D (3 * y ^ 2 - 1) (Ici 0) 0 := by
        have h1 : derivWithin D (Ici 0) 0 = 3 * y ^ 2 - 1 := by
          rw [hD_deriv 0 le_rfl, hφ1, mul_one]
        rw [← h1]
        exact (hD_c3.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt
      have hd_D2 : HasDerivWithinAt (fun h ↦ (D h) ^ 2) (4 * (3 * y ^ 2 - 1)) (Ici 0) 0 := by
        have hsq := (hd_D0.fun_pow 2).congr_deriv (by
          change ((2 : ℕ) : ℝ) * D 0 ^ (2 - 1) * (3 * y ^ 2 - 1) = 4 * (3 * y ^ 2 - 1)
          rw [show D 0 = 2 by simp [D, hφ0]]; norm_num)
        exact hsq
      have hq := (hd_φ1.const_mul 2).fun_div hd_D2 (by
        rw [show D 0 = 2 by simp [D, hφ0]]; norm_num)
      rw [hq.derivWithin (hu0 0 le_rfl)]
      have hD0 : D 0 = 2 := by simp [D, hφ0]
      rw [hD0, hφ1]; ring
    have hG0 : G 0 = y := by simp [G, hQ0]
    have hG1 : iteratedDerivWithin 1 G (Ici 0) 0 = cubicEqRHS y := by
      rw [iteratedDerivWithin_one]
      have hd : HasDerivWithinAt G (cubicEqRHS y) (Ici 0) 0 := by
        have hdQ : HasDerivWithinAt Q (1 / 2) (Ici 0) 0 := by
          rw [← hQ1]; exact (hQ_c3.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt
        exact ((hasDerivWithinAt_const 0 (Ici 0) y).add
          (hdQ.const_mul (2 * cubicEqRHS y))).congr_deriv (by ring)
      exact hd.derivWithin (hu0 0 le_rfl)
    have hG2 : iteratedDerivWithin 2 G (Ici 0) 0 =
        (iteratedDerivWithin 2 φ (Ici 0) 0 + (1 - 3 * y ^ 2)) * cubicEqRHS y := by
      have hG' : G = fun h ↦ y + (2 * cubicEqRHS y) * Q h := rfl
      rw [hG', iteratedDerivWithin_const_add (by norm_num : 0 < 2),
        iteratedDerivWithin_const_mul (le_rfl : (0 : ℝ) ∈ Ici 0) hu0 _
          (hQ_c3.of_le (by norm_num) 0 le_rfl), hQ2]
      ring
    have hgt : (fun h ↦ G h - taylorWithinEval G 3 (Ici 0) 0 h) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ 3 := by
      have h0 := (taylor_isLittleO (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0) hG_c3).isBigO.mono
        (nhdsWithin_mono 0 fun _ hh ↦ (mem_Ioi.mp hh).le)
      simpa only [sub_zero] using h0
    have h3term : (fun h : ℝ ↦ (6 : ℝ)⁻¹ * h ^ 3 * iteratedDerivWithin 3 G (Ici 0) 0)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3 := by
      refine Asymptotics.IsBigO.of_bound |(6 : ℝ)⁻¹ * iteratedDerivWithin 3 G (Ici 0) 0| ?_
      filter_upwards with h
      simp only [Real.norm_eq_abs]
      rw [show (6 : ℝ)⁻¹ * h ^ 3 * iteratedDerivWithin 3 G (Ici 0) 0 =
        ((6 : ℝ)⁻¹ * iteratedDerivWithin 3 G (Ici 0) 0) * h ^ 3 by ring, abs_mul]
    refine (hgt.add h3term).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hG_step : mickensCubicStep φ h y = G h := by
      have hne := (hD_pos h hh.le).ne'
      simp only [mickensCubicStep_apply, G, Q, cubicEqRHS_apply]
      change ((2 + φ h + φ h * y ^ 2) / D h) * y = y + 2 * (y * (1 - y ^ 2)) * (φ h / D h)
      field_simp [hne]; dsimp [D]; ring
    rw [hG_step, taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, hG0, Nat.factorial_one, pow_one,
      hG1, Nat.factorial_two, Nat.cast_ofNat]
    have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [h3f, hG2]; ring
  have hord1 : IsOrderAccurateOn 1 cubicEqRHS (mickensCubicStep φ) (Ici 0) := by
    intro T hT y hy t ht
    have hyt : y t ∈ Ici 0 := hy.mem_domain (Ico_subset_Icc_self ht)
    have hsol := taylor_two_localForwardODESol_Ici_zero
      (contDiff_cubicEqRHS.contDiffOn.of_le le_top) hT hy ht
    have hstep := htaylor_step (y t) hyt
    have hdiff : (fun h ↦ y (t + h) - mickensCubicStep φ h (y t) -
        h ^ 2 / 2 * (-(iteratedDerivWithin 2 φ (Ici 0) 0) * cubicEqRHS (y t))) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ 3 := by
      refine (hsol.sub hstep).congr' (Eventually.of_forall fun h ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      simp only [derivWithin_cubicEqRHS hyt]; ring
    have hcube : (fun h : ℝ ↦ h ^ 3) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
      simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hh.1, one_mul]
      exact pow_le_pow_of_le_one hh.1.le hh.2.le (by norm_num)
    have h2term : (fun h : ℝ ↦
          h ^ 2 / 2 * (-(iteratedDerivWithin 2 φ (Ici 0) 0) * cubicEqRHS (y t)))
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
      let c := -(iteratedDerivWithin 2 φ (Ici 0) 0) * cubicEqRHS (y t) / 2
      refine Asymptotics.IsBigO.of_bound |c| ?_
      filter_upwards with h
      simp only [Real.norm_eq_abs]
      rw [show h ^ 2 / 2 * (-(iteratedDerivWithin 2 φ (Ici 0) 0) * cubicEqRHS (y t)) =
        c * h ^ 2 by dsimp [c]; ring, abs_mul]
    refine ((hdiff.trans hcube).add h2term).congr' (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    ring
  refine ⟨hpos, helem, hord1, ?_⟩
  constructor
  · intro hacc2
    obtain ⟨δ, hδ, y, hy⟩ := exists_localForwardODESol_Ici_zero
      (contDiff_cubicEqRHS.contDiffOn.of_le le_top) (by simp) (y₀ := 2) (by norm_num)
    have hy0_eq : y 0 = 2 := hy.apply_zero
    have hy_sol : ODE.IsLocalForwardODESol cubicEqRHS (Ici 0) (y 0) δ y := by rwa [hy0_eq]
    have hsol := taylor_two_localForwardODESol_Ici_zero
      (contDiff_cubicEqRHS.contDiffOn.of_le le_top) hδ hy_sol ⟨le_rfl, hδ⟩
    have hstep := htaylor_step 2 (by norm_num)
    have hacc0 := hacc2 δ hδ y hy_sol 0 ⟨le_rfl, hδ⟩
    rw [hy0_eq, derivWithin_cubicEqRHS (by norm_num)] at hsol
    rw [hy0_eq] at hacc0
    simp only [zero_add] at hsol hacc0
    have hdiff := (hsol.sub hstep).sub hacc0
    have hd0 : (-(iteratedDerivWithin 2 φ (Ici 0) 0 * 6)) = 0 :=
      eq_zero_of_mul_sq_isBigO_cube' <| by
        refine hdiff.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
        simp [cubicEqRHS_apply]; ring
    exact (mul_eq_zero.mp (neg_eq_zero.mp hd0)).resolve_right (by norm_num)
  · intro hd2 T hT y hy t ht
    have hyt : y t ∈ Ici 0 := hy.mem_domain (Ico_subset_Icc_self ht)
    have hsol := taylor_two_localForwardODESol_Ici_zero
      (contDiff_cubicEqRHS.contDiffOn.of_le le_top) hT hy ht
    have hstep := htaylor_step (y t) hyt
    rw [hd2, zero_add] at hstep
    rw [derivWithin_cubicEqRHS hyt] at hsol
    simpa only [sub_sub_sub_cancel_right] using hsol.sub hstep

/-- With denominator `φ(h) = (1 - Real.exp (-2 * h)) / 2`, `mickensCubicStep φ` is
positivity-preserving, elementary stable relative to `[0, ∞)`, and accurate of order `1` on
`[0, ∞)` for `cubicEqRHS`. -/
theorem mickensCubicExp_pos_elementaryStable_orderOne :
    let φ : ℝ → ℝ := fun h ↦ (1 - Real.exp (-2 * h)) / 2
    IsPositivityPreserving (mickensCubicStep φ) ∧
      IsElementaryStableOn cubicEqRHS (mickensCubicStep φ) (Ici 0) ∧
      IsOrderAccurateOn 1 cubicEqRHS (mickensCubicStep φ) (Ici 0) := by
  dsimp only
  obtain ⟨hpos, _, hc3, _, hd1, _⟩ := exp_neg_rate_denom_props (r := fun _ ↦ (2 : ℝ))
    (fun _ _ ↦ by norm_num) contDiffOn_const
  have hφ_eq : (fun h : ℝ ↦ (1 - Real.exp (-2 * h)) / 2) =
      fun h ↦ (1 - Real.exp (-h * 2)) / 2 := by ext h; ring_nf
  rw [hφ_eq]
  have hprops := mickensCubicStep_props (φ := fun h ↦ (1 - Real.exp (-h * 2)) / 2)
    (fun h hh ↦ ⟨by simpa using hpos h hh 0 le_rfl,
      by linarith [Real.exp_pos (-h * 2)]⟩)
    (by simpa using hc3 0 le_rfl) (by simp) (by simpa using hd1 0 le_rfl)
  exact ⟨hprops.1, hprops.2.1, hprops.2.2.1⟩

/-- With denominator `φ(h) = (1 - Real.exp (-2 * h)) / 2`, `mickensCubicStep φ` is not accurate
of order `2` on `[0, ∞)` for `cubicEqRHS`. -/
theorem not_isOrderAccurateOn_two_mickensCubicExp :
    ¬ IsOrderAccurateOn 2 cubicEqRHS
      (mickensCubicStep (fun h ↦ (1 - Real.exp (-2 * h)) / 2)) (Ici 0) := by
  obtain ⟨hpos, _, hc3, _, hd1, hd2⟩ := exp_neg_rate_denom_props (r := fun _ ↦ (2 : ℝ))
    (fun _ _ ↦ by norm_num) contDiffOn_const
  have hφ_eq : (fun h : ℝ ↦ (1 - Real.exp (-2 * h)) / 2) =
      fun h ↦ (1 - Real.exp (-h * 2)) / 2 := by ext h; ring_nf
  rw [hφ_eq]
  have hprops := mickensCubicStep_props (φ := fun h ↦ (1 - Real.exp (-h * 2)) / 2)
    (fun h hh ↦ ⟨by simpa using hpos h hh 0 le_rfl,
      by linarith [Real.exp_pos (-h * 2)]⟩)
    (by simpa using hc3 0 le_rfl) (by simp) (by simpa using hd1 0 le_rfl)
  rw [hprops.2.2.2]
  have hd2_val := hd2 0 le_rfl
  dsimp at hd2_val
  rw [hd2_val]; norm_num

/-- With rational denominator `φ(h) = h / (1 + 4 * h ^ 2)`, `mickensCubicStep φ` is
positivity-preserving, elementary stable relative to `[0, ∞)`, and accurate of order `2` on
`[0, ∞)` for `cubicEqRHS`. -/
theorem mickensCubicRational_pos_elementaryStable_secondOrder :
    let φ : ℝ → ℝ := fun h ↦ h / (1 + 4 * h ^ 2)
    IsPositivityPreserving (mickensCubicStep φ) ∧
      IsElementaryStableOn cubicEqRHS (mickensCubicStep φ) (Ici 0) ∧
      IsOrderAccurateOn 2 cubicEqRHS (mickensCubicStep φ) (Ici 0) := by
  dsimp only
  let φ : ℝ → ℝ := fun h ↦ h / (1 + 4 * h ^ 2)
  have hden_pos : ∀ h : ℝ, 0 < 1 + 4 * h ^ 2 := fun h ↦ by positivity
  have hφ_c3 : ContDiff ℝ ⊤ φ :=
    contDiff_id.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
      fun h ↦ (hden_pos h).ne'
  have hφ_d1 : deriv φ 0 = 1 := by
    have hnum : HasDerivAt (fun h : ℝ ↦ h) 1 0 := hasDerivAt_id' 0
    have hden : HasDerivAt (fun h : ℝ ↦ 1 + 4 * h ^ 2) 0 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) 1).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4)
      norm_num at h1; exact h1
    exact ((hnum.fun_div hden (by norm_num)).congr_deriv (by norm_num)).deriv
  have hφ_d2 : iteratedDerivWithin 2 φ (Ici 0) 0 = 0 := by
    have hu0 : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu0 (hφ_c3.contDiffAt.of_le (by simp)) le_rfl,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
    have hd_all : ∀ h : ℝ, deriv φ h = (1 - 4 * h ^ 2) / (1 + 4 * h ^ 2) ^ 2 := fun h ↦ by
      have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 h := hasDerivAt_id' h
      have hden : HasDerivAt (fun t : ℝ ↦ 1 + 4 * t ^ 2) (8 * h) h := by
        have h1 := (hasDerivAt_const h (1 : ℝ)).add ((hasDerivAt_pow 2 h).const_mul 4)
        exact h1.congr_deriv (by ring)
      rw [(hnum.fun_div hden (hden_pos h).ne').deriv]
      ring
    rw [funext hd_all]
    have hnum2 : HasDerivAt (fun h : ℝ ↦ 1 - 4 * h ^ 2) 0 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) 1).sub ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4)
      norm_num at h1; exact h1
    have hden2 : HasDerivAt (fun h : ℝ ↦ (1 + 4 * h ^ 2) ^ 2) 0 0 := by
      have hbase : HasDerivAt (fun h : ℝ ↦ 1 + 4 * h ^ 2) 0 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) 1).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4)
        norm_num at h1; exact h1
      simpa using hbase.fun_pow 2
    exact ((hnum2.fun_div hden2 (by norm_num)).congr_deriv (by norm_num)).deriv
  have hprops := mickensCubicStep_props (φ := φ)
    (fun h hh ↦ ⟨div_pos hh (hden_pos h), by
      rw [div_lt_iff₀ (hden_pos h)]
      nlinarith [sq_nonneg (2 * h - 1)]⟩)
    (hφ_c3.contDiffOn.of_le le_top) (by simp [φ])
    (by
      rw [((hφ_c3.differentiable (by simp)) 0).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 0 le_rfl)]
      exact hφ_d1)
  exact ⟨hprops.1, hprops.2.1, hprops.2.2.2.mpr hφ_d2⟩

/-! ### Part 2: General Power / Bernoulli ODE (Proposition 2, `\eqref{eq:23a}`) -/

/-- Right-hand side `f(y) = a * y - b * y ^ m` of the scalar power / Bernoulli differential
equation `y' = a * y - b * y ^ m`. -/
def powerBernoulliRHS (a b : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  a * y - b * y ^ m

theorem powerBernoulliRHS_def (a b : ℝ) (m : ℕ) (y : ℝ) :
    powerBernoulliRHS a b m y = a * y - b * y ^ m := rfl
@[simp, grind =] theorem powerBernoulliRHS_apply (a b : ℝ) (m : ℕ) (y : ℝ) :
    powerBernoulliRHS a b m y = a * y - b * y ^ m := rfl

/-- NSFD step map for `powerBernoulliRHS a b m` parameterized by a denominator `φ : ℝ → ℝ → ℝ`,
with `fPos y = a * y`, `fNeg y = -b * y ^ (m - 1)`, `α = 1 - m / 2`, and `β = m / 2`. -/
noncomputable def powerBernoulliStep (a b : ℝ) (m : ℕ) (φ : ℝ → ℝ → ℝ) (h y : ℝ) : ℝ :=
  nsfdStep (fun y ↦ a * y) (fun y ↦ -b * y ^ (m - 1)) φ (1 - (m : ℝ) / 2) ((m : ℝ) / 2) h y

theorem powerBernoulliStep_def (a b : ℝ) (m : ℕ) (φ : ℝ → ℝ → ℝ) (h y : ℝ) :
    powerBernoulliStep a b m φ h y =
      nsfdStep (fun y ↦ a * y) (fun y ↦ -b * y ^ (m - 1)) φ
        (1 - (m : ℝ) / 2) ((m : ℝ) / 2) h y :=
  rfl
@[simp, grind =] theorem powerBernoulliStep_apply (a b : ℝ) (m : ℕ) (φ : ℝ → ℝ → ℝ) (h y : ℝ) :
    powerBernoulliStep a b m φ h y =
      nsfdStep (fun y ↦ a * y) (fun y ↦ -b * y ^ (m - 1)) φ
        (1 - (m : ℝ) / 2) ((m : ℝ) / 2) h y :=
  rfl

/-- For `0 < φ h y`, `0 ≤ b`, `0 ≤ y`, and `2 ≤ m`, the implicit difference equation
`\eqref{eq:23a}` of Proposition 2 is equivalent to `y₁ = powerBernoulliStep a b m φ h y`. -/
theorem powerBernoulliStep_eq_iff {a b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 2 ≤ m)
    {φ : ℝ → ℝ → ℝ} {h y y₁ : ℝ} (hφ : 0 < φ h y) (hy : 0 ≤ y) :
    (y₁ - y) / φ h y =
        a * y - b * (1 - (m : ℝ) / 2) * y ^ m - b * ((m : ℝ) / 2) * y ^ (m - 1) * y₁ ↔
      y₁ = powerBernoulliStep a b m φ h y := by
  have hmul : y * y ^ (m - 1) = y ^ m := by
    have hm1 : 1 + (m - 1) = m := by omega
    calc y * y ^ (m - 1) = y ^ (1 + (m - 1)) := by rw [pow_add, pow_one]
      _ = y ^ m := by rw [hm1]
  have hrhs :
      a * y - b * (1 - (m : ℝ) / 2) * y ^ m - b * ((m : ℝ) / 2) * y ^ (m - 1) * y₁ =
        nsfdRHSApprox (fun y ↦ a * y) (fun y ↦ -b * y ^ (m - 1))
          (1 - (m : ℝ) / 2) ((m : ℝ) / 2) y y₁ := by
    rw [nsfdRHSApprox_apply, ← hmul]; ring
  rw [hrhs, powerBernoulliStep_apply]
  have hden_pos : 0 < 1 - φ h y * ((m : ℝ) / 2) * (-b * y ^ (m - 1)) := by
    have : 0 ≤ φ h y * ((m : ℝ) / 2) * (b * y ^ (m - 1)) := by positivity
    linarith
  exact nsfdRHSApprox_eq_iff_nsfdStep hφ.ne' hden_pos.ne'

private lemma contDiff_powerBernoulliRHS (a b : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (powerBernoulliRHS a b m) :=
  (contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow m))

private lemma hasDerivAt_powerBernoulliRHS (a b : ℝ) (m : ℕ) (y : ℝ) :
    HasDerivAt (powerBernoulliRHS a b m) (a - b * ((m : ℝ) * y ^ (m - 1))) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ a * x) (a * 1) y := (hasDerivAt_id' y).const_mul a
  have h2 : HasDerivAt (fun x : ℝ ↦ b * x ^ m) (b * ((m : ℝ) * y ^ (m - 1))) y :=
    (hasDerivAt_pow m y).const_mul b
  exact (h1.sub h2).congr_deriv (by ring)

private lemma derivWithin_powerBernoulliRHS (a b : ℝ) (m : ℕ) {y : ℝ} (hy : y ∈ Ici 0) :
    derivWithin (powerBernoulliRHS a b m) (Ici 0) y = a - b * ((m : ℝ) * y ^ (m - 1)) :=
  (hasDerivAt_powerBernoulliRHS a b m y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 y hy)

private lemma isPosMulNegDecomp_powerBernoulli {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {m : ℕ} (hm : 2 ≤ m) :
    IsPosMulNegDecomp (powerBernoulliRHS a b m) (fun y ↦ a * y) (fun y ↦ -b * y ^ (m - 1)) :=
  ⟨contDiffOn_const.mul contDiffOn_id,
    contDiffOn_const.mul (contDiffOn_id.pow (m - 1)),
    fun y (hy : 0 ≤ y) ↦ mul_nonneg ha.le hy,
    fun y (hy : 0 ≤ y) ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (pow_nonneg hy _),
    fun y _ ↦ by
      simp only [powerBernoulliRHS_apply]
      have hm1 : 1 + (m - 1) = m := by omega
      calc a * y - b * y ^ m = a * y - b * (y ^ (1 + (m - 1))) := by rw [hm1]
        _ = a * y + y * (-b * y ^ (m - 1)) := by rw [pow_add, pow_one]; ring⟩

private lemma powerBernoulliRHS_hyperbolic {a b : ℝ} (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) :
    ∀ yStar ∈ Ici (0 : ℝ), powerBernoulliRHS a b m yStar = 0 →
      derivWithin (powerBernoulliRHS a b m) (Ici 0) yStar ≠ 0 := by
  intro yStar hyStar heq
  rw [derivWithin_powerBernoulliRHS a b m hyStar]
  simp only [powerBernoulliRHS_apply] at heq
  rcases hyStar.eq_or_lt with rfl | hy_pos
  · have hpow0 : (0 : ℝ) ^ (m - 1) = 0 := zero_pow (by omega)
    rw [hpow0, mul_zero, mul_zero, sub_zero]
    exact ha.ne'
  · have hpow_eq : b * yStar ^ m = a * yStar := by linarith
    have hm1 : 1 + (m - 1) = m := by omega
    have hpow_fac : yStar * (b * yStar ^ (m - 1)) = yStar * a := by
      calc yStar * (b * yStar ^ (m - 1)) = b * yStar ^ (1 + (m - 1)) := by
            rw [pow_add, pow_one]; ring
        _ = b * yStar ^ m := by rw [hm1]
        _ = a * yStar := hpow_eq
        _ = yStar * a := by ring
    have hby : b * yStar ^ (m - 1) = a := mul_left_cancel₀ hy_pos.ne' hpow_fac
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    rw [show a - b * ((m : ℝ) * yStar ^ (m - 1)) = a - (m : ℝ) * (b * yStar ^ (m - 1)) by ring,
      hby]
    nlinarith

/-- Closed-form exponential denominator for `powerBernoulliRHS a b m`:
`(Real.exp (a * h) - 1) / a` for all `a > 0`, `b : ℝ`, `m : ℕ`, `h : ℝ`, and `y ≥ 0`
(independent of `y`, `b`, and `m`). -/
theorem expDenominator_powerBernoulli {a : ℝ} (ha : 0 < a) (b : ℝ) (m : ℕ)
    (h : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expDenominator (powerBernoulliRHS a b m) (fun y ↦ -b * y ^ (m - 1)) ((m : ℝ) / 2) h y =
      (Real.exp (a * h) - 1) / a := by
  have hrate : expDenominatorRate (powerBernoulliRHS a b m) (fun y ↦ -b * y ^ (m - 1))
      ((m : ℝ) / 2) y = -a := by
    rw [expDenominatorRate_apply, derivWithin_powerBernoulliRHS a b m hy]; ring
  have hne : -a ≠ 0 := neg_ne_zero.mpr ha.ne'
  rw [expDenominator_apply, hrate, ite_eq_right hne, show -h * -a = a * h by ring]
  field_simp [ha.ne']; ring

/-- For any `a > 0`, `b > 0`, and `2 ≤ m`, `powerBernoulliStep a b m` with denominator
`φ(h, y) = (Real.exp (a * h) - 1) / a` is positivity-preserving, elementary stable relative to
`[0, ∞)`, and accurate of order `2` on `[0, ∞)` for `powerBernoulliRHS a b m`. -/
theorem powerBernoulliStep_expDenominator_pos_elementaryStable_secondOrder
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : 2 ≤ m) :
    let φ : ℝ → ℝ → ℝ := fun h _ ↦ (Real.exp (a * h) - 1) / a
    IsPositivityPreserving (powerBernoulliStep a b m φ) ∧
      IsElementaryStableOn (powerBernoulliRHS a b m) (powerBernoulliStep a b m φ) (Ici 0) ∧
      IsOrderAccurateOn 2 (powerBernoulliRHS a b m) (powerBernoulliStep a b m φ) (Ici 0) := by
  dsimp only
  let φ : ℝ → ℝ → ℝ := fun h _ ↦ (Real.exp (a * h) - 1) / a
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmain := nsfdStep_pos_elementaryStable_secondOrder
    (f := powerBernoulliRHS a b m) (fPos := fun y ↦ a * y)
    (fNeg := fun y ↦ -b * y ^ (m - 1)) (φ := φ) (α := 1 - (m : ℝ) / 2) (β := (m : ℝ) / 2)
    ((contDiff_powerBernoulliRHS a b m).contDiffOn.of_le le_top)
    (isPosMulNegDecomp_powerBernoulli ha hb hm) (powerBernoulliRHS_hyperbolic ha hm)
    (by ring) (by linarith) (by positivity)
    (fun h hh _ _ ↦ div_pos (by linarith [Real.one_lt_exp_iff.mpr (mul_pos ha hh)]) ha)
    (fun _ _ ↦ continuousOn_const)
    (fun _ _ ↦ (((contDiffOn_const.mul contDiffOn_id).exp).sub contDiffOn_const).div_const a)
    (fun _ _ ↦ by simp [φ])
    (fun _ _ ↦ by
      have harg : HasDerivAt (fun h : ℝ ↦ a * h) a 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a
      have hsub : HasDerivAt (fun h : ℝ ↦ (Real.exp (a * h) - 1) / a) 1 0 := by
        have h1 : HasDerivAt (fun h : ℝ ↦ Real.exp (a * h) - 1) a 0 := by
          simpa using harg.exp.sub_const 1
        simpa [ha.ne'] using h1.div_const a
      exact hsub.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))
    (fun h hh yStar hyStar _ hd ↦ by
      rw [derivWithin_powerBernoulliRHS a b m hyStar] at hd ⊢
      have hrate : 2 * ((m : ℝ) / 2) * (-b * yStar ^ (m - 1)) -
          (a - b * ((m : ℝ) * yStar ^ (m - 1))) = -a := by ring
      rw [hrate]
      have hpos_φ : 0 < (Real.exp (a * h) - 1) / a :=
        div_pos (by linarith [Real.one_lt_exp_iff.mpr (mul_pos ha hh)]) ha
      exact (mul_neg_of_pos_of_neg hpos_φ (neg_lt_zero.mpr ha)).trans zero_lt_two)
    (fun y hy ↦ by
      rw [derivWithin_powerBernoulliRHS a b m hy]
      have hrate : a - b * ((m : ℝ) * y ^ (m - 1)) -
          2 * ((m : ℝ) / 2) * (-b * y ^ (m - 1)) = a := by ring
      rw [hrate]
      have hu0 : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
      have hcd : ContDiff ℝ ⊤ (fun h : ℝ ↦ (Real.exp (a * h) - 1) / a) :=
        ((contDiff_const.mul contDiff_id).exp.sub contDiff_const).div_const a
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv hu0 (hcd.contDiffAt.of_le (by simp)) le_rfl,
        ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
      have hd_all : ∀ h : ℝ, deriv (fun t : ℝ ↦ (Real.exp (a * t) - 1) / a) h =
          Real.exp (a * h) := fun h ↦ by
        have harg : HasDerivAt (fun t : ℝ ↦ a * t) a h := by
          simpa using (hasDerivAt_id' h).const_mul a
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t) - 1) (Real.exp (a * h) * a) h :=
          harg.exp.sub_const 1
        rw [(h1.div_const a).deriv, mul_div_cancel_right₀ _ ha.ne']
      rw [funext hd_all]
      have h2 : HasDerivAt (fun h : ℝ ↦ Real.exp (a * h)) (Real.exp (a * 0) * a) 0 := by
        have harg : HasDerivAt (fun h : ℝ ↦ a * h) a 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a
        exact harg.exp
      simpa using h2.deriv)
  exact hmain

/-- For any `a > 0`, `b > 0`, and `2 ≤ m`, `powerBernoulliStep a b m` with decaying-exponential
denominator `φ(h, y) = (1 - Real.exp (-a * h)) / a` is positivity-preserving, elementary stable
relative to `[0, ∞)`, and accurate of order `1` on `[0, ∞)` for `powerBernoulliRHS a b m`. -/
theorem powerBernoulliStep_printed_pos_elementaryStable_orderOne
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : 2 ≤ m) :
    let φ : ℝ → ℝ → ℝ := fun h _ ↦ (1 - Real.exp (-a * h)) / a
    IsPositivityPreserving (powerBernoulliStep a b m φ) ∧
      IsElementaryStableOn (powerBernoulliRHS a b m) (powerBernoulliStep a b m φ) (Ici 0) ∧
      IsOrderAccurateOn 1 (powerBernoulliRHS a b m) (powerBernoulliStep a b m φ) (Ici 0) := by
  dsimp only
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hpos, hcont, hc3, h0, hd1, _⟩ := exp_neg_rate_denom_props (r := fun _ ↦ a)
    (fun _ _ ↦ ha) contDiffOn_const
  have hφ_eq : (fun h _ : ℝ ↦ (1 - Real.exp (-a * h)) / a) =
      fun h _ : ℝ ↦ (1 - Real.exp (-h * a)) / a := by
    ext h _; ring_nf
  rw [hφ_eq]
  refine ⟨isPositivityPreserving_nsfdStep
      (isPosMulNegDecomp_powerBernoulli ha hb hm).pos_mem_nonnegCone
      (isPosMulNegDecomp_powerBernoulli ha hb hm).neg_mem_nonposCone
      (fun h hh y hy ↦ (hpos h hh y hy).le) (by linarith) (by positivity),
    isElementaryStableOn_nsfdStep (isPosMulNegDecomp_powerBernoulli ha hb hm)
      (powerBernoulliRHS_hyperbolic ha hm) (by ring) (by linarith) (by positivity)
      hpos hcont (fun h hh yStar hyStar heq hd ↦ ?_),
    isOrderAccurateOn_one_nsfdStep (isPosMulNegDecomp_powerBernoulli ha hb hm) (by ring)
      (by positivity) (fun h hh y hy ↦ (hpos h hh y hy).le)
      (fun y hy ↦ (hc3 y hy).of_le (by norm_num)) h0 hd1⟩
  rw [derivWithin_powerBernoulliRHS a b m hyStar]
  have hrate : 2 * ((m : ℝ) / 2) * (-b * yStar ^ (m - 1)) -
      (a - b * ((m : ℝ) * yStar ^ (m - 1))) = -a := by ring
  rw [hrate]
  have hpos_φ := hpos h hh yStar hyStar
  exact (mul_neg_of_pos_of_neg hpos_φ (neg_lt_zero.mpr ha)).trans zero_lt_two

/-- For any `a > 0`, `b > 0`, and `2 ≤ m`, `powerBernoulliStep a b m` with decaying-exponential
denominator `φ(h, y) = (1 - Real.exp (-a * h)) / a` is not accurate of order `2` on `[0, ∞)` for
`powerBernoulliRHS a b m`. -/
theorem not_isOrderAccurateOn_two_powerBernoulliStep_printed
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsOrderAccurateOn 2 (powerBernoulliRHS a b m)
      (powerBernoulliStep a b m (fun h _ ↦ (1 - Real.exp (-a * h)) / a)) (Ici 0) := by
  intro hacc
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hpos, _, hc3, h0, hd1, hd2⟩ := exp_neg_rate_denom_props (r := fun _ ↦ a)
    (fun _ _ ↦ ha) contDiffOn_const
  have hφ_eq : (fun h _ : ℝ ↦ (1 - Real.exp (-a * h)) / a) =
      fun h _ : ℝ ↦ (1 - Real.exp (-h * a)) / a := by
    ext h _; ring_nf
  rw [hφ_eq] at hacc
  let y₀ : ℝ := min 1 (a / (2 * b))
  have hy₀_pos : 0 < y₀ := lt_min zero_lt_one (by positivity)
  have hy₀_le1 : y₀ ≤ 1 := min_le_left _ _
  have hy₀_leb : y₀ ≤ a / (2 * b) := min_le_right _ _
  have hpow_le : y₀ ^ m ≤ y₀ ^ 2 := pow_le_pow_of_le_one hy₀_pos.le hy₀_le1 hm
  have hby_le : b * y₀ ^ m ≤ (a / 2) * y₀ := by
    calc b * y₀ ^ m ≤ b * y₀ ^ 2 := mul_le_mul_of_nonneg_left hpow_le hb.le
      _ = (b * y₀) * y₀ := by ring
      _ ≤ (b * (a / (2 * b))) * y₀ := by
        gcongr
      _ = (a / 2) * y₀ := by field_simp [hb.ne']
  have hfy₀_ne : powerBernoulliRHS a b m y₀ ≠ 0 := by
    simp only [powerBernoulliRHS_apply]
    linarith [mul_pos (half_pos ha) hy₀_pos]
  have hnec := iteratedDerivWithin_two_eq_of_isOrderAccurateOn_two
    ((contDiff_powerBernoulliRHS a b m).contDiffOn.of_le le_top)
    (by simp [powerBernoulliRHS_apply, zero_pow (by omega : m ≠ 0)])
    (isPosMulNegDecomp_powerBernoulli ha hb hm) (by ring) (by positivity)
    (fun h hh y hy ↦ (hpos h hh y hy).le) hc3 h0 hd1 hacc hy₀_pos.le hfy₀_ne
  rw [hd2 y₀ hy₀_pos.le, derivWithin_powerBernoulliRHS a b m hy₀_pos.le] at hnec
  have hrate : a - b * ((m : ℝ) * y₀ ^ (m - 1)) -
      2 * ((m : ℝ) / 2) * (-b * y₀ ^ (m - 1)) = a := by ring
  rw [hrate] at hnec
  linarith

end Papers.arxiv_2105_15196
