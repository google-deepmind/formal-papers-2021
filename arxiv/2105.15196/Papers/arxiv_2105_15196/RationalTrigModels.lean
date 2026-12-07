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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rational and Trigonometric Benchmark Models for Second-Order NSFD Schemes

Formalization of Subsections 4.3 ("The modified Monod equation") and 4.4 ("The sine equation") of
Manh Tuan Hoang, *A novel second-order nonstandard finite difference method for solving
one-dimensional autonomous dynamical systems*
(`TuanHM_ver2.tex`, `arXiv:2105.15196v3`).

## Main declarations

* **Modified Monod equation** (`Papers.«arxiv-2105.15196».monodRHS`,
  `Papers.«arxiv-2105.15196».monodPosEquilibrium`):
  `Papers.«arxiv-2105.15196».contDiffOn_monodRHS`,
  `Papers.«arxiv-2105.15196».derivWithin_monodRHS`,
  `Papers.«arxiv-2105.15196».equilibria_monodRHS_Ici_zero`,
  `Papers.«arxiv-2105.15196».monodRHS_hyperbolic_on_Ici_zero`,
  `Papers.«arxiv-2105.15196».isLyapunovUnstableOn_monodRHS_zero`,
  `Papers.«arxiv-2105.15196».isLocallyAsymptoticallyStableOn_monodRHS_posEquilibrium`,
  `Papers.«arxiv-2105.15196».monodPos`, `Papers.«arxiv-2105.15196».monodNeg`,
  `Papers.«arxiv-2105.15196».isPosMulNegDecomp_monod`,
  `Papers.«arxiv-2105.15196».monod_implicit_iff_nsfdStep`,
  `Papers.«arxiv-2105.15196».mickensMonodDenom`,
  `Papers.«arxiv-2105.15196».mickensMonodStep`,
  `Papers.«arxiv-2105.15196».isPositivityPreserving_mickensMonodStep`,
  `Papers.«arxiv-2105.15196».isElementaryStableOn_mickensMonodStep`,
  `Papers.«arxiv-2105.15196».isOrderAccurateOn_one_mickensMonodStep`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_mickensMonodStep`,
  `Papers.«arxiv-2105.15196».monodTrueRate`,
  `Papers.«arxiv-2105.15196».derivWithin_monodRHS_sub_two_monodNeg`,
  `Papers.«arxiv-2105.15196».expDenominator_monod_eq`,
  `Papers.«arxiv-2105.15196».monodSecondOrderStep`,
  `Papers.«arxiv-2105.15196».monodSecondOrderStep_pos_elementaryStable_secondOrder`,
  `Papers.«arxiv-2105.15196».monodPrintedRate`,
  `Papers.«arxiv-2105.15196».monodPrintedDenom`,
  `Papers.«arxiv-2105.15196».monodPrintedStep`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_monodPrintedStep`.
* **Sine equation** (`Papers.«arxiv-2105.15196».sineEqRHS`):
  `Papers.«arxiv-2105.15196».contDiff_sineEqRHS`,
  `Papers.«arxiv-2105.15196».isPositivelyInvariant_sineEqRHS_Ici_zero`,
  `Papers.«arxiv-2105.15196».derivWithin_sineEqRHS`,
  `Papers.«arxiv-2105.15196».equilibria_sineEqRHS_Ici_zero`,
  `Papers.«arxiv-2105.15196».infinite_equilibria_sineEqRHS_Ici_zero`,
  `Papers.«arxiv-2105.15196».sineEqRHS_hyperbolic_on_Ici_zero`,
  `Papers.«arxiv-2105.15196».isLyapunovUnstableOn_sineEqRHS_two_mul`,
  `Papers.«arxiv-2105.15196».isLocallyAsymptoticallyStableOn_sineEqRHS_two_mul_add_one`,
  `Papers.«arxiv-2105.15196».sineEqPos`, `Papers.«arxiv-2105.15196».sineEqNeg`,
  `Papers.«arxiv-2105.15196».isPosMulNegDecomp_sineEq`,
  `Papers.«arxiv-2105.15196».sineEq_nsfdStep_zero_one_apply`,
  `Papers.«arxiv-2105.15196».mickensSineDenom`,
  `Papers.«arxiv-2105.15196».mickensSineStep`,
  `Papers.«arxiv-2105.15196».isPositivityPreserving_mickensSineStep`,
  `Papers.«arxiv-2105.15196».isElementaryStableOn_mickensSineStep`,
  `Papers.«arxiv-2105.15196».isOrderAccurateOn_one_mickensSineStep`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_mickensSineStep`,
  `Papers.«arxiv-2105.15196».sineEqTrueRate`,
  `Papers.«arxiv-2105.15196».derivWithin_sineEqRHS_sub_two_sineEqNeg`,
  `Papers.«arxiv-2105.15196».expDenominator_sineEq_eq`,
  `Papers.«arxiv-2105.15196».sineEqSecondOrderStep`,
  `Papers.«arxiv-2105.15196».sineEqSecondOrderStep_pos_elementaryStable_secondOrder`,
  `Papers.«arxiv-2105.15196».sineEqPrintedRate`,
  `Papers.«arxiv-2105.15196».sineEqPrintedDenom`,
  `Papers.«arxiv-2105.15196».sineEqPrintedStep`,
  `Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_sineEqPrintedStep`.

## Source correspondence

* `TuanHM_ver2.tex`, Section 4 (`\label{sec4}`):
  - Subsection 4.3 (lines 632–653, `\eqref{eq:23}`, `\eqref{eq:24}`):
    `Papers.«arxiv-2105.15196».monodRHS`, `Papers.«arxiv-2105.15196».monodPos`,
    `Papers.«arxiv-2105.15196».monodNeg`, `Papers.«arxiv-2105.15196».mickensMonodStep`,
    `Papers.«arxiv-2105.15196».monodSecondOrderStep`,
    `Papers.«arxiv-2105.15196».monodSecondOrderStep_pos_elementaryStable_secondOrder`.
  - Subsection 4.4 (lines 654–679, `\eqref{eq:25a}`, `\eqref{eq:25}`, `\eqref{eq:26}`):
    `Papers.«arxiv-2105.15196».sineEqRHS`, `Papers.«arxiv-2105.15196».sineEqPos`,
    `Papers.«arxiv-2105.15196».sineEqNeg`, `Papers.«arxiv-2105.15196».mickensSineStep`,
    `Papers.«arxiv-2105.15196».sineEqSecondOrderStep`,
    `Papers.«arxiv-2105.15196».sineEqSecondOrderStep_pos_elementaryStable_secondOrder`.

## Source discrepancies

* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, Subsection 4.3, lines 641–653), line 641 cites
  `\eqref{eq:4}` in place of `\eqref{eq:3}`, and line 643 writes
  $f^-(y) = \frac{(\lambda + 1)y}{1 + y}$ without the minus sign needed for
  $f^-(y) = -\frac{(\lambda + 1)y}{1 + y} \in \mathcal{F}^-$ in `\eqref{eq:24}` ($\beta = 1$).
  On lines 646–652, the displayed second-order condition
  $\frac{\partial^2 \varphi}{\partial h^2}(0, y) =
  -\frac{(\lambda + 3) + 4(\lambda + 1)y + 3(\lambda + 1)y^2}{(1 + y)^2}$ (line 647) and the
  denominator $\varphi(h, y) = \frac{1 - e^{-R(y)h}}{R(y)}$ with
  $R(y) = \frac{(\lambda + 1) + 4(\lambda + 1)y + 3(\lambda + 1)y^2}{(1 + y)^2}$ (line 651) do not
  match $f'(y) - 2\beta f^-(y)$ for `\eqref{eq:24}`: since
  $f'(y) = \frac{(\lambda - 1) - 2(\lambda + 1)y - (\lambda + 1)y^2}{(1 + y)^2}$ and
  $-2 f^-(y) = \frac{2(\lambda + 1)y}{1 + y}$, the exact second-order condition is
  $\frac{\partial^2 \varphi}{\partial h^2}(0, y) =
  \frac{(\lambda - 1) + (\lambda + 1)y^2}{(1 + y)^2} > 0$, realized by Proposition 1's denominator
  $\varphi(h, y) = \frac{e^{R_{\mathrm{true}}(y)h} - 1}{R_{\mathrm{true}}(y)}$ with
  $R_{\mathrm{true}}(y) = \frac{(\lambda - 1) + (\lambda + 1)y^2}{(1 + y)^2}$
  (`Papers.«arxiv-2105.15196».monodSecondOrderStep_pos_elementaryStable_secondOrder`), whereas line
  651's denominator fails second-order accuracy for every $\lambda > 1$
  (`Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_monodPrintedStep`).
* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, Subsection 4.4, lines 654–679), note first that
  $y' = \sin(\pi y)$ has infinitely many equilibria $\mathbb{N}$ on $[0, \infty)$
  (`Papers.«arxiv-2105.15196».infinite_equilibria_sineEqRHS_Ici_zero`), all hyperbolic; because the
  explicit decomposition $f^+(y) = \sin(\pi y) + \pi y$, $f^-(y) = -\pi$ is given directly,
  positivity, elementary stability across all equilibria, and second-order accuracy hold without
  the finiteness clause of `(A2)`. Second, on line 673 the displayed second-order condition
  $\frac{\partial^2 \varphi}{\partial h^2}(0, y) = \pi \cos(\pi y) - 2\pi$ has $-2\pi$ in place of
  $-2\beta f^-(y) = -2(-\pi) = +2\pi$, and line 677 sets $\lambda(y) = \pi \cos(\pi y) - 2\pi$
  rather than $-\frac{\partial^2 \varphi}{\partial h^2}(0, y)$. The resulting denominator on
  line 677 satisfies $\frac{\partial^2 \varphi}{\partial h^2}(0, y) = 2\pi - \pi \cos(\pi y)$,
  which differs from $\pi \cos(\pi y) + 2\pi$ whenever $\cos(\pi y) \ne 0$ (for instance at
  $y = 1/3$), so `\eqref{eq:26}` with line 677's denominator is not accurate of order $2$
  (`Papers.«arxiv-2105.15196».not_isOrderAccurateOn_two_sineEqPrintedStep`), whereas Proposition 1's
  denominator
  $\varphi(h, y) = \frac{e^{(\pi \cos(\pi y) + 2\pi)h} - 1}{\pi \cos(\pi y) + 2\pi}$ yields a
  positive, elementary stable, second-order NSFD scheme
  (`Papers.«arxiv-2105.15196».sineEqSecondOrderStep_pos_elementaryStable_secondOrder`).
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open Filter Function Set Topology
open scoped ContDiff

/-! ### 1. Shared Helpers for Exponential Denominator Families -/

private lemma one_sub_exp_neg_mul_div_eq_expDenominator {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    (1 - Real.exp (-r * h)) / r = expDenominator (fun _ ↦ 0) (fun _ ↦ r / 2) 1 h 0 := by
  have hd0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) 0 = 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hrate : expDenominatorRate (fun _ ↦ 0) (fun _ ↦ r / 2) 1 0 = r := by
    rw [expDenominatorRate_apply, hd0]; ring
  rw [expDenominator_apply, hrate, ite_eq_right hr, show -h * r = -r * h by ring]

private lemma one_sub_exp_neg_mul_div_pos {r h : ℝ} (hr : r ≠ 0) (hh : 0 < h) :
    0 < (1 - Real.exp (-r * h)) / r := by
  rw [one_sub_exp_neg_mul_div_eq_expDenominator hr]
  exact expDenominator_pos (fun _ ↦ 0) (fun _ ↦ r / 2) 1 hh 0

private lemma one_sub_exp_neg_mul_div_sub_isBigO {r : ℝ} (hr : r ≠ 0) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ (1 - Real.exp (-r * h)) / r - h) (fun h ↦ h ^ 2) := by
  simpa only [← one_sub_exp_neg_mul_div_eq_expDenominator hr] using
    (isNonstandardDenominator_expDenominator (fun _ ↦ 0) (fun _ ↦ r / 2) 1).isBigO le_rfl

private lemma contDiff_one_sub_exp_neg_mul_div (r : ℝ) :
    ContDiff ℝ ⊤ (fun h ↦ (1 - Real.exp (-r * h)) / r) :=
  (contDiff_const.sub (contDiff_const.mul contDiff_id).exp).div_const r

private lemma derivWithin_one_sub_exp_neg_mul_div_zero {r : ℝ} (hr : r ≠ 0) :
    derivWithin (fun h ↦ (1 - Real.exp (-r * h)) / r) (Ici 0) 0 = 1 := by
  rw [funext (one_sub_exp_neg_mul_div_eq_expDenominator hr)]
  exact derivWithin_expDenominator_zero (fun _ ↦ 0) (fun _ ↦ r / 2) 1 0

private lemma iteratedDerivWithin_two_one_sub_exp_neg_mul_div_zero {r : ℝ} (hr : r ≠ 0) :
    iteratedDerivWithin 2 (fun h ↦ (1 - Real.exp (-r * h)) / r) (Ici 0) 0 = -r := by
  have hd0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) 0 = 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  rw [funext (one_sub_exp_neg_mul_div_eq_expDenominator hr),
    iteratedDerivWithin_two_expDenominator_zero, hd0]
  ring

private lemma isNonstandardDenominator_of_expRate {R : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ h y, φ h y = (1 - Real.exp (-R y * h)) / R y) (hr : ∀ y ∈ Ici 0, R y ≠ 0) :
    IsNonstandardDenominator φ := by
  rw [isNonstandardDenominator_iff]
  exact ⟨fun h hh y hy ↦ by rw [hφ]; exact (one_sub_exp_neg_mul_div_pos (hr y hy) hh).le,
    fun y hy ↦ by simpa only [hφ] using one_sub_exp_neg_mul_div_sub_isBigO (hr y hy)⟩

private lemma isOrderAccurateOn_one_nsfdStep_of_expRate {f fPos fNeg R : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {α β : ℝ} (hdec : IsPosMulNegDecomp f fPos fNeg) (hαβ : α + β = 1) (hβ : 0 ≤ β)
    (hφ : ∀ h y, φ h y = (1 - Real.exp (-R y * h)) / R y) (hr : ∀ y ∈ Ici 0, R y ≠ 0) :
    IsOrderAccurateOn 1 f (nsfdStep fPos fNeg φ α β) (Ici 0) :=
  isOrderAccurateOn_one_nsfdStep hdec hαβ hβ
    (fun h hh y hy ↦ by rw [hφ]; exact (one_sub_exp_neg_mul_div_pos (hr y hy) hh).le)
    (fun y _ ↦ ((contDiff_one_sub_exp_neg_mul_div (R y)).contDiffOn.of_le le_top).congr
      fun h _ ↦ hφ h y)
    (fun y _ ↦ by simp [hφ])
    (fun y hy ↦ by
      rw [show (fun h ↦ φ h y) = fun h ↦ (1 - Real.exp (-R y * h)) / R y from funext fun h ↦ hφ h y]
      exact derivWithin_one_sub_exp_neg_mul_div_zero (hr y hy))

private lemma not_isOrderAccurateOn_two_nsfdStep_of_expRate {f fPos fNeg R : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {α β y₀ : ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (hf0 : 0 ≤ f 0)
    (hdec : IsPosMulNegDecomp f fPos fNeg) (hαβ : α + β = 1) (hβ : 0 ≤ β)
    (hφ : ∀ h y, φ h y = (1 - Real.exp (-R y * h)) / R y) (hr : ∀ y ∈ Ici 0, R y ≠ 0)
    (hy₀ : y₀ ∈ Ici 0) (hfy₀ : f y₀ ≠ 0)
    (hne : -R y₀ ≠ derivWithin f (Ici 0) y₀ - 2 * β * fNeg y₀) :
    ¬ IsOrderAccurateOn 2 f (nsfdStep fPos fNeg φ α β) (Ici 0) := fun hacc ↦ by
  have hd2 := iteratedDerivWithin_two_eq_of_isOrderAccurateOn_two (φ := φ) hf hf0 hdec hαβ hβ
    (fun h hh y hy ↦ by rw [hφ]; exact (one_sub_exp_neg_mul_div_pos (hr y hy) hh).le)
    (fun y _ ↦ ((contDiff_one_sub_exp_neg_mul_div (R y)).contDiffOn.of_le le_top).congr
      fun h _ ↦ hφ h y)
    (fun y _ ↦ by simp [hφ])
    (fun y hy ↦ by
      rw [show (fun h ↦ φ h y) = fun h ↦ (1 - Real.exp (-R y * h)) / R y from funext fun h ↦ hφ h y]
      exact derivWithin_one_sub_exp_neg_mul_div_zero (hr y hy))
    hacc hy₀ hfy₀
  rw [show (fun h ↦ φ h y₀) = fun h ↦ (1 - Real.exp (-R y₀ * h)) / R y₀ from
      funext fun h ↦ hφ h y₀,
    iteratedDerivWithin_two_one_sub_exp_neg_mul_div_zero (hr y₀ hy₀)] at hd2
  exact hne hd2

private lemma isElementaryStableOn_nsfdStep_of_expRate {f fPos fNeg R : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hdec : IsPosMulNegDecomp f fPos fNeg)
    (hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0)
    (hφ : ∀ h y, φ h y = (1 - Real.exp (-R y * h)) / R y)
    (hr_ne : ∀ y ∈ Ici 0, R y ≠ 0) (hr_cont : ContinuousOn R (Ici 0))
    (hrate_pos : ∀ y ∈ Ici 0, 0 < derivWithin f (Ici 0) y - 2 * fNeg y) :
    IsElementaryStableOn f (nsfdStep fPos fNeg φ 0 1) (Ici 0) := by
  have hφ_pos : ∀ h > 0, ∀ y ∈ Ici 0, 0 < φ h y := fun h hh y hy ↦ by
    rw [hφ]; exact one_sub_exp_neg_mul_div_pos (hr_ne y hy) hh
  have hφ_cont : ∀ h > 0, ContinuousOn (φ h) (Ici 0) := fun h _ ↦
    ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
      (hr_cont.neg.mul continuousOn_const))).div hr_cont hr_ne).congr fun y _ ↦ hφ h y
  refine isElementaryStableOn_nsfdStep hdec hhyp (by norm_num) le_rfl zero_le_one hφ_pos hφ_cont
    fun h hh yStar hyStar _ _ ↦ ?_
  have hneg : 2 * 1 * fNeg yStar - derivWithin f (Ici 0) yStar < 0 := by
    linarith [hrate_pos yStar hyStar]
  exact (mul_neg_of_pos_of_neg (hφ_pos h hh yStar hyStar) hneg).trans zero_lt_two

private lemma nsfdStep_pos_elementaryStable_firstOrder_of_expRate {f fPos fNeg R : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} (hdec : IsPosMulNegDecomp f fPos fNeg)
    (hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0)
    (hφ : ∀ h y, φ h y = (1 - Real.exp (-R y * h)) / R y)
    (hr_ne : ∀ y ∈ Ici 0, R y ≠ 0) (hr_cont : ContinuousOn R (Ici 0))
    (hrate_pos : ∀ y ∈ Ici 0, 0 < derivWithin f (Ici 0) y - 2 * fNeg y) :
    IsPositivityPreserving (nsfdStep fPos fNeg φ 0 1) ∧
      IsElementaryStableOn f (nsfdStep fPos fNeg φ 0 1) (Ici 0) ∧
      IsOrderAccurateOn 1 f (nsfdStep fPos fNeg φ 0 1) (Ici 0) :=
  ⟨isPositivityPreserving_nsfdStep hdec.pos_mem_nonnegCone hdec.neg_mem_nonposCone
      (fun _ hh _ hy ↦ (isNonstandardDenominator_of_expRate hφ hr_ne).nonneg hh hy)
      le_rfl zero_le_one,
    isElementaryStableOn_nsfdStep_of_expRate hdec hhyp hφ hr_ne hr_cont hrate_pos,
    isOrderAccurateOn_one_nsfdStep_of_expRate hdec (by norm_num) zero_le_one hφ hr_ne⟩

/-! ### 2. Subsection 4.3: The Modified Monod Equation -/

/-- Right-hand side `((lam - 1) * y - (lam + 1) * y ^ 2) / (1 + y)` of the modified Monod equation.
-/
noncomputable def monodRHS (lam y : ℝ) : ℝ := ((lam - 1) * y - (lam + 1) * y ^ 2) / (1 + y)
theorem monodRHS_def (lam y : ℝ) :
    monodRHS lam y = ((lam - 1) * y - (lam + 1) * y ^ 2) / (1 + y) := rfl
@[simp, grind =] theorem monodRHS_apply (lam y : ℝ) :
    monodRHS lam y = ((lam - 1) * y - (lam + 1) * y ^ 2) / (1 + y) := rfl

/-- The origin `0` is an equilibrium of `monodRHS lam`. -/
theorem monodRHS_zero (lam : ℝ) : monodRHS lam 0 = 0 := by simp

/-- The positive equilibrium `(lam - 1) / (lam + 1)` of the modified Monod equation (`1 < lam`). -/
noncomputable def monodPosEquilibrium (lam : ℝ) : ℝ := (lam - 1) / (lam + 1)
theorem monodPosEquilibrium_def (lam : ℝ) :
    monodPosEquilibrium lam = (lam - 1) / (lam + 1) := rfl
@[simp, grind =] theorem monodPosEquilibrium_apply (lam : ℝ) :
    monodPosEquilibrium lam = (lam - 1) / (lam + 1) := rfl

/-- For `1 < lam`, `monodPosEquilibrium lam` is strictly positive. -/
theorem monodPosEquilibrium_pos {lam : ℝ} (hlam : 1 < lam) : 0 < monodPosEquilibrium lam := by
  rw [monodPosEquilibrium_apply]; exact div_pos (by linarith) (by linarith)

/-- `monodRHS lam` is smooth (`C^∞`) on `[0, ∞)` because `1 + y > 0` for `y ≥ 0`. -/
theorem contDiffOn_monodRHS (lam : ℝ) : ContDiffOn ℝ ⊤ (monodRHS lam) (Ici 0) :=
  ((contDiffOn_const.mul contDiffOn_id).sub (contDiffOn_const.mul (contDiffOn_id.pow 2))).div
    (contDiffOn_const.add contDiffOn_id) fun _ (hy : 0 ≤ _) ↦ by linarith

/-- Explicit derivative of `monodRHS lam` within `[0, ∞)` at any `y ∈ [0, ∞)`. -/
theorem hasDerivWithinAt_monodRHS (lam : ℝ) {y : ℝ} (hy : y ∈ Ici 0) :
    HasDerivWithinAt (monodRHS lam)
      (((lam - 1) - 2 * (lam + 1) * y - (lam + 1) * y ^ 2) / (1 + y) ^ 2) (Ici 0) y := by
  have h1y : 1 + y ≠ 0 := by have hy0 : 0 ≤ y := hy; linarith
  have h1 : HasDerivAt (fun z : ℝ ↦ (lam - 1) * z) (lam - 1) y := by
    simpa using (hasDerivAt_id' y).const_mul (lam - 1)
  have h2 : HasDerivAt (fun z : ℝ ↦ (lam + 1) * z ^ 2) (2 * (lam + 1) * y) y := by
    convert (hasDerivAt_pow 2 y).const_mul (lam + 1) using 1; ring
  have hden : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id' y)
  refine ((h1.fun_sub h2).fun_div hden h1y).hasDerivWithinAt.congr_deriv ?_
  congr 1; ring

/-- Right-derivative formula for `monodRHS lam` on `[0, ∞)`. -/
theorem derivWithin_monodRHS (lam : ℝ) {y : ℝ} (hy : y ∈ Ici 0) :
    derivWithin (monodRHS lam) (Ici 0) y =
      ((lam - 1) - 2 * (lam + 1) * y - (lam + 1) * y ^ 2) / (1 + y) ^ 2 :=
  (hasDerivWithinAt_monodRHS lam hy).derivWithin (uniqueDiffOn_Ici 0 y hy)

/-- Linearized growth rate `derivWithin (monodRHS lam) (Ici 0) 0 = lam - 1` at the origin. -/
theorem derivWithin_monodRHS_zero (lam : ℝ) : derivWithin (monodRHS lam) (Ici 0) 0 = lam - 1 := by
  rw [derivWithin_monodRHS lam (le_rfl : (0 : ℝ) ∈ Ici 0)]; ring

/-- Linearized decay rate `-(lam ^ 2 - 1) / (2 * lam)` at `monodPosEquilibrium lam` (`1 < lam`). -/
theorem derivWithin_monodRHS_posEquilibrium {lam : ℝ} (hlam : 1 < lam) :
    derivWithin (monodRHS lam) (Ici 0) (monodPosEquilibrium lam) = -(lam ^ 2 - 1) / (2 * lam) := by
  have hy : monodPosEquilibrium lam ∈ Ici (0 : ℝ) := (monodPosEquilibrium_pos hlam).le
  have hlam1 : lam + 1 ≠ 0 := by linarith
  have hlam0 : lam ≠ 0 := by linarith
  rw [derivWithin_monodRHS lam hy, monodPosEquilibrium_apply,
    show 1 + (lam - 1) / (lam + 1) = 2 * lam / (lam + 1) by field_simp [hlam1]; ring]
  field_simp [hlam1, hlam0]; ring

/-- For `1 < lam`, the equilibrium set of `monodRHS lam` on `[0, ∞)` is `{0, (lam - 1)/(lam + 1)}`.
-/
theorem equilibria_monodRHS_Ici_zero {lam : ℝ} (hlam : 1 < lam) :
    {y ∈ Ici 0 | monodRHS lam y = 0} = {0, monodPosEquilibrium lam} := by
  ext y
  simp only [mem_Ici, monodRHS_apply, mem_insert_iff, mem_singleton_iff,
    monodPosEquilibrium_apply, mem_ofPred_eq]
  have hlam1 : 0 < lam + 1 := by linarith
  refine ⟨fun ⟨hy, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hnum : (lam - 1) * y - (lam + 1) * y ^ 2 = 0 :=
      (div_eq_zero_iff.mp heq).resolve_right (by linarith)
    rcases mul_eq_zero.mp (show y * ((lam - 1) - (lam + 1) * y) = 0 by linarith) with rfl | hlin
    · exact Or.inl rfl
    · exact Or.inr ((eq_div_iff hlam1.ne').mpr (by linarith))
  · rcases h with rfl | rfl
    · simp
    · refine ⟨div_nonneg (by linarith) hlam1.le, ?_⟩
      rw [show (lam - 1) * ((lam - 1) / (lam + 1)) - (lam + 1) * ((lam - 1) / (lam + 1)) ^ 2 = 0 by
        field_simp [hlam1.ne']; ring, zero_div]

/-- For `1 < lam`, every equilibrium of `monodRHS lam` in `[0, ∞)` is hyperbolic. -/
theorem monodRHS_hyperbolic_on_Ici_zero {lam : ℝ} (hlam : 1 < lam) :
    ∀ yStar ∈ Ici 0, monodRHS lam yStar = 0 → derivWithin (monodRHS lam) (Ici 0) yStar ≠ 0 := by
  intro yStar hyStar heq
  have hmem : yStar ∈ {y ∈ Ici 0 | monodRHS lam y = 0} := ⟨hyStar, heq⟩
  rw [equilibria_monodRHS_Ici_zero hlam] at hmem
  rcases hmem with rfl | rfl
  · rw [derivWithin_monodRHS_zero]; linarith
  · rw [derivWithin_monodRHS_posEquilibrium hlam]
    exact (div_neg_of_neg_of_pos (by nlinarith) (by linarith)).ne

/-- For `1 < lam`, the origin `0` is Lyapunov unstable relative to `[0, ∞)` for `monodRHS lam`. -/
theorem isLyapunovUnstableOn_monodRHS_zero {lam : ℝ} (hlam : 1 < lam) :
    IsLyapunovUnstableOn (monodRHS lam) (Ici 0) 0 :=
  isLyapunovUnstableOn_Ici_of_derivWithin_pos ((contDiffOn_monodRHS lam).of_le le_top) (by simp)
    le_rfl (monodRHS_zero lam) (by rw [derivWithin_monodRHS_zero]; linarith)

/-- For `1 < lam`, `monodPosEquilibrium lam` is locally asymptotically stable relative to `[0, ∞)`.
-/
theorem isLocallyAsymptoticallyStableOn_monodRHS_posEquilibrium {lam : ℝ} (hlam : 1 < lam) :
    IsLocallyAsymptoticallyStableOn (monodRHS lam) (Ici 0) (monodPosEquilibrium lam) := by
  have hy : monodPosEquilibrium lam ∈ Ici (0 : ℝ) := (monodPosEquilibrium_pos hlam).le
  have hmem : monodPosEquilibrium lam ∈ ({0, monodPosEquilibrium lam} : Set ℝ) := Or.inr rfl
  rw [← equilibria_monodRHS_Ici_zero hlam] at hmem
  refine isLocallyAsymptoticallyStableOn_Ici_of_derivWithin_neg
    ((contDiffOn_monodRHS lam).of_le le_top) (by simp) hy hmem.2 ?_
  rw [derivWithin_monodRHS_posEquilibrium hlam]
  exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)

/-- Nonnegative part `(lam - 1) * y / (1 + y)` of the modified Monod decomposition. -/
noncomputable def monodPos (lam y : ℝ) : ℝ := (lam - 1) * y / (1 + y)
theorem monodPos_def (lam y : ℝ) : monodPos lam y = (lam - 1) * y / (1 + y) := rfl
@[simp, grind =] theorem monodPos_apply (lam y : ℝ) :
    monodPos lam y = (lam - 1) * y / (1 + y) := rfl

/-- Nonpositive factor `-(lam + 1) * y / (1 + y)` of the modified Monod decomposition. -/
noncomputable def monodNeg (lam y : ℝ) : ℝ := -(lam + 1) * y / (1 + y)
theorem monodNeg_def (lam y : ℝ) : monodNeg lam y = -(lam + 1) * y / (1 + y) := rfl
@[simp, grind =] theorem monodNeg_apply (lam y : ℝ) :
    monodNeg lam y = -(lam + 1) * y / (1 + y) := rfl

/-- For `1 ≤ lam`, `(monodPos lam, monodNeg lam)` is a `C¹` multiplicative-negative representation
of `monodRHS lam` on `[0, ∞)`. -/
theorem isPosMulNegDecomp_monod {lam : ℝ} (hlam : 1 ≤ lam) :
    IsPosMulNegDecomp (monodRHS lam) (monodPos lam) (monodNeg lam) := by
  rw [isPosMulNegDecomp_iff, mem_nonnegCone_iff, mem_nonposCone_iff]
  have hden : ContDiffOn ℝ 1 (fun y : ℝ ↦ 1 + y) (Ici 0) := contDiffOn_const.add contDiffOn_id
  refine ⟨(contDiffOn_const.mul contDiffOn_id).div hden fun _ (hy : 0 ≤ _) ↦ by linarith,
    (contDiffOn_const.mul contDiffOn_id).div hden fun _ (hy : 0 ≤ _) ↦ by linarith,
    fun y (hy : 0 ≤ y) ↦ div_nonneg (mul_nonneg (by linarith) hy) (by linarith),
    fun y (hy : 0 ≤ y) ↦ div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy) (by linarith),
    fun y (hy : 0 ≤ y) ↦ ?_⟩
  simp only [monodRHS_apply, monodPos_apply, monodNeg_apply]
  field_simp [show 1 + y ≠ 0 by linarith]; ring

/-- `nsfdRHSApprox (monodPos lam) (monodNeg lam) 0 1 y y₁` equals the bilinear approximation
`((lam - 1) - (1 + lam) * y₁) * y / (1 + y)`. -/
theorem monod_nsfdRHSApprox_eq (lam y y₁ : ℝ) :
    nsfdRHSApprox (monodPos lam) (monodNeg lam) 0 1 y y₁ =
      ((lam - 1) - (1 + lam) * y₁) * y / (1 + y) := by
  rw [nsfdRHSApprox_apply, monodPos_apply, monodNeg_apply]; ring

/-- Equivalence between the implicit difference equation
`(y₁ - y) / φ h y = ((lam - 1) - (1 + lam) * y₁) * y / (1 + y)` and the explicit step map
`nsfdStep (monodPos lam) (monodNeg lam) φ 0 1` for any positive denominator `φ h y > 0` on
`[0, ∞)`. -/
theorem monod_implicit_iff_nsfdStep {lam : ℝ} (hlam : 1 ≤ lam) {φ : ℝ → ℝ → ℝ} {h y : ℝ}
    (hφ : 0 < φ h y) (hy : y ∈ Ici 0) (y₁ : ℝ) :
    (y₁ - y) / φ h y = ((lam - 1) - (1 + lam) * y₁) * y / (1 + y) ↔
      y₁ = nsfdStep (monodPos lam) (monodNeg lam) φ 0 1 h y := by
  have hle := one_le_nsfdStep_denom hφ.le zero_le_one
    (isPosMulNegDecomp_monod hlam).neg_mem_nonposCone hy
  rw [← monod_nsfdRHSApprox_eq]
  exact nsfdRHSApprox_eq_iff_nsfdStep hφ.ne' (by linarith)

/-- Cleared-fraction formula for `nsfdStep (monodPos lam) (monodNeg lam) φ 0 1 h y` on `[0, ∞)`. -/
theorem monod_nsfdStep_eq_div (lam : ℝ) (φ : ℝ → ℝ → ℝ) (h : ℝ) {y : ℝ} (hy : y ∈ Ici 0) :
    nsfdStep (monodPos lam) (monodNeg lam) φ 0 1 h y =
      (1 + y + φ h y * (lam - 1)) * y / (1 + (1 + φ h y * (lam + 1)) * y) := by
  have h1y : 1 + y ≠ 0 := by have hy0 : 0 ≤ y := hy; linarith
  simp only [nsfdStep_apply, monodPos_apply, monodNeg_apply]
  field_simp [h1y]; ring

/-- Mickens' step-only denominator `(1 - Real.exp (-(lam - 1) * h)) / (lam - 1)` for the modified
Monod equation. -/
noncomputable def mickensMonodDenom (lam h _y : ℝ) : ℝ :=
  (1 - Real.exp (-(lam - 1) * h)) / (lam - 1)
theorem mickensMonodDenom_def (lam h y : ℝ) :
    mickensMonodDenom lam h y = (1 - Real.exp (-(lam - 1) * h)) / (lam - 1) := rfl
@[simp, grind =] theorem mickensMonodDenom_apply (lam h y : ℝ) :
    mickensMonodDenom lam h y = (1 - Real.exp (-(lam - 1) * h)) / (lam - 1) := rfl

/-- Explicit one-step map of Mickens' NSFD scheme for the modified Monod equation. -/
noncomputable def mickensMonodStep (lam h y : ℝ) : ℝ :=
  nsfdStep (monodPos lam) (monodNeg lam) (mickensMonodDenom lam) 0 1 h y
theorem mickensMonodStep_def (lam h y : ℝ) :
    mickensMonodStep lam h y =
      nsfdStep (monodPos lam) (monodNeg lam) (mickensMonodDenom lam) 0 1 h y := rfl
@[simp, grind =] theorem mickensMonodStep_apply (lam h y : ℝ) :
    mickensMonodStep lam h y =
      nsfdStep (monodPos lam) (monodNeg lam) (mickensMonodDenom lam) 0 1 h y := rfl

/-- For `1 < lam`, `mickensMonodDenom lam` is a nonstandard denominator function. -/
theorem isNonstandardDenominator_mickensMonodDenom {lam : ℝ} (hlam : 1 < lam) :
    IsNonstandardDenominator (mickensMonodDenom lam) :=
  isNonstandardDenominator_of_expRate (R := fun _ ↦ lam - 1) (fun _ _ ↦ rfl) fun _ _ ↦ by linarith

/-- Equivalence between Mickens' implicit Monod discretization and `mickensMonodStep lam`. -/
theorem mickensMonod_implicit_iff {lam : ℝ} (hlam : 1 < lam) {h y : ℝ} (hh : 0 < h)
    (hy : y ∈ Ici 0) (y₁ : ℝ) :
    (y₁ - y) / mickensMonodDenom lam h y = ((lam - 1) - (1 + lam) * y₁) * y / (1 + y) ↔
      y₁ = mickensMonodStep lam h y :=
  monod_implicit_iff_nsfdStep (φ := mickensMonodDenom lam) hlam.le
    (one_sub_exp_neg_mul_div_pos (by linarith) hh) hy y₁

/-- For `1 < lam`, Mickens' Monod scheme `mickensMonodStep lam` is positivity-preserving. -/
theorem isPositivityPreserving_mickensMonodStep {lam : ℝ} (hlam : 1 < lam) :
    IsPositivityPreserving (mickensMonodStep lam) := by
  have hdec := isPosMulNegDecomp_monod hlam.le
  exact isPositivityPreserving_nsfdStep hdec.pos_mem_nonnegCone hdec.neg_mem_nonposCone
    (fun _ hh _ hy ↦ (isNonstandardDenominator_mickensMonodDenom hlam).nonneg hh hy)
    le_rfl zero_le_one

/-- Exact positive rate `((lam - 1) + (lam + 1) * y ^ 2) / (1 + y) ^ 2` equal to
`derivWithin (monodRHS lam) (Ici 0) y - 2 * monodNeg lam y`. -/
noncomputable def monodTrueRate (lam y : ℝ) : ℝ := ((lam - 1) + (lam + 1) * y ^ 2) / (1 + y) ^ 2
theorem monodTrueRate_def (lam y : ℝ) :
    monodTrueRate lam y = ((lam - 1) + (lam + 1) * y ^ 2) / (1 + y) ^ 2 := rfl
@[simp, grind =] theorem monodTrueRate_apply (lam y : ℝ) :
    monodTrueRate lam y = ((lam - 1) + (lam + 1) * y ^ 2) / (1 + y) ^ 2 := rfl

/-- For `1 < lam`, `monodTrueRate lam y` is strictly positive at every `y ∈ [0, ∞)`. -/
theorem monodTrueRate_pos {lam : ℝ} (hlam : 1 < lam) {y : ℝ} (hy : y ∈ Ici 0) :
    0 < monodTrueRate lam y := by
  have hy0 : 0 ≤ y := hy
  rw [monodTrueRate_apply]
  exact div_pos (by nlinarith [sq_nonneg y]) (sq_pos_of_pos (by linarith))

/-- Exact identity `derivWithin (monodRHS lam) (Ici 0) y - 2 * monodNeg lam y = monodTrueRate lam y`
for all `y ∈ [0, ∞)`. -/
theorem derivWithin_monodRHS_sub_two_monodNeg (lam : ℝ) {y : ℝ} (hy : y ∈ Ici 0) :
    derivWithin (monodRHS lam) (Ici 0) y - 2 * monodNeg lam y = monodTrueRate lam y := by
  have h1y : 1 + y ≠ 0 := by have hy0 : 0 ≤ y := hy; linarith
  rw [derivWithin_monodRHS lam hy, monodNeg_apply, monodTrueRate_apply]
  field_simp [h1y]; ring

/-- For `1 < lam`, Mickens' Monod scheme `mickensMonodStep lam` is elementary stable on `[0, ∞)`. -/
theorem isElementaryStableOn_mickensMonodStep {lam : ℝ} (hlam : 1 < lam) :
    IsElementaryStableOn (monodRHS lam) (mickensMonodStep lam) (Ici 0) :=
  isElementaryStableOn_nsfdStep_of_expRate (R := fun _ ↦ lam - 1) (isPosMulNegDecomp_monod hlam.le)
    (monodRHS_hyperbolic_on_Ici_zero hlam) (fun _ _ ↦ rfl) (fun _ _ ↦ by linarith)
    continuousOn_const fun _ hy ↦ by
      rw [derivWithin_monodRHS_sub_two_monodNeg lam hy]; exact monodTrueRate_pos hlam hy

/-- For `1 < lam`, Mickens' Monod scheme `mickensMonodStep lam` is accurate of order `1` on
`[0, ∞)`. -/
theorem isOrderAccurateOn_one_mickensMonodStep {lam : ℝ} (hlam : 1 < lam) :
    IsOrderAccurateOn 1 (monodRHS lam) (mickensMonodStep lam) (Ici 0) :=
  isOrderAccurateOn_one_nsfdStep_of_expRate (R := fun _ ↦ lam - 1)
    (isPosMulNegDecomp_monod hlam.le) (by norm_num) zero_le_one (fun _ _ ↦ rfl)
    fun _ _ ↦ by linarith

/-- For `1 < lam`, Mickens' Monod scheme `mickensMonodStep lam` is not accurate of order `2` on
`[0, ∞)`. -/
theorem not_isOrderAccurateOn_two_mickensMonodStep {lam : ℝ} (hlam : 1 < lam) :
    ¬ IsOrderAccurateOn 2 (monodRHS lam) (mickensMonodStep lam) (Ici 0) :=
  not_isOrderAccurateOn_two_nsfdStep_of_expRate (R := fun _ ↦ lam - 1) (y₀ := 1)
    ((contDiffOn_monodRHS lam).of_le le_top) (by simp) (isPosMulNegDecomp_monod hlam.le)
    (by norm_num) zero_le_one (fun _ _ ↦ rfl) (fun _ _ ↦ by linarith) zero_le_one
    (by rw [monodRHS_apply, show ((lam - 1) * 1 - (lam + 1) * 1 ^ 2) / (1 + 1) = -1 by ring]
        norm_num)
    (by rw [mul_one, derivWithin_monodRHS_sub_two_monodNeg lam (zero_le_one : (1 : ℝ) ∈ Ici 0)]
        linarith [monodTrueRate_pos hlam (zero_le_one : (1 : ℝ) ∈ Ici 0)])

/-- On `[0, ∞)`, `expDenominatorRate (monodRHS lam) (monodNeg lam) 1 y = -monodTrueRate lam y`. -/
theorem expDenominatorRate_monod (lam : ℝ) {y : ℝ} (hy : y ∈ Ici 0) :
    expDenominatorRate (monodRHS lam) (monodNeg lam) 1 y = -monodTrueRate lam y := by
  rw [expDenominatorRate_apply, ← derivWithin_monodRHS_sub_two_monodNeg lam hy]; ring

/-- For `1 < lam` and `y ∈ [0, ∞)`, `expDenominator (monodRHS lam) (monodNeg lam) 1 h y` equals
`(Real.exp (monodTrueRate lam y * h) - 1) / monodTrueRate lam y`. -/
theorem expDenominator_monod_eq {lam : ℝ} (hlam : 1 < lam) (h : ℝ) {y : ℝ} (hy : y ∈ Ici 0) :
    expDenominator (monodRHS lam) (monodNeg lam) 1 h y =
      (Real.exp (monodTrueRate lam y * h) - 1) / monodTrueRate lam y := by
  have hpos : 0 < monodTrueRate lam y := monodTrueRate_pos hlam hy
  rw [expDenominator_apply, expDenominatorRate_monod lam hy,
    ite_eq_right (neg_ne_zero.mpr hpos.ne'),
    show -h * -monodTrueRate lam y = monodTrueRate lam y * h by ring]
  field_simp [hpos.ne']; ring

/-- Second-order NSFD step map for the modified Monod equation using
`expDenominator (monodRHS lam) (monodNeg lam) 1` with weights `α = 0, β = 1`. -/
noncomputable def monodSecondOrderStep (lam h y : ℝ) : ℝ :=
  nsfdStep (monodPos lam) (monodNeg lam)
    (expDenominator (monodRHS lam) (monodNeg lam) 1) 0 1 h y
theorem monodSecondOrderStep_def (lam h y : ℝ) :
    monodSecondOrderStep lam h y =
      nsfdStep (monodPos lam) (monodNeg lam)
        (expDenominator (monodRHS lam) (monodNeg lam) 1) 0 1 h y := rfl
@[simp, grind =] theorem monodSecondOrderStep_apply (lam h y : ℝ) :
    monodSecondOrderStep lam h y =
      nsfdStep (monodPos lam) (monodNeg lam)
        (expDenominator (monodRHS lam) (monodNeg lam) 1) 0 1 h y := rfl

/-- For `1 < lam`, `monodSecondOrderStep lam` is simultaneously positivity-preserving, elementary
stable relative to `[0, ∞)`, and accurate of order `2` on `[0, ∞)`. -/
theorem monodSecondOrderStep_pos_elementaryStable_secondOrder {lam : ℝ} (hlam : 1 < lam) :
    IsPositivityPreserving (monodSecondOrderStep lam) ∧
      IsElementaryStableOn (monodRHS lam) (monodSecondOrderStep lam) (Ici 0) ∧
      IsOrderAccurateOn 2 (monodRHS lam) (monodSecondOrderStep lam) (Ici 0) :=
  nsfdStep_expDenominator_pos_elementaryStable_secondOrder
    ((contDiffOn_monodRHS lam).of_le le_top) (isPosMulNegDecomp_monod hlam.le)
    (monodRHS_hyperbolic_on_Ici_zero hlam) (by norm_num) le_rfl zero_le_one

/-- For `1 < lam`, `monodSecondOrderStep lam` is positivity-preserving. -/
theorem isPositivityPreserving_monodSecondOrderStep {lam : ℝ} (hlam : 1 < lam) :
    IsPositivityPreserving (monodSecondOrderStep lam) :=
  (monodSecondOrderStep_pos_elementaryStable_secondOrder hlam).1

/-- For `1 < lam`, `monodSecondOrderStep lam` is elementary stable relative to `[0, ∞)`. -/
theorem isElementaryStableOn_monodSecondOrderStep {lam : ℝ} (hlam : 1 < lam) :
    IsElementaryStableOn (monodRHS lam) (monodSecondOrderStep lam) (Ici 0) :=
  (monodSecondOrderStep_pos_elementaryStable_secondOrder hlam).2.1

/-- For `1 < lam`, `monodSecondOrderStep lam` is accurate of order `2` on `[0, ∞)`. -/
theorem isOrderAccurateOn_two_monodSecondOrderStep {lam : ℝ} (hlam : 1 < lam) :
    IsOrderAccurateOn 2 (monodRHS lam) (monodSecondOrderStep lam) (Ici 0) :=
  (monodSecondOrderStep_pos_elementaryStable_secondOrder hlam).2.2

/-- Rational rate `((lam + 1) + 4 * (lam + 1) * y + 3 * (lam + 1) * y ^ 2) / (1 + y) ^ 2` tested as
a candidate second-order Monod rate. -/
noncomputable def monodPrintedRate (lam y : ℝ) : ℝ :=
  ((lam + 1) + 4 * (lam + 1) * y + 3 * (lam + 1) * y ^ 2) / (1 + y) ^ 2
theorem monodPrintedRate_def (lam y : ℝ) :
    monodPrintedRate lam y =
      ((lam + 1) + 4 * (lam + 1) * y + 3 * (lam + 1) * y ^ 2) / (1 + y) ^ 2 := rfl
@[simp, grind =] theorem monodPrintedRate_apply (lam y : ℝ) :
    monodPrintedRate lam y =
      ((lam + 1) + 4 * (lam + 1) * y + 3 * (lam + 1) * y ^ 2) / (1 + y) ^ 2 := rfl

private lemma monodPrintedRate_pos {lam : ℝ} (hlam : 1 < lam) {y : ℝ} (hy : y ∈ Ici 0) :
    0 < monodPrintedRate lam y := by
  have hy0 : 0 ≤ y := hy
  have hlam1 : 0 < lam + 1 := by linarith
  rw [monodPrintedRate_apply]
  exact div_pos (by nlinarith [mul_nonneg hlam1.le hy0, mul_nonneg hlam1.le (sq_nonneg y)])
    (sq_pos_of_pos (by linarith))

/-- Exponential denominator `(1 - Real.exp (-monodPrintedRate lam y * h)) / monodPrintedRate lam y`.
-/
noncomputable def monodPrintedDenom (lam h y : ℝ) : ℝ :=
  (1 - Real.exp (-monodPrintedRate lam y * h)) / monodPrintedRate lam y
theorem monodPrintedDenom_def (lam h y : ℝ) :
    monodPrintedDenom lam h y =
      (1 - Real.exp (-monodPrintedRate lam y * h)) / monodPrintedRate lam y := rfl
@[simp, grind =] theorem monodPrintedDenom_apply (lam h y : ℝ) :
    monodPrintedDenom lam h y =
      (1 - Real.exp (-monodPrintedRate lam y * h)) / monodPrintedRate lam y := rfl

/-- Step map of the Monod NSFD discretization equipped with `monodPrintedDenom lam`. -/
noncomputable def monodPrintedStep (lam h y : ℝ) : ℝ :=
  nsfdStep (monodPos lam) (monodNeg lam) (monodPrintedDenom lam) 0 1 h y
theorem monodPrintedStep_def (lam h y : ℝ) :
    monodPrintedStep lam h y =
      nsfdStep (monodPos lam) (monodNeg lam) (monodPrintedDenom lam) 0 1 h y := rfl
@[simp, grind =] theorem monodPrintedStep_apply (lam h y : ℝ) :
    monodPrintedStep lam h y =
      nsfdStep (monodPos lam) (monodNeg lam) (monodPrintedDenom lam) 0 1 h y := rfl

/-- For `1 < lam`, `monodPrintedStep lam` is not accurate of order `2` on `[0, ∞)` (counterexample
at `y = 1`, where `monodRHS lam 1 = -1 ≠ 0` and
`-monodPrintedRate lam 1 < 0 < monodTrueRate lam 1`). -/
theorem not_isOrderAccurateOn_two_monodPrintedStep {lam : ℝ} (hlam : 1 < lam) :
    ¬ IsOrderAccurateOn 2 (monodRHS lam) (monodPrintedStep lam) (Ici 0) :=
  not_isOrderAccurateOn_two_nsfdStep_of_expRate (R := monodPrintedRate lam) (y₀ := 1)
    ((contDiffOn_monodRHS lam).of_le le_top) (by simp) (isPosMulNegDecomp_monod hlam.le)
    (by norm_num) zero_le_one (fun _ _ ↦ rfl) (fun _ hy ↦ (monodPrintedRate_pos hlam hy).ne')
    zero_le_one
    (by rw [monodRHS_apply, show ((lam - 1) * 1 - (lam + 1) * 1 ^ 2) / (1 + 1) = -1 by ring]
        norm_num)
    (by rw [mul_one, derivWithin_monodRHS_sub_two_monodNeg lam (zero_le_one : (1 : ℝ) ∈ Ici 0)]
        linarith [monodPrintedRate_pos hlam (zero_le_one : (1 : ℝ) ∈ Ici 0),
          monodTrueRate_pos hlam (zero_le_one : (1 : ℝ) ∈ Ici 0)])

/-- For `1 < lam`, `monodPrintedStep lam` is positivity-preserving, elementary stable relative to
`[0, ∞)`, and accurate of order `1` on `[0, ∞)`. -/
theorem monodPrintedStep_pos_elementaryStable_firstOrder {lam : ℝ} (hlam : 1 < lam) :
    IsPositivityPreserving (monodPrintedStep lam) ∧
      IsElementaryStableOn (monodRHS lam) (monodPrintedStep lam) (Ici 0) ∧
      IsOrderAccurateOn 1 (monodRHS lam) (monodPrintedStep lam) (Ici 0) :=
  nsfdStep_pos_elementaryStable_firstOrder_of_expRate (isPosMulNegDecomp_monod hlam.le)
    (monodRHS_hyperbolic_on_Ici_zero hlam) (fun _ _ ↦ rfl)
    (fun _ hy ↦ (monodPrintedRate_pos hlam hy).ne')
    (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul (continuousOn_id.pow 2))).div
      ((continuousOn_const.add continuousOn_id).pow 2) fun _ (hy : 0 ≤ _) ↦
      pow_ne_zero 2 (by linarith))
    fun _ hy ↦ by rw [derivWithin_monodRHS_sub_two_monodNeg lam hy]; exact monodTrueRate_pos hlam hy

/-! ### 3. Subsection 4.4: The Sine Equation -/

/-- Right-hand side `Real.sin (Real.pi * y)` of the sine differential equation `y' = sin(π y)`. -/
noncomputable def sineEqRHS (y : ℝ) : ℝ := Real.sin (Real.pi * y)
theorem sineEqRHS_def (y : ℝ) : sineEqRHS y = Real.sin (Real.pi * y) := rfl
@[simp, grind =] theorem sineEqRHS_apply (y : ℝ) : sineEqRHS y = Real.sin (Real.pi * y) := rfl

/-- The origin `0` is an equilibrium of `sineEqRHS`. -/
theorem sineEqRHS_zero : sineEqRHS 0 = 0 := by simp

/-- `sineEqRHS` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_sineEqRHS : ContDiff ℝ ⊤ sineEqRHS :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The nonnegative half-line `[0, ∞)` is globally positively invariant for `y' = sin(π y)`. -/
theorem isPositivelyInvariant_sineEqRHS_Ici_zero :
    ODE.IsPositivelyInvariant sineEqRHS (Ici 0) :=
  isPositivelyInvariant_Ici_zero_of_nonneg (contDiff_sineEqRHS.of_le le_top) (by simp)

/-- Derivative of `sineEqRHS` at every `y : ℝ`. -/
theorem hasDerivAt_sineEqRHS (y : ℝ) :
    HasDerivAt sineEqRHS (Real.pi * Real.cos (Real.pi * y)) y := by
  have harg : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi y := by
    simpa using (hasDerivAt_id' y).const_mul Real.pi
  exact harg.sin.congr_deriv (mul_comm _ _)

/-- Global derivative formula `deriv sineEqRHS y = Real.pi * Real.cos (Real.pi * y)`. -/
theorem deriv_sineEqRHS (y : ℝ) : deriv sineEqRHS y = Real.pi * Real.cos (Real.pi * y) :=
  (hasDerivAt_sineEqRHS y).deriv

/-- Right-derivative formula `derivWithin sineEqRHS (Ici 0) y = Real.pi * Real.cos (Real.pi * y)`
on `[0, ∞)`. -/
theorem derivWithin_sineEqRHS {y : ℝ} (hy : y ∈ Ici 0) :
    derivWithin sineEqRHS (Ici 0) y = Real.pi * Real.cos (Real.pi * y) :=
  (hasDerivAt_sineEqRHS y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 y hy)

/-- The equilibrium set of `sineEqRHS` in `[0, ∞)` consists of all nonnegative integers `ℕ`. -/
theorem equilibria_sineEqRHS_Ici_zero :
    {y ∈ Ici 0 | sineEqRHS y = 0} = Set.range (fun k : ℕ ↦ (k : ℝ)) := by
  ext y
  simp only [mem_Ici, sineEqRHS_apply, Real.sin_eq_zero_iff, mem_range, mem_ofPred_eq]
  refine ⟨fun ⟨hy, k, hk⟩ ↦ ?_, ?_⟩
  · have hyk : y = (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    lift k to ℕ using (by exact_mod_cast (hyk ▸ hy))
    exact ⟨k, hyk.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.cast_nonneg k, k, by push_cast; ring⟩

/-- `sineEqRHS` has infinitely many equilibria on `[0, ∞)`. -/
theorem infinite_equilibria_sineEqRHS_Ici_zero :
    {y ∈ Ici 0 | sineEqRHS y = 0}.Infinite := by
  rw [equilibria_sineEqRHS_Ici_zero]; exact Set.infinite_range_of_injective Nat.cast_injective

/-- At every even nonnegative integer `2 * k`, `derivWithin sineEqRHS (Ici 0) (2 * k) = π`. -/
theorem derivWithin_sineEqRHS_two_mul (k : ℕ) :
    derivWithin sineEqRHS (Ici 0) (2 * (k : ℝ)) = Real.pi := by
  have hy : (2 * (k : ℝ)) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; positivity
  rw [derivWithin_sineEqRHS hy, show Real.pi * (2 * (k : ℝ)) = (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_nat_mul_two_pi, mul_one]

/-- At every odd positive integer `2 * k + 1`, `derivWithin sineEqRHS (Ici 0) (2 * k + 1) = -π`. -/
theorem derivWithin_sineEqRHS_two_mul_add_one (k : ℕ) :
    derivWithin sineEqRHS (Ici 0) (2 * (k : ℝ) + 1) = -Real.pi := by
  have hy : (2 * (k : ℝ) + 1) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; positivity
  rw [derivWithin_sineEqRHS hy,
    show Real.pi * (2 * (k : ℝ) + 1) = Real.pi + (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_pi, mul_neg_one]

/-- Every equilibrium of `sineEqRHS` in `[0, ∞)` is hyperbolic. -/
theorem sineEqRHS_hyperbolic_on_Ici_zero :
    ∀ yStar ∈ Ici 0, sineEqRHS yStar = 0 → derivWithin sineEqRHS (Ici 0) yStar ≠ 0 := by
  intro yStar hyStar heq
  have hmem : yStar ∈ {y ∈ Ici 0 | sineEqRHS y = 0} := ⟨hyStar, heq⟩
  rw [equilibria_sineEqRHS_Ici_zero] at hmem
  rcases Set.mem_range.mp hmem with ⟨n, rfl⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Nat.cast_mul, Nat.cast_ofNat, derivWithin_sineEqRHS_two_mul]; exact Real.pi_ne_zero
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      derivWithin_sineEqRHS_two_mul_add_one]
    exact neg_ne_zero.mpr Real.pi_ne_zero

/-- Every even integer `2 * k` (`k : ℕ`) is a Lyapunov unstable equilibrium of `sineEqRHS` relative
to `[0, ∞)`. -/
theorem isLyapunovUnstableOn_sineEqRHS_two_mul (k : ℕ) :
    IsLyapunovUnstableOn sineEqRHS (Ici 0) (2 * (k : ℝ)) := by
  have hy : (2 * (k : ℝ)) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; positivity
  have hmem : (2 * (k : ℝ)) ∈ Set.range (fun n : ℕ ↦ (n : ℝ)) := ⟨2 * k, by push_cast; rfl⟩
  rw [← equilibria_sineEqRHS_Ici_zero] at hmem
  refine isLyapunovUnstableOn_Ici_of_derivWithin_pos
    (contDiff_sineEqRHS.contDiffOn.of_le le_top) (by simp) hy hmem.2 ?_
  rw [derivWithin_sineEqRHS_two_mul]; exact Real.pi_pos

/-- Every odd integer `2 * k + 1` (`k : ℕ`) is a locally asymptotically stable equilibrium of
`sineEqRHS` relative to `[0, ∞)`. -/
theorem isLocallyAsymptoticallyStableOn_sineEqRHS_two_mul_add_one (k : ℕ) :
    IsLocallyAsymptoticallyStableOn sineEqRHS (Ici 0) (2 * (k : ℝ) + 1) := by
  have hy : (2 * (k : ℝ) + 1) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; positivity
  have hmem : (2 * (k : ℝ) + 1) ∈ Set.range (fun n : ℕ ↦ (n : ℝ)) :=
    ⟨2 * k + 1, by push_cast; rfl⟩
  rw [← equilibria_sineEqRHS_Ici_zero] at hmem
  refine isLocallyAsymptoticallyStableOn_Ici_of_derivWithin_neg
    (contDiff_sineEqRHS.contDiffOn.of_le le_top) (by simp) hy hmem.2 ?_
  rw [derivWithin_sineEqRHS_two_mul_add_one]; exact neg_lt_zero.mpr Real.pi_pos

/-- Nonnegative part `Real.sin (Real.pi * y) + Real.pi * y` of the sine equation decomposition. -/
noncomputable def sineEqPos (y : ℝ) : ℝ := Real.sin (Real.pi * y) + Real.pi * y
theorem sineEqPos_def (y : ℝ) : sineEqPos y = Real.sin (Real.pi * y) + Real.pi * y := rfl
@[simp, grind =] theorem sineEqPos_apply (y : ℝ) :
    sineEqPos y = Real.sin (Real.pi * y) + Real.pi * y := rfl

/-- Constant nonpositive factor `-Real.pi` of the sine equation decomposition. -/
noncomputable def sineEqNeg (_y : ℝ) : ℝ := -Real.pi
theorem sineEqNeg_def (y : ℝ) : sineEqNeg y = -Real.pi := rfl
@[simp, grind =] theorem sineEqNeg_apply (y : ℝ) : sineEqNeg y = -Real.pi := rfl

private lemma sineEqPos_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ sineEqPos y := by
  have hπy : 0 ≤ Real.pi * y := mul_nonneg Real.pi_pos.le hy
  have habs : |Real.sin (Real.pi * y)| ≤ Real.pi * y := by
    simpa only [abs_of_nonneg hπy] using Real.abs_sin_le_abs (x := Real.pi * y)
  rw [sineEqPos_apply]; linarith [neg_abs_le (Real.sin (Real.pi * y))]

/-- `(sineEqPos, sineEqNeg)` is a `C¹` multiplicative-negative representation of `sineEqRHS` on
`[0, ∞)`: `sin(π y) = (sin(π y) + π y) + y * (-π)`. -/
theorem isPosMulNegDecomp_sineEq : IsPosMulNegDecomp sineEqRHS sineEqPos sineEqNeg := by
  rw [isPosMulNegDecomp_iff, mem_nonnegCone_iff, mem_nonposCone_iff]
  exact ⟨(contDiff_sineEqRHS.contDiffOn.of_le le_top).add (contDiffOn_const.mul contDiffOn_id),
    contDiffOn_const, fun _ hy ↦ sineEqPos_nonneg_of_nonneg hy,
    fun _ _ ↦ by rw [sineEqNeg_apply]; linarith [Real.pi_pos],
    fun _ _ ↦ by simp only [sineEqRHS_apply, sineEqPos_apply, sineEqNeg_apply]; ring⟩

/-- With weights `α = 0, β = 1`, `nsfdStep sineEqPos sineEqNeg φ 0 1 h y` equals
`(y + φ h y * (sin(π y) + π y)) / (1 + φ h y * π)`. -/
theorem sineEq_nsfdStep_zero_one_apply (φ : ℝ → ℝ → ℝ) (h y : ℝ) :
    nsfdStep sineEqPos sineEqNeg φ 0 1 h y =
      (y + φ h y * (Real.sin (Real.pi * y) + Real.pi * y)) / (1 + φ h y * Real.pi) := by
  simp only [nsfdStep_apply, sineEqPos_apply, sineEqNeg_apply]; ring

/-- Mickens' step-only denominator `(1 - Real.exp (-Real.pi * h)) / Real.pi` for the sine equation.
-/
noncomputable def mickensSineDenom (h _y : ℝ) : ℝ := (1 - Real.exp (-Real.pi * h)) / Real.pi
theorem mickensSineDenom_def (h y : ℝ) :
    mickensSineDenom h y = (1 - Real.exp (-Real.pi * h)) / Real.pi := rfl
@[simp, grind =] theorem mickensSineDenom_apply (h y : ℝ) :
    mickensSineDenom h y = (1 - Real.exp (-Real.pi * h)) / Real.pi := rfl

/-- Explicit one-step map `y + ((1 - Real.exp (-π * h)) / π) * Real.sin (π * y)` of Mickens' sine
scheme. -/
noncomputable def mickensSineStep (h y : ℝ) : ℝ :=
  y + mickensSineDenom h y * Real.sin (Real.pi * y)
theorem mickensSineStep_def (h y : ℝ) :
    mickensSineStep h y = y + mickensSineDenom h y * Real.sin (Real.pi * y) := rfl
@[simp, grind =] theorem mickensSineStep_apply (h y : ℝ) :
    mickensSineStep h y = y + mickensSineDenom h y * Real.sin (Real.pi * y) := rfl

/-- Difference quotient identity `(mickensSineStep h y - y) / mickensSineDenom h y = sineEqRHS y`
for `h > 0`. -/
theorem mickensSineStep_sub_div_eq {h : ℝ} (hh : 0 < h) (y : ℝ) :
    (mickensSineStep h y - y) / mickensSineDenom h y = sineEqRHS y := by
  have hφ : mickensSineDenom h y ≠ 0 := by
    rw [mickensSineDenom_apply]; exact (one_sub_exp_neg_mul_div_pos Real.pi_ne_zero hh).ne'
  rw [mickensSineStep_apply, sineEqRHS_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hφ]

/-- `mickensSineStep` coincides with `nsfdStep sineEqPos sineEqNeg mickensSineDenom 1 0`. -/
theorem mickensSineStep_eq_nsfdStep (h y : ℝ) :
    mickensSineStep h y = nsfdStep sineEqPos sineEqNeg mickensSineDenom 1 0 h y := by
  simp only [mickensSineStep_apply, nsfdStep_apply, sineEqPos_apply, sineEqNeg_apply]; ring

/-- `mickensSineDenom` is a nonstandard denominator function. -/
theorem isNonstandardDenominator_mickensSineDenom : IsNonstandardDenominator mickensSineDenom :=
  isNonstandardDenominator_of_expRate (R := fun _ ↦ Real.pi) (fun _ _ ↦ rfl)
    fun _ _ ↦ Real.pi_ne_zero

/-- Mickens' sine scheme `mickensSineStep` preserves positivity on `[0, ∞)` for every `h > 0`. -/
theorem isPositivityPreserving_mickensSineStep : IsPositivityPreserving mickensSineStep := by
  rw [isPositivityPreserving_iff_step_nonneg]
  intro h hh y hy
  have hφ : 0 < (1 - Real.exp (-Real.pi * h)) / Real.pi :=
    one_sub_exp_neg_mul_div_pos Real.pi_ne_zero hh
  have hnn := sineEqPos_nonneg_of_nonneg hy
  rw [sineEqPos_apply] at hnn
  have hmul : ((1 - Real.exp (-Real.pi * h)) / Real.pi) * (-Real.pi * y) ≤
      ((1 - Real.exp (-Real.pi * h)) / Real.pi) * Real.sin (Real.pi * y) :=
    mul_le_mul_of_nonneg_left (by linarith) hφ.le
  have hid : y + ((1 - Real.exp (-Real.pi * h)) / Real.pi) * (-Real.pi * y) =
      y * Real.exp (-Real.pi * h) := by field_simp [Real.pi_ne_zero]; ring
  rw [mickensSineStep_apply, mickensSineDenom_apply]
  linarith [mul_nonneg hy (Real.exp_pos (-Real.pi * h)).le]

/-- Mickens' sine scheme `mickensSineStep` is elementary stable relative to `[0, ∞)` across all
equilibria `ℕ`. -/
theorem isElementaryStableOn_mickensSineStep :
    IsElementaryStableOn sineEqRHS mickensSineStep (Ici 0) := by
  refine isElementaryStableOn_Ici_of_hyperbolic
    (contDiff_sineEqRHS.contDiffOn.of_le le_top) (by simp) isPositivityPreserving_mickensSineStep
    sineEqRHS_hyperbolic_on_Ici_zero (fun h hh ↦ ?_) (fun h hh yStar hyStar heq ↦ ?_)
  · have hφ : (1 - Real.exp (-Real.pi * h)) / Real.pi ≠ 0 :=
      (one_sub_exp_neg_mul_div_pos Real.pi_ne_zero hh).ne'
    ext y
    simp only [mem_sep_iff, IsFixedPt, mickensSineStep_apply, mickensSineDenom_apply,
      sineEqRHS_apply]
    refine ⟨fun ⟨hy, hfp⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, h0⟩ ↦ ⟨hy, by rw [h0]; ring⟩⟩
    exact (mul_eq_zero.mp (by linarith :
      (1 - Real.exp (-Real.pi * h)) / Real.pi * Real.sin (Real.pi * y) = 0)).resolve_left hφ
  · let φ₀ : ℝ := (1 - Real.exp (-Real.pi * h)) / Real.pi
    have hφ₀_pos : 0 < φ₀ := one_sub_exp_neg_mul_div_pos Real.pi_ne_zero hh
    have hd : HasDerivWithinAt (mickensSineStep h)
        (1 + φ₀ * derivWithin sineEqRHS (Ici 0) yStar) (Ici 0) yStar := by
      have hstep : mickensSineStep h = fun y ↦ y + φ₀ * sineEqRHS y := by
        ext y; simp [mickensSineStep_apply, mickensSineDenom_apply, sineEqRHS_apply, φ₀]
      rw [hstep, derivWithin_sineEqRHS hyStar]
      exact (hasDerivWithinAt_id yStar (Ici 0)).fun_add
        ((hasDerivAt_sineEqRHS yStar).hasDerivWithinAt.const_mul φ₀)
    refine ⟨1 + φ₀ * derivWithin sineEqRHS (Ici 0) yStar, hd, fun hd_neg ↦ ?_, fun hd_pos ↦ ?_⟩
    · have hmem : yStar ∈ {y ∈ Ici 0 | sineEqRHS y = 0} := ⟨hyStar, heq⟩
      rw [equilibria_sineEqRHS_Ici_zero] at hmem
      rcases Set.mem_range.mp hmem with ⟨n, rfl⟩
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [Nat.cast_mul, Nat.cast_ofNat, derivWithin_sineEqRHS_two_mul] at hd_neg
        linarith [Real.pi_pos]
      · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          derivWithin_sineEqRHS_two_mul_add_one,
          show 1 + φ₀ * -Real.pi = Real.exp (-Real.pi * h) by
            dsimp [φ₀]; field_simp [Real.pi_ne_zero]; ring,
          abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hh
    · exact (by linarith [mul_pos hφ₀_pos hd_pos] :
        1 < 1 + φ₀ * derivWithin sineEqRHS (Ici 0) yStar).trans_le (le_abs_self _)

/-- Mickens' sine scheme `mickensSineStep` is accurate of order `1` on `[0, ∞)`. -/
theorem isOrderAccurateOn_one_mickensSineStep :
    IsOrderAccurateOn 1 sineEqRHS mickensSineStep (Ici 0) := by
  rw [show mickensSineStep = nsfdStep sineEqPos sineEqNeg mickensSineDenom 1 0 from
    funext₂ mickensSineStep_eq_nsfdStep]
  exact isOrderAccurateOn_one_nsfdStep_of_expRate (R := fun _ ↦ Real.pi) isPosMulNegDecomp_sineEq
    (by norm_num) le_rfl (fun _ _ ↦ rfl) fun _ _ ↦ Real.pi_ne_zero

/-- Mickens' sine scheme `mickensSineStep` is not accurate of order `2` on `[0, ∞)` (counterexample
at `y = 1 / 2`, where `sin(π / 2) = 1 ≠ 0` and `-π ≠ 0`). -/
theorem not_isOrderAccurateOn_two_mickensSineStep :
    ¬ IsOrderAccurateOn 2 sineEqRHS mickensSineStep (Ici 0) := by
  rw [show mickensSineStep = nsfdStep sineEqPos sineEqNeg mickensSineDenom 1 0 from
    funext₂ mickensSineStep_eq_nsfdStep]
  refine not_isOrderAccurateOn_two_nsfdStep_of_expRate (R := fun _ ↦ Real.pi) (y₀ := 1 / 2)
    (contDiff_sineEqRHS.contDiffOn.of_le le_top) (by simp) isPosMulNegDecomp_sineEq
    (by norm_num) le_rfl (fun _ _ ↦ rfl) (fun _ _ ↦ Real.pi_ne_zero) (by norm_num) ?_ ?_
  · rw [sineEqRHS_apply, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    exact one_ne_zero
  · rw [derivWithin_sineEqRHS (by norm_num : (1 / 2 : ℝ) ∈ Ici 0),
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    linarith [Real.pi_pos]

/-- Exact positive rate `Real.pi * Real.cos (Real.pi * y) + 2 * Real.pi` equal to
`derivWithin sineEqRHS (Ici 0) y - 2 * sineEqNeg y`. -/
noncomputable def sineEqTrueRate (y : ℝ) : ℝ := Real.pi * Real.cos (Real.pi * y) + 2 * Real.pi
theorem sineEqTrueRate_def (y : ℝ) :
    sineEqTrueRate y = Real.pi * Real.cos (Real.pi * y) + 2 * Real.pi := rfl
@[simp, grind =] theorem sineEqTrueRate_apply (y : ℝ) :
    sineEqTrueRate y = Real.pi * Real.cos (Real.pi * y) + 2 * Real.pi := rfl

/-- `sineEqTrueRate y` is bounded below by `Real.pi` and hence strictly positive for all `y : ℝ`. -/
theorem sineEqTrueRate_pos (y : ℝ) : 0 < sineEqTrueRate y := by
  rw [sineEqTrueRate_apply]; nlinarith [Real.neg_one_le_cos (Real.pi * y), Real.pi_pos]

/-- Exact identity `derivWithin sineEqRHS (Ici 0) y - 2 * sineEqNeg y = sineEqTrueRate y` on
`[0, ∞)`. -/
theorem derivWithin_sineEqRHS_sub_two_sineEqNeg {y : ℝ} (hy : y ∈ Ici 0) :
    derivWithin sineEqRHS (Ici 0) y - 2 * sineEqNeg y = sineEqTrueRate y := by
  rw [derivWithin_sineEqRHS hy, sineEqNeg_apply, sineEqTrueRate_apply]; ring

/-- On `[0, ∞)`, `expDenominatorRate sineEqRHS sineEqNeg 1 y = -sineEqTrueRate y`. -/
theorem expDenominatorRate_sineEq {y : ℝ} (hy : y ∈ Ici 0) :
    expDenominatorRate sineEqRHS sineEqNeg 1 y = -sineEqTrueRate y := by
  rw [expDenominatorRate_apply, ← derivWithin_sineEqRHS_sub_two_sineEqNeg hy]; ring

/-- On `[0, ∞)`, `expDenominator sineEqRHS sineEqNeg 1 h y` simplifies to
`(Real.exp (sineEqTrueRate y * h) - 1) / sineEqTrueRate y`. -/
theorem expDenominator_sineEq_eq (h : ℝ) {y : ℝ} (hy : y ∈ Ici 0) :
    expDenominator sineEqRHS sineEqNeg 1 h y =
      (Real.exp (sineEqTrueRate y * h) - 1) / sineEqTrueRate y := by
  have hpos : 0 < sineEqTrueRate y := sineEqTrueRate_pos y
  rw [expDenominator_apply, expDenominatorRate_sineEq hy,
    ite_eq_right (neg_ne_zero.mpr hpos.ne'),
    show -h * -sineEqTrueRate y = sineEqTrueRate y * h by ring]
  field_simp [hpos.ne']; ring

/-- Second-order NSFD step map for the sine equation using
`expDenominator sineEqRHS sineEqNeg 1` with weights `α = 0, β = 1`. -/
noncomputable def sineEqSecondOrderStep (h y : ℝ) : ℝ :=
  nsfdStep sineEqPos sineEqNeg (expDenominator sineEqRHS sineEqNeg 1) 0 1 h y
theorem sineEqSecondOrderStep_def (h y : ℝ) :
    sineEqSecondOrderStep h y =
      nsfdStep sineEqPos sineEqNeg (expDenominator sineEqRHS sineEqNeg 1) 0 1 h y := rfl
@[simp, grind =] theorem sineEqSecondOrderStep_apply (h y : ℝ) :
    sineEqSecondOrderStep h y =
      nsfdStep sineEqPos sineEqNeg (expDenominator sineEqRHS sineEqNeg 1) 0 1 h y := rfl

/-- Explicit rational formula for `sineEqSecondOrderStep`. -/
theorem sineEqSecondOrderStep_eq_div (h y : ℝ) :
    sineEqSecondOrderStep h y =
      (y + expDenominator sineEqRHS sineEqNeg 1 h y *
          (Real.sin (Real.pi * y) + Real.pi * y)) /
        (1 + expDenominator sineEqRHS sineEqNeg 1 h y * Real.pi) := by
  rw [sineEqSecondOrderStep_apply, sineEq_nsfdStep_zero_one_apply]

/-- `sineEqSecondOrderStep` is simultaneously positivity-preserving, elementary stable relative to
`[0, ∞)` across all equilibria `ℕ`, and accurate of order `2` on `[0, ∞)`. -/
theorem sineEqSecondOrderStep_pos_elementaryStable_secondOrder :
    IsPositivityPreserving sineEqSecondOrderStep ∧
      IsElementaryStableOn sineEqRHS sineEqSecondOrderStep (Ici 0) ∧
      IsOrderAccurateOn 2 sineEqRHS sineEqSecondOrderStep (Ici 0) :=
  nsfdStep_expDenominator_pos_elementaryStable_secondOrder
    (contDiff_sineEqRHS.contDiffOn.of_le le_top) isPosMulNegDecomp_sineEq
    sineEqRHS_hyperbolic_on_Ici_zero (by norm_num) le_rfl zero_le_one

/-- `sineEqSecondOrderStep` is positivity-preserving. -/
theorem isPositivityPreserving_sineEqSecondOrderStep :
    IsPositivityPreserving sineEqSecondOrderStep :=
  sineEqSecondOrderStep_pos_elementaryStable_secondOrder.1

/-- `sineEqSecondOrderStep` is elementary stable relative to `[0, ∞)`. -/
theorem isElementaryStableOn_sineEqSecondOrderStep :
    IsElementaryStableOn sineEqRHS sineEqSecondOrderStep (Ici 0) :=
  sineEqSecondOrderStep_pos_elementaryStable_secondOrder.2.1

/-- `sineEqSecondOrderStep` is accurate of order `2` on `[0, ∞)`. -/
theorem isOrderAccurateOn_two_sineEqSecondOrderStep :
    IsOrderAccurateOn 2 sineEqRHS sineEqSecondOrderStep (Ici 0) :=
  sineEqSecondOrderStep_pos_elementaryStable_secondOrder.2.2

/-- Candidate rate `Real.pi * Real.cos (Real.pi * y) - 2 * Real.pi` tested for the sine NSFD
scheme. -/
noncomputable def sineEqPrintedRate (y : ℝ) : ℝ := Real.pi * Real.cos (Real.pi * y) - 2 * Real.pi
theorem sineEqPrintedRate_def (y : ℝ) :
    sineEqPrintedRate y = Real.pi * Real.cos (Real.pi * y) - 2 * Real.pi := rfl
@[simp, grind =] theorem sineEqPrintedRate_apply (y : ℝ) :
    sineEqPrintedRate y = Real.pi * Real.cos (Real.pi * y) - 2 * Real.pi := rfl

private lemma sineEqPrintedRate_neg (y : ℝ) : sineEqPrintedRate y < 0 := by
  rw [sineEqPrintedRate_apply]; nlinarith [Real.cos_le_one (Real.pi * y), Real.pi_pos]

/-- Exponential denominator `(1 - Real.exp (-sineEqPrintedRate y * h)) / sineEqPrintedRate y`. -/
noncomputable def sineEqPrintedDenom (h y : ℝ) : ℝ :=
  (1 - Real.exp (-sineEqPrintedRate y * h)) / sineEqPrintedRate y
theorem sineEqPrintedDenom_def (h y : ℝ) :
    sineEqPrintedDenom h y =
      (1 - Real.exp (-sineEqPrintedRate y * h)) / sineEqPrintedRate y := rfl
@[simp, grind =] theorem sineEqPrintedDenom_apply (h y : ℝ) :
    sineEqPrintedDenom h y =
      (1 - Real.exp (-sineEqPrintedRate y * h)) / sineEqPrintedRate y := rfl

/-- Step map of the non-local sine NSFD discretization equipped with `sineEqPrintedDenom`. -/
noncomputable def sineEqPrintedStep (h y : ℝ) : ℝ :=
  nsfdStep sineEqPos sineEqNeg sineEqPrintedDenom 0 1 h y
theorem sineEqPrintedStep_def (h y : ℝ) :
    sineEqPrintedStep h y = nsfdStep sineEqPos sineEqNeg sineEqPrintedDenom 0 1 h y := rfl
@[simp, grind =] theorem sineEqPrintedStep_apply (h y : ℝ) :
    sineEqPrintedStep h y = nsfdStep sineEqPos sineEqNeg sineEqPrintedDenom 0 1 h y := rfl

/-- Second right-derivative of `h ↦ sineEqPrintedDenom h y` at `h = 0` equals
`2 * Real.pi - Real.pi * Real.cos (Real.pi * y)`. -/
theorem iteratedDerivWithin_two_sineEqPrintedDenom_zero (y : ℝ) :
    iteratedDerivWithin 2 (fun h ↦ sineEqPrintedDenom h y) (Ici 0) 0 =
      2 * Real.pi - Real.pi * Real.cos (Real.pi * y) := by
  have hd2 : iteratedDerivWithin 2 (fun h ↦ sineEqPrintedDenom h y) (Ici 0) 0 =
      -sineEqPrintedRate y := by
    simpa only [sineEqPrintedDenom_apply] using
      iteratedDerivWithin_two_one_sub_exp_neg_mul_div_zero (sineEqPrintedRate_neg y).ne
  rw [hd2, sineEqPrintedRate_apply]; ring

/-- `sineEqPrintedStep` is not accurate of order `2` on `[0, ∞)` (counterexample at `y = 1 / 3`,
where `sin(π / 3) = √3 / 2 ≠ 0` and `2π - π / 2 ≠ π / 2 + 2π`). -/
theorem not_isOrderAccurateOn_two_sineEqPrintedStep :
    ¬ IsOrderAccurateOn 2 sineEqRHS sineEqPrintedStep (Ici 0) :=
  not_isOrderAccurateOn_two_nsfdStep_of_expRate (R := sineEqPrintedRate) (y₀ := 1 / 3)
    (contDiff_sineEqRHS.contDiffOn.of_le le_top) (by simp) isPosMulNegDecomp_sineEq
    (by norm_num) zero_le_one (fun _ _ ↦ rfl) (fun y _ ↦ (sineEqPrintedRate_neg y).ne)
    (by norm_num)
    (by rw [sineEqRHS_apply, show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring,
          Real.sin_pi_div_three]
        positivity)
    (by rw [mul_one, derivWithin_sineEqRHS_sub_two_sineEqNeg (by norm_num : (1 / 3 : ℝ) ∈ Ici 0),
          sineEqPrintedRate_apply, sineEqTrueRate_apply,
          show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
        linarith [Real.pi_pos])

/-- `sineEqPrintedStep` is positivity-preserving, elementary stable relative to `[0, ∞)`, and
accurate of order `1` on `[0, ∞)`. -/
theorem sineEqPrintedStep_pos_elementaryStable_firstOrder :
    IsPositivityPreserving sineEqPrintedStep ∧
      IsElementaryStableOn sineEqRHS sineEqPrintedStep (Ici 0) ∧
      IsOrderAccurateOn 1 sineEqRHS sineEqPrintedStep (Ici 0) :=
  nsfdStep_pos_elementaryStable_firstOrder_of_expRate isPosMulNegDecomp_sineEq
    sineEqRHS_hyperbolic_on_Ici_zero (fun _ _ ↦ rfl) (fun y _ ↦ (sineEqPrintedRate_neg y).ne)
    ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))).sub continuousOn_const)
    fun y hy ↦ by rw [derivWithin_sineEqRHS_sub_two_sineEqNeg hy]; exact sineEqTrueRate_pos y

end Papers.arxiv_2105_15196
