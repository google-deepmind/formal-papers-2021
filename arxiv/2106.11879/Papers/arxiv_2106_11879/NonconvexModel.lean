module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Cohen, Amit Daniely, Yoel Drori, Tomer
   Koren, Mariano Schain, "Asynchronous Stochastic Optimization Robust to Arbitrary Delays",
   arXiv:2106.11879v1, https://arxiv.org/abs/2106.11879. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Picky SGD: Asynchronous Non-Convex Model, Stopped Trajectory, and Local Improvement

Core definitions and one-step descent analysis for Picky SGD (`\cref{alg:sgd-with-delays}`)
from *Asynchronous Stochastic Optimization Robust to Arbitrary Delays* (`arXiv:2106.11879v2`):

* `Papers.arxiv_2106_11879.pickyNonconvexStepSize`: step size
  $\eta = \frac{1}{4\beta}\min\{1, \epsilon^2/\sigma^2\}$ (guarded at $\sigma = 0$ so
  $\eta = \frac{1}{4\beta}$ whenever $\sigma \le \epsilon$).
* `Papers.arxiv_2106_11879.pickyNonconvexIter`: the Picky SGD iterate sequence
  (`\cref{alg:sgd-with-delays}`) on a complete real inner product space $E$ (specializing to
  $\mathbb{R}^d = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$).
* `Papers.arxiv_2106_11879.pickyNonconvexStoppedIter`: the auxiliary stopped trajectory that halts
  once $\|\nabla f(x_t)\| \le \epsilon$, together with its exact hitting equivalence
  `exists_grad_norm_le_iff_stopped`.
* `Papers.arxiv_2106_11879.IsDelayedStochasticGrad`: the asynchronous delayed gradient model
  (`sec:prelims`), requiring causal delays $d_t \le t$, adapted square-integrable gradients,
  conditional unbiasedness $\mathbb{E}_t[g_t] = \nabla f(x_{t - d_t})$, and conditional variance
  $\mathbb{E}_t\|g_t - \nabla f(x_{t - d_t})\|^2 \le \sigma^2$, together with a constructor from
  martingale-difference noise (`isDelayedStochasticGrad_of_noise`).
* `Papers.arxiv_2106_11879.local_improvement_pointwise` and
  `Papers.arxiv_2106_11879.local_improvement_condExp`: the stale-descent lemma
  (`\cref{lem:loacl_improvement}`).

## Source correspondence

* `paper_main.tex`, ``:
  `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`.
* `paper_main.tex`, ``: `pickyNonconvexIter`, `pickyNonconvexStepSize`.
* `paper_main.tex`, ``: `local_improvement_pointwise`,
  `local_improvement_condExp`, `nonconvexStepDrop_condExp_le`, `nonconvexStepDrop_integral_nonneg`.

## Formalization Notes

None for the non-convex model and local improvement lemma.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2106_11879

section StepSize

/-- Step size $\eta = \frac{1}{4\beta}\min\{1, \epsilon^2/\sigma^2\}$ for non-convex Picky SGD,
defined piecewise so $\sigma = 0$ evaluates to $\frac{1}{4\beta}$ consistently with the low-noise
regime $\sigma \le \epsilon$. -/
noncomputable def pickyNonconvexStepSize (β ε σ : ℝ) : ℝ :=
  if σ ≤ ε then 1 / (4 * β) else ε ^ 2 / (4 * β * σ ^ 2)

/-- Defining formula for `pickyNonconvexStepSize`. -/
theorem pickyNonconvexStepSize_def (β ε σ : ℝ) :
    pickyNonconvexStepSize β ε σ =
      if σ ≤ ε then 1 / (4 * β) else ε ^ 2 / (4 * β * σ ^ 2) := rfl

/-- In the low-noise regime `σ ≤ ε`, `pickyNonconvexStepSize β ε σ = 1 / (4 * β)`. -/
@[simp, grind =]
theorem pickyNonconvexStepSize_of_le {β ε σ : ℝ} (h : σ ≤ ε) :
    pickyNonconvexStepSize β ε σ = 1 / (4 * β) := by
  unfold pickyNonconvexStepSize; simp [h]

/-- In the high-noise regime `ε < σ`, `pickyNonconvexStepSize β ε σ = ε ^ 2 / (4 * β * σ ^ 2)`. -/
@[simp, grind =]
theorem pickyNonconvexStepSize_of_lt {β ε σ : ℝ} (h : ε < σ) :
    pickyNonconvexStepSize β ε σ = ε ^ 2 / (4 * β * σ ^ 2) := by
  unfold pickyNonconvexStepSize; simp [not_le.mpr h]

/-- For `0 < β`, `0 < ε`, and `0 < σ`, `pickyNonconvexStepSize` equals
`1 / (4 * β) * min 1 (ε ^ 2 / σ ^ 2)`. -/
theorem pickyNonconvexStepSize_eq_min {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ : 0 < σ) :
    pickyNonconvexStepSize β ε σ = 1 / (4 * β) * min 1 (ε ^ 2 / σ ^ 2) := by
  by_cases h : σ ≤ ε
  · rw [pickyNonconvexStepSize_of_le h, min_eq_left]
    · ring
    · rw [one_le_div (sq_pos_of_pos hσ)]
      exact pow_le_pow_left₀ hσ.le h 2
  · have hlt : ε < σ := not_le.mp h
    rw [pickyNonconvexStepSize_of_lt hlt, min_eq_right]
    · field_simp [hβ.ne', hσ.ne']
    · rw [div_le_one (sq_pos_of_pos hσ)]
      exact pow_le_pow_left₀ hε.le hlt.le 2

/-- Positivity of `pickyNonconvexStepSize β ε σ` for `0 < β` and `0 < ε`. -/
theorem pickyNonconvexStepSize_pos {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    0 < pickyNonconvexStepSize β ε σ := by
  by_cases h : σ ≤ ε
  · rw [pickyNonconvexStepSize_of_le h]; positivity
  · have hσ : 0 < σ := hε.trans (not_le.mp h)
    rw [pickyNonconvexStepSize_of_lt (not_le.mp h)]; positivity

/-- Nonnegativity of `pickyNonconvexStepSize β ε σ` for `0 ≤ β`. -/
theorem pickyNonconvexStepSize_nonneg {β ε σ : ℝ} (hβ : 0 ≤ β) :
    0 ≤ pickyNonconvexStepSize β ε σ := by
  by_cases h : σ ≤ ε
  · rw [pickyNonconvexStepSize_of_le h]; positivity
  · rw [pickyNonconvexStepSize_of_lt (not_le.mp h)]; positivity

end StepSize

section Trajectories

variable {Ω E : Type*}

/-- Non-convex Picky SGD iterate sequence (0-indexed): starting from
`x₀`, at step `t` updates `x (t + 1) = x t - η • g t` if `‖x t - x (t - d t)‖ ≤ ε / (2 * β)`,
and otherwise sets `x (t + 1) = x t`. -/
noncomputable def pickyNonconvexIter [NormedAddCommGroup E] [Module ℝ E]
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) : ℕ → Ω → E
  | 0, ω => x₀ ω
  | t + 1, ω =>
      let xt := pickyNonconvexIter d β ε η x₀ g t ω
      let x't := pickyNonconvexIter d β ε η x₀ g (t - d t) ω
      if ‖xt - x't‖ ≤ ε / (2 * β) then xt - η • g t ω else xt

/-- Defining formula for `pickyNonconvexIter` at `0`. -/
@[simp, grind =]
theorem pickyNonconvexIter_zero [NormedAddCommGroup E] [Module ℝ E]
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (ω : Ω) :
    pickyNonconvexIter d β ε η x₀ g 0 ω = x₀ ω := by
  rw [pickyNonconvexIter]

/-- Step recurrence for `pickyNonconvexIter`. -/
theorem pickyNonconvexIter_succ [NormedAddCommGroup E] [Module ℝ E]
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    pickyNonconvexIter d β ε η x₀ g (t + 1) ω =
      if ‖pickyNonconvexIter d β ε η x₀ g t ω -
          pickyNonconvexIter d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) then
        pickyNonconvexIter d β ε η x₀ g t ω - η • g t ω
      else
        pickyNonconvexIter d β ε η x₀ g t ω := by
  conv_lhs => rw [pickyNonconvexIter]

/-- Auxiliary stopped variant of Picky SGD:
freezes at `x_t` whenever either `‖x_t - x_{t - d_t}‖ > ε / (2 * β)` or `‖gradf (x_t)‖ ≤ ε`. -/
noncomputable def pickyNonconvexStoppedIter [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) : ℕ → Ω → E
  | 0, ω => x₀ ω
  | t + 1, ω =>
      let xt := pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω
      let x't := pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω
      if ‖xt - x't‖ ≤ ε / (2 * β) ∧ ε < ‖gradf xt‖ then xt - η • g t ω else xt

/-- Defining formula for `pickyNonconvexStoppedIter` at `0`. -/
@[simp, grind =]
theorem pickyNonconvexStoppedIter_zero [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (ω : Ω) :
    pickyNonconvexStoppedIter gradf d β ε η x₀ g 0 ω = x₀ ω := by
  rw [pickyNonconvexStoppedIter]

/-- Step recurrence for `pickyNonconvexStoppedIter`. -/
theorem pickyNonconvexStoppedIter_succ [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    pickyNonconvexStoppedIter gradf d β ε η x₀ g (t + 1) ω =
      if ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω -
          pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) ∧
          ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖ then
        pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω - η • g t ω
      else
        pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω := by
  conv_lhs => rw [pickyNonconvexStoppedIter]

/-- Indicator of whether the stopped non-convex variant takes a gradient step at time `t`. -/
noncomputable def nonconvexUpdateInd [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : ℝ :=
  if ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω -
      pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) ∧
      ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖ then 1 else 0

/-- Defining formula for `nonconvexUpdateInd`. -/
theorem nonconvexUpdateInd_def [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    nonconvexUpdateInd gradf d β ε η x₀ g t ω =
      if ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω -
          pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) ∧
          ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖ then 1 else 0 := rfl

/-- `nonconvexUpdateInd` takes values in `{0, 1}`. -/
theorem nonconvexUpdateInd_nonneg [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    0 ≤ nonconvexUpdateInd gradf d β ε η x₀ g t ω := by
  rw [nonconvexUpdateInd_def]; split_ifs <;> norm_num

/-- `nonconvexUpdateInd` is at most `1`. -/
theorem nonconvexUpdateInd_le_one [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    nonconvexUpdateInd gradf d β ε η x₀ g t ω ≤ 1 := by
  rw [nonconvexUpdateInd_def]; split_ifs <;> norm_num

/-- Once `‖gradf (x_s)‖ ≤ ε` for the stopped variant, all future iterates remain equal to `x_s`. -/
theorem pickyNonconvexStoppedIter_eq_of_le [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (ω : Ω)
    {s : ℕ} (hs : ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g s ω)‖ ≤ ε) :
    ∀ t ≥ s, pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω =
      pickyNonconvexStoppedIter gradf d β ε η x₀ g s ω := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      rw [pickyNonconvexStoppedIter_succ, ih]
      have hnot : ¬ (‖pickyNonconvexStoppedIter gradf d β ε η x₀ g s ω -
          pickyNonconvexStoppedIter gradf d β ε η x₀ g (k - d k) ω‖ ≤ ε / (2 * β) ∧
          ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g s ω)‖) :=
        fun h ↦ absurd h.2 (not_lt.mpr hs)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- If `nonconvexUpdateInd ... t ω = 1`, then `ε < ‖gradf (x_s)‖` for every `s ≤ t`. -/
theorem nonconvexUpdateInd_eq_one_implies_forall_le_gt [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω)
    (hI : nonconvexUpdateInd gradf d β ε η x₀ g t ω = 1) :
    ∀ s ≤ t, ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g s ω)‖ := by
  rw [nonconvexUpdateInd_def] at hI
  have hcond : ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω -
      pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) ∧
      ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖ := by
    by_contra h
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hI
    norm_num at hI
  intro s hs
  by_contra hle
  rw [not_lt] at hle
  have heq := pickyNonconvexStoppedIter_eq_of_le gradf d β ε η x₀ g ω hle t hs
  rw [heq] at hcond
  exact absurd hcond.2 (not_lt.mpr hle)

/-- Up to the first time `‖gradf (x_s)‖ ≤ ε` is reached, the original and stopped trajectories
agree identically. -/
theorem pickyNonconvexStoppedIter_eq_pickyNonconvexIter_of_forall_lt [NormedAddCommGroup E]
    [Module ℝ E] (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (_hd : ∀ t, d t ≤ t) (ω : Ω) {t : ℕ}
    (hgt : ∀ s < t, ε < ‖gradf (pickyNonconvexIter d β ε η x₀ g s ω)‖) :
    pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω =
      pickyNonconvexIter d β ε η x₀ g t ω := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [pickyNonconvexStoppedIter_zero, pickyNonconvexIter_zero]
    | succ m =>
      have hm : pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω =
          pickyNonconvexIter d β ε η x₀ g m ω :=
        ih m (Nat.lt_succ_self m) (fun s hs ↦ hgt s (Nat.lt_trans hs (Nat.lt_succ_self m)))
      have hmd : pickyNonconvexStoppedIter gradf d β ε η x₀ g (m - d m) ω =
          pickyNonconvexIter d β ε η x₀ g (m - d m) ω := by
        have hle : m - d m ≤ m := Nat.sub_le m (d m)
        exact ih (m - d m) (Nat.lt_succ_of_le hle)
          (fun s hs ↦ hgt s (Nat.lt_of_lt_of_le hs (Nat.le_trans hle (Nat.le_succ m))))
      have hmgt : ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω)‖ := by
        rw [hm]; exact hgt m (Nat.lt_succ_self m)
      rw [pickyNonconvexStoppedIter_succ, pickyNonconvexIter_succ, hm, hmd]
      by_cases hc : ‖pickyNonconvexIter d β ε η x₀ g m ω -
          pickyNonconvexIter d β ε η x₀ g (m - d m) ω‖ ≤ ε / (2 * β)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc, by rw [← hm]; exact hmgt⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hc,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc]

/-- Reverse trajectory agreement: if `ε < ‖gradf (x_stop s)‖` for all `s < t`, then the stopped
and original trajectories coincide at `t`. -/
theorem pickyNonconvexIter_eq_pickyNonconvexStoppedIter_of_forall_lt [NormedAddCommGroup E]
    [Module ℝ E] (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (_hd : ∀ t, d t ≤ t) (ω : Ω) {t : ℕ}
    (hgt : ∀ s < t, ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g s ω)‖) :
    pickyNonconvexIter d β ε η x₀ g t ω =
      pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [pickyNonconvexIter_zero, pickyNonconvexStoppedIter_zero]
    | succ m =>
      have hm : pickyNonconvexIter d β ε η x₀ g m ω =
          pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω :=
        ih m (Nat.lt_succ_self m) (fun s hs ↦ hgt s (Nat.lt_trans hs (Nat.lt_succ_self m)))
      have hmd : pickyNonconvexIter d β ε η x₀ g (m - d m) ω =
          pickyNonconvexStoppedIter gradf d β ε η x₀ g (m - d m) ω := by
        have hle : m - d m ≤ m := Nat.sub_le m (d m)
        exact ih (m - d m) (Nat.lt_succ_of_le hle)
          (fun s hs ↦ hgt s (Nat.lt_of_lt_of_le hs (Nat.le_trans hle (Nat.le_succ m))))
      have hmgt : ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω)‖ :=
        hgt m (Nat.lt_succ_self m)
      rw [pickyNonconvexIter_succ, pickyNonconvexStoppedIter_succ, hm, hmd]
      by_cases hc : ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω -
          pickyNonconvexStoppedIter gradf d β ε η x₀ g (m - d m) ω‖ ≤ ε / (2 * β)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc, hmgt⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hc]

/-- Exact equivalence of finding an `ε`-stationary point between Picky SGD
and its stopped analysis variant: for every `ω` and horizon `T`,
`(∃ t < T, ‖gradf (x_orig t ω)‖ ≤ ε) ↔ (∃ t < T, ‖gradf (x_stop t ω)‖ ≤ ε)`. -/
theorem exists_grad_norm_le_iff_stopped [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (hd : ∀ t, d t ≤ t) (T : ℕ) (ω : Ω) :
    (∃ t < T, ‖gradf (pickyNonconvexIter d β ε η x₀ g t ω)‖ ≤ ε) ↔
      (∃ t < T, ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖ ≤ ε) := by
  classical
  constructor
  · intro h
    let t0 := Nat.find h
    have ht0 : t0 < T ∧ ‖gradf (pickyNonconvexIter d β ε η x₀ g t0 ω)‖ ≤ ε := Nat.find_spec h
    have hmin : ∀ s < t0, ε < ‖gradf (pickyNonconvexIter d β ε η x₀ g s ω)‖ := by
      intro s hs
      by_contra hle
      exact Nat.find_min h hs ⟨hs.trans ht0.1, not_lt.mp hle⟩
    refine ⟨t0, ht0.1, ?_⟩
    rw [pickyNonconvexStoppedIter_eq_pickyNonconvexIter_of_forall_lt
      gradf d β ε η x₀ g hd ω hmin]
    exact ht0.2
  · intro h
    let t0 := Nat.find h
    have ht0 : t0 < T ∧
        ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t0 ω)‖ ≤ ε := Nat.find_spec h
    have hmin : ∀ s < t0,
        ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g s ω)‖ := by
      intro s hs
      by_contra hle
      exact Nat.find_min h hs ⟨hs.trans ht0.1, not_lt.mp hle⟩
    refine ⟨t0, ht0.1, ?_⟩
    rw [pickyNonconvexIter_eq_pickyNonconvexStoppedIter_of_forall_lt
      gradf d β ε η x₀ g hd ω hmin]
    exact ht0.2

/-- Complement form of `exists_grad_norm_le_iff_stopped`: failure of the original algorithm on
`[0, T)` is equivalent to failure of the stopped variant on `[0, T)`. -/
theorem forall_grad_norm_gt_iff_stopped [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (hd : ∀ t, d t ≤ t) (T : ℕ) (ω : Ω) :
    (∀ t < T, ε < ‖gradf (pickyNonconvexIter d β ε η x₀ g t ω)‖) ↔
      (∀ t < T, ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖) := by
  have heq := not_congr (exists_grad_norm_le_iff_stopped gradf d β ε η x₀ g hd T ω)
  simpa only [not_exists, not_and, not_le] using heq

/-- One-step function-value decrease $\Delta_t = f(x_t) - f(x_{t+1})$ for the stopped non-convex
trajectory. -/
noncomputable def nonconvexStepDrop [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : ℝ :=
  f (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω) -
    f (pickyNonconvexStoppedIter gradf d β ε η x₀ g (t + 1) ω)

/-- Defining formula for `nonconvexStepDrop`. -/
theorem nonconvexStepDrop_def [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    nonconvexStepDrop f gradf d β ε η x₀ g t ω =
      f (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω) -
        f (pickyNonconvexStoppedIter gradf d β ε η x₀ g (t + 1) ω) := rfl

/-- When `nonconvexUpdateInd ... t ω = 0`, the stopped iterate does not move and
`nonconvexStepDrop ... t ω = 0`. -/
theorem nonconvexStepDrop_eq_zero_of_ind_zero [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) (h0 : nonconvexUpdateInd gradf d β ε η x₀ g t ω = 0) :
    nonconvexStepDrop f gradf d β ε η x₀ g t ω = 0 := by
  rw [nonconvexUpdateInd_def] at h0
  have hnot : ¬ (‖pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω -
      pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) ∧
      ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖) := by
    intro hc
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h] at h0
    norm_num at h0
  rw [nonconvexStepDrop_def, pickyNonconvexStoppedIter_succ,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_self]

/-- Telescoping sum of `nonconvexStepDrop` from `0` to `T - 1`. -/
theorem sum_nonconvexStepDrop [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range T, nonconvexStepDrop f gradf d β ε η x₀ g t ω =
      f (x₀ ω) - f (pickyNonconvexStoppedIter gradf d β ε η x₀ g T ω) := by
  induction T with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, nonconvexStepDrop_def]
      ring

end Trajectories

section DelayModel

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Asynchronous delayed stochastic gradient model:
at each step `t`, the delay `d t ≤ t` is deterministic, `x₀` is `ℱ 0`-measurable in `L^2(P)`,
each gradient `g t` is `ℱ (t + 1)`-measurable in `L^2(P)`, conditionally unbiased
`P[g t | ℱ t] =ᵐ[P] fun ω ↦ gradf (x (t - d t) ω)`, and has conditional variance at most `σ ^ 2`. -/
def IsDelayedStochasticGrad (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (gradf : E → E)
    (d : ℕ → ℕ) (x₀ : Ω → E) (x g : ℕ → Ω → E) (σ : ℝ) : Prop :=
  (∀ t, d t ≤ t) ∧
  StronglyMeasurable[ℱ 0] x₀ ∧
  MemLp x₀ 2 P ∧
  (∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧
  (∀ t, MemLp (g t) 2 P) ∧
  (∀ t, P[g t | ℱ t] =ᵐ[P] fun ω ↦ gradf (x (t - d t) ω)) ∧
  (∀ t, P[fun ω ↦ ‖g t ω - gradf (x (t - d t) ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)

/-- Characterization of `IsDelayedStochasticGrad`. -/
@[simp, grind =]
theorem isDelayedStochasticGrad_iff {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {gradf : E → E}
    {d : ℕ → ℕ} {x₀ : Ω → E} {x g : ℕ → Ω → E} {σ : ℝ} :
    IsDelayedStochasticGrad P ℱ gradf d x₀ x g σ ↔
      (∀ t, d t ≤ t) ∧
      StronglyMeasurable[ℱ 0] x₀ ∧
      MemLp x₀ 2 P ∧
      (∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧
      (∀ t, MemLp (g t) 2 P) ∧
      (∀ t, P[g t | ℱ t] =ᵐ[P] fun ω ↦ gradf (x (t - d t) ω)) ∧
      (∀ t, P[fun ω ↦ ‖g t ω - gradf (x (t - d t) ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) :=
  Iff.rfl

/-- Constructor for `IsDelayedStochasticGrad` from an additive martingale-difference noise
sequence `N : ℕ → Ω → E` with `g t ω = gradf (x (t - d t) ω) + N t ω`. -/
theorem isDelayedStochasticGrad_of_noise [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {L σ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {d : ℕ → ℕ} (hd : ∀ t, d t ≤ t)
    {x₀ : Ω → E} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    {x g N : ℕ → Ω → E} (hx_adp : StronglyAdapted ℱ x) (hx_L2 : ∀ t, MemLp (x t) 2 P)
    (hN_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (N t)) (hN_L2 : ∀ t, MemLp (N t) 2 P)
    (hN_zero : ∀ t, P[N t | ℱ t] =ᵐ[P] 0)
    (hN_var : ∀ t, P[fun ω ↦ ‖N t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hg_eq : ∀ t ω, g t ω = gradf (x (t - d t) ω) + N t ω) :
    IsDelayedStochasticGrad P ℱ gradf d x₀ x g σ := by
  have hgrad_meas : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x (t - d t) ω)) := fun t ↦
    hf.continuous_grad.comp_stronglyMeasurable
      ((hx_adp (t - d t)).mono (ℱ.mono (Nat.sub_le t (d t))))
  have hgrad_L2 : ∀ t, MemLp (fun ω ↦ gradf (x (t - d t) ω)) 2 P := fun t ↦ by
    have hbd : MemLp (fun ω ↦ ‖gradf 0‖ + L * ‖x (t - d t) ω‖) 2 P :=
      (memLp_const ‖gradf 0‖).add ((hx_L2 (t - d t)).norm.const_mul L)
    refine hbd.mono' (hf.continuous_grad.comp_aestronglyMeasurable
        (hx_L2 (t - d t)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    have hlip := hf.lipschitz (x (t - d t) ω) 0
    rw [sub_zero] at hlip
    linarith [norm_le_insert' (gradf (x (t - d t) ω)) (gradf 0)]
  refine ⟨hd, hx₀_meas, hx₀_L2, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [show g t = fun ω ↦ gradf (x (t - d t) ω) + N t ω from funext (hg_eq t)]
    exact ((hgrad_meas t).mono (ℱ.mono (Nat.le_succ t))).add (hN_meas t)
  · intro t
    rw [show g t = fun ω ↦ gradf (x (t - d t) ω) + N t ω from funext (hg_eq t)]
    exact (hgrad_L2 t).add (hN_L2 t)
  · intro t
    rw [show g t = (fun ω ↦ gradf (x (t - d t) ω)) + N t from funext (hg_eq t)]
    have h1 := condExp_add ((hgrad_L2 t).integrable one_le_two) ((hN_L2 t).integrable one_le_two)
      (ℱ t)
    have h2 := condExp_of_stronglyMeasurable (ℱ.le t) (hgrad_meas t)
      ((hgrad_L2 t).integrable one_le_two)
    filter_upwards [h1, hN_zero t] with ω ha hz
    simp only [Pi.add_apply, Pi.zero_apply] at ha hz ⊢
    rw [ha, h2, hz, add_zero]
  · intro t
    have hsub : (fun ω ↦ ‖g t ω - gradf (x (t - d t) ω)‖ ^ 2) = fun ω ↦ ‖N t ω‖ ^ 2 := by
      ext ω; rw [hg_eq t ω, add_sub_cancel_left]
    rw [hsub]
    exact hN_var t

end DelayModel

section MeasurabilityAndIntegrability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong adaptedness of `pickyNonconvexIter`. -/
theorem stronglyAdapted_pickyNonconvexIter {ℱ : Filtration ℕ mΩ}
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) {g : ℕ → Ω → E}
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) :
    StronglyAdapted ℱ (pickyNonconvexIter d β ε η x₀ g) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [show pickyNonconvexIter d β ε η x₀ g 0 = x₀ from
        funext (pickyNonconvexIter_zero d β ε η x₀ g)]
      exact hx₀
    | succ m =>
      have hm : StronglyMeasurable[ℱ (m + 1)] (pickyNonconvexIter d β ε η x₀ g m) :=
        (ih m (Nat.lt_succ_self m)).mono (ℱ.mono (Nat.le_succ m))
      have hmd : StronglyMeasurable[ℱ (m + 1)]
          (pickyNonconvexIter d β ε η x₀ g (m - d m)) :=
        (ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m)))).mono
          (ℱ.mono (Nat.le_trans (Nat.sub_le m (d m)) (Nat.le_succ m)))
      have hset : MeasurableSet[ℱ (m + 1)]
          {ω | ‖pickyNonconvexIter d β ε η x₀ g m ω -
            pickyNonconvexIter d β ε η x₀ g (m - d m) ω‖ ≤ ε / (2 * β)} :=
        measurableSet_le (hm.sub hmd).norm.measurable measurable_const
      rw [show pickyNonconvexIter d β ε η x₀ g (m + 1) = fun ω ↦
          if ‖pickyNonconvexIter d β ε η x₀ g m ω -
              pickyNonconvexIter d β ε η x₀ g (m - d m) ω‖ ≤ ε / (2 * β) then
            pickyNonconvexIter d β ε η x₀ g m ω - η • g m ω
          else pickyNonconvexIter d β ε η x₀ g m ω from
        funext (pickyNonconvexIter_succ d β ε η x₀ g m)]
      exact StronglyMeasurable.ite hset (hm.sub ((hg m).const_smul η)) hm

/-- `L^2` membership of `pickyNonconvexIter` from `StronglyAdapted` and `L^2` inputs. -/
theorem memLp_pickyNonconvexIter {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hg_L2 : ∀ t, MemLp (g t) 2 P) (t : ℕ) :
    MemLp (pickyNonconvexIter d β ε η x₀ g t) 2 P := by
  have hadp := stronglyAdapted_pickyNonconvexIter d β ε η hx₀_meas hg_meas
  induction t with
  | zero =>
      rw [show pickyNonconvexIter d β ε η x₀ g 0 = x₀ from
        funext (pickyNonconvexIter_zero d β ε η x₀ g)]
      exact hx₀_L2
  | succ m ih =>
      have hdom : MemLp (fun ω ↦ ‖pickyNonconvexIter d β ε η x₀ g m ω‖ + |η| * ‖g m ω‖) 2 P :=
        ih.norm.add ((hg_L2 m).norm.const_mul |η|)
      refine hdom.mono' ((hadp (m + 1)).mono (ℱ.le (m + 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [pickyNonconvexIter_succ]
      split_ifs
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
      · exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg η) (norm_nonneg _))

/-- Strong adaptedness of `pickyNonconvexStoppedIter` when `gradf` is continuous. -/
theorem stronglyAdapted_pickyNonconvexStoppedIter {ℱ : Filtration ℕ mΩ}
    {gradf : E → E} (hgrad_cont : Continuous gradf)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) {g : ℕ → Ω → E}
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) :
    StronglyAdapted ℱ (pickyNonconvexStoppedIter gradf d β ε η x₀ g) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [show pickyNonconvexStoppedIter gradf d β ε η x₀ g 0 = x₀ from
        funext (pickyNonconvexStoppedIter_zero gradf d β ε η x₀ g)]
      exact hx₀
    | succ m =>
      have hm : StronglyMeasurable[ℱ (m + 1)]
          (pickyNonconvexStoppedIter gradf d β ε η x₀ g m) :=
        (ih m (Nat.lt_succ_self m)).mono (ℱ.mono (Nat.le_succ m))
      have hmd : StronglyMeasurable[ℱ (m + 1)]
          (pickyNonconvexStoppedIter gradf d β ε η x₀ g (m - d m)) :=
        (ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m)))).mono
          (ℱ.mono (Nat.le_trans (Nat.sub_le m (d m)) (Nat.le_succ m)))
      have hs1 : MeasurableSet[ℱ (m + 1)]
          {ω | ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω -
            pickyNonconvexStoppedIter gradf d β ε η x₀ g (m - d m) ω‖ ≤ ε / (2 * β)} :=
        measurableSet_le (hm.sub hmd).norm.measurable measurable_const
      have hs2 : MeasurableSet[ℱ (m + 1)]
          {ω | ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω)‖} :=
        measurableSet_lt measurable_const (hgrad_cont.comp_stronglyMeasurable hm).norm.measurable
      rw [show pickyNonconvexStoppedIter gradf d β ε η x₀ g (m + 1) = fun ω ↦
          if ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω -
              pickyNonconvexStoppedIter gradf d β ε η x₀ g (m - d m) ω‖ ≤ ε / (2 * β) ∧
              ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω)‖ then
            pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω - η • g m ω
          else pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω from
        funext (pickyNonconvexStoppedIter_succ gradf d β ε η x₀ g m)]
      exact StronglyMeasurable.ite (hs1.inter hs2) (hm.sub ((hg m).const_smul η)) hm

/-- Strong `ℱ t`-measurability of `nonconvexUpdateInd ... t`. -/
theorem stronglyMeasurable_nonconvexUpdateInd {ℱ : Filtration ℕ mΩ}
    {gradf : E → E} (hgrad_cont : Continuous gradf)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) {g : ℕ → Ω → E}
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (nonconvexUpdateInd gradf d β ε η x₀ g t) := by
  have hadp := stronglyAdapted_pickyNonconvexStoppedIter hgrad_cont d β ε η hx₀ hg
  have ht := hadp t
  have htd := (hadp (t - d t)).mono (ℱ.mono (Nat.sub_le t (d t)))
  have hs1 : MeasurableSet[ℱ t]
      {ω | ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω -
        pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β)} :=
    measurableSet_le (ht.sub htd).norm.measurable measurable_const
  have hs2 : MeasurableSet[ℱ t]
      {ω | ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖} :=
    measurableSet_lt measurable_const (hgrad_cont.comp_stronglyMeasurable ht).norm.measurable
  exact StronglyMeasurable.ite (hs1.inter hs2) stronglyMeasurable_const stronglyMeasurable_const

/-- `L^2` membership of `pickyNonconvexStoppedIter`. -/
theorem memLp_pickyNonconvexStoppedIter {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {gradf : E → E} (hgrad_cont : Continuous gradf)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hg_L2 : ∀ t, MemLp (g t) 2 P) (t : ℕ) :
    MemLp (pickyNonconvexStoppedIter gradf d β ε η x₀ g t) 2 P := by
  have hadp := stronglyAdapted_pickyNonconvexStoppedIter hgrad_cont d β ε η hx₀_meas hg_meas
  induction t with
  | zero =>
      rw [show pickyNonconvexStoppedIter gradf d β ε η x₀ g 0 = x₀ from
        funext (pickyNonconvexStoppedIter_zero gradf d β ε η x₀ g)]
      exact hx₀_L2
  | succ m ih =>
      have hdom : MemLp
          (fun ω ↦ ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g m ω‖ + |η| * ‖g m ω‖) 2 P :=
        ih.norm.add ((hg_L2 m).norm.const_mul |η|)
      refine hdom.mono' ((hadp (m + 1)).mono (ℱ.le (m + 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [pickyNonconvexStoppedIter_succ]
      split_ifs
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
      · exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg η) (norm_nonneg _))

/-- `L^2` membership of `ω ↦ gradf (x ω)` when `f` has `β`-Lipschitz gradient and `x ∈ L^2(P)`. -/
theorem memLp_grad_of_hasLipschitzGrad {P : Measure Ω} [IsFiniteMeasure P]
    {β : ℝ} {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {X : Ω → E} (hX : MemLp X 2 P) : MemLp (fun ω ↦ gradf (X ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradf 0‖ + β * ‖X ω‖) 2 P :=
    (memLp_const ‖gradf 0‖).add (hX.norm.const_mul β)
  refine hbd.mono' (hf.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := hf.lipschitz (X ω) 0
  rw [sub_zero] at hlip
  linarith [norm_le_insert' (gradf (X ω)) (gradf 0)]

/-- Integrability of `ω ↦ f (X ω)` when `f` has `β`-Lipschitz gradient and `X ∈ L^2(P)`. -/
theorem integrable_of_hasLipschitzGrad {P : Measure Ω} [IsFiniteMeasure P]
    {β : ℝ} {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {X : Ω → E} (hX : MemLp X 2 P) : Integrable (fun ω ↦ f (X ω)) P := by
  have hdom : Integrable (fun ω ↦ |f 0| + ‖gradf 0‖ * ‖X ω‖ + (β / 2) * ‖X ω‖ ^ 2) P :=
    ((integrable_const |f 0|).add ((hX.integrable one_le_two).norm.const_mul ‖gradf 0‖)).add
      ((hX.integrable_norm_pow (by norm_num)).const_mul (β / 2))
  refine hdom.mono' (hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hf.abs_sub_sub_inner_le 0 (X ω)
  rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (gradf 0) (X ω)
  have h1 : |f (X ω)| ≤ |f (X ω) - f 0 - ⟪gradf 0, X ω⟫| + |f 0 + ⟪gradf 0, X ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (f (X ω) - f 0 - ⟪gradf 0, X ω⟫) (f 0 + ⟪gradf 0, X ω⟫)
  linarith [abs_add_le (f 0) ⟪gradf 0, X ω⟫]

end MeasurabilityAndIntegrability

section LocalImprovement

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma nonconvex_quadratic_eta_bound {β ε σ η : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hη : η = pickyNonconvexStepSize β ε σ)
    {g'normSq : ℝ} (hg' : ε ^ 2 ≤ g'normSq) :
    -(η / 2) * g'normSq + (η ^ 2 * β / 2) * (σ ^ 2 + g'normSq) ≤ -(η / 4) * g'normSq := by
  by_cases hσ : σ ≤ ε
  · have hηeq : η = 1 / (4 * β) := by rw [hη, pickyNonconvexStepSize_of_le hσ]
    have hσ2 : σ ^ 2 ≤ g'normSq := (pow_le_pow_left₀ hσ0 hσ 2).trans hg'
    rw [hηeq]
    have hcoeff : 0 ≤ (1 / (4 * β)) ^ 2 * β / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hσ2 hcoeff,
      show -(1 / (4 * β) / 2) * g'normSq + (1 / (4 * β)) ^ 2 * β / 2 * (g'normSq + g'normSq) =
        -(1 / (4 * β) / 4) * g'normSq by field_simp [hβ.ne']; ring]
  · have hlt : ε < σ := not_le.mp hσ
    have hσpos : 0 < σ := hε.trans hlt
    have hηeq : η = ε ^ 2 / (4 * β * σ ^ 2) := by rw [hη, pickyNonconvexStepSize_of_lt hlt]
    have hηpos : 0 < η := by rw [hηeq]; positivity
    have h1 : η * β ≤ 1 / 4 := by
      rw [hηeq, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * β * σ ^ 2)]
      nlinarith [sq_pos_of_pos hε, sq_pos_of_pos hσpos, pow_le_pow_left₀ hε.le hlt.le 2, hβ]
    have h2 : η * β * σ ^ 2 = ε ^ 2 / 4 := by
      rw [hηeq]; field_simp [hβ.ne', hσpos.ne']
    have h3 : η ^ 2 * β / 2 * σ ^ 2 ≤ η / 8 * g'normSq := by
      calc η ^ 2 * β / 2 * σ ^ 2 = η / 2 * (η * β * σ ^ 2) := by ring
        _ = η / 2 * (ε ^ 2 / 4) := by rw [h2]
        _ ≤ η / 2 * (g'normSq / 4) := by nlinarith [hηpos]
        _ = η / 8 * g'normSq := by ring
    have h4 : η ^ 2 * β / 2 * g'normSq ≤ η / 8 * g'normSq := by
      have hg'nn : 0 ≤ g'normSq := (sq_nonneg ε).trans hg'
      calc η ^ 2 * β / 2 * g'normSq = (η / 2 * (η * β)) * g'normSq := by ring
        _ ≤ (η / 2 * (1 / 4)) * g'normSq :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hg'nn
        _ = η / 8 * g'normSq := by ring
    linarith

/-- **Stale-descent lemma (pointwise fixed-point form):**
for deterministic `x, x' : E` with `‖x - x'‖ ≤ ε / (2 * β)` and `ε < ‖gradf x'‖`, and
zero-mean `L^2` noise `N : Ω → E` with `∫ ω, ‖N ω‖^2 ∂P ≤ σ^2`, establishes the smoothness
descent inequality for any `0 ≤ η`, and the `η / 4` descent bound for
`η = pickyNonconvexStepSize β ε σ`. -/
theorem local_improvement_pointwise [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {β ε σ η : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hη0 : 0 ≤ η)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {x x' : E} (hdist : ‖x - x'‖ ≤ ε / (2 * β)) (hgrad : ε < ‖gradf x'‖)
    {N : Ω → E} (hN_L2 : MemLp N 2 P) (hN_zero : ∫ ω, N ω ∂P = 0)
    (hN_var : ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    (∫ ω, f (x - η • (gradf x' + N ω)) ∂P) - f x ≤
      -(η / 2) * ‖gradf x'‖ ^ 2 + (η ^ 2 * β / 2) * (σ ^ 2 + ‖gradf x'‖ ^ 2) ∧
      (η = pickyNonconvexStepSize β ε σ →
        (η / 4) * ‖gradf x'‖ ^ 2 ≤ f x - ∫ ω, f (x - η • (gradf x' + N ω)) ∂P) := by
  have hN_int : Integrable N P := hN_L2.integrable one_le_two
  have hN_sq_int : Integrable (fun ω ↦ ‖N ω‖ ^ 2) P := hN_L2.integrable_norm_pow (by norm_num)
  have hX_L2 : MemLp (fun ω ↦ x - η • (gradf x' + N ω)) 2 P :=
    (memLp_const x).sub (((memLp_const (gradf x')).add hN_L2).const_smul η)
  have hfX_int : Integrable (fun ω ↦ f (x - η • (gradf x' + N ω))) P :=
    integrable_of_hasLipschitzGrad hf hX_L2
  have hgx_L2 : MemLp (fun _ : Ω ↦ gradf x) 2 P := memLp_const (gradf x)
  have hgx'_L2 : MemLp (fun _ : Ω ↦ gradf x') 2 P := memLp_const (gradf x')
  have hinn1_int : Integrable (fun ω ↦ ⟪gradf x, N ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgx_L2 hN_L2)
  have hinn2_int : Integrable (fun ω ↦ ⟪gradf x', N ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgx'_L2 hN_L2)
  have hpt : ∀ ω, f (x - η • (gradf x' + N ω)) - f x ≤
      (-η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * ‖gradf x'‖ ^ 2) -
        η * ⟪gradf x, N ω⟫ + (η ^ 2 * β) * ⟪gradf x', N ω⟫ +
        (η ^ 2 * β / 2) * ‖N ω‖ ^ 2 := by
    intro ω
    have hs := hf.apply_le_add_inner_add_div_norm_sq x (x - η • (gradf x' + N ω))
    have hdiff : (x - η • (gradf x' + N ω)) - x = -(η • (gradf x' + N ω)) := by abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, inner_add_right,
      norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real] at hs
    linarith
  have hc0 : Integrable (fun _ : Ω ↦
      (-η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * ‖gradf x'‖ ^ 2)) P := integrable_const _
  have hc1 : Integrable (fun ω ↦ η * ⟪gradf x, N ω⟫) P := hinn1_int.const_mul η
  have hc2 : Integrable (fun ω ↦ (η ^ 2 * β) * ⟪gradf x', N ω⟫) P :=
    hinn2_int.const_mul (η ^ 2 * β)
  have hc3 : Integrable (fun ω ↦ (η ^ 2 * β / 2) * ‖N ω‖ ^ 2) P :=
    hN_sq_int.const_mul (η ^ 2 * β / 2)
  have hint_le : ∫ ω, f (x - η • (gradf x' + N ω)) - f x ∂P ≤
      ∫ ω, (-η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * ‖gradf x'‖ ^ 2) -
        η * ⟪gradf x, N ω⟫ + (η ^ 2 * β) * ⟪gradf x', N ω⟫ +
        (η ^ 2 * β / 2) * ‖N ω‖ ^ 2 ∂P :=
    integral_mono (hfX_int.sub (integrable_const (f x))) (((hc0.sub hc1).add hc2).add hc3) hpt
  have hcross1 : ∫ ω, ⟪gradf x, N ω⟫ ∂P = 0 := by
    change ∫ ω, (innerSL ℝ (gradf x)) (N ω) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hN_int, hN_zero, map_zero]
  have hcross2 : ∫ ω, ⟪gradf x', N ω⟫ ∂P = 0 := by
    change ∫ ω, (innerSL ℝ (gradf x')) (N ω) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hN_int, hN_zero, map_zero]
  have hrhs_eval : (∫ ω, (-η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * ‖gradf x'‖ ^ 2) -
        η * ⟪gradf x, N ω⟫ + (η ^ 2 * β) * ⟪gradf x', N ω⟫ +
        (η ^ 2 * β / 2) * ‖N ω‖ ^ 2 ∂P) =
      -η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * (‖gradf x'‖ ^ 2 + ∫ ω, ‖N ω‖ ^ 2 ∂P) := by
    let F0 : Ω → ℝ := fun _ ↦ -η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * ‖gradf x'‖ ^ 2
    let F1 : Ω → ℝ := fun ω ↦ η * ⟪gradf x, N ω⟫
    let F2 : Ω → ℝ := fun ω ↦ (η ^ 2 * β) * ⟪gradf x', N ω⟫
    let F3 : Ω → ℝ := fun ω ↦ (η ^ 2 * β / 2) * ‖N ω‖ ^ 2
    have h0123 : ∫ ω, ((F0 ω - F1 ω) + F2 ω) + F3 ω ∂P =
        ((∫ ω, F0 ω ∂P - ∫ ω, F1 ω ∂P) + ∫ ω, F2 ω ∂P) + ∫ ω, F3 ω ∂P := by
      have hsub := integral_sub hc0 hc1
      have hadd1 := integral_add (hc0.sub hc1) hc2
      have hadd2 := integral_add ((hc0.sub hc1).add hc2) hc3
      simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd1 hadd2
      linarith
    have hF0 : ∫ ω, F0 ω ∂P = -η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * ‖gradf x'‖ ^ 2 := by
      simp [F0]
    have hF1 : ∫ ω, F1 ω ∂P = 0 := by simp [F1, integral_const_mul, hcross1]
    have hF2 : ∫ ω, F2 ω ∂P = 0 := by simp [F2, integral_const_mul, hcross2]
    have hF3 : ∫ ω, F3 ω ∂P = (η ^ 2 * β / 2) * ∫ ω, ‖N ω‖ ^ 2 ∂P := by
      simp [F3, integral_const_mul]
    calc ∫ ω, (-η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * ‖gradf x'‖ ^ 2) -
            η * ⟪gradf x, N ω⟫ + (η ^ 2 * β) * ⟪gradf x', N ω⟫ +
            (η ^ 2 * β / 2) * ‖N ω‖ ^ 2 ∂P
        = ∫ ω, ((F0 ω - F1 ω) + F2 ω) + F3 ω ∂P := rfl
      _ = ((∫ ω, F0 ω ∂P - ∫ ω, F1 ω ∂P) + ∫ ω, F2 ω ∂P) + ∫ ω, F3 ω ∂P := h0123
      _ = -η * ⟪gradf x, gradf x'⟫ + (η ^ 2 * β / 2) * (‖gradf x'‖ ^ 2 + ∫ ω, ‖N ω‖ ^ 2 ∂P) := by
            rw [hF0, hF1, hF2, hF3]; ring
  have hlhs_eval : ∫ ω, f (x - η • (gradf x' + N ω)) - f x ∂P =
      (∫ ω, f (x - η • (gradf x' + N ω)) ∂P) - f x := by
    let Ffun : Ω → ℝ := fun ω ↦ f (x - η • (gradf x' + N ω))
    have h := integral_sub hfX_int (integrable_const (f x))
    change ∫ ω, Ffun ω - f x ∂P = (∫ ω, Ffun ω ∂P) - ∫ _ : Ω, f x ∂P at h
    simpa [Ffun] using h
  rw [hlhs_eval, hrhs_eval] at hint_le
  have hinner_est : -⟪gradf x, gradf x'⟫ ≤ -(1 / 2 : ℝ) * ‖gradf x'‖ ^ 2 := by
    have hsplit : ⟪gradf x, gradf x'⟫ =
        ‖gradf x'‖ ^ 2 + ⟪gradf x - gradf x', gradf x'⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hcs : |⟪gradf x - gradf x', gradf x'⟫| ≤ β * ‖x - x'‖ * ‖gradf x'‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hf.lipschitz x x') (norm_nonneg _))
    have hnorm_bd : β * ‖x - x'‖ ≤ (1 / 2 : ℝ) * ‖gradf x'‖ := by
      have h1 : β * ‖x - x'‖ ≤ β * (ε / (2 * β)) := mul_le_mul_of_nonneg_left hdist hβ.le
      have h2 : β * (ε / (2 * β)) = ε / 2 := by field_simp [hβ.ne']
      linarith
    have h3 : -⟪gradf x - gradf x', gradf x'⟫ ≤ (1 / 2 : ℝ) * ‖gradf x'‖ ^ 2 := by
      calc -⟪gradf x - gradf x', gradf x'⟫ ≤ |⟪gradf x - gradf x', gradf x'⟫| := neg_le_abs _
        _ ≤ β * ‖x - x'‖ * ‖gradf x'‖ := hcs
        _ ≤ ((1 / 2 : ℝ) * ‖gradf x'‖) * ‖gradf x'‖ :=
            mul_le_mul_of_nonneg_right hnorm_bd (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖gradf x'‖ ^ 2 := by ring
    linarith
  have hmain : (∫ ω, f (x - η • (gradf x' + N ω)) ∂P) - f x ≤
      -(η / 2) * ‖gradf x'‖ ^ 2 + (η ^ 2 * β / 2) * (σ ^ 2 + ‖gradf x'‖ ^ 2) := by
    have hmul1 : -η * ⟪gradf x, gradf x'⟫ ≤ -(η / 2) * ‖gradf x'‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hinner_est hη0
      linarith
    have hmul2 : (η ^ 2 * β / 2) * (‖gradf x'‖ ^ 2 + ∫ ω, ‖N ω‖ ^ 2 ∂P) ≤
        (η ^ 2 * β / 2) * (σ ^ 2 + ‖gradf x'‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine ⟨hmain, fun hη => ?_⟩
  have hq := nonconvex_quadratic_eta_bound hβ hε hσ0 hη
    (pow_le_pow_left₀ hε.le hgrad.le 2)
  linarith

private lemma condExp_inner_left_ae_zero [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {t : ℕ} {X N : Ω → E}
    (hX_meas : StronglyMeasurable[ℱ t] X) (hX_L2 : MemLp X 2 P)
    (hN_L2 : MemLp N 2 P) (hN_zero : P[N | ℱ t] =ᵐ[P] 0) :
    P[fun ω ↦ ⟪X ω, N ω⟫ | ℱ t] =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ ⟪X ω, N ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX_L2 hN_L2)
  have hpull : P[fun ω ↦ ⟪X ω, N ω⟫ | ℱ t] =ᵐ[P] fun ω ↦ ⟪X ω, P[N | ℱ t] ω⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas hint (hN_L2.integrable one_le_two)
  filter_upwards [hpull, hN_zero] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

/-- **Conditional stale-descent lemma on random iterates:**
for `ℱ t`-measurable `L^2` iterates `x, x' : Ω → E`, noise `N : Ω → E` with `P[N | ℱ t] =ᵐ[P] 0`
and `P[‖N‖^2 | ℱ t] ≤ᵐ[P] σ^2`, and an `ℱ t`-measurable `0/1` indicator `ind` supported on
`{ω | ‖x ω - x' ω‖ ≤ ε / (2 * β) ∧ ε < ‖gradf (x' ω)‖}`, one step with
`η = pickyNonconvexStepSize β ε σ` decreases `f` conditionally by at least
`(η / 4) * ind ω * ‖gradf (x' ω)‖ ^ 2`. -/
theorem local_improvement_condExp [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {t : ℕ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {x x' N xNext : Ω → E} {ind : Ω → ℝ}
    (hx_meas : StronglyMeasurable[ℱ t] x) (hx'_meas : StronglyMeasurable[ℱ t] x')
    (hx_L2 : MemLp x 2 P) (hx'_L2 : MemLp x' 2 P)
    (hN_L2 : MemLp N 2 P) (hN_zero : P[N | ℱ t] =ᵐ[P] 0)
    (hN_var : P[fun ω ↦ ‖N ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hind_meas : StronglyMeasurable[ℱ t] ind)
    (hind_01 : ∀ ω, ind ω = 0 ∨ ind ω = 1)
    (hind_cond : ∀ ω, ind ω = 1 → ‖x ω - x' ω‖ ≤ ε / (2 * β) ∧ ε < ‖gradf (x' ω)‖)
    (hxNext : ∀ ω, xNext ω =
      if ind ω = 1 then x ω - pickyNonconvexStepSize β ε σ • (gradf (x' ω) + N ω) else x ω) :
    (fun ω ↦ (pickyNonconvexStepSize β ε σ / 4) * ind ω * ‖gradf (x' ω)‖ ^ 2) ≤ᵐ[P]
      P[fun ω ↦ f (x ω) - f (xNext ω) | ℱ t] := by
  set η := pickyNonconvexStepSize β ε σ
  have hη0 : 0 ≤ η := pickyNonconvexStepSize_nonneg hβ.le
  have hgx_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hx_meas
  have hgx'_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x' ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hx'_meas
  have hgx_L2 : MemLp (fun ω ↦ gradf (x ω)) 2 P := memLp_grad_of_hasLipschitzGrad hf hx_L2
  have hgx'_L2 : MemLp (fun ω ↦ gradf (x' ω)) 2 P := memLp_grad_of_hasLipschitzGrad hf hx'_L2
  have hbd_ind : ∀ ω, ‖ind ω‖ ≤ 1 := fun ω ↦ by
    rcases hind_01 ω with h | h <;> simp [h]
  have higx_meas : StronglyMeasurable[ℱ t] (fun ω ↦ ind ω • gradf (x ω)) :=
    hind_meas.smul hgx_meas
  have higx'_meas : StronglyMeasurable[ℱ t] (fun ω ↦ ind ω • gradf (x' ω)) :=
    hind_meas.smul hgx'_meas
  have higx_L2 : MemLp (fun ω ↦ ind ω • gradf (x ω)) 2 P := by
    refine hgx_L2.norm.mono' (higx_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hbd_ind ω)
  have higx'_L2 : MemLp (fun ω ↦ ind ω • gradf (x' ω)) 2 P := by
    refine hgx'_L2.norm.mono' (higx'_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hbd_ind ω)
  have hxNext_L2 : MemLp xNext 2 P := by
    have hdom : MemLp (fun ω ↦ ‖x ω‖ + |η| * (‖gradf (x' ω)‖ + ‖N ω‖)) 2 P :=
      hx_L2.norm.add ((hgx'_L2.norm.add hN_L2.norm).const_mul |η|)
    have hxNext_eq : xNext = fun ω ↦
        if ind ω = 1 then x ω - η • (gradf (x' ω) + N ω) else x ω := funext hxNext
    have haesm : AEStronglyMeasurable xNext P := by
      rw [hxNext_eq]
      have hs : MeasurableSet {ω | ind ω = 1} :=
        (hind_meas.mono (ℱ.le t)).measurable (measurableSet_singleton 1)
      have hupd : AEStronglyMeasurable (fun ω ↦ x ω - η • (gradf (x' ω) + N ω)) P :=
        (hx_L2.aestronglyMeasurable).sub
          (((hgx'_L2.aestronglyMeasurable).add hN_L2.aestronglyMeasurable).const_smul η)
      exact AEStronglyMeasurable.piecewise hs.nullMeasurableSet hupd.restrict
        hx_L2.aestronglyMeasurable.restrict
    refine hdom.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
    rw [hxNext ω]
    split_ifs
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact norm_add_le _ _
    · exact le_add_of_nonneg_right
        (mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hfx_int : Integrable (fun ω ↦ f (x ω)) P := integrable_of_hasLipschitzGrad hf hx_L2
  have hfxNext_int : Integrable (fun ω ↦ f (xNext ω)) P :=
    integrable_of_hasLipschitzGrad hf hxNext_L2
  have hdrop_int : Integrable (fun ω ↦ f (x ω) - f (xNext ω)) P := hfx_int.sub hfxNext_int
  have hN_sq_int : Integrable (fun ω ↦ ‖N ω‖ ^ 2) P := hN_L2.integrable_norm_pow (by norm_num)
  have hcross1_int : Integrable (fun ω ↦ ⟪ind ω • gradf (x ω), N ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 higx_L2 hN_L2)
  have hcross2_int : Integrable (fun ω ↦ ⟪ind ω • gradf (x' ω), N ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 higx'_L2 hN_L2)
  have hind_N2_int : Integrable (fun ω ↦ ind ω * ‖N ω‖ ^ 2) P :=
    hN_sq_int.bdd_mul (hind_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbd_ind ω)
  have hbase_meas : StronglyMeasurable[ℱ t]
      (fun ω ↦ ind ω * (η * ⟪gradf (x ω), gradf (x' ω)⟫ -
        (η ^ 2 * β / 2) * ‖gradf (x' ω)‖ ^ 2)) :=
    hind_meas.mul (((hgx_meas.inner hgx'_meas).const_mul η).sub
      ((hgx'_meas.norm.pow 2).const_mul (η ^ 2 * β / 2)))
  have hbase_int : Integrable
      (fun ω ↦ ind ω * (η * ⟪gradf (x ω), gradf (x' ω)⟫ -
        (η ^ 2 * β / 2) * ‖gradf (x' ω)‖ ^ 2)) P := by
    have h1 : Integrable (fun ω ↦ ⟪gradf (x ω), gradf (x' ω)⟫) P :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgx_L2 hgx'_L2)
    have h2 : Integrable (fun ω ↦ ‖gradf (x' ω)‖ ^ 2) P :=
      hgx'_L2.integrable_norm_pow (by norm_num)
    exact ((h1.const_mul η).sub (h2.const_mul (η ^ 2 * β / 2))).bdd_mul
      (hind_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbd_ind ω)
  let lb : Ω → ℝ := fun ω ↦
    (ind ω * (η * ⟪gradf (x ω), gradf (x' ω)⟫ - (η ^ 2 * β / 2) * ‖gradf (x' ω)‖ ^ 2) +
      η * ⟪ind ω • gradf (x ω), N ω⟫ - (η ^ 2 * β) * ⟪ind ω • gradf (x' ω), N ω⟫) -
      (η ^ 2 * β / 2) * (ind ω * ‖N ω‖ ^ 2)
  have hlb_int : Integrable lb P :=
    ((hbase_int.add (hcross1_int.const_mul η)).sub (hcross2_int.const_mul (η ^ 2 * β))).sub
      (hind_N2_int.const_mul (η ^ 2 * β / 2))
  have hpt : ∀ ω, lb ω ≤ f (x ω) - f (xNext ω) := by
    intro ω
    rcases hind_01 ω with h0 | h1
    · have hne : ind ω ≠ 1 := by rw [h0]; norm_num
      simp only [lb, h0, zero_mul, zero_smul, inner_zero_left, mul_zero, add_zero, sub_zero]
      rw [hxNext ω, ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_self]
    · have hs := hf.apply_le_add_inner_add_div_norm_sq (x ω)
        (x ω - η • (gradf (x' ω) + N ω))
      have hdiff : (x ω - η • (gradf (x' ω) + N ω)) - x ω = -(η • (gradf (x' ω) + N ω)) := by abel
      rw [hdiff, inner_neg_right, real_inner_smul_right, inner_add_right,
        norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real] at hs
      rw [hxNext ω, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      simp only [lb, h1, one_mul, one_smul]
      linarith
  have hcond_mono := condExp_mono hlb_int hdrop_int (ae_of_all P hpt) (m := ℱ t)
  have hcond_base : P[fun ω ↦ ind ω * (η * ⟪gradf (x ω), gradf (x' ω)⟫ -
        (η ^ 2 * β / 2) * ‖gradf (x' ω)‖ ^ 2) | ℱ t] =
      fun ω ↦ ind ω * (η * ⟪gradf (x ω), gradf (x' ω)⟫ -
        (η ^ 2 * β / 2) * ‖gradf (x' ω)‖ ^ 2) :=
    condExp_of_stronglyMeasurable (ℱ.le t) hbase_meas hbase_int
  have hcond_c1 := condExp_inner_left_ae_zero higx_meas higx_L2 hN_L2 hN_zero
  have hcond_c2 := condExp_inner_left_ae_zero higx'_meas higx'_L2 hN_L2 hN_zero
  have hcond_N2 : P[fun ω ↦ ind ω * ‖N ω‖ ^ 2 | ℱ t] =ᵐ[P]
      (fun ω ↦ ind ω * P[fun ω' ↦ ‖N ω'‖ ^ 2 | ℱ t] ω) :=
    condExp_mul_of_stronglyMeasurable_left hind_meas hind_N2_int hN_sq_int
  let bfn : Ω → ℝ := fun ω ↦ ind ω * (η * ⟪gradf (x ω), gradf (x' ω)⟫ -
    (η ^ 2 * β / 2) * ‖gradf (x' ω)‖ ^ 2)
  let c1fn : Ω → ℝ := η • fun ω ↦ ⟪ind ω • gradf (x ω), N ω⟫
  let c2fn : Ω → ℝ := (η ^ 2 * β) • fun ω ↦ ⟪ind ω • gradf (x' ω), N ω⟫
  let n2fn : Ω → ℝ := (η ^ 2 * β / 2) • fun ω ↦ ind ω * ‖N ω‖ ^ 2
  have hc1fn : Integrable c1fn P := hcross1_int.const_mul η
  have hc2fn : Integrable c2fn P := hcross2_int.const_mul (η ^ 2 * β)
  have hn2fn : Integrable n2fn P := hind_N2_int.const_mul (η ^ 2 * β / 2)
  have hce_lb : P[lb | ℱ t] =ᵐ[P]
      fun ω ↦ bfn ω - (η ^ 2 * β / 2) * (ind ω * P[fun ω' ↦ ‖N ω'‖ ^ 2 | ℱ t] ω) := by
    have hlb_eq : lb = ((bfn + c1fn) - c2fn) - n2fn := by
      ext ω'; simp [lb, bfn, c1fn, c2fn, n2fn, smul_eq_mul]
    rw [hlb_eq]
    filter_upwards [
      condExp_sub ((hbase_int.add hc1fn).sub hc2fn) hn2fn (ℱ t),
      condExp_sub (hbase_int.add hc1fn) hc2fn (ℱ t),
      condExp_add hbase_int hc1fn (ℱ t),
      condExp_smul η (fun ω ↦ ⟪ind ω • gradf (x ω), N ω⟫) (ℱ t),
      condExp_smul (η ^ 2 * β) (fun ω ↦ ⟪ind ω • gradf (x' ω), N ω⟫) (ℱ t),
      condExp_smul (η ^ 2 * β / 2) (fun ω ↦ ind ω * ‖N ω‖ ^ 2) (ℱ t),
      hcond_c1, hcond_c2, hcond_N2] with ω hs1 hs2 ha hsm1 hsm2 hsm3 hc1 hc2 hn2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      at hs1 hs2 ha hsm1 hsm2 hsm3 hc1 hc2 hn2 ⊢
    rw [hs1, hs2, ha]
    change P[bfn | ℱ t] ω + P[c1fn | ℱ t] ω - P[c2fn | ℱ t] ω - P[n2fn | ℱ t] ω = _
    rw [hcond_base]
    change bfn ω + P[η • fun ω ↦ ⟪ind ω • gradf (x ω), N ω⟫ | ℱ t] ω -
        P[(η ^ 2 * β) • fun ω ↦ ⟪ind ω • gradf (x' ω), N ω⟫ | ℱ t] ω -
        P[(η ^ 2 * β / 2) • fun ω ↦ ind ω * ‖N ω‖ ^ 2 | ℱ t] ω = _
    rw [hsm1, hsm2, hsm3, hc1, hc2, hn2]
    ring
  filter_upwards [hcond_mono, hce_lb, hN_var] with ω hm hce hvar
  dsimp only [bfn] at hm hce hvar ⊢
  rw [hce] at hm
  rcases hind_01 ω with h0 | h1
  · simp only [h0, zero_mul, mul_zero, sub_zero] at hm ⊢
    exact hm
  · obtain ⟨hdist, hgrad⟩ := hind_cond ω h1
    have hsplit : ⟪gradf (x ω), gradf (x' ω)⟫ =
        ‖gradf (x' ω)‖ ^ 2 + ⟪gradf (x ω) - gradf (x' ω), gradf (x' ω)⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hcs : |⟪gradf (x ω) - gradf (x' ω), gradf (x' ω)⟫| ≤
        β * ‖x ω - x' ω‖ * ‖gradf (x' ω)‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hf.lipschitz (x ω) (x' ω)) (norm_nonneg _))
    have hnorm_bd : β * ‖x ω - x' ω‖ ≤ (1 / 2 : ℝ) * ‖gradf (x' ω)‖ := by
      have h1' : β * ‖x ω - x' ω‖ ≤ β * (ε / (2 * β)) := mul_le_mul_of_nonneg_left hdist hβ.le
      have h2' : β * (ε / (2 * β)) = ε / 2 := by field_simp [hβ.ne']
      linarith
    have h3 : -⟪gradf (x ω) - gradf (x' ω), gradf (x' ω)⟫ ≤ (1 / 2 : ℝ) * ‖gradf (x' ω)‖ ^ 2 := by
      calc -⟪gradf (x ω) - gradf (x' ω), gradf (x' ω)⟫ ≤
            |⟪gradf (x ω) - gradf (x' ω), gradf (x' ω)⟫| := neg_le_abs _
        _ ≤ β * ‖x ω - x' ω‖ * ‖gradf (x' ω)‖ := hcs
        _ ≤ ((1 / 2 : ℝ) * ‖gradf (x' ω)‖) * ‖gradf (x' ω)‖ :=
            mul_le_mul_of_nonneg_right hnorm_bd (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖gradf (x' ω)‖ ^ 2 := by ring
    have hinner_ge : (1 / 2 : ℝ) * ‖gradf (x' ω)‖ ^ 2 ≤ ⟪gradf (x ω), gradf (x' ω)⟫ := by
      linarith
    have hq := nonconvex_quadratic_eta_bound hβ hε hσ0 (rfl : η = pickyNonconvexStepSize β ε σ)
      (pow_le_pow_left₀ hε.le hgrad.le 2)
    have hcoeff_nn : 0 ≤ η ^ 2 * β / 2 := by positivity
    rw [h1, one_mul] at hm
    rw [h1, mul_one]
    have hm' : η * ⟪gradf (x ω), gradf (x' ω)⟫ - η ^ 2 * β / 2 * ‖gradf (x' ω)‖ ^ 2 -
        η ^ 2 * β / 2 * P[fun ω' ↦ ‖N ω'‖ ^ 2 | ℱ t] ω ≤
        P[fun ω ↦ f (x ω) - f (xNext ω) | ℱ t] ω := by
      simpa [one_mul] using hm
    nlinarith [mul_le_mul_of_nonneg_left hinner_ge hη0,
      mul_le_mul_of_nonneg_left hvar hcoeff_nn]

/-- **Unconditional expectation stale-descent lemma on random iterates:**
for `ℱ t`-measurable `L^2` iterates `x, x' : Ω → E` satisfying `‖x ω - x' ω‖ ≤ ε / (2 * β)` and
`ε < ‖gradf (x' ω)‖`, and noise `N : Ω → E` with `P[N | ℱ t] =ᵐ[P] 0` and
`P[‖N‖^2 | ℱ t] ≤ᵐ[P] σ^2`, establishes both the general step-size expectation bound for `0 ≤ η`
and the `η / 4` expected decrease bound for `η = pickyNonconvexStepSize β ε σ`. -/
theorem local_improvement_expectation [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {t : ℕ} {β ε σ η : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hη0 : 0 ≤ η)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {x x' N : Ω → E}
    (hx_meas : StronglyMeasurable[ℱ t] x) (hx'_meas : StronglyMeasurable[ℱ t] x')
    (hx_L2 : MemLp x 2 P) (hx'_L2 : MemLp x' 2 P)
    (hdist : ∀ ω, ‖x ω - x' ω‖ ≤ ε / (2 * β)) (hgrad : ∀ ω, ε < ‖gradf (x' ω)‖)
    (hN_L2 : MemLp N 2 P) (hN_zero : P[N | ℱ t] =ᵐ[P] 0)
    (hN_var : P[fun ω ↦ ‖N ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    (∫ ω, f (x ω - η • (gradf (x' ω) + N ω)) ∂P) - ∫ ω, f (x ω) ∂P ≤
      -(η / 2) * (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) +
        (η ^ 2 * β / 2) * (σ ^ 2 + ∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) ∧
      (η = pickyNonconvexStepSize β ε σ →
        (η / 4) * (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) ≤
          (∫ ω, f (x ω) ∂P) - ∫ ω, f (x ω - η • (gradf (x' ω) + N ω)) ∂P) := by
  have hgx_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hx_meas
  have hgx'_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x' ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hx'_meas
  have hgx_L2 : MemLp (fun ω ↦ gradf (x ω)) 2 P := memLp_grad_of_hasLipschitzGrad hf hx_L2
  have hgx'_L2 : MemLp (fun ω ↦ gradf (x' ω)) 2 P := memLp_grad_of_hasLipschitzGrad hf hx'_L2
  have hxNext_L2 : MemLp (fun ω ↦ x ω - η • (gradf (x' ω) + N ω)) 2 P :=
    hx_L2.sub ((hgx'_L2.add hN_L2).const_smul η)
  have hfx_int : Integrable (fun ω ↦ f (x ω)) P := integrable_of_hasLipschitzGrad hf hx_L2
  have hfxNext_int : Integrable (fun ω ↦ f (x ω - η • (gradf (x' ω) + N ω))) P :=
    integrable_of_hasLipschitzGrad hf hxNext_L2
  have hgx'_sq_int : Integrable (fun ω ↦ ‖gradf (x' ω)‖ ^ 2) P :=
    hgx'_L2.integrable_norm_pow (by norm_num)
  have hN_sq_int : Integrable (fun ω ↦ ‖N ω‖ ^ 2) P := hN_L2.integrable_norm_pow (by norm_num)
  have hc1_int : Integrable (fun ω ↦ ⟪gradf (x ω), N ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgx_L2 hN_L2)
  have hc2_int : Integrable (fun ω ↦ ⟪gradf (x' ω), N ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgx'_L2 hN_L2)
  have hc1_zero : ∫ ω, ⟪gradf (x ω), N ω⟫ ∂P = 0 := by
    rw [← integral_condExp (ℱ.le t)]
    exact (integral_congr_ae (condExp_inner_left_ae_zero hgx_meas hgx_L2 hN_L2 hN_zero)).trans
      (by simp)
  have hc2_zero : ∫ ω, ⟪gradf (x' ω), N ω⟫ ∂P = 0 := by
    rw [← integral_condExp (ℱ.le t)]
    exact (integral_congr_ae (condExp_inner_left_ae_zero hgx'_meas hgx'_L2 hN_L2 hN_zero)).trans
      (by simp)
  have hN_var_int : ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
    rw [← integral_condExp (ℱ.le t)]
    calc ∫ ω, P[fun ω' ↦ ‖N ω'‖ ^ 2 | ℱ t] ω ∂P
        ≤ ∫ _, σ ^ 2 ∂P := integral_mono_ae integrable_condExp (integrable_const _) hN_var
      _ = σ ^ 2 := by simp
  let F0 : Ω → ℝ := fun ω ↦ -(η / 2) * ‖gradf (x' ω)‖ ^ 2 + (η ^ 2 * β / 2) * ‖gradf (x' ω)‖ ^ 2
  let F1 : Ω → ℝ := fun ω ↦ η * ⟪gradf (x ω), N ω⟫
  let F2 : Ω → ℝ := fun ω ↦ (η ^ 2 * β) * ⟪gradf (x' ω), N ω⟫
  let F3 : Ω → ℝ := fun ω ↦ (η ^ 2 * β / 2) * ‖N ω‖ ^ 2
  have hF0 : Integrable F0 P :=
    (hgx'_sq_int.const_mul (-(η / 2))).add (hgx'_sq_int.const_mul (η ^ 2 * β / 2))
  have hF1 : Integrable F1 P := hc1_int.const_mul η
  have hF2 : Integrable F2 P := hc2_int.const_mul (η ^ 2 * β)
  have hF3 : Integrable F3 P := hN_sq_int.const_mul (η ^ 2 * β / 2)
  have hpt : ∀ ω, f (x ω - η • (gradf (x' ω) + N ω)) - f (x ω) ≤
      ((F0 ω - F1 ω) + F2 ω) + F3 ω := fun ω ↦ by
    have hs := hf.apply_le_add_inner_add_div_norm_sq (x ω) (x ω - η • (gradf (x' ω) + N ω))
    have hdiff : (x ω - η • (gradf (x' ω) + N ω)) - x ω = -(η • (gradf (x' ω) + N ω)) := by abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, inner_add_right,
      norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real] at hs
    have hsplit : ⟪gradf (x ω), gradf (x' ω)⟫ =
        ‖gradf (x' ω)‖ ^ 2 + ⟪gradf (x ω) - gradf (x' ω), gradf (x' ω)⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hcs : |⟪gradf (x ω) - gradf (x' ω), gradf (x' ω)⟫| ≤
        β * ‖x ω - x' ω‖ * ‖gradf (x' ω)‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hf.lipschitz (x ω) (x' ω)) (norm_nonneg _))
    have hnorm_bd : β * ‖x ω - x' ω‖ ≤ (1 / 2 : ℝ) * ‖gradf (x' ω)‖ := by
      have h1 := mul_le_mul_of_nonneg_left (hdist ω) hβ.le
      have h2 : β * (ε / (2 * β)) = ε / 2 := by field_simp [hβ.ne']
      linarith [hgrad ω]
    have h3 : -⟪gradf (x ω) - gradf (x' ω), gradf (x' ω)⟫ ≤ (1 / 2 : ℝ) * ‖gradf (x' ω)‖ ^ 2 :=
      (neg_le_abs _).trans (hcs.trans ((mul_le_mul_of_nonneg_right hnorm_bd
        (norm_nonneg _)).trans_eq (by ring)))
    have hmul : -η * ⟪gradf (x ω), gradf (x' ω)⟫ ≤ -(η / 2) * ‖gradf (x' ω)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : -⟪gradf (x ω), gradf (x' ω)⟫ ≤
        -(1 / 2 : ℝ) * ‖gradf (x' ω)‖ ^ 2) hη0
      linarith
    dsimp only [F0, F1, F2, F3]
    linarith
  have hint := integral_mono (hfxNext_int.sub hfx_int) (((hF0.sub hF1).add hF2).add hF3) hpt
  simp only [Pi.sub_apply, Pi.add_apply] at hint
  have hlhs : ∫ ω, f (x ω - η • (gradf (x' ω) + N ω)) - f (x ω) ∂P =
      (∫ ω, f (x ω - η • (gradf (x' ω) + N ω)) ∂P) - ∫ ω, f (x ω) ∂P :=
    integral_sub hfxNext_int hfx_int
  have hrhs : ∫ ω, ((F0 ω - F1 ω) + F2 ω) + F3 ω ∂P =
      -(η / 2) * (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) +
        (η ^ 2 * β / 2) * ((∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) + ∫ ω, ‖N ω‖ ^ 2 ∂P) := by
    have ha2 := integral_add ((hF0.sub hF1).add hF2) hF3
    have ha1 := integral_add (hF0.sub hF1) hF2
    have hs1 := integral_sub hF0 hF1
    have ha0 := integral_add (hgx'_sq_int.const_mul (-(η / 2)))
      (hgx'_sq_int.const_mul (η ^ 2 * β / 2))
    simp only [Pi.add_apply, Pi.sub_apply] at ha2 ha1 hs1 ha0
    rw [ha2, ha1, hs1]
    dsimp only [F0, F1, F2, F3]
    rw [ha0, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hc1_zero, hc2_zero]
    ring
  rw [hlhs, hrhs] at hint
  have hmain : (∫ ω, f (x ω - η • (gradf (x' ω) + N ω)) ∂P) - ∫ ω, f (x ω) ∂P ≤
      -(η / 2) * (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) +
        (η ^ 2 * β / 2) * (σ ^ 2 + ∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) := by
    have hmul2 := mul_le_mul_of_nonneg_left
      (by linarith : (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) + ∫ ω, ‖N ω‖ ^ 2 ∂P ≤
        σ ^ 2 + ∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P)
      (by positivity : 0 ≤ η ^ 2 * β / 2)
    linarith
  refine ⟨hmain, fun hη ↦ ?_⟩
  have hg_ge : ε ^ 2 ≤ ∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P := by
    have h1 := integral_mono (integrable_const (ε ^ 2)) hgx'_sq_int
      (fun ω ↦ pow_le_pow_left₀ hε.le (hgrad ω).le 2)
    simpa using h1
  have hq := nonconvex_quadratic_eta_bound hβ hε hσ0 hη hg_ge
  linarith

/-- Conditional expectation descent bound for `nonconvexStepDrop` at step `t` under
`IsDelayedStochasticGrad` and `η = pickyNonconvexStepSize β ε σ`. -/
theorem nonconvexStepDrop_condExp_le [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (t : ℕ) :
    (fun ω ↦ (pickyNonconvexStepSize β ε σ / 4) *
        nonconvexUpdateInd gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω *
        ‖gradf (pickyNonconvexStoppedIter gradf d β ε (pickyNonconvexStepSize β ε σ)
          x₀ g (t - d t) ω)‖ ^ 2) ≤ᵐ[P]
      P[nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t | ℱ t] := by
  set η := pickyNonconvexStepSize β ε σ
  set xOrig := pickyNonconvexIter d β ε η x₀ g
  set xStop := pickyNonconvexStoppedIter gradf d β ε η x₀ g
  set ind := nonconvexUpdateInd gradf d β ε η x₀ g t
  obtain ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, hg_unbiased, hg_var⟩ := hmodel
  have hxStop_adp :=
    stronglyAdapted_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hg_meas
  have hxStop_L2 : ∀ s, MemLp (xStop s) 2 P :=
    memLp_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hx₀_L2 hg_meas hg_L2
  have hxOrig_adp := stronglyAdapted_pickyNonconvexIter d β ε η hx₀_meas hg_meas
  have hxOrig_L2 : ∀ s, MemLp (xOrig s) 2 P :=
    memLp_pickyNonconvexIter d β ε η hx₀_meas hx₀_L2 hg_meas hg_L2
  let N : Ω → E := fun ω ↦ g t ω - gradf (xOrig (t - d t) ω)
  have hgrad_orig_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (xOrig (t - d t) ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable
      ((hxOrig_adp (t - d t)).mono (ℱ.mono (Nat.sub_le t (d t))))
  have hgrad_orig_L2 : MemLp (fun ω ↦ gradf (xOrig (t - d t) ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hf (hxOrig_L2 (t - d t))
  have hN_L2 : MemLp N 2 P := (hg_L2 t).sub hgrad_orig_L2
  have hN_zero : P[N | ℱ t] =ᵐ[P] 0 := by
    change P[g t - (fun ω ↦ gradf (xOrig (t - d t) ω)) | ℱ t] =ᵐ[P] 0
    have hsub := condExp_sub ((hg_L2 t).integrable one_le_two)
      (hgrad_orig_L2.integrable one_le_two) (ℱ t)
    have hgrad_ce := condExp_of_stronglyMeasurable (ℱ.le t) hgrad_orig_meas
      (hgrad_orig_L2.integrable one_le_two)
    filter_upwards [hsub, hg_unbiased t] with ω hs hu
    simp only [Pi.sub_apply, Pi.zero_apply] at hs hu ⊢
    rw [hs, hu, hgrad_ce, sub_self]
  have hN_var : P[fun ω ↦ ‖N ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2 := hg_var t
  have hind_meas :=
    stronglyMeasurable_nonconvexUpdateInd hf.continuous_grad d β ε η hx₀_meas hg_meas t
  have hind_01 : ∀ ω, ind ω = 0 ∨ ind ω = 1 := fun ω ↦ by
    dsimp only [ind]; rw [nonconvexUpdateInd_def]; split_ifs <;> simp
  have hind_cond : ∀ ω, ind ω = 1 →
      ‖xStop t ω - xStop (t - d t) ω‖ ≤ ε / (2 * β) ∧ ε < ‖gradf (xStop (t - d t) ω)‖ := by
    intro ω h1
    have hlt_all := nonconvexUpdateInd_eq_one_implies_forall_le_gt gradf d β ε η x₀ g t ω h1
    have hc : ‖xStop t ω - xStop (t - d t) ω‖ ≤ ε / (2 * β) ∧ ε < ‖gradf (xStop t ω)‖ := by
      dsimp only [ind] at h1
      rw [nonconvexUpdateInd_def] at h1
      by_contra h
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at h1
      norm_num at h1
    exact ⟨hc.1, hlt_all (t - d t) (Nat.sub_le t (d t))⟩
  have hxNext : ∀ ω, xStop (t + 1) ω =
      if ind ω = 1 then xStop t ω - η • (gradf (xStop (t - d t) ω) + N ω) else xStop t ω := by
    intro ω
    change pickyNonconvexStoppedIter gradf d β ε η x₀ g (t + 1) ω =
      if ind ω = 1 then xStop t ω - η • (gradf (xStop (t - d t) ω) + N ω) else xStop t ω
    rw [pickyNonconvexStoppedIter_succ]
    by_cases hc : ‖xStop t ω - xStop (t - d t) ω‖ ≤ ε / (2 * β) ∧ ε < ‖gradf (xStop t ω)‖
    · have hind1 : ind ω = 1 := by
        dsimp only [ind]; rw [nonconvexUpdateInd_def]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
      have hgt : ∀ s ≤ t, ε < ‖gradf (xStop s ω)‖ :=
        nonconvexUpdateInd_eq_one_implies_forall_le_gt gradf d β ε η x₀ g t ω hind1
      have heq_orig : xOrig (t - d t) ω = xStop (t - d t) ω :=
        pickyNonconvexIter_eq_pickyNonconvexStoppedIter_of_forall_lt gradf d β ε η x₀ g hd ω
          (fun s hs ↦ hgt s (hs.le.trans (Nat.sub_le t (d t))))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
        ite_eq_left_iff.mpr fun h ↦ absurd hind1 h]
      dsimp only [N]
      rw [heq_orig, add_sub_cancel]
    · have hind0 : ind ω ≠ 1 := by
        dsimp only [ind]; rw [nonconvexUpdateInd_def]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hind0]
  have hloc := local_improvement_condExp hβ hε hσ0 hf (hxStop_adp t)
    ((hxStop_adp (t - d t)).mono (ℱ.mono (Nat.sub_le t (d t))))
    (hxStop_L2 t) (hxStop_L2 (t - d t)) hN_L2 hN_zero hN_var hind_meas hind_01 hind_cond hxNext
  have hdrop_eq : (fun ω ↦ f (xStop t ω) - f (xStop (t + 1) ω)) =
      nonconvexStepDrop f gradf d β ε η x₀ g t := rfl
  rwa [← hdrop_eq]

/-- Expected one-step decrease bound:
`(η / 4) * ∫ ω, ind_t ω * ‖gradf (x_{t - d_t} ω)‖^2 ∂P ≤ ∫ ω, Δ_t ω ∂P`. -/
theorem nonconvexStepDrop_integral_ge [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (t : ℕ) :
    (pickyNonconvexStepSize β ε σ / 4) *
        ∫ ω, nonconvexUpdateInd gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω *
          ‖gradf (pickyNonconvexStoppedIter gradf d β ε (pickyNonconvexStepSize β ε σ)
            x₀ g (t - d t) ω)‖ ^ 2 ∂P ≤
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P := by
  set η := pickyNonconvexStepSize β ε σ
  set xStop := pickyNonconvexStoppedIter gradf d β ε η x₀ g
  set ind := nonconvexUpdateInd gradf d β ε η x₀ g t
  have hcond := nonconvexStepDrop_condExp_le hβ hε hσ0 hf hmodel t
  obtain ⟨_, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := hmodel
  have hxStop_L2 := memLp_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hx₀_L2
    hg_meas hg_L2
  have hind_meas :=
    stronglyMeasurable_nonconvexUpdateInd hf.continuous_grad d β ε η hx₀_meas hg_meas t
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradf (xStop (t - d t) ω)‖ ^ 2) P :=
    (memLp_grad_of_hasLipschitzGrad hf (hxStop_L2 (t - d t))).integrable_norm_pow (by norm_num)
  have hbd_ind : ∀ ω, ‖ind ω‖ ≤ 1 := fun ω ↦ by
    dsimp only [ind]; rw [nonconvexUpdateInd_def]; split_ifs <;> norm_num
  have hLHS_int : Integrable (fun ω ↦ (η / 4) * ind ω * ‖gradf (xStop (t - d t) ω)‖ ^ 2) P := by
    have h1 := hgrad_sq_int.bdd_mul (hind_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall hbd_ind)
    exact (h1.const_mul (η / 4)).congr (Eventually.of_forall fun ω ↦ by ring)
  have hint := integral_mono_ae hLHS_int integrable_condExp hcond
  rw [integral_condExp (ℱ.le t)] at hint
  have hpull : ∫ ω, (η / 4) * ind ω * ‖gradf (xStop (t - d t) ω)‖ ^ 2 ∂P =
      (η / 4) * ∫ ω, ind ω * ‖gradf (xStop (t - d t) ω)‖ ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  linarith

/-- Nonnegativity of `∫ ω, nonconvexStepDrop ... t ω ∂P` (`E[Δ_t] ≥ 0`). -/
theorem nonconvexStepDrop_integral_nonneg [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (t : ℕ) :
    0 ≤ ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P := by
  have hge := nonconvexStepDrop_integral_ge hβ hε hσ0 hf hmodel t
  have hη0 := pickyNonconvexStepSize_nonneg hβ.le (ε := ε) (σ := σ)
  have hnn : 0 ≤ (pickyNonconvexStepSize β ε σ / 4) *
      ∫ ω, nonconvexUpdateInd gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω *
        ‖gradf (pickyNonconvexStoppedIter gradf d β ε (pickyNonconvexStepSize β ε σ)
          x₀ g (t - d t) ω)‖ ^ 2 ∂P :=
    mul_nonneg (div_nonneg hη0 (by norm_num))
      (integral_nonneg fun ω ↦ mul_nonneg (nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)
        (sq_nonneg _))
  exact hnn.trans hge

/-- Total expected decrease bound `∑ t < T, E[Δ_t] ≤ F` when `f` is nonnegative and
`f(x₀ ω) ≤ F` everywhere. -/
theorem sum_nonconvexStepDrop_integral_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β F : ℝ} (ε : ℝ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hf_nonneg : ∀ x, 0 ≤ f x) {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (hg_L2 : ∀ t, MemLp (g t) 2 P)
    (hF : ∀ ω, f (x₀ ω) ≤ F) (η : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g t ω ∂P ≤ F := by
  have hxStop_L2 := memLp_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hx₀_L2
    hg_meas hg_L2
  have hdrop_int : ∀ t, Integrable (nonconvexStepDrop f gradf d β ε η x₀ g t) P := fun t ↦
    (integrable_of_hasLipschitzGrad hf (hxStop_L2 t)).sub
      (integrable_of_hasLipschitzGrad hf (hxStop_L2 (t + 1)))
  rw [← integral_finsetSum _ (fun t _ ↦ hdrop_int t)]
  have hpt : ∀ ω, ∑ t ∈ Finset.range T, nonconvexStepDrop f gradf d β ε η x₀ g t ω ≤ F := fun ω ↦ by
    rw [sum_nonconvexStepDrop]
    linarith [hF ω, hf_nonneg (pickyNonconvexStoppedIter gradf d β ε η x₀ g T ω)]
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      nonconvexStepDrop f gradf d β ε η x₀ g t ω) P := by
    have h : (fun ω ↦ ∑ t ∈ Finset.range T, nonconvexStepDrop f gradf d β ε η x₀ g t ω) =
        ∑ t ∈ Finset.range T, nonconvexStepDrop f gradf d β ε η x₀ g t := by
      ext ω; simp
    rw [h]
    exact integrable_finsetSum' (Finset.range T) (fun t _ ↦ hdrop_int t)
  calc ∫ ω, ∑ t ∈ Finset.range T, nonconvexStepDrop f gradf d β ε η x₀ g t ω ∂P
      ≤ ∫ _, F ∂P := integral_mono hsum_int (integrable_const F) hpt
    _ = F := by simp

end LocalImprovement

end Papers.arxiv_2106_11879
