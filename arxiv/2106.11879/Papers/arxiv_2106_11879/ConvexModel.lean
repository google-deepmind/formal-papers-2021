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
public import Papers.arxiv_2106_11879.NonconvexModel

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Convex Picky SGD: Model, Trajectories, and Stale-Descent Lemma

Formalization of the algorithm definition, stopped analysis trajectory, measurability/L² bounds,
repaired convex smoothness inequalities (`\cref{eq:convex-fact}`), and repaired stale-descent
lemma (`\cref{lem:convex-loacl_improvement}`) from Appendix Section A (`` in
`supplementary_neurips.tex`) of *Asynchronous Stochastic Optimization Robust to Arbitrary Delays*
(`arXiv:2106.11879v2`).

## Main declarations

* `Papers.arxiv_2106_11879.pickyConvexStepSize`: step size
  $\eta = \min\{\frac{1}{16\beta}, \frac{\epsilon}{8\sigma^2}\}$ (defined piecewise at
  $\sigma^2 \le 2\beta\epsilon$ so $\sigma = 0$ evaluates to $\frac{1}{16\beta}$ without
  division by zero).
* `Papers.arxiv_2106_11879.pickyConvexIter`,
  `Papers.arxiv_2106_11879.pickyConvexStoppedIter`: convex Picky SGD
  (`\cref{alg:sgd-convex-with-delays}`) with threshold $\sqrt{\epsilon/(8\beta)}$ and its stopped
  analysis variant halting when $f(x_t) - f(x_\star) \le \epsilon$, plus exact hitting
  equivalence (`exists_subopt_le_iff_stopped`, `forall_subopt_gt_iff_stopped`).
* `Papers.arxiv_2106_11879.convex_smooth_subopt_bounds`: repaired `\cref{eq:convex-fact}`,
  $\|\nabla f(x)\|^2 / (2\beta) \le f(x) - f(x_\star) \le \langle \nabla f(x), x - x_\star\rangle$.
* `Papers.arxiv_2106_11879.convex_local_improvement_pointwise`,
  `Papers.arxiv_2106_11879.convex_local_improvement_condExp`,
  `Papers.arxiv_2106_11879.convexStepDrop_condExp_le`,
  `Papers.arxiv_2106_11879.convexStepDrop_integral_ge`,
  `Papers.arxiv_2106_11879.sum_convexStepDrop_integral_le`: repaired
  `\cref{lem:convex-loacl_improvement}` and telescoping potential bounds.

## Formalization Notes

* `` (`supplementary_neurips.tex:89`) misprinted the upper bound as
  $\nabla f(x) \cdot (f(x) - f(x_\star))$; repaired to $\langle \nabla f(x), x - x_\star\rangle$.
* `` (`supplementary_neurips.tex:98-118`) used threshold
  $\epsilon / (4\beta)$ instead of $\sqrt{\epsilon / (8\beta)}$ and dropped factors of $1/\beta$ and
  $2$ in the intermediate quadratic distance bound; repaired in
  `convex_local_improvement_pointwise`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2106_11879

section StepSize

/-- Step size $\eta = \min\{\frac{1}{16\beta}, \frac{\epsilon}{8\sigma^2}\}$ for convex Picky SGD,
defined piecewise so $\sigma = 0$ evaluates to $\frac{1}{16\beta}$ without division by zero. -/
noncomputable def pickyConvexStepSize (β ε σ : ℝ) : ℝ :=
  if σ ^ 2 ≤ 2 * β * ε then 1 / (16 * β) else ε / (8 * σ ^ 2)

/-- Defining formula for `pickyConvexStepSize`. -/
theorem pickyConvexStepSize_def (β ε σ : ℝ) :
    pickyConvexStepSize β ε σ =
      if σ ^ 2 ≤ 2 * β * ε then 1 / (16 * β) else ε / (8 * σ ^ 2) := rfl

/-- In the low-noise regime `σ ^ 2 ≤ 2 * β * ε`, `pickyConvexStepSize β ε σ = 1 / (16 * β)`. -/
@[simp, grind =]
theorem pickyConvexStepSize_of_le {β ε σ : ℝ} (h : σ ^ 2 ≤ 2 * β * ε) :
    pickyConvexStepSize β ε σ = 1 / (16 * β) := by unfold pickyConvexStepSize; simp [h]

/-- In the high-noise regime `2 * β * ε < σ ^ 2`,
`pickyConvexStepSize β ε σ = ε / (8 * σ ^ 2)`. -/
@[simp, grind =]
theorem pickyConvexStepSize_of_lt {β ε σ : ℝ} (h : 2 * β * ε < σ ^ 2) :
    pickyConvexStepSize β ε σ = ε / (8 * σ ^ 2) := by
  unfold pickyConvexStepSize; simp [not_le.mpr h]

/-- For `0 < β` and `0 < σ`, `pickyConvexStepSize` equals
`min (1 / (16 * β)) (ε / (8 * σ ^ 2))`. -/
theorem pickyConvexStepSize_eq_min {β ε σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    pickyConvexStepSize β ε σ = min (1 / (16 * β)) (ε / (8 * σ ^ 2)) := by
  by_cases h : σ ^ 2 ≤ 2 * β * ε
  · rw [pickyConvexStepSize_of_le h, min_eq_left]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · have hlt : 2 * β * ε < σ ^ 2 := not_le.mp h
    rw [pickyConvexStepSize_of_lt hlt, min_eq_right]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Positivity of `pickyConvexStepSize β ε σ` for `0 < β` and `0 < ε`. -/
theorem pickyConvexStepSize_pos {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    0 < pickyConvexStepSize β ε σ := by
  by_cases h : σ ^ 2 ≤ 2 * β * ε
  · rw [pickyConvexStepSize_of_le h]; positivity
  · have hlt : 2 * β * ε < σ ^ 2 := not_le.mp h
    have hσ2 : 0 < σ ^ 2 := (by positivity : 0 < 2 * β * ε).trans hlt
    rw [pickyConvexStepSize_of_lt hlt]; positivity

/-- Nonnegativity of `pickyConvexStepSize β ε σ` for `0 ≤ β` and `0 ≤ ε`. -/
theorem pickyConvexStepSize_nonneg {β ε σ : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) :
    0 ≤ pickyConvexStepSize β ε σ := by
  by_cases h : σ ^ 2 ≤ 2 * β * ε
  · rw [pickyConvexStepSize_of_le h]; positivity
  · rw [pickyConvexStepSize_of_lt (not_le.mp h)]; positivity

end StepSize

section Trajectories

variable {Ω E : Type*}

/-- Convex Picky SGD iterate sequence (0-indexed):
updates `x (t + 1) = x t - η • g t` if `‖x t - x (t - d t)‖ ≤ Real.sqrt (ε / (8 * β))`,
else `x (t + 1) = x t`. -/
noncomputable def pickyConvexIter [NormedAddCommGroup E] [Module ℝ E]
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) : ℕ → Ω → E
  | 0, ω => x₀ ω
  | t + 1, ω =>
      let xt := pickyConvexIter d β ε η x₀ g t ω
      let x't := pickyConvexIter d β ε η x₀ g (t - d t) ω
      if ‖xt - x't‖ ≤ Real.sqrt (ε / (8 * β)) then xt - η • g t ω else xt

/-- Defining formula for `pickyConvexIter` at `0`. -/
@[simp, grind =]
theorem pickyConvexIter_zero [NormedAddCommGroup E] [Module ℝ E]
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (ω : Ω) :
    pickyConvexIter d β ε η x₀ g 0 ω = x₀ ω := by rw [pickyConvexIter]

/-- Step recurrence for `pickyConvexIter`. -/
theorem pickyConvexIter_succ [NormedAddCommGroup E] [Module ℝ E]
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    pickyConvexIter d β ε η x₀ g (t + 1) ω =
      if ‖pickyConvexIter d β ε η x₀ g t ω -
          pickyConvexIter d β ε η x₀ g (t - d t) ω‖ ≤ Real.sqrt (ε / (8 * β)) then
        pickyConvexIter d β ε η x₀ g t ω - η • g t ω
      else pickyConvexIter d β ε η x₀ g t ω := by conv_lhs => rw [pickyConvexIter]

/-- Auxiliary stopped variant of convex Picky SGD: freezes at `x_t` whenever either
`‖x_t - x_{t - d_t}‖ > Real.sqrt (ε / (8 * β))` or `f (x_t) - f xStar ≤ ε`. -/
noncomputable def pickyConvexStoppedIter [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) :
    ℕ → Ω → E
  | 0, ω => x₀ ω
  | t + 1, ω =>
      let xt := pickyConvexStoppedIter f xStar d β ε η x₀ g t ω
      let x't := pickyConvexStoppedIter f xStar d β ε η x₀ g (t - d t) ω
      if ‖xt - x't‖ ≤ Real.sqrt (ε / (8 * β)) ∧ ε < f xt - f xStar then
        xt - η • g t ω else xt

/-- Defining formula for `pickyConvexStoppedIter` at `0`. -/
@[simp, grind =]
theorem pickyConvexStoppedIter_zero [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (ω : Ω) :
    pickyConvexStoppedIter f xStar d β ε η x₀ g 0 ω = x₀ ω := by rw [pickyConvexStoppedIter]

/-- Step recurrence for `pickyConvexStoppedIter`. -/
theorem pickyConvexStoppedIter_succ [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    pickyConvexStoppedIter f xStar d β ε η x₀ g (t + 1) ω =
      if ‖pickyConvexStoppedIter f xStar d β ε η x₀ g t ω -
          pickyConvexStoppedIter f xStar d β ε η x₀ g (t - d t) ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧
          ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar then
        pickyConvexStoppedIter f xStar d β ε η x₀ g t ω - η • g t ω
      else pickyConvexStoppedIter f xStar d β ε η x₀ g t ω := by
  conv_lhs => rw [pickyConvexStoppedIter]

/-- Indicator of whether the stopped convex variant takes a gradient step at time `t`. -/
noncomputable def convexUpdateInd [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : ℝ :=
  if ‖pickyConvexStoppedIter f xStar d β ε η x₀ g t ω -
      pickyConvexStoppedIter f xStar d β ε η x₀ g (t - d t) ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧
      ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar then 1 else 0

/-- Defining formula for `convexUpdateInd`. -/
theorem convexUpdateInd_def [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    convexUpdateInd f xStar d β ε η x₀ g t ω =
      if ‖pickyConvexStoppedIter f xStar d β ε η x₀ g t ω -
          pickyConvexStoppedIter f xStar d β ε η x₀ g (t - d t) ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧
          ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar then 1 else 0 := rfl

/-- `convexUpdateInd` takes values in `{0, 1}`. -/
theorem convexUpdateInd_zero_or_one [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    convexUpdateInd f xStar d β ε η x₀ g t ω = 0 ∨
      convexUpdateInd f xStar d β ε η x₀ g t ω = 1 := by
  rw [convexUpdateInd_def]; split_ifs <;> simp

/-- `convexUpdateInd` is nonnegative. -/
theorem convexUpdateInd_nonneg [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : 0 ≤ convexUpdateInd f xStar d β ε η x₀ g t ω := by
  rw [convexUpdateInd_def]; split_ifs <;> norm_num

/-- `convexUpdateInd` is at most `1`. -/
theorem convexUpdateInd_le_one [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : convexUpdateInd f xStar d β ε η x₀ g t ω ≤ 1 := by
  rw [convexUpdateInd_def]; split_ifs <;> norm_num

/-- Norm bound `‖convexUpdateInd ... t ω‖ ≤ 1`. -/
theorem norm_convexUpdateInd_le_one [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : ‖convexUpdateInd f xStar d β ε η x₀ g t ω‖ ≤ 1 := by
  rcases convexUpdateInd_zero_or_one f xStar d β ε η x₀ g t ω with h | h <;> simp [h]

/-- Characterization of `convexUpdateInd ... t ω = 1`. -/
theorem convexUpdateInd_eq_one_iff [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    convexUpdateInd f xStar d β ε η x₀ g t ω = 1 ↔
      ‖pickyConvexStoppedIter f xStar d β ε η x₀ g t ω -
          pickyConvexStoppedIter f xStar d β ε η x₀ g (t - d t) ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧
        ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar := by
  rw [convexUpdateInd_def]; split_ifs with h <;> simp [h]

/-- Characterization of `convexUpdateInd ... t ω = 0`. -/
theorem convexUpdateInd_eq_zero_iff [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    convexUpdateInd f xStar d β ε η x₀ g t ω = 0 ↔
      ¬ (‖pickyConvexStoppedIter f xStar d β ε η x₀ g t ω -
          pickyConvexStoppedIter f xStar d β ε η x₀ g (t - d t) ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧
        ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar) := by
  rw [convexUpdateInd_def]; split_ifs with h <;> simp [h]

/-- Once `f (x_s) - f xStar ≤ ε` for the stopped variant, all future iterates equal `x_s`. -/
theorem pickyConvexStoppedIter_eq_of_le [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (ω : Ω)
    {s : ℕ} (hs : f (pickyConvexStoppedIter f xStar d β ε η x₀ g s ω) - f xStar ≤ ε) :
    ∀ t ≥ s, pickyConvexStoppedIter f xStar d β ε η x₀ g t ω =
      pickyConvexStoppedIter f xStar d β ε η x₀ g s ω := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      rw [pickyConvexStoppedIter_succ, ih]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hs)

/-- If `convexUpdateInd ... t ω = 1`, then `ε < f (x_s) - f xStar` for every `s ≤ t`. -/
theorem convexUpdateInd_eq_one_implies_forall_le_gt [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) (hI : convexUpdateInd f xStar d β ε η x₀ g t ω = 1) :
    ∀ s ≤ t, ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g s ω) - f xStar := by
  have hcond := (convexUpdateInd_eq_one_iff f xStar d β ε η x₀ g t ω).mp hI
  intro s hs; by_contra hle; rw [not_lt] at hle
  rw [pickyConvexStoppedIter_eq_of_le f xStar d β ε η x₀ g ω hle t hs] at hcond
  exact absurd hcond.2 (not_lt.mpr hle)

/-- Up to the first time `f (x_s) - f xStar ≤ ε` is reached, the original and stopped convex
trajectories agree identically. -/
theorem pickyConvexStoppedIter_eq_pickyConvexIter_of_forall_lt [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (_hd : ∀ t, d t ≤ t) (ω : Ω) {t : ℕ}
    (hgt : ∀ s < t, ε < f (pickyConvexIter d β ε η x₀ g s ω) - f xStar) :
    pickyConvexStoppedIter f xStar d β ε η x₀ g t ω = pickyConvexIter d β ε η x₀ g t ω := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [pickyConvexStoppedIter_zero, pickyConvexIter_zero]
    | succ m =>
      have hm := ih m (Nat.lt_succ_self m) fun s hs ↦ hgt s (hs.trans (Nat.lt_succ_self m))
      have hmd := ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m))) fun s hs ↦
        hgt s (lt_of_lt_of_le hs ((Nat.sub_le m (d m)).trans (Nat.le_succ m)))
      have hmgt : ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g m ω) - f xStar := by
        rw [hm]; exact hgt m (Nat.lt_succ_self m)
      rw [pickyConvexStoppedIter_succ, pickyConvexIter_succ, hm, hmd]
      by_cases hc : ‖pickyConvexIter d β ε η x₀ g m ω -
          pickyConvexIter d β ε η x₀ g (m - d m) ω‖ ≤ Real.sqrt (ε / (8 * β))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc, by rw [← hm]; exact hmgt⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hc, ite_eq_right_iff.mpr fun h ↦ absurd h hc]

/-- Reverse trajectory agreement: if `ε < f (x_stop s) - f xStar` for all `s < t`, then the
stopped and original convex trajectories coincide at `t`. -/
theorem pickyConvexIter_eq_pickyConvexStoppedIter_of_forall_lt [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (_hd : ∀ t, d t ≤ t) (ω : Ω) {t : ℕ}
    (hgt : ∀ s < t, ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g s ω) - f xStar) :
    pickyConvexIter d β ε η x₀ g t ω = pickyConvexStoppedIter f xStar d β ε η x₀ g t ω := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [pickyConvexIter_zero, pickyConvexStoppedIter_zero]
    | succ m =>
      have hm := ih m (Nat.lt_succ_self m) fun s hs ↦ hgt s (hs.trans (Nat.lt_succ_self m))
      have hmd := ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m))) fun s hs ↦
        hgt s (lt_of_lt_of_le hs ((Nat.sub_le m (d m)).trans (Nat.le_succ m)))
      have hmgt := hgt m (Nat.lt_succ_self m)
      rw [pickyConvexIter_succ, pickyConvexStoppedIter_succ, hm, hmd]
      by_cases hc : ‖pickyConvexStoppedIter f xStar d β ε η x₀ g m ω -
          pickyConvexStoppedIter f xStar d β ε η x₀ g (m - d m) ω‖ ≤ Real.sqrt (ε / (8 * β))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc, hmgt⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hc]

/-- Exact hitting equivalence between convex Picky SGD and its stopped analysis variant:
`(∃ t < T, f (x_orig t ω) - f xStar ≤ ε) ↔ (∃ t < T, f (x_stop t ω) - f xStar ≤ ε)`. -/
theorem exists_subopt_le_iff_stopped [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (hd : ∀ t, d t ≤ t) (T : ℕ) (ω : Ω) :
    (∃ t < T, f (pickyConvexIter d β ε η x₀ g t ω) - f xStar ≤ ε) ↔
      (∃ t < T, f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar ≤ ε) := by
  classical
  constructor
  · intro h; let t0 := Nat.find h; have ht0 := Nat.find_spec h
    have hmin : ∀ s < t0, ε < f (pickyConvexIter d β ε η x₀ g s ω) - f xStar := fun s hs ↦ by
      by_contra hle; exact Nat.find_min h hs ⟨hs.trans ht0.1, not_lt.mp hle⟩
    refine ⟨t0, ht0.1, ?_⟩
    rw [pickyConvexStoppedIter_eq_pickyConvexIter_of_forall_lt f xStar d β ε η x₀ g hd ω hmin]
    exact ht0.2
  · intro h; let t0 := Nat.find h; have ht0 := Nat.find_spec h
    have hmin : ∀ s < t0,
        ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g s ω) - f xStar := fun s hs ↦ by
      by_contra hle; exact Nat.find_min h hs ⟨hs.trans ht0.1, not_lt.mp hle⟩
    refine ⟨t0, ht0.1, ?_⟩
    rw [pickyConvexIter_eq_pickyConvexStoppedIter_of_forall_lt f xStar d β ε η x₀ g hd ω hmin]
    exact ht0.2

/-- Complement form of `exists_subopt_le_iff_stopped`. -/
theorem forall_subopt_gt_iff_stopped [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (hd : ∀ t, d t ≤ t) (T : ℕ) (ω : Ω) :
    (∀ t < T, ε < f (pickyConvexIter d β ε η x₀ g t ω) - f xStar) ↔
      (∀ t < T, ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar) := by
  simpa only [not_exists, not_and, not_le] using
    not_congr (exists_subopt_le_iff_stopped f xStar d β ε η x₀ g hd T ω)

/-- One-step squared distance decrease
$\Delta_t = \|x_t - x_\star\|^2 - \|x_{t+1} - x_\star\|^2$ for the stopped convex trajectory. -/
noncomputable def convexStepDrop [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) : ℝ :=
  ‖pickyConvexStoppedIter f xStar d β ε η x₀ g t ω - xStar‖ ^ 2 -
    ‖pickyConvexStoppedIter f xStar d β ε η x₀ g (t + 1) ω - xStar‖ ^ 2

/-- Defining formula for `convexStepDrop`. -/
theorem convexStepDrop_def [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    convexStepDrop f xStar d β ε η x₀ g t ω =
      ‖pickyConvexStoppedIter f xStar d β ε η x₀ g t ω - xStar‖ ^ 2 -
        ‖pickyConvexStoppedIter f xStar d β ε η x₀ g (t + 1) ω - xStar‖ ^ 2 := rfl

/-- When `convexUpdateInd ... t ω = 0`, `convexStepDrop ... t ω = 0`. -/
theorem convexStepDrop_eq_zero_of_ind_zero [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) (h0 : convexUpdateInd f xStar d β ε η x₀ g t ω = 0) :
    convexStepDrop f xStar d β ε η x₀ g t ω = 0 := by
  have hnot := (convexUpdateInd_eq_zero_iff f xStar d β ε η x₀ g t ω).mp h0
  rw [convexStepDrop_def, pickyConvexStoppedIter_succ,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_self]

/-- Telescoping sum of `convexStepDrop` from `0` to `T - 1`. -/
theorem sum_convexStepDrop [NormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range T, convexStepDrop f xStar d β ε η x₀ g t ω =
      ‖x₀ ω - xStar‖ ^ 2 - ‖pickyConvexStoppedIter f xStar d β ε η x₀ g T ω - xStar‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, convexStepDrop_def]; ring

end Trajectories

section MeasurabilityAndIntegrability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong adaptedness of `pickyConvexIter`. -/
theorem stronglyAdapted_pickyConvexIter {ℱ : Filtration ℕ mΩ}
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) {g : ℕ → Ω → E}
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) :
    StronglyAdapted ℱ (pickyConvexIter d β ε η x₀ g) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [show pickyConvexIter d β ε η x₀ g 0 = x₀ from
        funext (pickyConvexIter_zero d β ε η x₀ g)]; exact hx₀
    | succ m =>
      have hm := (ih m (Nat.lt_succ_self m)).mono (ℱ.mono (Nat.le_succ m))
      have hmd := (ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m)))).mono
        (ℱ.mono (Nat.le_trans (Nat.sub_le m (d m)) (Nat.le_succ m)))
      have hset : MeasurableSet[ℱ (m + 1)]
          {ω | ‖pickyConvexIter d β ε η x₀ g m ω -
            pickyConvexIter d β ε η x₀ g (m - d m) ω‖ ≤ Real.sqrt (ε / (8 * β))} :=
        measurableSet_le (hm.sub hmd).norm.measurable measurable_const
      rw [show pickyConvexIter d β ε η x₀ g (m + 1) = fun ω ↦
          if ‖pickyConvexIter d β ε η x₀ g m ω -
              pickyConvexIter d β ε η x₀ g (m - d m) ω‖ ≤ Real.sqrt (ε / (8 * β)) then
            pickyConvexIter d β ε η x₀ g m ω - η • g m ω
          else pickyConvexIter d β ε η x₀ g m ω from funext (pickyConvexIter_succ d β ε η x₀ g m)]
      exact StronglyMeasurable.ite hset (hm.sub ((hg m).const_smul η)) hm

/-- `L^2` membership of `pickyConvexIter` from `StronglyAdapted` and `L^2` inputs. -/
theorem memLp_pickyConvexIter {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hg_L2 : ∀ t, MemLp (g t) 2 P) (t : ℕ) :
    MemLp (pickyConvexIter d β ε η x₀ g t) 2 P := by
  have hadp := stronglyAdapted_pickyConvexIter d β ε η hx₀_meas hg_meas
  induction t with
  | zero =>
      rw [show pickyConvexIter d β ε η x₀ g 0 = x₀ from
        funext (pickyConvexIter_zero d β ε η x₀ g)]; exact hx₀_L2
  | succ m ih =>
      have hdom : MemLp (fun ω ↦ ‖pickyConvexIter d β ε η x₀ g m ω‖ + |η| * ‖g m ω‖) 2 P :=
        ih.norm.add ((hg_L2 m).norm.const_mul |η|)
      refine hdom.mono' ((hadp (m + 1)).mono (ℱ.le (m + 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [pickyConvexIter_succ]; split_ifs
      · refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      · exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg η) (norm_nonneg _))

/-- Strong adaptedness of `pickyConvexStoppedIter` when `f` is continuous. -/
theorem stronglyAdapted_pickyConvexStoppedIter {ℱ : Filtration ℕ mΩ}
    {f : E → ℝ} (hf_cont : Continuous f) (xStar : E)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) {g : ℕ → Ω → E}
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) :
    StronglyAdapted ℱ (pickyConvexStoppedIter f xStar d β ε η x₀ g) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [show pickyConvexStoppedIter f xStar d β ε η x₀ g 0 = x₀ from
        funext (pickyConvexStoppedIter_zero f xStar d β ε η x₀ g)]; exact hx₀
    | succ m =>
      have hm := (ih m (Nat.lt_succ_self m)).mono (ℱ.mono (Nat.le_succ m))
      have hmd := (ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m)))).mono
        (ℱ.mono (Nat.le_trans (Nat.sub_le m (d m)) (Nat.le_succ m)))
      have hs1 : MeasurableSet[ℱ (m + 1)]
          {ω | ‖pickyConvexStoppedIter f xStar d β ε η x₀ g m ω -
            pickyConvexStoppedIter f xStar d β ε η x₀ g (m - d m) ω‖ ≤
              Real.sqrt (ε / (8 * β))} :=
        measurableSet_le (hm.sub hmd).norm.measurable measurable_const
      have hs2 : MeasurableSet[ℱ (m + 1)]
          {ω | ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g m ω) - f xStar} :=
        measurableSet_lt measurable_const
          ((hf_cont.comp_stronglyMeasurable hm).sub stronglyMeasurable_const).measurable
      rw [show pickyConvexStoppedIter f xStar d β ε η x₀ g (m + 1) = fun ω ↦
          if ‖pickyConvexStoppedIter f xStar d β ε η x₀ g m ω -
              pickyConvexStoppedIter f xStar d β ε η x₀ g (m - d m) ω‖ ≤
                Real.sqrt (ε / (8 * β)) ∧
              ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g m ω) - f xStar then
            pickyConvexStoppedIter f xStar d β ε η x₀ g m ω - η • g m ω
          else pickyConvexStoppedIter f xStar d β ε η x₀ g m ω from
        funext (pickyConvexStoppedIter_succ f xStar d β ε η x₀ g m)]
      exact StronglyMeasurable.ite (hs1.inter hs2) (hm.sub ((hg m).const_smul η)) hm

/-- Strong `ℱ t`-measurability of `convexUpdateInd ... t`. -/
theorem stronglyMeasurable_convexUpdateInd {ℱ : Filtration ℕ mΩ}
    {f : E → ℝ} (hf_cont : Continuous f) (xStar : E)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) {g : ℕ → Ω → E}
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (convexUpdateInd f xStar d β ε η x₀ g t) := by
  have hadp := stronglyAdapted_pickyConvexStoppedIter hf_cont xStar d β ε η hx₀ hg
  have ht := hadp t
  have htd := (hadp (t - d t)).mono (ℱ.mono (Nat.sub_le t (d t)))
  have hs1 : MeasurableSet[ℱ t]
      {ω | ‖pickyConvexStoppedIter f xStar d β ε η x₀ g t ω -
        pickyConvexStoppedIter f xStar d β ε η x₀ g (t - d t) ω‖ ≤
          Real.sqrt (ε / (8 * β))} :=
    measurableSet_le (ht.sub htd).norm.measurable measurable_const
  have hs2 : MeasurableSet[ℱ t]
      {ω | ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar} :=
    measurableSet_lt measurable_const
      ((hf_cont.comp_stronglyMeasurable ht).sub stronglyMeasurable_const).measurable
  exact StronglyMeasurable.ite (hs1.inter hs2) stronglyMeasurable_const stronglyMeasurable_const

/-- `L^2` membership of `pickyConvexStoppedIter`. -/
theorem memLp_pickyConvexStoppedIter {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {f : E → ℝ} (hf_cont : Continuous f) (xStar : E)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hg_L2 : ∀ t, MemLp (g t) 2 P) (t : ℕ) :
    MemLp (pickyConvexStoppedIter f xStar d β ε η x₀ g t) 2 P := by
  have hadp := stronglyAdapted_pickyConvexStoppedIter hf_cont xStar d β ε η hx₀_meas hg_meas
  induction t with
  | zero =>
      rw [show pickyConvexStoppedIter f xStar d β ε η x₀ g 0 = x₀ from
        funext (pickyConvexStoppedIter_zero f xStar d β ε η x₀ g)]; exact hx₀_L2
  | succ m ih =>
      have hdom : MemLp
          (fun ω ↦ ‖pickyConvexStoppedIter f xStar d β ε η x₀ g m ω‖ + |η| * ‖g m ω‖) 2 P :=
        ih.norm.add ((hg_L2 m).norm.const_mul |η|)
      refine hdom.mono' ((hadp (m + 1)).mono (ℱ.le (m + 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [pickyConvexStoppedIter_succ]; split_ifs
      · refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      · exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg η) (norm_nonneg _))

/-- Integrability of `convexUpdateInd ... t` under any finite measure. -/
theorem integrable_convexUpdateInd (P : Measure Ω) [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} (hf_cont : Continuous f) (xStar : E)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (t : ℕ) :
    Integrable (convexUpdateInd f xStar d β ε η x₀ g t) P := by
  have hind := stronglyMeasurable_convexUpdateInd hf_cont xStar d β ε η hx₀_meas hg_meas t
  exact ((memLp_const (1 : ℝ)).mono' (hind.mono (ℱ.le t)).aestronglyMeasurable
    (ae_of_all P (norm_convexUpdateInd_le_one f xStar d β ε η x₀ g t))).integrable one_le_two

/-- Integrability of `convexUpdateInd ... t ω * (f (xStop (t - d t) ω) - f xStar)`. -/
theorem integrable_ind_mul_subopt {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {β : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad β f gradf) (xStar : E) (d : ℕ → ℕ) (ε η : ℝ)
    {x₀ : Ω → E} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hg_L2 : ∀ t, MemLp (g t) 2 P) (t : ℕ) :
    Integrable (fun ω ↦ convexUpdateInd f xStar d β ε η x₀ g t ω *
      (f (pickyConvexStoppedIter f xStar d β ε η x₀ g (t - d t) ω) - f xStar)) P := by
  have hxStop_L2 := memLp_pickyConvexStoppedIter hf.continuous xStar d β ε η hx₀_meas hx₀_L2
    hg_meas hg_L2 (t - d t)
  have hsub := (integrable_of_hasLipschitzGrad hf hxStop_L2).sub (integrable_const (f xStar))
  have hind := stronglyMeasurable_convexUpdateInd hf.continuous xStar d β ε η hx₀_meas hg_meas t
  exact hsub.bdd_mul (hind.mono (ℱ.le t)).aestronglyMeasurable
    (ae_of_all P (norm_convexUpdateInd_le_one f xStar d β ε η x₀ g t))

end MeasurabilityAndIntegrability

section ConvexSmoothnessAndLocalImprovement

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Smooth convex suboptimality inequalities:** for a convex `β`-smooth function `f` with global
minimizer `xStar` and `0 < β`,
`‖gradf x‖ ^ 2 / (2 * β) ≤ f x - f xStar ∧ f x - f xStar ≤ ⟪gradf x, x - xStar⟫`. -/
theorem convex_smooth_subopt_bounds {β : ℝ} (hβ : 0 < β) {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad β f gradf) (hconv : ConvexOn ℝ Set.univ f)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) (x : E) :
    ‖gradf x‖ ^ 2 / (2 * β) ≤ f x - f xStar ∧ f x - f xStar ≤ ⟪gradf x, x - xStar⟫ := by
  constructor
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin x
  · have hle := hconv.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt x) xStar
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hle; linarith

private lemma norm_sub_smul_add_sq (v g n : E) (η : ℝ) :
    ‖v - η • (g + n)‖ ^ 2 = (‖v‖ ^ 2 - 2 * η * ⟪g, v⟫ + η ^ 2 * ‖g‖ ^ 2) -
      2 * η * ⟪v, n⟫ + 2 * η ^ 2 * ⟪g, n⟫ + η ^ 2 * ‖n‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    inner_add_right, norm_add_sq_real, real_inner_comm v g]
  ring

private lemma convex_inner_grad_sub_le {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar x x' : E} (hmin : IsMinOn f Set.univ xStar)
    (hdist : ‖x - x'‖ ≤ Real.sqrt (ε / (8 * β))) (hsubopt : ε < f x' - f xStar) :
    -⟪gradf x', x - xStar⟫ ≤ -(1 / 2 : ℝ) * (f x' - f xStar) := by
  obtain ⟨_, hupp⟩ := convex_smooth_subopt_bounds hβ hf hconv hmin x'
  have hsub_pos : 0 < f x' - f xStar := hε.trans hsubopt
  have hsplit : -⟪gradf x', x - xStar⟫ = -⟪gradf x', x' - xStar⟫ + ⟪gradf x', x' - x⟫ := by
    rw [show x - xStar = (x' - xStar) - (x' - x) by abel, inner_sub_right]; ring
  have hgrad_bd : ‖gradf x'‖ ≤ Real.sqrt (2 * β * (f x' - f xStar)) :=
    Real.le_sqrt_of_sq_le (hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin x')
  have hdist_bd : ‖x - x'‖ ≤ Real.sqrt ((f x' - f xStar) / (8 * β)) :=
    hdist.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsubopt.le (by positivity)))
  have hsq_eq : Real.sqrt (2 * β * (f x' - f xStar)) *
      Real.sqrt ((f x' - f xStar) / (8 * β)) = (f x' - f xStar) / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (2 * β * (f x' - f xStar)) * ((f x' - f xStar) / (8 * β)) =
        ((f x' - f xStar) / 2) ^ 2 := by field_simp [hβ.ne']; ring
    rw [heq, Real.sqrt_sq (by linarith)]
  have hprod : ‖gradf x'‖ * ‖x - x'‖ ≤ (f x' - f xStar) / 2 :=
    (mul_le_mul hgrad_bd hdist_bd (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq hsq_eq
  have hcs : ⟪gradf x', x' - x⟫ ≤ ‖gradf x'‖ * ‖x - x'‖ := by
    simpa only [norm_sub_rev] using real_inner_le_norm (gradf x') (x' - x)
  linarith

private lemma convex_quadratic_eta_bound {β ε σ η subopt g'normSq : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hη : η = pickyConvexStepSize β ε σ)
    (hsubopt : ε < subopt) (hgrad_sq : g'normSq ≤ 2 * β * subopt) :
    -η * subopt + η ^ 2 * (σ ^ 2 + g'normSq) ≤ -(η / 4) * subopt := by
  have hsub_nn : 0 ≤ subopt := (hε.trans hsubopt).le
  by_cases hσ : σ ^ 2 ≤ 2 * β * ε
  · have hηeq : η = 1 / (16 * β) := by rw [hη, pickyConvexStepSize_of_le hσ]
    have hσ2 : σ ^ 2 ≤ 2 * β * subopt := hσ.trans (by nlinarith)
    rw [hηeq]
    have hid : -(1 / (16 * β)) * subopt + (1 / (16 * β)) ^ 2 * (4 * β * subopt) =
        -(3 / 4 : ℝ) * (1 / (16 * β)) * subopt := by field_simp [hβ.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : σ ^ 2 + g'normSq ≤ 4 * β * subopt)
      (by positivity : 0 ≤ (1 / (16 * β)) ^ 2)]
  · have hlt : 2 * β * ε < σ ^ 2 := not_le.mp hσ
    have hσpos : 0 < σ := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) hσ0] at hlt; nlinarith
    have hηeq : η = ε / (8 * σ ^ 2) := by rw [hη, pickyConvexStepSize_of_lt hlt]
    have hηpos : 0 < η := by rw [hηeq]; positivity
    have h1 : 2 * β * η ≤ 1 / 8 := by
      rw [hηeq, show 2 * β * (ε / (8 * σ ^ 2)) = (2 * β * ε) / (8 * σ ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : η * σ ^ 2 = ε / 8 := by rw [hηeq]; field_simp [hσpos.ne']
    have hterm1 : η ^ 2 * σ ^ 2 ≤ (η / 8) * subopt := by
      calc η ^ 2 * σ ^ 2 = η * (η * σ ^ 2) := by ring
        _ = η * (ε / 8) := by rw [h2]
        _ ≤ η * (subopt / 8) := by nlinarith [hηpos]
        _ = (η / 8) * subopt := by ring
    have hterm2 : η ^ 2 * g'normSq ≤ (η / 8) * subopt := by
      calc η ^ 2 * g'normSq ≤ η ^ 2 * (2 * β * subopt) :=
            mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg η)
        _ = η * (2 * β * η) * subopt := by ring
        _ ≤ η * (1 / 8) * subopt :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hηpos.le) hsub_nn
        _ = (η / 8) * subopt := by ring
    nlinarith

/-- **Convex stale-descent lemma (pointwise fixed-point form):** for deterministic `x, x' : E`
with `‖x - x'‖ ≤ Real.sqrt (ε / (8 * β))` and `ε < f x' - f xStar`, and zero-mean `L^2` noise `N`
with `∫ ω, ‖N ω‖^2 ∂P ≤ σ^2`, establishes both the intermediate quadratic distance bound for any
`0 ≤ η` and the `(η / 4) * (f x' - f xStar)` descent bound for `η = pickyConvexStepSize β ε σ`. -/
theorem convex_local_improvement_pointwise [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {β ε σ η : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    (hη0 : 0 ≤ η) {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar x x' : E} (hmin : IsMinOn f Set.univ xStar)
    (hdist : ‖x - x'‖ ≤ Real.sqrt (ε / (8 * β))) (hsubopt : ε < f x' - f xStar)
    {N : Ω → E} (hN_L2 : MemLp N 2 P) (hN_zero : ∫ ω, N ω ∂P = 0)
    (hN_var : ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    (∫ ω, ‖x - η • (gradf x' + N ω) - xStar‖ ^ 2 ∂P) - ‖x - xStar‖ ^ 2 ≤
      -(η / (2 * β)) * ‖gradf x'‖ ^ 2 + η ^ 2 * (σ ^ 2 + ‖gradf x'‖ ^ 2) ∧
      (η = pickyConvexStepSize β ε σ →
        (η / 4) * (f x' - f xStar) ≤
          ‖x - xStar‖ ^ 2 - ∫ ω, ‖x - η • (gradf x' + N ω) - xStar‖ ^ 2 ∂P) := by
  have hN_int : Integrable N P := hN_L2.integrable one_le_two
  have hN_sq_int : Integrable (fun ω ↦ ‖N ω‖ ^ 2) P := hN_L2.integrable_norm_pow (by norm_num)
  have hcross1 : ∫ ω, ⟪x - xStar, N ω⟫ ∂P = 0 := by
    change ∫ ω, (innerSL ℝ (x - xStar)) (N ω) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hN_int, hN_zero, map_zero]
  have hcross2 : ∫ ω, ⟪gradf x', N ω⟫ ∂P = 0 := by
    change ∫ ω, (innerSL ℝ (gradf x')) (N ω) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hN_int, hN_zero, map_zero]
  let F0 : Ω → ℝ := fun _ ↦
    ‖x - xStar‖ ^ 2 - 2 * η * ⟪gradf x', x - xStar⟫ + η ^ 2 * ‖gradf x'‖ ^ 2
  let F1 : Ω → ℝ := fun ω ↦ (2 * η) * ⟪x - xStar, N ω⟫
  let F2 : Ω → ℝ := fun ω ↦ (2 * η ^ 2) * ⟪gradf x', N ω⟫
  let F3 : Ω → ℝ := fun ω ↦ η ^ 2 * ‖N ω‖ ^ 2
  have hc0 : Integrable F0 P := integrable_const _
  have hc1 : Integrable F1 P :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1
      (memLp_const (p := 2) (x - xStar)) hN_L2)).const_mul (2 * η)
  have hc2 : Integrable F2 P :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1
      (memLp_const (p := 2) (gradf x')) hN_L2)).const_mul (2 * η ^ 2)
  have hc3 : Integrable F3 P := hN_sq_int.const_mul (η ^ 2)
  have hpt : ∀ ω, ‖x - η • (gradf x' + N ω) - xStar‖ ^ 2 =
      ((F0 ω - F1 ω) + F2 ω) + F3 ω := fun ω ↦ by
    rw [show x - η • (gradf x' + N ω) - xStar = (x - xStar) - η • (gradf x' + N ω) by abel,
      norm_sub_smul_add_sq]
  have hint_eval : ∫ ω, ‖x - η • (gradf x' + N ω) - xStar‖ ^ 2 ∂P =
      ‖x - xStar‖ ^ 2 - 2 * η * ⟪gradf x', x - xStar⟫ +
        η ^ 2 * (‖gradf x'‖ ^ 2 + ∫ ω, ‖N ω‖ ^ 2 ∂P) := by
    simp_rw [hpt]
    have hadd2 := integral_add ((hc0.sub hc1).add hc2) hc3
    have hadd1 := integral_add (hc0.sub hc1) hc2
    have hsub := integral_sub hc0 hc1
    simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd1 hadd2
    rw [hadd2, hadd1, hsub]
    simp only [F0, F1, F2, F3, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hcross1, hcross2, mul_zero, sub_zero, add_zero]
    ring
  have hinner_est := convex_inner_grad_sub_le hβ hε hf hconv hmin hdist hsubopt
  have hsubopt_bd : (∫ ω, ‖x - η • (gradf x' + N ω) - xStar‖ ^ 2 ∂P) - ‖x - xStar‖ ^ 2 ≤
      -η * (f x' - f xStar) + η ^ 2 * (σ ^ 2 + ‖gradf x'‖ ^ 2) := by
    have hmul1 : -2 * η * ⟪gradf x', x - xStar⟫ ≤ -η * (f x' - f xStar) := by
      have := mul_le_mul_of_nonneg_left hinner_est (by linarith : 0 ≤ 2 * η); linarith
    have hmul2 := mul_le_mul_of_nonneg_left
      (by linarith : ‖gradf x'‖ ^ 2 + ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σ ^ 2 + ‖gradf x'‖ ^ 2) (sq_nonneg η)
    linarith
  obtain ⟨hgrad_low, _⟩ := convex_smooth_subopt_bounds hβ hf hconv hmin x'
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hgrad_low hη0
    rw [show η * (‖gradf x'‖ ^ 2 / (2 * β)) = (η / (2 * β)) * ‖gradf x'‖ ^ 2 by ring] at hmul
    linarith
  · intro hη
    have hq := convex_quadratic_eta_bound hβ hε hσ0 hη hsubopt
      (hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin x')
    linarith

private lemma convex_condExp_inner_left_ae_zero [CompleteSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {t : ℕ} {X N : Ω → E}
    (hX_meas : StronglyMeasurable[ℱ t] X) (hX_L2 : MemLp X 2 P)
    (hN_L2 : MemLp N 2 P) (hN_zero : P[N | ℱ t] =ᵐ[P] 0) :
    P[fun ω ↦ ⟪X ω, N ω⟫ | ℱ t] =ᵐ[P] 0 := by
  have hint := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX_L2 hN_L2)
  have hpull : P[fun ω ↦ ⟪X ω, N ω⟫ | ℱ t] =ᵐ[P] fun ω ↦ ⟪X ω, P[N | ℱ t] ω⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas hint
      (hN_L2.integrable one_le_two)
  filter_upwards [hpull, hN_zero] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

/-- **Conditional convex stale-descent lemma on random iterates:** for `ℱ t`-measurable `L^2`
iterates `x, x' : Ω → E`, noise `N` with `P[N | ℱ t] =ᵐ[P] 0` and `P[‖N‖^2 | ℱ t] ≤ᵐ[P] σ^2`,
and `ℱ t`-measurable `0/1` indicator `ind` supported on
`{ω | ‖x ω - x' ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧ ε < f (x' ω) - f xStar}`, one step with
`η = pickyConvexStepSize β ε σ` decreases squared distance to `xStar` conditionally by at least
`(η / 4) * ind ω * (f (x' ω) - f xStar)`. -/
theorem convex_local_improvement_condExp [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {t : ℕ} {β ε σ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {x x' N xNext : Ω → E} {ind : Ω → ℝ}
    (hx_meas : StronglyMeasurable[ℱ t] x) (hx'_meas : StronglyMeasurable[ℱ t] x')
    (hx_L2 : MemLp x 2 P) (hx'_L2 : MemLp x' 2 P)
    (hN_L2 : MemLp N 2 P) (hN_zero : P[N | ℱ t] =ᵐ[P] 0)
    (hN_var : P[fun ω ↦ ‖N ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hind_meas : StronglyMeasurable[ℱ t] ind)
    (hind_01 : ∀ ω, ind ω = 0 ∨ ind ω = 1)
    (hind_cond : ∀ ω, ind ω = 1 →
      ‖x ω - x' ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧ ε < f (x' ω) - f xStar)
    (hxNext : ∀ ω, xNext ω =
      if ind ω = 1 then x ω - pickyConvexStepSize β ε σ • (gradf (x' ω) + N ω) else x ω) :
    (fun ω ↦ (pickyConvexStepSize β ε σ / 4) * ind ω * (f (x' ω) - f xStar)) ≤ᵐ[P]
      P[fun ω ↦ ‖x ω - xStar‖ ^ 2 - ‖xNext ω - xStar‖ ^ 2 | ℱ t] := by
  set η := pickyConvexStepSize β ε σ
  have hv_meas : StronglyMeasurable[ℱ t] (fun ω ↦ x ω - xStar) :=
    hx_meas.sub stronglyMeasurable_const
  have hv_L2 : MemLp (fun ω ↦ x ω - xStar) 2 P := hx_L2.sub (memLp_const xStar)
  have hgx'_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x' ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hx'_meas
  have hgx'_L2 : MemLp (fun ω ↦ gradf (x' ω)) 2 P := memLp_grad_of_hasLipschitzGrad hf hx'_L2
  have hbd_ind : ∀ ω, ‖ind ω‖ ≤ 1 := fun ω ↦ by rcases hind_01 ω with h | h <;> simp [h]
  have hiv_meas := hind_meas.smul hv_meas
  have higx'_meas := hind_meas.smul hgx'_meas
  have hiv_L2 : MemLp (fun ω ↦ ind ω • (x ω - xStar)) 2 P := by
    refine hv_L2.norm.mono' (hiv_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hbd_ind ω)
  have higx'_L2 : MemLp (fun ω ↦ ind ω • gradf (x' ω)) 2 P := by
    refine hgx'_L2.norm.mono' (higx'_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hbd_ind ω)
  have hN_sq_int : Integrable (fun ω ↦ ‖N ω‖ ^ 2) P := hN_L2.integrable_norm_pow (by norm_num)
  have hcross1_int := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hiv_L2 hN_L2)
  have hcross2_int := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 higx'_L2 hN_L2)
  have hind_N2_int : Integrable (fun ω ↦ ind ω * ‖N ω‖ ^ 2) P :=
    hN_sq_int.bdd_mul (hind_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbd_ind ω)
  let bfn : Ω → ℝ := fun ω ↦
    ind ω * ((2 * η) * ⟪gradf (x' ω), x ω - xStar⟫ - η ^ 2 * ‖gradf (x' ω)‖ ^ 2)
  have hbase_meas : StronglyMeasurable[ℱ t] bfn :=
    hind_meas.mul (((hgx'_meas.inner hv_meas).const_mul (2 * η)).sub
      ((hgx'_meas.norm.pow 2).const_mul (η ^ 2)))
  have hbase_int : Integrable bfn P := by
    have h1 := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgx'_L2 hv_L2)
    have h2 := hgx'_L2.integrable_norm_pow (by norm_num)
    exact ((h1.const_mul (2 * η)).sub (h2.const_mul (η ^ 2))).bdd_mul
      (hind_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbd_ind ω)
  let c1fn : Ω → ℝ := (2 * η) • fun ω ↦ ⟪ind ω • (x ω - xStar), N ω⟫
  let c2fn : Ω → ℝ := (2 * η ^ 2) • fun ω ↦ ⟪ind ω • gradf (x' ω), N ω⟫
  let n2fn : Ω → ℝ := η ^ 2 • fun ω ↦ ind ω * ‖N ω‖ ^ 2
  have hlb_eq : ((bfn + c1fn) - c2fn) - n2fn =
      fun ω ↦ ‖x ω - xStar‖ ^ 2 - ‖xNext ω - xStar‖ ^ 2 := by
    ext ω
    rcases hind_01 ω with h0 | h1
    · have hne : ind ω ≠ 1 := by rw [h0]; norm_num
      simp only [bfn, c1fn, c2fn, n2fn, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h0, zero_mul, zero_smul, inner_zero_left, mul_zero, add_zero, sub_zero]
      rw [hxNext ω, ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_self]
    · rw [hxNext ω, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        show x ω - η • (gradf (x' ω) + N ω) - xStar = (x ω - xStar) - η • (gradf (x' ω) + N ω)
          from by abel,
        norm_sub_smul_add_sq]
      simp only [bfn, c1fn, c2fn, n2fn, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h1, one_mul, one_smul]
      ring
  have hcond_base := condExp_of_stronglyMeasurable (ℱ.le t) hbase_meas hbase_int
  have hcond_c1 : P[fun ω ↦ ⟪ind ω • (x ω - xStar), N ω⟫ | ℱ t] =ᵐ[P] 0 :=
    convex_condExp_inner_left_ae_zero hiv_meas hiv_L2 hN_L2 hN_zero
  have hcond_c2 : P[fun ω ↦ ⟪ind ω • gradf (x' ω), N ω⟫ | ℱ t] =ᵐ[P] 0 :=
    convex_condExp_inner_left_ae_zero higx'_meas higx'_L2 hN_L2 hN_zero
  have hcond_N2 : P[fun ω ↦ ind ω * ‖N ω‖ ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ ind ω * P[fun ω' ↦ ‖N ω'‖ ^ 2 | ℱ t] ω :=
    condExp_mul_of_stronglyMeasurable_left hind_meas hind_N2_int hN_sq_int
  have hce_lb : P[fun ω ↦ ‖x ω - xStar‖ ^ 2 - ‖xNext ω - xStar‖ ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ bfn ω - η ^ 2 * (ind ω * P[fun ω' ↦ ‖N ω'‖ ^ 2 | ℱ t] ω) := by
    rw [← hlb_eq]
    have hc1fn : Integrable c1fn P := hcross1_int.const_mul (2 * η)
    have hc2fn : Integrable c2fn P := hcross2_int.const_mul (2 * η ^ 2)
    have hn2fn : Integrable n2fn P := hind_N2_int.const_mul (η ^ 2)
    filter_upwards [condExp_sub ((hbase_int.add hc1fn).sub hc2fn) hn2fn (ℱ t),
      condExp_sub (hbase_int.add hc1fn) hc2fn (ℱ t), condExp_add hbase_int hc1fn (ℱ t),
      condExp_smul (2 * η) (fun ω ↦ ⟪ind ω • (x ω - xStar), N ω⟫) (ℱ t),
      condExp_smul (2 * η ^ 2) (fun ω ↦ ⟪ind ω • gradf (x' ω), N ω⟫) (ℱ t),
      condExp_smul (η ^ 2) (fun ω ↦ ind ω * ‖N ω‖ ^ 2) (ℱ t),
      hcond_c1, hcond_c2, hcond_N2] with ω hs1 hs2 ha hsm1 hsm2 hsm3 hc1 hc2 hn2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at hs1 hs2 ha hsm1 hsm2 hsm3 hc1 hc2 hn2 ⊢
    rw [hs1, hs2, ha]
    change P[bfn | ℱ t] ω + P[c1fn | ℱ t] ω - P[c2fn | ℱ t] ω - P[n2fn | ℱ t] ω = _
    rw [hcond_base]
    change bfn ω + P[(2 * η) • fun ω ↦ ⟪ind ω • (x ω - xStar), N ω⟫ | ℱ t] ω -
        P[(2 * η ^ 2) • fun ω ↦ ⟪ind ω • gradf (x' ω), N ω⟫ | ℱ t] ω -
        P[η ^ 2 • fun ω ↦ ind ω * ‖N ω‖ ^ 2 | ℱ t] ω = _
    rw [hsm1, hsm2, hsm3, hc1, hc2, hn2]; ring
  filter_upwards [hce_lb, hN_var] with ω hce hvar
  rw [hce]
  rcases hind_01 ω with h0 | h1
  · simp only [bfn, h0, zero_mul, mul_zero, sub_zero, le_refl]
  · obtain ⟨hdist, hsubopt⟩ := hind_cond ω h1
    have hinner := convex_inner_grad_sub_le hβ hε hf hconv hmin hdist hsubopt
    have hq := convex_quadratic_eta_bound hβ hε hσ0 (rfl : η = pickyConvexStepSize β ε σ)
      hsubopt (hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin (x' ω))
    have hmul_inner : η * (f (x' ω) - f xStar) ≤ (2 * η) * ⟪gradf (x' ω), x ω - xStar⟫ := by
      have := mul_le_mul_of_nonneg_left hinner
        (by linarith [pickyConvexStepSize_nonneg hβ.le hε.le (σ := σ)] : 0 ≤ 2 * η)
      linarith
    have hmul_var := mul_le_mul_of_nonneg_left hvar (sq_nonneg η)
    dsimp only [bfn]; rw [h1, one_mul, mul_one]; linarith

/-- **Unconditional expectation convex stale-descent lemma on random iterates:** for
`ℱ t`-measurable `L^2` iterates `x, x' : Ω → E` satisfying
`‖x ω - x' ω‖ ≤ Real.sqrt (ε / (8 * β))` and `ε < f (x' ω) - f xStar`, and noise `N : Ω → E`
with `P[N | ℱ t] =ᵐ[P] 0` and `P[‖N‖^2 | ℱ t] ≤ᵐ[P] σ^2`, establishes both the general step-size
expectation bound for `0 ≤ η` and the `(η / 4)` expected squared-distance decrease bound for
`η = pickyConvexStepSize β ε σ`. -/
theorem convex_local_improvement_expectation [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {t : ℕ} {β ε σ η : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hη0 : 0 ≤ η)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {x x' N : Ω → E}
    (hx_meas : StronglyMeasurable[ℱ t] x) (hx'_meas : StronglyMeasurable[ℱ t] x')
    (hx_L2 : MemLp x 2 P) (hx'_L2 : MemLp x' 2 P)
    (hdist : ∀ ω, ‖x ω - x' ω‖ ≤ Real.sqrt (ε / (8 * β)))
    (hsubopt : ∀ ω, ε < f (x' ω) - f xStar)
    (hN_L2 : MemLp N 2 P) (hN_zero : P[N | ℱ t] =ᵐ[P] 0)
    (hN_var : P[fun ω ↦ ‖N ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    (∫ ω, ‖x ω - η • (gradf (x' ω) + N ω) - xStar‖ ^ 2 ∂P) - ∫ ω, ‖x ω - xStar‖ ^ 2 ∂P ≤
      -(η / (2 * β)) * (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) +
        η ^ 2 * (σ ^ 2 + ∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) ∧
      (η = pickyConvexStepSize β ε σ →
        (η / 4) * (∫ ω, f (x' ω) - f xStar ∂P) ≤
          (∫ ω, ‖x ω - xStar‖ ^ 2 ∂P) -
            ∫ ω, ‖x ω - η • (gradf (x' ω) + N ω) - xStar‖ ^ 2 ∂P) := by
  have hv_meas : StronglyMeasurable[ℱ t] (fun ω ↦ x ω - xStar) :=
    hx_meas.sub stronglyMeasurable_const
  have hv_L2 : MemLp (fun ω ↦ x ω - xStar) 2 P := hx_L2.sub (memLp_const xStar)
  have hgx'_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x' ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hx'_meas
  have hgx'_L2 : MemLp (fun ω ↦ gradf (x' ω)) 2 P := memLp_grad_of_hasLipschitzGrad hf hx'_L2
  have hxNext_sub_L2 : MemLp (fun ω ↦ x ω - η • (gradf (x' ω) + N ω) - xStar) 2 P :=
    (hx_L2.sub ((hgx'_L2.add hN_L2).const_smul η)).sub (memLp_const xStar)
  have hv_sq_int : Integrable (fun ω ↦ ‖x ω - xStar‖ ^ 2) P :=
    hv_L2.integrable_norm_pow (by norm_num)
  have hxNext_sq_int : Integrable (fun ω ↦ ‖x ω - η • (gradf (x' ω) + N ω) - xStar‖ ^ 2) P :=
    hxNext_sub_L2.integrable_norm_pow (by norm_num)
  have hgx'_sq_int : Integrable (fun ω ↦ ‖gradf (x' ω)‖ ^ 2) P :=
    hgx'_L2.integrable_norm_pow (by norm_num)
  have hsub_int : Integrable (fun ω ↦ f (x' ω) - f xStar) P :=
    (integrable_of_hasLipschitzGrad hf hx'_L2).sub (integrable_const (f xStar))
  have hN_sq_int : Integrable (fun ω ↦ ‖N ω‖ ^ 2) P := hN_L2.integrable_norm_pow (by norm_num)
  have hc1_int := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hv_L2 hN_L2)
  have hc2_int := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgx'_L2 hN_L2)
  have hc1_zero : ∫ ω, ⟪x ω - xStar, N ω⟫ ∂P = 0 := by
    rw [← integral_condExp (ℱ.le t)]
    exact (integral_congr_ae (convex_condExp_inner_left_ae_zero hv_meas hv_L2 hN_L2 hN_zero)).trans
      (by simp)
  have hc2_zero : ∫ ω, ⟪gradf (x' ω), N ω⟫ ∂P = 0 := by
    rw [← integral_condExp (ℱ.le t)]
    exact (integral_congr_ae (convex_condExp_inner_left_ae_zero hgx'_meas hgx'_L2 hN_L2
      hN_zero)).trans (by simp)
  have hN_var_int : ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
    rw [← integral_condExp (ℱ.le t)]
    calc ∫ ω, P[fun ω' ↦ ‖N ω'‖ ^ 2 | ℱ t] ω ∂P
        ≤ ∫ _, σ ^ 2 ∂P := integral_mono_ae integrable_condExp (integrable_const _) hN_var
      _ = σ ^ 2 := by simp
  let F0 : Ω → ℝ := fun ω ↦ -η * (f (x' ω) - f xStar) + η ^ 2 * ‖gradf (x' ω)‖ ^ 2
  let F1 : Ω → ℝ := fun ω ↦ (2 * η) * ⟪x ω - xStar, N ω⟫
  let F2 : Ω → ℝ := fun ω ↦ (2 * η ^ 2) * ⟪gradf (x' ω), N ω⟫
  let F3 : Ω → ℝ := fun ω ↦ η ^ 2 * ‖N ω‖ ^ 2
  have hF0 : Integrable F0 P :=
    (hsub_int.const_mul (-η)).add (hgx'_sq_int.const_mul (η ^ 2))
  have hF1 : Integrable F1 P := hc1_int.const_mul (2 * η)
  have hF2 : Integrable F2 P := hc2_int.const_mul (2 * η ^ 2)
  have hF3 : Integrable F3 P := hN_sq_int.const_mul (η ^ 2)
  have hpt : ∀ ω, ‖x ω - η • (gradf (x' ω) + N ω) - xStar‖ ^ 2 - ‖x ω - xStar‖ ^ 2 ≤
      ((F0 ω - F1 ω) + F2 ω) + F3 ω := fun ω ↦ by
    rw [show x ω - η • (gradf (x' ω) + N ω) - xStar =
      (x ω - xStar) - η • (gradf (x' ω) + N ω) by abel, norm_sub_smul_add_sq]
    have hinner := convex_inner_grad_sub_le hβ hε hf hconv hmin (hdist ω) (hsubopt ω)
    have hmul := mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ 2 * η)
    dsimp only [F0, F1, F2, F3]
    linarith
  have hint := integral_mono (hxNext_sq_int.sub hv_sq_int) (((hF0.sub hF1).add hF2).add hF3) hpt
  simp only [Pi.sub_apply, Pi.add_apply] at hint
  have hlhs : ∫ ω, ‖x ω - η • (gradf (x' ω) + N ω) - xStar‖ ^ 2 - ‖x ω - xStar‖ ^ 2 ∂P =
      (∫ ω, ‖x ω - η • (gradf (x' ω) + N ω) - xStar‖ ^ 2 ∂P) - ∫ ω, ‖x ω - xStar‖ ^ 2 ∂P :=
    integral_sub hxNext_sq_int hv_sq_int
  have hrhs : ∫ ω, ((F0 ω - F1 ω) + F2 ω) + F3 ω ∂P =
      -η * (∫ ω, f (x' ω) - f xStar ∂P) +
        η ^ 2 * ((∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) + ∫ ω, ‖N ω‖ ^ 2 ∂P) := by
    have ha2 := integral_add ((hF0.sub hF1).add hF2) hF3
    have ha1 := integral_add (hF0.sub hF1) hF2
    have hs1 := integral_sub hF0 hF1
    have ha0 := integral_add (hsub_int.const_mul (-η)) (hgx'_sq_int.const_mul (η ^ 2))
    simp only [Pi.add_apply, Pi.sub_apply] at ha2 ha1 hs1 ha0
    rw [ha2, ha1, hs1]
    dsimp only [F0, F1, F2, F3]
    rw [ha0, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hc1_zero, hc2_zero]
    ring
  rw [hlhs, hrhs] at hint
  have hsub_bd : (∫ ω, ‖x ω - η • (gradf (x' ω) + N ω) - xStar‖ ^ 2 ∂P) -
      ∫ ω, ‖x ω - xStar‖ ^ 2 ∂P ≤
      -η * (∫ ω, f (x' ω) - f xStar ∂P) +
        η ^ 2 * (σ ^ 2 + ∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) := by
    have hmul2 := mul_le_mul_of_nonneg_left
      (by linarith : (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) + ∫ ω, ‖N ω‖ ^ 2 ∂P ≤
        σ ^ 2 + ∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) (sq_nonneg η)
    linarith
  have hgrad_low_int : (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) ≤
      2 * β * ∫ ω, f (x' ω) - f xStar ∂P := by
    rw [← integral_const_mul]
    exact integral_mono hgx'_sq_int (hsub_int.const_mul (2 * β))
      (fun ω ↦ hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin (x' ω))
  constructor
  · have hdiv : (∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) / (2 * β) ≤ ∫ ω, f (x' ω) - f xStar ∂P :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv hη0
    rw [show η * ((∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P) / (2 * β)) =
      (η / (2 * β)) * ∫ ω, ‖gradf (x' ω)‖ ^ 2 ∂P by ring] at hmul
    linarith
  · intro hη
    have hsub_gt : ε < ∫ ω, f (x' ω) - f xStar ∂P := by
      have hdiff_int : Integrable (fun ω ↦ (f (x' ω) - f xStar) - ε) P :=
        hsub_int.sub (integrable_const ε)
      have hint_pos : 0 < ∫ ω, (f (x' ω) - f xStar) - ε ∂P :=
        (integral_pos_iff_support_of_nonneg_ae (ae_of_all P fun ω ↦ (sub_pos.mpr (hsubopt ω)).le)
          hdiff_int).mpr (by
            have hsupp : (Function.support fun ω ↦ f (x' ω) - f xStar - ε) = Set.univ :=
              Set.eq_univ_of_forall fun ω ↦ (sub_pos.mpr (hsubopt ω)).ne'
            rw [hsupp, measure_univ]
            exact zero_lt_one)
      rw [integral_sub hsub_int (integrable_const ε), integral_const, probReal_univ,
        smul_eq_mul, one_mul] at hint_pos
      linarith
    have hq := convex_quadratic_eta_bound hβ hε hσ0 hη hsub_gt hgrad_low_int
    linarith

/-- Conditional expectation of the delayed gradient noise `g s - gradf (xOrig (s - d s))` is a.e.
zero given `ℱ s`. -/
theorem delayedNoise_condExp_zero [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {β : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad β f gradf) {d : ℕ → ℕ}
    {xOrig g : ℕ → Ω → E}
    (hxOrig_adp : StronglyAdapted ℱ xOrig) (hxOrig_L2 : ∀ s, MemLp (xOrig s) 2 P)
    (hg_L2 : ∀ s, MemLp (g s) 2 P)
    (hg_unbiased : ∀ s, P[g s | ℱ s] =ᵐ[P] fun ω ↦ gradf (xOrig (s - d s) ω)) (s : ℕ) :
    P[fun ω ↦ g s ω - gradf (xOrig (s - d s) ω) | ℱ s] =ᵐ[P] 0 := by
  have hgrad_meas : StronglyMeasurable[ℱ s] (fun ω ↦ gradf (xOrig (s - d s) ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable
      ((hxOrig_adp (s - d s)).mono (ℱ.mono (Nat.sub_le s (d s))))
  have hgrad_L2 := memLp_grad_of_hasLipschitzGrad hf (hxOrig_L2 (s - d s))
  change P[g s - (fun ω ↦ gradf (xOrig (s - d s) ω)) | ℱ s] =ᵐ[P] 0
  have hsub := condExp_sub ((hg_L2 s).integrable one_le_two) (hgrad_L2.integrable one_le_two) (ℱ s)
  have hce := condExp_of_stronglyMeasurable (ℱ.le s) hgrad_meas (hgrad_L2.integrable one_le_two)
  filter_upwards [hsub, hg_unbiased s] with ω hs hu
  simp only [Pi.sub_apply, Pi.zero_apply] at hs hu ⊢; rw [hs, hu, hce, sub_self]

/-- Conditional expectation descent bound for `convexStepDrop` at step `t`. -/
theorem convexStepDrop_condExp_le [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (t : ℕ) :
    (fun ω ↦ (pickyConvexStepSize β ε σ / 4) *
        convexUpdateInd f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω *
        (f (pickyConvexStoppedIter f xStar d β ε (pickyConvexStepSize β ε σ)
          x₀ g (t - d t) ω) - f xStar)) ≤ᵐ[P]
      P[convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t | ℱ t] := by
  set η := pickyConvexStepSize β ε σ
  set xOrig := pickyConvexIter d β ε η x₀ g
  set xStop := pickyConvexStoppedIter f xStar d β ε η x₀ g
  set ind := convexUpdateInd f xStar d β ε η x₀ g t
  obtain ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, hg_unbiased, hg_var⟩ := hmodel
  have hxStop_adp :=
    stronglyAdapted_pickyConvexStoppedIter hf.continuous xStar d β ε η hx₀_meas hg_meas
  have hxStop_L2 :=
    memLp_pickyConvexStoppedIter hf.continuous xStar d β ε η hx₀_meas hx₀_L2 hg_meas hg_L2
  have hxOrig_adp := stronglyAdapted_pickyConvexIter d β ε η hx₀_meas hg_meas
  have hxOrig_L2 := memLp_pickyConvexIter d β ε η hx₀_meas hx₀_L2 hg_meas hg_L2
  let N : Ω → E := fun ω ↦ g t ω - gradf (xOrig (t - d t) ω)
  have hN_L2 : MemLp N 2 P :=
    (hg_L2 t).sub (memLp_grad_of_hasLipschitzGrad hf (hxOrig_L2 (t - d t)))
  have hN_zero := delayedNoise_condExp_zero hf hxOrig_adp hxOrig_L2 hg_L2 hg_unbiased t
  have hind_meas :=
    stronglyMeasurable_convexUpdateInd hf.continuous xStar d β ε η hx₀_meas hg_meas t
  have hind_cond : ∀ ω, ind ω = 1 →
      ‖xStop t ω - xStop (t - d t) ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧
        ε < f (xStop (t - d t) ω) - f xStar := fun ω h1 ↦
    ⟨((convexUpdateInd_eq_one_iff f xStar d β ε η x₀ g t ω).mp h1).1,
      convexUpdateInd_eq_one_implies_forall_le_gt f xStar d β ε η x₀ g t ω h1
        (t - d t) (Nat.sub_le t (d t))⟩
  have hxNext : ∀ ω, xStop (t + 1) ω =
      if ind ω = 1 then xStop t ω - η • (gradf (xStop (t - d t) ω) + N ω) else xStop t ω := by
    intro ω
    change pickyConvexStoppedIter f xStar d β ε η x₀ g (t + 1) ω =
      if ind ω = 1 then xStop t ω - η • (gradf (xStop (t - d t) ω) + N ω) else xStop t ω
    rw [pickyConvexStoppedIter_succ]
    by_cases hc : ‖xStop t ω - xStop (t - d t) ω‖ ≤ Real.sqrt (ε / (8 * β)) ∧
        ε < f (xStop t ω) - f xStar
    · have hind1 := (convexUpdateInd_eq_one_iff f xStar d β ε η x₀ g t ω).mpr hc
      have hgt := convexUpdateInd_eq_one_implies_forall_le_gt f xStar d β ε η x₀ g t ω hind1
      have heq_orig := pickyConvexIter_eq_pickyConvexStoppedIter_of_forall_lt f xStar d β ε η x₀ g
        hd ω (fun s hs ↦ hgt s (hs.le.trans (Nat.sub_le t (d t))))
      dsimp only [ind]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, ite_eq_left_iff.mpr fun h ↦ absurd hind1 h]
      dsimp only [N, xOrig, xStop]; rw [heq_orig, add_sub_cancel]
    · have hind0 : ind ω ≠ 1 := by
        dsimp only [ind]
        rw [(convexUpdateInd_eq_zero_iff f xStar d β ε η x₀ g t ω).mpr hc]; norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, ite_eq_right_iff.mpr fun h ↦ absurd h hind0]
  have hloc := convex_local_improvement_condExp hβ hε hσ0 hf hconv hmin (hxStop_adp t)
    ((hxStop_adp (t - d t)).mono (ℱ.mono (Nat.sub_le t (d t))))
    (hxStop_L2 t) (hxStop_L2 (t - d t)) hN_L2 hN_zero (hg_var t) hind_meas
    (convexUpdateInd_zero_or_one f xStar d β ε η x₀ g t) hind_cond hxNext
  have hdrop_eq : (fun ω ↦ ‖xStop t ω - xStar‖ ^ 2 - ‖xStop (t + 1) ω - xStar‖ ^ 2) =
      convexStepDrop f xStar d β ε η x₀ g t := rfl
  rwa [← hdrop_eq]

/-- Expected one-step decrease bound:
`(η / 4) * ∫ ω, ind_t ω * (f (x_{t - d_t} ω) - f xStar) ∂P ≤ ∫ ω, Δ_t ω ∂P`. -/
theorem convexStepDrop_integral_ge [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (t : ℕ) :
    (pickyConvexStepSize β ε σ / 4) *
        ∫ ω, convexUpdateInd f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω *
          (f (pickyConvexStoppedIter f xStar d β ε (pickyConvexStepSize β ε σ)
            x₀ g (t - d t) ω) - f xStar) ∂P ≤
      ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω ∂P := by
  set η := pickyConvexStepSize β ε σ
  set xStop := pickyConvexStoppedIter f xStar d β ε η x₀ g
  set ind := convexUpdateInd f xStar d β ε η x₀ g t
  have hcond := convexStepDrop_condExp_le hβ hε hσ0 hf hconv hmin hmodel t
  obtain ⟨_, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := hmodel
  have hsub_int := integrable_ind_mul_subopt hf xStar d ε η hx₀_meas hx₀_L2 hg_meas hg_L2 t
  have hLHS_int : Integrable
      (fun ω ↦ (η / 4) * ind ω * (f (xStop (t - d t) ω) - f xStar)) P :=
    (hsub_int.const_mul (η / 4)).congr (Eventually.of_forall fun ω ↦ by ring)
  have hint := integral_mono_ae hLHS_int integrable_condExp hcond
  rw [integral_condExp (ℱ.le t)] at hint
  have hpull : ∫ ω, (η / 4) * ind ω * (f (xStop (t - d t) ω) - f xStar) ∂P =
      (η / 4) * ∫ ω, ind ω * (f (xStop (t - d t) ω) - f xStar) ∂P := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  linarith

/-- Nonnegativity of `∫ ω, convexStepDrop ... t ω ∂P` (`E[Δ_t] ≥ 0`). -/
theorem convexStepDrop_integral_nonneg [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (t : ℕ) :
    0 ≤ ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω ∂P := by
  have hge := convexStepDrop_integral_ge hβ hε hσ0 hf hconv hmin hmodel t
  have hnn : 0 ≤ (pickyConvexStepSize β ε σ / 4) *
      ∫ ω, convexUpdateInd f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω *
        (f (pickyConvexStoppedIter f xStar d β ε (pickyConvexStepSize β ε σ)
          x₀ g (t - d t) ω) - f xStar) ∂P :=
    mul_nonneg (div_nonneg (pickyConvexStepSize_nonneg hβ.le hε.le) (by norm_num))
      (integral_nonneg fun ω ↦ mul_nonneg (convexUpdateInd_nonneg _ _ _ _ _ _ _ _ _ _)
        (sub_nonneg.mpr (hmin (Set.mem_univ _))))
  exact hnn.trans hge

/-- Total expected decrease bound `∑ t < T, E[Δ_t] ≤ F ^ 2` when `‖x₀ ω - xStar‖ ≤ F`. -/
theorem sum_convexStepDrop_integral_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β F : ℝ} (ε : ℝ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf) (xStar : E)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (hg_L2 : ∀ t, MemLp (g t) 2 P)
    (hF : ∀ ω, ‖x₀ ω - xStar‖ ≤ F) (η : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, convexStepDrop f xStar d β ε η x₀ g t ω ∂P ≤ F ^ 2 := by
  have hxStop_L2 := memLp_pickyConvexStoppedIter hf.continuous xStar d β ε η hx₀_meas hx₀_L2
    hg_meas hg_L2
  have hdrop_int : ∀ t, Integrable (convexStepDrop f xStar d β ε η x₀ g t) P := fun t ↦
    ((hxStop_L2 t).sub (memLp_const xStar)).integrable_norm_pow (by norm_num) |>.sub
      (((hxStop_L2 (t + 1)).sub (memLp_const xStar)).integrable_norm_pow (by norm_num))
  rw [← integral_finsetSum _ (fun t _ ↦ hdrop_int t)]
  have hpt : ∀ ω, ∑ t ∈ Finset.range T, convexStepDrop f xStar d β ε η x₀ g t ω ≤ F ^ 2 :=
    fun ω ↦ by
      rw [sum_convexStepDrop]
      have hFsq := pow_le_pow_left₀ (norm_nonneg _) (hF ω) 2
      linarith [sq_nonneg ‖pickyConvexStoppedIter f xStar d β ε η x₀ g T ω - xStar‖]
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      convexStepDrop f xStar d β ε η x₀ g t ω) P := by
    rw [show (fun ω ↦ ∑ t ∈ Finset.range T, convexStepDrop f xStar d β ε η x₀ g t ω) =
        ∑ t ∈ Finset.range T, convexStepDrop f xStar d β ε η x₀ g t from by ext; simp]
    exact integrable_finsetSum' (Finset.range T) (fun t _ ↦ hdrop_int t)
  calc ∫ ω, ∑ t ∈ Finset.range T, convexStepDrop f xStar d β ε η x₀ g t ω ∂P
      ≤ ∫ _, F ^ 2 ∂P := integral_mono hsum_int (integrable_const (F ^ 2)) hpt
    _ = F ^ 2 := by simp

end ConvexSmoothnessAndLocalImprovement

end Papers.arxiv_2106_11879
