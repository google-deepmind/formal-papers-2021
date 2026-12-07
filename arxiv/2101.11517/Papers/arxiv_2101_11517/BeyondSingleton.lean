module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu
   Meng, Zhouchen Lin, "Investigating Bi-Level Optimization for Learning and Vision from a
   Unified Perspective: A Survey and Beyond", arXiv:2101.11517 (v3),
   https://arxiv.org/abs/2101.11517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2101_11517.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# General Upper-Level Descent Stationarity, Bi-Level Descent Aggregation, and BVFIM Log-Barrier

Formalizes the general upper-level gradient descent scheme and its first-order stationarity
convergence, together with the methods beyond lower-level singleton (BDA gradient aggregation and
BVFIM value-function interior-point barrier) and pessimistic gradient aggregation, under standard
Lean axioms:

1. **General upper-level gradient descent and stationarity**: `ulGradStep`, `ulGradTraj`, smooth
   descent bound `apply_ulGradStep_le_of_lipschitz_gradient`, and first-order stationarity
   convergence `tendsto_norm_gradient_ulGradTraj_zero` (`lim_{K → ∞} ‖∇φ(x^K)‖ = 0`).
2. **Bi-level Descent Aggregation**: optimistic (`optimisticAggGrad`) and pessimistic
   (`pessimisticAggGrad`) aggregated lower-level directions, sign duality
   `pessimisticAggGrad_eq_optimisticAggGrad_neg`, and exact gradient identity
   `hasGradientAt_optimisticAggObj`.
3. **BVFIM regularized value function, relaxed feasible set, and log-barrier**: `regLLValueFn`,
   `bvfimFeasibleSet`, `bvfimRelaxedValueFn`, and `bvfimBarrierObj`, proving inclusion and
   countable-intersection recovery of `llSolSet`, relaxation lower bounds on `optimisticValueFn`,
   strict interior barrier slack `sub_lt_regLLValueFn_of_mem_llSolSet` on `llSolSet`, and sandwich
   convergence `tendsto_regLLValueFn_llValueFn` as `(μ₁, μ₂) → (0, 0)`.

## Main declarations

- `Papers.«arxiv-2101.11517».ulGradStep`, `Papers.«arxiv-2101.11517».ulGradTraj`,
  `Papers.«arxiv-2101.11517».apply_ulGradStep_le_of_lipschitz_gradient`,
  `Papers.«arxiv-2101.11517».tendsto_norm_gradient_ulGradTraj_zero`
- `Papers.«arxiv-2101.11517».optimisticAggGrad`, `Papers.«arxiv-2101.11517».pessimisticAggGrad`,
  `Papers.«arxiv-2101.11517».pessimisticAggGrad_eq_optimisticAggGrad_neg`,
  `Papers.«arxiv-2101.11517».hasGradientAt_optimisticAggObj`
- `Papers.«arxiv-2101.11517».regLLValueFn`, `Papers.«arxiv-2101.11517».bvfimFeasibleSet`,
  `Papers.«arxiv-2101.11517».bvfimRelaxedValueFn`, `Papers.«arxiv-2101.11517».bvfimBarrierObj`,
  `Papers.«arxiv-2101.11517».llSolSet_subset_bvfimFeasibleSet`,
  `Papers.«arxiv-2101.11517».bvfimRelaxedValueFn_le_optimisticValueFn`,
  `Papers.«arxiv-2101.11517».iInter_bvfimFeasibleSet_eq_llSolSet`,
  `Papers.«arxiv-2101.11517».llValueFn_add_le_regLLValueFn`,
  `Papers.«arxiv-2101.11517».sub_lt_regLLValueFn_of_mem_llSolSet`,
  `Papers.«arxiv-2101.11517».regLLValueFn_le_at_llSol`,
  `Papers.«arxiv-2101.11517».tendsto_regLLValueFn_llValueFn`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section IV-C (`Algorithm 1`) & Section VIII-A (Table 3 Note 4): `ulGradStep`, `ulGradTraj`,
  `apply_ulGradStep_le_of_lipschitz_gradient`, `tendsto_norm_gradient_ulGradTraj_zero`.
- Section VII (`Eqs. (32)–(34)`): `optimisticAggGrad`, `hasGradientAt_optimisticAggObj`,
  `regLLValueFn`, `bvfimFeasibleSet`, `bvfimRelaxedValueFn`,
  `llSolSet_subset_bvfimFeasibleSet`, `bvfimRelaxedValueFn_le_optimisticValueFn`,
  `iInter_bvfimFeasibleSet_eq_llSolSet`, `bvfimBarrierObj`,
  `sub_lt_regLLValueFn_of_mem_llSolSet`, `tendsto_regLLValueFn_llValueFn`.
- Section IX (`Eq. (35)`): `pessimisticAggGrad`, `pessimisticAggGrad_eq_optimisticAggGrad_neg`.
-/

public section

namespace Papers.arxiv_2101_11517

open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. General Upper-Level Gradient Descent Scheme and Stationarity -/

section UpperLevelSteps

variable {U : Type*} [AddGroup U] [DistribMulAction ℝ U]

/-- Single upper-level gradient descent step `x' = x - α • g`. -/
def ulGradStep (x : U) (α : ℝ) (g : U) : U :=
  x - α • g

lemma ulGradStep_def (x : U) (α : ℝ) (g : U) :
    ulGradStep x α g = x - α • g := by rfl

@[simp]
lemma ulGradStep_apply (x : U) (α : ℝ) (g : U) :
    ulGradStep x α g = x - α • g := by rfl

/-- Iterative upper-level gradient descent trajectory `x^{k+1} = x^k - α_k g(x^k)` from initial
point `x₀` with step-size schedule `α` and gradient direction map `gradEval`. -/
def ulGradTraj (x₀ : U) (α : ℕ → ℝ) (gradEval : U → U) : ℕ → U
  | 0 => x₀
  | k + 1 => ulGradStep (ulGradTraj x₀ α gradEval k) (α k) (gradEval (ulGradTraj x₀ α gradEval k))

@[simp]
lemma ulGradTraj_zero (x₀ : U) (α : ℕ → ℝ) (gradEval : U → U) :
    ulGradTraj x₀ α gradEval 0 = x₀ := by rfl

@[simp]
lemma ulGradTraj_succ (x₀ : U) (α : ℕ → ℝ) (gradEval : U → U) (k : ℕ) :
    ulGradTraj x₀ α gradEval (k + 1) =
      ulGradStep (ulGradTraj x₀ α gradEval k) (α k) (gradEval (ulGradTraj x₀ α gradEval k)) := by
  rfl

end UpperLevelSteps

section UpperLevelStationarity

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Smooth upper-bound descent inequality on a real Hilbert space: if `φ` is differentiable with
`L`-Lipschitz gradient, then `φ(x - α ∇φ(x)) ≤ φ(x) - α (1 - α L / 2) ‖∇φ(x)‖²`. -/
theorem apply_ulGradStep_le_of_lipschitz_gradient
    {φ : U → ℝ} {L : ℝ≥0} {α : ℝ} (hdiff : Differentiable ℝ φ)
    (hlip : LipschitzWith L (gradient φ)) (x : U) :
    φ (ulGradStep x α (gradient φ x)) ≤
      φ x - α * (1 - α * (L : ℝ) / 2) * ‖gradient φ x‖ ^ 2 := by
  set g := gradient φ x
  set v := -(α • g)
  let h : ℝ → ℝ :=
    fun t ↦ φ (x + t • v) - φ x - t * inner ℝ g v - ((L : ℝ) * ‖v‖ ^ 2 / 2) * t ^ 2
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h (inner ℝ (gradient φ (x + t • v) - g) v - (L : ℝ) * ‖v‖ ^ 2 * t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (x + s • v))
        (inner ℝ (gradient φ (x + t • v)) v) t := by
      have hfd := HasFDerivAt.comp_hasDerivAt t (hdiff (x + t • v)).hasFDerivAt hline
      rw [← inner_gradient_left] at hfd
      exact hfd
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • v) - φ x)
        (inner ℝ (gradient φ (x + t • v)) v) t := by
      simpa using hcomp.sub_const (φ x)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * inner ℝ g v) (inner ℝ g v) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ g v)
    have h3 : HasDerivAt (fun s : ℝ ↦ ((L : ℝ) * ‖v‖ ^ 2 / 2) * s ^ 2)
        ((L : ℝ) * ‖v‖ ^ 2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert hp.const_mul ((L : ℝ) * ‖v‖ ^ 2 / 2) using 1
      ring
    convert (h1.sub h2).sub h3 using 1
    rw [inner_sub_left]
  have hanti : AntitoneOn h (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hh_deriv t (interior_subset ht)).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hcs : inner ℝ (gradient φ (x + t • v) - g) v ≤
          ‖gradient φ (x + t • v) - g‖ * ‖v‖ := real_inner_le_norm _ _
      have hlp : ‖gradient φ (x + t • v) - g‖ ≤ (L : ℝ) * (t * ‖v‖) := by
        have hsub : x + t • v - x = t • v := add_sub_cancel_left x (t • v)
        have hdist : ‖gradient φ (x + t • v) - g‖ ≤ (L : ℝ) * ‖x + t • v - x‖ := by
          simpa [dist_eq_norm, g] using hlip.dist_le_mul (x + t • v) x
        calc
          ‖gradient φ (x + t • v) - g‖ ≤ (L : ℝ) * ‖x + t • v - x‖ := hdist
          _ = (L : ℝ) * ‖t • v‖ := by rw [hsub]
          _ = (L : ℝ) * (t * ‖v‖) := by rw [norm_smul, Real.norm_of_nonneg ht0]
      nlinarith [mul_le_mul_of_nonneg_right hlp (norm_nonneg v)]
  have hle : h 1 ≤ h 0 :=
    hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hvnorm : ‖v‖ ^ 2 = α ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : inner ℝ g v = -α * ‖g‖ ^ 2 := by
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hstep : x + (1 : ℝ) • v = ulGradStep x α g := by
    rw [one_smul, ulGradStep_apply, sub_eq_add_neg]
  dsimp only [h] at hle
  rw [hstep, hinner, hvnorm] at hle
  simp only [zero_smul, add_zero, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, one_mul, one_pow] at hle
  linarith

/-- First-order stationarity convergence of constant-step upper-level gradient descent: for a
below-bounded differentiable upper-level value function `φ` with `L`-Lipschitz gradient and
constant step size `α > 0` satisfying `α * L < 2`, the gradient norms along `ulGradTraj` converge
to `0` as `K → ∞`. -/
theorem tendsto_norm_gradient_ulGradTraj_zero
    {φ : U → ℝ} {L : ℝ≥0} {α φ_inf : ℝ} (hdiff : Differentiable ℝ φ)
    (hlip : LipschitzWith L (gradient φ))
    (hbdd : ∀ u, φ_inf ≤ φ u) (hα : 0 < α) (hαL : α * (L : ℝ) < 2) (x₀ : U) :
    Filter.Tendsto (fun k ↦ ‖gradient φ (ulGradTraj x₀ (fun _ ↦ α) (gradient φ) k)‖)
      Filter.atTop (𝓝 0) := by
  let xk := ulGradTraj x₀ (fun _ ↦ α) (gradient φ)
  let c := α * (1 - α * (L : ℝ) / 2)
  have hc : 0 < c := mul_pos hα (by linarith)
  have hstep : ∀ k, c * ‖gradient φ (xk k)‖ ^ 2 ≤ φ (xk k) - φ (xk (k + 1)) := by
    intro k
    have hd := apply_ulGradStep_le_of_lipschitz_gradient (α := α) hdiff hlip (xk k)
    have hsucc : xk (k + 1) = ulGradStep (xk k) α (gradient φ (xk k)) :=
      ulGradTraj_succ x₀ (fun _ ↦ α) (gradient φ) k
    rw [hsucc]
    dsimp only [c]
    linarith [hd]
  have hsum_le : ∀ N, ∑ k ∈ Finset.range N, (c * ‖gradient φ (xk k)‖ ^ 2) ≤ φ x₀ - φ_inf := by
    intro N
    have htel : ∑ k ∈ Finset.range N, (φ (xk k) - φ (xk (k + 1))) = φ (xk 0) - φ (xk N) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    calc
      ∑ k ∈ Finset.range N, (c * ‖gradient φ (xk k)‖ ^ 2) ≤
          ∑ k ∈ Finset.range N, (φ (xk k) - φ (xk (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      _ = φ x₀ - φ (xk N) := htel
      _ ≤ φ x₀ - φ_inf := by linarith [hbdd (xk N)]
  have hsummable : Summable (fun k ↦ c * ‖gradient φ (xk k)‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg hc.le (sq_nonneg _)) hsum_le
  have hsq : Filter.Tendsto (fun k ↦ ‖gradient φ (xk k)‖ ^ 2) Filter.atTop (𝓝 0) := by
    have hdiv : Filter.Tendsto (fun k ↦ c⁻¹ * (c * ‖gradient φ (xk k)‖ ^ 2))
        Filter.atTop (𝓝 (c⁻¹ * 0)) :=
      hsummable.tendsto_atTop_zero.const_mul c⁻¹
    rw [mul_zero] at hdiv
    refine hdiv.congr fun k ↦ ?_
    exact inv_mul_cancel_left₀ hc.ne' _
  have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (‖gradient φ (xk k)‖ ^ 2))
      Filter.atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end UpperLevelStationarity

/-! ### 2. Bi-Level Descent Aggregation (Optimistic and Pessimistic) -/

section Aggregation

variable {U V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Optimistic aggregated descent direction `ρ • ∂F(x, y)/∂y + (1 - ρ) • ∂f(x, y)/∂y` combining
upper-level and lower-level partial `y`-gradients. -/
noncomputable def optimisticAggGrad (F f : U → V → ℝ) (ρ : ℝ) (x : U) (y : V) : V :=
  ρ • partialGradY F x y + (1 - ρ) • partialGradY f x y

lemma optimisticAggGrad_def (F f : U → V → ℝ) (ρ : ℝ) (x : U) (y : V) :
    optimisticAggGrad F f ρ x y = ρ • partialGradY F x y + (1 - ρ) • partialGradY f x y := by rfl

/-- Pessimistic aggregated descent direction `-(ρ • ∂F(x, y)/∂y) + (1 - ρ) • ∂f(x, y)/∂y` combining
negated upper-level and positive lower-level partial `y`-gradients. -/
noncomputable def pessimisticAggGrad (F f : U → V → ℝ) (ρ : ℝ) (x : U) (y : V) : V :=
  -(ρ • partialGradY F x y) + (1 - ρ) • partialGradY f x y

lemma pessimisticAggGrad_def (F f : U → V → ℝ) (ρ : ℝ) (x : U) (y : V) :
    pessimisticAggGrad F f ρ x y = -(ρ • partialGradY F x y) + (1 - ρ) • partialGradY f x y := by
  rfl

/-- Sign-duality between pessimistic and optimistic aggregated descent directions:
`pessimisticAggGrad F f ρ x y = optimisticAggGrad (fun x' y' ↦ -F x' y') f ρ x y`. -/
theorem pessimisticAggGrad_eq_optimisticAggGrad_neg (F f : U → V → ℝ) (ρ : ℝ) (x : U) (y : V) :
    pessimisticAggGrad F f ρ x y = optimisticAggGrad (fun x' y' ↦ -F x' y') f ρ x y := by
  have hneg : partialGradY (fun x' y' ↦ -F x' y') x y = -partialGradY F x y := by
    simp only [partialGradY_def, gradient]
    have hfd : fderiv ℝ (fun y' ↦ -F x y') y = -fderiv ℝ (fun y' ↦ F x y') y := fderiv_neg
    rw [hfd, map_neg]
  rw [pessimisticAggGrad_def, optimisticAggGrad_def, hneg, smul_neg]

/-- `optimisticAggGrad F f ρ x y` is the exact `y`-gradient of the convex-combination scalar
objective `y' ↦ ρ * F x y' + (1 - ρ) * f x y'`. -/
theorem hasGradientAt_optimisticAggObj {F f : U → V → ℝ} {ρ : ℝ} {x : U} {y : V}
    (hF : DifferentiableAt ℝ (fun y' ↦ F x y') y)
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y) :
    HasGradientAt (fun y' ↦ ρ * F x y' + (1 - ρ) * f x y')
      (optimisticAggGrad F f ρ x y) y := by
  rw [hasGradientAt_iff_hasFDerivAt, optimisticAggGrad_def, partialGradY_def, partialGradY_def,
    map_add, map_smul, map_smul, toDual_gradient, toDual_gradient]
  have hsum := (hF.hasFDerivAt.const_smul ρ).add (hf.hasFDerivAt.const_smul (1 - ρ))
  exact hsum

end Aggregation

/-! ### 3. BVFIM Regularized Value Function, Relaxed Feasible Set, and Log-Barrier Objective -/

section BVFIM

variable {U V : Type*} [SeminormedAddCommGroup V]

/-- Regularized lower-level value function `ψ_μ(x) = inf_{y ∈ Y} (f(x, y) + (μ₁ / 2) ‖y‖² + μ₂)`. -/
noncomputable def regLLValueFn (f : U → V → ℝ) (Y : Set V) (μ₁ μ₂ : ℝ) (x : U) : ℝ :=
  sInf ((fun y ↦ f x y + (μ₁ / 2) * ‖y‖ ^ 2 + μ₂) '' Y)

lemma regLLValueFn_def (f : U → V → ℝ) (Y : Set V) (μ₁ μ₂ : ℝ) (x : U) :
    regLLValueFn f Y μ₁ μ₂ x = sInf ((fun y ↦ f x y + (μ₁ / 2) * ‖y‖ ^ 2 + μ₂) '' Y) := by rfl

/-- Relaxed value-function sublevel feasible set `{y ∈ Y | f(x, y) ≤ ψ_μ(x)}` of the regularized
single-level reformulation. -/
def bvfimFeasibleSet (f : U → V → ℝ) (Y : Set V) (μ₁ μ₂ : ℝ) (x : U) : Set V :=
  {y ∈ Y | f x y ≤ regLLValueFn f Y μ₁ μ₂ x}

lemma bvfimFeasibleSet_def (f : U → V → ℝ) (Y : Set V) (μ₁ μ₂ : ℝ) (x : U) :
    bvfimFeasibleSet f Y μ₁ μ₂ x = {y ∈ Y | f x y ≤ regLLValueFn f Y μ₁ μ₂ x} := by rfl

@[simp]
lemma mem_bvfimFeasibleSet_iff {f : U → V → ℝ} {Y : Set V} {μ₁ μ₂ : ℝ} {x : U} {y : V} :
    y ∈ bvfimFeasibleSet f Y μ₁ μ₂ x ↔ y ∈ Y ∧ f x y ≤ regLLValueFn f Y μ₁ μ₂ x := by rfl

/-- Relaxed Inner Simple Bi-level value function `inf_{y ∈ Y, f(x, y) ≤ ψ_μ(x)} F(x, y)`. -/
noncomputable def bvfimRelaxedValueFn (F f : U → V → ℝ) (Y : Set V) (μ₁ μ₂ : ℝ) (x : U) : ℝ :=
  sInf ((F x) '' bvfimFeasibleSet f Y μ₁ μ₂ x)

lemma bvfimRelaxedValueFn_def (F f : U → V → ℝ) (Y : Set V) (μ₁ μ₂ : ℝ) (x : U) :
    bvfimRelaxedValueFn F f Y μ₁ μ₂ x = sInf ((F x) '' bvfimFeasibleSet f Y μ₁ μ₂ x) := by rfl

/-- Log-barrier penalized upper-level value function
`φ_{μ, θ, τ}(x) = inf_{y ∈ Y, f(x, y) < ψ_μ(x)} (F(x, y) + (θ / 2) ‖y‖² - τ log(ψ_μ(x) - f(x, y)))`,
restricted to the strictly feasible interior domain `{y ∈ Y | f(x, y) < ψ_μ(x)}` so `Real.log` is
evaluated strictly on `(0, ∞)`. -/
noncomputable def bvfimBarrierObj (F f : U → V → ℝ) (Y : Set V)
    (μ₁ μ₂ θ τ : ℝ) (x : U) : ℝ :=
  sInf ((fun y ↦ F x y + (θ / 2) * ‖y‖ ^ 2 - τ * Real.log (regLLValueFn f Y μ₁ μ₂ x - f x y)) ''
    {y ∈ Y | f x y < regLLValueFn f Y μ₁ μ₂ x})

lemma bvfimBarrierObj_def (F f : U → V → ℝ) (Y : Set V) (μ₁ μ₂ θ τ : ℝ) (x : U) :
    bvfimBarrierObj F f Y μ₁ μ₂ θ τ x =
      sInf ((fun y ↦ F x y + (θ / 2) * ‖y‖ ^ 2 -
          τ * Real.log (regLLValueFn f Y μ₁ μ₂ x - f x y)) ''
        {y ∈ Y | f x y < regLLValueFn f Y μ₁ μ₂ x}) := by rfl

/-- Monotonicity lower bound `ψ(x) + μ₂ ≤ ψ_μ(x)` for `μ₁ ≥ 0` on a nonempty lower-level set `Y`
where `f(x, ·)` is bounded below. -/
theorem llValueFn_add_le_regLLValueFn {f : U → V → ℝ} {Y : Set V} {μ₁ : ℝ} (μ₂ : ℝ) {x : U}
    (hYne : Y.Nonempty) (hbdd : BddBelow ((f x) '' Y)) (hμ₁ : 0 ≤ μ₁) :
    llValueFn f Y x + μ₂ ≤ regLLValueFn f Y μ₁ μ₂ x := by
  rw [llValueFn_def, regLLValueFn_def]
  obtain ⟨y₀, hy₀⟩ := hYne
  refine le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 : sInf ((f x) '' Y) ≤ f x y := csInf_le hbdd ⟨y, hy, rfl⟩
  have h2 : 0 ≤ (μ₁ / 2) * ‖y‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- For non-negative regularization parameters `μ₁, μ₂ ≥ 0`, every lower-level optimal solution
belongs to the relaxed feasible set `bvfimFeasibleSet f Y μ₁ μ₂ x`. -/
theorem llSolSet_subset_bvfimFeasibleSet {f : U → V → ℝ} {Y : Set V} {μ₁ μ₂ : ℝ} {x : U}
    (hbdd : BddBelow ((f x) '' Y)) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    llSolSet f Y x ⊆ bvfimFeasibleSet f Y μ₁ μ₂ x := by
  intro y hy
  rw [mem_llSolSet_iff] at hy
  have hle := llValueFn_add_le_regLLValueFn μ₂ ⟨y, hy.1⟩ hbdd hμ₁
  exact mem_bvfimFeasibleSet_iff.mpr ⟨hy.1, by linarith⟩

/-- When `F(x, ·)` is bounded below on `bvfimFeasibleSet f Y μ₁ μ₂ x` and `llSolSet f Y x` is
nonempty, the relaxed value `bvfimRelaxedValueFn F f Y μ₁ μ₂ x` lower-bounds
`optimisticValueFn F f Y x` for all `μ₁, μ₂ ≥ 0`. -/
theorem bvfimRelaxedValueFn_le_optimisticValueFn {F f : U → V → ℝ} {Y : Set V}
    {μ₁ μ₂ : ℝ} {x : U}
    (hbdd_f : BddBelow ((f x) '' Y))
    (hbdd_F : BddBelow ((F x) '' bvfimFeasibleSet f Y μ₁ μ₂ x))
    (hSne : (llSolSet f Y x).Nonempty) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    bvfimRelaxedValueFn F f Y μ₁ μ₂ x ≤ optimisticValueFn F f Y x := by
  rw [bvfimRelaxedValueFn_def, optimisticValueFn_def]
  exact csInf_le_csInf hbdd_F (hSne.image (F x))
    (Set.image_mono (llSolSet_subset_bvfimFeasibleSet hbdd_f hμ₁ hμ₂))

/-- Strict interior barrier slack: for `μ₁ ≥ 0` and `μ₂ > 0`, every lower-level solution
`y ∈ llSolSet f Y x` satisfies `0 < μ₂ ≤ ψ_μ(x) - f(x, y)`, ensuring nonemptiness of the strict
log-barrier domain whenever `llSolSet f Y x` is nonempty. -/
theorem sub_lt_regLLValueFn_of_mem_llSolSet {f : U → V → ℝ} {Y : Set V} {μ₁ μ₂ : ℝ}
    {x : U} {y : V} (hbdd : BddBelow ((f x) '' Y)) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 < μ₂)
    (hy : y ∈ llSolSet f Y x) :
    0 < regLLValueFn f Y μ₁ μ₂ x - f x y ∧ f x y < regLLValueFn f Y μ₁ μ₂ x := by
  rw [mem_llSolSet_iff] at hy
  have hle := llValueFn_add_le_regLLValueFn μ₂ ⟨y, hy.1⟩ hbdd hμ₁
  have hyval := hy.2
  constructor <;> linarith

/-- Upper sandwich bound `ψ_μ(x) ≤ ψ(x) + (μ₁ / 2) ‖y*‖² + μ₂` at any lower-level minimizer
`y* ∈ llSolSet f Y x`. -/
theorem regLLValueFn_le_at_llSol {f : U → V → ℝ} {Y : Set V} {μ₁ μ₂ : ℝ} {x : U} {yStar : V}
    (hbdd : BddBelow ((f x) '' Y)) (hμ₁ : 0 ≤ μ₁) (hyStar : yStar ∈ llSolSet f Y x) :
    regLLValueFn f Y μ₁ μ₂ x ≤ llValueFn f Y x + (μ₁ / 2) * ‖yStar‖ ^ 2 + μ₂ := by
  have hbdd_reg : BddBelow ((fun y ↦ f x y + (μ₁ / 2) * ‖y‖ ^ 2 + μ₂) '' Y) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m + μ₂, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 : m ≤ f x y := hm ⟨y, hy, rfl⟩
    have h2 : 0 ≤ (μ₁ / 2) * ‖y‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have heval := eval_eq_llValueFn_of_mem_llSolSet hbdd hyStar
  rw [regLLValueFn_def]
  calc
    sInf ((fun y ↦ f x y + (μ₁ / 2) * ‖y‖ ^ 2 + μ₂) '' Y) ≤
        f x yStar + (μ₁ / 2) * ‖yStar‖ ^ 2 + μ₂ :=
      csInf_le hbdd_reg ⟨yStar, (mem_llSolSet_iff.mp hyStar).1, rfl⟩
    _ = llValueFn f Y x + (μ₁ / 2) * ‖yStar‖ ^ 2 + μ₂ := by rw [heval]

/-- Convergence of the regularized lower-level value function `regLLValueFn f Y (μ₁ k) (μ₂ k) x`
to `llValueFn f Y x` along any non-negative regularization sequence `(μ₁ k, μ₂ k) → (0, 0)` when
`llSolSet f Y x` is nonempty. -/
theorem tendsto_regLLValueFn_llValueFn {f : U → V → ℝ} {Y : Set V}
    {μ₁ μ₂ : ℕ → ℝ} {x : U}
    (hbdd : BddBelow ((f x) '' Y)) (hSne : (llSolSet f Y x).Nonempty)
    (hμ₁_nn : ∀ k, 0 ≤ μ₁ k)
    (hμ₁ : Filter.Tendsto μ₁ Filter.atTop (𝓝 0))
    (hμ₂ : Filter.Tendsto μ₂ Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ regLLValueFn f Y (μ₁ k) (μ₂ k) x)
      Filter.atTop (𝓝 (llValueFn f Y x)) := by
  obtain ⟨yStar, hyStar⟩ := hSne
  have hlow : Filter.Tendsto (fun k ↦ llValueFn f Y x + μ₂ k)
      Filter.atTop (𝓝 (llValueFn f Y x)) := by
    simpa using tendsto_const_nhds.add hμ₂
  have hhigh : Filter.Tendsto (fun k ↦ llValueFn f Y x + (μ₁ k / 2) * ‖yStar‖ ^ 2 + μ₂ k)
      Filter.atTop (𝓝 (llValueFn f Y x)) := by
    have h1 : Filter.Tendsto (fun k ↦ (μ₁ k / 2) * ‖yStar‖ ^ 2) Filter.atTop (𝓝 0) := by
      simpa using (hμ₁.div_const 2).mul_const (‖yStar‖ ^ 2)
    simpa using (tendsto_const_nhds.add h1).add hμ₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun k ↦ llValueFn_add_le_regLLValueFn (μ₂ k) ⟨yStar, (mem_llSolSet_iff.mp hyStar).1⟩
      hbdd (hμ₁_nn k))
    (fun k ↦ regLLValueFn_le_at_llSol hbdd (hμ₁_nn k) hyStar)

/-- Exact recovery of `llSolSet f Y x` as the countable intersection of the relaxed feasible sets
`bvfimFeasibleSet f Y (μ₁ k) (μ₂ k) x` along any non-negative regularization sequence
`(μ₁ k, μ₂ k) → (0, 0)` when `llSolSet f Y x` is nonempty. -/
theorem iInter_bvfimFeasibleSet_eq_llSolSet {f : U → V → ℝ} {Y : Set V}
    {μ₁ μ₂ : ℕ → ℝ} {x : U}
    (hbdd : BddBelow ((f x) '' Y)) (hSne : (llSolSet f Y x).Nonempty)
    (hμ₁_nn : ∀ k, 0 ≤ μ₁ k) (hμ₂_nn : ∀ k, 0 ≤ μ₂ k)
    (hμ₁ : Filter.Tendsto μ₁ Filter.atTop (𝓝 0))
    (hμ₂ : Filter.Tendsto μ₂ Filter.atTop (𝓝 0)) :
    (⋂ k, bvfimFeasibleSet f Y (μ₁ k) (μ₂ k) x) = llSolSet f Y x := by
  have htend := tendsto_regLLValueFn_llValueFn hbdd hSne hμ₁_nn hμ₁ hμ₂
  ext y
  simp only [Set.mem_iInter, mem_bvfimFeasibleSet_iff, mem_llSolSet_iff]
  constructor
  · intro hy
    refine ⟨(hy 0).1, le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_⟩
    exact Filter.Eventually.of_forall fun k ↦ (hy k).2
  · intro hy k
    exact mem_bvfimFeasibleSet_iff.mp
      (llSolSet_subset_bvfimFeasibleSet hbdd (hμ₁_nn k) (hμ₂_nn k) (mem_llSolSet_iff.mpr hy))

end BVFIM

end Papers.arxiv_2101_11517
