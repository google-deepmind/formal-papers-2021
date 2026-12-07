module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic, "An inexact restoration-nonsmooth algorithm
with variable accuracy for stochastic nonsmooth convex optimization problems in machine learning
and stochastic linear complementarity problems", arXiv:2103.13651 (v6),
https://arxiv.org/abs/2103.13651. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.NonsmoothOptimization.SubgradientLineSearch
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for the IR-NS Algorithm (`arXiv:2103.13651v6`)

Shared definitions, problem structures, trajectory predicates, and definitional APIs for the
Inexact Restoration-Nonsmooth (`IR-NS`) algorithm of Krejic, Krklec Jerinkic, and Ostojic
(`arXiv:2103.13651v6`).

## Main declarations

* `Papers.arxiv_2103_13651.meritFun`: Inexact Restoration merit function `Φ(x, N, θ)`.
* `Papers.arxiv_2103_13651.saaObjective`: Sample Average Approximation `f_N(x)` (eq. (1.2)).
* `Papers.arxiv_2103_13651.StochasticOptProblem` and `StochasticOptProblem.objective`:
  stochastic nonsmooth convex minimization problem `\min_x f(x) = E[F(x, ξ)]` (eq. (1.1))
  satisfying Assumption A1.
* `Papers.arxiv_2103_13651.IRNSRun` and `Papers.arxiv_2103_13651.IsIRNSTrajectory`:
  Algorithm 1 (`IR-NS`) iterate trajectory and Assumptions A1–A3.
* `Papers.arxiv_2103_13651.sublevelError`: supremum approximation discrepancy `t_k` (eq. (3.2)).
* `Papers.arxiv_2103_13651.IsStrictlyStrongCluster`: strictly strong accumulation point
  predicate.
* `Papers.arxiv_2103_13651.complexityBound`: worst-case iteration complexity ceiling
  (Theorem 3.4).
* `Papers.arxiv_2103_13651.finiteSumInfeasibility`: finite-sum infeasibility measure
  `h(N) = (Nmax - N) / Nmax`.
-/

public section

open Filter Matrix MeasureTheory Optimization Set Topology
open scoped InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2103_13651

/-- The Inexact Restoration merit function `Φ(x, N, θ) = θ * fN x + (1 - θ) * h N`. -/
def meritFun {E : Type*} (fSample : ℕ → E → ℝ) (h : ℕ → ℝ) (x : E) (N : ℕ) (θ : ℝ) : ℝ :=
  θ * fSample N x + (1 - θ) * h N

/-- Definitional expansion of `Papers.arxiv_2103_13651.meritFun`. -/
theorem meritFun_def {E : Type*} (fSample : ℕ → E → ℝ) (h : ℕ → ℝ) (x : E) (N : ℕ) (θ : ℝ) :
    meritFun fSample h x N θ = θ * fSample N x + (1 - θ) * h N := by rfl

@[simp, grind =]
theorem meritFun_apply {E : Type*} (fSample : ℕ → E → ℝ) (h : ℕ → ℝ) (x : E) (N : ℕ) (θ : ℝ) :
    meritFun fSample h x N θ = θ * fSample N x + (1 - θ) * h N := by rfl

/-- Sample Average Approximation (SAA) objective (eq. (1.2)):
`f_N(x) = (1 / N) ∑_{i=0}^{N-1} F(x, ξ_i)`. -/
noncomputable def saaObjective {E Ξ : Type*} (F : E → Ξ → ℝ) (sample : ℕ → Ξ) (N : ℕ)
    (x : E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F x (sample i)

/-- Definitional expansion of `Papers.arxiv_2103_13651.saaObjective`. -/
theorem saaObjective_def {E Ξ : Type*} (F : E → Ξ → ℝ) (sample : ℕ → Ξ) (N : ℕ) (x : E) :
    saaObjective F sample N x = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F x (sample i) := by rfl

@[simp, grind =]
theorem saaObjective_apply {E Ξ : Type*} (F : E → Ξ → ℝ) (sample : ℕ → Ξ) (N : ℕ) (x : E) :
    saaObjective F sample N x = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F x (sample i) := by rfl

/-- Stochastic convex optimization problem `\min_x f(x) = ∫ a, F x a ∂P` on a probability
space `(Ξ, P)` satisfying Assumption A1. -/
structure StochasticOptProblem (E Ξ : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ξ] where
  /-- Cost integrand `F(x, ξ)`. -/
  F : E → Ξ → ℝ
  /-- Law `P` of the random vector `ξ`. -/
  P : Measure Ξ
  /-- Probability measure instance. -/
  [prob : IsProbabilityMeasure P]
  /-- Uniform lower bound constant `C` from Assumption A1. -/
  lowerBound : ℝ
  /-- Assumption A1: `F(·, ξ)` is convex on `E` for every `ξ`. -/
  convex_F : ∀ (ξval : Ξ), ConvexOn ℝ Set.univ (fun x ↦ F x ξval)
  /-- Assumption A1: `F(x, ξ) ≥ C` for all `x` and `ξ`. -/
  bddBelow_F : ∀ (x : E) (ξval : Ξ), lowerBound ≤ F x ξval
  /-- Integrability of `F(x, ·)` under `P` for every `x` so `f(x) = E[F(x, ξ)]` is well-defined. -/
  integrable_F : ∀ x : E, Integrable (fun ξval ↦ F x ξval) P
  /-- Infeasibility measure `h : ℕ → ℝ` (nonnegative, monotonically decreasing, tending to `0`). -/
  h : ℕ → ℝ
  h_nonneg : ∀ N : ℕ, 0 ≤ h N
  h_anti : Antitone h
  h_tendsto : Tendsto h atTop (𝓝 0)

scoped[Papers.arxiv_2103_13651] attribute [instance] StochasticOptProblem.prob

/-- Population objective `f(x) = ∫ a, F x a ∂P` for a `StochasticOptProblem`. -/
noncomputable def StochasticOptProblem.objective {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ) (x : E) : ℝ :=
  ∫ a, prob.F x a ∂prob.P

/-- Definitional expansion of `StochasticOptProblem.objective`. -/
theorem StochasticOptProblem.objective_def {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ) (x : E) :
    prob.objective x = ∫ a, prob.F x a ∂prob.P := by rfl

@[simp, grind =]
theorem StochasticOptProblem.objective_apply {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ) (x : E) :
    prob.objective x = ∫ a, prob.F x a ∂prob.P := by rfl

/-- Iteration trajectory and algorithmic parameters of Algorithm 1 (`IR-NS`) on `E`.
Here `fTilde k` denotes `f_{\tilde{N}_{k+1}}` and `fIter k` denotes `f_{N_k}`, so
`fTilde` aligns with index `k` in Steps S1–S3 and `fIter (k + 1)` is `f_{N_{k+1}}`. -/
@[ext]
structure IRNSRun (E : Type*) where
  /-- Iterates `x k`. -/
  x : ℕ → E
  /-- Sample sizes `N k`. -/
  N : ℕ → ℕ
  /-- Trial restoration sample sizes `\tilde{N}_{k+1}` (stored at `Ntilde k` for step `k`). -/
  Ntilde : ℕ → ℕ
  /-- Penalty parameters `θ k`. -/
  θ : ℕ → ℝ
  /-- Step sizes `α k`. -/
  α : ℕ → ℝ
  /-- Search directions `p k = p_{N_{k+1}}(x_k)`. -/
  p : ℕ → E
  /-- Selected subgradients `gBar k ∈ ∂ f_{N_{k+1}}(x_k)`. -/
  gBar : ℕ → E
  /-- Restoration sample objectives `fTilde k = f_{\tilde{N}_{k+1}}` used at iteration `k`. -/
  fTilde : ℕ → E → ℝ
  /-- Iteration sample objectives `fIter k = f_{N_k}`. -/
  fIter : ℕ → E → ℝ
  /-- Restoration reduction factor `r ∈ (0, 1)`. -/
  r : ℝ
  /-- Restoration deterioration constant `β > 0` from Assumption A3. -/
  β : ℝ
  /-- Armijo sufficient-decrease constant `γ > 0` from Step S0 / S3. -/
  γ : ℝ
  /-- Infeasibility relaxation constant `\overline{γ} > 0` from Step S0 / S3. -/
  γBar : ℝ
  /-- Lower Loewner curvature bound `m > 0` from Assumption A2. -/
  m : ℝ
  /-- Upper Loewner curvature bound `M ≥ m` from Assumption A2. -/
  M : ℝ
  /-- Uniform lower bound `C` from Assumption A1. -/
  lowerBound : ℝ

/-- Predicate asserting that an `IRNSRun` satisfies Steps S0–S4 of Algorithm 1 (`IR-NS`)
together with Assumptions A1–A3 for an infeasibility function `h : ℕ → ℝ`. -/
@[expose] def IsIRNSTrajectory {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : ℕ → ℝ) (f : E → ℝ) (run : IRNSRun E) : Prop :=
  run.θ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
  run.r ∈ Set.Ioo (0 : ℝ) 1 ∧
  0 < run.β ∧ 0 < run.γ ∧ 0 < run.γBar ∧ 0 < run.m ∧ run.m ≤ run.M ∧
  (∀ N : ℕ, 0 ≤ h N) ∧ Antitone h ∧ Tendsto h atTop (𝓝 0) ∧
  ConvexOn ℝ Set.univ f ∧
  (∀ z : E, run.lowerBound ≤ f z) ∧
  (∀ k : ℕ, ConvexOn ℝ Set.univ (run.fIter k)) ∧
  (∀ k : ℕ, ∀ z : E, run.lowerBound ≤ run.fIter k z) ∧
  (∀ k : ℕ, ConvexOn ℝ Set.univ (run.fTilde k)) ∧
  (∀ k : ℕ, ∀ z : E, run.lowerBound ≤ run.fTilde k z) ∧
  (∀ k : ℕ, run.gBar k ∈ TauCeti.subdifferential (innerₗ E)
    (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k)) ∧
  (∀ k : ℕ, run.m * ‖run.gBar k‖ ≤ ‖run.p k‖) ∧
  (∀ k : ℕ, ‖run.p k‖ ≤ run.M * ‖run.gBar k‖) ∧
  (∀ k : ℕ, ∀ g ∈ TauCeti.subdifferential (innerₗ E)
    (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k),
    inner ℝ g (run.p k) ≤ -(run.m / 2) * ‖run.gBar k‖ ^ 2) ∧
  (∀ k : ℕ, run.N k ≤ run.Ntilde k) ∧
  (∀ k : ℕ, h (run.Ntilde k) ≤ run.r * h (run.N k)) ∧
  (∀ k : ℕ, run.fTilde k (run.x k) - run.fIter k (run.x k) ≤ run.β * h (run.N k)) ∧
  (∀ k : ℕ,
    let Φ_tilde := run.θ k * run.fTilde k (run.x k) + (1 - run.θ k) * h (run.Ntilde k)
    let Φ_cur := run.θ k * run.fIter k (run.x k) + (1 - run.θ k) * h (run.N k)
    if Φ_tilde - Φ_cur ≤ (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k)) then
      run.θ (k + 1) = run.θ k
    else
      run.θ (k + 1) = (1 + run.r) * (h (run.N k) - h (run.Ntilde k)) /
        (2 * (run.fTilde k (run.x k) - run.fIter k (run.x k) +
          h (run.N k) - h (run.Ntilde k)))) ∧
  (∀ k : ℕ, run.N (k + 1) ≤ run.Ntilde k) ∧
  (∀ k : ℕ, run.α k ∈ Set.Ioc (0 : ℝ) 1) ∧
  (∀ k : ℕ, run.fIter (k + 1) (run.x k + run.α k • run.p k) - run.fTilde k (run.x k) ≤
    -run.γ * run.α k * ‖run.p k‖ ^ 2) ∧
  (∀ k : ℕ, h (run.N (k + 1)) ≤ h (run.Ntilde k) + run.γBar * (run.α k) ^ 2 * ‖run.p k‖ ^ 2) ∧
  (∀ k : ℕ,
    let Φ_next := run.θ (k + 1) * run.fIter (k + 1) (run.x k + run.α k • run.p k) +
      (1 - run.θ (k + 1)) * h (run.N (k + 1))
    let Φ_cur := run.θ (k + 1) * run.fIter k (run.x k) + (1 - run.θ (k + 1)) * h (run.N k)
    Φ_next - Φ_cur ≤ (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k))) ∧
  (∀ k : ℕ, run.x (k + 1) = run.x k + run.α k • run.p k)

/-- Definitional expansion of `Papers.arxiv_2103_13651.IsIRNSTrajectory`. -/
theorem isIRNSTrajectory_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : ℕ → ℝ) (f : E → ℝ) (run : IRNSRun E) :
    IsIRNSTrajectory h f run =
      (run.θ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      run.r ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < run.β ∧ 0 < run.γ ∧ 0 < run.γBar ∧ 0 < run.m ∧ run.m ≤ run.M ∧
      (∀ N : ℕ, 0 ≤ h N) ∧ Antitone h ∧ Tendsto h atTop (𝓝 0) ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ z : E, run.lowerBound ≤ f z) ∧
      (∀ k : ℕ, ConvexOn ℝ Set.univ (run.fIter k)) ∧
      (∀ k : ℕ, ∀ z : E, run.lowerBound ≤ run.fIter k z) ∧
      (∀ k : ℕ, ConvexOn ℝ Set.univ (run.fTilde k)) ∧
      (∀ k : ℕ, ∀ z : E, run.lowerBound ≤ run.fTilde k z) ∧
      (∀ k : ℕ, run.gBar k ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k)) ∧
      (∀ k : ℕ, run.m * ‖run.gBar k‖ ≤ ‖run.p k‖) ∧
      (∀ k : ℕ, ‖run.p k‖ ≤ run.M * ‖run.gBar k‖) ∧
      (∀ k : ℕ, ∀ g ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k),
        inner ℝ g (run.p k) ≤ -(run.m / 2) * ‖run.gBar k‖ ^ 2) ∧
      (∀ k : ℕ, run.N k ≤ run.Ntilde k) ∧
      (∀ k : ℕ, h (run.Ntilde k) ≤ run.r * h (run.N k)) ∧
      (∀ k : ℕ, run.fTilde k (run.x k) - run.fIter k (run.x k) ≤ run.β * h (run.N k)) ∧
      (∀ k : ℕ,
        let Φ_tilde := run.θ k * run.fTilde k (run.x k) + (1 - run.θ k) * h (run.Ntilde k)
        let Φ_cur := run.θ k * run.fIter k (run.x k) + (1 - run.θ k) * h (run.N k)
        if Φ_tilde - Φ_cur ≤ (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k)) then
          run.θ (k + 1) = run.θ k
        else
          run.θ (k + 1) = (1 + run.r) * (h (run.N k) - h (run.Ntilde k)) /
            (2 * (run.fTilde k (run.x k) - run.fIter k (run.x k) +
              h (run.N k) - h (run.Ntilde k)))) ∧
      (∀ k : ℕ, run.N (k + 1) ≤ run.Ntilde k) ∧
      (∀ k : ℕ, run.α k ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ k : ℕ, run.fIter (k + 1) (run.x k + run.α k • run.p k) - run.fTilde k (run.x k) ≤
        -run.γ * run.α k * ‖run.p k‖ ^ 2) ∧
      (∀ k : ℕ, h (run.N (k + 1)) ≤ h (run.Ntilde k) + run.γBar * (run.α k) ^ 2 * ‖run.p k‖ ^ 2) ∧
      (∀ k : ℕ,
        let Φ_next := run.θ (k + 1) * run.fIter (k + 1) (run.x k + run.α k • run.p k) +
          (1 - run.θ (k + 1)) * h (run.N (k + 1))
        let Φ_cur := run.θ (k + 1) * run.fIter k (run.x k) + (1 - run.θ (k + 1)) * h (run.N k)
        Φ_next - Φ_cur ≤ (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k))) ∧
      (∀ k : ℕ, run.x (k + 1) = run.x k + run.α k • run.p k)) := by rfl

/-- Characterization of `Papers.arxiv_2103_13651.IsIRNSTrajectory`. -/
theorem isIRNSTrajectory_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E} :
    IsIRNSTrajectory h f run ↔
      run.θ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      run.r ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < run.β ∧ 0 < run.γ ∧ 0 < run.γBar ∧ 0 < run.m ∧ run.m ≤ run.M ∧
      (∀ N : ℕ, 0 ≤ h N) ∧ Antitone h ∧ Tendsto h atTop (𝓝 0) ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ z : E, run.lowerBound ≤ f z) ∧
      (∀ k : ℕ, ConvexOn ℝ Set.univ (run.fIter k)) ∧
      (∀ k : ℕ, ∀ z : E, run.lowerBound ≤ run.fIter k z) ∧
      (∀ k : ℕ, ConvexOn ℝ Set.univ (run.fTilde k)) ∧
      (∀ k : ℕ, ∀ z : E, run.lowerBound ≤ run.fTilde k z) ∧
      (∀ k : ℕ, run.gBar k ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k)) ∧
      (∀ k : ℕ, run.m * ‖run.gBar k‖ ≤ ‖run.p k‖) ∧
      (∀ k : ℕ, ‖run.p k‖ ≤ run.M * ‖run.gBar k‖) ∧
      (∀ k : ℕ, ∀ g ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k),
        inner ℝ g (run.p k) ≤ -(run.m / 2) * ‖run.gBar k‖ ^ 2) ∧
      (∀ k : ℕ, run.N k ≤ run.Ntilde k) ∧
      (∀ k : ℕ, h (run.Ntilde k) ≤ run.r * h (run.N k)) ∧
      (∀ k : ℕ, run.fTilde k (run.x k) - run.fIter k (run.x k) ≤ run.β * h (run.N k)) ∧
      (∀ k : ℕ,
        let Φ_tilde := run.θ k * run.fTilde k (run.x k) + (1 - run.θ k) * h (run.Ntilde k)
        let Φ_cur := run.θ k * run.fIter k (run.x k) + (1 - run.θ k) * h (run.N k)
        if Φ_tilde - Φ_cur ≤ (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k)) then
          run.θ (k + 1) = run.θ k
        else
          run.θ (k + 1) = (1 + run.r) * (h (run.N k) - h (run.Ntilde k)) /
            (2 * (run.fTilde k (run.x k) - run.fIter k (run.x k) +
              h (run.N k) - h (run.Ntilde k)))) ∧
      (∀ k : ℕ, run.N (k + 1) ≤ run.Ntilde k) ∧
      (∀ k : ℕ, run.α k ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ k : ℕ, run.fIter (k + 1) (run.x k + run.α k • run.p k) - run.fTilde k (run.x k) ≤
        -run.γ * run.α k * ‖run.p k‖ ^ 2) ∧
      (∀ k : ℕ, h (run.N (k + 1)) ≤ h (run.Ntilde k) + run.γBar * (run.α k) ^ 2 * ‖run.p k‖ ^ 2) ∧
      (∀ k : ℕ,
        let Φ_next := run.θ (k + 1) * run.fIter (k + 1) (run.x k + run.α k • run.p k) +
          (1 - run.θ (k + 1)) * h (run.N (k + 1))
        let Φ_cur := run.θ (k + 1) * run.fIter k (run.x k) + (1 - run.θ (k + 1)) * h (run.N k)
        Φ_next - Φ_cur ≤ (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k))) ∧
      (∀ k : ℕ, run.x (k + 1) = run.x k + run.α k • run.p k) :=
  Iff.rfl

/-- Supremum approximation discrepancy `t_k` (eq. (3.2)) over a compact enlargement `Dtilde`:
`t_k = sSup { |f x - f_{N_{k+1}} x| + |f y - f_{\tilde{N}_{k+1}} y| | x, y ∈ Dtilde }`. -/
noncomputable def sublevelError {E : Type*} (f : E → ℝ) (fIter fTilde : ℕ → E → ℝ)
    (Dtilde : Set E) (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde,
    |f x - fIter (k + 1) x| + |f y - fTilde k y| = r}

/-- Definitional expansion of `Papers.arxiv_2103_13651.sublevelError`. -/
theorem sublevelError_def {E : Type*} (f : E → ℝ) (fIter fTilde : ℕ → E → ℝ)
    (Dtilde : Set E) (k : ℕ) :
    sublevelError f fIter fTilde Dtilde k =
      sSup {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde,
        |f x - fIter (k + 1) x| + |f y - fTilde k y| = r} := by rfl

@[simp, grind =]
theorem sublevelError_apply {E : Type*} (f : E → ℝ) (fIter fTilde : ℕ → E → ℝ)
    (Dtilde : Set E) (k : ℕ) :
    sublevelError f fIter fTilde Dtilde k =
      sSup {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde,
        |f x - fIter (k + 1) x| + |f y - fTilde k y| = r} := by rfl

/-- A point `x*` is a *strictly strong accumulation point* of `x : ℕ → E` if there is a
strictly increasing subsequence `φ : ℕ → ℕ` and a gap bound `b : ℕ` with `φ (i + 1) - φ i ≤ b`
for every `i` and `x (φ i) → x*`. -/
def IsStrictlyStrongCluster {E : Type*} [TopologicalSpace E] (x : ℕ → E) (xStar : E) : Prop :=
  ∃ (φ : ℕ → ℕ) (b : ℕ), StrictMono φ ∧ (∀ i : ℕ, φ (i + 1) - φ i ≤ b) ∧
    Tendsto (fun i ↦ x (φ i)) atTop (𝓝 xStar)

/-- Definitional expansion of `Papers.arxiv_2103_13651.IsStrictlyStrongCluster`. -/
theorem isStrictlyStrongCluster_def {E : Type*} [TopologicalSpace E] (x : ℕ → E) (xStar : E) :
    IsStrictlyStrongCluster x xStar =
      (∃ (φ : ℕ → ℕ) (b : ℕ), StrictMono φ ∧ (∀ i : ℕ, φ (i + 1) - φ i ≤ b) ∧
        Tendsto (fun i ↦ x (φ i)) atTop (𝓝 xStar)) := by rfl

@[simp, grind =]
theorem isStrictlyStrongCluster_iff {E : Type*} [TopologicalSpace E] (x : ℕ → E) (xStar : E) :
    IsStrictlyStrongCluster x xStar ↔
      ∃ (φ : ℕ → ℕ) (b : ℕ), StrictMono φ ∧ (∀ i : ℕ, φ (i + 1) - φ i ≤ b) ∧
        Tendsto (fun i ↦ x (φ i)) atTop (𝓝 xStar) := by exact Iff.rfl

/-- Worst-case iteration complexity ceiling from Theorem 3.4:
`⌈R^2 * (tBar + f0 - fStar) / (η * αBar) * ε⁻²⌉`. -/
noncomputable def complexityBound (R tBar f0 fStar η αBar ε : ℝ) : ℕ :=
  Nat.ceil (R ^ 2 * (tBar + f0 - fStar) / (η * αBar) * (ε ^ 2)⁻¹)

/-- Definitional expansion of `Papers.arxiv_2103_13651.complexityBound`. -/
theorem complexityBound_def (R tBar f0 fStar η αBar ε : ℝ) :
    complexityBound R tBar f0 fStar η αBar ε =
      Nat.ceil (R ^ 2 * (tBar + f0 - fStar) / (η * αBar) * (ε ^ 2)⁻¹) := by rfl

@[simp, grind =]
theorem complexityBound_apply (R tBar f0 fStar η αBar ε : ℝ) :
    complexityBound R tBar f0 fStar η αBar ε =
      Nat.ceil (R ^ 2 * (tBar + f0 - fStar) / (η * αBar) * (ε ^ 2)⁻¹) := by rfl

/-- Infeasibility measure `h(N) = (Nmax - N) / Nmax` for finite-sum problems with `N ≤ Nmax`. -/
noncomputable def finiteSumInfeasibility (Nmax N : ℕ) : ℝ :=
  if N ≤ Nmax then ((Nmax - N : ℕ) : ℝ) / (Nmax : ℝ) else 0

/-- Definitional expansion of `Papers.arxiv_2103_13651.finiteSumInfeasibility`. -/
theorem finiteSumInfeasibility_def (Nmax N : ℕ) :
    finiteSumInfeasibility Nmax N =
      if N ≤ Nmax then ((Nmax - N : ℕ) : ℝ) / (Nmax : ℝ) else 0 := by rfl

@[simp, grind =]
theorem finiteSumInfeasibility_apply (Nmax N : ℕ) :
    finiteSumInfeasibility Nmax N =
      if N ≤ Nmax then ((Nmax - N : ℕ) : ℝ) / (Nmax : ℝ) else 0 := by rfl

end Papers.arxiv_2103_13651
