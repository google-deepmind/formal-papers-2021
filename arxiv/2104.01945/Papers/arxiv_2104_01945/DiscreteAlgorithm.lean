module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terrence Alsup, Luca Venturi, Benjamin
   Peherstorfer, "Multilevel Stein variational gradient descent with applications to Bayesian
   inverse problems", arXiv:2104.01945, https://arxiv.org/abs/2104.01945. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01945.Preliminaries

/-!
# Discrete Multilevel SVGD Algorithm with Adaptive Stopping Criterion

This module formalizes the empirical Stein variational gradient-norm estimator and the discrete
multilevel Stein variational gradient descent (MLSVGD) algorithm with adaptive gradient-norm
stopping criterion from Section 4.1 of Alsup, Venturi, and Peherstorfer (`arXiv:2104.01945v1`),
in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.01945».svgdGradientNormEstimate`,
  `Papers.«arxiv-2104.01945».svgdGradientNormEstimate_def`,
  `Papers.«arxiv-2104.01945».svgdGradientNormEstimate_nonneg`,
  `Papers.«arxiv-2104.01945».svgdGradientNormEstimate_eq_sum_norm_svgdVelocityField`,
  `Papers.«arxiv-2104.01945».svgdEulerStep_eq_self_of_svgdGradientNormEstimate_eq_zero`:
  empirical SVGD gradient-norm estimator (Eq. (43)), nonnegativity, empirical
  velocity-field representation, and fixed-point characterization.
* `Papers.«arxiv-2104.01945».discreteMLSVGDLevelRun`,
  `Papers.«arxiv-2104.01945».discreteMLSVGDLevelRun_zero`,
  `Papers.«arxiv-2104.01945».discreteMLSVGDLevelRun_succ`,
  `Papers.«arxiv-2104.01945».discreteMLSVGDLevelRun_stopping_spec`,
  `Papers.«arxiv-2104.01945».discreteMLSVGDLevelRun_stabilizes`: single-level inner post-check
  `Repeat ... Until` loop of Algorithm 1, exact stopping specification, and step-budget
  stabilization.
* `Papers.«arxiv-2104.01945».discreteMLSVGD`,
  `Papers.«arxiv-2104.01945».discreteMLSVGD_zero`,
  `Papers.«arxiv-2104.01945».discreteMLSVGD_succ`,
  `Papers.«arxiv-2104.01945».discreteMLSVGD_totalSteps`,
  `Papers.«arxiv-2104.01945».discreteMLSVGD_le_totalSteps`,
  `Papers.«arxiv-2104.01945».discreteMLSVGD_totalSteps_le`: full multi-level discrete SVGD
  algorithm (Algorithm 1), level recursion, cumulative step count decomposition, and
  lower/upper bounds.

## Source correspondence

* `arXiv:2104.01945v1`, Section 4.1: discrete adaptive-stopping MLSVGD (Algorithm 1) and
  gradient-norm estimator (Eq. (43)).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2104_01945

/-! ### Practical discrete multilevel SVGD algorithm and gradient-norm stopping criterion -/

section Section41Algorithm1

/-- Empirical Stein gradient-norm estimator for `N` particles in `ℝ^d` targeting score
`scorePiL` (`\nabla_\theta \log \pi_L`):
`(N : ℝ)⁻¹ * ∑ i : Fin N, ‖∑ j, grad1K (θ j) (θ i) + ∑ j, K (θ j) (θ i) • scorePiL (θ j)‖`. -/
noncomputable def svgdGradientNormEstimate {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ‖∑ j : Fin N, grad1K (θ j) (θ i) + ∑ j : Fin N, K (θ j) (θ i) • scorePiL (θ j)‖

/-- Definitional formula for `svgdGradientNormEstimate`. -/
theorem svgdGradientNormEstimate_def {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin N → EuclideanSpace ℝ (Fin d)) :
    svgdGradientNormEstimate K grad1K scorePiL θ =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖∑ j : Fin N, grad1K (θ j) (θ i) + ∑ j : Fin N, K (θ j) (θ i) • scorePiL (θ j)‖ := by
  rfl

/-- Nonnegativity of the empirical SVGD gradient-norm estimator `svgdGradientNormEstimate`. -/
theorem svgdGradientNormEstimate_nonneg {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ svgdGradientNormEstimate K grad1K scorePiL θ := by
  rw [svgdGradientNormEstimate_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Representation of `svgdGradientNormEstimate` as the sum of norms of the SVGD velocity field
evaluated at the empirical measure `ENNReal.ofReal (N : ℝ)⁻¹ • ∑ j : Fin N, Measure.dirac (θ j)`. -/
theorem svgdGradientNormEstimate_eq_sum_norm_svgdVelocityField {d N : ℕ} (hN : 0 < N)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin N → EuclideanSpace ℝ (Fin d)) :
    svgdGradientNormEstimate K grad1K scorePiL θ =
      ∑ i : Fin N, ‖svgdVelocityField K grad1K scorePiL
        (ENNReal.ofReal (N : ℝ)⁻¹ • ∑ j : Fin N, Measure.dirac (θ j)) (θ i)‖ := by
  have hN_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rw [svgdGradientNormEstimate_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [svgdVelocityField_empirical hN, norm_smul, Real.norm_of_nonneg hN_nn,
    Finset.sum_add_distrib, add_comm]

/-- A particle ensemble with zero empirical SVGD gradient-norm estimate (`0 < N`) is a fixed
point of the forward Euler SVGD update `svgdEulerStep`. -/
theorem svgdEulerStep_eq_self_of_svgdGradientNormEstimate_eq_zero {d N : ℕ} (hN : 0 < N)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin d))
    (hzero : svgdGradientNormEstimate K grad1K scorePiL θ = 0) :
    svgdEulerStep K grad1K scorePiL δ θ = θ := by
  have hN_ne : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [svgdGradientNormEstimate_def, mul_eq_zero] at hzero
  have hsum : ∑ i : Fin N,
      ‖∑ j : Fin N, grad1K (θ j) (θ i) + ∑ j : Fin N, K (θ j) (θ i) • scorePiL (θ j)‖ = 0 :=
    hzero.resolve_left hN_ne
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)] at hsum
  ext i
  have hi := norm_eq_zero.mp (hsum i (Finset.mem_univ i))
  rw [svgdEulerStep_apply, hi, smul_zero, add_zero]

private lemma svgdEulerTrajectory_step {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    svgdEulerTrajectory K grad1K scoreEta δ (svgdEulerStep K grad1K scoreEta δ θ) k =
      svgdEulerTrajectory K grad1K scoreEta δ θ (k + 1) := by
  induction k with
  | zero => simp only [svgdEulerTrajectory_zero, svgdEulerTrajectory_succ]
  | succ k ih => simp only [svgdEulerTrajectory_succ, ih]

/-- Single-level inner loop of Algorithm 1 (practical multilevel SVGD, post-check
`Repeat ... Until` loop): starting from `θ`, for `1 ≤ maxSteps` it executes a forward Euler SVGD
update `θ' = svgdEulerStep K grad1K scorePiL δ θ`, evaluates the empirical gradient-norm
estimator `svgdGradientNormEstimate K grad1K scorePiL θ` from the update terms (Eq. (43)), and
repeats until `svgdGradientNormEstimate ... ≤ ε` or the step cap `maxSteps` is reached, returning
`(finalEnsemble, executedSteps)`. -/
noncomputable def discreteMLSVGDLevelRun {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) : ℕ → (Fin N → EuclideanSpace ℝ (Fin d)) →
    (Fin N → EuclideanSpace ℝ (Fin d)) × ℕ
  | 0, θ => (θ, 0)
  | maxSteps + 1, θ =>
      let θ' := svgdEulerStep K grad1K scorePiL δ θ
      if ε < svgdGradientNormEstimate K grad1K scorePiL θ then
        let next := discreteMLSVGDLevelRun K grad1K scorePiL δ ε maxSteps θ'
        (next.1, next.2 + 1)
      else (θ', 1)

/-- Zero-step evaluation of `discreteMLSVGDLevelRun`. -/
@[simp, grind =]
theorem discreteMLSVGDLevelRun_zero {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin d)) :
    discreteMLSVGDLevelRun K grad1K scorePiL δ ε 0 θ = (θ, 0) := by
  rfl

/-- Recursive step evaluation of `discreteMLSVGDLevelRun`. -/
@[simp, grind =]
theorem discreteMLSVGDLevelRun_succ {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (maxSteps : ℕ) (θ : Fin N → EuclideanSpace ℝ (Fin d)) :
    discreteMLSVGDLevelRun K grad1K scorePiL δ ε (maxSteps + 1) θ =
      let θ' := svgdEulerStep K grad1K scorePiL δ θ
      if ε < svgdGradientNormEstimate K grad1K scorePiL θ then
        let next := discreteMLSVGDLevelRun K grad1K scorePiL δ ε maxSteps θ'
        (next.1, next.2 + 1)
      else (θ', 1) := by
  rfl

/-- Exact post-check stopping specification for `discreteMLSVGDLevelRun`: starting from `θ₀` with
step cap `maxSteps`, the returned pair `(θ_out, n)` satisfies `θ_out = traj n`, `1 ≤ n` whenever
`1 ≤ maxSteps`, `n ≤ maxSteps`, every pre-terminal step `k` with `k + 1 < n` strictly exceeds
`ε`, and whenever the stopping criterion `svgdGradientNormEstimate ... (traj k) ≤ ε` is met at
some `k < maxSteps` (or `n < maxSteps`), `svgdGradientNormEstimate ... (traj (n - 1)) ≤ ε` holds
at the terminating step. -/
theorem discreteMLSVGDLevelRun_stopping_spec {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (maxSteps : ℕ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    let res := discreteMLSVGDLevelRun K grad1K scorePiL δ ε maxSteps θ₀
    let traj := svgdEulerTrajectory K grad1K scorePiL δ θ₀
    res.1 = traj res.2 ∧
      (1 ≤ maxSteps → 1 ≤ res.2) ∧
      res.2 ≤ maxSteps ∧
      (∀ k : ℕ, k + 1 < res.2 → ε < svgdGradientNormEstimate K grad1K scorePiL (traj k)) ∧
      ((∃ k < maxSteps, svgdGradientNormEstimate K grad1K scorePiL (traj k) ≤ ε) →
        svgdGradientNormEstimate K grad1K scorePiL (traj (res.2 - 1)) ≤ ε) ∧
      (res.2 < maxSteps →
        svgdGradientNormEstimate K grad1K scorePiL (traj (res.2 - 1)) ≤ ε) := by
  induction maxSteps generalizing θ₀ with
  | zero =>
      dsimp only
      rw [discreteMLSVGDLevelRun_zero, svgdEulerTrajectory_zero]
      exact ⟨rfl, fun h ↦ by omega, le_rfl, fun k hk ↦ by omega,
        fun ⟨k, hk, _⟩ ↦ by omega, fun hk ↦ by omega⟩
  | succ m ih =>
      by_cases hcond : ε < svgdGradientNormEstimate K grad1K scorePiL θ₀
      · have ih' := ih (svgdEulerStep K grad1K scorePiL δ θ₀)
        dsimp only at ih' ⊢
        simp only [discreteMLSVGDLevelRun_succ, hcond, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ih'.1.trans (svgdEulerTrajectory_step K grad1K scorePiL δ θ₀ _)
        · intro _; omega
        · exact Nat.succ_le_succ ih'.2.2.1
        · intro k hk
          rcases k with _ | k
          · simpa only [svgdEulerTrajectory_zero] using hcond
          · rw [← svgdEulerTrajectory_step]
            exact ih'.2.2.2.1 k (by omega)
        · rintro ⟨k, hk, hle⟩
          rcases k with _ | k
          · rw [svgdEulerTrajectory_zero] at hle
            exact absurd hle (not_le_of_gt hcond)
          · rcases m with _ | m
            · omega
            · have hpos : 1 ≤ (discreteMLSVGDLevelRun K grad1K scorePiL δ ε (m + 1)
                  (svgdEulerStep K grad1K scorePiL δ θ₀)).2 := ih'.2.1 (by omega)
              have hle_sub := ih'.2.2.2.2.1 ⟨k, by omega, by
                simpa only [svgdEulerTrajectory_step] using hle⟩
              rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hpos, ← svgdEulerTrajectory_step]
              simpa [Nat.sub_add_cancel hpos] using hle_sub
        · intro hk
          rcases m with _ | m
          · simp only [discreteMLSVGDLevelRun_zero] at hk; omega
          · have hpos : 1 ≤ (discreteMLSVGDLevelRun K grad1K scorePiL δ ε (m + 1)
                (svgdEulerStep K grad1K scorePiL δ θ₀)).2 := ih'.2.1 (by omega)
            have hle_sub := ih'.2.2.2.2.2 (by omega)
            rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hpos, ← svgdEulerTrajectory_step]
            simpa [Nat.sub_add_cancel hpos] using hle_sub
      · dsimp only
        simp only [discreteMLSVGDLevelRun_succ, hcond, ↓reduceIte]
        rw [← svgdEulerTrajectory_step, svgdEulerTrajectory_zero]
        have hle : svgdGradientNormEstimate K grad1K scorePiL θ₀ ≤ ε := le_of_not_gt hcond
        refine ⟨rfl, fun _ ↦ le_rfl, Nat.succ_pos _, fun k hk ↦ by omega,
          fun _ ↦ by simpa only [Nat.sub_self, svgdEulerTrajectory_zero] using hle,
          fun _ ↦ by simpa only [Nat.sub_self, svgdEulerTrajectory_zero] using hle⟩

/-- Once `maxSteps` exceeds a hitting time `k` where `svgdGradientNormEstimate ... (traj k) ≤ ε`,
`discreteMLSVGDLevelRun` is independent of `maxSteps` (matching the unbounded `Repeat ... Until`
loop). -/
theorem discreteMLSVGDLevelRun_stabilizes {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scorePiL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d))
    {k m₁ m₂ : ℕ} (hm₁ : k < m₁) (hm₂ : k < m₂)
    (hk : svgdGradientNormEstimate K grad1K scorePiL
      (svgdEulerTrajectory K grad1K scorePiL δ θ₀ k) ≤ ε) :
    discreteMLSVGDLevelRun K grad1K scorePiL δ ε m₁ θ₀ =
      discreteMLSVGDLevelRun K grad1K scorePiL δ ε m₂ θ₀ := by
  induction k generalizing θ₀ m₁ m₂ with
  | zero =>
      rcases m₁ with _ | m₁; · omega
      rcases m₂ with _ | m₂; · omega
      rw [svgdEulerTrajectory_zero] at hk
      have hcond : ¬ ε < svgdGradientNormEstimate K grad1K scorePiL θ₀ := not_lt.mpr hk
      simp [discreteMLSVGDLevelRun_succ, hcond]
  | succ k ih =>
      rcases m₁ with _ | m₁; · omega
      rcases m₂ with _ | m₂; · omega
      by_cases hcond : ε < svgdGradientNormEstimate K grad1K scorePiL θ₀
      · simp only [discreteMLSVGDLevelRun_succ, hcond, ↓reduceIte]
        have ih' := ih (svgdEulerStep K grad1K scorePiL δ θ₀)
          (Nat.lt_of_succ_lt_succ hm₁) (Nat.lt_of_succ_lt_succ hm₂)
          (by simpa only [svgdEulerTrajectory_step] using hk)
        rw [ih']
      · simp [discreteMLSVGDLevelRun_succ, hcond]

/-- Full multi-level discrete SVGD algorithm (Algorithm 1): threads the particle ensemble across
levels `1, …, L` by warm-starting level `l + 1` from the final ensemble of level `l` and
accumulating total Euler updates. -/
noncomputable def discreteMLSVGD {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (maxSteps : ℕ) : ℕ → (Fin N → EuclideanSpace ℝ (Fin d)) →
    (Fin N → EuclideanSpace ℝ (Fin d)) × ℕ
  | 0, θ₀ => (θ₀, 0)
  | L + 1, θ₀ =>
      let prev := discreteMLSVGD K grad1K scoreSeq δ ε maxSteps L θ₀
      let levelRes := discreteMLSVGDLevelRun K grad1K (scoreSeq (L + 1)) δ ε maxSteps prev.1
      (levelRes.1, prev.2 + levelRes.2)

/-- Level-`0` evaluation of `discreteMLSVGD`. -/
@[simp, grind =]
theorem discreteMLSVGD_zero {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (maxSteps : ℕ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    discreteMLSVGD K grad1K scoreSeq δ ε maxSteps 0 θ₀ = (θ₀, 0) := by
  rfl

/-- Level-successor evaluation of `discreteMLSVGD`. -/
@[simp, grind =]
theorem discreteMLSVGD_succ {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (maxSteps L : ℕ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    discreteMLSVGD K grad1K scoreSeq δ ε maxSteps (L + 1) θ₀ =
      let prev := discreteMLSVGD K grad1K scoreSeq δ ε maxSteps L θ₀
      let levelRes := discreteMLSVGDLevelRun K grad1K (scoreSeq (L + 1)) δ ε maxSteps prev.1
      (levelRes.1, prev.2 + levelRes.2) := by
  rfl

/-- Total executed Euler steps across levels `1, …, L` of `discreteMLSVGD`. -/
theorem discreteMLSVGD_totalSteps {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (maxSteps L : ℕ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    (discreteMLSVGD K grad1K scoreSeq δ ε maxSteps L θ₀).2 =
      ∑ l ∈ Finset.Icc 1 L,
        (discreteMLSVGDLevelRun K grad1K (scoreSeq l) δ ε maxSteps
          (discreteMLSVGD K grad1K scoreSeq δ ε maxSteps (l - 1) θ₀).1).2 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [discreteMLSVGD_succ]
      dsimp only
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp

/-- Lower bound `L ≤ totalSteps` when `1 ≤ maxSteps`, reflecting that the post-check `Repeat ...
Until` loop executes at least one Euler update on every level `1, …, L`. -/
theorem discreteMLSVGD_le_totalSteps {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) {maxSteps : ℕ} (hmax : 1 ≤ maxSteps) (L : ℕ)
    (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    L ≤ (discreteMLSVGD K grad1K scoreSeq δ ε maxSteps L θ₀).2 := by
  rw [discreteMLSVGD_totalSteps]
  calc L = ∑ _l ∈ Finset.Icc 1 L, 1 := by simp
    _ ≤ ∑ l ∈ Finset.Icc 1 L,
        (discreteMLSVGDLevelRun K grad1K (scoreSeq l) δ ε maxSteps
          (discreteMLSVGD K grad1K scoreSeq δ ε maxSteps (l - 1) θ₀).1).2 :=
        Finset.sum_le_sum fun l _ ↦
          (discreteMLSVGDLevelRun_stopping_spec K grad1K (scoreSeq l) δ ε maxSteps _).2.1 hmax

/-- Upper bound `totalSteps ≤ L * maxSteps` on the cumulative particle updates of
`discreteMLSVGD`. -/
theorem discreteMLSVGD_totalSteps_le {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (maxSteps L : ℕ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    (discreteMLSVGD K grad1K scoreSeq δ ε maxSteps L θ₀).2 ≤ L * maxSteps := by
  rw [discreteMLSVGD_totalSteps]
  calc ∑ l ∈ Finset.Icc 1 L,
        (discreteMLSVGDLevelRun K grad1K (scoreSeq l) δ ε maxSteps
          (discreteMLSVGD K grad1K scoreSeq δ ε maxSteps (l - 1) θ₀).1).2
      ≤ ∑ _l ∈ Finset.Icc 1 L, maxSteps := Finset.sum_le_sum fun l _ ↦
        (discreteMLSVGDLevelRun_stopping_spec K grad1K (scoreSeq l) δ ε maxSteps _).2.2.1
    _ = L * maxSteps := by simp

end Section41Algorithm1

end Papers.arxiv_2104_01945

end
