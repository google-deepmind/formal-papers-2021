module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2102_06258.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bee World Environment, ESN Least-Squares Policy Iteration, and Euler–Lagrange Dynamics

This module formalizes Section 4 of *Using Echo State Networks to Approximate Value Functions
for Control* (`arXiv:2102.06258v2`): the Bee World circle environment and nectar function, the
causal reward functional, the Tikhonov regularized least-squares normal-equation reformulation
for ESN value-function approximation, the one-step offline learning and greedy policy-update
algorithm (Algorithm 2), and the smooth continuous-time analytic benchmark obtained from the
logarithmic barrier penalty and the Euler–Lagrange equation.

## Main declarations

- `beeNectar`, `beeNectar_mem_Icc`, `beeNectar_periodic_pos`, `hasDerivAt_beeNectar_pos`:
  the periodic nectar density `n(y, t) = 1 + cos(ω t) sin(2 π y)` on `S¹ = ℝ / ℤ`, its `[0, 2]`
  range, unit-periodicity in `y`, and spatial derivative.
- `beeRewardFunctional`, `isCausalFunctional_beeRewardFunctional`,
  `continuous_beeRewardFunctional`: causal continuous reward functional extracting nectar at
  time `0`.
- `beeDesignMatrix`, `beeLsqObjective`, `beeTrainedReadout`,
  `beeLsqObjective_eq_tikhonovObjective`, `beeTrainedReadout_normal_eq`, `bee_lsq_isLeast`,
  `bee_lsq_unique_minimizer`: Tikhonov regularized temporal-difference least-squares formulation
  and unique closed-form minimizer.
- `beePairVec`, `beeCollectStates`, `beeGreedyAction`, `beeOneStepAlgorithm`,
  `beeOneStepAlgorithm_spec`: formalization and correctness specification of the one-step offline
  learning algorithm (Algorithm 2).
- `beePenalty`, `cos_pi_mul_div_pos`, `beePenalty_nonneg`, `tendsto_beePenalty_eps_zero`,
  `tendsto_beePenalty_boundary_right`, `tendsto_beePenalty_boundary_left`,
  `hasDerivAt_beePenalty`, `hasDerivAt_deriv_beePenalty`, `strictConvexOn_beePenalty`:
  regularized control barrier `f_ε(u) = -ε log(cos(π u / (2 c)))`, its pointwise convergence to
  `0` on `(-c, c)` as `ε → 0⁺`, blow-up at `±c`, derivatives, and strict convexity on `(-c, c)`.
- `beeLagrangian`, `hasDerivAt_beeLagrangian_y`, `hasDerivAt_beeLagrangian_v`, `beeMomentum`,
  `hasDerivAt_beeMomentum`, `beeOptimalAccel`, `bee_eulerLagrange_iff_ode`,
  `bee_eulerLagrange_deriv_iff_ode`, `beeODEField`, `hasDerivAt_beeODEField_iff_eulerLagrange`:
  exact derivation of the Euler–Lagrange equation and its equivalence to the 3D autonomous
  dynamical system for optimal Bee World trajectories.

## Source correspondence

- `main.tex:945-955` (``): Bee World circle environment and nectar function.
- `main.tex:958-1003` (``, ``): Section 4.1 (reward
  functional and Tikhonov least-squares normal-equation reformulation).
- `main.tex:1022-1063` (``): Section 4.2 (greedy policy update and
  Algorithm 2).
- `main.tex:1065-1127` (``): Section 4.3 (regularized barrier
  penalty `f_ε`, discounted Lagrangian `ℱ`, Euler–Lagrange derivation, and 3D ODE).
-/

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2102_06258

public section

/-! ### Part 1: Bee World Environment, Nectar Function, and Reward Functional -/

/-- The Bee World nectar function `n(y, t) = 1 + cos(ω t) sin(2 π y)` on the unit circle. -/
noncomputable def beeNectar (ω y t : ℝ) : ℝ :=
  1 + Real.cos (ω * t) * Real.sin (2 * Real.pi * y)

/-- Definitional equation for `beeNectar`. -/
theorem beeNectar_def :
    beeNectar = fun ω y t ↦ 1 + Real.cos (ω * t) * Real.sin (2 * Real.pi * y) := by rfl

/-- Evaluation formula for `beeNectar`. -/
theorem beeNectar_apply (ω y t : ℝ) :
    beeNectar ω y t = 1 + Real.cos (ω * t) * Real.sin (2 * Real.pi * y) := by rfl

/-- The nectar density always lies in the interval `[0, 2]`. -/
theorem beeNectar_mem_Icc (ω y t : ℝ) : beeNectar ω y t ∈ Set.Icc (0 : ℝ) 2 := by
  rw [beeNectar_apply, Set.mem_Icc]
  have hcos : |Real.cos (ω * t)| ≤ 1 := Real.abs_cos_le_one (ω * t)
  have hsin : |Real.sin (2 * Real.pi * y)| ≤ 1 := Real.abs_sin_le_one (2 * Real.pi * y)
  have hmul : |Real.cos (ω * t) * Real.sin (2 * Real.pi * y)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.cos (ω * t)), abs_nonneg (Real.sin (2 * Real.pi * y))]
  have habs := abs_le.mp hmul
  constructor <;> linarith

/-- The nectar function is `1`-periodic in position `y`, so it descends to the circle `ℝ / ℤ`. -/
theorem beeNectar_periodic_pos (ω y t : ℝ) : beeNectar ω (y + 1) t = beeNectar ω y t := by
  rw [beeNectar_apply, beeNectar_apply]
  have harg : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

/-- Spatial derivative of the nectar function with respect to position `y`. -/
theorem hasDerivAt_beeNectar_pos (ω y t : ℝ) :
    HasDerivAt (fun y ↦ beeNectar ω y t)
      (2 * Real.pi * Real.cos (ω * t) * Real.cos (2 * Real.pi * y)) y := by
  have h1 : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun y ↦ Real.sin (2 * Real.pi * y))
      (Real.cos (2 * Real.pi * y) * (2 * Real.pi)) y :=
    h1.sin
  have h3 : HasDerivAt (fun y ↦ 1 + Real.cos (ω * t) * Real.sin (2 * Real.pi * y))
      (Real.cos (ω * t) * (Real.cos (2 * Real.pi * y) * (2 * Real.pi))) y :=
    (h2.const_mul (Real.cos (ω * t))).const_add 1
  have hfn : (fun y ↦ beeNectar ω y t) =
      fun y ↦ 1 + Real.cos (ω * t) * Real.sin (2 * Real.pi * y) :=
    funext fun _ ↦ beeNectar_apply _ _ _
  rw [hfn]
  convert h3 using 1
  ring

/-- The Bee World reward functional `ℛ(z) = z_0^(0)` extracting the nectar observed at
time `0`. -/
def beeRewardFunctional (z : SeqSpace 2) : ℝ :=
  z 0 0

/-- Definitional equation for `beeRewardFunctional`. -/
theorem beeRewardFunctional_def : beeRewardFunctional = fun z ↦ z 0 0 := by rfl

/-- Evaluation lemma for `beeRewardFunctional`. -/
@[simp]
lemma beeRewardFunctional_apply (z : SeqSpace 2) : beeRewardFunctional z = z 0 0 := by rfl

/-- The Bee World reward functional is causal. -/
theorem isCausalFunctional_beeRewardFunctional : IsCausalFunctional beeRewardFunctional := by
  rw [isCausalFunctional_iff]
  intro z y hzy
  simp only [beeRewardFunctional_apply]
  rw [hzy 0 le_rfl]

/-- The Bee World reward functional is continuous on the bi-infinite sequence space. -/
theorem continuous_beeRewardFunctional : Continuous beeRewardFunctional :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp (continuous_apply (0 : ℤ))

/-! ### Tikhonov Least-Squares Reformulation -/

/-- Design matrix `Ξ ∈ ℝ^{ℓ × n}` whose `k`-th row is `(x_k - γ x_{k+1})ᵀ`. -/
def beeDesignMatrix {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    Matrix (Fin ℓ) (Fin n) ℝ :=
  Matrix.of fun k i ↦ x (k : ℕ) i - γ * x ((k : ℕ) + 1) i

/-- Definitional equation for `beeDesignMatrix`. -/
theorem beeDesignMatrix_def {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    (beeDesignMatrix (ℓ := ℓ) x γ) =
      Matrix.of fun (k : Fin ℓ) (i : Fin n) ↦ x (k : ℕ) i - γ * x ((k : ℕ) + 1) i := by rfl

/-- Entrywise evaluation of `beeDesignMatrix`. -/
@[simp]
lemma beeDesignMatrix_apply {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (k : Fin ℓ) (i : Fin n) :
    beeDesignMatrix x γ k i = x (k : ℕ) i - γ * x ((k : ℕ) + 1) i := by rfl

/-- Tikhonov regularized temporal-difference least-squares objective
`∑_{k=0}^{ℓ-1} (⟨W, x_k - γ x_{k+1}⟩ - r_k)² + λ ‖W‖²`. -/
noncomputable def beeLsqObjective {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ lam : ℝ) (W : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin ℓ, (inner ℝ W (x (k : ℕ) - γ • x ((k : ℕ) + 1)) - r k) ^ 2 + lam * ‖W‖ ^ 2

/-- Definitional equation for `beeLsqObjective`. -/
theorem beeLsqObjective_def {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ lam : ℝ) :
    beeLsqObjective x r γ lam =
      fun W ↦ ∑ k : Fin ℓ,
        (inner ℝ W (x (k : ℕ) - γ • x ((k : ℕ) + 1)) - r k) ^ 2 + lam * ‖W‖ ^ 2 := by rfl

/-- Evaluation formula for `beeLsqObjective`. -/
theorem beeLsqObjective_apply {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ lam : ℝ) (W : EuclideanSpace ℝ (Fin n)) :
    beeLsqObjective x r γ lam W =
      ∑ k : Fin ℓ, (inner ℝ W (x (k : ℕ) - γ • x ((k : ℕ) + 1)) - r k) ^ 2 + lam * ‖W‖ ^ 2 := by
  rfl

/-- Closed-form Tikhonov regularized readout vector `W = (Ξᵀ Ξ + λ I)⁻¹ Ξᵀ r`. -/
noncomputable def beeTrainedReadout {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ((beeDesignMatrix x γ).tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 r)

/-- Definitional equation for `beeTrainedReadout`. -/
theorem beeTrainedReadout_def {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ lam : ℝ) :
    beeTrainedReadout x r γ lam =
      ((beeDesignMatrix x γ).tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 r) := by rfl

/-- Explicit normal-equation matrix formula `W = ((Ξᵀ Ξ + λ I)⁻¹ Ξᵀ) r`. -/
theorem beeTrainedReadout_eq_inv_mul {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ lam : ℝ) :
    let Ξ := beeDesignMatrix (ℓ := ℓ) x γ
    beeTrainedReadout x r γ lam =
      ((Ξᵀ * Ξ + lam • 1)⁻¹ * Ξᵀ).toEuclideanLin (WithLp.toLp 2 r) := by
  intro Ξ
  rw [beeTrainedReadout_def, Matrix.tikhonovMatrix_def]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Each coordinate of `(beeDesignMatrix x γ).toEuclideanLin W` equals
`⟨W, x_k - γ x_{k+1}⟩`. -/
theorem beeDesignMatrix_toEuclideanLin_apply {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (W : EuclideanSpace ℝ (Fin n)) (k : Fin ℓ) :
    (beeDesignMatrix x γ).toEuclideanLin W k = inner ℝ W (x (k : ℕ) - γ • x ((k : ℕ) + 1)) := by
  have h1 : (beeDesignMatrix x γ).toEuclideanLin W k =
      ∑ i : Fin n, beeDesignMatrix x γ k i * W i := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, beeDesignMatrix_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]

/-- The Bee World least-squares objective coincides with `Matrix.tikhonovObjective`. -/
theorem beeLsqObjective_eq_tikhonovObjective {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ lam : ℝ) (W : EuclideanSpace ℝ (Fin n)) :
    beeLsqObjective x r γ lam W =
      (beeDesignMatrix x γ).tikhonovObjective (WithLp.toLp 2 r) lam W := by
  rw [beeLsqObjective_apply, Matrix.tikhonovObjective_def,
    EuclideanSpace.norm_sq_eq ((beeDesignMatrix x γ).toEuclideanLin W - WithLp.toLp 2 r)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, beeDesignMatrix_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]

/-- The trained readout satisfies the Tikhonov normal equations
`(Ξᵀ Ξ + λ I) W = Ξᵀ r` whenever `λ > 0`. -/
theorem beeTrainedReadout_normal_eq {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let Ξ := beeDesignMatrix (ℓ := ℓ) x γ
    (Ξᵀ * Ξ + lam • 1).toEuclideanLin (beeTrainedReadout x r γ lam) =
      Ξᵀ.toEuclideanLin (WithLp.toLp 2 r) := by
  intro Ξ
  have hstat := Matrix.tikhonovMatrix_stationary_eq Ξ (WithLp.toLp 2 r) hlam
  dsimp only at hstat
  have hconj : Ξᴴ = Ξᵀ := Matrix.conjTranspose_eq_transpose_of_trivial Ξ
  rw [hconj, map_sub] at hstat
  have hadd : (Ξᵀ * Ξ + lam • 1).toEuclideanLin (beeTrainedReadout x r γ lam) =
      Ξᵀ.toEuclideanLin (Ξ.toEuclideanLin (beeTrainedReadout x r γ lam)) +
        lam • beeTrainedReadout x r γ lam := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rw [hadd]
  have hsub : Ξᵀ.toEuclideanLin (Ξ.toEuclideanLin (beeTrainedReadout x r γ lam)) +
      lam • beeTrainedReadout x r γ lam - Ξᵀ.toEuclideanLin (WithLp.toLp 2 r) = 0 := by
    rw [beeTrainedReadout_def]
    simpa [sub_add_eq_add_sub] using hstat
  exact sub_eq_zero.mp hsub

/-- For `λ > 0`, `beeTrainedReadout` achieves the global minimum of `beeLsqObjective`. -/
theorem bee_lsq_isLeast {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (beeLsqObjective x r γ lam))
      (beeLsqObjective x r γ lam (beeTrainedReadout x r γ lam)) := by
  have hleast := Matrix.isLeast_tikhonovObjective (beeDesignMatrix x γ) (WithLp.toLp 2 r) hlam
  have hfun : beeLsqObjective x r γ lam =
      (beeDesignMatrix x γ).tikhonovObjective (WithLp.toLp 2 r) lam := by
    ext W
    exact beeLsqObjective_eq_tikhonovObjective x r γ lam W
  simpa [hfun, beeTrainedReadout_def] using hleast

/-- For `λ > 0`, `beeTrainedReadout` is the unique global minimizer of `beeLsqObjective`. -/
theorem bee_lsq_unique_minimizer {n ℓ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin ℓ → ℝ) (γ : ℝ) {lam : ℝ} (hlam : 0 < lam) (W : EuclideanSpace ℝ (Fin n)) :
    beeLsqObjective x r γ lam W =
      beeLsqObjective x r γ lam (beeTrainedReadout x r γ lam) ↔
      W = beeTrainedReadout x r γ lam := by
  rw [beeLsqObjective_eq_tikhonovObjective, beeLsqObjective_eq_tikhonovObjective,
    beeTrainedReadout_def]
  exact Matrix.tikhonovObjective_eq_iff (beeDesignMatrix x γ) (WithLp.toLp 2 r) hlam W

/-! ### Algorithm 2: One-Step Offline Learning and Greedy Policy Update -/

/-- Pack a `(reward, action)` pair `(r, a)` into `EuclideanSpace ℝ (Fin 2)`. -/
def beePairVec (r a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r, a]

/-- Definitional equation for `beePairVec`. -/
theorem beePairVec_def : beePairVec = fun r a ↦ WithLp.toLp 2 ![r, a] := by rfl

/-- Coordinate `0` of `beePairVec r a` is the nectar observation `r`. -/
@[simp]
lemma beePairVec_apply_zero (r a : ℝ) : beePairVec r a 0 = r := by rfl

/-- Coordinate `1` of `beePairVec r a` is the action `a`. -/
@[simp]
lemma beePairVec_apply_one (r a : ℝ) : beePairVec r a 1 = a := by rfl

/-- Reservoir state trajectory `x_{k+1} = p.update x_k (r_k, a_k)` driven by nectar observations
`r` and actions `a` starting from initial reservoir state `x₀`. -/
noncomputable def beeCollectStates {n : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r a : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => p.update (beeCollectStates p x₀ r a k) (beePairVec (r k) (a k))

/-- Initial state of `beeCollectStates`. -/
@[simp]
lemma beeCollectStates_zero {n : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r a : ℕ → ℝ) :
    beeCollectStates p x₀ r a 0 = x₀ := by rfl

/-- Recursive step of `beeCollectStates`. -/
@[simp]
lemma beeCollectStates_succ {n : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r a : ℕ → ℝ) (k : ℕ) :
    beeCollectStates p x₀ r a (k + 1) =
      p.update (beeCollectStates p x₀ r a k) (beePairVec (r k) (a k)) := by rfl

/-- Greedy action maximizing `⟨W, p.update x (r, A i)⟩` over a nonempty finite action grid
`A : Fin (m + 1) → ℝ`. -/
noncomputable def beeGreedyAction {n m : ℕ} (p : ESNParams n 2)
    (W x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (A : Fin (m + 1) → ℝ) : ℝ :=
  A (Finset.exists_max_image Finset.univ
    (fun i : Fin (m + 1) ↦ inner ℝ W (p.update x (beePairVec r (A i))))
    Finset.univ_nonempty).choose

/-- `beeGreedyAction` selects an action belonging to the candidate grid `A`. -/
theorem beeGreedyAction_mem_range {n m : ℕ} (p : ESNParams n 2)
    (W x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (A : Fin (m + 1) → ℝ) :
    beeGreedyAction p W x r A ∈ Set.range A :=
  ⟨_, rfl⟩

/-- `beeGreedyAction` maximizes the estimated next-state value `⟨W, p.update x (r, A i)⟩`
over every candidate index `i : Fin (m + 1)`. -/
theorem beeGreedyAction_ge {n m : ℕ} (p : ESNParams n 2)
    (W x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (A : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    inner ℝ W (p.update x (beePairVec r (A i))) ≤
      inner ℝ W (p.update x (beePairVec r (beeGreedyAction p W x r A))) :=
  (Finset.exists_max_image Finset.univ
    (fun j : Fin (m + 1) ↦ inner ℝ W (p.update x (beePairVec r (A j))))
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Reservoir states generated by the one-step offline learning algorithm: follows the initial
exploration policy `a₀` for `k < ℓ`, then switches to the greedy policy under readout `W` for
`k ≥ ℓ`. -/
noncomputable def beeOneStepStates {n m : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) (r a₀ : ℕ → ℝ) (γ lam : ℝ)
    (A : Fin (m + 1) → ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 =>
    let xk := beeOneStepStates p x₀ ℓ r a₀ γ lam A k
    let W := beeTrainedReadout (beeCollectStates p x₀ r a₀) (fun j : Fin ℓ ↦ r (j : ℕ)) γ lam
    if k < ℓ then p.update xk (beePairVec (r k) (a₀ k))
    else p.update xk (beePairVec (r k) (beeGreedyAction p W xk (r k) A))

/-- Initial state of `beeOneStepStates`. -/
@[simp]
lemma beeOneStepStates_zero {n m : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) (r a₀ : ℕ → ℝ) (γ lam : ℝ)
    (A : Fin (m + 1) → ℝ) :
    beeOneStepStates p x₀ ℓ r a₀ γ lam A 0 = x₀ := by rfl

/-- During the offline training phase `k ≤ ℓ`, `beeOneStepStates` agrees with
`beeCollectStates`. -/
theorem beeOneStepStates_eq_collect {n m : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) (r a₀ : ℕ → ℝ) (γ lam : ℝ)
    (A : Fin (m + 1) → ℝ) {k : ℕ} (hk : k ≤ ℓ) :
    beeOneStepStates p x₀ ℓ r a₀ γ lam A k = beeCollectStates p x₀ r a₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < ℓ := Nat.lt_of_succ_le hk
    simp only [beeOneStepStates, hlt, ↓reduceIte, beeCollectStates_succ, ih hlt.le]

/-- One-step offline learning algorithm for Bee World (Algorithm 2): collects `ℓ` reservoir state
transitions under initial exploration actions `a₀`, solves the Tikhonov least-squares problem for
the readout `W`, and executes the greedy policy over candidate actions `A` for steps `k ≥ ℓ`.
Returns `(W, x, a)`. -/
noncomputable def beeOneStepAlgorithm {n m : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) (r a₀ : ℕ → ℝ) (γ lam : ℝ)
    (A : Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) × (ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → ℝ) :=
  let xTrain := beeCollectStates p x₀ r a₀
  let W := beeTrainedReadout xTrain (fun j : Fin ℓ ↦ r (j : ℕ)) γ lam
  let x := beeOneStepStates p x₀ ℓ r a₀ γ lam A
  let a := fun k : ℕ ↦ if k < ℓ then a₀ k else beeGreedyAction p W (x k) (r k) A
  (W, x, a)

/-- Complete specification of `beeOneStepAlgorithm`: for `λ > 0`, the learned readout `W` is the
unique global minimizer of the Tikhonov objective on the collected training trajectory, the state
trajectory starts at `x₀` and matches the training trajectory through step `ℓ`, every action for
`k ≥ ℓ` lies in `Set.range A` and maximizes the estimated next-state value over the grid `A`, and
every step satisfies `x_{k+1} = p.update x_k (r_k, a_k)`. -/
theorem beeOneStepAlgorithm_spec {n m : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) (r a₀ : ℕ → ℝ) (γ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (A : Fin (m + 1) → ℝ) :
    let res := beeOneStepAlgorithm p x₀ ℓ r a₀ γ lam A
    let W := res.1
    let x := res.2.1
    let a := res.2.2
    let xTrain := beeCollectStates p x₀ r a₀
    let rTrain : Fin ℓ → ℝ := fun j ↦ r (j : ℕ)
    IsLeast (Set.range (beeLsqObjective xTrain rTrain γ lam))
        (beeLsqObjective xTrain rTrain γ lam W) ∧
      (∀ W', beeLsqObjective xTrain rTrain γ lam W' =
          beeLsqObjective xTrain rTrain γ lam W ↔ W' = W) ∧
      x 0 = x₀ ∧
      (∀ k, k ≤ ℓ → x k = xTrain k) ∧
      (∀ k, k < ℓ → a k = a₀ k) ∧
      (∀ k, ℓ ≤ k → a k ∈ Set.range A ∧
        ∀ i : Fin (m + 1),
          inner ℝ W (p.update (x k) (beePairVec (r k) (A i))) ≤
            inner ℝ W (p.update (x k) (beePairVec (r k) (a k)))) ∧
      (∀ k, x (k + 1) = p.update (x k) (beePairVec (r k) (a k))) := by
  dsimp only [beeOneStepAlgorithm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bee_lsq_isLeast (beeCollectStates p x₀ r a₀) (fun j : Fin ℓ ↦ r (j : ℕ)) γ hlam
  · intro W'
    exact bee_lsq_unique_minimizer (beeCollectStates p x₀ r a₀)
      (fun j : Fin ℓ ↦ r (j : ℕ)) γ hlam W'
  · rfl
  · intro k hk
    exact beeOneStepStates_eq_collect p x₀ ℓ r a₀ γ lam A hk
  · intro k hk
    exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
  · intro k hk
    have hnot : ¬ k < ℓ := Nat.not_lt.mpr hk
    have ha : (if k < ℓ then a₀ k else
        beeGreedyAction p
          (beeTrainedReadout (beeCollectStates p x₀ r a₀) (fun j : Fin ℓ ↦ r (j : ℕ)) γ lam)
          (beeOneStepStates p x₀ ℓ r a₀ γ lam A k) (r k) A) =
        beeGreedyAction p
          (beeTrainedReadout (beeCollectStates p x₀ r a₀) (fun j : Fin ℓ ↦ r (j : ℕ)) γ lam)
          (beeOneStepStates p x₀ ℓ r a₀ γ lam A k) (r k) A :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [ha]
    exact ⟨beeGreedyAction_mem_range _ _ _ _ _, fun i ↦ beeGreedyAction_ge _ _ _ _ _ i⟩
  · intro k
    by_cases hk : k < ℓ
    · simp [beeOneStepStates, hk]
    · simp [beeOneStepStates, hk]

/-! ### Part 2: Smooth Analytic Solution — Regularized Penalty and Euler–Lagrange ODE -/

/-- Regularized control barrier penalty `f_ε(u) = -ε log(cos(π u / (2 c)))` on `(-c, c)`. -/
noncomputable def beePenalty (c ε u : ℝ) : ℝ :=
  -ε * Real.log (Real.cos (Real.pi * u / (2 * c)))

/-- Definitional equation for `beePenalty`. -/
theorem beePenalty_def :
    beePenalty = fun c ε u ↦ -ε * Real.log (Real.cos (Real.pi * u / (2 * c))) := by rfl

/-- Evaluation formula for `beePenalty`. -/
theorem beePenalty_apply (c ε u : ℝ) :
    beePenalty c ε u = -ε * Real.log (Real.cos (Real.pi * u / (2 * c))) := by rfl

/-- The regularized penalty vanishes at zero velocity `u = 0`. -/
@[simp]
theorem beePenalty_zero (c ε : ℝ) : beePenalty c ε 0 = 0 := by
  simp [beePenalty_apply]

/-- The regularized penalty is an even function of the velocity `u`. -/
theorem beePenalty_neg (c ε u : ℝ) : beePenalty c ε (-u) = beePenalty c ε u := by
  rw [beePenalty_apply, beePenalty_apply]
  have harg : Real.pi * -u / (2 * c) = -(Real.pi * u / (2 * c)) := by ring
  rw [harg, Real.cos_neg]

/-- For `c > 0` and `u ∈ (-c, c)`, the rescaled angle `π u / (2 c)` lies in `(-π/2, π/2)`,
so `cos(π u / (2 c)) > 0`. -/
theorem cos_pi_mul_div_pos {c u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo (-c) c) :
    0 < Real.cos (Real.pi * u / (2 * c)) := by
  apply Real.cos_pos_of_mem_Ioo
  rw [Set.mem_Ioo] at hu ⊢
  have h2c : (0 : ℝ) < 2 * c := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ h2c]
    nlinarith
  · rw [div_lt_iff₀ h2c]
    nlinarith

/-- For `c > 0` and `u ∈ (-c, c)`, `cos(π u / (2 c)) ∈ (0, 1]`. -/
theorem cos_pi_mul_div_mem_Ioc {c u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo (-c) c) :
    Real.cos (Real.pi * u / (2 * c)) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨cos_pi_mul_div_pos hc hu, Real.cos_le_one _⟩

/-- The regularized penalty is nonnegative on `(-c, c)` whenever `c > 0` and `ε ≥ 0`. -/
theorem beePenalty_nonneg {c ε u : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hu : u ∈ Set.Ioo (-c) c) :
    0 ≤ beePenalty c ε u := by
  rw [beePenalty_apply]
  have hpos : 0 < Real.cos (Real.pi * u / (2 * c)) := cos_pi_mul_div_pos hc hu
  have hlog : Real.log (Real.cos (Real.pi * u / (2 * c))) ≤ 0 :=
    Real.log_nonpos hpos.le (Real.cos_le_one _)
  nlinarith

/-- Pointwise convergence `f_ε(u) → 0` as `ε → 0⁺` for `c > 0` and `u ∈ (-c, c)`. -/
theorem tendsto_beePenalty_eps_zero {c u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo (-c) c) :
    Tendsto (fun ε ↦ beePenalty c ε u) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
      (g := fun ε : ℝ ↦ ε * (-Real.log (Real.cos (Real.pi * u / (2 * c))))) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact beePenalty_nonneg hc hε.le hu
  · filter_upwards [self_mem_nhdsWithin] with ε _
    rw [beePenalty_apply]; linarith
  · have hcont : Continuous (fun ε : ℝ ↦ ε * (-Real.log (Real.cos (Real.pi * u / (2 * c))))) :=
      continuous_id.mul continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Barrier blow-up `f_ε(u) → +∞` as `u → c⁻` for `c > 0` and `ε > 0`. -/
theorem tendsto_beePenalty_boundary_right {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (fun u ↦ beePenalty c ε u) (𝓝[<] c) atTop := by
  have h2c : (0 : ℝ) < 2 * c := by positivity
  have harg_at : Real.pi * c / (2 * c) = Real.pi / 2 := by
    field_simp [hc.ne']
  have harg : Tendsto (fun u : ℝ ↦ Real.pi * u / (2 * c)) (𝓝[<] c) (𝓝[<] (Real.pi / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun u : ℝ ↦ Real.pi * u / (2 * c)) :=
        (continuous_const.mul continuous_id).div_const (2 * c)
      simpa [harg_at] using (hcont.tendsto c).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change Real.pi * u / (2 * c) < Real.pi / 2
      rw [div_lt_iff₀ h2c]
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      nlinarith [Set.mem_Iio.mp hu]
  have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [Real.cos_pi_div_two] using Real.continuous_cos.tendsto (Real.pi / 2)
        |>.mono_left nhdsWithin_le_nhds
    · have hmem : Set.Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
        Ioo_mem_nhdsLT (by positivity)
      filter_upwards [hmem] with θ hθ
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hlog : Tendsto (fun u : ℝ ↦ Real.log (Real.cos (Real.pi * u / (2 * c))))
      (𝓝[<] c) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (hcos.comp harg)
  have hneg : Tendsto (fun u : ℝ ↦ -(Real.log (Real.cos (Real.pi * u / (2 * c)))))
      (𝓝[<] c) atTop :=
    tendsto_neg_atBot_atTop.comp hlog
  have hmul : Tendsto (fun u : ℝ ↦ ε * -(Real.log (Real.cos (Real.pi * u / (2 * c)))))
      (𝓝[<] c) atTop :=
    hneg.const_mul_atTop hε
  refine hmul.congr fun u ↦ ?_
  rw [beePenalty_apply]
  ring

/-- Symmetric barrier blow-up `f_ε(u) → +∞` as `u → (-c)⁺` for `c > 0` and `ε > 0`. -/
theorem tendsto_beePenalty_boundary_left {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (fun u ↦ beePenalty c ε u) (𝓝[>] (-c)) atTop := by
  have hneg : Tendsto (fun u : ℝ ↦ -u) (𝓝[>] (-c)) (𝓝[<] c) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (-c)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact neg_lt.mp (Set.mem_Ioi.mp hu)
  refine ((tendsto_beePenalty_boundary_right hc hε).comp hneg).congr fun u ↦ ?_
  exact beePenalty_neg c ε u

/-- First derivative of the regularized penalty on `(-c, c)`:
`f_ε'(u) = (π ε / (2 c)) tan(π u / (2 c))`. -/
theorem hasDerivAt_beePenalty {c ε u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo (-c) c) :
    HasDerivAt (beePenalty c ε)
      (Real.pi * ε / (2 * c) * Real.tan (Real.pi * u / (2 * c))) u := by
  have hcos_pos : 0 < Real.cos (Real.pi * u / (2 * c)) := cos_pi_mul_div_pos hc hu
  have h1 : HasDerivAt (fun u ↦ Real.pi * u / (2 * c)) (Real.pi / (2 * c)) u := by
    simpa [mul_div_assoc] using ((hasDerivAt_id u).const_mul Real.pi).div_const (2 * c)
  have h2 : HasDerivAt (fun u ↦ Real.cos (Real.pi * u / (2 * c)))
      (-Real.sin (Real.pi * u / (2 * c)) * (Real.pi / (2 * c))) u :=
    h1.cos
  have h3 : HasDerivAt (fun u ↦ Real.log (Real.cos (Real.pi * u / (2 * c))))
      ((-Real.sin (Real.pi * u / (2 * c)) * (Real.pi / (2 * c))) /
        Real.cos (Real.pi * u / (2 * c))) u :=
    h2.log hcos_pos.ne'
  have h4 := h3.const_mul (-ε)
  have hfn : beePenalty c ε = fun u ↦ -ε * Real.log (Real.cos (Real.pi * u / (2 * c))) :=
    funext fun _ ↦ beePenalty_apply _ _ _
  rw [hfn]
  convert h4 using 1
  rw [Real.tan_eq_sin_div_cos]
  ring

/-- Second derivative of the regularized penalty on `(-c, c)`:
`f_ε''(u) = ε (π / (2 c))² / cos²(π u / (2 c))`. -/
theorem hasDerivAt_deriv_beePenalty {c ε u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo (-c) c) :
    HasDerivAt (fun u ↦ Real.pi * ε / (2 * c) * Real.tan (Real.pi * u / (2 * c)))
      (ε * (Real.pi / (2 * c)) ^ 2 / (Real.cos (Real.pi * u / (2 * c))) ^ 2) u := by
  have hcos_pos : 0 < Real.cos (Real.pi * u / (2 * c)) := cos_pi_mul_div_pos hc hu
  have h1 : HasDerivAt (fun u ↦ Real.pi * u / (2 * c)) (Real.pi / (2 * c)) u := by
    simpa [mul_div_assoc] using ((hasDerivAt_id u).const_mul Real.pi).div_const (2 * c)
  have h2 : HasDerivAt (fun u ↦ Real.tan (Real.pi * u / (2 * c)))
      ((1 / (Real.cos (Real.pi * u / (2 * c))) ^ 2) * (Real.pi / (2 * c))) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tan hcos_pos.ne').comp u h1
  have h3 := h2.const_mul (Real.pi * ε / (2 * c))
  convert h3 using 1
  ring

/-- For `c > 0` and `ε > 0`, the regularized penalty `beePenalty c ε` is strictly convex on
`(-c, c)`. -/
theorem strictConvexOn_beePenalty {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    StrictConvexOn ℝ (Set.Ioo (-c) c) (beePenalty c ε) := by
  have hconv : Convex ℝ (Set.Ioo (-c) c) := convex_Ioo (-c) c
  have hcont : ContinuousOn (beePenalty c ε) (Set.Ioo (-c) c) :=
    fun u hu ↦ (hasDerivAt_beePenalty hc hu).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn
      (fun u ↦ Real.pi * ε / (2 * c) * Real.tan (Real.pi * u / (2 * c)))
      (Set.Ioo (-c) c) := by
    refine strictMonoOn_of_deriv_pos hconv ?_ ?_
    · exact fun u hu ↦ (hasDerivAt_deriv_beePenalty hc hu).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ioo (-c) c := by simpa [interior_Ioo] using hu
      rw [(hasDerivAt_deriv_beePenalty hc hu').deriv]
      have hcos : 0 < Real.cos (Real.pi * u / (2 * c)) := cos_pi_mul_div_pos hc hu'
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
  have hderiv_mono : StrictMonoOn (deriv (beePenalty c ε)) (interior (Set.Ioo (-c) c)) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Ioo (-c) c := by simpa [interior_Ioo] using hx
    have hy' : y ∈ Set.Ioo (-c) c := by simpa [interior_Ioo] using hy
    rw [(hasDerivAt_beePenalty hc hx').deriv, (hasDerivAt_beePenalty hc hy').deriv]
    exact hmono hx' hy' hxy
  exact hderiv_mono.strictConvexOn_of_deriv hconv hcont

/-! ### Discounted Lagrangian and Exact Euler–Lagrange Equivalence -/

/-- The discounted Bee World Lagrangian `ℱ(t, y, v) = γ^t (f_ε(v) - n(y, t))`. -/
noncomputable def beeLagrangian (c ε ω γ t y v : ℝ) : ℝ :=
  γ ^ t * (beePenalty c ε v - beeNectar ω y t)

/-- Definitional equation for `beeLagrangian`. -/
theorem beeLagrangian_def :
    beeLagrangian = fun c ε ω γ t y v ↦ γ ^ t * (beePenalty c ε v - beeNectar ω y t) := by rfl

/-- Evaluation formula for `beeLagrangian`. -/
theorem beeLagrangian_apply (c ε ω γ t y v : ℝ) :
    beeLagrangian c ε ω γ t y v = γ ^ t * (beePenalty c ε v - beeNectar ω y t) := by rfl

/-- Expanded formula for `beeLagrangian` matching
`γ^t (-ε log(cos(π v / (2 c))) - cos(ω t) sin(2 π y) - 1)`. -/
theorem beeLagrangian_eq_expanded (c ε ω γ t y v : ℝ) :
    beeLagrangian c ε ω γ t y v =
      γ ^ t * (-ε * Real.log (Real.cos (Real.pi * v / (2 * c))) -
        Real.cos (ω * t) * Real.sin (2 * Real.pi * y) - 1) := by
  rw [beeLagrangian_apply, beePenalty_apply, beeNectar_apply]
  ring

/-- Partial derivative of `beeLagrangian` with respect to position `y`. -/
theorem hasDerivAt_beeLagrangian_y (c ε ω γ t y v : ℝ) :
    HasDerivAt (fun y ↦ beeLagrangian c ε ω γ t y v)
      (-2 * Real.pi * γ ^ t * Real.cos (ω * t) * Real.cos (2 * Real.pi * y)) y := by
  have h1 : HasDerivAt (fun y ↦ beePenalty c ε v - beeNectar ω y t)
      (0 - 2 * Real.pi * Real.cos (ω * t) * Real.cos (2 * Real.pi * y)) y :=
    (hasDerivAt_const y (beePenalty c ε v)).sub (hasDerivAt_beeNectar_pos ω y t)
  have h2 := h1.const_mul (γ ^ t)
  have hfn : (fun y ↦ beeLagrangian c ε ω γ t y v) =
      fun y ↦ γ ^ t * (beePenalty c ε v - beeNectar ω y t) :=
    funext fun _ ↦ beeLagrangian_apply _ _ _ _ _ _ _
  rw [hfn]
  convert h2 using 1
  ring

/-- Partial derivative of `beeLagrangian` with respect to velocity `v` on `(-c, c)`. -/
theorem hasDerivAt_beeLagrangian_v {c : ℝ} (hc : 0 < c) (ε ω γ t y : ℝ) {v : ℝ}
    (hv : v ∈ Set.Ioo (-c) c) :
    HasDerivAt (fun v ↦ beeLagrangian c ε ω γ t y v)
      (Real.pi * ε / (2 * c) * (γ ^ t * Real.tan (Real.pi * v / (2 * c)))) v := by
  have h1 : HasDerivAt (fun v ↦ beePenalty c ε v - beeNectar ω y t)
      (Real.pi * ε / (2 * c) * Real.tan (Real.pi * v / (2 * c)) - 0) v :=
    (hasDerivAt_beePenalty hc hv).sub (hasDerivAt_const v (beeNectar ω y t))
  have h2 := h1.const_mul (γ ^ t)
  have hfn : (fun v ↦ beeLagrangian c ε ω γ t y v) =
      fun v ↦ γ ^ t * (beePenalty c ε v - beeNectar ω y t) :=
    funext fun _ ↦ beeLagrangian_apply _ _ _ _ _ _ _
  rw [hfn]
  convert h2 using 1
  ring

/-- Conjugate momentum `∂ℱ/∂v = (π ε / (2 c)) γ^t tan(π v / (2 c))`. -/
noncomputable def beeMomentum (c ε γ t v : ℝ) : ℝ :=
  Real.pi * ε / (2 * c) * (γ ^ t * Real.tan (Real.pi * v / (2 * c)))

/-- Definitional equation for `beeMomentum`. -/
theorem beeMomentum_def :
    beeMomentum =
      fun c ε γ t v ↦ Real.pi * ε / (2 * c) * (γ ^ t * Real.tan (Real.pi * v / (2 * c))) := by
  rfl

/-- Evaluation formula for `beeMomentum`. -/
theorem beeMomentum_apply (c ε γ t v : ℝ) :
    beeMomentum c ε γ t v =
      Real.pi * ε / (2 * c) * (γ ^ t * Real.tan (Real.pi * v / (2 * c))) := by rfl

/-- Time derivative of the conjugate momentum along a differentiable velocity trajectory `v`. -/
theorem hasDerivAt_beeMomentum {c ε γ t a : ℝ} {v : ℝ → ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hv : v t ∈ Set.Ioo (-c) c) (hva : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ beeMomentum c ε γ s (v s))
      (Real.pi * ε / (2 * c) * γ ^ t *
        (Real.log γ * Real.tan (Real.pi * v t / (2 * c)) +
          Real.pi * a / (2 * c) / (Real.cos (Real.pi * v t / (2 * c))) ^ 2)) t := by
  have hcos_pos : 0 < Real.cos (Real.pi * v t / (2 * c)) := cos_pi_mul_div_pos hc hv
  have hpow : HasDerivAt (fun s : ℝ ↦ γ ^ s) (Real.log γ * γ ^ t) t := by
    simpa using (hasDerivAt_id t).const_rpow hγ
  have harg : HasDerivAt (fun s ↦ Real.pi * v s / (2 * c)) (Real.pi * a / (2 * c)) t :=
    (hva.const_mul Real.pi).div_const (2 * c)
  have htan : HasDerivAt (fun s ↦ Real.tan (Real.pi * v s / (2 * c)))
      ((1 / (Real.cos (Real.pi * v t / (2 * c))) ^ 2) * (Real.pi * a / (2 * c))) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tan hcos_pos.ne').comp t harg
  have hprod := (hpow.mul htan).const_mul (Real.pi * ε / (2 * c))
  have hfn : (fun s ↦ beeMomentum c ε γ s (v s)) =
      fun s ↦ Real.pi * ε / (2 * c) * (γ ^ s * Real.tan (Real.pi * v s / (2 * c))) :=
    funext fun _ ↦ beeMomentum_apply _ _ _ _ _
  rw [hfn]
  convert hprod using 1
  ring

/-- Right-hand side of the optimal acceleration ODE in the smooth Bee World dynamical system. -/
noncomputable def beeOptimalAccel (c ε ω γ t y v : ℝ) : ℝ :=
  -(2 * c * (Real.cos (Real.pi * v / (2 * c))) ^ 2 / Real.pi) *
    (4 * c * Real.cos (ω * t) * Real.cos (2 * Real.pi * y) / ε +
      Real.log γ * Real.tan (Real.pi * v / (2 * c)))

/-- Definitional equation for `beeOptimalAccel`. -/
theorem beeOptimalAccel_def :
    beeOptimalAccel = fun c ε ω γ t y v ↦
      -(2 * c * (Real.cos (Real.pi * v / (2 * c))) ^ 2 / Real.pi) *
        (4 * c * Real.cos (ω * t) * Real.cos (2 * Real.pi * y) / ε +
          Real.log γ * Real.tan (Real.pi * v / (2 * c))) := by rfl

/-- Evaluation formula for `beeOptimalAccel`. -/
theorem beeOptimalAccel_apply (c ε ω γ t y v : ℝ) :
    beeOptimalAccel c ε ω γ t y v =
      -(2 * c * (Real.cos (Real.pi * v / (2 * c))) ^ 2 / Real.pi) *
        (4 * c * Real.cos (ω * t) * Real.cos (2 * Real.pi * y) / ε +
          Real.log γ * Real.tan (Real.pi * v / (2 * c))) := by rfl

/-- Exact Euler–Lagrange derivation and equivalence to the optimal Bee World acceleration ODE:
under `c > 0`, `ε > 0`, `γ > 0`, `v(t) ∈ (-c, c)`, and `v'(t) = a`, the Euler–Lagrange residual
`d/dt (∂ℱ/∂v) - ∂ℱ/∂y` vanishes at `t` if and only if `a = beeOptimalAccel c ε ω γ t (y t) (v t)`.
-/
theorem bee_eulerLagrange_iff_ode {c ε ω γ t a : ℝ} {y v : ℝ → ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) (hv : v t ∈ Set.Ioo (-c) c)
    (hva : HasDerivAt v a t) :
    deriv (fun s ↦ deriv (fun u ↦ beeLagrangian c ε ω γ s (y s) u) (v s)) t -
        deriv (fun w ↦ beeLagrangian c ε ω γ t w (v t)) (y t) = 0 ↔
      a = beeOptimalAccel c ε ω γ t (y t) (v t) := by
  have hev : (fun s ↦ deriv (fun u ↦ beeLagrangian c ε ω γ s (y s) u) (v s)) =ᶠ[𝓝 t]
      (fun s ↦ beeMomentum c ε γ s (v s)) := by
    have hmem : ∀ᶠ s in 𝓝 t, v s ∈ Set.Ioo (-c) c :=
      hva.continuousAt.eventually (isOpen_Ioo.mem_nhds hv)
    filter_upwards [hmem] with s hs
    exact (hasDerivAt_beeLagrangian_v hc ε ω γ s (y s) hs).deriv
  have hd_mom : deriv (fun s ↦ deriv (fun u ↦ beeLagrangian c ε ω γ s (y s) u) (v s)) t =
      Real.pi * ε / (2 * c) * γ ^ t *
        (Real.log γ * Real.tan (Real.pi * v t / (2 * c)) +
          Real.pi * a / (2 * c) / (Real.cos (Real.pi * v t / (2 * c))) ^ 2) := by
    rw [hev.deriv_eq, (hasDerivAt_beeMomentum hc hγ hv hva).deriv]
  have hd_y : deriv (fun w ↦ beeLagrangian c ε ω γ t w (v t)) (y t) =
      -2 * Real.pi * γ ^ t * Real.cos (ω * t) * Real.cos (2 * Real.pi * y t) :=
    (hasDerivAt_beeLagrangian_y c ε ω γ t (y t) (v t)).deriv
  rw [hd_mom, hd_y]
  have hcos_pos : 0 < Real.cos (Real.pi * v t / (2 * c)) := cos_pi_mul_div_pos hc hv
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow : 0 < γ ^ t := Real.rpow_pos_of_pos hγ t
  have hfactor :
      Real.pi * ε / (2 * c) * γ ^ t *
          (Real.log γ * Real.tan (Real.pi * v t / (2 * c)) +
            Real.pi * a / (2 * c) / (Real.cos (Real.pi * v t / (2 * c))) ^ 2) -
        (-2 * Real.pi * γ ^ t * Real.cos (ω * t) * Real.cos (2 * Real.pi * y t)) =
      (Real.pi ^ 2 * ε * γ ^ t / (4 * c ^ 2 * (Real.cos (Real.pi * v t / (2 * c))) ^ 2)) *
        (a - beeOptimalAccel c ε ω γ t (y t) (v t)) := by
    rw [beeOptimalAccel_apply]
    field_simp [hc.ne', hε.ne', hpi.ne', hcos_pos.ne']
    ring
  rw [hfactor, mul_eq_zero, sub_eq_zero]
  have hcoeff_pos :
      0 < Real.pi ^ 2 * ε * γ ^ t / (4 * c ^ 2 * (Real.cos (Real.pi * v t / (2 * c))) ^ 2) := by
    positivity
  simp [hcoeff_pos.ne']

/-- Euler–Lagrange equivalence written directly in terms of `deriv y` along a trajectory `y`
whose derivative equals `v` near `t` with acceleration `v'(t) = a`. -/
theorem bee_eulerLagrange_deriv_iff_ode {c ε ω γ t a : ℝ} {y v : ℝ → ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) (hv : v t ∈ Set.Ioo (-c) c)
    (hy : ∀ᶠ s in 𝓝 t, HasDerivAt y (v s) s) (hva : HasDerivAt v a t) :
    deriv (fun s ↦ deriv (fun u ↦ beeLagrangian c ε ω γ s (y s) u) (deriv y s)) t -
        deriv (fun w ↦ beeLagrangian c ε ω γ t w (deriv y t)) (y t) = 0 ↔
      a = beeOptimalAccel c ε ω γ t (y t) (v t) := by
  have hdy : deriv y =ᶠ[𝓝 t] v := hy.mono fun s hs ↦ hs.deriv
  have hdy_t : deriv y t = v t := hdy.self_of_nhds
  have hev : (fun s ↦ deriv (fun u ↦ beeLagrangian c ε ω γ s (y s) u) (deriv y s)) =ᶠ[𝓝 t]
      (fun s ↦ deriv (fun u ↦ beeLagrangian c ε ω γ s (y s) u) (v s)) :=
    hdy.mono fun s hs ↦ by dsimp only; rw [hs]
  rw [hev.deriv_eq, hdy_t]
  exact bee_eulerLagrange_iff_ode hc hε hγ hv hva

/-- The 3D autonomous vector field `(v̇, ẏ, τ̇)` of the smooth Bee World dynamical system. -/
noncomputable def beeODEField (c ε ω γ v y τ : ℝ) : ℝ × ℝ × ℝ :=
  (beeOptimalAccel c ε ω γ τ y v, v, 1)

/-- Definitional equation for `beeODEField`. -/
theorem beeODEField_def :
    beeODEField = fun c ε ω γ v y τ ↦ (beeOptimalAccel c ε ω γ τ y v, v, 1) := by rfl

/-- Evaluation formula for `beeODEField`. -/
theorem beeODEField_apply (c ε ω γ v y τ : ℝ) :
    beeODEField c ε ω γ v y τ = (beeOptimalAccel c ε ω γ τ y v, v, 1) := by rfl

/-- Equivalence between the 3D autonomous ODE `(v̇, ẏ, τ̇) = beeODEField c ε ω γ v y τ`
and the Euler–Lagrange equation for a trajectory `(y, v)` with `y'(t) = v(t)` and `v'(t) = a`. -/
theorem hasDerivAt_beeODEField_iff_eulerLagrange {c ε ω γ t a : ℝ} {y v : ℝ → ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) (hv : v t ∈ Set.Ioo (-c) c)
    (hy : HasDerivAt y (v t) t) (hva : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ (v s, y s, s)) (beeODEField c ε ω γ (v t) (y t) t) t ↔
      deriv (fun s ↦ deriv (fun u ↦ beeLagrangian c ε ω γ s (y s) u) (v s)) t -
        deriv (fun w ↦ beeLagrangian c ε ω γ t w (v t)) (y t) = 0 := by
  rw [beeODEField_apply, bee_eulerLagrange_iff_ode hc hε hγ hv hva]
  constructor
  · intro h
    have hprod : HasDerivAt (fun s ↦ (v s, y s, s)) (a, v t, 1) t :=
      hva.prodMk (hy.prodMk (hasDerivAt_id t))
    exact congrArg Prod.fst (hprod.unique h)
  · intro ha
    rw [← ha]
    exact hva.prodMk (hy.prodMk (hasDerivAt_id t))

end

end Papers.arxiv_2102_06258
