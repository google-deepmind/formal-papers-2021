module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and Evangelos A. Theodorou,
"Constrained Covariance Steering Based Tube-MPPI",
arXiv:2110.07744 (v2), https://arxiv.org/abs/2110.07744.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Problem Statement and Stochastic Linear Dynamics (`arXiv:2110.07744v2`, Section II)

This module formalizes the discrete-time stochastic linear dynamics, planar 4-state 2-input
agent model and forward-Euler double-integrator specialization, finite-horizon MPPI trajectory
objective functional, spherical obstacle geometry, and chance-constrained safe trajectory
optimization problem from Section II (`problem.tex`) of Isin M. Balci, Efstathios Bakolas,
Bogdan Vlahov, and Evangelos A. Theodorou, *"Constrained Covariance Steering Based Tube-MPPI"*
(`arXiv:2110.07744v2`).

## Main declarations

- **Discrete-time stochastic and nominal linear dynamics**:
  - `stochLinearTrajectory`: state rollout $x_{k+1} = A_k x_k + B_k u_k + w_k$ from $x_0$.
  - `nominalLinearTrajectory`: disturbance-free state rollout
    $\bar{x}_{k+1} = A_k \bar{x}_k + B_k u_k$, with `stochLinearTrajectory_zero_noise`.
- **Planar 4-state, 2-input agent model and Euler double integrator**:
  - `planarPosMatrix`, `planarVelMatrix`, `planarPosVec`, `planarVelVec`, `planarJoinPosVel`,
    and round-trip identities `planarPosVec_planarJoinPosVel`, `planarVelVec_planarJoinPosVel`,
    and `planarJoinPosVel_planarPosVec_planarVelVec`.
  - `planarDoubleIntegratorA`, `planarDoubleIntegratorB`,
    `planarPosVec_stochLinearTrajectory_doubleIntegrator_succ`, and
    `planarVelVec_stochLinearTrajectory_doubleIntegrator_succ`.
- **Trajectory objective functional, spherical obstacles, and safe trajectory feasibility**:
  - `mppiTrajectoryCost` and `le_mppiTrajectoryCost_of_posSemidef`.
  - `sphericalObstacle`, `obstacleUnion`, and `safePositionRegion`.
  - `IsSafeTrajectoryFeasible`, `isSafeTrajectoryFeasible_iff_stochLinearTrajectory`,
    `isSafeTrajectoryFeasible_stochLinearTrajectory_iff`, and `expectedMPPITrajectoryCost`.

## Source correspondence

- `problem.tex` (`arXiv:2110.07744v2`):
  - `\eqref{eq:linear-dynamics}`: `stochLinearTrajectory`, `planarPosMatrix`, `planarVelMatrix`,
    `planarPosVec`, `planarVelVec`, and `planarJoinPosVel`.
  - `\eqref{eq:objective-function}`: `mppiTrajectoryCost` and `le_mppiTrajectoryCost_of_posSemidef`.
  - `\eqref{prob:prob1}`: `sphericalObstacle`, `obstacleUnion`, `safePositionRegion`,
    `IsSafeTrajectoryFeasible`, and `expectedMPPITrajectoryCost`.
- `mppi.tex` and `main-algorithm.tex`: `nominalLinearTrajectory`.
- `experiments.tex`: `planarDoubleIntegratorA` and
  `planarDoubleIntegratorB`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Matrix

namespace Papers.arxiv_2110_07744

/-! ### Discrete-Time Stochastic and Nominal Linear Dynamics -/

section LinearDynamics

variable {nx nu : Type*} [Fintype nx] [Fintype nu]

/-- Discrete-time stochastic linear state trajectory $x_{k+1} = A_k x_k + B_k u_k + w_k$
starting from initial state $x_0$. -/
def stochLinearTrajectory (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) : ℕ → nx → ℝ
  | 0 => x₀
  | k + 1 => A k *ᵥ stochLinearTrajectory A B x₀ u w k + B k *ᵥ u k + w k

/-- Unfolding identity for `stochLinearTrajectory`. -/
lemma stochLinearTrajectory_def (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) (k : ℕ) :
    stochLinearTrajectory A B x₀ u w k =
      match k with
      | 0 => x₀
      | j + 1 => A j *ᵥ stochLinearTrajectory A B x₀ u w j + B j *ᵥ u j + w j := by
  cases k <;> rfl

/-- Initial state of `stochLinearTrajectory` at time `0`. -/
@[simp, grind =]
lemma stochLinearTrajectory_zero (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) :
    stochLinearTrajectory A B x₀ u w 0 = x₀ :=
  rfl

/-- One-step state transition of `stochLinearTrajectory` at time `k + 1`. -/
@[simp, grind =]
lemma stochLinearTrajectory_succ (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) (k : ℕ) :
    stochLinearTrajectory A B x₀ u w (k + 1) =
      A k *ᵥ stochLinearTrajectory A B x₀ u w k + B k *ᵥ u k + w k :=
  rfl

/-- Disturbance-free nominal discrete-time linear trajectory
$\bar{x}_{k+1} = A_k \bar{x}_k + B_k u_k$ starting from initial state $x_0$. -/
def nominalLinearTrajectory (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) : ℕ → nx → ℝ
  | 0 => x₀
  | k + 1 => A k *ᵥ nominalLinearTrajectory A B x₀ u k + B k *ᵥ u k

/-- Unfolding identity for `nominalLinearTrajectory`. -/
lemma nominalLinearTrajectory_def (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    nominalLinearTrajectory A B x₀ u k =
      match k with
      | 0 => x₀
      | j + 1 => A j *ᵥ nominalLinearTrajectory A B x₀ u j + B j *ᵥ u j := by
  cases k <;> rfl

/-- Initial state of `nominalLinearTrajectory` at time `0`. -/
@[simp, grind =]
lemma nominalLinearTrajectory_zero (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) :
    nominalLinearTrajectory A B x₀ u 0 = x₀ :=
  rfl

/-- One-step state transition of `nominalLinearTrajectory` at time `k + 1`. -/
@[simp, grind =]
lemma nominalLinearTrajectory_succ (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) :
    nominalLinearTrajectory A B x₀ u (k + 1) =
      A k *ᵥ nominalLinearTrajectory A B x₀ u k + B k *ᵥ u k :=
  rfl

/-- Under identically zero additive disturbance, the stochastic linear trajectory coincides with
the nominal linear trajectory at every time step. -/
@[simp]
theorem stochLinearTrajectory_zero_noise (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) :
    stochLinearTrajectory A B x₀ u 0 = nominalLinearTrajectory A B x₀ u := by
  funext k
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

end LinearDynamics

/-! ### Planar 4-State, 2-Input Agent Model and Double Integrator -/

/-- The $2 \times 4$ readout matrix extracting the planar position coordinates $(x_0, x_1)$
from a 4-dimensional planar state vector $x = [p^x, p^y, v^x, v^y]^{\mathrm{T}}$. -/
def planarPosMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if (j : ℕ) = (i : ℕ) then 1 else 0

/-- Unfolding identity for `planarPosMatrix`. -/
lemma planarPosMatrix_def :
    planarPosMatrix =
      Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if (j : ℕ) = (i : ℕ) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `planarPosMatrix`. -/
@[simp, grind =]
lemma planarPosMatrix_apply (i : Fin 2) (j : Fin 4) :
    planarPosMatrix i j = if (j : ℕ) = (i : ℕ) then 1 else 0 :=
  rfl

/-- The $2 \times 4$ readout matrix extracting the planar velocity coordinates $(x_2, x_3)$
from a 4-dimensional planar state vector $x = [p^x, p^y, v^x, v^y]^{\mathrm{T}}$. -/
def planarVelMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if (j : ℕ) = (i : ℕ) + 2 then 1 else 0

/-- Unfolding identity for `planarVelMatrix`. -/
lemma planarVelMatrix_def :
    planarVelMatrix =
      Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if (j : ℕ) = (i : ℕ) + 2 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `planarVelMatrix`. -/
@[simp, grind =]
lemma planarVelMatrix_apply (i : Fin 2) (j : Fin 4) :
    planarVelMatrix i j = if (j : ℕ) = (i : ℕ) + 2 then 1 else 0 :=
  rfl

/-- Planar Euclidean position vector $p = [x_0, x_1]^{\mathrm{T}} \in \mathbb{R}^2$ extracted from
a 4-dimensional state $x \in \mathbb{R}^4$. -/
def planarPosVec (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (planarPosMatrix *ᵥ x)

/-- Unfolding identity for `planarPosVec`. -/
lemma planarPosVec_def (x : Fin 4 → ℝ) :
    planarPosVec x = WithLp.toLp 2 (planarPosMatrix *ᵥ x) :=
  rfl

/-- Planar Euclidean velocity vector $v = [x_2, x_3]^{\mathrm{T}} \in \mathbb{R}^2$ extracted from
a 4-dimensional state $x \in \mathbb{R}^4$. -/
def planarVelVec (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (planarVelMatrix *ᵥ x)

/-- Unfolding identity for `planarVelVec`. -/
lemma planarVelVec_def (x : Fin 4 → ℝ) :
    planarVelVec x = WithLp.toLp 2 (planarVelMatrix *ᵥ x) :=
  rfl

/-- Coordinatewise evaluation of `planarPosVec`. -/
@[simp, grind =]
lemma planarPosVec_apply (x : Fin 4 → ℝ) (i : Fin 2) :
    planarPosVec x i = x (Fin.castAdd 2 i) := by
  fin_cases i <;> simp [planarPosVec, mulVec, dotProduct, Fin.sum_univ_four]

/-- Coordinatewise evaluation of `planarVelVec`. -/
@[simp, grind =]
lemma planarVelVec_apply (x : Fin 4 → ℝ) (i : Fin 2) :
    planarVelVec x i = x (Fin.natAdd 2 i) := by
  fin_cases i <;> simp [planarVelVec, mulVec, dotProduct, Fin.sum_univ_four]

/-- Additivity of `planarPosVec`. -/
@[simp]
lemma planarPosVec_add (x y : Fin 4 → ℝ) :
    planarPosVec (x + y) = planarPosVec x + planarPosVec y := by
  ext i
  simp

/-- Additivity of `planarVelVec`. -/
@[simp]
lemma planarVelVec_add (x y : Fin 4 → ℝ) :
    planarVelVec (x + y) = planarVelVec x + planarVelVec y := by
  ext i
  simp

/-- Assembles a planar position vector $p \in \mathbb{R}^2$ and velocity vector
$v \in \mathbb{R}^2$ into the 4-state vector $[p_0, p_1, v_0, v_1]^{\mathrm{T}}$. -/
def planarJoinPosVel (p v : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  fun (j : Fin 4) ↦ if h : (j : ℕ) < 2 then p ⟨(j : ℕ), h⟩ else v ⟨(j : ℕ) - 2, by omega⟩

/-- Unfolding identity for `planarJoinPosVel`. -/
lemma planarJoinPosVel_def (p v : EuclideanSpace ℝ (Fin 2)) :
    planarJoinPosVel p v =
      fun (j : Fin 4) ↦ if h : (j : ℕ) < 2 then p ⟨(j : ℕ), h⟩ else v ⟨(j : ℕ) - 2, by omega⟩ :=
  rfl

/-- Extracting the planar position from `planarJoinPosVel p v` recovers `p`. -/
@[simp]
theorem planarPosVec_planarJoinPosVel (p v : EuclideanSpace ℝ (Fin 2)) :
    planarPosVec (planarJoinPosVel p v) = p := by
  ext i
  fin_cases i <;> simp [planarJoinPosVel]

/-- Extracting the planar velocity from `planarJoinPosVel p v` recovers `v`. -/
@[simp]
theorem planarVelVec_planarJoinPosVel (p v : EuclideanSpace ℝ (Fin 2)) :
    planarVelVec (planarJoinPosVel p v) = v := by
  ext i
  fin_cases i <;> simp [planarJoinPosVel]

/-- Reassembling the planar position and velocity readouts of $x \in \mathbb{R}^4$ recovers $x$. -/
@[simp]
theorem planarJoinPosVel_planarPosVec_planarVelVec (x : Fin 4 → ℝ) :
    planarJoinPosVel (planarPosVec x) (planarVelVec x) = x := by
  funext j
  fin_cases j <;> simp [planarJoinPosVel]

/-- Forward-Euler state transition matrix
$\begin{bmatrix} I_2 & \mathrm{dt}\, I_2 \\ 0 & I_2 \end{bmatrix} \in \mathbb{R}^{4 \times 4}$
for planar double-integrator dynamics with step size `dt`. -/
def planarDoubleIntegratorA (dt : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (i j : Fin 4) ↦
    if i = j then 1
    else if (i : ℕ) + 2 = (j : ℕ) then dt
    else 0

/-- Unfolding identity for `planarDoubleIntegratorA`. -/
lemma planarDoubleIntegratorA_def (dt : ℝ) :
    planarDoubleIntegratorA dt =
      Matrix.of fun (i j : Fin 4) ↦
        if i = j then 1
        else if (i : ℕ) + 2 = (j : ℕ) then dt
        else 0 :=
  rfl

/-- Entrywise evaluation of `planarDoubleIntegratorA`. -/
@[simp, grind =]
lemma planarDoubleIntegratorA_apply (dt : ℝ) (i j : Fin 4) :
    planarDoubleIntegratorA dt i j =
      if i = j then 1
      else if (i : ℕ) + 2 = (j : ℕ) then dt
      else 0 :=
  rfl

/-- Forward-Euler input matrix
$\begin{bmatrix} 0 \\ \mathrm{dt}\, I_2 \end{bmatrix} \in \mathbb{R}^{4 \times 2}$
for planar double-integrator dynamics with step size `dt`. -/
def planarDoubleIntegratorB (dt : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    if (i : ℕ) = (j : ℕ) + 2 then dt else 0

/-- Unfolding identity for `planarDoubleIntegratorB`. -/
lemma planarDoubleIntegratorB_def (dt : ℝ) :
    planarDoubleIntegratorB dt =
      Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
        if (i : ℕ) = (j : ℕ) + 2 then dt else 0 :=
  rfl

/-- Entrywise evaluation of `planarDoubleIntegratorB`. -/
@[simp, grind =]
lemma planarDoubleIntegratorB_apply (dt : ℝ) (i : Fin 4) (j : Fin 2) :
    planarDoubleIntegratorB dt i j =
      if (i : ℕ) = (j : ℕ) + 2 then dt else 0 :=
  rfl

private lemma planarPosVec_planarDoubleIntegratorA_mulVec (dt : ℝ) (x : Fin 4 → ℝ) :
    planarPosVec (planarDoubleIntegratorA dt *ᵥ x) =
      planarPosVec x + dt • planarVelVec x := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

private lemma planarPosVec_planarDoubleIntegratorB_mulVec (dt : ℝ) (u : Fin 2 → ℝ) :
    planarPosVec (planarDoubleIntegratorB dt *ᵥ u) = 0 := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct]

private lemma planarVelVec_planarDoubleIntegratorA_mulVec (dt : ℝ) (x : Fin 4 → ℝ) :
    planarVelVec (planarDoubleIntegratorA dt *ᵥ x) = planarVelVec x := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

private lemma planarVelVec_planarDoubleIntegratorB_mulVec (dt : ℝ) (u : Fin 2 → ℝ) :
    planarVelVec (planarDoubleIntegratorB dt *ᵥ u) = dt • WithLp.toLp 2 u := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct]

/-- One-step Euler position update $p_{k+1} = p_k + \mathrm{dt}\, v_k + w_k^p$ along a planar
double-integrator trajectory. -/
theorem planarPosVec_stochLinearTrajectory_doubleIntegrator_succ (dt : ℝ)
    (x₀ : Fin 4 → ℝ) (u : ℕ → Fin 2 → ℝ) (w : ℕ → Fin 4 → ℝ) (k : ℕ) :
    planarPosVec (stochLinearTrajectory (fun _ ↦ planarDoubleIntegratorA dt)
      (fun _ ↦ planarDoubleIntegratorB dt) x₀ u w (k + 1)) =
    planarPosVec (stochLinearTrajectory (fun _ ↦ planarDoubleIntegratorA dt)
      (fun _ ↦ planarDoubleIntegratorB dt) x₀ u w k) +
      dt • planarVelVec (stochLinearTrajectory (fun _ ↦ planarDoubleIntegratorA dt)
        (fun _ ↦ planarDoubleIntegratorB dt) x₀ u w k) +
      planarPosVec (w k) := by
  simp [planarPosVec_planarDoubleIntegratorA_mulVec, planarPosVec_planarDoubleIntegratorB_mulVec]

/-- One-step Euler velocity update $v_{k+1} = v_k + \mathrm{dt}\, u_k + w_k^v$ along a planar
double-integrator trajectory. -/
theorem planarVelVec_stochLinearTrajectory_doubleIntegrator_succ (dt : ℝ)
    (x₀ : Fin 4 → ℝ) (u : ℕ → Fin 2 → ℝ) (w : ℕ → Fin 4 → ℝ) (k : ℕ) :
    planarVelVec (stochLinearTrajectory (fun _ ↦ planarDoubleIntegratorA dt)
      (fun _ ↦ planarDoubleIntegratorB dt) x₀ u w (k + 1)) =
    planarVelVec (stochLinearTrajectory (fun _ ↦ planarDoubleIntegratorA dt)
      (fun _ ↦ planarDoubleIntegratorB dt) x₀ u w k) +
      dt • WithLp.toLp 2 (u k) +
      planarVelVec (w k) := by
  simp [planarVelVec_planarDoubleIntegratorA_mulVec, planarVelVec_planarDoubleIntegratorB_mulVec]

/-! ### Trajectory Objective Functional, Obstacles, and Safe Trajectory Problem -/

section ObjectiveAndSafety

/-- Finite-horizon MPPI trajectory cost functional
$\mathcal{L}(X^N, U^{N-1}) = \Phi(x_N) +
\sum_{k=0}^{N-1} (q(x_k) + \lambda u_k^{\mathrm{T}} R_k u_k)$. -/
def mppiTrajectoryCost {nx nu : Type*} [Fintype nu] (N : ℕ)
    (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ) (lam : ℝ)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) : ℝ :=
  Φ (x N) + ∑ k ∈ Finset.range N, (q (x k) + lam * (u k ⬝ᵥ (R k *ᵥ u k)))

/-- Unfolding identity for `mppiTrajectoryCost`. -/
lemma mppiTrajectoryCost_def {nx nu : Type*} [Fintype nu] (N : ℕ)
    (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ) (lam : ℝ)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) :
    mppiTrajectoryCost N Φ q R lam x u =
      Φ (x N) + ∑ k ∈ Finset.range N, (q (x k) + lam * (u k ⬝ᵥ (R k *ᵥ u k))) :=
  rfl

/-- Zero-horizon evaluation of `mppiTrajectoryCost`. -/
@[simp, grind =]
lemma mppiTrajectoryCost_zero {nx nu : Type*} [Fintype nu]
    (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ) (lam : ℝ)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) :
    mppiTrajectoryCost 0 Φ q R lam x u = Φ (x 0) := by
  simp [mppiTrajectoryCost]

/-- One-step horizon expansion of `mppiTrajectoryCost`. -/
@[simp]
lemma mppiTrajectoryCost_succ {nx nu : Type*} [Fintype nu] (N : ℕ)
    (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ) (lam : ℝ)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) :
    mppiTrajectoryCost (N + 1) Φ q R lam x u =
      Φ (x (N + 1)) +
        (∑ k ∈ Finset.range N, (q (x k) + lam * (u k ⬝ᵥ (R k *ᵥ u k)))) +
        (q (x N) + lam * (u N ⬝ᵥ (R N *ᵥ u N))) := by
  simp [mppiTrajectoryCost, Finset.sum_range_succ, add_assoc]

/-- When $\lambda \ge 0$ and each control weight matrix $R_k$ ($k < N$) is positive semidefinite,
the state-only cost lower-bounds `mppiTrajectoryCost`. -/
theorem le_mppiTrajectoryCost_of_posSemidef {nx nu : Type*} [Fintype nu] {N : ℕ}
    {Φ : (nx → ℝ) → ℝ} {q : (nx → ℝ) → ℝ} {R : ℕ → Matrix nu nu ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hR : ∀ k < N, (R k).PosSemidef)
    (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) :
    Φ (x N) + ∑ k ∈ Finset.range N, q (x k) ≤ mppiTrajectoryCost N Φ q R lam x u := by
  rw [mppiTrajectoryCost_def]
  gcongr with k hk
  have hkN : k < N := Finset.mem_range.mp hk
  have hquad : 0 ≤ u k ⬝ᵥ (R k *ᵥ u k) := by
    simpa using (hR k hkN).dotProduct_mulVec_nonneg (u k)
  exact le_add_of_nonneg_right (mul_nonneg hlam hquad)

/-- Closed Euclidean ball $\mathcal{O} = \{p \mid \lVert p - s \rVert_2 \le r\}$ representing a
spherical obstacle with center `s` and radius `r`. -/
noncomputable def sphericalObstacle {ι : Type*} [Fintype ι]
    (s : EuclideanSpace ℝ ι) (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  Metric.closedBall s r

/-- Unfolding identity for `sphericalObstacle`. -/
lemma sphericalObstacle_def {ι : Type*} [Fintype ι]
    (s : EuclideanSpace ℝ ι) (r : ℝ) :
    sphericalObstacle s r = Metric.closedBall s r :=
  rfl

/-- Membership characterization of `sphericalObstacle`. -/
@[simp, grind =]
lemma mem_sphericalObstacle_iff {ι : Type*} [Fintype ι]
    {s p : EuclideanSpace ℝ ι} {r : ℝ} :
    p ∈ sphericalObstacle s r ↔ ‖p - s‖ ≤ r := by
  rw [sphericalObstacle_def, Metric.mem_closedBall, dist_eq_norm]

/-- Union $\mathcal{O} = \bigcup_j \mathcal{O}_j$ of an indexed family of spherical obstacles with
centers `s` and radii `r`. -/
noncomputable def obstacleUnion {ι κ : Type*} [Fintype ι]
    (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ) : Set (EuclideanSpace ℝ ι) :=
  ⋃ j, sphericalObstacle (s j) (r j)

/-- Unfolding identity for `obstacleUnion`. -/
lemma obstacleUnion_def {ι κ : Type*} [Fintype ι]
    (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ) :
    obstacleUnion s r = ⋃ j, sphericalObstacle (s j) (r j) :=
  rfl

/-- Membership characterization of `obstacleUnion`. -/
@[simp, grind =]
lemma mem_obstacleUnion_iff {ι κ : Type*} [Fintype ι]
    {s : κ → EuclideanSpace ℝ ι} {r : κ → ℝ} {p : EuclideanSpace ℝ ι} :
    p ∈ obstacleUnion s r ↔ ∃ j, ‖p - s j‖ ≤ r j := by
  simp [obstacleUnion_def]

/-- Obstacle-free safe position set
$\mathcal{X}_{\mathrm{safe}} = \mathcal{X} \setminus \mathcal{O}$ inside an ambient position
domain `Xset`. -/
noncomputable def safePositionRegion {ι κ : Type*} [Fintype ι]
    (Xset : Set (EuclideanSpace ℝ ι))
    (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ) : Set (EuclideanSpace ℝ ι) :=
  Xset \ obstacleUnion s r

/-- Unfolding identity for `safePositionRegion`. -/
lemma safePositionRegion_def {ι κ : Type*} [Fintype ι]
    (Xset : Set (EuclideanSpace ℝ ι))
    (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ) :
    safePositionRegion Xset s r = Xset \ obstacleUnion s r :=
  rfl

/-- Membership characterization of `safePositionRegion`. -/
@[simp, grind =]
lemma mem_safePositionRegion_iff {ι κ : Type*} [Fintype ι]
    {Xset : Set (EuclideanSpace ℝ ι)} {s : κ → EuclideanSpace ℝ ι} {r : κ → ℝ}
    {p : EuclideanSpace ℝ ι} :
    p ∈ safePositionRegion Xset s r ↔ p ∈ Xset ∧ ∀ j, r j < ‖p - s j‖ := by
  simp [safePositionRegion_def]

/-- Feasibility predicate for the finite-horizon chance-constrained stochastic trajectory
optimization problem over measure space $(\Omega, P_0)$: deterministic initial condition
$X_0 = \bar{x}_0$, linear stochastic state transitions for $k < N$, and pointwise safety chance
constraints $P_0(\mathrm{posOf}(X_k) \in \mathcal{X}_{\mathrm{safe}}) \ge 1 - P_{\mathrm{fail}}$
for all $k \le N$. -/
def IsSafeTrajectoryFeasible {Ω nx nu np : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [Fintype nx] [Fintype nu]
    (N : ℕ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (posOf : (nx → ℝ) → EuclideanSpace ℝ np)
    (X : ℕ → Ω → nx → ℝ) (U : ℕ → Ω → nu → ℝ) (W : ℕ → Ω → nx → ℝ)
    (x₀_bar : nx → ℝ) (Xsafe : Set (EuclideanSpace ℝ np)) (Pfail : ℝ) : Prop :=
  (∀ ω, X 0 ω = x₀_bar) ∧
    (∀ k < N, ∀ ω, X (k + 1) ω = A k *ᵥ X k ω + B k *ᵥ U k ω + W k ω) ∧
    ∀ k ≤ N, 1 - Pfail ≤ P₀.real {ω | posOf (X k ω) ∈ Xsafe}

/-- Equivalence unfolding `IsSafeTrajectoryFeasible`. -/
@[simp, grind =]
lemma isSafeTrajectoryFeasible_iff {Ω nx nu np : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [Fintype nx] [Fintype nu]
    (N : ℕ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (posOf : (nx → ℝ) → EuclideanSpace ℝ np)
    (X : ℕ → Ω → nx → ℝ) (U : ℕ → Ω → nu → ℝ) (W : ℕ → Ω → nx → ℝ)
    (x₀_bar : nx → ℝ) (Xsafe : Set (EuclideanSpace ℝ np)) (Pfail : ℝ) :
    IsSafeTrajectoryFeasible P₀ N A B posOf X U W x₀_bar Xsafe Pfail ↔
      (∀ ω, X 0 ω = x₀_bar) ∧
        (∀ k < N, ∀ ω, X (k + 1) ω = A k *ᵥ X k ω + B k *ᵥ U k ω + W k ω) ∧
        ∀ k ≤ N, 1 - Pfail ≤ P₀.real {ω | posOf (X k ω) ∈ Xsafe} :=
  Iff.rfl

/-- Any feasible state process agrees sample-pathwise with `stochLinearTrajectory` at every stage
$k \le N$. -/
theorem IsSafeTrajectoryFeasible.eq_stochLinearTrajectory {Ω nx nu np : Type*}
    [MeasurableSpace Ω] {P₀ : Measure Ω} [Fintype nx] [Fintype nu]
    {N : ℕ} {A : ℕ → Matrix nx nx ℝ} {B : ℕ → Matrix nx nu ℝ}
    {posOf : (nx → ℝ) → EuclideanSpace ℝ np}
    {X : ℕ → Ω → nx → ℝ} {U : ℕ → Ω → nu → ℝ} {W : ℕ → Ω → nx → ℝ}
    {x₀_bar : nx → ℝ} {Xsafe : Set (EuclideanSpace ℝ np)} {Pfail : ℝ}
    (h : IsSafeTrajectoryFeasible P₀ N A B posOf X U W x₀_bar Xsafe Pfail)
    {k : ℕ} (hk : k ≤ N) (ω : Ω) :
    X k ω = stochLinearTrajectory A B x₀_bar (fun j ↦ U j ω) (fun j ↦ W j ω) k := by
  induction k with
  | zero => exact h.1 ω
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    rw [h.2.1 k hkN ω, ih (Nat.le_of_lt hkN), stochLinearTrajectory_succ]

/-- Characterization of `IsSafeTrajectoryFeasible` via sample-path agreement with
`stochLinearTrajectory` on $\{0, \dots, N\}$ together with the safety chance constraints. -/
theorem isSafeTrajectoryFeasible_iff_stochLinearTrajectory {Ω nx nu np : Type*}
    [MeasurableSpace Ω] (P₀ : Measure Ω) [Fintype nx] [Fintype nu]
    (N : ℕ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (posOf : (nx → ℝ) → EuclideanSpace ℝ np)
    (X : ℕ → Ω → nx → ℝ) (U : ℕ → Ω → nu → ℝ) (W : ℕ → Ω → nx → ℝ)
    (x₀_bar : nx → ℝ) (Xsafe : Set (EuclideanSpace ℝ np)) (Pfail : ℝ) :
    IsSafeTrajectoryFeasible P₀ N A B posOf X U W x₀_bar Xsafe Pfail ↔
      (∀ k ≤ N, ∀ ω,
        X k ω = stochLinearTrajectory A B x₀_bar (fun j ↦ U j ω) (fun j ↦ W j ω) k) ∧
      ∀ k ≤ N, 1 - Pfail ≤ P₀.real {ω | posOf (X k ω) ∈ Xsafe} := by
  constructor
  · intro h
    exact ⟨fun k hk ω ↦ h.eq_stochLinearTrajectory hk ω, h.2.2⟩
  · rintro ⟨hpath, hsafe⟩
    refine ⟨fun ω ↦ ?_, fun k hk ω ↦ ?_, hsafe⟩
    · simpa using hpath 0 (Nat.zero_le N) ω
    · rw [hpath (k + 1) (Nat.succ_le_of_lt hk) ω, hpath k (Nat.le_of_lt hk) ω,
        stochLinearTrajectory_succ]

/-- For the canonical sample-path rollout of `stochLinearTrajectory`, `IsSafeTrajectoryFeasible`
reduces directly to the horizon chance constraints. -/
theorem isSafeTrajectoryFeasible_stochLinearTrajectory_iff {Ω nx nu np : Type*}
    [MeasurableSpace Ω] (P₀ : Measure Ω) [Fintype nx] [Fintype nu]
    (N : ℕ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (posOf : (nx → ℝ) → EuclideanSpace ℝ np)
    (U : ℕ → Ω → nu → ℝ) (W : ℕ → Ω → nx → ℝ)
    (x₀_bar : nx → ℝ) (Xsafe : Set (EuclideanSpace ℝ np)) (Pfail : ℝ) :
    IsSafeTrajectoryFeasible P₀ N A B posOf
      (fun k ω ↦ stochLinearTrajectory A B x₀_bar (fun j ↦ U j ω) (fun j ↦ W j ω) k)
      U W x₀_bar Xsafe Pfail ↔
      ∀ k ≤ N, 1 - Pfail ≤ P₀.real
        {ω | posOf (stochLinearTrajectory A B x₀_bar (fun j ↦ U j ω) (fun j ↦ W j ω) k) ∈
          Xsafe} := by
  rw [isSafeTrajectoryFeasible_iff_stochLinearTrajectory]
  simp

/-- Expected finite-horizon MPPI trajectory cost $\mathbb{E}_{P_0}[\mathcal{L}(X^N, U^{N-1})]$
under a measure `P₀`. -/
noncomputable def expectedMPPITrajectoryCost {Ω nx nu : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [Fintype nu] (N : ℕ)
    (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ) (lam : ℝ)
    (X : ℕ → Ω → nx → ℝ) (U : ℕ → Ω → nu → ℝ) : ℝ :=
  ∫ ω, mppiTrajectoryCost N Φ q R lam (fun k ↦ X k ω) (fun k ↦ U k ω) ∂P₀

/-- Unfolding identity for `expectedMPPITrajectoryCost`. -/
lemma expectedMPPITrajectoryCost_def {Ω nx nu : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [Fintype nu] (N : ℕ)
    (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ) (lam : ℝ)
    (X : ℕ → Ω → nx → ℝ) (U : ℕ → Ω → nu → ℝ) :
    expectedMPPITrajectoryCost P₀ N Φ q R lam X U =
      ∫ ω, mppiTrajectoryCost N Φ q R lam (fun k ↦ X k ω) (fun k ↦ U k ω) ∂P₀ :=
  rfl

end ObjectiveAndSafety

end Papers.arxiv_2110_07744
