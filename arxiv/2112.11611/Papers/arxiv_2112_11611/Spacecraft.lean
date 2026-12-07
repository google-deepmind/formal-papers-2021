module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Nan Li, Robert A. E. Zidek,
   Ilya Kolmanovsky, "Continuous Optimization-Based Drift Counteraction Optimal Control: A
   Spacecraft Attitude Control Case Study", arXiv:2112.11611, https://arxiv.org/abs/2112.11611.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11611.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Case Study: Spacecraft Attitude Control Dynamics and Actuation Analysis

Formalizes Section 4 of Tang, Li, Zidek, and Kolmanovsky (`arXiv:2112.11611v1`):

1. **Spacecraft state and control vectors (Eq. (11), `main_v2.tex:310-318`)**: State vector
   $x = [\phi, \theta, \psi, \omega_1, \omega_2, \omega_3, \nu_1, \dots, \nu_p]^\top \in
   \mathbb{R}^{6+p}$ and control input $u = [\dot{\nu}_1, \dots, \dot{\nu}_p]^\top \in
   \mathbb{R}^p$.
2. **Bus inertia, reaction-wheel spin-axis matrix, and locked inertia (`main_v2.tex:319`)**:
   $J = \mathrm{diag}(J_1, J_2, J_3)$, $W = [\bar{g}_1, \dots, \bar{g}_p] \in
   \mathbb{R}^{3 \times p}$, and $\bar{J} = J + J_w W W^\top$, together with proofs that $\bar{J}$
   is symmetric, strictly positive definite (`Matrix.PosDef`), and invertible whenever
   $J_1, J_2, J_3 > 0$ and $J_w \ge 0$.
3. **Continuous-time attitude kinematics and dynamics (Eqs. (12a)–(12c), ,
   `main_v2.tex:320-336`)**: 3-2-1 Euler angle kinematic matrix, skew-symmetric cross-product
   matrix $S[\bar{\omega}]$, continuous-time vector field $\dot{x} = f(x, u)$, and forward-Euler
   discrete-time dynamics $x_{k+1} = f_d(x_k, u_k) = x_k + \Delta t \, f(x_k, u_k)$.
4. **Full actuation ($p = 3$) vs. underactuation ($p = 2$) (`main_v2.tex:339`, `411`, `445`,
   `487`)**: Surjectivity of the reaction-wheel torque map $u \mapsto -J_w W u$ onto $\mathbb{R}^3$
   when $p = 3$, $J_w \ne 0$, and $\det W \ne 0$, and non-surjectivity onto $\mathbb{R}^3$ for any
   two-wheel configuration ($p = 2$).
5. **Table 1 and Section 4.2 configurations (`main_v2.tex:337-531`)**:
   Physical parameters, compact convex $\ell_1$-norm control sets $U$, box state constraints on the
   constrained coordinates $(\phi, \theta, \psi, \bar{\nu})$ (leaving body angular velocity
   $\bar{\omega}$ unconstrained) in the canonical Section 2 inequality form $H_k(x) \le h_k$, and
   initial-state constraint verification $x_0 \in X(0)$ for all four case-study scenarios
   ($p = 3$ Cases 1–2 and $p = 2$ Cases 1–2).

## Main declarations

- `Papers.arxiv_2112_11611.eulerAngles`, `Papers.arxiv_2112_11611.angularVelocity`,
  `Papers.arxiv_2112_11611.wheelSpinRates`, `Papers.arxiv_2112_11611.mkSpacecraftState`.
- `Papers.arxiv_2112_11611.busInertiaMatrix`, `Papers.arxiv_2112_11611.lockedInertiaMatrix`,
  `Papers.arxiv_2112_11611.isSymm_lockedInertiaMatrix`,
  `Papers.arxiv_2112_11611.posDef_lockedInertiaMatrix`,
  `Papers.arxiv_2112_11611.isUnit_lockedInertiaMatrix`.
- `Papers.arxiv_2112_11611.eulerKinematicMatrix`, `Papers.arxiv_2112_11611.skewCrossMatrix`,
  `Papers.arxiv_2112_11611.spacecraftContDynamics`,
  `Papers.arxiv_2112_11611.spacecraftDiscDynamics`.
- `Papers.arxiv_2112_11611.rwTorqueMap`,
  `Papers.arxiv_2112_11611.surjective_rwTorqueMap_of_isUnit_det`,
  `Papers.arxiv_2112_11611.not_surjective_rwTorqueMap_two`.
- `Papers.arxiv_2112_11611.l1ControlSet`, `Papers.arxiv_2112_11611.convex_l1ControlSet`,
  `Papers.arxiv_2112_11611.isCompact_l1ControlSet`,
  `Papers.arxiv_2112_11611.table1BusInertia`, `Papers.arxiv_2112_11611.table1WheelInertia`,
  `Papers.arxiv_2112_11611.rw3InitialStateCase1_mem_stateConstraintSet`,
  `Papers.arxiv_2112_11611.rw3InitialStateCase2_mem_stateConstraintSet`,
  `Papers.arxiv_2112_11611.rw2InitialStateCase1_mem_stateConstraintSet`,
  `Papers.arxiv_2112_11611.rw2InitialStateCase2_mem_stateConstraintSet`.
-/

public section

open Matrix Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2112_11611

variable {p : ℕ}

/-! ### 1. Spacecraft State and Control Vectors (Eq. (11)) -/

/-- Extracts the 3-2-1 Euler angle vector $[\phi, \theta, \psi]^\top \in \mathbb{R}^3$ from the
spacecraft state $x \in \mathbb{R}^{6+p}$ (Eq. (11), `main_v2.tex:311-317`). -/
def eulerAngles (x : EuclideanSpace ℝ (Fin (6 + p))) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ x ⟨(i : ℕ), by omega⟩

theorem eulerAngles_def (x : EuclideanSpace ℝ (Fin (6 + p))) :
    eulerAngles x = WithLp.toLp 2 fun i : Fin 3 ↦ x ⟨(i : ℕ), by omega⟩ := by rfl

@[simp, grind =]
theorem eulerAngles_apply (x : EuclideanSpace ℝ (Fin (6 + p))) (i : Fin 3) :
    eulerAngles x i = x ⟨(i : ℕ), by omega⟩ := by rfl

/-- Extracts the body-frame angular velocity vector
$\bar{\omega} = [\omega_1, \omega_2, \omega_3]^\top \in \mathbb{R}^3$ from the spacecraft state
$x \in \mathbb{R}^{6+p}$ (Eq. (11), `main_v2.tex:311-317`). -/
def angularVelocity (x : EuclideanSpace ℝ (Fin (6 + p))) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ x ⟨3 + (i : ℕ), by omega⟩

theorem angularVelocity_def (x : EuclideanSpace ℝ (Fin (6 + p))) :
    angularVelocity x = WithLp.toLp 2 fun i : Fin 3 ↦ x ⟨3 + (i : ℕ), by omega⟩ := by rfl

@[simp, grind =]
theorem angularVelocity_apply (x : EuclideanSpace ℝ (Fin (6 + p))) (i : Fin 3) :
    angularVelocity x i = x ⟨3 + (i : ℕ), by omega⟩ := by rfl

/-- Extracts the reaction-wheel spin-rate vector
$\bar{\nu} = [\nu_1, \dots, \nu_p]^\top \in \mathbb{R}^p$ from the spacecraft state
$x \in \mathbb{R}^{6+p}$ (Eq. (11), `main_v2.tex:311-317`). -/
def wheelSpinRates (x : EuclideanSpace ℝ (Fin (6 + p))) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i : Fin p ↦ x ⟨6 + (i : ℕ), by omega⟩

theorem wheelSpinRates_def (x : EuclideanSpace ℝ (Fin (6 + p))) :
    wheelSpinRates x = WithLp.toLp 2 fun i : Fin p ↦ x ⟨6 + (i : ℕ), by omega⟩ := by rfl

@[simp, grind =]
theorem wheelSpinRates_apply (x : EuclideanSpace ℝ (Fin (6 + p))) (i : Fin p) :
    wheelSpinRates x i = x ⟨6 + (i : ℕ), by omega⟩ := by rfl

/-- Assembles a spacecraft state vector
$x = [\phi, \theta, \psi, \omega_1, \omega_2, \omega_3, \nu_1, \dots, \nu_p]^\top \in
\mathbb{R}^{6+p}$ from Euler angles, body angular velocity, and reaction-wheel spin rates
(Eq. (11), `main_v2.tex:311-316`). -/
def mkSpacecraftState (angles ω : EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin (6 + p)) :=
  WithLp.toLp 2 fun idx : Fin (6 + p) ↦
    if h1 : (idx : ℕ) < 3 then
      angles ⟨(idx : ℕ), h1⟩
    else if h2 : (idx : ℕ) < 6 then
      ω ⟨(idx : ℕ) - 3, by omega⟩
    else
      ν ⟨(idx : ℕ) - 6, by omega⟩

theorem mkSpacecraftState_def (angles ω : EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin p)) :
    mkSpacecraftState angles ω ν =
      WithLp.toLp 2 fun idx : Fin (6 + p) ↦
        if h1 : (idx : ℕ) < 3 then
          angles ⟨(idx : ℕ), h1⟩
        else if h2 : (idx : ℕ) < 6 then
          ω ⟨(idx : ℕ) - 3, by omega⟩
        else
          ν ⟨(idx : ℕ) - 6, by omega⟩ := by rfl

@[simp, grind =]
theorem eulerAngles_mkSpacecraftState (angles ω : EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin p)) :
    eulerAngles (mkSpacecraftState angles ω ν) = angles := by
  ext i
  simp [eulerAngles, mkSpacecraftState]

@[simp, grind =]
theorem angularVelocity_mkSpacecraftState (angles ω : EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin p)) :
    angularVelocity (mkSpacecraftState angles ω ν) = ω := by
  ext i
  have hlt : 3 + (i : ℕ) < 6 := by omega
  simp [angularVelocity, mkSpacecraftState, hlt]

@[simp, grind =]
theorem wheelSpinRates_mkSpacecraftState (angles ω : EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin p)) :
    wheelSpinRates (mkSpacecraftState angles ω ν) = ν := by
  ext i
  have hnot1 : ¬ (6 + (i : ℕ) < 3) := by omega
  simp [wheelSpinRates, mkSpacecraftState, hnot1]

/-! ### 2. Bus Inertia, Locked Inertia $\bar{J} = J + J_w W W^\top$, and Positive Definiteness -/

/-- Diagonal inertia matrix $J = \mathrm{diag}(J_1, J_2, J_3)$ of the cuboid spacecraft bus in
the body-fixed frame $\mathcal{B}$ (`main_v2.tex:319`). -/
def busInertiaMatrix (J_bus : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal J_bus

theorem busInertiaMatrix_def (J_bus : Fin 3 → ℝ) :
    busInertiaMatrix J_bus = Matrix.diagonal J_bus := by rfl

@[simp, grind =]
theorem busInertiaMatrix_apply (J_bus : Fin 3 → ℝ) (i j : Fin 3) :
    busInertiaMatrix J_bus i j = Matrix.diagonal J_bus i j := by rfl

theorem isSymm_busInertiaMatrix (J_bus : Fin 3 → ℝ) :
    (busInertiaMatrix J_bus).IsSymm :=
  Matrix.isSymm_diagonal J_bus

/-- Locked inertia matrix $\bar{J} = J + J_w W W^\top \in \mathbb{R}^{3 \times 3}$ of the spacecraft
bus and $p$ reaction wheels (`main_v2.tex:319`). -/
def lockedInertiaMatrix (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  busInertiaMatrix J_bus + J_w • (W * W.transpose)

theorem lockedInertiaMatrix_def (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ) :
    lockedInertiaMatrix J_bus J_w W = busInertiaMatrix J_bus + J_w • (W * W.transpose) := by rfl

/-- The locked inertia matrix $\bar{J} = J + J_w W W^\top$ is symmetric (`main_v2.tex:319`). -/
theorem isSymm_lockedInertiaMatrix (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ) :
    (lockedInertiaMatrix J_bus J_w W).IsSymm := by
  rw [lockedInertiaMatrix_def]
  refine (isSymm_busInertiaMatrix J_bus).add ?_
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem dotProduct_busInertiaMatrix_mulVec (J_bus : Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((busInertiaMatrix J_bus).mulVec v) = ∑ i : Fin 3, J_bus i * v i ^ 2 := by
  simp only [busInertiaMatrix_def, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem dotProduct_mul_transpose_mulVec (W : Matrix (Fin 3) (Fin p) ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((W * W.transpose).mulVec v) =
      ∑ j : Fin p, (W.transpose.mulVec v j) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form expansion
$v^\top \bar{J} v = \sum_{i=1}^3 J_i v_i^2 + J_w \sum_{j=1}^p (W^\top v)_j^2$. -/
theorem dotProduct_lockedInertiaMatrix_mulVec (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((lockedInertiaMatrix J_bus J_w W).mulVec v) =
      (∑ i : Fin 3, J_bus i * v i ^ 2) + J_w * ∑ j : Fin p, (W.transpose.mulVec v j) ^ 2 := by
  rw [lockedInertiaMatrix_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_busInertiaMatrix_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mul_transpose_mulVec]

/-- When the principal moments of inertia $J_1, J_2, J_3$ are strictly positive and $J_w \ge 0$,
the locked inertia quadratic form $v^\top \bar{J} v$ is strictly positive for all $v \ne 0$. -/
theorem lockedInertia_quadForm_pos {J_bus : Fin 3 → ℝ} (hJ : ∀ i, 0 < J_bus i)
    {J_w : ℝ} (hJw : 0 ≤ J_w) (W : Matrix (Fin 3) (Fin p) ℝ)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v ((lockedInertiaMatrix J_bus J_w W).mulVec v) := by
  rw [dotProduct_lockedInertiaMatrix_mulVec]
  have hex : ∃ i : Fin 3, v i ≠ 0 := Function.ne_iff.1 hv
  rcases hex with ⟨i₀, hi₀⟩
  have hbus_pos : 0 < ∑ i : Fin 3, J_bus i * v i ^ 2 := by
    have hle : J_bus i₀ * v i₀ ^ 2 ≤ ∑ i : Fin 3, J_bus i * v i ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 3 ↦ J_bus i * v i ^ 2)
        (fun i _ ↦ mul_nonneg (le_of_lt (hJ i)) (sq_nonneg (v i))) (Finset.mem_univ i₀)
    have hi₀_pos : 0 < J_bus i₀ * v i₀ ^ 2 := mul_pos (hJ i₀) (sq_pos_of_ne_zero hi₀)
    exact lt_of_lt_of_le hi₀_pos hle
  have hrw_nonneg : 0 ≤ J_w * ∑ j : Fin p, (W.transpose.mulVec v j) ^ 2 :=
    mul_nonneg hJw (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

/-- The locked inertia matrix $\bar{J} = J + J_w W W^\top$ is positive definite (`Matrix.PosDef`)
whenever $J_1, J_2, J_3 > 0$ and $J_w \ge 0$ (`main_v2.tex:319, 331`). -/
theorem posDef_lockedInertiaMatrix {J_bus : Fin 3 → ℝ} (hJ : ∀ i, 0 < J_bus i)
    {J_w : ℝ} (hJw : 0 ≤ J_w) (W : Matrix (Fin 3) (Fin p) ℝ) :
    (lockedInertiaMatrix J_bus J_w W).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_lockedInertiaMatrix J_bus J_w W
  · simpa only [star_trivial] using lockedInertia_quadForm_pos hJ hJw W hv

/-- The determinant of the locked inertia matrix $\bar{J}$ is strictly positive whenever
$J_1, J_2, J_3 > 0$ and $J_w \ge 0$. -/
theorem det_lockedInertiaMatrix_pos {J_bus : Fin 3 → ℝ} (hJ : ∀ i, 0 < J_bus i)
    {J_w : ℝ} (hJw : 0 ≤ J_w) (W : Matrix (Fin 3) (Fin p) ℝ) :
    0 < (lockedInertiaMatrix J_bus J_w W).det :=
  (posDef_lockedInertiaMatrix hJ hJw W).det_pos

/-- The locked inertia matrix $\bar{J} = J + J_w W W^\top$ is invertible (`IsUnit`), justifying
$\bar{J}^{-1}$ in Eq. (12b) (`main_v2.tex:331`). -/
theorem isUnit_lockedInertiaMatrix {J_bus : Fin 3 → ℝ} (hJ : ∀ i, 0 < J_bus i)
    {J_w : ℝ} (hJw : 0 ≤ J_w) (W : Matrix (Fin 3) (Fin p) ℝ) :
    IsUnit (lockedInertiaMatrix J_bus J_w W) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.2 (ne_of_gt (det_lockedInertiaMatrix_pos hJ hJw W))

/-! ### 3. Continuous-Time and Discrete-Time Spacecraft Attitude Dynamics (Eqs. (12a)–(12c)) -/

/-- 3-2-1 Euler angle kinematic matrix $E(\phi, \theta) \in \mathbb{R}^{3 \times 3}$ from Eq. (12a)
(`main_v2.tex:322-330`):
$$E(\phi, \theta) = \frac{1}{\cos\theta}
\begin{bmatrix}
  \cos\theta & \sin\phi\sin\theta & \cos\phi\sin\theta \\
  0 & \cos\phi\cos\theta & -\sin\phi\cos\theta \\
  0 & \sin\phi & \cos\phi
\end{bmatrix}.$$ -/
noncomputable def eulerKinematicMatrix (angles : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let φ := angles 0
  let θ := angles 1
  (1 / Real.cos θ) •
    !![Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ * Real.sin θ;
       0, Real.cos φ * Real.cos θ, -Real.sin φ * Real.cos θ;
       0, Real.sin φ, Real.cos φ]

theorem eulerKinematicMatrix_def (angles : EuclideanSpace ℝ (Fin 3)) :
    eulerKinematicMatrix angles =
      (1 / Real.cos (angles 1)) •
        !![Real.cos (angles 1), Real.sin (angles 0) * Real.sin (angles 1),
             Real.cos (angles 0) * Real.sin (angles 1);
           0, Real.cos (angles 0) * Real.cos (angles 1),
             -Real.sin (angles 0) * Real.cos (angles 1);
           0, Real.sin (angles 0), Real.cos (angles 0)] := by rfl

/-- Skew-symmetric cross-product matrix $S[\bar{\omega}] \in \mathbb{R}^{3 \times 3}$ representing
$\bar{\omega} \times (\cdot)$ in Eq. (12b) (`main_v2.tex:331`), defined via
the canonical `TauCeti.crossProductMatrix`. -/
def skewCrossMatrix (ω : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ (ω : Fin 3 → ℝ)

theorem skewCrossMatrix_def (ω : EuclideanSpace ℝ (Fin 3)) :
    skewCrossMatrix ω =
      !![0, -ω 2, ω 1;
         ω 2, 0, -ω 0;
         -ω 1, ω 0, 0] :=
  TauCeti.crossProductMatrix_apply (ω : Fin 3 → ℝ)

/-- $S[\bar{\omega}]$ is skew-symmetric: $S[\bar{\omega}]^\top = -S[\bar{\omega}]$. -/
theorem transpose_skewCrossMatrix (ω : EuclideanSpace ℝ (Fin 3)) :
    (skewCrossMatrix ω).transpose = -skewCrossMatrix ω :=
  TauCeti.transpose_crossProductMatrix (ω : Fin 3 → ℝ)

/-- Orthogonality of the cross product: $\bar{\omega}^\top S[\bar{\omega}] v = 0$ for all
$v \in \mathbb{R}^3$. -/
theorem dotProduct_skewCrossMatrix_mulVec_self (ω : EuclideanSpace ℝ (Fin 3))
    (v : Fin 3 → ℝ) :
    dotProduct (ω : Fin 3 → ℝ) ((skewCrossMatrix ω).mulVec v) = 0 := by
  rw [skewCrossMatrix_def]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- Euler angle time derivative $[\dot{\phi}, \dot{\theta}, \dot{\psi}]^\top$ from Eq. (12a)
(`main_v2.tex:322-330`). -/
noncomputable def eulerAnglesDeriv (angles ω : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((eulerKinematicMatrix angles).mulVec ω)

theorem eulerAnglesDeriv_def (angles ω : EuclideanSpace ℝ (Fin 3)) :
    eulerAnglesDeriv angles ω = WithLp.toLp 2 ((eulerKinematicMatrix angles).mulVec ω) := by rfl

/-- Angular velocity time derivative
$\dot{\bar{\omega}} = \bar{J}^{-1}(\bar{\tau}_{srp} - S[\bar{\omega}](\bar{J}\bar{\omega} +
J_w W \bar{\nu}) - J_w W u)$ from Eq. (12b) (`main_v2.tex:331`). -/
noncomputable def angularVelocityDeriv (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (angles ω : EuclideanSpace ℝ (Fin 3))
    (ν u : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin 3) :=
  let Jbar := lockedInertiaMatrix J_bus J_w W
  let h_tot : Fin 3 → ℝ := Jbar.mulVec ω + J_w • W.mulVec ν
  let rhs : Fin 3 → ℝ :=
    (τ_srp angles : Fin 3 → ℝ) - (skewCrossMatrix ω).mulVec h_tot - J_w • W.mulVec u
  WithLp.toLp 2 (Jbar⁻¹.mulVec rhs)

theorem angularVelocityDeriv_def (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (angles ω : EuclideanSpace ℝ (Fin 3))
    (ν u : EuclideanSpace ℝ (Fin p)) :
    angularVelocityDeriv J_bus J_w W τ_srp angles ω ν u =
      WithLp.toLp 2 ((lockedInertiaMatrix J_bus J_w W)⁻¹.mulVec
        ((τ_srp angles : Fin 3 → ℝ) -
          (skewCrossMatrix ω).mulVec
            ((lockedInertiaMatrix J_bus J_w W).mulVec ω + J_w • W.mulVec ν) -
          J_w • W.mulVec u)) := by rfl

/-- Continuous-time nonlinear spacecraft attitude dynamics $\dot{x} = f(x, u)$ combining
Eqs. (12a)–(12c) (`main_v2.tex:320-335`). -/
noncomputable def spacecraftContDynamics (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin (6 + p)))
    (u : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin (6 + p)) :=
  mkSpacecraftState
    (eulerAnglesDeriv (eulerAngles x) (angularVelocity x))
    (angularVelocityDeriv J_bus J_w W τ_srp (eulerAngles x) (angularVelocity x)
      (wheelSpinRates x) u)
    u

theorem spacecraftContDynamics_def (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin (6 + p)))
    (u : EuclideanSpace ℝ (Fin p)) :
    spacecraftContDynamics J_bus J_w W τ_srp x u =
      mkSpacecraftState
        (eulerAnglesDeriv (eulerAngles x) (angularVelocity x))
        (angularVelocityDeriv J_bus J_w W τ_srp (eulerAngles x) (angularVelocity x)
          (wheelSpinRates x) u)
        u := by rfl

@[simp, grind =]
theorem eulerAngles_spacecraftContDynamics (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin (6 + p)))
    (u : EuclideanSpace ℝ (Fin p)) :
    eulerAngles (spacecraftContDynamics J_bus J_w W τ_srp x u) =
      eulerAnglesDeriv (eulerAngles x) (angularVelocity x) :=
  eulerAngles_mkSpacecraftState _ _ _

@[simp, grind =]
theorem angularVelocity_spacecraftContDynamics (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin (6 + p)))
    (u : EuclideanSpace ℝ (Fin p)) :
    angularVelocity (spacecraftContDynamics J_bus J_w W τ_srp x u) =
      angularVelocityDeriv J_bus J_w W τ_srp (eulerAngles x) (angularVelocity x)
        (wheelSpinRates x) u :=
  angularVelocity_mkSpacecraftState _ _ _

@[simp, grind =]
theorem wheelSpinRates_spacecraftContDynamics (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin (6 + p)))
    (u : EuclideanSpace ℝ (Fin p)) :
    wheelSpinRates (spacecraftContDynamics J_bus J_w W τ_srp x u) = u :=
  wheelSpinRates_mkSpacecraftState _ _ _

/-- Forward-Euler discrete-time spacecraft attitude dynamics
$x_{k+1} = f_d(x_k, u_k) = x_k + \Delta t \, f(x_k, u_k)$ with sampling period $\Delta t$
(`main_v2.tex:335-336`). -/
noncomputable def spacecraftDiscDynamics (Δt : ℝ) (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin (6 + p)))
    (u : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin (6 + p)) :=
  x + Δt • spacecraftContDynamics J_bus J_w W τ_srp x u

theorem spacecraftDiscDynamics_def (Δt : ℝ) (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    spacecraftDiscDynamics Δt J_bus J_w W τ_srp =
      fun x u ↦ x + Δt • spacecraftContDynamics J_bus J_w W τ_srp x u := by rfl

@[simp, grind =]
theorem spacecraftDiscDynamics_apply (Δt : ℝ) (J_bus : Fin 3 → ℝ) (J_w : ℝ)
    (W : Matrix (Fin 3) (Fin p) ℝ)
    (τ_srp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin (6 + p)))
    (u : EuclideanSpace ℝ (Fin p)) :
    spacecraftDiscDynamics Δt J_bus J_w W τ_srp x u =
      x + Δt • spacecraftContDynamics J_bus J_w W τ_srp x u := by rfl

/-! ### 4. Full Actuation ($p = 3$) vs. Underactuation ($p = 2$) -/

/-- Reaction-wheel internal torque map $u \mapsto -J_w W u$ in the body-fixed frame $\mathcal{B}$
from Eq. (12b) (`main_v2.tex:331, 339`). -/
def rwTorqueMap (J_w : ℝ) (W : Matrix (Fin 3) (Fin p) ℝ) (u : Fin p → ℝ) : Fin 3 → ℝ :=
  -(J_w • W.mulVec u)

theorem rwTorqueMap_def (J_w : ℝ) (W : Matrix (Fin 3) (Fin p) ℝ) (u : Fin p → ℝ) :
    rwTorqueMap J_w W u = -(J_w • W.mulVec u) := by rfl

@[simp, grind =]
theorem rwTorqueMap_apply (J_w : ℝ) (W : Matrix (Fin 3) (Fin p) ℝ) (u : Fin p → ℝ) (i : Fin 3) :
    rwTorqueMap J_w W u i = -(J_w * W.mulVec u i) := by
  simp [rwTorqueMap]

/-- **Full actuation with three linearly independent reaction wheels ($p = 3$,
`main_v2.tex:339, 411`)**: When $p = 3$, $J_w \ne 0$, and the spinning-axis matrix
$W \in \mathbb{R}^{3 \times 3}$ has non-vanishing determinant (`IsUnit W.det`), the reaction wheels
can generate torque in any arbitrary direction $\tau \in \mathbb{R}^3$ in the body-fixed frame. -/
theorem surjective_rwTorqueMap_of_isUnit_det {J_w : ℝ} (hJw : J_w ≠ 0)
    {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsUnit W.det) :
    Function.Surjective (rwTorqueMap J_w W) := by
  intro τ
  refine ⟨-(J_w⁻¹ • W⁻¹.mulVec τ), ?_⟩
  rw [rwTorqueMap_def, Matrix.mulVec_neg, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW, Matrix.one_mulVec,
    smul_neg, smul_smul, mul_inv_cancel₀ hJw, one_smul, neg_neg]

/-- **Underactuation with two reaction wheels ($p = 2$, `main_v2.tex:339, 445, 487`)**: For any
$J_w \in \mathbb{R}$ and any spin-axis matrix $W \in \mathbb{R}^{3 \times 2}$, the reaction-wheel
torque map `rwTorqueMap J_w W : (Fin 2 → ℝ) → (Fin 3 → ℝ)` is not surjective onto
$\mathbb{R}^3$ (its image is at most a 2-dimensional plane in the 3-dimensional body-fixed
frame). -/
theorem not_surjective_rwTorqueMap_two (J_w : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) :
    ¬ Function.Surjective (rwTorqueMap J_w W) := by
  intro hsurj
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := -(J_w • Matrix.mulVecLin W)
  have hL_eq : (L : (Fin 2 → ℝ) → (Fin 3 → ℝ)) = rwTorqueMap J_w W := by
    ext u i
    simp [L, rwTorqueMap]
  have hL_surj : Function.Surjective L := hL_eq.symm ▸ hsurj
  have hle := LinearMap.finrank_range_le L
  rw [LinearMap.range_eq_top.2 hL_surj, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-! ### 5. Admissible $\ell_1$-Norm Control Sets and Box State Constraints -/

/-- The $\ell_1$-norm admissible control input set
$U(u_{\max}) = \{u \in \mathbb{R}^p : \|u\|_1 = \sum_{i=1}^p |u_i| \le u_{\max}\}$
(`main_v2.tex:380, 455, 499`). -/
def l1ControlSet (p : ℕ) (u_max : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {u | ∑ i : Fin p, |u i| ≤ u_max}

theorem l1ControlSet_def (p : ℕ) (u_max : ℝ) :
    l1ControlSet p u_max = {u | ∑ i : Fin p, |u i| ≤ u_max} := by rfl

@[simp, grind =]
theorem mem_l1ControlSet_iff {u_max : ℝ} {u : EuclideanSpace ℝ (Fin p)} :
    u ∈ l1ControlSet p u_max ↔ ∑ i : Fin p, |u i| ≤ u_max := by rfl

theorem nonempty_l1ControlSet {u_max : ℝ} (hu : 0 ≤ u_max) :
    (l1ControlSet p u_max).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_l1ControlSet_iff]
  simpa using hu

/-- `l1ControlSet p u_max` is convex (`main_v2.tex:142, 380`). -/
theorem convex_l1ControlSet (p : ℕ) (u_max : ℝ) :
    Convex ℝ (l1ControlSet p u_max) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_l1ControlSet_iff] at hu₁ hu₂ ⊢
  calc
    ∑ i : Fin p, |(a • u₁ + b • u₂) i|
      ≤ ∑ i : Fin p, (a * |u₁ i| + b * |u₂ i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          |a * u₁ i + b * u₂ i|
            ≤ |a * u₁ i| + |b * u₂ i| := abs_add_le _ _
          _ = a * |u₁ i| + b * |u₂ i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ i : Fin p, |u₁ i|) + b * (∑ i : Fin p, |u₂ i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * u_max + b * u_max :=
        add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
    _ = (a + b) * u_max := by ring
    _ = u_max := by rw [hab, one_mul]

/-- `l1ControlSet p u_max` is compact in `EuclideanSpace ℝ (Fin p)` (`main_v2.tex:142, 380`). -/
theorem isCompact_l1ControlSet (p : ℕ) (u_max : ℝ) :
    IsCompact (l1ControlSet p u_max) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin p, |u i|) := by
      have : Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦
          ∑ i : Fin p, |(EuclideanSpace.proj i) u|) := by fun_prop
      exact this
    exact isClosed_le hcont continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max u_max 0, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_l1ControlSet_iff] at hu
    have hsum_nonneg : 0 ≤ ∑ i : Fin p, |u i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i)
    have hnorm_le : ‖u‖ ≤ ∑ i : Fin p, |u i| := by
      rw [EuclideanSpace.norm_eq]
      have hsq_le : (∑ i : Fin p, ‖u i‖ ^ 2) ≤ (∑ i : Fin p, |u i|) ^ 2 := by
        have h1 : (∑ i : Fin p, ‖u i‖ ^ 2) = ∑ i : Fin p, |u i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
        rw [h1]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (u i)
      exact (Real.sqrt_le_left hsum_nonneg).2 hsq_le
    exact hnorm_le.trans (hu.trans (le_max_left _ _))

/-- Extracts the $3 + p$ constrained state coordinates
$[\phi, \theta, \psi, \nu_1, \dots, \nu_p]^\top \in \mathbb{R}^{3+p}$ from the spacecraft state
$x \in \mathbb{R}^{6+p}$, omitting the unconstrained body angular velocity $\bar{\omega}$
(`main_v2.tex:378-382, 452-456, 496-500`). -/
def constrainedSpacecraftCoords (x : EuclideanSpace ℝ (Fin (6 + p))) :
    EuclideanSpace ℝ (Fin (3 + p)) :=
  WithLp.toLp 2 fun i : Fin (3 + p) ↦
    if (i : ℕ) < 3 then x ⟨(i : ℕ), by omega⟩ else x ⟨3 + (i : ℕ), by omega⟩

theorem constrainedSpacecraftCoords_def (x : EuclideanSpace ℝ (Fin (6 + p))) :
    constrainedSpacecraftCoords x =
      WithLp.toLp 2 fun i : Fin (3 + p) ↦
        if (i : ℕ) < 3 then x ⟨(i : ℕ), by omega⟩
        else x ⟨3 + (i : ℕ), by omega⟩ := by rfl

@[simp, grind =]
theorem constrainedSpacecraftCoords_apply (x : EuclideanSpace ℝ (Fin (6 + p))) (i : Fin (3 + p)) :
    constrainedSpacecraftCoords x i =
      if (i : ℕ) < 3 then x ⟨(i : ℕ), by omega⟩ else x ⟨3 + (i : ℕ), by omega⟩ := by rfl

/-- Two-sided box constraint function
$H_{\mathrm{box}}(x) \in \mathbb{R}^{2(3+p)}$ encoding upper bounds $y_i \le y_{\max, i}$ and
lower bounds $-y_i \le -y_{\min, i}$ on the $3 + p$ constrained coordinates
$y = [\phi, \theta, \psi, \nu_1, \dots, \nu_p]^\top$ (leaving body angular velocity $\bar{\omega}$
unconstrained), matching the Section 2 vector inequality form $H_k(x) \le h_k$
(`main_v2.tex:123-126, 378-382, 452-456, 496-500`). Note that `main_v2.tex:380, 455, 499` writes
$20 \le \|\bar{\nu}\|_1 \le 80$ (resp. $100$), while the accompanying compiled prose and initial
conditions (`main_v2.tex:382, 386, 415, 440, 462`) clarify that each reaction-wheel spin rate is
bounded componentwise by $\nu_i \in [20, 80]$ (resp. $[20, 100]$). -/
def spacecraftBoxConstraintH (x : EuclideanSpace ℝ (Fin (6 + p))) :
    EuclideanSpace ℝ (Fin (2 * (3 + p))) :=
  let y := constrainedSpacecraftCoords x
  WithLp.toLp 2 fun j : Fin (2 * (3 + p)) ↦
    if hlt : (j : ℕ) < 3 + p then y ⟨(j : ℕ), hlt⟩ else -y ⟨(j : ℕ) - (3 + p), by omega⟩

theorem spacecraftBoxConstraintH_def (x : EuclideanSpace ℝ (Fin (6 + p))) :
    spacecraftBoxConstraintH x =
      WithLp.toLp 2 fun j : Fin (2 * (3 + p)) ↦
        if hlt : (j : ℕ) < 3 + p then constrainedSpacecraftCoords x ⟨(j : ℕ), hlt⟩
        else -constrainedSpacecraftCoords x ⟨(j : ℕ) - (3 + p), by omega⟩ := by rfl

/-- Threshold vector $h_{\mathrm{box}}(y_{\min}, y_{\max}) \in \mathbb{R}^{2(3+p)}$ paired with
`spacecraftBoxConstraintH` (`main_v2.tex:123-126, 378-382`). -/
def spacecraftBoxConstrainth (y_min y_max : EuclideanSpace ℝ (Fin (3 + p))) :
    EuclideanSpace ℝ (Fin (2 * (3 + p))) :=
  WithLp.toLp 2 fun j : Fin (2 * (3 + p)) ↦
    if hlt : (j : ℕ) < 3 + p then y_max ⟨(j : ℕ), hlt⟩
    else -y_min ⟨(j : ℕ) - (3 + p), by omega⟩

theorem spacecraftBoxConstrainth_def (y_min y_max : EuclideanSpace ℝ (Fin (3 + p))) :
    spacecraftBoxConstrainth y_min y_max =
      WithLp.toLp 2 fun j : Fin (2 * (3 + p)) ↦
        if hlt : (j : ℕ) < 3 + p then y_max ⟨(j : ℕ), hlt⟩
        else -y_min ⟨(j : ℕ) - (3 + p), by omega⟩ := by rfl

/-- Equivalence between membership in `stateConstraintSet` for `(spacecraftBoxConstraintH,
spacecraftBoxConstrainth)` and componentwise box satisfaction on the $3 + p$ constrained
coordinates (Euler angles and wheel spin rates), with body angular velocity $\bar{\omega}$
completely unconstrained. -/
theorem mem_stateConstraintSet_spacecraftBox_iff
    (y_min y_max : EuclideanSpace ℝ (Fin (3 + p))) (x : EuclideanSpace ℝ (Fin (6 + p))) (k : ℕ) :
    x ∈ stateConstraintSet (n_h := fun _ ↦ 2 * (3 + p))
      (fun _ ↦ spacecraftBoxConstraintH) (fun _ ↦ spacecraftBoxConstrainth y_min y_max) k ↔
      ∀ i : Fin (3 + p),
        y_min i ≤ constrainedSpacecraftCoords x i ∧
          constrainedSpacecraftCoords x i ≤ y_max i := by
  rw [mem_stateConstraintSet_iff]
  constructor
  · intro h i
    have hup := h ⟨(i : ℕ), by omega⟩
    have hlow := h ⟨(3 + p) + (i : ℕ), by omega⟩
    have hi_lt : (i : ℕ) < 3 + p := i.2
    have hi_nlt : ¬ ((3 + p) + (i : ℕ) < 3 + p) := by omega
    simp only [spacecraftBoxConstraintH, spacecraftBoxConstrainth, hi_lt, ↓reduceDIte] at hup
    simp only [spacecraftBoxConstraintH, spacecraftBoxConstrainth, hi_nlt, ↓reduceDIte,
      Nat.add_sub_cancel_left, neg_le_neg_iff] at hlow
    exact ⟨hlow, hup⟩
  · intro h j
    by_cases hlt : (j : ℕ) < 3 + p
    · simp only [spacecraftBoxConstraintH, spacecraftBoxConstrainth, hlt, ↓reduceDIte]
      exact (h ⟨(j : ℕ), hlt⟩).2
    · simp only [spacecraftBoxConstraintH, spacecraftBoxConstrainth, hlt, ↓reduceDIte,
        neg_le_neg_iff]
      exact (h ⟨(j : ℕ) - (3 + p), by omega⟩).1

/-! ### 6. Table 1 Physical Parameters and Section 4.2 Case-Study Verifications -/

/-- Principal moments of inertia $[J_1, J_2, J_3] = [430, 1210, 1300]\ [\mathrm{kg/m^2}]$ of the
cuboid spacecraft bus from Table 1 (`main_v2.tex:348`). -/
def table1BusInertia : Fin 3 → ℝ := ![430, 1210, 1300]

theorem table1BusInertia_def : table1BusInertia = ![430, 1210, 1300] := by rfl

theorem table1BusInertia_pos (i : Fin 3) : 0 < table1BusInertia i := by
  fin_cases i <;> simp [table1BusInertia]

/-- Moment of inertia $J_w = 0.043\ [\mathrm{kg/m^2}]$ of each reaction wheel about its spin axis
from Table 1 (`main_v2.tex:350`). -/
noncomputable def table1WheelInertia : ℝ := 43 / 1000

theorem table1WheelInertia_def : table1WheelInertia = 43 / 1000 := by rfl

theorem table1WheelInertia_pos : 0 < table1WheelInertia := by
  rw [table1WheelInertia_def]
  norm_num

/-- For the Table 1 physical parameters and any reaction-wheel spin-axis matrix
$W \in \mathbb{R}^{3 \times p}$, the locked inertia matrix $\bar{J} = J + J_w W W^\top$ is
positive definite and invertible (`main_v2.tex:319, 348-350`). -/
theorem posDef_table1LockedInertia (W : Matrix (Fin 3) (Fin p) ℝ) :
    (lockedInertiaMatrix table1BusInertia table1WheelInertia W).PosDef :=
  posDef_lockedInertiaMatrix table1BusInertia_pos (le_of_lt table1WheelInertia_pos) W

theorem isUnit_table1LockedInertia (W : Matrix (Fin 3) (Fin p) ℝ) :
    IsUnit (lockedInertiaMatrix table1BusInertia table1WheelInertia W) :=
  isUnit_lockedInertiaMatrix table1BusInertia_pos (le_of_lt table1WheelInertia_pos) W

/-- Reaction-wheel spin-axis matrix $W = I_3$ for the three-reaction-wheel configuration ($p = 3$,
Section 4.2.1, `main_v2.tex:371-375`). -/
def rw3SpinAxisMatrix : Matrix (Fin 3) (Fin 3) ℝ := 1

theorem rw3SpinAxisMatrix_def : rw3SpinAxisMatrix = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- In the three-reaction-wheel configuration ($p = 3$, Section 4.2.1), the reaction wheels generate
torque in any arbitrary direction in the body-fixed frame (`main_v2.tex:339, 371-375, 411`). -/
theorem surjective_rw3TorqueMap :
    Function.Surjective (rwTorqueMap table1WheelInertia rw3SpinAxisMatrix) := by
  apply surjective_rwTorqueMap_of_isUnit_det (ne_of_gt table1WheelInertia_pos)
  rw [rw3SpinAxisMatrix_def, Matrix.det_one]
  exact isUnit_one

/-- Initial state $x_0 \in \mathbb{R}^9$ for the three-reaction-wheel Case 1 simulation
(`main_v2.tex:383-387`):
$[\phi_0, \theta_0, \psi_0] = [-10^{-3}, 3.5 \times 10^{-4}, -5 \times 10^{-4}]$,
$[\omega_{1,0}, \omega_{2,0}, \omega_{3,0}] = [-5, 2, 5] \times 10^{-4}$,
$[\nu_{1,0}, \nu_{2,0}, \nu_{3,0}] = [50, 50, 50]$. -/
noncomputable def rw3InitialStateCase1 : EuclideanSpace ℝ (Fin (6 + 3)) :=
  WithLp.toLp 2 ![-1 / 1000, 35 / 100000, -5 / 10000,
    -5 / 10000, 2 / 10000, 5 / 10000, 50, 50, 50]

theorem rw3InitialStateCase1_def :
    rw3InitialStateCase1 =
      WithLp.toLp 2 ![-1 / 1000, 35 / 100000, -5 / 10000,
        -5 / 10000, 2 / 10000, 5 / 10000, 50, 50, 50] := by rfl

/-- Initial state $x_0 \in \mathbb{R}^9$ for the three-reaction-wheel Case 2 simulation
(`main_v2.tex:413-416`), with modified second RW spin rate $\nu_{2,0} = 75.2\ [\mathrm{rad/s}]$. -/
noncomputable def rw3InitialStateCase2 : EuclideanSpace ℝ (Fin (6 + 3)) :=
  WithLp.toLp 2 ![-1 / 1000, 35 / 100000, -5 / 10000,
    -5 / 10000, 2 / 10000, 5 / 10000, 50, 752 / 10, 50]

theorem rw3InitialStateCase2_def :
    rw3InitialStateCase2 =
      WithLp.toLp 2 ![-1 / 1000, 35 / 100000, -5 / 10000,
        -5 / 10000, 2 / 10000, 5 / 10000, 50, 752 / 10, 50] := by rfl

/-- Lower bounds on the $3 + 3$ constrained coordinates $(\phi, \theta, \psi, \nu_1, \nu_2, \nu_3)$
for the three-reaction-wheel configuration (`main_v2.tex:378-382`):
$\phi \ge -0.003$, $\theta \ge -0.00065$, $\psi \ge -0.01$, and $\nu_i \ge 20$. -/
noncomputable def rw3StateMin : EuclideanSpace ℝ (Fin (3 + 3)) :=
  WithLp.toLp 2 ![-3 / 1000, -65 / 100000, -1 / 100, 20, 20, 20]

theorem rw3StateMin_def :
    rw3StateMin =
      WithLp.toLp 2 ![-3 / 1000, -65 / 100000, -1 / 100, 20, 20, 20] := by rfl

/-- Upper bounds on the $3 + 3$ constrained coordinates $(\phi, \theta, \psi, \nu_1, \nu_2, \nu_3)$
for the three-reaction-wheel configuration (`main_v2.tex:378-382`):
$\phi \le 0.002$, $\theta \le 0.00135$, $\psi \le 0.01$, and $\nu_i \le 80$. -/
noncomputable def rw3StateMax : EuclideanSpace ℝ (Fin (3 + 3)) :=
  WithLp.toLp 2 ![2 / 1000, 135 / 100000, 1 / 100, 80, 80, 80]

theorem rw3StateMax_def :
    rw3StateMax =
      WithLp.toLp 2 ![2 / 1000, 135 / 100000, 1 / 100, 80, 80, 80] := by rfl

/-- Verification that the three-reaction-wheel Case 1 initial state satisfies $x_0 \in X(0)$
(`main_v2.tex:128, 132, 272, 378-387`). -/
theorem rw3InitialStateCase1_mem_stateConstraintSet :
    rw3InitialStateCase1 ∈ stateConstraintSet (n_h := fun _ ↦ 2 * (3 + 3))
      (fun _ ↦ spacecraftBoxConstraintH)
      (fun _ ↦ spacecraftBoxConstrainth rw3StateMin rw3StateMax) 0 := by
  rw [mem_stateConstraintSet_spacecraftBox_iff]
  intro i
  fin_cases i <;>
    simp [constrainedSpacecraftCoords, rw3InitialStateCase1, rw3StateMin, rw3StateMax] <;>
    norm_num

/-- Verification that the three-reaction-wheel Case 2 initial state ($\nu_{2,0} = 75.2 < 80$)
satisfies $x_0 \in X(0)$ (`main_v2.tex:128, 132, 272, 413-416, 440`). -/
theorem rw3InitialStateCase2_mem_stateConstraintSet :
    rw3InitialStateCase2 ∈ stateConstraintSet (n_h := fun _ ↦ 2 * (3 + 3))
      (fun _ ↦ spacecraftBoxConstraintH)
      (fun _ ↦ spacecraftBoxConstrainth rw3StateMin rw3StateMax) 0 := by
  rw [mem_stateConstraintSet_spacecraftBox_iff]
  intro i
  fin_cases i <;>
    simp [constrainedSpacecraftCoords, rw3InitialStateCase2, rw3StateMin, rw3StateMax] <;>
    norm_num

/-- Reaction-wheel spin-axis matrix $W \in \mathbb{R}^{3 \times 2}$ for the two-reaction-wheel
Case 1 simulation (`main_v2.tex:446-450`):
$\bar{g}_1 = [1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3}]^\top$, $\bar{g}_2 = [1, 0, 0]^\top$. -/
noncomputable def rw2SpinAxisMatrixCase1 : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1 / Real.sqrt 3, 1; 1 / Real.sqrt 3, 0; 1 / Real.sqrt 3, 0]

theorem rw2SpinAxisMatrixCase1_def :
    rw2SpinAxisMatrixCase1 =
      !![1 / Real.sqrt 3, 1; 1 / Real.sqrt 3, 0; 1 / Real.sqrt 3, 0] := by rfl

/-- Reaction-wheel spin-axis matrix $W \in \mathbb{R}^{3 \times 2}$ for the two-reaction-wheel
Case 2 simulation (`main_v2.tex:490-494`):
$\bar{g}_1 = [1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3}]^\top$, $\bar{g}_2 = [0, 1, 0]^\top$. -/
noncomputable def rw2SpinAxisMatrixCase2 : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1 / Real.sqrt 3, 0; 1 / Real.sqrt 3, 1; 1 / Real.sqrt 3, 0]

theorem rw2SpinAxisMatrixCase2_def :
    rw2SpinAxisMatrixCase2 =
      !![1 / Real.sqrt 3, 0; 1 / Real.sqrt 3, 1; 1 / Real.sqrt 3, 0] := by rfl

/-- Both two-reaction-wheel configurations ($p = 2$, Section 4.2.2 Cases 1 and 2) are
underactuated: their reaction-wheel torque maps are not surjective onto $\mathbb{R}^3$
(`main_v2.tex:339, 445, 487`). -/
theorem not_surjective_rw2TorqueMapCase1 :
    ¬ Function.Surjective (rwTorqueMap table1WheelInertia rw2SpinAxisMatrixCase1) :=
  not_surjective_rwTorqueMap_two table1WheelInertia rw2SpinAxisMatrixCase1

theorem not_surjective_rw2TorqueMapCase2 :
    ¬ Function.Surjective (rwTorqueMap table1WheelInertia rw2SpinAxisMatrixCase2) :=
  not_surjective_rwTorqueMap_two table1WheelInertia rw2SpinAxisMatrixCase2

/-- Initial state $x_0 \in \mathbb{R}^8$ for the two-reaction-wheel Case 1 simulation
(`main_v2.tex:458-463`). -/
noncomputable def rw2InitialStateCase1 : EuclideanSpace ℝ (Fin (6 + 2)) :=
  WithLp.toLp 2 ![-1 / 1000, 6 / 10000, -5 / 10000,
    -5 / 10000, 2 / 10000, 3 / 10000, 50, 50]

theorem rw2InitialStateCase1_def :
    rw2InitialStateCase1 =
      WithLp.toLp 2 ![-1 / 1000, 6 / 10000, -5 / 10000,
        -5 / 10000, 2 / 10000, 3 / 10000, 50, 50] := by rfl

/-- Lower bounds on the $3 + 2$ constrained coordinates $(\phi, \theta, \psi, \nu_1, \nu_2)$ for
the two-reaction-wheel Case 1 simulation (`main_v2.tex:452-456`). -/
noncomputable def rw2StateMinCase1 : EuclideanSpace ℝ (Fin (3 + 2)) :=
  WithLp.toLp 2 ![-3 / 1000, -14 / 10000, -2 / 100, 20, 20]

theorem rw2StateMinCase1_def :
    rw2StateMinCase1 =
      WithLp.toLp 2 ![-3 / 1000, -14 / 10000, -2 / 100, 20, 20] := by rfl

/-- Upper bounds on the $3 + 2$ constrained coordinates $(\phi, \theta, \psi, \nu_1, \nu_2)$ for
the two-reaction-wheel Case 1 simulation (`main_v2.tex:452-456`). -/
noncomputable def rw2StateMaxCase1 : EuclideanSpace ℝ (Fin (3 + 2)) :=
  WithLp.toLp 2 ![2 / 1000, 26 / 10000, 2 / 100, 80, 80]

theorem rw2StateMaxCase1_def :
    rw2StateMaxCase1 =
      WithLp.toLp 2 ![2 / 1000, 26 / 10000, 2 / 100, 80, 80] := by rfl

/-- Verification that the two-reaction-wheel Case 1 initial state satisfies $x_0 \in X(0)$
(`main_v2.tex:128, 132, 272, 452-463`). -/
theorem rw2InitialStateCase1_mem_stateConstraintSet :
    rw2InitialStateCase1 ∈ stateConstraintSet (n_h := fun _ ↦ 2 * (3 + 2))
      (fun _ ↦ spacecraftBoxConstraintH)
      (fun _ ↦ spacecraftBoxConstrainth rw2StateMinCase1 rw2StateMaxCase1) 0 := by
  rw [mem_stateConstraintSet_spacecraftBox_iff]
  intro i
  fin_cases i <;>
    simp [constrainedSpacecraftCoords, rw2InitialStateCase1, rw2StateMinCase1, rw2StateMaxCase1] <;>
    norm_num

/-- Initial state $x_0 \in \mathbb{R}^8$ for the two-reaction-wheel Case 2 simulation
(`main_v2.tex:502-507`). -/
noncomputable def rw2InitialStateCase2 : EuclideanSpace ℝ (Fin (6 + 2)) :=
  WithLp.toLp 2 ![1, 3 / 10000, -1 / 100,
    4 / 100000, 4 / 100000, -50 / 100000, 80, 20]

theorem rw2InitialStateCase2_def :
    rw2InitialStateCase2 =
      WithLp.toLp 2 ![1, 3 / 10000, -1 / 100,
        4 / 100000, 4 / 100000, -50 / 100000, 80, 20] := by rfl

/-- Lower bounds on the $3 + 2$ constrained coordinates $(\phi, \theta, \psi, \nu_1, \nu_2)$ for
the two-reaction-wheel Case 2 simulation (`main_v2.tex:496-500`). -/
noncomputable def rw2StateMinCase2 : EuclideanSpace ℝ (Fin (3 + 2)) :=
  WithLp.toLp 2 ![9 / 100, -2 / 100, -5 / 100, 20, 20]

theorem rw2StateMinCase2_def :
    rw2StateMinCase2 =
      WithLp.toLp 2 ![9 / 100, -2 / 100, -5 / 100, 20, 20] := by rfl

/-- Upper bounds on the $3 + 2$ constrained coordinates $(\phi, \theta, \psi, \nu_1, \nu_2)$ for
the two-reaction-wheel Case 2 simulation (`main_v2.tex:496-500`). -/
noncomputable def rw2StateMaxCase2 : EuclideanSpace ℝ (Fin (3 + 2)) :=
  WithLp.toLp 2 ![101 / 100, 2 / 100, 5 / 100, 100, 100]

theorem rw2StateMaxCase2_def :
    rw2StateMaxCase2 =
      WithLp.toLp 2 ![101 / 100, 2 / 100, 5 / 100, 100, 100] := by rfl

/-- Verification that the two-reaction-wheel Case 2 initial state satisfies $x_0 \in X(0)$
(`main_v2.tex:128, 132, 272, 496-507`). -/
theorem rw2InitialStateCase2_mem_stateConstraintSet :
    rw2InitialStateCase2 ∈ stateConstraintSet (n_h := fun _ ↦ 2 * (3 + 2))
      (fun _ ↦ spacecraftBoxConstraintH)
      (fun _ ↦ spacecraftBoxConstrainth rw2StateMinCase2 rw2StateMaxCase2) 0 := by
  rw [mem_stateConstraintSet_spacecraftBox_iff]
  intro i
  fin_cases i <;>
    simp [constrainedSpacecraftCoords, rw2InitialStateCase2, rw2StateMinCase2, rw2StateMaxCase2] <;>
    norm_num

end Papers.arxiv_2112_11611
