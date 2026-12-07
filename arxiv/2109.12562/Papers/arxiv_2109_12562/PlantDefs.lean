module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.KalmanRiccati
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Distributed WNCS Model: Plants, Stationary Kalman Filter, Predictive Control, and Scheduler

Formalizes the distributed multi-plant, multi-frequency wireless networked control system (WNCS)
model of Section II and the stability setup of Section III of `arXiv:2109.12562v5`:

1. **LTI plant and deadbeat predictive control**: `LinearPlant` with $v_i$-step deadbeat gain
   $(\mathbf{A}_i + \mathbf{B}_i \tilde{\mathbf{K}}_i)^{v_i} = \mathbf{0}$, observability of
   $(\mathbf{A}_i, \mathbf{C}_i)$, and controllability of $(\mathbf{A}_i, \mathbf{Q}_i^w)$.
2. **Stationary smart-sensor Kalman filter**: `LinearPlant.priorSteadyCov`,
   `LinearPlant.steadyGain`, `LinearPlant.steadyErrCov`, and `LinearPlant.errProp`, wired
   directly to `Matrix.kalmanSteadyCov`, `Matrix.kalmanGain`, and `Matrix.kalmanCovUpdate` from
   `PaperLib.Optimization.Control.KalmanRiccati`, proving stabilizing DARE satisfaction and
   Schur stability of the closed-loop error propagation matrix $\mathbf{Z}_i$.
3. **WNCS network and scheduling action spaces**: `WncsNetwork`, `SchedAction`, and
   `ReducedSchedAction`.
4. **Closed-loop trajectories and error expansions**: deterministic/sample-path recursions for
   plant state, sensor Kalman error (`sensorError_sub`), remote estimation error
   (`remoteError_eq`), and actuator predictive control buffer (`appliedControl_eq`).
5. **Stochastic realization and mean-square stability**: `WncsRealization`,
   `HasBoundedInitEnergy` (Assumption 1), and `IsMeanSquareStable` (Definition 1).

## Main declarations

- `Papers.«arxiv-2109.12562».LinearPlant`, `Papers.«arxiv-2109.12562».WncsNetwork`,
  `Papers.«arxiv-2109.12562».SchedAction`, `Papers.«arxiv-2109.12562».ReducedSchedAction`.
- `Papers.«arxiv-2109.12562».LinearPlant.isStabilizingKalmanDARE_priorSteadyCov`,
  `Papers.«arxiv-2109.12562».LinearPlant.isSchurStable_errProp`,
  `Papers.«arxiv-2109.12562».sensorError_sub`,
  `Papers.«arxiv-2109.12562».remoteError_eq`,
  `Papers.«arxiv-2109.12562».appliedControl_eq`.
- `Papers.«arxiv-2109.12562».WncsRealization`,
  `Papers.«arxiv-2109.12562».HasBoundedInitEnergy`,
  `Papers.«arxiv-2109.12562».IsMeanSquareStable`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section II-A (Eqs. (1)–(2)): `LinearPlant`.
  - Section II-B (Eq. (3), lines 192–241): `LinearPlant.priorSteadyCov`, `LinearPlant.steadyGain`,
    `LinearPlant.steadyErrCov`, `LinearPlant.errProp`, `sensorError_sub`.
  - Section II-C (Eqs. (4)–(6), lines 247–276): `remoteEstimate`, `remoteError`, `sensorAoi`,
    `remoteError_eq`.
  - Section II-D (Eqs. (7)–(10), lines 279–330): `controlBuffer`, `actuatorAoi`,
    `appliedControl`, `appliedControl_eq`.
  - Section II-E (Eq. (11), lines 333–358): `WncsNetwork`, `SchedAction`, `WncsRealization`.
  - Section III (Assumption 1, Definition 1, Eq. (12), lines 366–379): `HasBoundedInitEnergy`,
    `IsMeanSquareStable`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Discrete-time LTI plant and stationary Kalman filter -/

/-- A discrete-time linear time-invariant (LTI) control plant with $v$-step deadbeat control
law, observable output matrix, and noise-controllable process covariance. -/
structure LinearPlant where
  /-- State dimension $n_i$. -/
  n : ℕ
  /-- Input dimension $m_i$. -/
  m : ℕ
  /-- Measurement dimension $p_i$. -/
  p : ℕ
  /-- Positive state dimension. -/
  hn : 0 < n
  /-- Positive input dimension. -/
  hm : 0 < m
  /-- Positive measurement dimension. -/
  hp : 0 < p
  /-- System transition matrix $\mathbf{A}_i \in \mathbb{R}^{n_i \times n_i}$. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix $\mathbf{B}_i \in \mathbb{R}^{n_i \times m_i}$. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- Measurement matrix $\mathbf{C}_i \in \mathbb{R}^{p_i \times n_i}$. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- Plant disturbance covariance matrix $\mathbf{Q}_i^w \in \mathbb{R}^{n_i \times n_i}$. -/
  Qw : Matrix (Fin n) (Fin n) ℝ
  /-- Measurement noise covariance matrix $\mathbf{Q}_i^v \in \mathbb{R}^{p_i \times p_i}$. -/
  Qv : Matrix (Fin p) (Fin p) ℝ
  /-- Deadbeat controllability step horizon $v_i \ge 1$. -/
  v : ℕ
  /-- Positivity of the controllability index $v_i$. -/
  hv : 0 < v
  /-- Deadbeat control gain $\tilde{\mathbf{K}}_i \in \mathbb{R}^{m_i \times n_i}$. -/
  Ktilde : Matrix (Fin m) (Fin n) ℝ
  /-- Process disturbance covariance $\mathbf{Q}_i^w$ is symmetric positive semidefinite. -/
  hQw : Qw.PosSemidef
  /-- Measurement noise covariance $\mathbf{Q}_i^v$ is symmetric positive definite. -/
  hQv : Qv.PosDef
  /-- $v_i$-step deadbeat nilpotency $(\mathbf{A}_i + \mathbf{B}_i \tilde{\mathbf{K}}_i)^{v_i}
  = \mathbf{0}$. -/
  hDeadbeat : (A + B * Ktilde) ^ v = 0
  /-- Observability of $(\mathbf{A}_i, \mathbf{C}_i)$. -/
  hObs : Matrix.IsObservable A C
  /-- Controllability of $(\mathbf{A}_i, \mathbf{Q}_i^w)$. -/
  hCtrlW : Matrix.IsControllable A Qw

namespace LinearPlant

/-- Closed-loop deadbeat transition matrix $\mathbf{\Phi}_i = \mathbf{A}_i +
\mathbf{B}_i \tilde{\mathbf{K}}_i$. -/
def phi (P : LinearPlant) : Matrix (Fin P.n) (Fin P.n) ℝ :=
  P.A + P.B * P.Ktilde

/-- Definitional characterization of `LinearPlant.phi`. -/
lemma phi_def (P : LinearPlant) : P.phi = P.A + P.B * P.Ktilde := by unfold phi; rfl

/-- Entrywise evaluation of `LinearPlant.phi`. -/
@[simp, grind =]
lemma phi_apply (P : LinearPlant) (i j : Fin P.n) :
    P.phi i j = (P.A + P.B * P.Ktilde) i j := by rw [phi_def]

/-- Deadbeat nilpotency written in terms of `LinearPlant.phi`. -/
lemma phi_pow_v (P : LinearPlant) : P.phi ^ P.v = 0 := P.hDeadbeat

/-- Every power $k \ge v_i$ of `P.phi` vanishes. -/
lemma phi_pow_eq_zero_of_le (P : LinearPlant) {k : ℕ} (hk : P.v ≤ k) : P.phi ^ k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, P.phi_pow_v, zero_mul]

/-- Steady-state one-step-ahead Kalman error covariance $\hat{\mathbf{P}}^s_{k|k-1}$ for plant
`P`. -/
noncomputable def priorSteadyCov (P : LinearPlant) : Matrix (Fin P.n) (Fin P.n) ℝ :=
  Matrix.kalmanSteadyCov P.A P.C P.Qw P.Qv

/-- Definitional unfolding of `LinearPlant.priorSteadyCov`. -/
lemma priorSteadyCov_def (P : LinearPlant) :
    P.priorSteadyCov = Matrix.kalmanSteadyCov P.A P.C P.Qw P.Qv := by
  unfold priorSteadyCov; rfl

/-- Steady-state Kalman gain $\hat{\mathbf{K}}_i$ for plant `P`. -/
noncomputable def steadyGain (P : LinearPlant) : Matrix (Fin P.n) (Fin P.p) ℝ :=
  Matrix.kalmanGain P.C P.priorSteadyCov P.Qv

/-- Definitional unfolding of `LinearPlant.steadyGain`. -/
lemma steadyGain_def (P : LinearPlant) :
    P.steadyGain = Matrix.kalmanGain P.C P.priorSteadyCov P.Qv := by
  unfold steadyGain; rfl

/-- Steady-state posterior Kalman estimation error covariance $\hat{\mathbf{P}}^s_i =
(\mathbf{I} - \hat{\mathbf{K}}_i \mathbf{C}_i) \hat{\mathbf{P}}^s_{i,k|k-1}$. -/
noncomputable def steadyErrCov (P : LinearPlant) : Matrix (Fin P.n) (Fin P.n) ℝ :=
  Matrix.kalmanCovUpdate P.C P.priorSteadyCov P.Qv

/-- Definitional unfolding of `LinearPlant.steadyErrCov`. -/
lemma steadyErrCov_def (P : LinearPlant) :
    P.steadyErrCov = Matrix.kalmanCovUpdate P.C P.priorSteadyCov P.Qv := by
  unfold steadyErrCov; rfl

/-- Steady-state sensor error propagation matrix $\mathbf{Z}_i =
(\mathbf{I} - \hat{\mathbf{K}}_i \mathbf{C}_i) \mathbf{A}_i$. -/
noncomputable def errProp (P : LinearPlant) : Matrix (Fin P.n) (Fin P.n) ℝ :=
  (1 - P.steadyGain * P.C) * P.A

/-- Definitional unfolding of `LinearPlant.errProp`. -/
lemma errProp_def (P : LinearPlant) :
    P.errProp = (1 - P.steadyGain * P.C) * P.A := by
  unfold errProp; rfl

private lemma isStabilizable_cfc_sqrt_of_isControllable {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (hCtrl : Matrix.IsControllable A Q) :
    Matrix.IsStabilizable A (CFC.sqrt Q) := by
  have hsub : Matrix.reachableSubmodule A Q ≤ Matrix.reachableSubmodule A (CFC.sqrt Q) := by
    refine iSup_le fun k ↦ ?_
    rintro y ⟨u, rfl⟩
    have hsymm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
    have hfac : CFC.sqrt Q * (CFC.sqrt Q)ᵀ = Q := by
      rw [hsymm, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
    have hmul : (A ^ k * Q) *ᵥ u = (A ^ k * CFC.sqrt Q) *ᵥ ((CFC.sqrt Q)ᵀ *ᵥ u) := by
      rw [mulVec_mulVec, Matrix.mul_assoc (A ^ k) (CFC.sqrt Q), hfac]
    change (A ^ k * Q) *ᵥ u ∈ Matrix.reachableSubmodule A (CFC.sqrt Q)
    rw [hmul]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule A (CFC.sqrt Q) k ((CFC.sqrt Q)ᵀ *ᵥ u)
  have hCtrlSqrt : Matrix.IsControllable A (CFC.sqrt Q) := by
    rw [Matrix.isControllable_iff] at hCtrl ⊢
    exact top_unique (hCtrl ▸ hsub)
  exact hCtrlSqrt.isStabilizable

/-- `P.priorSteadyCov` solves the stabilizing Kalman DARE for `(P.A, P.C, P.Qw, P.Qv)`. -/
theorem isStabilizingKalmanDARE_priorSteadyCov (P : LinearPlant) :
    Matrix.IsStabilizingKalmanDARE P.A P.C P.Qw P.Qv P.priorSteadyCov := by
  rw [priorSteadyCov_def]
  exact Matrix.isStabilizingKalmanDARE_kalmanSteadyCov P.hQw P.hQv P.hObs.isDetectable
    (isStabilizable_cfc_sqrt_of_isControllable P.hQw P.hCtrlW)

/-- `P.priorSteadyCov` is symmetric positive semidefinite. -/
theorem posSemidef_priorSteadyCov (P : LinearPlant) : P.priorSteadyCov.PosSemidef :=
  P.isStabilizingKalmanDARE_priorSteadyCov.1

/-- `P.steadyErrCov` is symmetric positive semidefinite. -/
theorem posSemidef_steadyErrCov (P : LinearPlant) : P.steadyErrCov.PosSemidef := by
  rw [steadyErrCov_def]
  exact Matrix.posSemidef_kalmanCovUpdate P.C P.posSemidef_priorSteadyCov P.hQv

/-- `P.steadyErrCov` is symmetric. -/
theorem isSymm_steadyErrCov (P : LinearPlant) : P.steadyErrCov.IsSymm :=
  P.posSemidef_steadyErrCov.isHermitian.isSymm

/-- Joseph stabilized covariance update identity for `P.steadyErrCov`. -/
theorem steadyErrCov_eq_joseph (P : LinearPlant) :
    P.steadyErrCov =
      (1 - P.steadyGain * P.C) * P.priorSteadyCov * (1 - P.steadyGain * P.C)ᵀ +
        P.steadyGain * P.Qv * P.steadyGainᵀ := by
  rw [steadyErrCov_def, steadyGain_def]
  exact Matrix.kalmanCovUpdate_eq_joseph P.C
    (Matrix.posDef_kalmanInnovationCov P.C P.posSemidef_priorSteadyCov P.hQv).isUnit

/-- Steady-state prior covariance identity $\hat{\mathbf{P}}^s_{\mathrm{prior}} =
\mathbf{A} \hat{\mathbf{P}}^s \mathbf{A}^\top + \mathbf{Q}^w$. -/
theorem priorSteadyCov_eq (P : LinearPlant) :
    P.priorSteadyCov = P.A * P.steadyErrCov * P.Aᵀ + P.Qw := by
  have hdare := P.isStabilizingKalmanDARE_priorSteadyCov.2.1
  rw [Matrix.kalmanCovStep_def, ← steadyErrCov_def] at hdare
  exact hdare.symm

/-- Joseph steady-state propagation identity for `P.steadyErrCov`:
$\hat{\mathbf{P}}^s = \mathbf{Z} \hat{\mathbf{P}}^s \mathbf{Z}^\top +
(\mathbf{I} - \hat{\mathbf{K}}\mathbf{C}) \mathbf{Q}^w
(\mathbf{I} - \hat{\mathbf{K}}\mathbf{C})^\top + \hat{\mathbf{K}} \mathbf{Q}^v
\hat{\mathbf{K}}^\top$. -/
theorem steadyErrCov_fixed (P : LinearPlant) :
    P.steadyErrCov =
      P.errProp * P.steadyErrCov * P.errPropᵀ +
        (1 - P.steadyGain * P.C) * P.Qw * (1 - P.steadyGain * P.C)ᵀ +
        P.steadyGain * P.Qv * P.steadyGainᵀ := by
  nth_rw 1 [P.steadyErrCov_eq_joseph]
  rw [P.priorSteadyCov_eq, errProp_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The stationary sensor error propagation matrix $\mathbf{Z}_i =
(\mathbf{I} - \hat{\mathbf{K}}_i \mathbf{C}_i) \mathbf{A}_i$ is Schur stable. -/
theorem isSchurStable_errProp (P : LinearPlant) : P.errProp.IsSchurStable := by
  have hcl : (P.A - P.A * P.steadyGain * P.C).IsSchurStable := by
    simpa [steadyGain_def, priorSteadyCov_def] using
      P.isStabilizingKalmanDARE_priorSteadyCov.2.2
  rw [Matrix.isSchurStable_iff] at hcl ⊢
  let H : Matrix (Fin P.n) (Fin P.n) ℝ := 1 - P.steadyGain * P.C
  have hcl_eq : P.A - P.A * P.steadyGain * P.C = P.A * H := by
    simp [H, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hcl_eq] at hcl
  have hpow : ∀ k : ℕ, P.errProp ^ (k + 1) = H * (P.A * H) ^ k * P.A := by
    intro k
    induction k with
    | zero => simp [errProp_def, H]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, errProp_def]
      change H * (P.A * H) ^ k * P.A * (H * P.A) = H * ((P.A * H) ^ k * (P.A * H)) * P.A
      simp only [Matrix.mul_assoc]
  have hshift : Tendsto (fun k : ℕ ↦ P.errProp ^ (k + 1)) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (Fin P.n) (Fin P.n) ℝ ↦ H * M * P.A) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hlim := (hcont.tendsto 0).comp hcl
    simp only [mul_zero, zero_mul] at hlim
    exact hlim.congr fun k ↦ (hpow k).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

end LinearPlant

/-! ### WNCS network and communication scheduling actions -/

/-- A distributed $N$-plant, $M$-frequency wireless networked control system (WNCS) with spatially
diverse uplink and downlink packet success probabilities. -/
structure WncsNetwork where
  /-- Number of control plants $N \ge 1$. -/
  N : ℕ
  /-- Number of shared frequency channels $M \ge 1$. -/
  M : ℕ
  /-- Positive number of plants. -/
  hN : 0 < N
  /-- Positive number of channels. -/
  hM : 0 < M
  /-- Shared resource constraint $M < 2N$. -/
  hMN : M < 2 * N
  /-- The $N$ linear plants. -/
  plants : Fin N → LinearPlant
  /-- Uplink (sensor-to-controller) packet success probabilities $\xi^s_{m,i} \in [0, 1]$. -/
  xiS : Fin M → Fin N → ℝ
  /-- Downlink (controller-to-actuator) packet success probabilities $\xi^c_{m,i} \in [0, 1]$. -/
  xiC : Fin M → Fin N → ℝ
  /-- Validity of uplink success probabilities. -/
  hxiS : ∀ m i, xiS m i ∈ Set.Icc 0 1
  /-- Validity of downlink success probabilities. -/
  hxiC : ∀ m i, xiC m i ∈ Set.Icc 0 1

namespace WncsNetwork

/-- Uplink packet error probability $\bar{\xi}^s_{m,i} = 1 - \xi^s_{m,i}$. -/
def xiSBar (net : WncsNetwork) (m : Fin net.M) (i : Fin net.N) : ℝ :=
  1 - net.xiS m i

/-- Downlink packet error probability $\bar{\xi}^c_{m,i} = 1 - \xi^c_{m,i}$. -/
def xiCBar (net : WncsNetwork) (m : Fin net.M) (i : Fin net.N) : ℝ :=
  1 - net.xiC m i

/-- Definitional evaluation of `WncsNetwork.xiSBar`. -/
@[simp, grind =]
lemma xiSBar_apply (net : WncsNetwork) (m : Fin net.M) (i : Fin net.N) :
    net.xiSBar m i = 1 - net.xiS m i := by unfold xiSBar; rfl

/-- Definitional evaluation of `WncsNetwork.xiCBar`. -/
@[simp, grind =]
lemma xiCBar_apply (net : WncsNetwork) (m : Fin net.M) (i : Fin net.N) :
    net.xiCBar m i = 1 - net.xiC m i := by unfold xiCBar; rfl

/-- Uplink packet error probabilities lie in $[0, 1]$. -/
lemma xiSBar_mem_Icc (net : WncsNetwork) (m : Fin net.M) (i : Fin net.N) :
    net.xiSBar m i ∈ Set.Icc 0 1 := by
  have h := net.hxiS m i
  rw [xiSBar_apply]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Downlink packet error probabilities lie in $[0, 1]$. -/
lemma xiCBar_mem_Icc (net : WncsNetwork) (m : Fin net.M) (i : Fin net.N) :
    net.xiCBar m i ∈ Set.Icc 0 1 := by
  have h := net.hxiC m i
  rw [xiCBar_apply]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

end WncsNetwork

/-- A scheduling action assigning each of the $M$ frequencies to an idle state `0`, an uplink
$i \in \{1,\dots,N\}$, or a downlink $-i \in \{-N,\dots,-1\}$, with no link scheduled twice. -/
@[ext]
structure SchedAction (N M : ℕ) where
  /-- Link assigned to each frequency channel $m$. -/
  alloc : Fin M → ℤ
  /-- Bounds $a_m \in \{-N, \dots, N\}$. -/
  bounds : ∀ m, -(N : ℤ) ≤ alloc m ∧ alloc m ≤ N
  /-- Uniqueness of non-idle link assignments across frequencies. -/
  injOn : ∀ m₁ m₂, m₁ ≠ m₂ → alloc m₁ ≠ 0 → alloc m₁ ≠ alloc m₂
  deriving DecidableEq

/-- Reduced scheduling action assigning each of the $M$ frequencies to `0` (idle) or a plant
index $i \in \{1, \dots, N\}$, with each plant assigned at most once. -/
@[ext]
structure ReducedSchedAction (N M : ℕ) where
  /-- Plant index (or `0` for idle) assigned to each frequency channel $m$. -/
  alloc : Fin M → Fin (N + 1)
  /-- Uniqueness of non-idle plant assignments across frequencies. -/
  injOn : ∀ m₁ m₂, m₁ ≠ m₂ → alloc m₁ ≠ 0 → alloc m₁ ≠ alloc m₂
  deriving DecidableEq

namespace SchedAction

/-- The all-idle scheduling action. -/
def idle (N M : ℕ) : SchedAction N M where
  alloc := fun _ ↦ 0
  bounds := fun _ ↦ ⟨by omega, by omega⟩
  injOn := fun _ _ _ h ↦ (h rfl).elim

instance (N M : ℕ) : Inhabited (SchedAction N M) := ⟨idle N M⟩

instance (N M : ℕ) : Fintype (SchedAction N M) := by
  classical
  let P : (Fin M → Fin (2 * N + 1)) → Prop := fun f ↦
    ∀ m₁ m₂, m₁ ≠ m₂ → f m₁ ≠ ⟨N, by omega⟩ → f m₁ ≠ f m₂
  refine Fintype.ofEquiv {f : Fin M → Fin (2 * N + 1) // P f}
    { toFun := fun ⟨f, hf⟩ ↦
        { alloc := fun m ↦ (f m : ℤ) - N
          bounds := fun m ↦ ⟨by omega, by have := (f m).isLt; omega⟩
          injOn := fun m₁ m₂ hne h0 heq ↦ by
            apply hf m₁ m₂ hne (fun h ↦ h0 (by simp [h]))
            ext; omega }
      invFun := fun a ↦
        ⟨fun m ↦ ⟨(a.alloc m + N).toNat, by have := a.bounds m; omega⟩,
          fun m₁ m₂ hne h0 heq ↦ by
            have hb₁ := a.bounds m₁
            have hb₂ := a.bounds m₂
            have h₁ : ((a.alloc m₁ + N).toNat : ℤ) = a.alloc m₁ + N :=
              Int.toNat_of_nonneg (by omega)
            have h₂ : ((a.alloc m₂ + N).toNat : ℤ) = a.alloc m₂ + N :=
              Int.toNat_of_nonneg (by omega)
            have hval : ((a.alloc m₁ + N).toNat : ℤ) = (a.alloc m₂ + N).toNat := by
              exact_mod_cast congrArg Fin.val heq
            apply a.injOn m₁ m₂ hne
            · intro ha0
              apply h0
              ext
              simp [ha0]
            · omega⟩
      left_inv := fun ⟨f, _⟩ ↦ by
        ext m
        have := (f m).isLt
        have h1 : (((f m : ℤ) - N + N).toNat : ℤ) = (f m : ℤ) - N + N :=
          Int.toNat_of_nonneg (by omega)
        dsimp
        omega
      right_inv := fun a ↦ by
        ext m
        have ha := a.bounds m
        have h1 : ((a.alloc m + N).toNat : ℤ) = a.alloc m + N :=
          Int.toNat_of_nonneg (by omega)
        dsimp
        omega }

section Links

variable {N M : ℕ}

/-- Predicate stating that frequency `m` is allocated to the uplink of plant `i`. -/
def isUplink (a : SchedAction N M) (m : Fin M) (i : Fin N) : Prop :=
  a.alloc m = (i : ℤ) + 1

/-- Definitional characterization of `SchedAction.isUplink`. -/
@[simp, grind =]
lemma isUplink_iff (a : SchedAction N M) (m : Fin M) (i : Fin N) :
    a.isUplink m i ↔ a.alloc m = (i : ℤ) + 1 := by rfl

/-- Predicate stating that frequency `m` is allocated to the downlink of plant `i`. -/
def isDownlink (a : SchedAction N M) (m : Fin M) (i : Fin N) : Prop :=
  a.alloc m = -((i : ℤ) + 1)

/-- Definitional characterization of `SchedAction.isDownlink`. -/
@[simp, grind =]
lemma isDownlink_iff (a : SchedAction N M) (m : Fin M) (i : Fin N) :
    a.isDownlink m i ↔ a.alloc m = -((i : ℤ) + 1) := by rfl

instance (a : SchedAction N M) (m : Fin M) (i : Fin N) : Decidable (a.isUplink m i) :=
  decidable_of_iff (a.alloc m = (i : ℤ) + 1) (a.isUplink_iff m i).symm

instance (a : SchedAction N M) (m : Fin M) (i : Fin N) : Decidable (a.isDownlink m i) :=
  decidable_of_iff (a.alloc m = -((i : ℤ) + 1)) (a.isDownlink_iff m i).symm

/-- Unique frequency assigned to the uplink of plant `i`, if any. -/
def uplinkFreq (a : SchedAction N M) (i : Fin N) : Option (Fin M) :=
  (List.finRange M).find? fun m ↦ decide (a.isUplink m i)

/-- Unique frequency assigned to the downlink of plant `i`, if any. -/
def downlinkFreq (a : SchedAction N M) (i : Fin N) : Option (Fin M) :=
  (List.finRange M).find? fun m ↦ decide (a.isDownlink m i)

lemma uplinkFreq_eq_some_iff (a : SchedAction N M) (i : Fin N) (m : Fin M) :
    a.uplinkFreq i = some m ↔ a.isUplink m i := by
  unfold uplinkFreq
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun m' ↦ decide (a.isUplink m' i)) h)
  · intro hm
    have hsome : ((List.finRange M).find? fun m' ↦ decide (a.isUplink m' i)).isSome = true :=
      List.find?_isSome.mpr ⟨m, List.mem_finRange m, decide_eq_true hm⟩
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hsome
    have hm'_up : a.isUplink m' i :=
      of_decide_eq_true (List.find?_some (p := fun m'' ↦ decide (a.isUplink m'' i)) hm')
    have heq : m' = m := by
      by_contra hne
      rw [isUplink_iff] at hm hm'_up
      exact a.injOn m' m hne (by omega) (hm'_up.trans hm.symm)
    simpa [heq] using hm'

lemma downlinkFreq_eq_some_iff (a : SchedAction N M) (i : Fin N) (m : Fin M) :
    a.downlinkFreq i = some m ↔ a.isDownlink m i := by
  unfold downlinkFreq
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun m' ↦ decide (a.isDownlink m' i)) h)
  · intro hm
    have hsome : ((List.finRange M).find? fun m' ↦ decide (a.isDownlink m' i)).isSome = true :=
      List.find?_isSome.mpr ⟨m, List.mem_finRange m, decide_eq_true hm⟩
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hsome
    have hm'_dn : a.isDownlink m' i :=
      of_decide_eq_true (List.find?_some (p := fun m'' ↦ decide (a.isDownlink m'' i)) hm')
    have heq : m' = m := by
      by_contra hne
      rw [isDownlink_iff] at hm hm'_dn
      exact a.injOn m' m hne (by omega) (hm'_dn.trans hm.symm)
    simpa [heq] using hm'

end Links

end SchedAction

namespace ReducedSchedAction

/-- The all-idle reduced scheduling action. -/
def idle (N M : ℕ) : ReducedSchedAction N M where
  alloc := fun _ ↦ 0
  injOn := fun _ _ _ h ↦ (h rfl).elim

instance (N M : ℕ) : Inhabited (ReducedSchedAction N M) := ⟨idle N M⟩

instance (N M : ℕ) : Fintype (ReducedSchedAction N M) := by
  classical
  let P : (Fin M → Fin (N + 1)) → Prop := fun f ↦
    ∀ m₁ m₂, m₁ ≠ m₂ → f m₁ ≠ 0 → f m₁ ≠ f m₂
  refine Fintype.ofEquiv {f : Fin M → Fin (N + 1) // P f}
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f, hf⟩
      invFun := fun a ↦ ⟨a.alloc, a.injOn⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

end ReducedSchedAction

/-! ### Single-plant trajectories, Kalman errors, remote estimation, and control buffer -/

section SinglePlantDynamics

variable (P : LinearPlant)

/-- Plant state trajectory $\mathbf{x}_k$ satisfying
$\mathbf{x}_{k+1} = \mathbf{A} \mathbf{x}_k + \mathbf{B} \mathbf{u}_k + \mathbf{w}_k$. -/
def plantState (x₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) :
    ℕ → Fin P.n → ℝ
  | 0 => x₀
  | k + 1 => P.A *ᵥ plantState x₀ u w k + P.B *ᵥ u k + w k

/-- Definitional characterization of `plantState`. -/
lemma plantState_def (x₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) :
    plantState P x₀ u w = Nat.rec x₀ (fun k xk ↦ P.A *ᵥ xk + P.B *ᵥ u k + w k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [plantState, ih]

@[simp, grind =]
lemma plantState_zero (x₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) :
    plantState P x₀ u w 0 = x₀ := by unfold plantState; rfl

@[simp, grind =]
lemma plantState_succ (x₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (k : ℕ) :
    plantState P x₀ u w (k + 1) = P.A *ᵥ plantState P x₀ u w k + P.B *ᵥ u k + w k := by
  conv_lhs => unfold plantState

/-- Stationary smart-sensor Kalman filter estimate $\mathbf{x}^s_k$ driven by noisy measurements
$\mathbf{y}_k = \mathbf{C} \mathbf{x}_k + \mathbf{v}_k$. -/
noncomputable def sensorEstimate (x₀ xs₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) : ℕ → Fin P.n → ℝ
  | 0 => xs₀
  | k + 1 =>
    let xPred := P.A *ᵥ sensorEstimate x₀ xs₀ u w v k + P.B *ᵥ u k
    let y := P.C *ᵥ plantState P x₀ u w (k + 1) + v (k + 1)
    xPred + P.steadyGain *ᵥ (y - P.C *ᵥ xPred)

@[simp, grind =]
lemma sensorEstimate_zero (x₀ xs₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) :
    sensorEstimate P x₀ xs₀ u w v 0 = xs₀ := by unfold sensorEstimate; rfl

lemma sensorEstimate_succ (x₀ xs₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (k : ℕ) :
    sensorEstimate P x₀ xs₀ u w v (k + 1) =
      let xPred := P.A *ᵥ sensorEstimate P x₀ xs₀ u w v k + P.B *ᵥ u k
      let y := P.C *ᵥ plantState P x₀ u w (k + 1) + v (k + 1)
      xPred + P.steadyGain *ᵥ (y - P.C *ᵥ xPred) := by
  conv_lhs => unfold sensorEstimate

/-- Smart-sensor estimation error $\mathbf{e}^s_k = \mathbf{x}_k - \mathbf{x}^s_k$. -/
noncomputable def sensorError (x₀ xs₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (k : ℕ) : Fin P.n → ℝ :=
  plantState P x₀ u w k - sensorEstimate P x₀ xs₀ u w v k

lemma sensorError_def (x₀ xs₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (k : ℕ) :
    sensorError P x₀ xs₀ u w v k =
      plantState P x₀ u w k - sensorEstimate P x₀ xs₀ u w v k := by
  unfold sensorError; rfl

@[simp, grind =]
lemma sensorError_zero (x₀ xs₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) :
    sensorError P x₀ xs₀ u w v 0 = x₀ - xs₀ := by
  rw [sensorError_def, plantState_zero, sensorEstimate_zero]

/-- One-step recursion for the stationary smart-sensor error:
$\mathbf{e}^s_{k+1} = \mathbf{Z} \mathbf{e}^s_k + (\mathbf{I} - \hat{\mathbf{K}}\mathbf{C})
\mathbf{w}_k - \hat{\mathbf{K}} \mathbf{v}_{k+1}$. -/
theorem sensorError_succ (x₀ xs₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (k : ℕ) :
    sensorError P x₀ xs₀ u w v (k + 1) =
      P.errProp *ᵥ sensorError P x₀ xs₀ u w v k +
        (1 - P.steadyGain * P.C) *ᵥ w k - P.steadyGain *ᵥ v (k + 1) := by
  let xk1 := plantState P x₀ u w (k + 1)
  let xPred := P.A *ᵥ sensorEstimate P x₀ xs₀ u w v k + P.B *ᵥ u k
  have hdiff : xk1 - xPred = P.A *ᵥ sensorError P x₀ xs₀ u w v k + w k := by
    simp only [xk1, xPred, plantState_succ, sensorError_def]
    rw [mulVec_sub]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hmain : sensorError P x₀ xs₀ u w v (k + 1) =
      (1 - P.steadyGain * P.C) *ᵥ (xk1 - xPred) - P.steadyGain *ᵥ v (k + 1) := by
    rw [sensorError_def, sensorEstimate_succ]
    change xk1 - (xPred + P.steadyGain *ᵥ (P.C *ᵥ xk1 + v (k + 1) - P.C *ᵥ xPred)) =
      (1 - P.steadyGain * P.C) *ᵥ (xk1 - xPred) - P.steadyGain *ᵥ v (k + 1)
    have hy : P.C *ᵥ xk1 + v (k + 1) - P.C *ᵥ xPred = P.C *ᵥ (xk1 - xPred) + v (k + 1) := by
      rw [mulVec_sub]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hy, mulVec_add, sub_mulVec, one_mulVec, ← mulVec_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hmain, hdiff, mulVec_add, LinearPlant.errProp_def, mulVec_mulVec]

/-- Multi-step sensor error expansion: for any $K \le k$,
$\mathbf{e}^s_k = \mathbf{Z}^K \mathbf{e}^s_{k-K} + \sum_{i=1}^K \mathbf{Z}^{i-1}
(\mathbf{I} - \hat{\mathbf{K}}\mathbf{C})\mathbf{w}_{k-i} -
\sum_{i=1}^K \mathbf{Z}^{i-1} \hat{\mathbf{K}} \mathbf{v}_{k-i+1}$. -/
theorem sensorError_sub (x₀ xs₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) {k K : ℕ} (hKk : K ≤ k) :
    sensorError P x₀ xs₀ u w v k =
      (P.errProp ^ K) *ᵥ sensorError P x₀ xs₀ u w v (k - K) +
        ∑ i ∈ Finset.Icc 1 K, (P.errProp ^ (i - 1) * (1 - P.steadyGain * P.C)) *ᵥ w (k - i) -
        ∑ i ∈ Finset.Icc 1 K, (P.errProp ^ (i - 1) * P.steadyGain) *ᵥ v (k - i + 1) := by
  induction K generalizing k with
  | zero => simp
  | succ K ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have ih' := ih (k := m) (by omega)
    rw [sensorError_succ, ih', show m + 1 - (K + 1) = m - K by omega]
    rw [mulVec_sub, mulVec_add, mulVec_mulVec, ← pow_succ']
    have hsum1 : P.errProp *ᵥ ∑ i ∈ Finset.Icc 1 K,
        (P.errProp ^ (i - 1) * (1 - P.steadyGain * P.C)) *ᵥ w (m - i) =
        ∑ i ∈ Finset.Icc 1 K,
          (P.errProp ^ i * (1 - P.steadyGain * P.C)) *ᵥ w (m - i) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show i - 1 + 1 = i by omega]
    have hsum2 : P.errProp *ᵥ ∑ i ∈ Finset.Icc 1 K,
        (P.errProp ^ (i - 1) * P.steadyGain) *ᵥ v (m - i + 1) =
        ∑ i ∈ Finset.Icc 1 K,
          (P.errProp ^ i * P.steadyGain) *ᵥ v (m - i + 1) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show i - 1 + 1 = i by omega]
    have hshift1 : ∑ i ∈ Finset.Icc 1 (K + 1),
        (P.errProp ^ (i - 1) * (1 - P.steadyGain * P.C)) *ᵥ w (m + 1 - i) =
        (1 - P.steadyGain * P.C) *ᵥ w m +
          ∑ i ∈ Finset.Icc 1 K, (P.errProp ^ i * (1 - P.steadyGain * P.C)) *ᵥ w (m - i) := by
      rw [show Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) from by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (show (1 : ℕ) ∉ Finset.Icc 2 (K + 1) by simp)]
      simp only [Nat.sub_self, pow_zero, Matrix.one_mul, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩)
        (fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi
          rw [show m + 1 - i = m - (i - 1) by omega])
    have hshift2 : ∑ i ∈ Finset.Icc 1 (K + 1),
        (P.errProp ^ (i - 1) * P.steadyGain) *ᵥ v (m + 1 - i + 1) =
        P.steadyGain *ᵥ v (m + 1) +
          ∑ i ∈ Finset.Icc 1 K, (P.errProp ^ i * P.steadyGain) *ᵥ v (m - i + 1) := by
      rw [show Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) from by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (show (1 : ℕ) ∉ Finset.Icc 2 (K + 1) by simp)]
      simp only [Nat.sub_self, pow_zero, Matrix.one_mul, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩)
        (fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi
          rw [show m + 1 - i + 1 = m - (i - 1) + 1 by omega])
    rw [hsum1, hsum2, hshift1, hshift2]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

/-- Remote state estimate $\hat{\mathbf{x}}_k$ updated from received sensor packets
$\beta_k \in \{\mathrm{false}, \mathrm{true}\}$ with one-step delay. -/
noncomputable def remoteEstimate (x₀ xs₀ xhat₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β : ℕ → Bool) : ℕ → Fin P.n → ℝ
  | 0 => xhat₀
  | k + 1 =>
    if β k then
      P.A *ᵥ sensorEstimate P x₀ xs₀ u w v k + P.B *ᵥ u k
    else
      P.A *ᵥ remoteEstimate x₀ xs₀ xhat₀ u w v β k + P.B *ᵥ u k

@[simp, grind =]
lemma remoteEstimate_zero (x₀ xs₀ xhat₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β : ℕ → Bool) :
    remoteEstimate P x₀ xs₀ xhat₀ u w v β 0 = xhat₀ := by unfold remoteEstimate; rfl

@[simp, grind =]
lemma remoteEstimate_succ (x₀ xs₀ xhat₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β : ℕ → Bool) (k : ℕ) :
    remoteEstimate P x₀ xs₀ xhat₀ u w v β (k + 1) =
      if β k then P.A *ᵥ sensorEstimate P x₀ xs₀ u w v k + P.B *ᵥ u k
      else P.A *ᵥ remoteEstimate P x₀ xs₀ xhat₀ u w v β k + P.B *ᵥ u k := by
  conv_lhs => unfold remoteEstimate

/-- Remote estimation error $\mathbf{e}_k = \mathbf{x}_k - \hat{\mathbf{x}}_k$. -/
noncomputable def remoteError (x₀ xs₀ xhat₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β : ℕ → Bool) (k : ℕ) : Fin P.n → ℝ :=
  plantState P x₀ u w k - remoteEstimate P x₀ xs₀ xhat₀ u w v β k

lemma remoteError_def (x₀ xs₀ xhat₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β : ℕ → Bool) (k : ℕ) :
    remoteError P x₀ xs₀ xhat₀ u w v β k =
      plantState P x₀ u w k - remoteEstimate P x₀ xs₀ xhat₀ u w v β k := by
  unfold remoteError; rfl

/-- One-step recursion for the remote estimation error (`eq:error_update`). -/
theorem remoteError_succ (x₀ xs₀ xhat₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β : ℕ → Bool) (k : ℕ) :
    remoteError P x₀ xs₀ xhat₀ u w v β (k + 1) =
      if β k then P.A *ᵥ sensorError P x₀ xs₀ u w v k + w k
      else P.A *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β k + w k := by
  by_cases hβ : β k
  · simp only [remoteError_def, plantState_succ, remoteEstimate_succ, hβ, ↓reduceIte,
      sensorError_def, mulVec_sub]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  · simp only [remoteError_def, plantState_succ, remoteEstimate_succ, hβ, Bool.false_eq_true,
      ↓reduceIte, mulVec_sub]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Sensor AoI sequence $\tau_k$ (`eq:tau_update`), tracking elapsed slots since the latest
successful uplink reception. -/
def sensorAoi (τ₀ : ℕ) (β : ℕ → Bool) : ℕ → ℕ
  | 0 => τ₀
  | k + 1 => if β k then 1 else sensorAoi τ₀ β k + 1

@[simp, grind =]
lemma sensorAoi_zero (τ₀ : ℕ) (β : ℕ → Bool) : sensorAoi τ₀ β 0 = τ₀ := by
  unfold sensorAoi; rfl

@[simp, grind =]
lemma sensorAoi_succ (τ₀ : ℕ) (β : ℕ → Bool) (k : ℕ) :
    sensorAoi τ₀ β (k + 1) = if β k then 1 else sensorAoi τ₀ β k + 1 := by
  conv_lhs => unfold sensorAoi

/-- Relation between local and remote estimation error (`eq:error_local_remote`) whenever the
latest sensor reception occurred within the trajectory (i.e., `sensorAoi τ₀ β k ≤ k`). -/
theorem remoteError_eq (x₀ xs₀ xhat₀ : Fin P.n → ℝ) (u : ℕ → Fin P.m → ℝ)
    (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (τ₀ : ℕ) (β : ℕ → Bool)
    (hinit : τ₀ = 0 → remoteError P x₀ xs₀ xhat₀ u w v β 0 = sensorError P x₀ xs₀ u w v 0)
    {k : ℕ} (hk : sensorAoi τ₀ β k ≤ k) :
    remoteError P x₀ xs₀ xhat₀ u w v β k =
      (P.A ^ sensorAoi τ₀ β k) *ᵥ
          sensorError P x₀ xs₀ u w v (k - sensorAoi τ₀ β k) +
        ∑ j ∈ Finset.Icc 1 (sensorAoi τ₀ β k), (P.A ^ (j - 1)) *ᵥ w (k - j) := by
  induction k with
  | zero =>
    have h0 : sensorAoi τ₀ β 0 = 0 := by simpa using hk
    have hτ : τ₀ = 0 := by rwa [sensorAoi_zero] at h0
    rw [h0]
    simp [hinit hτ]
  | succ k ih =>
    by_cases hβ : β k
    · simp [remoteError_succ, hβ]
    · have hk' : sensorAoi τ₀ β k ≤ k := by
        simp only [sensorAoi_succ, hβ, Bool.false_eq_true, ↓reduceIte] at hk
        omega
      have ih' := ih hk'
      rw [remoteError_succ]
      simp only [sensorAoi_succ, hβ, Bool.false_eq_true, ↓reduceIte, ih']
      rw [mulVec_add, mulVec_mulVec, ← pow_succ', show k + 1 - (sensorAoi τ₀ β k + 1) =
        k - sensorAoi τ₀ β k by omega, Matrix.mulVec_sum]
      have hsum : ∑ j ∈ Finset.Icc 1 (sensorAoi τ₀ β k + 1),
          (P.A ^ (j - 1)) *ᵥ w (k + 1 - j) =
          w k + ∑ j ∈ Finset.Icc 1 (sensorAoi τ₀ β k), (P.A ^ j) *ᵥ w (k - j) := by
        rw [show Finset.Icc 1 (sensorAoi τ₀ β k + 1) =
            insert 1 (Finset.Icc 2 (sensorAoi τ₀ β k + 1)) from by
              ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.sum_insert (show (1 : ℕ) ∉ Finset.Icc 2 (sensorAoi τ₀ β k + 1) by simp)]
        simp only [Nat.sub_self, pow_zero, one_mulVec, Nat.add_sub_cancel]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
            by have := (Finset.mem_Icc.mp hm).2; omega⟩, by omega⟩)
          (fun j hj ↦ by
            simp only [Finset.mem_Icc] at hj
            rw [show k + 1 - j = k - (j - 1) by omega])
      rw [hsum]
      have hterm : ∑ j ∈ Finset.Icc 1 (sensorAoi τ₀ β k),
          P.A *ᵥ ((P.A ^ (j - 1)) *ᵥ w (k - j)) =
          ∑ j ∈ Finset.Icc 1 (sensorAoi τ₀ β k), (P.A ^ j) *ᵥ w (k - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [mulVec_mulVec, ← pow_succ', show j - 1 + 1 = j by omega]
      rw [hterm]
      ext i; simp only [Pi.add_apply]; ring

/-- Predictive deadbeat control sequence $\mathcal{C}_{i,k}$ (`eq:predictive_control`). -/
def predictiveCmd (xhat : Fin P.n → ℝ) (j : Fin P.v) : Fin P.m → ℝ :=
  (P.Ktilde * P.phi ^ (j : ℕ)) *ᵥ xhat

@[simp, grind =]
lemma predictiveCmd_apply (xhat : Fin P.n → ℝ) (j : Fin P.v) :
    predictiveCmd P xhat j = (P.Ktilde * P.phi ^ (j : ℕ)) *ᵥ xhat := by
  unfold predictiveCmd; rfl

/-- Actuator AoI sequence $\eta_k$ (`eq:eta_update`). -/
def actuatorAoi (η₀ : ℕ) (γ : ℕ → Bool) : ℕ → ℕ
  | 0 => if γ 0 then 1 else η₀
  | k + 1 => if γ (k + 1) then 1 else actuatorAoi η₀ γ k + 1

@[simp, grind =]
lemma actuatorAoi_zero (η₀ : ℕ) (γ : ℕ → Bool) :
    actuatorAoi η₀ γ 0 = if γ 0 then 1 else η₀ := by unfold actuatorAoi; rfl

@[simp, grind =]
lemma actuatorAoi_succ (η₀ : ℕ) (γ : ℕ → Bool) (k : ℕ) :
    actuatorAoi η₀ γ (k + 1) = if γ (k + 1) then 1 else actuatorAoi η₀ γ k + 1 := by
  conv_lhs => unfold actuatorAoi

/-- Shift operator on a length-$v_i$ actuator command buffer (`eq:U_seq`). -/
def shiftBuffer (buf : Fin P.v → Fin P.m → ℝ) : Fin P.v → Fin P.m → ℝ :=
  fun j ↦ if h : (j : ℕ) + 1 < P.v then buf ⟨j + 1, h⟩ else 0

@[simp, grind =]
lemma shiftBuffer_apply (buf : Fin P.v → Fin P.m → ℝ) (j : Fin P.v) :
    shiftBuffer P buf j = if h : (j : ℕ) + 1 < P.v then buf ⟨j + 1, h⟩ else 0 := by
  unfold shiftBuffer; rfl

/-- Length-$v_i$ actuator command buffer $\mathcal{U}_k$ (`eq:U_seq`). -/
def controlBuffer (buf₀ : Fin P.v → Fin P.m → ℝ) (xhat : ℕ → Fin P.n → ℝ)
    (γ : ℕ → Bool) : ℕ → Fin P.v → Fin P.m → ℝ
  | 0 => if γ 0 then predictiveCmd P (xhat 0) else shiftBuffer P buf₀
  | k + 1 => if γ (k + 1) then predictiveCmd P (xhat (k + 1)) else
      shiftBuffer P (controlBuffer buf₀ xhat γ k)

@[simp, grind =]
lemma controlBuffer_zero (buf₀ : Fin P.v → Fin P.m → ℝ) (xhat : ℕ → Fin P.n → ℝ)
    (γ : ℕ → Bool) :
    controlBuffer P buf₀ xhat γ 0 =
      if γ 0 then predictiveCmd P (xhat 0) else shiftBuffer P buf₀ := by
  unfold controlBuffer; rfl

@[simp, grind =]
lemma controlBuffer_succ (buf₀ : Fin P.v → Fin P.m → ℝ) (xhat : ℕ → Fin P.n → ℝ)
    (γ : ℕ → Bool) (k : ℕ) :
    controlBuffer P buf₀ xhat γ (k + 1) =
      if γ (k + 1) then predictiveCmd P (xhat (k + 1))
      else shiftBuffer P (controlBuffer P buf₀ xhat γ k) := by
  conv_lhs => unfold controlBuffer

/-- Applied control input $\mathbf{u}_k = \mathcal{U}_k^0$. -/
def appliedControl (buf₀ : Fin P.v → Fin P.m → ℝ) (xhat : ℕ → Fin P.n → ℝ)
    (γ : ℕ → Bool) (k : ℕ) : Fin P.m → ℝ :=
  controlBuffer P buf₀ xhat γ k ⟨0, P.hv⟩

@[simp, grind =]
lemma appliedControl_apply (buf₀ : Fin P.v → Fin P.m → ℝ) (xhat : ℕ → Fin P.n → ℝ)
    (γ : ℕ → Bool) (k : ℕ) :
    appliedControl P buf₀ xhat γ k = controlBuffer P buf₀ xhat γ k ⟨0, P.hv⟩ := by
  unfold appliedControl; rfl

private lemma controlBuffer_of_no_reception (buf₀ : Fin P.v → Fin P.m → ℝ)
    (xhat : ℕ → Fin P.n → ℝ) (γ : ℕ → Bool) {t d : ℕ}
    (ht : γ t = true) (hd : ∀ r, t < r → r ≤ t + d → γ r = false) :
    ∀ j : Fin P.v, controlBuffer P buf₀ xhat γ (t + d) j =
      if (j : ℕ) + d < P.v then
        (P.Ktilde * P.phi ^ ((j : ℕ) + d)) *ᵥ xhat t
      else 0 := by
  induction d with
  | zero =>
    intro j
    rcases t with _ | t
    · simp [ht]
    · simp [ht]
  | succ d ih =>
    intro j
    have hd' : ∀ r, t < r → r ≤ t + d → γ r = false :=
      fun r hr1 hr2 ↦ hd r hr1 (by omega)
    have hlast : γ (t + d + 1) = false := hd (t + d + 1) (by omega) (by omega)
    rw [show t + (d + 1) = (t + d) + 1 by omega, controlBuffer_succ]
    simp only [hlast, Bool.false_eq_true, ↓reduceIte, shiftBuffer_apply]
    split_ifs with hj1 hj2
    · have := ih hd' ⟨(j : ℕ) + 1, hj1⟩
      simpa [hj2, show (j : ℕ) + 1 + d = (j : ℕ) + (d + 1) by omega] using this
    · have := ih hd' ⟨(j : ℕ) + 1, hj1⟩
      have hnot : ¬ ((j : ℕ) + 1 + d < P.v) := by omega
      simp only [hnot, ↓reduceIte] at this
      exact this
    · exfalso; omega
    · rfl

private lemma actuatorAoi_add_of_no_rec (η₀ : ℕ) (γ : ℕ → Bool) {t d : ℕ}
    (ht : γ t = true) (hd : ∀ r, t < r → r ≤ t + d → γ r = false) :
    actuatorAoi η₀ γ (t + d) = d + 1 := by
  induction d with
  | zero =>
    rcases t with _ | t
    · simp [ht]
    · simp [ht]
  | succ d ih =>
    have hd' : ∀ r, t < r → r ≤ t + d → γ r = false :=
      fun r hr1 hr2 ↦ hd r hr1 (by omega)
    have hlast : γ (t + d + 1) = false := hd (t + d + 1) (by omega) (by omega)
    rw [show t + (d + 1) = (t + d) + 1 by omega, actuatorAoi_succ]
    simp only [hlast, Bool.false_eq_true, ↓reduceIte, ih hd']

private lemma exists_latest_rec_of_exists (γ : ℕ → Bool) {k : ℕ}
    (hrec : ∃ t ≤ k, γ t = true) :
    ∃ t ≤ k, γ t = true ∧ ∀ r, t < r → r ≤ k → γ r = false := by
  classical
  let S : Finset ℕ := (Finset.Icc 0 k).filter fun t ↦ γ t = true
  obtain ⟨t₀, ht₀k, ht₀⟩ := hrec
  have hS : S.Nonempty :=
    ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht₀k⟩, ht₀⟩⟩
  refine ⟨S.max' hS, ?_, ?_, ?_⟩
  · have hmem := Finset.max'_mem S hS
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  · intro r htr hrk
    by_contra htrue
    have hγ : γ r = true := Bool.eq_true_of_not_eq_false htrue
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrk⟩, hγ⟩
    have hle := Finset.le_max' S r hrS
    omega

/-- Sufficient condition ensuring a packet has arrived by time `k`: initial age `η₀ ≥ 2` and
`actuatorAoi η₀ γ k ≤ k + 1`. -/
lemma exists_rec_of_two_le_actuatorAoi (η₀ : ℕ) (γ : ℕ → Bool) {k : ℕ}
    (hη₀ : 2 ≤ η₀) (hk : actuatorAoi η₀ γ k ≤ k + 1) : ∃ t ≤ k, γ t = true := by
  by_contra hno
  push Not at hno
  have hval : ∀ m, (∀ t ≤ m, γ t = false) → actuatorAoi η₀ γ m = η₀ + m := by
    intro m hm
    induction m with
    | zero => simp [hm 0 le_rfl]
    | succ m ih =>
      rw [actuatorAoi_succ, hm (m + 1) le_rfl]
      simp [ih fun t ht ↦ hm t (by omega)]
      omega
  have := hval k fun t ht ↦ Bool.eq_false_iff.mpr (hno t ht)
  omega

/-- Explicit applied control formula (`eq:apply_u`) whenever at least one packet has arrived by
time `k`. When `actuatorAoi > v_i`, the deadbeat nilpotency `P.phi ^ P.v = 0` ensures both sides
vanish. -/
theorem appliedControl_eq (buf₀ : Fin P.v → Fin P.m → ℝ) (xhat : ℕ → Fin P.n → ℝ)
    (η₀ : ℕ) (γ : ℕ → Bool) {k : ℕ} (hrec : ∃ t ≤ k, γ t = true) :
    appliedControl P buf₀ xhat γ k =
      (P.Ktilde * P.phi ^ (actuatorAoi η₀ γ k - 1)) *ᵥ xhat (k + 1 - actuatorAoi η₀ γ k) := by
  obtain ⟨t, htk, ht, hno⟩ := exists_latest_rec_of_exists γ hrec
  let d : ℕ := k - t
  have htd : t + d = k := by omega
  have hno' : ∀ r, t < r → r ≤ t + d → γ r = false := by
    intro r h1 h2; exact hno r h1 (htd ▸ h2)
  have hη : actuatorAoi η₀ γ k = d + 1 := by
    rw [← htd]
    exact actuatorAoi_add_of_no_rec η₀ γ ht hno'
  have hbuf := controlBuffer_of_no_reception P buf₀ xhat γ ht hno' ⟨0, P.hv⟩
  rw [htd] at hbuf
  rw [appliedControl_apply, hbuf, hη,
    show d + 1 - 1 = d by omega, show k + 1 - (d + 1) = t by omega]
  simp only [zero_add]
  split_ifs with hd
  · rfl
  · have hnil : P.phi ^ d = 0 := P.phi_pow_eq_zero_of_le (by omega)
    rw [hnil, Matrix.mul_zero, zero_mulVec]

end SinglePlantDynamics

/-! ### Stochastic WNCS realization, Assumption 1, and Mean-Square Stability -/

/-- Index type for independent stochastic primitives of a `WncsNetwork`: initial state pairs
`Sum.inl ()`, process noises `w_{i,k}`, measurement noises `v_{i,k+1}`, uplink indicators
`chS_{m,i,k}`, and downlink indicators `chC_{m,i,k}`. -/
abbrev WncsShockIdx (N M : ℕ) : Type :=
  Unit ⊕ (Fin N × ℕ) ⊕ (Fin N × ℕ) ⊕ (Fin M × Fin N × ℕ) ⊕ (Fin M × Fin N × ℕ)

/-- Codomain for each index in `WncsShockIdx`. -/
abbrev WncsShockType (net : WncsNetwork) : WncsShockIdx net.N net.M → Type
  | Sum.inl () => (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ)
  | Sum.inr (Sum.inl (i, _)) => Fin (net.plants i).n → ℝ
  | Sum.inr (Sum.inr (Sum.inl (i, _))) => Fin (net.plants i).p → ℝ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => Bool
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => Bool

instance (net : WncsNetwork) : ∀ idx, MeasurableSpace (WncsShockType net idx)
  | Sum.inl () => inferInstance
  | Sum.inr (Sum.inl _) => inferInstance
  | Sum.inr (Sum.inr (Sum.inl _)) => inferInstance
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => inferInstance
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => inferInstance

/-- Genuine probability space realization of all stochastic shocks and Bernoulli packet channels
for a `WncsNetwork`. -/
structure WncsRealization (net : WncsNetwork) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) where
  /-- Initial plant state $\mathbf{x}_{i,0}$. -/
  x0 : (i : Fin net.N) → Ω → Fin (net.plants i).n → ℝ
  /-- Initial smart-sensor estimation error $\mathbf{e}^s_{i,0}$. -/
  es0 : (i : Fin net.N) → Ω → Fin (net.plants i).n → ℝ
  /-- Process disturbances $\mathbf{w}_{i,k}$. -/
  w : (i : Fin net.N) → ℕ → Ω → Fin (net.plants i).n → ℝ
  /-- Measurement noises $\mathbf{v}_{i,k}$. -/
  v : (i : Fin net.N) → ℕ → Ω → Fin (net.plants i).p → ℝ
  /-- Independent Bernoulli uplink channel indicator on frequency `m`, plant `i`, slot `k`. -/
  chS : Fin net.M → Fin net.N → ℕ → Ω → Bool
  /-- Independent Bernoulli downlink channel indicator on frequency `m`, plant `i`, slot `k`. -/
  chC : Fin net.M → Fin net.N → ℕ → Ω → Bool
  /-- `P` is a probability measure. -/
  hProb : IsProbabilityMeasure P
  /-- Measurability of initial states. -/
  hx0_meas : ∀ i, Measurable (x0 i)
  /-- Measurability of initial sensor errors. -/
  hes0_meas : ∀ i, Measurable (es0 i)
  /-- Stationary Kalman initial error $L^2$ moments. -/
  hes0_L2 : ∀ i j, MemLp (fun ω ↦ es0 i ω j) 2 P
  /-- Zero mean of initial smart-sensor estimation error. -/
  hes0_mean : ∀ i, ProbabilityTheory.vecMean P (es0 i) = 0
  /-- Stationary covariance $\hat{\mathbf{P}}^s_i$ of initial sensor error. -/
  hes0_cov : ∀ i, ProbabilityTheory.vecCov P (es0 i) = (net.plants i).steadyErrCov
  /-- Gaussian process disturbances $\mathbf{w}_{i,k} \sim \mathcal{N}(0, \mathbf{Q}_i^w)$. -/
  hw_gauss : ∀ i k, HasLaw (fun ω ↦ WithLp.toLp 2 (w i k ω))
    (ProbabilityTheory.multivariateGaussian 0 (net.plants i).Qw) P
  /-- Gaussian law of measurement noises $\mathbf{v}_{i,k} \sim \mathcal{N}(0, \mathbf{Q}_i^v)$. -/
  hv_gauss : ∀ i k, HasLaw (fun ω ↦ WithLp.toLp 2 (v i k ω))
    (ProbabilityTheory.multivariateGaussian 0 (net.plants i).Qv) P
  /-- Measurability of uplink channel outcomes. -/
  hchS_meas : ∀ m i k, Measurable (chS m i k)
  /-- Uplink success probability $\mathbb{P}(U^s_{m,i,k} = \mathrm{true}) = \xi^s_{m,i}$. -/
  hchS_prob : ∀ m i k, P {ω | chS m i k ω = true} = ENNReal.ofReal (net.xiS m i)
  /-- Measurability of downlink channel outcomes. -/
  hchC_meas : ∀ m i k, Measurable (chC m i k)
  /-- Downlink success probability $\mathbb{P}(U^c_{m,i,k} = \mathrm{true}) = \xi^c_{m,i}$. -/
  hchC_prob : ∀ m i k, P {ω | chC m i k ω = true} = ENNReal.ofReal (net.xiC m i)
  /-- Joint mutual independence of initial data, process noises, measurement noises `v_{i,k+1}`,
  and channel realizations. -/
  hIndep : iIndepFun (β := WncsShockType net) (fun idx : WncsShockIdx net.N net.M ↦
    match idx with
    | Sum.inl () => fun ω i ↦ (x0 i ω, es0 i ω)
    | Sum.inr (Sum.inl (i, k)) => w i k
    | Sum.inr (Sum.inr (Sum.inl (i, k))) => v i (k + 1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k)))) => chS m i k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k)))) => chC m i k) P

/-- **Assumption 1** (`Manuscript.tex:366–369`): each plant's initial state has finite expected
quadratic norm $\mathbb{E}[\mathbf{x}_{i,0}^\top \mathbf{x}_{i,0}] < \infty$. -/
def HasBoundedInitEnergy {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) : Prop :=
  ∀ (i : Fin net.N) (j : Fin (net.plants i).n), MemLp (fun ω ↦ R.x0 i ω j) 2 P

lemma hasBoundedInitEnergy_iff_integrable_dotProduct {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P) :
    HasBoundedInitEnergy R ↔
      ∀ i : Fin net.N, Integrable (fun ω ↦ R.x0 i ω ⬝ᵥ R.x0 i ω) P := by
  have := R.hProb
  constructor
  · intro h i
    simp only [dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (h i j).integrable_mul (h i j)
  · intro h i j
    have hm : AEStronglyMeasurable (fun ω ↦ R.x0 i ω j) P :=
      ((continuous_apply j).measurable.comp (R.hx0_meas i)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    refine (h i).mono' (hm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    simp only [dotProduct]
    exact Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (R.x0 i ω j')) (Finset.mem_univ j)

/-- **Definition 1** (Eq. (12), Mean-Square Stability, `Manuscript.tex:372–379`):
$\limsup_{K \to \infty} \frac{1}{K} \sum_{k=1}^K \mathbb{E}[\mathbf{x}_{i,k}^\top \mathbf{x}_{i,k}]
< \infty$ for every plant $i = 1, \dots, N$. -/
def IsMeanSquareStable {N : ℕ} (n : Fin N → ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : (i : Fin N) → ℕ → Ω → Fin (n i) → ℝ) : Prop :=
  ∀ i : Fin N,
    (∀ k : ℕ, Integrable (fun ω ↦ x i k ω ⬝ᵥ x i k ω) P) ∧
    Filter.limsup (fun K : ℕ ↦
      (((K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, x i k ω ⬝ᵥ x i k ω ∂P : ℝ) : EReal))
      Filter.atTop < ⊤

/-- Characterization of `IsMeanSquareStable` by a uniform Cesàro second-moment bound. -/
theorem isMeanSquareStable_iff_exists_bound {N : ℕ} (n : Fin N → ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (x : (i : Fin N) → ℕ → Ω → Fin (n i) → ℝ) :
    IsMeanSquareStable n P x ↔
      ∀ i : Fin N,
        (∀ k : ℕ, Integrable (fun ω ↦ x i k ω ⬝ᵥ x i k ω) P) ∧
        ∃ C : ℝ, ∀ K : ℕ, 1 ≤ K →
          (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, x i k ω ⬝ᵥ x i k ω ∂P ≤ C := by
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ ?_
  let f : ℕ → ℝ := fun K ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, x i k ω ⬝ᵥ x i k ω ∂P
  have hf_nn : ∀ K, 0 ≤ f K := fun K ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ dotProduct_self_star_nonneg _)
  constructor
  · intro hlt
    rw [Filter.limsup_eq, sInf_lt_iff] at hlt
    obtain ⟨B, hB_ev, hB_lt⟩ := hlt
    cases B using EReal.rec with
    | bot =>
      exfalso
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hB_ev
      have h0 : (0 : EReal) ≤ (f K₀ : EReal) := EReal.coe_nonneg.mpr (hf_nn K₀)
      have hbot := h0.trans (hK₀ K₀ le_rfl)
      exact absurd hbot (by decide)
    | top => exact absurd hB_lt (lt_irrefl _)
    | coe b =>
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hB_ev
      let S := (Finset.Icc 1 (max K₀ 1)).image f
      have hS : S.Nonempty :=
        ⟨f 1, Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩)⟩
      refine ⟨max b (S.max' hS), fun K hK ↦ ?_⟩
      by_cases hKK₀ : K₀ ≤ K
      · exact (EReal.coe_le_coe_iff.mp (hK₀ K hKK₀)).trans (le_max_left _ _)
      · have hKmem : K ∈ Finset.Icc 1 (max K₀ 1) :=
          Finset.mem_Icc.mpr ⟨hK, le_trans (le_of_not_ge hKK₀) (le_max_left _ _)⟩
        exact (Finset.le_max' S (f K) (Finset.mem_image_of_mem f hKmem)).trans (le_max_right _ _)
  · rintro ⟨C, hC⟩
    have hle : Filter.limsup (fun K : ℕ ↦ (f K : EReal)) Filter.atTop ≤ (C : EReal) := by
      refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun _ ↦ bot_le)) ?_
      refine Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ EReal.coe_le_coe_iff.mpr (hC K hK)⟩
    exact hle.trans_lt (EReal.coe_lt_top C)

end Papers.arxiv_2109_12562

