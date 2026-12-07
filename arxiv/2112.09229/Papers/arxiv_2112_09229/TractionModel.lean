module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Hafiz Malik, Masoud
   Abbaszadeh, "Generation of Wheel Lockup Attacks on Nonlinear Dynamics of Vehicle Traction",
   arXiv:2112.09229 (v1), https://arxiv.org/abs/2112.09229. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Single-Wheel Vehicle Traction Dynamical Model

Formalization of the quarter-car longitudinal braking dynamics, slip coordinate transformation,
disturbance and friction assumptions, attacker *a priori* model, and brake actuator delay response
from Mohammadi, Malik, and Abbaszadeh, *Generation of Wheel Lockup Attacks on Nonlinear Dynamics
of Vehicle Traction* (`arXiv:2112.09229v2`, Sections 3–4).

## Main declarations

- **Quarter-car parameters & states**: `QuarterCarParams`, `effectiveGravity`,
  `effectiveGravity_pos`, `QuarterCarParams.inertiaRatio`, `QuarterCarParams.inertiaRatio_pos`,
  `TractionState`, `SlipState`.
- **Domains, slip, and lockup manifold**: `brakingDomainOmega`, `brakingDomain`,
  `lockupManifold`, `lockupError`, `longitudinalSlip`,
  `longitudinalSlip_eq_of_mem_brakingDomainOmega`,
  `longitudinalSlip_eq_one_sub_of_mem_brakingDomainOmega`,
  `longitudinalSlip_mem_Icc_of_mem_brakingDomainOmega`, `omegaToSlip`, `slipToOmega`,
  `omegaToSlip_mem_brakingDomain`, `slipToOmega_mem_brakingDomainOmega`,
  `slipToOmega_omegaToSlip`, `omegaToSlip_slipToOmega`, `lockupManifold_subset_brakingDomain`,
  `mem_lockupManifold_iff`.
- **Traction ODEs & coordinate transformation**: `dimlessTorque`, `dimlessTorqueDist`,
  `dimlessForceDist`, `HasUniformDistBounds`, `hasUniformDistBounds_iff_slip`, `speedDeriv`,
  `omegaDeriv`, `slipDeriv`, `hasDerivAt_slip_of_tractionDyn1`.
- **Continuous friction bounds on `[0, 1]`**: `frictionMax`, `frictionMin`, `frictionAbsMax`,
  `exists_isMaxOn_friction`, `exists_isMinOn_friction`, `exists_frictionMax_eq`,
  `exists_frictionMin_eq`, `le_frictionMax_of_mem_Icc`, `frictionMin_le_of_mem_Icc`,
  `abs_le_frictionAbsMax_of_mem_Icc`, `frictionAbsMax_eq_frictionMax_of_nonneg`.
- **Attacker *a priori* model & actuator response**: `approxSpeedDeriv`, `approxSlipDeriv`,
  `IsActuatorDelayResponse`, `IsIdealActuator`, `IsActuatorDelayResponse.mul_deriv_eq`.
- **Benchmark & non-vacuity witnesses**: `benchmarkQuarterCarParams`,
  `benchmarkQuarterCarParams_inertiaRatio`, `benchmark_brakingState_mem`,
  `benchmark_lockupState_mem`, `exists_isActuatorDelayResponse_nonconst`.

## Source correspondence

From `arXiv:2112.09229v2`:
- `section/dynmodel.tex`:
  - `\eqref{eq:tractionDyn1}`: `QuarterCarParams`, `TractionState`, `speedDeriv`, `omegaDeriv`.
  - `\eqref{eq:slipDefn}`, `\eqref{eq:Db}`: `brakingDomainOmega`, `brakingDomain`,
    `longitudinalSlip`, `omegaToSlip`, `slipToOmega`.
  - `\eqref{eq:distBound}` & `\label{rem:mu}`: `HasUniformDistBounds`, `frictionMax`,
    `frictionMin`, `frictionAbsMax`.
  - `\eqref{eq:tractionDyn2}`: `QuarterCarParams.inertiaRatio`, `dimlessTorque`,
    `dimlessTorqueDist`, `dimlessForceDist`, `slipDeriv`, `hasDerivAt_slip_of_tractionDyn1`.
  - `\eqref{eq:lockupManifold}`: `lockupManifold`.
- `section/AttackPolicy.tex` & `section/AttackDesign.tex`:
  - `\eqref{eq:tractionDyn2approx}`: `approxSpeedDeriv`, `approxSlipDeriv`.
  - `\eqref{eq:torqueResp}`: `IsActuatorDelayResponse`, `IsIdealActuator`.
  - `\eqref{eq:eL}`: `lockupError`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_09229

open Filter Set
open scoped Topology

/-! ### 1. Quarter-car physical parameters and states -/

/-- Effective gravitational acceleration along a road of slope $\alpha$:
$g_\alpha = g \cos(\alpha)$. -/
noncomputable def effectiveGravity (g alpha : ℝ) : ℝ :=
  g * Real.cos alpha

@[simp]
lemma effectiveGravity_def (g alpha : ℝ) :
    effectiveGravity g alpha = g * Real.cos alpha :=
  rfl

lemma effectiveGravity_pos {g alpha : ℝ} (hg : 0 < g) (hcos : 0 < Real.cos alpha) :
    0 < effectiveGravity g alpha :=
  mul_pos hg hcos

/-- Physical parameters of a single-wheel quarter-car braking model: quarter-car mass $M$,
wheel radius $r$, wheel rotational inertia $J$, and effective road-slope gravity $g_\alpha$. -/
@[ext]
structure QuarterCarParams where
  /-- Quarter-car mass $M > 0$. -/
  M : ℝ
  /-- Wheel radius $r > 0$. -/
  r : ℝ
  /-- Wheel rotational inertia $J > 0$. -/
  J : ℝ
  /-- Effective gravitational acceleration $g_\alpha = g \cos(\alpha) > 0$. -/
  gAlpha : ℝ
  /-- Positivity of quarter-car mass. -/
  hM : 0 < M
  /-- Positivity of wheel radius. -/
  hr : 0 < r
  /-- Positivity of wheel rotational inertia. -/
  hJ : 0 < J
  /-- Positivity of effective gravitational acceleration. -/
  hgAlpha : 0 < gAlpha

lemma QuarterCarParams.M_ne_zero (p : QuarterCarParams) : p.M ≠ 0 :=
  p.hM.ne'

lemma QuarterCarParams.r_ne_zero (p : QuarterCarParams) : p.r ≠ 0 :=
  p.hr.ne'

lemma QuarterCarParams.J_ne_zero (p : QuarterCarParams) : p.J ≠ 0 :=
  p.hJ.ne'

lemma QuarterCarParams.gAlpha_ne_zero (p : QuarterCarParams) : p.gAlpha ≠ 0 :=
  p.hgAlpha.ne'

/-- Dimensionless ratio of quarter-car inertia to wheel inertia:
$\nu = \frac{M r^2}{J}$. -/
noncomputable def QuarterCarParams.inertiaRatio (p : QuarterCarParams) : ℝ :=
  p.M * p.r ^ 2 / p.J

@[simp]
lemma QuarterCarParams.inertiaRatio_def (p : QuarterCarParams) :
    p.inertiaRatio = p.M * p.r ^ 2 / p.J :=
  rfl

lemma QuarterCarParams.inertiaRatio_pos (p : QuarterCarParams) :
    0 < p.inertiaRatio :=
  div_pos (mul_pos p.hM (sq_pos_of_pos p.hr)) p.hJ

/-- Quarter-car longitudinal state $(v, \omega)$ consisting of forward vehicle speed $v$ and
wheel angular velocity $\omega$. -/
@[ext]
structure TractionState where
  /-- Forward vehicle speed $v$. -/
  v : ℝ
  /-- Wheel rotational speed $\omega$. -/
  omega : ℝ

/-- Quarter-car longitudinal state $(v, \lambda)$ consisting of forward vehicle speed $v$ and
longitudinal wheel slip $\lambda$. -/
@[ext]
structure SlipState where
  /-- Forward vehicle speed $v$. -/
  v : ℝ
  /-- Longitudinal wheel slip $\lambda$. -/
  slip : ℝ

/-! ### 2. Braking domains, longitudinal slip, and lockup manifold -/

/-- Braking state domain $\mathcal{D}_b = \{(v, \omega) \mid v > 0,\; 0 \le r\omega \le v\}$
in $(v, \omega)$ coordinates for wheel radius $r$. -/
def brakingDomainOmega (r : ℝ) : Set TractionState :=
  {s | 0 < s.v ∧ 0 ≤ r * s.omega ∧ r * s.omega ≤ s.v}

@[simp]
lemma mem_brakingDomainOmega_iff (r : ℝ) (s : TractionState) :
    s ∈ brakingDomainOmega r ↔ 0 < s.v ∧ 0 ≤ r * s.omega ∧ r * s.omega ≤ s.v :=
  Iff.rfl

/-- Braking state domain $\mathcal{D}_b = \{(v, \lambda) \mid v > 0,\; \lambda \in [0, 1]\}$
in $(v, \lambda)$ coordinates. -/
def brakingDomain : Set SlipState :=
  {s | 0 < s.v ∧ s.slip ∈ Set.Icc 0 1}

@[simp]
lemma mem_brakingDomain_iff (s : SlipState) :
    s ∈ brakingDomain ↔ 0 < s.v ∧ s.slip ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Wheel lockup manifold $\mathcal{W}_b^L = \{(v, \lambda) \mid v > 0,\; \lambda = 1\}$. -/
def lockupManifold : Set SlipState :=
  {s | 0 < s.v ∧ s.slip = 1}

@[simp]
lemma mem_lockupManifold_iff (s : SlipState) :
    s ∈ lockupManifold ↔ 0 < s.v ∧ s.slip = 1 :=
  Iff.rfl

lemma lockupManifold_subset_brakingDomain : lockupManifold ⊆ brakingDomain := by
  intro s hs
  rw [mem_lockupManifold_iff] at hs
  rw [mem_brakingDomain_iff]
  exact ⟨hs.1, hs.2.symm ▸ right_mem_Icc.mpr zero_le_one⟩

/-- Wheel lockup error $e_L = \lambda - 1$. -/
def lockupError (slip : ℝ) : ℝ :=
  slip - 1

@[simp]
lemma lockupError_def (slip : ℝ) : lockupError slip = slip - 1 :=
  rfl

lemma lockupError_eq_zero_iff (slip : ℝ) : lockupError slip = 0 ↔ slip = 1 :=
  sub_eq_zero

lemma mem_lockupManifold_iff_lockupError (s : SlipState) :
    s ∈ lockupManifold ↔ 0 < s.v ∧ lockupError s.slip = 0 := by
  rw [mem_lockupManifold_iff, lockupError_eq_zero_iff]

lemma abs_lockupError_le_one_of_mem_Icc {slip : ℝ} (h : slip ∈ Set.Icc (0 : ℝ) 1) :
    |lockupError slip| ≤ 1 := by
  rw [lockupError_def, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- Longitudinal wheel slip $\lambda = \frac{v - r\omega}{\max(v, r\omega)}$. -/
noncomputable def longitudinalSlip (r v omega : ℝ) : ℝ :=
  (v - r * omega) / max v (r * omega)

@[simp]
lemma longitudinalSlip_def (r v omega : ℝ) :
    longitudinalSlip r v omega = (v - r * omega) / max v (r * omega) :=
  rfl

lemma longitudinalSlip_eq_of_mem_brakingDomainOmega {r : ℝ} {s : TractionState}
    (hs : s ∈ brakingDomainOmega r) :
    longitudinalSlip r s.v s.omega = (s.v - r * s.omega) / s.v := by
  rw [longitudinalSlip_def, max_eq_left hs.2.2]

lemma longitudinalSlip_eq_one_sub_of_mem_brakingDomainOmega {r : ℝ} {s : TractionState}
    (hs : s ∈ brakingDomainOmega r) :
    longitudinalSlip r s.v s.omega = 1 - r * s.omega / s.v := by
  rw [longitudinalSlip_eq_of_mem_brakingDomainOmega hs, sub_div, div_self hs.1.ne']

lemma longitudinalSlip_mem_Icc_of_mem_brakingDomainOmega {r : ℝ} {s : TractionState}
    (hs : s ∈ brakingDomainOmega r) :
    longitudinalSlip r s.v s.omega ∈ Set.Icc 0 1 := by
  rw [longitudinalSlip_eq_of_mem_brakingDomainOmega hs, Set.mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr hs.2.2) hs.1.le,
    (div_le_one hs.1).mpr (sub_le_self s.v hs.2.1)⟩

/-- Coordinate transformation $(v, \omega) \mapsto (v, \lambda)$ mapping speed and wheel
angular velocity states to speed and longitudinal slip states. -/
noncomputable def omegaToSlip (r : ℝ) (s : TractionState) : SlipState :=
  ⟨s.v, longitudinalSlip r s.v s.omega⟩

@[simp]
lemma omegaToSlip_v (r : ℝ) (s : TractionState) : (omegaToSlip r s).v = s.v :=
  rfl

@[simp]
lemma omegaToSlip_slip (r : ℝ) (s : TractionState) :
    (omegaToSlip r s).slip = longitudinalSlip r s.v s.omega :=
  rfl

/-- Inverse coordinate transformation $(v, \lambda) \mapsto (v, \frac{v(1 - \lambda)}{r})$
mapping speed and longitudinal slip states to speed and wheel angular velocity states for
wheel radius $r$. -/
noncomputable def slipToOmega (r : ℝ) (s : SlipState) : TractionState :=
  ⟨s.v, s.v * (1 - s.slip) / r⟩

@[simp]
lemma slipToOmega_v (r : ℝ) (s : SlipState) : (slipToOmega r s).v = s.v :=
  rfl

@[simp]
lemma slipToOmega_omega (r : ℝ) (s : SlipState) :
    (slipToOmega r s).omega = s.v * (1 - s.slip) / r :=
  rfl

lemma omegaToSlip_mem_brakingDomain {r : ℝ} {s : TractionState}
    (hs : s ∈ brakingDomainOmega r) :
    omegaToSlip r s ∈ brakingDomain :=
  ⟨hs.1, longitudinalSlip_mem_Icc_of_mem_brakingDomainOmega hs⟩

lemma slipToOmega_mem_brakingDomainOmega {r : ℝ} (hr : 0 < r) {s : SlipState}
    (hs : s ∈ brakingDomain) :
    slipToOmega r s ∈ brakingDomainOmega r := by
  refine ⟨hs.1, ?_, ?_⟩
  · simp only [slipToOmega_omega, mul_div_cancel₀ _ hr.ne']
    exact mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.2)
  · simp only [slipToOmega_v, slipToOmega_omega, mul_div_cancel₀ _ hr.ne']
    exact mul_le_of_le_one_right hs.1.le (sub_le_self 1 hs.2.1)

lemma slipToOmega_omegaToSlip {r : ℝ} (hr : 0 < r) {s : TractionState}
    (hs : s ∈ brakingDomainOmega r) :
    slipToOmega r (omegaToSlip r s) = s := by
  ext
  · rfl
  · simp only [slipToOmega_omega, omegaToSlip_v, omegaToSlip_slip,
      longitudinalSlip_eq_one_sub_of_mem_brakingDomainOmega hs]
    field_simp [hs.1.ne', hr.ne']
    ring

lemma omegaToSlip_slipToOmega {r : ℝ} (hr : 0 < r) {s : SlipState}
    (hs : s ∈ brakingDomain) :
    omegaToSlip r (slipToOmega r s) = s := by
  have hmem : slipToOmega r s ∈ brakingDomainOmega r :=
    slipToOmega_mem_brakingDomainOmega hr hs
  ext
  · rfl
  · rw [omegaToSlip_slip, longitudinalSlip_eq_one_sub_of_mem_brakingDomainOmega hmem,
      slipToOmega_v, slipToOmega_omega]
    field_simp [hs.1.ne', hr.ne']
    ring

/-! ### 3. Quarter-car traction dynamics and coordinate transformation -/

/-- Dimensionless braking torque input $\Upsilon_a = \frac{r}{J g_\alpha} T_a$. -/
noncomputable def dimlessTorque (p : QuarterCarParams) (Ta : ℝ) : ℝ :=
  p.r / (p.J * p.gAlpha) * Ta

@[simp]
lemma dimlessTorque_def (p : QuarterCarParams) (Ta : ℝ) :
    dimlessTorque p Ta = p.r / (p.J * p.gAlpha) * Ta :=
  rfl

/-- Dimensionless wheel torque disturbance
$\Upsilon_{\Delta, w} = \frac{r}{J g_\alpha} \Delta_w$. -/
noncomputable def dimlessTorqueDist (p : QuarterCarParams) (dw : ℝ) : ℝ :=
  p.r / (p.J * p.gAlpha) * dw

@[simp]
lemma dimlessTorqueDist_def (p : QuarterCarParams) (dw : ℝ) :
    dimlessTorqueDist p dw = p.r / (p.J * p.gAlpha) * dw :=
  rfl

/-- Dimensionless longitudinal force disturbance
$\Upsilon_{\Delta, v} = \frac{\Delta_v}{M g_\alpha}$. -/
noncomputable def dimlessForceDist (p : QuarterCarParams) (dv : ℝ) : ℝ :=
  dv / (p.M * p.gAlpha)

@[simp]
lemma dimlessForceDist_def (p : QuarterCarParams) (dv : ℝ) :
    dimlessForceDist p dv = dv / (p.M * p.gAlpha) :=
  rfl

/-- Uniform boundedness of unmodeled force disturbance $\Delta_v(t, v)$ and torque disturbance
$\Delta_w(t, \omega)$ on the braking domain $\mathcal{D}_b$. -/
def HasUniformDistBounds (dv dw : ℝ → ℝ → ℝ) (dvBar dwBar r : ℝ) : Prop :=
  ∀ t v omega, ⟨v, omega⟩ ∈ brakingDomainOmega r →
    |dv t v| ≤ dvBar ∧ |dw t omega| ≤ dwBar

@[simp]
lemma hasUniformDistBounds_def (dv dw : ℝ → ℝ → ℝ) (dvBar dwBar r : ℝ) :
    HasUniformDistBounds dv dw dvBar dwBar r ↔
      ∀ t v omega, ⟨v, omega⟩ ∈ brakingDomainOmega r →
        |dv t v| ≤ dvBar ∧ |dw t omega| ≤ dwBar :=
  Iff.rfl

lemma hasUniformDistBounds_iff_slip {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar r : ℝ} (hr : 0 < r) :
    HasUniformDistBounds dv dw dvBar dwBar r ↔
      ∀ t (s : SlipState), s ∈ brakingDomain →
        |dv t s.v| ≤ dvBar ∧ |dw t (slipToOmega r s).omega| ≤ dwBar := by
  refine ⟨fun h t s hs ↦ h t s.v (slipToOmega r s).omega
    (slipToOmega_mem_brakingDomainOmega hr hs), fun h t v omega hmem ↦ ?_⟩
  have hs : omegaToSlip r ⟨v, omega⟩ ∈ brakingDomain :=
    omegaToSlip_mem_brakingDomain hmem
  have hinv : slipToOmega r (omegaToSlip r ⟨v, omega⟩) = ⟨v, omega⟩ :=
    slipToOmega_omegaToSlip hr hmem
  have hbound := h t (omegaToSlip r ⟨v, omega⟩) hs
  rwa [omegaToSlip_v, hinv] at hbound

lemma HasUniformDistBounds.abs_dimlessForceDist_le {dv dw : ℝ → ℝ → ℝ}
    {dvBar dwBar : ℝ} (p : QuarterCarParams)
    (h : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {t v omega : ℝ} (hmem : ⟨v, omega⟩ ∈ brakingDomainOmega p.r) :
    |dimlessForceDist p (dv t v)| ≤ dvBar / (p.M * p.gAlpha) := by
  have hpos : 0 < p.M * p.gAlpha := mul_pos p.hM p.hgAlpha
  rw [dimlessForceDist_def, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (h t v omega hmem).1 hpos.le

lemma HasUniformDistBounds.abs_dimlessTorqueDist_le {dv dw : ℝ → ℝ → ℝ}
    {dvBar dwBar : ℝ} (p : QuarterCarParams)
    (h : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {t v omega : ℝ} (hmem : ⟨v, omega⟩ ∈ brakingDomainOmega p.r) :
    |dimlessTorqueDist p (dw t omega)| ≤ p.r / (p.J * p.gAlpha) * dwBar := by
  have hpos : 0 ≤ p.r / (p.J * p.gAlpha) :=
    div_nonneg p.hr.le (mul_pos p.hJ p.hgAlpha).le
  rw [dimlessTorqueDist_def, abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (h t v omega hmem).2 hpos

/-- Vehicle longitudinal speed derivative
$\dot{v} = -g_\alpha \mu(\lambda) - \frac{\Delta_v(t, v)}{M}$. -/
noncomputable def speedDeriv (p : QuarterCarParams) (mu : ℝ → ℝ)
    (dv : ℝ → ℝ → ℝ) (t v slip : ℝ) : ℝ :=
  -p.gAlpha * mu slip - dv t v / p.M

@[simp]
lemma speedDeriv_def (p : QuarterCarParams) (mu : ℝ → ℝ) (dv : ℝ → ℝ → ℝ) (t v slip : ℝ) :
    speedDeriv p mu dv t v slip = -p.gAlpha * mu slip - dv t v / p.M :=
  rfl

/-- Wheel rotational speed derivative
$\dot{\omega} = \frac{M g_\alpha r}{J} \mu(\lambda) - \frac{T_a}{J} -
\frac{\Delta_w(t, \omega)}{J}$. -/
noncomputable def omegaDeriv (p : QuarterCarParams) (mu : ℝ → ℝ) (dw : ℝ → ℝ → ℝ)
    (Ta t v omega : ℝ) : ℝ :=
  (p.M * p.gAlpha * p.r / p.J) * mu (longitudinalSlip p.r v omega) -
    Ta / p.J - dw t omega / p.J

@[simp]
lemma omegaDeriv_def (p : QuarterCarParams) (mu : ℝ → ℝ) (dw : ℝ → ℝ → ℝ)
    (Ta t v omega : ℝ) :
    omegaDeriv p mu dw Ta t v omega =
      (p.M * p.gAlpha * p.r / p.J) * mu (longitudinalSlip p.r v omega) -
        Ta / p.J - dw t omega / p.J :=
  rfl

/-- Longitudinal slip derivative in $(v, \lambda)$ coordinates:
$\dot{\lambda} = \frac{g_\alpha}{v} \{ (\lambda - 1 - \nu) \mu(\lambda) + \Upsilon_a +
\Upsilon_{\Delta, w} + (\lambda - 1) \Upsilon_{\Delta, v} \}$. -/
noncomputable def slipDeriv (p : QuarterCarParams) (mu : ℝ → ℝ) (dv dw : ℝ → ℝ → ℝ)
    (upsilonA t v slip : ℝ) : ℝ :=
  (p.gAlpha / v) *
    ((slip - 1 - p.inertiaRatio) * mu slip + upsilonA +
      dimlessTorqueDist p (dw t (v * (1 - slip) / p.r)) +
      (slip - 1) * dimlessForceDist p (dv t v))

@[simp]
lemma slipDeriv_def (p : QuarterCarParams) (mu : ℝ → ℝ) (dv dw : ℝ → ℝ → ℝ)
    (upsilonA t v slip : ℝ) :
    slipDeriv p mu dv dw upsilonA t v slip =
      (p.gAlpha / v) *
        ((slip - 1 - p.inertiaRatio) * mu slip + upsilonA +
          dimlessTorqueDist p (dw t (v * (1 - slip) / p.r)) +
          (slip - 1) * dimlessForceDist p (dv t v)) :=
  rfl

/-- Coordinate transformation theorem on the interior of $\mathcal{D}_b$: if $(v(s), \omega(s))$
satisfies the quarter-car traction ODEs at time $t$ with $v(t) > 0$ and $r \omega(t) < v(t)$,
then $\lambda(s) = \frac{v(s) - r \omega(s)}{\max(v(s), r \omega(s))}$ is differentiable at $t$
and satisfies the transformed slip ODE. -/
theorem hasDerivAt_slip_of_tractionDyn1
    {p : QuarterCarParams} {mu : ℝ → ℝ} {dv dw : ℝ → ℝ → ℝ}
    {Ta v omega : ℝ → ℝ} {t : ℝ}
    (hv_pos : 0 < v t) (hrw_lt : p.r * omega t < v t)
    (hv : HasDerivAt v
      (speedDeriv p mu dv t (v t) (longitudinalSlip p.r (v t) (omega t))) t)
    (homega : HasDerivAt omega (omegaDeriv p mu dw (Ta t) t (v t) (omega t)) t) :
    HasDerivAt (fun s ↦ longitudinalSlip p.r (v s) (omega s))
      (slipDeriv p mu dv dw (dimlessTorque p (Ta t)) t (v t)
        (longitudinalSlip p.r (v t) (omega t))) t := by
  have hcont : ContinuousAt (fun s ↦ v s - p.r * omega s) t :=
    hv.continuousAt.sub (continuousAt_const.mul homega.continuousAt)
  have hev : ∀ᶠ s in 𝓝 t, 0 < v s - p.r * omega s :=
    hcont.eventually (Ioi_mem_nhds (sub_pos.mpr hrw_lt))
  have heq : (fun s ↦ longitudinalSlip p.r (v s) (omega s)) =ᶠ[𝓝 t]
      fun s ↦ (v s - p.r * omega s) / v s :=
    hev.mono fun s hs ↦ by
      dsimp only
      rw [longitudinalSlip_def, max_eq_left (le_of_lt (sub_pos.mp hs))]
  have hdiv : HasDerivAt (fun s ↦ (v s - p.r * omega s) / v s)
      (((speedDeriv p mu dv t (v t) (longitudinalSlip p.r (v t) (omega t)) -
          p.r * omegaDeriv p mu dw (Ta t) t (v t) (omega t)) * v t -
        (v t - p.r * omega t) *
          speedDeriv p mu dv t (v t) (longitudinalSlip p.r (v t) (omega t))) /
        v t ^ 2) t :=
    HasDerivAt.fun_div (hv.sub (homega.const_mul p.r)) hv hv_pos.ne'
  refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
  have hslip_t : longitudinalSlip p.r (v t) (omega t) = (v t - p.r * omega t) / v t := by
    rw [longitudinalSlip_def, max_eq_left hrw_lt.le]
  have homega_t : v t * (1 - longitudinalSlip p.r (v t) (omega t)) / p.r = omega t := by
    rw [hslip_t]
    field_simp [hv_pos.ne', p.r_ne_zero]
    ring
  rw [slipDeriv_def, homega_t, speedDeriv_def, omegaDeriv_def, hslip_t,
    QuarterCarParams.inertiaRatio_def, dimlessTorque_def, dimlessTorqueDist_def,
    dimlessForceDist_def]
  field_simp [hv_pos.ne', p.r_ne_zero, p.J_ne_zero, p.M_ne_zero, p.gAlpha_ne_zero]
  ring

/-! ### 4. Continuous friction bounds on [0, 1] -/

/-- Maximum friction coefficient $\mu_{\max} = \sup_{\lambda \in [0, 1]} \mu(\lambda)$. -/
noncomputable def frictionMax (mu : ℝ → ℝ) : ℝ :=
  sSup (mu '' Set.Icc 0 1)

lemma frictionMax_def (mu : ℝ → ℝ) :
    frictionMax mu = sSup (mu '' Set.Icc 0 1) :=
  rfl

/-- Minimum friction coefficient $\mu_{\min} = \inf_{\lambda \in [0, 1]} \mu(\lambda)$. -/
noncomputable def frictionMin (mu : ℝ → ℝ) : ℝ :=
  sInf (mu '' Set.Icc 0 1)

lemma frictionMin_def (mu : ℝ → ℝ) :
    frictionMin mu = sInf (mu '' Set.Icc 0 1) :=
  rfl

/-- Maximum magnitude of the friction coefficient
$\sup_{\lambda \in [0, 1]} |\mu(\lambda)|$. -/
noncomputable def frictionAbsMax (mu : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |mu x|) '' Set.Icc 0 1)

lemma frictionAbsMax_def (mu : ℝ → ℝ) :
    frictionAbsMax mu = sSup ((fun x ↦ |mu x|) '' Set.Icc 0 1) :=
  rfl

/-- A continuous friction coefficient function attains its maximum on $[0, 1]$. -/
theorem exists_isMaxOn_friction {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, IsMaxOn mu (Set.Icc 0 1) x :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hmu

/-- A continuous friction coefficient function attains its minimum on $[0, 1]$. -/
theorem exists_isMinOn_friction {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, IsMinOn mu (Set.Icc 0 1) x :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hmu

/-- For continuous $\mu$ on $[0, 1]$, `frictionMax mu` is attained at some $\lambda \in [0, 1]$. -/
theorem exists_frictionMax_eq {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, frictionMax mu = mu x :=
  isCompact_Icc.exists_sSup_image_eq (Set.nonempty_Icc.mpr zero_le_one) hmu

/-- For continuous $\mu$ on $[0, 1]$, `frictionMin mu` is attained at some $\lambda \in [0, 1]$. -/
theorem exists_frictionMin_eq {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, frictionMin mu = mu x :=
  isCompact_Icc.exists_sInf_image_eq (Set.nonempty_Icc.mpr zero_le_one) hmu

lemma le_frictionMax_of_mem_Icc {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mu x ≤ frictionMax mu :=
  le_csSup (isCompact_Icc.bddAbove_image hmu) (Set.mem_image_of_mem mu hx)

lemma frictionMin_le_of_mem_Icc {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    frictionMin mu ≤ mu x :=
  csInf_le (isCompact_Icc.bddBelow_image hmu) (Set.mem_image_of_mem mu hx)

lemma frictionMin_le_frictionMax {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1)) :
    frictionMin mu ≤ frictionMax mu :=
  (frictionMin_le_of_mem_Icc hmu (left_mem_Icc.mpr zero_le_one)).trans
    (le_frictionMax_of_mem_Icc hmu (left_mem_Icc.mpr zero_le_one))

lemma abs_le_frictionAbsMax_of_mem_Icc {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |mu x| ≤ frictionAbsMax mu :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hmu))
    (Set.mem_image_of_mem (fun y ↦ |mu y|) hx)

lemma frictionAbsMax_nonneg {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1)) :
    0 ≤ frictionAbsMax mu :=
  (abs_nonneg (mu 0)).trans
    (abs_le_frictionAbsMax_of_mem_Icc hmu (left_mem_Icc.mpr zero_le_one))

lemma frictionAbsMax_eq_frictionMax_of_nonneg {mu : ℝ → ℝ}
    (hmu_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mu x) :
    frictionAbsMax mu = frictionMax mu := by
  rw [frictionAbsMax_def, frictionMax_def,
    Set.image_congr fun x hx ↦ abs_of_nonneg (hmu_nonneg x hx)]

@[simp]
lemma frictionMax_zero : frictionMax (fun _ ↦ 0) = 0 := by
  rw [frictionMax_def, Set.Nonempty.image_const (Set.nonempty_Icc.mpr zero_le_one), csSup_singleton]

@[simp]
lemma frictionMin_zero : frictionMin (fun _ ↦ 0) = 0 := by
  rw [frictionMin_def, Set.Nonempty.image_const (Set.nonempty_Icc.mpr zero_le_one), csInf_singleton]

@[simp]
lemma frictionAbsMax_zero : frictionAbsMax (fun _ ↦ 0) = 0 := by
  rw [frictionAbsMax_eq_frictionMax_of_nonneg (fun _ _ ↦ le_rfl), frictionMax_zero]

/-! ### 5. Attacker a priori model and brake actuator delay response -/

/-- Speed derivative of the attacker's *a priori* model $\hat{\mathcal{P}}$:
$\dot{v} = -g_\alpha \hat{\mu}(\lambda)$. -/
def approxSpeedDeriv (gAlpha : ℝ) (muHat : ℝ → ℝ) (slip : ℝ) : ℝ :=
  -gAlpha * muHat slip

@[simp]
lemma approxSpeedDeriv_def (gAlpha : ℝ) (muHat : ℝ → ℝ) (slip : ℝ) :
    approxSpeedDeriv gAlpha muHat slip = -gAlpha * muHat slip :=
  rfl

/-- Slip derivative of the attacker's *a priori* model $\hat{\mathcal{P}}$:
$\dot{\lambda} = \frac{g_\alpha}{v} \{ (\lambda - 1 - \hat{\nu}) \hat{\mu}(\lambda) +
\hat{\Upsilon}_a \}$. -/
noncomputable def approxSlipDeriv (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ)
    (upsilonHat v slip : ℝ) : ℝ :=
  (gAlpha / v) * ((slip - 1 - nuHat) * muHat slip + upsilonHat)

@[simp]
lemma approxSlipDeriv_def (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ) (upsilonHat v slip : ℝ) :
    approxSlipDeriv gAlpha nuHat muHat upsilonHat v slip =
      (gAlpha / v) * ((slip - 1 - nuHat) * muHat slip + upsilonHat) :=
  rfl

lemma speedDeriv_zero_dist (p : QuarterCarParams) (muHat : ℝ → ℝ) (t v slip : ℝ) :
    speedDeriv p muHat (fun _ _ ↦ 0) t v slip = approxSpeedDeriv p.gAlpha muHat slip := by
  simp

lemma slipDeriv_zero_dist (p : QuarterCarParams) (muHat : ℝ → ℝ) (upsilonHat t v slip : ℝ) :
    slipDeriv p muHat (fun _ _ ↦ 0) (fun _ _ ↦ 0) upsilonHat t v slip =
      approxSlipDeriv p.gAlpha p.inertiaRatio muHat upsilonHat v slip := by
  simp

/-- First-order delayed brake actuator dynamics with time constant $\tau_f$ and deadtime
$\delta_f$: $\tau_f \dot{\Upsilon}_a(t) = -\Upsilon_a(t) + \hat{\Upsilon}_a(t - \delta_f)$. -/
def IsActuatorDelayResponse (tauF deltaF : ℝ) (upsilonA upsilonHat : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt upsilonA ((-upsilonA t + upsilonHat (t - deltaF)) / tauF) t

@[simp]
lemma isActuatorDelayResponse_def (tauF deltaF : ℝ) (upsilonA upsilonHat : ℝ → ℝ) :
    IsActuatorDelayResponse tauF deltaF upsilonA upsilonHat ↔
      ∀ t, HasDerivAt upsilonA ((-upsilonA t + upsilonHat (t - deltaF)) / tauF) t :=
  Iff.rfl

lemma IsActuatorDelayResponse.mul_deriv_eq {tauF deltaF : ℝ} {upsilonA upsilonHat : ℝ → ℝ}
    (h : IsActuatorDelayResponse tauF deltaF upsilonA upsilonHat) (htau : tauF ≠ 0) (t : ℝ) :
    tauF * deriv upsilonA t = -upsilonA t + upsilonHat (t - deltaF) := by
  rw [(h t).deriv, mul_div_cancel₀ _ htau]

/-- Ideal zero-delay brake actuator specialization ($\tau_f = 0, \delta_f = 0$), where the
applied dimensionless braking torque equals the commanded attack input
$\Upsilon_a = \hat{\Upsilon}_a$. -/
def IsIdealActuator (upsilonA upsilonHat : ℝ → ℝ) : Prop :=
  ∀ t, upsilonA t = upsilonHat t

@[simp]
lemma isIdealActuator_def (upsilonA upsilonHat : ℝ → ℝ) :
    IsIdealActuator upsilonA upsilonHat ↔ ∀ t, upsilonA t = upsilonHat t :=
  Iff.rfl

lemma IsIdealActuator.refl (upsilonHat : ℝ → ℝ) : IsIdealActuator upsilonHat upsilonHat :=
  fun _ ↦ rfl

/-! ### 6. Benchmark parameters and non-vacuity witnesses -/

/-- Quarter-car simulation benchmark parameters ($M = 250\,\mathrm{kg}$, $r = 0.3\,\mathrm{m}$,
$J = 1.5\,\mathrm{kg\cdot m^2}$, $\alpha = 0$, $g = 9.81\,\mathrm{m/s^2}$). -/
noncomputable def benchmarkQuarterCarParams : QuarterCarParams where
  M := 250
  r := 3 / 10
  J := 3 / 2
  gAlpha := effectiveGravity (981 / 100) 0
  hM := by norm_num
  hr := by norm_num
  hJ := by norm_num
  hgAlpha := by
    rw [effectiveGravity_def, Real.cos_zero, mul_one]
    norm_num

@[simp]
lemma benchmarkQuarterCarParams_M : benchmarkQuarterCarParams.M = 250 :=
  rfl

@[simp]
lemma benchmarkQuarterCarParams_r : benchmarkQuarterCarParams.r = 3 / 10 :=
  rfl

@[simp]
lemma benchmarkQuarterCarParams_J : benchmarkQuarterCarParams.J = 3 / 2 :=
  rfl

@[simp]
lemma benchmarkQuarterCarParams_gAlpha :
    benchmarkQuarterCarParams.gAlpha = effectiveGravity (981 / 100) 0 :=
  rfl

lemma benchmarkQuarterCarParams_inertiaRatio :
    benchmarkQuarterCarParams.inertiaRatio = 15 := by
  simp [benchmarkQuarterCarParams]
  norm_num

/-- Non-vacuity witness showing that the braking domain $\mathcal{D}_b$ and coordinate
equivalence are inhabited at a genuine interior braking state ($v = 20\,\mathrm{m/s}$,
$\omega = 50\,\mathrm{rad/s}$, $\lambda = 1/4$). -/
theorem benchmark_brakingState_mem :
    let s : TractionState := ⟨20, 50⟩
    s ∈ brakingDomainOmega benchmarkQuarterCarParams.r ∧
      longitudinalSlip benchmarkQuarterCarParams.r s.v s.omega = 1 / 4 ∧
      omegaToSlip benchmarkQuarterCarParams.r s ∈ brakingDomain := by
  have hmem : (⟨20, 50⟩ : TractionState) ∈ brakingDomainOmega benchmarkQuarterCarParams.r := by
    simp only [mem_brakingDomainOmega_iff, benchmarkQuarterCarParams]
    norm_num
  refine ⟨hmem, ?_, omegaToSlip_mem_brakingDomain hmem⟩
  rw [longitudinalSlip_eq_of_mem_brakingDomainOmega hmem]
  simp only [benchmarkQuarterCarParams]
  norm_num

/-- Non-vacuity witness showing that the lockup manifold $\mathcal{W}_b^L$ corresponds to
zero wheel angular velocity ($\omega = 0$) at positive vehicle speed ($v = 20\,\mathrm{m/s}$). -/
theorem benchmark_lockupState_mem :
    let s : SlipState := ⟨20, 1⟩
    s ∈ lockupManifold ∧
      slipToOmega benchmarkQuarterCarParams.r s = ⟨20, 0⟩ ∧
      slipToOmega benchmarkQuarterCarParams.r s ∈
        brakingDomainOmega benchmarkQuarterCarParams.r := by
  have hmem : (⟨20, 1⟩ : SlipState) ∈ lockupManifold := by
    simp only [mem_lockupManifold_iff]
    norm_num
  refine ⟨hmem, ?_,
    slipToOmega_mem_brakingDomainOmega benchmarkQuarterCarParams.hr
      (lockupManifold_subset_brakingDomain hmem)⟩
  ext <;> simp

/-- Non-vacuity witness showing that `IsActuatorDelayResponse` is inhabited by a non-constant
ramp trajectory for $\tau_f = 1$, $\delta_f = 0$, $\Upsilon_a(t) = t$, and
$\hat{\Upsilon}_a(t) = t + 1$. -/
theorem exists_isActuatorDelayResponse_nonconst :
    ∃ (tauF deltaF : ℝ) (upsilonA upsilonHat : ℝ → ℝ),
      0 < tauF ∧ IsActuatorDelayResponse tauF deltaF upsilonA upsilonHat ∧
        upsilonA 0 ≠ upsilonA 1 := by
  refine ⟨1, 0, fun t ↦ t, fun t ↦ t + 1, one_pos, fun t ↦ ?_, by norm_num⟩
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  convert hid using 1
  ring

end Papers.arxiv_2112_09229
