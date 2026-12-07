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

public import PaperLib.Dynamics.Nonautonomous.PredefinedTimeStability.Observer
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2112_09229.AttackDesign
public import Papers.arxiv_2112_09229.TractionModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NDOB-Compensated Attack Policies and Burckhardt Road Friction Simulation Model

Formalization of Step 2 of Section 5 and the mathematical equations of
Section 6 of Mohammadi, Malik, and Abbaszadeh, *Generation of Wheel Lockup
Attacks on Nonlinear Dynamics of Vehicle Traction* (`arXiv:2112.09229v2`):

1. **NDOB-augmented attack policy (`\eqref{eq:attPolicyDob}`–`\eqref{eq:errorDyn3}`)**:
   - `ndobOutput` ($\hat{d}_a = z_a + L_d e_L$), `ndobAux` ($p_a = L_d e_L$),
     `ndobStateDeriv` (`\eqref{eq:dobDyn}`), `ndobStateDerivMatched`, `ndobStateDerivExact`,
     `ndobStateDerivCorrected`, and `attackTorqueDob` (`\eqref{eq:attPolicyDob}`).
   - Exact closed-loop slip derivative identity `slipDeriv_attackTorqueDob_eq` showing that
     substituting `\eqref{eq:attPolicyDob}` into `\eqref{eq:tractionDyn2}` produces
     $\dot{e}_L = u_{ni}^a(e_L) + \Delta_e'(t, e_L) - \frac{g_\alpha}{v} \hat{d}_a$
     (identifying the omitted $g_\alpha / v$ scaling factor in `\eqref{eq:errorDyn3}`).
   - Exact plant-observer drift cancellation `hasDerivAt_ndobTrackingError` (for the
     `dobLumpedDist`-matched NDOB law `ndobStateDerivExact = -L_d u`) and
     `hasDerivAt_ndobTrackingError_corrected` (showing `ndobStateDerivCorrected` tracks the
     model-free disturbance `dobUnknownModelFreeDist = dobLumpedDist - \hat{\nu}\hat{\mu}`), plus
     `hasDerivAt_ndobTrackingError_direct` for unit-gain `\eqref{eq:errorDyn3}`.
2. **NDOB convergence, Filippov reaching, and zero-knowledge mode**:
   - `ndob_uub_envelope`, `ndob_exp_decay_of_const_disturbance`,
     `ndob_predefinedTime_reaching_after_transient` (Filippov sliding-mode / equivalent-control
     reaching), `ndob_closedLoop_predefinedTime_reaching` (tied directly to `dobLumpedDist`), and
     the zero-knowledge specialization `ndobZeroKnowledge_uub_envelope` with $\hat{\mu} \equiv 0$
     (Remark `\ref{rem:choice}`).
   - Non-vacuity witnesses `ndob_predefinedTime_reaching_nonvacuity_witness` (exhibiting a
     concrete non-locked sliding trajectory $e_L(0) \neq 0$ with time-varying disturbance
     $\dot{d}_L \not\equiv 0$ satisfying all hypotheses of
     `ndob_predefinedTime_reaching_after_transient`) and `prop2_joint_nonvacuity_witness`.
3. **Three-parameter Burckhardt road friction model (Section 6, Table I)**:
   - `BurckhardtParams`, `burckhardtFriction`, `continuous_burckhardtFriction`,
     `dryAsphaltBurckhardtParams`, `wetAsphaltBurckhardtParams`, `dryAsphaltFriction`,
     `wetAsphaltFriction`, and Table I numerical constants (`benchmarkSimSettlingTime`,
     `benchmarkSimExponent`, `benchmarkSimObserverGain`, `benchmarkSimActuatorTau`,
     `benchmarkSimActuatorDelta`).

## Main declarations

- `ndobAux`, `ndobOutput`, `ndobStateDeriv`, `ndobStateDerivMatched`, `ndobStateDerivExact`,
  `ndobStateDerivCorrected`, `attackTorqueDob`, `dobInducedErrorRHS`, `errorDyn3RHS`,
  `dobLumpedDist`, `dobUnknownModelFreeDist`.
- `slipDeriv_attackTorqueDob_eq`, `hasDerivAt_ndobEstimate`, `hasDerivAt_ndobTrackingError`,
  `hasDerivAt_ndobTrackingError_corrected`, `hasDerivAt_ndobTrackingError_direct`.
- `ndob_uub_envelope`, `ndob_exp_decay_of_const_disturbance`, `ndobZeroKnowledge_uub_envelope`,
  `ndob_predefinedTime_reaching_after_transient`, `ndob_closedLoop_predefinedTime_reaching`,
  `ndob_predefinedTime_reaching_nonvacuity_witness`.
- `BurckhardtParams`, `burckhardtFriction`, `continuous_burckhardtFriction`,
  `dryAsphaltBurckhardtParams`, `wetAsphaltBurckhardtParams`, `dryAsphaltFriction`,
  `wetAsphaltFriction`, `benchmarkSimObserverGain`, `benchmarkSimSettlingTime`,
  `benchmarkSimExponent`, `benchmarkSimActuatorTau`, `benchmarkSimActuatorDelta`.
- `prop2_joint_nonvacuity_witness`, `errorDyn3_scaling_witness`, `dobDyn_gain_mismatch_witness`.

## Source correspondence

From `arXiv:2112.09229v2`:
- `section/AttackDesign.tex` (`\label{sec:attackDesign}`, Step 2):
  - `\eqref{eq:attPolicyDob}`: `attackTorqueDob`.
  - `\eqref{eq:dobDyn}`: `ndobAux`, `ndobOutput`, `ndobStateDeriv`, `ndobStateDerivMatched`,
    `ndobStateDerivExact`, `ndobStateDerivCorrected`.
  - `\eqref{eq:errorDyn3}`: `errorDyn3RHS`, `dobInducedErrorRHS`, `slipDeriv_attackTorqueDob_eq`.
  - `\label{rem:choice}`: `ndobZeroKnowledge_uub_envelope`.
- `section/simStudies.tex` (`\label{sec:sims}`, Table `\ref{tab:simTab}` & Section 6 eq.):
  - Burckhardt friction $\mu(\lambda) = c_1(1 - \exp(-c_2\lambda)) - c_3\lambda$:
    `BurckhardtParams`, `burckhardtFriction`, `dryAsphaltBurckhardtParams`,
    `wetAsphaltBurckhardtParams`.

## Formalization Notes

Two coupled typographical discrepancies appear in Step 2 (`section/AttackDesign.tex`):
1. Substituting `\eqref{eq:attPolicyDob}` into `\eqref{eq:tractionDyn2}` yields
   $\dot{e}_L = u_{ni}^a(e_L) + \Delta_e'(t, e_L) - \frac{g_\alpha}{v}\hat{d}_a$ (with factor
   $\frac{g_\alpha}{v}$ multiplying $\hat{d}_a$), whereas `\eqref{eq:errorDyn3}` omits
   $\frac{g_\alpha}{v}$ (`slipDeriv_attackTorqueDob_eq`, `errorDyn3_scaling_witness`).
2. Simultaneously, `\eqref{eq:dobDyn}a` writes
   $\dot{z}_a = -L_d z_a - L_d\{u_{ni}^a + \frac{g_\alpha}{v}(-\hat{d}_a +
   \hat{\nu}\hat{\mu}(\lambda) + p_a)\}$: first, $-L_d z_a$ and $+L_d \frac{g_\alpha}{v}\hat{d}_a$
   carry unequal $(1 \text{ vs } g_\alpha/v)$ gains unless $v = g_\alpha$
   (`ndobStateDeriv_eq_of_v_eq_gAlpha`, `dobDyn_gain_mismatch_witness`); second, because
   $+\hat{\nu}\hat{\mu}(\lambda)$ from `\eqref{eq:attPolicyDob}` is already included inside
   $\Delta_e'$ (`dobLumpedDist`), keeping $+\hat{\nu}\hat{\mu}(\lambda)$ inside `\eqref{eq:dobDyn}a`
   (`ndobStateDerivCorrected`) estimates the model-free disturbance
   `dobUnknownModelFreeDist = dobLumpedDist - \hat{\nu}\hat{\mu}(\lambda)`, whereas tracking
   `dobLumpedDist` directly omits $+\hat{\nu}\hat{\mu}(\lambda)$ inside $\dot{z}_a$
   (`ndobStateDerivExact = -L_d u_{ni}^a`, coinciding with `ndobStateDerivCorrected` when
   $\hat{\mu} \equiv 0$).
-/

@[expose] public section

namespace Papers.arxiv_2112_09229

open PaperLib
open PaperLib.Dynamics Filter Set
open scoped Topology

/-! ### 1. NDOB Equations and Exact Closed-Loop Identities -/

/-- NDOB auxiliary variable $p_a = L_d e_L$. -/
def ndobAux (Ld eL : ℝ) : ℝ :=
  Ld * eL

@[simp]
lemma ndobAux_def (Ld eL : ℝ) : ndobAux Ld eL = Ld * eL :=
  rfl

/-- NDOB output $\hat{d}_a = z_a + L_d e_L$ (`\eqref{eq:dobDyn}b`). -/
def ndobOutput (Ld zA eL : ℝ) : ℝ :=
  zA + ndobAux Ld eL

@[simp]
lemma ndobOutput_def (Ld zA eL : ℝ) : ndobOutput Ld zA eL = zA + Ld * eL :=
  rfl

/-- Dynamic state derivative $\dot{z}_a$ of the NDOB (`\eqref{eq:dobDyn}a`):
$\dot{z}_a = -L_d z_a - L_d \{u + \frac{g_\alpha}{v}(-\hat{d}_a + \hat{\nu}\hat{\mu}(\lambda)
+ L_d e_L)\}$. We record both the paper's literal RHS `ndobStateDeriv` and the plant-matched
standard NDOB form `ndobStateDerivMatched`. -/
noncomputable def ndobStateDeriv (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ)
    (Ld u zA v slip : ℝ) : ℝ :=
  -Ld * zA - Ld * (u + (gAlpha / v) * (-(ndobOutput Ld zA (lockupError slip)) +
    nuHat * muHat slip + ndobAux Ld (lockupError slip)))

@[simp]
lemma ndobStateDeriv_def (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ) (Ld u zA v slip : ℝ) :
    ndobStateDeriv gAlpha nuHat muHat Ld u zA v slip =
      -Ld * zA - Ld * (u + (gAlpha / v) * (-(zA + Ld * lockupError slip) +
        nuHat * muHat slip + Ld * lockupError slip)) :=
  rfl

/-- Standard input-gain-matched NDOB state derivative aligned with the transformed slip error ODE
$\dot{e}_L = f_0(t) + a(t)(d_L(t) - \hat{d}_a(t))$, namely
$\dot{z}_a = -L_d a(t) (z_a + L_d e_L) - L_d f_0(t)$. -/
noncomputable def ndobStateDerivMatched (Ld a f0 x zA : ℝ) : ℝ :=
  -Ld * a * (zA + Ld * x) - Ld * f0

@[simp]
lemma ndobStateDerivMatched_def (Ld a f0 x zA : ℝ) :
    ndobStateDerivMatched Ld a f0 x zA = -Ld * a * (zA + Ld * x) - Ld * f0 :=
  rfl

/-- Exact `dobLumpedDist`-matched NDOB state derivative: because `attackTorqueDob` already folds
$+\hat{\nu}\hat{\mu}(\lambda)$ into `dobLumpedDist`, the known drift in
$\dot{e}_L = u + \frac{g_\alpha}{v}(d_L - \hat{d}_a)$ is $u - \frac{g_\alpha}{v}\hat{d}_a$, so
the plant-matched observer law is
$\dot{z}_a = -L_d \frac{g_\alpha}{v} z_a - L_d\{u + \frac{g_\alpha}{v}(-\hat{d}_a + p_a)\}
= -L_d u$. -/
noncomputable def ndobStateDerivExact (gAlpha Ld u zA v slip : ℝ) : ℝ :=
  -Ld * (gAlpha / v) * zA - Ld * (u + (gAlpha / v) * (-(ndobOutput Ld zA (lockupError slip)) +
    ndobAux Ld (lockupError slip)))

@[simp]
lemma ndobStateDerivExact_def (gAlpha Ld u zA v slip : ℝ) :
    ndobStateDerivExact gAlpha Ld u zA v slip =
      -Ld * (gAlpha / v) * zA - Ld * (u + (gAlpha / v) * (-(zA + Ld * lockupError slip) +
        Ld * lockupError slip)) :=
  rfl

lemma ndobStateDerivExact_eq_matched (gAlpha Ld u zA v slip : ℝ) :
    ndobStateDerivExact gAlpha Ld u zA v slip =
      ndobStateDerivMatched Ld (gAlpha / v)
        (u - (gAlpha / v) * ndobOutput Ld zA (lockupError slip))
        (lockupError slip) zA := by
  rw [ndobStateDerivExact_def, ndobStateDerivMatched_def, ndobOutput_def]
  ring

lemma ndobStateDerivExact_eq_simplified (gAlpha Ld u zA v slip : ℝ) :
    ndobStateDerivExact gAlpha Ld u zA v slip = -Ld * u := by
  rw [ndobStateDerivExact_def]
  ring

/-- Input-gain-restored version of `\eqref{eq:dobDyn}a` retaining $+\hat{\nu}\hat{\mu}(\lambda)$
inside the brace:
$\dot{z}_a = -L_d \frac{g_\alpha}{v} z_a - L_d\{u + \frac{g_\alpha}{v}(-\hat{d}_a +
\hat{\nu}\hat{\mu}(\lambda) + p_a)\}$. Retaining $+\hat{\nu}\hat{\mu}(\lambda)$ treats
$\frac{g_\alpha}{v}\hat{\nu}\hat{\mu}(\lambda)$ as known drift, so $\hat{d}_a$ estimates the
model-free disturbance `dobUnknownModelFreeDist = dobLumpedDist - \hat{\nu}\hat{\mu}(\lambda)`
(and coincides with `ndobStateDerivExact` whenever $\hat{\nu}\hat{\mu}(\lambda) = 0$). -/
noncomputable def ndobStateDerivCorrected (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ)
    (Ld u zA v slip : ℝ) : ℝ :=
  -Ld * (gAlpha / v) * zA - Ld * (u + (gAlpha / v) * (-(ndobOutput Ld zA (lockupError slip)) +
    nuHat * muHat slip + ndobAux Ld (lockupError slip)))

@[simp]
lemma ndobStateDerivCorrected_def (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ) (Ld u zA v slip : ℝ) :
    ndobStateDerivCorrected gAlpha nuHat muHat Ld u zA v slip =
      -Ld * (gAlpha / v) * zA - Ld * (u + (gAlpha / v) * (-(zA + Ld * lockupError slip) +
        nuHat * muHat slip + Ld * lockupError slip)) :=
  rfl

/-- Algebraically, restoring the $(g_\alpha/v)$ factor on $-L_d z_a$ in `ndobStateDerivCorrected`
matches `ndobStateDerivMatched` with known drift
$f_0^{\mathrm{obs}} = u + \frac{g_\alpha}{v}(-\hat{d}_a + \hat{\nu}\hat{\mu}(\lambda))$
and simplifies to $-L_d(u + \frac{g_\alpha}{v}\hat{\nu}\hat{\mu}(\lambda))$. -/
lemma ndobStateDerivCorrected_eq_matched (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ)
    (Ld u zA v slip : ℝ) :
    ndobStateDerivCorrected gAlpha nuHat muHat Ld u zA v slip =
      ndobStateDerivMatched Ld (gAlpha / v)
        (u + (gAlpha / v) * (-ndobOutput Ld zA (lockupError slip) + nuHat * muHat slip))
        (lockupError slip) zA := by
  rw [ndobStateDerivCorrected_def, ndobStateDerivMatched_def, ndobOutput_def]
  ring

lemma ndobStateDerivCorrected_eq_simplified (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ)
    (Ld u zA v slip : ℝ) :
    ndobStateDerivCorrected gAlpha nuHat muHat Ld u zA v slip =
      -Ld * (u + (gAlpha / v) * (nuHat * muHat slip)) := by
  rw [ndobStateDerivCorrected_def]
  ring

lemma ndobStateDerivCorrected_zero_muHat (gAlpha nuHat Ld u zA v slip : ℝ) :
    ndobStateDerivCorrected gAlpha nuHat (fun _ ↦ 0) Ld u zA v slip =
      ndobStateDerivExact gAlpha Ld u zA v slip := by
  rw [ndobStateDerivCorrected_eq_simplified, ndobStateDerivExact_eq_simplified]
  ring

/-- Because $p_a - \hat{d}_a = -z_a$, the paper's literal `\eqref{eq:dobDyn}a` simplifies to
$-L_d (1 - g_\alpha / v) z_a - L_d (u + (g_\alpha / v) \hat{\nu}\hat{\mu}(\lambda))$; hence at
$v = g_\alpha$ the $z_a$ terms cancel completely instead of yielding $-L_d \hat{d}_a$. -/
lemma ndobStateDeriv_eq_simplified (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ)
    (Ld u zA v slip : ℝ) :
    ndobStateDeriv gAlpha nuHat muHat Ld u zA v slip =
      -Ld * (1 - gAlpha / v) * zA - Ld * (u + (gAlpha / v) * (nuHat * muHat slip)) := by
  rw [ndobStateDeriv_def]
  ring

/-- When $v = g_\alpha$, the literal `\eqref{eq:dobDyn}a` simplifies to
$-L_d(u + \hat{\nu}\hat{\mu}(\lambda))$. -/
lemma ndobStateDeriv_eq_of_v_eq_gAlpha {gAlpha nuHat : ℝ} (muHat : ℝ → ℝ)
    (Ld u zA slip : ℝ) (hg : gAlpha ≠ 0) :
    ndobStateDeriv gAlpha nuHat muHat Ld u zA gAlpha slip =
      -Ld * (u + nuHat * muHat slip) := by
  rw [ndobStateDeriv_eq_simplified, div_self hg]
  ring

/-- Explicit physical witness showing that the literal NDOB state derivative `ndobStateDeriv`
differs from both `ndobStateDerivExact` and `ndobStateDerivCorrected` (for $\hat{\mu} \equiv 0$)
at `benchmarkQuarterCarParams`, `v = 20`, `Ld = 2.65`, `zA = 1`, `slip = 1/2`, `u = 0`. -/
theorem dobDyn_gain_mismatch_witness :
    let p := benchmarkQuarterCarParams
    let Ld := (265 / 100 : ℝ)
    let zA := (1 : ℝ)
    let slip := (1 / 2 : ℝ)
    let v := (20 : ℝ)
    ndobStateDeriv p.gAlpha p.inertiaRatio (fun _ ↦ 0) Ld 0 zA v slip ≠
      ndobStateDerivExact p.gAlpha Ld 0 zA v slip ∧
    ndobStateDeriv p.gAlpha p.inertiaRatio (fun _ ↦ 0) Ld 0 zA v slip ≠
      ndobStateDerivCorrected p.gAlpha p.inertiaRatio (fun _ ↦ 0) Ld 0 zA v slip := by
  dsimp
  simp only [Real.cos_zero]
  norm_num

/-- NDOB-augmented attack torque policy `\eqref{eq:attPolicyDob}`:
$\hat{\Upsilon}_a = \frac{v}{g_\alpha} u + \hat{\nu}\hat{\mu}(\lambda) - \hat{d}_a$. -/
noncomputable def attackTorqueDob (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ)
    (u v slip dHatA : ℝ) : ℝ :=
  attackTorqueNoDob gAlpha nuHat muHat u v slip - dHatA

@[simp]
lemma attackTorqueDob_def (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ) (u v slip dHatA : ℝ) :
    attackTorqueDob gAlpha nuHat muHat u v slip dHatA =
      (v / gAlpha) * u + nuHat * muHat slip - dHatA :=
  rfl

/-- Lumped unmatched disturbance $\Delta_e'' = \frac{v}{g_\alpha} \Delta_e'$ scaled into the
dimensionless torque channel `\eqref{eq:attPolicyDob}`:
$\Delta_e'' = e_L(\mu(\lambda) + \Upsilon_{\Delta, v}) + (\hat{\nu}\hat{\mu}(\lambda) -
\nu\mu(\lambda)) + \Upsilon_{\Delta, w}$. -/
noncomputable def dobLumpedDist (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (t v slip : ℝ) : ℝ :=
  lockupError slip * (mu slip + dimlessForceDist p (dv t v)) +
    (nuHat * muHat slip - p.inertiaRatio * mu slip) +
    dimlessTorqueDist p (dw t (v * (1 - slip) / p.r))

@[simp]
lemma dobLumpedDist_def (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (t v slip : ℝ) :
    dobLumpedDist p mu muHat nuHat dv dw t v slip =
      lockupError slip * (mu slip + dimlessForceDist p (dv t v)) +
        (nuHat * muHat slip - p.inertiaRatio * mu slip) +
        dimlessTorqueDist p (dw t (v * (1 - slip) / p.r)) :=
  rfl

/-- Model-free unknown torque-channel disturbance
$d_L^{\mathrm{raw}} = e_L(\mu(\lambda) + \Upsilon_{\Delta, v}) - \nu\mu(\lambda) +
\Upsilon_{\Delta, w} = \mathrm{dobLumpedDist} - \hat{\nu}\hat{\mu}(\lambda)$ tracked by
`ndobStateDerivCorrected` when $+\hat{\nu}\hat{\mu}(\lambda)$ is retained in $\dot{z}_a$. -/
noncomputable def dobUnknownModelFreeDist (p : QuarterCarParams) (mu : ℝ → ℝ)
    (dv dw : ℝ → ℝ → ℝ) (t v slip : ℝ) : ℝ :=
  lockupError slip * (mu slip + dimlessForceDist p (dv t v)) -
    p.inertiaRatio * mu slip +
    dimlessTorqueDist p (dw t (v * (1 - slip) / p.r))

@[simp]
lemma dobUnknownModelFreeDist_def (p : QuarterCarParams) (mu : ℝ → ℝ)
    (dv dw : ℝ → ℝ → ℝ) (t v slip : ℝ) :
    dobUnknownModelFreeDist p mu dv dw t v slip =
      lockupError slip * (mu slip + dimlessForceDist p (dv t v)) -
        p.inertiaRatio * mu slip +
        dimlessTorqueDist p (dw t (v * (1 - slip) / p.r)) :=
  rfl

lemma dobLumpedDist_eq_modelFree_add (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (t v slip : ℝ) :
    dobLumpedDist p mu muHat nuHat dv dw t v slip =
      dobUnknownModelFreeDist p mu dv dw t v slip + nuHat * muHat slip := by
  rw [dobLumpedDist_def, dobUnknownModelFreeDist_def]
  ring

lemma dobLumpedDist_mul_gAlpha_div_v (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (t v slip : ℝ) :
    (p.gAlpha / v) * dobLumpedDist p mu muHat nuHat dv dw t v slip =
      prop2ErrorPert p mu muHat nuHat dv dw t v slip := by
  rw [dobLumpedDist_def, prop2ErrorPert_def, prop1ErrorPert_def]
  ring

/-- Literal equation `\eqref{eq:errorDyn3}` RHS written without the $(g_\alpha/v)$ factor on
$\hat{d}_a$: $u + \Delta_e'(t, e_L) - \hat{d}_a$. -/
noncomputable def errorDyn3RHS (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (u t v slip dHatA : ℝ) : ℝ :=
  u + prop2ErrorPert p mu muHat nuHat dv dw t v slip - dHatA

/-- Exact closed-loop error RHS obtained by substituting `\eqref{eq:attPolicyDob}` into
`\eqref{eq:tractionDyn2}`: $u + \Delta_e'(t, e_L) - \frac{g_\alpha}{v}\hat{d}_a$. -/
noncomputable def dobInducedErrorRHS (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (u t v slip dHatA : ℝ) : ℝ :=
  u + prop2ErrorPert p mu muHat nuHat dv dw t v slip - (p.gAlpha / v) * dHatA

lemma dobInducedErrorRHS_eq_lumped (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (u t v slip dHatA : ℝ) :
    dobInducedErrorRHS p mu muHat nuHat dv dw u t v slip dHatA =
      u + (p.gAlpha / v) * (dobLumpedDist p mu muHat nuHat dv dw t v slip - dHatA) := by
  rw [dobInducedErrorRHS, ← dobLumpedDist_mul_gAlpha_div_v]
  ring

lemma dobInducedErrorRHS_eq_modelFree (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (u t v slip dHatA : ℝ) :
    dobInducedErrorRHS p mu muHat nuHat dv dw u t v slip dHatA =
      (u + (p.gAlpha / v) * (nuHat * muHat slip)) +
        (p.gAlpha / v) * (dobUnknownModelFreeDist p mu dv dw t v slip - dHatA) := by
  rw [dobInducedErrorRHS_eq_lumped, dobLumpedDist_eq_modelFree_add]
  ring

/-- Exact algebraic substitution of the NDOB attack torque `\eqref{eq:attPolicyDob}` into the
transformed slip dynamics `\eqref{eq:tractionDyn2}` yields `dobInducedErrorRHS` whenever
$v \neq 0$. -/
theorem slipDeriv_attackTorqueDob_eq (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (u t : ℝ) {v : ℝ} (hv : v ≠ 0) (slip dHatA : ℝ) :
    slipDeriv p mu dv dw (attackTorqueDob p.gAlpha nuHat muHat u v slip dHatA) t v slip =
      dobInducedErrorRHS p mu muHat nuHat dv dw u t v slip dHatA := by
  rw [slipDeriv_def, attackTorqueDob_def, dobInducedErrorRHS, prop2ErrorPert_def,
    prop1ErrorPert_def, lockupError_def]
  field_simp [hv, p.gAlpha_ne_zero]
  ring

/-- Trajectory-wise witness showing that `dobInducedErrorRHS` strictly disagrees with the paper's
unscaled `\eqref{eq:errorDyn3}` whenever $v \neq g_\alpha$ and $\hat{d}_a \neq 0$. -/
theorem errorDyn3_scaling_witness :
    ∃ (p : QuarterCarParams) (v dHatA : ℝ),
      0 < v ∧ v ≠ p.gAlpha ∧ dHatA ≠ 0 ∧
        dobInducedErrorRHS p (fun _ ↦ 0) (fun _ ↦ 0) 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            0 0 v (1 / 2) dHatA ≠
          errorDyn3RHS p (fun _ ↦ 0) (fun _ ↦ 0) 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            0 0 v (1 / 2) dHatA := by
  refine ⟨benchmarkQuarterCarParams, 20, 1, by norm_num, ?_, one_ne_zero, ?_⟩
  · simp [Real.cos_zero]
    norm_num
  · simp [dobInducedErrorRHS, errorDyn3RHS, Real.cos_zero]
    norm_num

/-! ### 2. NDOB Estimation Error ODE and Exponential/UUB Convergence -/

/-- When the closed-loop lockup error evolves as
$\dot{e}_L(t) = u(t) + \frac{g_\alpha}{v(t)}(d_L(t) - \hat{d}_a(t))$ and the auxiliary observer
state evolves by `ndobStateDerivExact` ($\dot{z}_a(t) = -L_d u(t)$), the NDOB output
$\hat{d}_a(t) = z_a(t) + L_d e_L(t)$ tracks $d_L(t)$ via
$\dot{\hat{d}}_a(t) = L_d \frac{g_\alpha}{v(t)} (d_L(t) - \hat{d}_a(t))$. -/
theorem hasDerivAt_ndobEstimate {p : QuarterCarParams} {Ld t : ℝ}
    {v eL zA dHatA dL u : ℝ → ℝ}
    (hdHat : ∀ s, dHatA s = zA s + Ld * eL s)
    (heL : HasDerivAt eL (u t + (p.gAlpha / v t) * (dL t - dHatA t)) t)
    (hz : HasDerivAt zA (-Ld * u t) t) :
    HasDerivAt dHatA (Ld * (p.gAlpha / v t) * (dL t - dHatA t)) t := by
  have heL' : HasDerivAt eL ((u t - (p.gAlpha / v t) * dHatA t) + (p.gAlpha / v t) * dL t) t := by
    convert heL using 1
    ring
  have hz' : HasDerivAt zA
      (-Ld * (p.gAlpha / v t) * (zA t + Ld * eL t) -
        Ld * (u t - (p.gAlpha / v t) * dHatA t)) t := by
    rw [← hdHat t]
    convert hz using 1
    ring
  exact Dynamics.observerEstimate_hasDerivAt
    (f0 := fun s ↦ u s - (p.gAlpha / v s) * dHatA s)
    (a := fun s ↦ p.gAlpha / v s) (d := dL) hdHat heL' hz'

/-- Exact tracking-error ODE for `ndobStateDerivExact` ($\dot{z}_a = -L_d u$) tracking $d_L(t)$:
$\dot{e}_d(t) = -L_d \frac{g_\alpha}{v(t)} e_d(t) + \dot{d}_L(t)$, where
$e_d(t) = d_L(t) - \hat{d}_a(t)$. -/
theorem hasDerivAt_ndobTrackingError {p : QuarterCarParams} {Ld t : ℝ}
    {v eL zA dHatA dL ddL u : ℝ → ℝ}
    (hdHat : ∀ s, dHatA s = zA s + Ld * eL s)
    (heL : HasDerivAt eL (u t + (p.gAlpha / v t) * (dL t - dHatA t)) t)
    (hz : HasDerivAt zA (-Ld * u t) t)
    (hdL : HasDerivAt dL (ddL t) t) :
    HasDerivAt (fun s ↦ dL s - dHatA s)
      (-Ld * (p.gAlpha / v t) * (dL t - dHatA t) + ddL t) t :=
  (hdL.sub (hasDerivAt_ndobEstimate hdHat heL hz)).congr_deriv (by ring)

/-- Exact tracking-error ODE when `ndobStateDerivCorrected` (retaining $+\hat{\nu}\hat{\mu}$ in
$\dot{z}_a$) is used: the observer output $\hat{d}_a$ tracks the shifted model-free disturbance
$d_L^{\mathrm{raw}}(t) = d_L(t) - \hat{\nu}\hat{\mu}(\lambda(t))$ (`dobUnknownModelFreeDist`). -/
theorem hasDerivAt_ndobTrackingError_corrected {p : QuarterCarParams} {nuHat Ld t : ℝ}
    {muHat v eL zA dHatA dRaw ddRaw u : ℝ → ℝ}
    (hdHat : ∀ s, dHatA s = zA s + Ld * eL s)
    (heL : HasDerivAt eL
      ((u t + (p.gAlpha / v t) * (nuHat * muHat (eL t + 1))) +
        (p.gAlpha / v t) * (dRaw t - dHatA t)) t)
    (hz : HasDerivAt zA
      (ndobStateDerivCorrected p.gAlpha nuHat muHat Ld (u t) (zA t) (v t) (eL t + 1)) t)
    (hdRaw : HasDerivAt dRaw (ddRaw t) t) :
    HasDerivAt (fun s ↦ dRaw s - dHatA s)
      (-Ld * (p.gAlpha / v t) * (dRaw t - dHatA t) + ddRaw t) t := by
  have hz_eff : HasDerivAt zA
      (-Ld * (u t + (p.gAlpha / v t) * (nuHat * muHat (eL t + 1)))) t := by
    rwa [ndobStateDerivCorrected_eq_simplified] at hz
  exact hasDerivAt_ndobTrackingError (p := p)
    (u := fun s ↦ u s + (p.gAlpha / v s) * (nuHat * muHat (eL s + 1))) hdHat heL hz_eff hdRaw

/-- Exact tracking-error ODE in the unscaled `\eqref{eq:errorDyn3}` setting ($a \equiv 1$):
if $\dot{e}_L(t) = u(t) + \Delta_e'(t) - \hat{d}_a(t)$ and
$\dot{z}_a(t) = -L_d \hat{d}_a(t) - L_d (u(t) - \hat{d}_a(t)) = -L_d u(t)$, then
$\dot{e}_d(t) = -L_d e_d(t) + \dot{\Delta}_e'(t)$. -/
theorem hasDerivAt_ndobTrackingError_direct {Ld t : ℝ}
    {eL zA dHatA deltaP dDeltaP u : ℝ → ℝ}
    (hdHat : ∀ s, dHatA s = zA s + Ld * eL s)
    (heL : HasDerivAt eL (u t + (deltaP t - dHatA t)) t)
    (hz : HasDerivAt zA (-Ld * u t) t)
    (hdelta : HasDerivAt deltaP (dDeltaP t) t) :
    HasDerivAt (fun s ↦ deltaP s - dHatA s) (-Ld * (deltaP t - dHatA t) + dDeltaP t) t := by
  have heL' : HasDerivAt eL ((u t - dHatA t) + (1 : ℝ) * deltaP t) t := by
    convert heL using 1
    ring
  have hz' : HasDerivAt zA (-Ld * (1 : ℝ) * (zA t + Ld * eL t) - Ld * (u t - dHatA t)) t := by
    rw [← hdHat t]
    convert hz using 1
    ring
  exact (Dynamics.observerError_hasDerivAt (f0 := fun s ↦ u s - dHatA s)
    (a := fun _ ↦ (1 : ℝ)) (d := deltaP) (dd := dDeltaP) hdHat heL' hz' hdelta).2.congr_deriv
    (by ring)

private lemma gAlpha_div_v_gain_props {p : QuarterCarParams} {t₀ vMax : ℝ} (hvMax : 0 < vMax)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Set.Ici t₀))
    (hv_pos : ∀ t ≥ t₀, 0 < v t) (hv_le : ∀ t ≥ t₀, v t ≤ vMax) :
    0 < p.gAlpha / vMax ∧
    ContinuousOn (fun t ↦ p.gAlpha / v t) (Set.Ici t₀) ∧
    (∀ t ≥ t₀, p.gAlpha / vMax ≤ p.gAlpha / v t) :=
  ⟨div_pos p.hgAlpha hvMax,
    continuousOn_const.div hv_cont fun t ht ↦ (hv_pos t ht).ne',
    fun t ht ↦ div_le_div_of_nonneg_left p.hgAlpha.le (hv_pos t ht) (hv_le t ht)⟩

/-- Uniform ultimate boundedness and transient reaching time of the NDOB disturbance tracking error
$e_d(t) = d_L(t) - \hat{d}_a(t)$ along braking trajectories with $0 < v(t) \le v_{\max}$ (so the
time-varying observer gain satisfies $a(t) = g_\alpha / v(t) \ge g_\alpha / v_{\max} > 0$) and
bounded disturbance derivative $|\dot{d}_L(t)| \le \bar{\eta}$. Note that along Filippov
sliding-mode trajectories where `eL` may have a corner at the lockup hitting time, `dHatA` remains
globally differentiable whenever the observer error satisfies the smooth LTV ODE `hed_deriv` (for
instance via `hasDerivAt_ndobTrackingError` for any Filippov / equivalent-control realization
`uFil`). -/
theorem ndob_uub_envelope
    {p : QuarterCarParams} {t₀ Ld vMax etaBar : ℝ}
    (hLd : 0 < Ld) (hvMax : 0 < vMax) (hEta : 0 ≤ etaBar)
    {v eL zA dHatA dL ddL u : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ici t₀))
    (hv_pos : ∀ t ≥ t₀, 0 < v t)
    (hv_le : ∀ t ≥ t₀, v t ≤ vMax)
    (hddL_cont : ContinuousOn ddL (Set.Ici t₀))
    (hddL_bound : ∀ t ≥ t₀, |ddL t| ≤ etaBar)
    (hdHat : ∀ s, dHatA s = zA s + Ld * eL s)
    (heL : ∀ t ≥ t₀, HasDerivAt eL (u t + (p.gAlpha / v t) * (dL t - dHatA t)) t)
    (hz : ∀ t ≥ t₀, HasDerivAt zA (-Ld * u t) t)
    (hdL : ∀ t ≥ t₀, HasDerivAt dL (ddL t) t) :
    let ed := fun t ↦ dL t - dHatA t
    let aMin := p.gAlpha / vMax
    (∀ t ≥ t₀,
      |ed t| ≤ Real.exp (-Ld * aMin * (t - t₀)) * |ed t₀| +
        (etaBar / (Ld * aMin)) * (1 - Real.exp (-Ld * aMin * (t - t₀)))) ∧
    (∀ t ≥ t₀, |ed t| ≤ max |ed t₀| (etaBar / (Ld * aMin))) ∧
    (|ed t₀| ≤ etaBar / (Ld * aMin) → ∀ t ≥ t₀, |ed t| ≤ etaBar / (Ld * aMin)) ∧
    (∀ eps > 0, ∀ M ≥ 0, |ed t₀| ≤ M →
      ∀ t ≥ t₀ + Dynamics.observerTransientTime Ld aMin M eps,
        |ed t| ≤ etaBar / (Ld * aMin) + eps) := by
  obtain ⟨haMin_pos, ha_cont, ha_ge⟩ := gAlpha_div_v_gain_props (p := p) hvMax hv_cont hv_pos hv_le
  have hed_deriv : ∀ t ≥ t₀, HasDerivAt (fun s ↦ dL s - dHatA s)
      (-Ld * (p.gAlpha / v t) * (dL t - dHatA t) + ddL t) t := fun t ht ↦
    hasDerivAt_ndobTrackingError (p := p) hdHat (heL t ht) (hz t ht) (hdL t ht)
  exact Dynamics.disturbanceObserver_uub_envelope hLd haMin_pos ha_cont hddL_cont ha_ge
    hed_deriv hEta hddL_bound

/-- Exponential convergence to zero of the NDOB disturbance estimation error for constant lumped
disturbances ($\dot{d}_L \equiv 0$). -/
theorem ndob_exp_decay_of_const_disturbance
    {p : QuarterCarParams} {t₀ Ld vMax : ℝ} (hLd : 0 < Ld) (hvMax : 0 < vMax)
    {v eL zA dHatA dL u : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ici t₀))
    (hv_pos : ∀ t ≥ t₀, 0 < v t)
    (hv_le : ∀ t ≥ t₀, v t ≤ vMax)
    (hdHat : ∀ s, dHatA s = zA s + Ld * eL s)
    (heL : ∀ t ≥ t₀, HasDerivAt eL (u t + (p.gAlpha / v t) * (dL t - dHatA t)) t)
    (hz : ∀ t ≥ t₀, HasDerivAt zA (-Ld * u t) t)
    (hdL : ∀ t ≥ t₀, HasDerivAt dL 0 t) :
    (∀ t ≥ t₀, |dL t - dHatA t| ≤
      Real.exp (-Ld * (p.gAlpha / vMax) * (t - t₀)) * |dL t₀ - dHatA t₀|) ∧
    Filter.Tendsto (fun t ↦ dL t - dHatA t) Filter.atTop (𝓝 0) := by
  obtain ⟨haMin_pos, ha_cont, ha_ge⟩ := gAlpha_div_v_gain_props (p := p) hvMax hv_cont hv_pos hv_le
  have hed_deriv : ∀ t ≥ t₀, HasDerivAt (fun s ↦ dL s - dHatA s)
      (-Ld * (p.gAlpha / v t) * (dL t - dHatA t) + (fun _ ↦ (0 : ℝ)) t) t := fun t ht ↦
    hasDerivAt_ndobTrackingError (p := p) (ddL := fun _ ↦ 0) hdHat (heL t ht) (hz t ht) (hdL t ht)
  exact Dynamics.disturbanceObserver_exp_decay_of_zero hLd haMin_pos ha_cont
    continuousOn_const ha_ge hed_deriv (fun _ _ ↦ rfl)

/-- **Remark `\ref{rem:choice}` (zero *a priori* friction knowledge $\hat{\mu} \equiv 0$)**:
when the adversary has no knowledge of the friction curve and sets $\hat{\mu}(\lambda) = 0$,
`attackTorqueDob` reduces to $\hat{\Upsilon}_a = \frac{v}{g_\alpha} u - \hat{d}_a$, both
`ndobStateDerivExact` and `ndobStateDerivCorrected` reduce to $-L_d u$, and the UUB envelope holds
for the residual tracking error. -/
theorem ndobZeroKnowledge_uub_envelope
    {p : QuarterCarParams} {t₀ Ld vMax etaBar : ℝ}
    (hLd : 0 < Ld) (hvMax : 0 < vMax) (hEta : 0 ≤ etaBar)
    {v eL zA dHatA dL ddL u : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ici t₀))
    (hv_pos : ∀ t ≥ t₀, 0 < v t)
    (hv_le : ∀ t ≥ t₀, v t ≤ vMax)
    (hddL_cont : ContinuousOn ddL (Set.Ici t₀))
    (hddL_bound : ∀ t ≥ t₀, |ddL t| ≤ etaBar)
    (hdHat : ∀ s, dHatA s = zA s + Ld * eL s)
    (heL : ∀ t ≥ t₀, HasDerivAt eL (u t + (p.gAlpha / v t) * (dL t - dHatA t)) t)
    (hz : ∀ t ≥ t₀, HasDerivAt zA (-Ld * u t) t)
    (hdL : ∀ t ≥ t₀, HasDerivAt dL (ddL t) t) :
    (∀ t, attackTorqueDob p.gAlpha p.inertiaRatio (fun _ ↦ 0) (u t) (v t)
        (eL t + 1) (dHatA t) = (v t / p.gAlpha) * u t - dHatA t) ∧
    (∀ t, ndobStateDerivCorrected p.gAlpha p.inertiaRatio (fun _ ↦ 0) Ld (u t) (zA t) (v t)
        (eL t + 1) = -Ld * u t) ∧
    (∀ t ≥ t₀, |dL t - dHatA t| ≤
      max |dL t₀ - dHatA t₀| (etaBar / (Ld * (p.gAlpha / vMax)))) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, (ndob_uub_envelope hLd hvMax hEta hv_cont hv_pos hv_le
    hddL_cont hddL_bound hdHat heL hz hdL).2.1⟩
  · simp [attackTorqueDob_def]
  · rw [ndobStateDerivCorrected_eq_simplified]
    ring

/-- Filippov sliding-mode composite NDOB + single-term predefined-time controller stabilization
(`p = 1`): off the switching surface (`eL t ≠ 0`), `eL` satisfies the closed-loop ODE under
`un1Nonvanishing Tc ka (eL t)`, while `dHatA = zA + Ld * eL` evolves smoothly across any corner at
the hitting time via $\dot{\hat{d}}_a = L_d \frac{g_\alpha}{v}(d_L - \hat{d}_a)$ (matching
Filippov equivalent control on `{eL = 0}` where the `-Ld * uFil` and `+Ld * eL'` kinks cancel in
`zA + Ld * eL`). Once $t \ge t_1 = t_0 + T_{\mathrm{obs}}$, the residual error satisfies
$|(g_\alpha / v(t))(d_L(t) - \hat{d}_a(t))| \le k_a$, and `eL` reaches $0$ in at most $T_c$
further seconds (`∀ t ≥ t₁ + Tc, eL t = 0`). -/
theorem ndob_predefinedTime_reaching_after_transient
    {p : QuarterCarParams} {t₀ Ld vMin vMax etaBar eps Tc ka : ℝ}
    (hLd : 0 < Ld) (hvMin : 0 < vMin) (hv : vMin ≤ vMax) (hEta : 0 ≤ etaBar)
    (heps : 0 < eps) (hTc : 0 < Tc)
    {v eL zA dHatA dL ddL : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ici t₀))
    (hv_ge : ∀ t ≥ t₀, vMin ≤ v t)
    (hv_le : ∀ t ≥ t₀, v t ≤ vMax)
    (hddL_cont : ContinuousOn ddL (Set.Ici t₀))
    (hddL_bound : ∀ t ≥ t₀, |ddL t| ≤ etaBar)
    (hdHat : ∀ s, dHatA s = zA s + Ld * eL s)
    (heL_cont : ContinuousOn eL (Set.Ici t₀))
    (heL : ∀ t > t₀, eL t ≠ 0 → HasDerivAt eL
      (un1Nonvanishing Tc ka (eL t) + (p.gAlpha / v t) * (dL t - dHatA t)) t)
    (hdHat_deriv : ∀ t ≥ t₀,
      HasDerivAt dHatA (Ld * (p.gAlpha / v t) * (dL t - dHatA t)) t)
    (hdL : ∀ t ≥ t₀, HasDerivAt dL (ddL t) t)
    (hka : (p.gAlpha / vMin) * (etaBar / (Ld * (p.gAlpha / vMax)) + eps) ≤ ka) :
    let t₁ := t₀ + Dynamics.observerTransientTime Ld (p.gAlpha / vMax) |dL t₀ - dHatA t₀| eps
    (∀ t ≥ t₁, |dL t - (zA t + Ld * eL t)| ≤ etaBar / (Ld * (p.gAlpha / vMax)) + eps) ∧
    (∀ t ≥ t₁, |eL t| ≤ |eL t₁|) ∧
    (∀ t ≥ t₁ + Tc * Dynamics.lyapV 1 (eL t₁), eL t = 0) ∧
    (∀ t ≥ t₁ + Tc, eL t = 0) := by
  have hv_pos : ∀ t ≥ t₀, 0 < v t := fun t ht ↦ lt_of_lt_of_le hvMin (hv_ge t ht)
  obtain ⟨haMin_pos, ha_cont, ha_ge⟩ :=
    gAlpha_div_v_gain_props (p := p) (lt_of_lt_of_le hvMin hv) hv_cont hv_pos hv_le
  have hed_deriv : ∀ t ≥ t₀, HasDerivAt (fun s ↦ dL s - dHatA s)
      (-Ld * (p.gAlpha / v t) * (dL t - dHatA t) + ddL t) t := fun t ht ↦
    ((hdL t ht).sub (hdHat_deriv t ht)).congr_deriv (by ring)
  have huub := Dynamics.disturbanceObserver_uub_envelope hLd haMin_pos ha_cont hddL_cont ha_ge
    hed_deriv hEta hddL_bound
  let t₁ : ℝ := t₀ + Dynamics.observerTransientTime Ld (p.gAlpha / vMax) |dL t₀ - dHatA t₀| eps
  have ht₁_ge : t₀ ≤ t₁ := by
    have htr := Dynamics.observerTransientTime_nonneg hLd.le haMin_pos.le
      |dL t₀ - dHatA t₀| eps
    dsimp [t₁]
    linarith
  have hed_uub : ∀ t ≥ t₁, |dL t - dHatA t| ≤ etaBar / (Ld * (p.gAlpha / vMax)) + eps :=
    huub.2.2.2 eps heps |dL t₀ - dHatA t₀| (abs_nonneg _) le_rfl
  have hed_zA : ∀ t ≥ t₁,
      |dL t - (zA t + Ld * eL t)| ≤ etaBar / (Ld * (p.gAlpha / vMax)) + eps := fun t ht ↦ by
    rw [← hdHat t]
    exact hed_uub t ht
  have hd_bound : ∀ t > t₁, eL t ≠ 0 →
      |(p.gAlpha / v t) * (dL t - dHatA t)| ≤ ka := by
    intro t ht _
    have ht_ge_t₀ : t₀ ≤ t := ht₁_ge.trans ht.le
    have hcoeff : p.gAlpha / v t ≤ p.gAlpha / vMin :=
      div_le_div_of_nonneg_left p.hgAlpha.le hvMin (hv_ge t ht_ge_t₀)
    have hed_le : |dL t - dHatA t| ≤ etaBar / (Ld * (p.gAlpha / vMax)) + eps :=
      hed_uub t ht.le
    rw [abs_mul, abs_of_pos (div_pos p.hgAlpha (hv_pos t ht_ge_t₀))]
    exact (mul_le_mul hcoeff hed_le (abs_nonneg _) (div_pos p.hgAlpha hvMin).le).trans hka
  have heL_cont₁ : ContinuousOn eL (Set.Ici t₁) :=
    heL_cont.mono (Set.Ici_subset_Ici.mpr ht₁_ge)
  have heL_deriv₁ : ∀ t > t₁, eL t ≠ 0 →
      HasDerivAt eL (-(1 / Tc + ka) * Dynamics.phiOne (eL t) +
        (p.gAlpha / v t) * (dL t - dHatA t)) t := fun t ht hne ↦ by
    simpa only [un1Nonvanishing_def] using heL t (ht₁_ge.trans_lt ht) hne
  exact ⟨hed_zA, Dynamics.predefinedTime_stabilization_nonvanishing_one_trajectory
    hTc le_rfl heL_cont₁ heL_deriv₁ hd_bound⟩

/-- Closed-loop Step 2 specialization connecting `ndob_predefinedTime_reaching_after_transient`
directly to the traction slip dynamics `slipDeriv`, `attackTorqueDob`, `dobLumpedDist`, and
`ndobStateDerivExact`: along any braking trajectory `(v(t), λ(t))` (`v(t) ∈ [vMin, vMax]`) where
off the lockup surface (`λ(t) ≠ 1`) the slip satisfies `\eqref{eq:tractionDyn2}b` under
`attackTorqueDob` with `un1Nonvanishing` and `zA` satisfies `ndobStateDerivExact` (and on the
sliding manifold `dHatA = zA + Ld * (λ - 1)` maintains its continuous Filippov equivalent-control
observer law), `λ(t)` reaches lockup `1` by `t₁ + Tc`. -/
theorem ndob_closedLoop_predefinedTime_reaching
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ} {nuHat : ℝ} {dv dw : ℝ → ℝ → ℝ}
    {t₀ Ld vMin vMax etaBar eps Tc ka : ℝ}
    (hLd : 0 < Ld) (hvMin : 0 < vMin) (hv : vMin ≤ vMax) (hEta : 0 ≤ etaBar)
    (heps : 0 < eps) (hTc : 0 < Tc)
    {v slip zA dHatA ddL : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ici t₀))
    (hv_ge : ∀ t ≥ t₀, vMin ≤ v t)
    (hv_le : ∀ t ≥ t₀, v t ≤ vMax)
    (hslip_cont : ContinuousOn slip (Set.Ici t₀))
    (hdHat : ∀ s, dHatA s = zA s + Ld * lockupError (slip s))
    (hslip_ode : ∀ t > t₀, lockupError (slip t) ≠ 0 →
      HasDerivAt slip
        (slipDeriv p mu dv dw
          (attackTorqueDob p.gAlpha nuHat muHat
            (un1Nonvanishing Tc ka (lockupError (slip t))) (v t) (slip t) (dHatA t))
          t (v t) (slip t)) t)
    (hz_off : ∀ t > t₀, lockupError (slip t) ≠ 0 →
      HasDerivAt zA
        (ndobStateDerivExact p.gAlpha Ld
          (un1Nonvanishing Tc ka (lockupError (slip t))) (zA t) (v t) (slip t)) t)
    (hdHat_on : ∀ t ≥ t₀, (t = t₀ ∨ lockupError (slip t) = 0) →
      HasDerivAt dHatA
        (Ld * (p.gAlpha / v t) *
          (dobLumpedDist p mu muHat nuHat dv dw t (v t) (slip t) - dHatA t)) t)
    (hdL : ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ dobLumpedDist p mu muHat nuHat dv dw s (v s) (slip s)) (ddL t) t)
    (hddL_cont : ContinuousOn ddL (Set.Ici t₀))
    (hddL_bound : ∀ t ≥ t₀, |ddL t| ≤ etaBar)
    (hka : (p.gAlpha / vMin) * (etaBar / (Ld * (p.gAlpha / vMax)) + eps) ≤ ka) :
    let dL := fun s ↦ dobLumpedDist p mu muHat nuHat dv dw s (v s) (slip s)
    let t₁ := t₀ + Dynamics.observerTransientTime Ld (p.gAlpha / vMax) |dL t₀ - dHatA t₀| eps
    (∀ t ≥ t₁, |lockupError (slip t)| ≤ |lockupError (slip t₁)|) ∧
    (∀ t ≥ t₁ + Tc, slip t = 1) := by
  let dL : ℝ → ℝ := fun s ↦ dobLumpedDist p mu muHat nuHat dv dw s (v s) (slip s)
  let eL : ℝ → ℝ := fun s ↦ lockupError (slip s)
  have hv_pos : ∀ t ≥ t₀, 0 < v t := fun t ht ↦ lt_of_lt_of_le hvMin (hv_ge t ht)
  have heL_cont : ContinuousOn eL (Set.Ici t₀) := hslip_cont.sub continuousOn_const
  have heL_off : ∀ t > t₀, eL t ≠ 0 →
      HasDerivAt eL (un1Nonvanishing Tc ka (eL t) + (p.gAlpha / v t) * (dL t - dHatA t)) t := by
    intro t ht hne
    have h1 := (hslip_ode t ht hne).sub_const 1
    have h2 : slipDeriv p mu dv dw
        (attackTorqueDob p.gAlpha nuHat muHat
          (un1Nonvanishing Tc ka (eL t)) (v t) (slip t) (dHatA t)) t (v t) (slip t) =
        un1Nonvanishing Tc ka (eL t) + (p.gAlpha / v t) * (dL t - dHatA t) := by
      rw [slipDeriv_attackTorqueDob_eq p mu muHat nuHat dv dw _ t (hv_pos t ht.le).ne',
        dobInducedErrorRHS_eq_lumped]
    rwa [h2] at h1
  have hdHat_deriv : ∀ t ≥ t₀,
      HasDerivAt dHatA (Ld * (p.gAlpha / v t) * (dL t - dHatA t)) t := by
    intro t ht
    by_cases ht_eq : t = t₀
    · exact hdHat_on t ht (Or.inl ht_eq)
    · have ht_gt : t₀ < t := lt_of_le_of_ne ht (Ne.symm ht_eq)
      by_cases hne : eL t = 0
      · exact hdHat_on t ht (Or.inr hne)
      · have hz' : HasDerivAt zA (-Ld * un1Nonvanishing Tc ka (eL t)) t := by
          have hraw := hz_off t ht_gt hne
          rwa [ndobStateDerivExact_eq_simplified] at hraw
        exact hasDerivAt_ndobEstimate (p := p)
          (u := fun s ↦ un1Nonvanishing Tc ka (eL s)) hdHat (heL_off t ht_gt hne) hz'
  have hres := ndob_predefinedTime_reaching_after_transient hLd hvMin hv hEta heps hTc
    hv_cont hv_ge hv_le hddL_cont hddL_bound hdHat heL_cont heL_off hdHat_deriv hdL hka
  exact ⟨hres.2.1, fun t ht ↦ (lockupError_eq_zero_iff _).mp (hres.2.2.2 t ht)⟩

/-! ### 3. Three-Parameter Burckhardt Friction Model and Simulation Parameters -/

/-- Parameters of the three-parameter Burckhardt tire-road friction model
$\mu(\lambda) = c_1 (1 - \exp(-c_2 \lambda)) - c_3 \lambda$ (Section 6). -/
@[ext]
structure BurckhardtParams where
  /-- Peak/asymptotic exponential scale coefficient $c_1$. -/
  c1 : ℝ
  /-- Exponential rise rate $c_2$. -/
  c2 : ℝ
  /-- Linear high-slip decay slope $c_3$. -/
  c3 : ℝ

/-- Three-parameter Burckhardt longitudinal tire-road friction coefficient
$\mu(\lambda) = c_1 (1 - \exp(-c_2 \lambda)) - c_3 \lambda$. -/
noncomputable def burckhardtFriction (bp : BurckhardtParams) (slip : ℝ) : ℝ :=
  bp.c1 * (1 - Real.exp (-bp.c2 * slip)) - bp.c3 * slip

@[simp]
lemma burckhardtFriction_def (bp : BurckhardtParams) (slip : ℝ) :
    burckhardtFriction bp slip = bp.c1 * (1 - Real.exp (-bp.c2 * slip)) - bp.c3 * slip :=
  rfl

lemma burckhardtFriction_zero (bp : BurckhardtParams) :
    burckhardtFriction bp 0 = 0 := by
  simp [burckhardtFriction_def]

theorem continuous_burckhardtFriction (bp : BurckhardtParams) :
    Continuous (burckhardtFriction bp) := by
  have hfun : burckhardtFriction bp =
      fun slip ↦ bp.c1 * (1 - Real.exp (-bp.c2 * slip)) - bp.c3 * slip :=
    funext fun slip ↦ burckhardtFriction_def bp slip
  rw [hfun]
  exact (continuous_const.mul (continuous_const.sub
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
    (continuous_const.mul continuous_id)

lemma continuousOn_burckhardtFriction_Icc (bp : BurckhardtParams) :
    ContinuousOn (burckhardtFriction bp) (Set.Icc 0 1) :=
  (continuous_burckhardtFriction bp).continuousOn

/-- Dry asphalt Burckhardt friction parameters from Table I:
$c_1 = 1.28$, $c_2 = 23.99$, $c_3 = 0.52$. -/
noncomputable def dryAsphaltBurckhardtParams : BurckhardtParams :=
  ⟨128 / 100, 2399 / 100, 52 / 100⟩

/-- Wet asphalt Burckhardt friction parameters from Table I:
$c_1' = 0.86$, $c_2' = 33.82$, $c_3' = 0.35$. -/
noncomputable def wetAsphaltBurckhardtParams : BurckhardtParams :=
  ⟨86 / 100, 3382 / 100, 35 / 100⟩

/-- Dry asphalt Burckhardt friction curve $\mu_{\mathrm{dry}}(\lambda)$. -/
noncomputable def dryAsphaltFriction : ℝ → ℝ :=
  burckhardtFriction dryAsphaltBurckhardtParams

/-- Wet asphalt Burckhardt friction curve $\mu_{\mathrm{wet}}(\lambda)$. -/
noncomputable def wetAsphaltFriction : ℝ → ℝ :=
  burckhardtFriction wetAsphaltBurckhardtParams

/-- Lower bound check for `burckhardtFriction`: whenever
$c_3 \le c_1(1 - \exp(-c_2\lambda)) / \lambda$ for $\lambda > 0$,
`burckhardtFriction bp slip ≥ 0`. -/
lemma burckhardtFriction_nonneg_of_coeff {bp : BurckhardtParams} {slip : ℝ}
    (hs_pos : 0 < slip) (hdom : bp.c3 ≤ bp.c1 * (1 - Real.exp (-bp.c2 * slip)) / slip) :
    0 ≤ burckhardtFriction bp slip := by
  have hmul := (le_div_iff₀ hs_pos).mp hdom
  rw [burckhardtFriction_def]
  linarith

lemma dryAsphaltFriction_pos_at_half : 0 < dryAsphaltFriction (1 / 2) := by
  rw [dryAsphaltFriction, burckhardtFriction_def, dryAsphaltBurckhardtParams]
  have hexp_le : Real.exp (-(2399 / 100 : ℝ) * (1 / 2)) ≤ 1 / 2 := by
    have harg : (-(2399 / 100 : ℝ) * (1 / 2)) ≤ -1 := by norm_num
    have hexp1 : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) h2
    exact (Real.exp_le_exp.mpr harg).trans (hexp1 ▸ hinv.le)
  norm_num at *
  linarith

/-- Simulation settling-time parameter from Table I: $T_c = 0.95$. -/
noncomputable def benchmarkSimSettlingTime : ℝ := 95 / 100

/-- Simulation fractional exponent parameter from Table I: $p = 0.15$. -/
noncomputable def benchmarkSimExponent : ℝ := 15 / 100

/-- Simulation NDOB gain parameter from Table I: $L_d = 2.65$. -/
noncomputable def benchmarkSimObserverGain : ℝ := 265 / 100

/-- Simulation actuator time constant from Table I:
$\tau_f = 16\,\mathrm{ms}$. -/
noncomputable def benchmarkSimActuatorTau : ℝ := 16 / 1000

/-- Simulation actuator deadtime from Table I:
$\delta_f = 15\,\mathrm{ms}$. -/
noncomputable def benchmarkSimActuatorDelta : ℝ := 15 / 1000

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint non-vacuity witness showing that all standing assumptions of Propositions 1–3 hold
simultaneously on a genuine non-degenerate physical instance (`benchmarkQuarterCarParams`,
`dryAsphaltFriction`, nonzero force/torque disturbances, `vMin = 10`, `vMax = 25`,
`Tc = 95 / 100`, `pExp = 15 / 100`) and produce strictly positive gain thresholds `kStarPrime` and
`kStar`. -/
theorem prop2_joint_nonvacuity_witness :
    let p := benchmarkQuarterCarParams
    let mu := dryAsphaltFriction
    let muHat : ℝ → ℝ := fun _ ↦ 0
    let dv : ℝ → ℝ → ℝ := fun t v ↦ Real.sin (t + v)
    let dw : ℝ → ℝ → ℝ := fun t ω ↦ Real.cos (t - ω)
    ContinuousOn mu (Set.Icc 0 1) ∧ ContinuousOn muHat (Set.Icc 0 1) ∧
    HasUniformDistBounds dv dw 1 1 p.r ∧
    0 < (10 : ℝ) ∧ (10 : ℝ) ≤ 25 ∧
    0 < benchmarkSimSettlingTime ∧ benchmarkSimSettlingTime < 1 ∧
    0 < benchmarkSimExponent ∧ benchmarkSimExponent < 1 ∧
    0 < kStarPrime p mu 1 10 ∧
    0 < kStar p mu muHat 15 1 1 10 ∧
    (!₂[(20 : ℝ), 1 / 2] ∈ vecBrakingDomain 10 25) ∧
    (!₂[(20 : ℝ), 1] ∈ vecLockupManifold 10 25) := by
  refine ⟨continuousOn_burckhardtFriction_Icc dryAsphaltBurckhardtParams, continuousOn_const,
    ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t v ω _
    exact ⟨Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩
  · simp only [benchmarkSimSettlingTime]; norm_num
  · simp only [benchmarkSimSettlingTime]; norm_num
  · simp only [benchmarkSimExponent]; norm_num
  · simp only [benchmarkSimExponent]; norm_num
  · have hpos_m : 0 ≤ frictionAbsMax dryAsphaltFriction :=
      frictionAbsMax_nonneg (continuousOn_burckhardtFriction_Icc dryAsphaltBurckhardtParams)
    rw [kStarPrime_def]
    have hM := benchmarkQuarterCarParams.hM
    have hg := benchmarkQuarterCarParams.hgAlpha
    have hnum : 0 < benchmarkQuarterCarParams.M * benchmarkQuarterCarParams.gAlpha *
        frictionAbsMax dryAsphaltFriction + 1 := by
      have h1 : 0 ≤ benchmarkQuarterCarParams.M * benchmarkQuarterCarParams.gAlpha *
          frictionAbsMax dryAsphaltFriction :=
        mul_nonneg (mul_pos hM hg).le hpos_m
      linarith
    exact div_pos hnum (by positivity)
  · have hmu_c := continuousOn_burckhardtFriction_Icc dryAsphaltBurckhardtParams
    have hpos_p : 0 < kStarPrime benchmarkQuarterCarParams dryAsphaltFriction 1 10 := by
      have hpos_m : 0 ≤ frictionAbsMax dryAsphaltFriction := frictionAbsMax_nonneg hmu_c
      rw [kStarPrime_def]
      have hM := benchmarkQuarterCarParams.hM
      have hg := benchmarkQuarterCarParams.hgAlpha
      have h1 : 0 ≤ benchmarkQuarterCarParams.M * benchmarkQuarterCarParams.gAlpha *
          frictionAbsMax dryAsphaltFriction :=
        mul_nonneg (mul_pos hM hg).le hpos_m
      exact div_pos (by linarith) (by positivity)
    rw [kStar_def]
    have hterm2 : 0 ≤ (benchmarkQuarterCarParams.gAlpha / 10) *
        (|(15 : ℝ)| * frictionAbsMax (fun _ ↦ 0) +
          benchmarkQuarterCarParams.inertiaRatio * frictionAbsMax dryAsphaltFriction +
          benchmarkQuarterCarParams.r * 1 /
            (benchmarkQuarterCarParams.J * benchmarkQuarterCarParams.gAlpha)) := by
      have h1 : 0 ≤ |(15 : ℝ)| * frictionAbsMax (fun _ ↦ 0) :=
        mul_nonneg (abs_nonneg _) (frictionAbsMax_nonneg continuousOn_const)
      have h2 : 0 ≤ benchmarkQuarterCarParams.inertiaRatio * frictionAbsMax dryAsphaltFriction :=
        mul_nonneg benchmarkQuarterCarParams.inertiaRatio_pos.le (frictionAbsMax_nonneg hmu_c)
      have h3 : 0 ≤ benchmarkQuarterCarParams.r * 1 /
          (benchmarkQuarterCarParams.J * benchmarkQuarterCarParams.gAlpha) :=
        div_nonneg (mul_nonneg benchmarkQuarterCarParams.hr.le zero_le_one)
          (mul_pos benchmarkQuarterCarParams.hJ benchmarkQuarterCarParams.hgAlpha).le
      exact mul_nonneg (div_pos benchmarkQuarterCarParams.hgAlpha (by norm_num)).le
        (add_nonneg (add_nonneg h1 h2) h3)
    linarith
  · rw [mem_vecBrakingDomain_iff]
    change (20 : ℝ) ∈ Set.Icc (10 : ℝ) 25 ∧ (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    constructor <;> constructor <;> norm_num
  · rw [mem_vecLockupManifold_iff]
    change (20 : ℝ) ∈ Set.Icc (10 : ℝ) 25 ∧ (1 : ℝ) = 1
    exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩

/-- Explicit Filippov sliding-mode trajectory witness confirming joint non-vacuity of
`ndob_predefinedTime_reaching_after_transient` on `benchmarkQuarterCarParams` with a non-locked
initial error $e_L(0) = -1/2 \neq 0$, a time-varying disturbance $d_L(t) = -t$ with nonzero
derivative $\dot{d}_L(t) = -1 \neq 0$, and exact finite-time lockup reaching before
$t_1 + T_c$. -/
theorem ndob_predefinedTime_reaching_nonvacuity_witness :
    ∃ (p : QuarterCarParams) (t₀ Ld vMin vMax etaBar eps Tc ka : ℝ)
      (v eL zA dHatA dL ddL : ℝ → ℝ),
      0 < Ld ∧ 0 < vMin ∧ vMin ≤ vMax ∧ 0 ≤ etaBar ∧ 0 < eps ∧ 0 < Tc ∧
      eL t₀ ≠ 0 ∧ ddL t₀ ≠ 0 ∧
      ContinuousOn v (Set.Ici t₀) ∧
      (∀ t ≥ t₀, vMin ≤ v t) ∧ (∀ t ≥ t₀, v t ≤ vMax) ∧
      ContinuousOn ddL (Set.Ici t₀) ∧
      (∀ t ≥ t₀, |ddL t| ≤ etaBar) ∧
      (∀ s, dHatA s = zA s + Ld * eL s) ∧
      ContinuousOn eL (Set.Ici t₀) ∧
      (∀ t > t₀, eL t ≠ 0 → HasDerivAt eL
        (un1Nonvanishing Tc ka (eL t) + (p.gAlpha / v t) * (dL t - dHatA t)) t) ∧
      (∀ t ≥ t₀, HasDerivAt dHatA (Ld * (p.gAlpha / v t) * (dL t - dHatA t)) t) ∧
      (∀ t ≥ t₀, HasDerivAt dL (ddL t) t) ∧
      (p.gAlpha / vMin) * (etaBar / (Ld * (p.gAlpha / vMax)) + eps) ≤ ka ∧
      (∀ t ≥ t₀ + Dynamics.observerTransientTime Ld (p.gAlpha / vMax) |dL t₀ - dHatA t₀| eps + Tc,
        eL t = 0) := by
  let p := benchmarkQuarterCarParams
  let c₀ : ℝ := 3 - Real.exp (-1 / 2)
  let uAux : ℝ → ℝ := fun t ↦ 3 - c₀ * Real.exp (-t)
  let eL : ℝ → ℝ := fun t ↦ Real.log (min 1 (uAux t))
  let dL : ℝ → ℝ := fun t ↦ -t
  let ddL : ℝ → ℝ := fun _ ↦ -1
  let dHatA : ℝ → ℝ := fun t ↦ 1 - t
  let zA : ℝ → ℝ := fun t ↦ dHatA t - eL t
  have hexp_lt_one : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    linarith
  have huAux_pos : ∀ t ≥ (0 : ℝ), 0 < uAux t := by
    intro t ht
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul_le : c₀ * Real.exp (-t) ≤ c₀ :=
      mul_le_of_le_one_right hc₀_pos.le hexp_le
    have hexp_half_pos : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
    dsimp [uAux, c₀] at *
    linarith
  have heL_zero : eL 0 = -1 / 2 := by
    have hu0 : uAux 0 = Real.exp (-1 / 2 : ℝ) := by
      dsimp [uAux, c₀]
      rw [neg_zero, Real.exp_zero]
      ring
    rw [show eL 0 = Real.log (min 1 (uAux 0)) from rfl, hu0, min_eq_right hexp_lt_one.le,
      Real.log_exp]
  have huAux_cont : Continuous uAux :=
    continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have heL_cont : ContinuousOn eL (Set.Ici 0) := by
    refine ContinuousOn.log (continuous_const.min huAux_cont).continuousOn ?_
    intro t ht
    exact (lt_min zero_lt_one (huAux_pos t ht)).ne'
  have heL_deriv : ∀ t > (0 : ℝ), eL t ≠ 0 →
      HasDerivAt eL
        (un1Nonvanishing 1 2 (eL t) + (p.gAlpha / p.gAlpha) * (dL t - dHatA t)) t := by
    intro t ht hne
    have hut_pos : 0 < uAux t := huAux_pos t ht.le
    have hut_lt_one : uAux t < 1 := by
      by_contra! hge
      apply hne
      change Real.log (min 1 (uAux t)) = 0
      rw [min_eq_left hge, Real.log_one]
    have heL_neg : eL t < 0 := by
      change Real.log (min 1 (uAux t)) < 0
      rw [min_eq_right hut_lt_one.le]
      exact Real.log_neg hut_pos hut_lt_one
    have hev : eL =ᶠ[𝓝 t] fun s ↦ Real.log (uAux s) := by
      have hopen : IsOpen {s : ℝ | uAux s < 1} := isOpen_lt huAux_cont continuous_const
      filter_upwards [hopen.mem_nhds hut_lt_one] with s hs
      change Real.log (min 1 (uAux s)) = Real.log (uAux s)
      rw [min_eq_right (le_of_lt hs)]
    have hu_deriv : HasDerivAt uAux (c₀ * Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t := h1.exp
      have h3 : HasDerivAt (fun s : ℝ ↦ c₀ * Real.exp (-s)) (c₀ * (Real.exp (-t) * (-1))) t :=
        h2.const_mul c₀
      exact (hasDerivAt_const t (3 : ℝ)).sub h3 |>.congr_deriv (by ring)
    have hlog_deriv : HasDerivAt (fun s ↦ Real.log (uAux s)) ((c₀ * Real.exp (-t)) / uAux t) t :=
      hu_deriv.log hut_pos.ne'
    have hrhs_eq : (c₀ * Real.exp (-t)) / uAux t =
        un1Nonvanishing 1 2 (eL t) + (p.gAlpha / p.gAlpha) * (dL t - dHatA t) := by
      have heL_eq : eL t = Real.log (uAux t) := by
        change Real.log (min 1 (uAux t)) = Real.log (uAux t)
        rw [min_eq_right hut_lt_one.le]
      rw [un1Nonvanishing_def, Dynamics.phiOne_of_neg heL_neg, heL_eq,
        Real.exp_neg (Real.log (uAux t)), Real.exp_log hut_pos, div_self p.gAlpha_ne_zero]
      have hu_sub : c₀ * Real.exp (-t) = 3 - uAux t := by
        dsimp [uAux]
        ring
      rw [hu_sub]
      dsimp [dL, dHatA]
      field_simp [hut_pos.ne']
      ring
    rw [hrhs_eq] at hlog_deriv
    exact hlog_deriv.congr_of_eventuallyEq hev
  have hdHat_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt dHatA (1 * (p.gAlpha / p.gAlpha) * (dL t - dHatA t)) t := by
    intro t _
    rw [div_self p.gAlpha_ne_zero]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    exact h1.congr_deriv (by dsimp [dL, dHatA]; ring)
  have hdL_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt dL (ddL t) t := fun t _ ↦ (hasDerivAt_id t).neg
  have hka_ineq :
      (p.gAlpha / p.gAlpha) * ((1 : ℝ) / (1 * (p.gAlpha / p.gAlpha)) + 1) ≤ (2 : ℝ) := by
    rw [div_self p.gAlpha_ne_zero]
    norm_num
  have hdHat_eq : ∀ s, dHatA s = zA s + 1 * eL s := fun s ↦ by dsimp [zA]; ring
  have hv_ge : ∀ t ≥ (0 : ℝ), p.gAlpha ≤ p.gAlpha := fun _ _ ↦ le_rfl
  have hv_le : ∀ t ≥ (0 : ℝ), p.gAlpha ≤ p.gAlpha := fun _ _ ↦ le_rfl
  have hddL_bound : ∀ t ≥ (0 : ℝ), |ddL t| ≤ 1 := fun _ _ ↦ by simp [ddL]
  have hreach := (ndob_predefinedTime_reaching_after_transient
    (p := p) (t₀ := 0) (Ld := 1) (vMin := p.gAlpha) (vMax := p.gAlpha)
    (etaBar := 1) (eps := 1) (Tc := 1) (ka := 2)
    one_pos p.hgAlpha le_rfl zero_le_one one_pos one_pos
    continuousOn_const hv_ge hv_le continuousOn_const hddL_bound hdHat_eq
    heL_cont heL_deriv hdHat_deriv hdL_deriv hka_ineq).2.2.2
  refine ⟨p, 0, 1, p.gAlpha, p.gAlpha, 1, 1, 1, 2,
    (fun _ ↦ p.gAlpha), eL, zA, dHatA, dL, ddL,
    one_pos, p.hgAlpha, le_rfl, zero_le_one, one_pos, one_pos,
    by rw [heL_zero]; norm_num, by simp [ddL],
    continuousOn_const, hv_ge, hv_le, continuousOn_const, hddL_bound,
    hdHat_eq, heL_cont, heL_deriv, hdHat_deriv, hdL_deriv, hka_ineq, hreach⟩

end Papers.arxiv_2112_09229
