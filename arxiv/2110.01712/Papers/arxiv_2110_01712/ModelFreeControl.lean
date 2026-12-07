module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Fliess, Cédric Join, Alberto
   d'Onofrio, "Feedback control of social distancing for COVID-19 via elementary formulae",
   arXiv:2110.01712 (v2), https://arxiv.org/abs/2110.01712, DOI:
   https://doi.org/10.1016/j.ifacol.2022.09.134. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01712.FlatnessControl
public import Papers.arxiv_2110_01712.Models
public import PaperLib.Optimization.ModelFreeControl.Basic
public import PaperLib.Optimization.ModelFreeControl.Estimator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model-Free Control, Intelligent Proportional Regulation, and Algebraic Estimators

This module formalizes Sections 4 and 5 (``, ``) of Fliess, Join, and
d'Onofrio (`arXiv:2110.01712v2`) on top of `PaperLib.Optimization.ModelFreeControl`:

1. **Ultra-local tracking error decomposition (`\eqref{ul}`)**:
   - Tracking error `deltaI`, perturbed control `closedLoopBeta`, and exact SIR ultra-local
     remainder `sirUltraLocalRemainder` (`sir_ultraLocal_decomposition`).
2. **Intelligent proportional (iP) controller (`\eqref{ip}`) and closed-loop stability**:
   - `sirIpDeltaBeta` and its bridge `sirIpDeltaBeta_eq_ipControl` to `Dynamics.ipControl`.
   - Closed-loop tracking error ODE `sirIp_closedLoop_error_ode` (`d/dt ΔI + K_P ΔI = F - F_est`).
   - Exact disturbance cancellation `sirIp_closedLoop_exact_decay`, exponential ISS bound
     `sirIp_closedLoop_iss_bound`, and CICS asymptotic convergence `sirIp_closedLoop_cics`.
3. **Sliding-window algebraic remainder estimator (`CovidMATHMOD22_arXiv.tex:257`)**:
   - Verbatim formula `fEstPaper`, equivalence `fEstPaper_eq_mfcAlgebraicEst_at_window` at
     `t = τ`, and counterexample `erratum_fEstPaper_counterexample` for `t ≠ τ` alongside exact
     constant recovery via `Dynamics.mfcAlgebraicEst_eq_const`.
4. **Algebraic estimation of the recovery rate `γ` (`\eqref{estim}`)**:
   - Verbatim `gammaEstPaper`, sign-corrected `gammaEstRepaired`, exact recovery
     `gammaEstRepaired_exact`, derivative-estimation error bound `gammaEstRepaired_error_bound`,
     and counterexample `erratum_estim_counterexample`.

## Main declarations

* `deltaI`, `closedLoopBeta`, `sirUltraLocalRemainder`, `sir_ultraLocal_decomposition`.
* `sirIpDeltaBeta`, `sirIpDeltaBeta_eq_ipControl`, `sirIp_closedLoop_error_ode`,
  `sirIp_closedLoop_exact_decay`, `sirIp_closedLoop_iss_bound`, `sirIp_closedLoop_cics`.
* `fEstPaper`, `fEstPaper_eq_mfcAlgebraicEst_at_window`, `erratum_fEstPaper_counterexample`.
* `gammaEstPaper`, `gammaEstRepaired`, `gammaEstRepaired_exact`, `gammaEstRepaired_error_bound`,
  `erratum_estim_counterexample`.

## Source correspondence

- `CovidMATHMOD22_arXiv.tex` (`arXiv:2110.01712v2`, Sections
  `` and ``):
  - `\eqref{ul}`: `deltaI`, `closedLoopBeta`, `sirUltraLocalRemainder`,
    `sir_ultraLocal_decomposition`.
  - `\eqref{ip}` & stability (`CovidMATHMOD22_arXiv.tex:261-265`): `sirIpDeltaBeta`,
    `sirIp_closedLoop_error_ode`, `sirIp_closedLoop_exact_decay`, `sirIp_closedLoop_iss_bound`,
    `sirIp_closedLoop_cics`.
  - Algebraic estimator (`CovidMATHMOD22_arXiv.tex:257`): `fEstPaper`,
    `fEstPaper_eq_mfcAlgebraicEst_at_window`, `erratum_fEstPaper_counterexample`.
  - `\eqref{estim}` (`CovidMATHMOD22_arXiv.tex:277`): `gammaEstPaper`, `gammaEstRepaired`,
    `gammaEstRepaired_exact`, `gammaEstRepaired_error_bound`, `erratum_estim_counterexample`.

## Formalization Notes

- In `CovidMATHMOD22_arXiv.tex:257`, the sliding-window integral over `[t - τ, t]` writes
  unshifted `[0, τ]` polynomial weights `(t - 2 * σ)` and `σ * (τ - σ)` instead of
  `(2 * t - τ - 2 * σ)` and `(σ - t + τ) * (t - σ)`; `erratum_fEstPaper_counterexample` exhibits
  `t = 2, τ = 1` where `fEstPaper` evaluates to `10` for constant `F ≡ 1`, while
  `Dynamics.mfcAlgebraicEst` recovers `1`.
- In `\eqref{estim}` (`CovidMATHMOD22_arXiv.tex:277`), `γ_est = (dI_est - β * I * S) / I`
  inherits the sign reversal from `\eqref{bb}`; `erratum_estim_counterexample` exhibits an
  interior normalized SIR trajectory where exact derivative estimation gives
  `gammaEstPaper ≠ γ 0` while `gammaEstRepaired` recovers `γ 0` exactly.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2110_01712

/-! ### 1. Ultra-Local Model and Intelligent Proportional Tracking Control -/

section UltraLocalAndIP

/-- Infectious tracking error `ΔI(t) = I(t) - I_reference(t)`. -/
noncomputable def deltaI (I : ℝ → ℝ) (I₀ lam t : ℝ) : ℝ :=
  I t - iRef I₀ lam t

/-- Definitional expression for `deltaI`. -/
theorem deltaI_def (I : ℝ → ℝ) (I₀ lam t : ℝ) :
    deltaI I I₀ lam t = I t - iRef I₀ lam t := by rfl

/-- Pointwise evaluation of `deltaI`. -/
@[simp, grind =]
lemma deltaI_apply (I : ℝ → ℝ) (I₀ lam t : ℝ) :
    deltaI I I₀ lam t = I t - iRef I₀ lam t := by rfl

/-- Perturbed closed-loop control `β(t) = β_flat(t) + Δβ(t)`. -/
noncomputable def closedLoopBeta (gamma I₀ lam : ℝ) (deltaBeta : ℝ → ℝ) (t : ℝ) : ℝ :=
  betaFlat gamma I₀ lam t + deltaBeta t

/-- Definitional expression for `closedLoopBeta`. -/
theorem closedLoopBeta_def (gamma I₀ lam : ℝ) (deltaBeta : ℝ → ℝ) (t : ℝ) :
    closedLoopBeta gamma I₀ lam deltaBeta t = betaFlat gamma I₀ lam t + deltaBeta t := by rfl

/-- Pointwise evaluation of `closedLoopBeta`. -/
@[simp, grind =]
lemma closedLoopBeta_apply (gamma I₀ lam : ℝ) (deltaBeta : ℝ → ℝ) (t : ℝ) :
    closedLoopBeta gamma I₀ lam deltaBeta t = betaFlat gamma I₀ lam t + deltaBeta t := by rfl

/-- Exact discrepancy term `F(t)` putting the SIR infection tracking error `ΔI` into the
first-order ultra-local form `d/dt ΔI(t) = F(t) + a * Δβ(t)`. -/
noncomputable def sirUltraLocalRemainder (a gamma I₀ lam : ℝ) (beta S I : ℝ → ℝ) (t : ℝ) : ℝ :=
  (beta t * I t * S t - gamma * I t) - (-lam * iRef I₀ lam t) -
    a * (beta t - betaFlat gamma I₀ lam t)

/-- Definitional expression for `sirUltraLocalRemainder`. -/
theorem sirUltraLocalRemainder_def (a gamma I₀ lam : ℝ) (beta S I : ℝ → ℝ) (t : ℝ) :
    sirUltraLocalRemainder a gamma I₀ lam beta S I t =
      (beta t * I t * S t - gamma * I t) - (-lam * iRef I₀ lam t) -
        a * (beta t - betaFlat gamma I₀ lam t) := by rfl

/-- Pointwise evaluation of `sirUltraLocalRemainder`. -/
@[simp, grind =]
lemma sirUltraLocalRemainder_apply (a gamma I₀ lam : ℝ) (beta S I : ℝ → ℝ) (t : ℝ) :
    sirUltraLocalRemainder a gamma I₀ lam beta S I t =
      (beta t * I t * S t - gamma * I t) - (-lam * iRef I₀ lam t) -
        a * (beta t - betaFlat gamma I₀ lam t) := by rfl

/-- **Exact ultra-local decomposition of the SIR tracking error (`\eqref{ul}`)**: along any
trajectory solving `HasDerivAt I (beta t * I t * S t - gamma * I t) t` with
`beta t = betaFlat gamma I₀ lam t + deltaBeta t`, the tracking error `deltaI I I₀ lam` solves
`HasDerivAt (deltaI I I₀ lam) (F t + a * deltaBeta t) t` with
`F = sirUltraLocalRemainder a gamma I₀ lam beta S I`. -/
theorem sir_ultraLocal_decomposition {a gamma I₀ lam : ℝ} {beta S I deltaBeta : ℝ → ℝ} {t : ℝ}
    (hbeta : beta t = betaFlat gamma I₀ lam t + deltaBeta t)
    (hI : HasDerivAt I (beta t * I t * S t - gamma * I t) t) :
    HasDerivAt (fun s ↦ deltaI I I₀ lam s)
      (sirUltraLocalRemainder a gamma I₀ lam beta S I t + a * deltaBeta t) t := by
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
      (-lam * Real.exp (-lam * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    simpa [mul_comm] using hlin.exp
  have href_deriv : HasDerivAt (iRef I₀ lam) (-lam * iRef I₀ lam t) t := by
    have hfun : iRef I₀ lam = fun s ↦ I₀ * Real.exp (-lam * s) := funext fun s ↦ iRef_apply I₀ lam s
    rw [iRef_apply, hfun]
    refine (hexp_deriv.const_mul I₀).congr_deriv ?_
    ring
  have hfun : (fun s ↦ deltaI I I₀ lam s) = fun s ↦ I s - iRef I₀ lam s := rfl
  rw [hfun]
  refine (hI.sub href_deriv).congr_deriv ?_
  rw [sirUltraLocalRemainder_apply, hbeta]
  ring

/-- **Intelligent proportional (iP) control increment (`\eqref{ip}`)**:
`Δβ(t) = -(F_est(t) + K_P * ΔI(t)) / a`. -/
noncomputable def sirIpDeltaBeta (a K_P : ℝ) (F_est deltaI : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(F_est t + K_P * deltaI t) / a

/-- Definitional expression for `sirIpDeltaBeta`. -/
theorem sirIpDeltaBeta_def (a K_P : ℝ) (F_est deltaI : ℝ → ℝ) (t : ℝ) :
    sirIpDeltaBeta a K_P F_est deltaI t = -(F_est t + K_P * deltaI t) / a := by rfl

/-- Pointwise evaluation of `sirIpDeltaBeta`. -/
@[simp, grind =]
lemma sirIpDeltaBeta_apply (a K_P : ℝ) (F_est deltaI : ℝ → ℝ) (t : ℝ) :
    sirIpDeltaBeta a K_P F_est deltaI t = -(F_est t + K_P * deltaI t) / a := by rfl

/-- Equivalence between `sirIpDeltaBeta` and `Dynamics.ipControl` from
`PaperLib.Optimization.ModelFreeControl.Basic`. -/
theorem sirIpDeltaBeta_eq_ipControl (a K_P I₀ lam : ℝ) (F_est I : ℝ → ℝ) (t : ℝ) :
    sirIpDeltaBeta a K_P F_est (fun s ↦ deltaI I I₀ lam s) t =
      Dynamics.ipControl a K_P (iRef I₀ lam)
        (fun s ↦ F_est s + deriv (iRef I₀ lam) s) I t := by
  rw [sirIpDeltaBeta_apply, Dynamics.ipControl_apply, deltaI_apply]
  ring

/-- **Closed-loop tracking error ODE**: under the ultra-local model `\eqref{ul}` and the iP law
`\eqref{ip}` with `a ≠ 0`, `HasDerivAt ΔI (-K_P * ΔI t + (F t - F_est t)) t`. -/
theorem sirIp_closedLoop_error_ode {a K_P : ℝ} {F F_est err : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (ha : a ≠ 0) (ht : t ∈ s)
    (hul : Dynamics.IsUltraLocalSolOn F a (sirIpDeltaBeta a K_P F_est err) err s) :
    HasDerivAt err (-K_P * err t + (F t - F_est t)) t := by
  refine (hul t ht).congr_deriv ?_
  rw [sirIpDeltaBeta_apply, mul_div_cancel₀ _ ha]
  ring

/-- **Exact disturbance cancellation (`F_est = F`)**: when `a ≠ 0`, `F_est = F`, and `err` solves
the global ultra-local closed-loop system, `err t = err t₀ * exp (-K_P * (t - t₀))` and
`err t → 0` as `t → +∞` whenever `0 < K_P`. -/
theorem sirIp_closedLoop_exact_decay {a K_P t₀ : ℝ} {F err : ℝ → ℝ} (ha : a ≠ 0)
    (hul : Dynamics.IsUltraLocalSol F a (sirIpDeltaBeta a K_P F err) err) :
    (∀ t : ℝ, err t = err t₀ * Real.exp (-K_P * (t - t₀))) ∧
      (0 < K_P → Tendsto err atTop (𝓝 0)) := by
  have he : ∀ s : ℝ, HasDerivAt err (-K_P * err s) s := fun s ↦ by
    have h1 := sirIp_closedLoop_error_ode (s := univ) ha (mem_univ s)
      (Dynamics.isUltraLocalSolOn_univ.mpr hul)
    simpa only [sub_self, add_zero] using h1
  refine ⟨Dynamics.eq_mul_exp_of_hasDerivAt he t₀, fun hKp ↦ ?_⟩
  by_cases h0 : err t₀ = 0
  · have hzero : err = fun _ ↦ 0 := funext fun t ↦ by
      rw [Dynamics.eq_mul_exp_of_hasDerivAt he t₀ t, h0, zero_mul]
    rw [hzero]
    exact tendsto_const_nhds
  · exact (Dynamics.tendsto_zero_iff_pos_of_hasDerivAt he h0).mpr hKp

/-- **Exponential ISS bound under estimation error `|F - F_est| ≤ η`**: when `0 < K_P`, `a ≠ 0`,
`t₀ ≤ t`, `F - F_est` is interval integrable on `[t₀, t]`, and `|F s - F_est s| ≤ η` on
`(t₀, t]`, the iP closed-loop tracking error obeys
`|err t| ≤ |err t₀| * exp (-K_P * (t - t₀)) + (η / K_P) * (1 - exp (-K_P * (t - t₀)))`. -/
theorem sirIp_closedLoop_iss_bound {a K_P t₀ t η : ℝ} {F F_est err : ℝ → ℝ}
    (ha : a ≠ 0) (hKp : 0 < K_P) (ht : t₀ ≤ t)
    (hul : Dynamics.IsUltraLocalSolOn F a (sirIpDeltaBeta a K_P F_est err) err (Icc t₀ t))
    (hd_int : IntervalIntegrable (F - F_est) volume t₀ t) (hη : 0 ≤ η)
    (hd_le : ∀ s ∈ Ioc t₀ t, |F s - F_est s| ≤ η) :
    |err t| ≤ |err t₀| * Real.exp (-K_P * (t - t₀)) +
      (η / K_P) * (1 - Real.exp (-K_P * (t - t₀))) := by
  have he_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt err (-K_P * err s + (F - F_est) s) s :=
    fun s hs ↦ sirIp_closedLoop_error_ode ha (Ioo_subset_Icc_self hs) hul
  have he_cont : ContinuousOn err (Icc t₀ t) := fun s hs ↦
    (hul s hs).continuousAt.continuousWithinAt
  exact (Dynamics.abs_le_iss_scalar hKp ht he_cont he_deriv hd_int hη hd_le).1

/-- **Asymptotic tracking under vanishing estimation error**: when `0 < K_P`, `a ≠ 0`,
`F - F_est` is locally interval integrable, and `F t - F_est t → 0` as `t → +∞`, the closed-loop
tracking error `deltaI I I₀ lam t → 0` as `t → +∞`. -/
theorem sirIp_closedLoop_cics {a K_P I₀ lam : ℝ} {F F_est I : ℝ → ℝ}
    (ha : a ≠ 0) (hKp : 0 < K_P)
    (hul : Dynamics.IsUltraLocalSol F a
      (sirIpDeltaBeta a K_P F_est (fun s ↦ deltaI I I₀ lam s)) (fun s ↦ deltaI I I₀ lam s))
    (hd_int : ∀ b c : ℝ, IntervalIntegrable (F - F_est) volume b c)
    (hd_lim : Tendsto (F - F_est) atTop (𝓝 0)) :
    Tendsto (fun t ↦ deltaI I I₀ lam t) atTop (𝓝 0) := by
  have hexp_diff : Differentiable ℝ (iRef I₀ lam) := by
    have hfun : iRef I₀ lam = fun s ↦ I₀ * Real.exp (-lam * s) := funext fun s ↦ iRef_apply I₀ lam s
    rw [hfun]
    fun_prop
  have hI_sol : ∀ t : ℝ, HasDerivAt I
      ((F t + deriv (iRef I₀ lam) t) +
        a * Dynamics.ipControl a K_P (iRef I₀ lam)
          (fun s ↦ F_est s + deriv (iRef I₀ lam) s) I t) t := fun t ↦ by
    have h1 := (hul t).add (hexp_diff t).hasDerivAt
    have hfun : ((fun s ↦ deltaI I I₀ lam s) + iRef I₀ lam) = I := funext fun s ↦ by
      simp [deltaI_apply]
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    rw [← sirIpDeltaBeta_eq_ipControl]
    ring
  have hd_eq : (fun s ↦ (F s + deriv (iRef I₀ lam) s) -
      (F_est s + deriv (iRef I₀ lam) s)) = F - F_est := funext fun s ↦ by
    simp only [Pi.sub_apply]
    ring
  have hdiff_int : ∀ b c : ℝ,
      IntervalIntegrable (fun s ↦ (F s + deriv (iRef I₀ lam) s) -
        (F_est s + deriv (iRef I₀ lam) s)) volume b c := fun b c ↦ by
    rw [hd_eq]
    exact hd_int b c
  have hdiff_lim : Tendsto (fun s ↦ (F s + deriv (iRef I₀ lam) s) -
      (F_est s + deriv (iRef I₀ lam) s)) atTop (𝓝 0) := by
    rw [hd_eq]
    exact hd_lim
  exact Dynamics.tendsto_zero_of_ipControl_cics ha hKp hexp_diff hI_sol hdiff_int hdiff_lim

end UltraLocalAndIP

/-! ### 2. Algebraic Remainder Estimator and Erratum Verification -/

section AlgebraicEstimator

/-- Verbatim unshifted sliding-window integral expression for `F_est`:
`-(6 / τ ^ 3) * ∫ σ in (t - τ)..t, ((t - 2 * σ) * ΔI σ + a * σ * (τ - σ) * Δβ σ)`. -/
noncomputable def fEstPaper (a tau : ℝ) (deltaI deltaBeta : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(6 / tau ^ 3) *
    ∫ sigma in (t - tau)..t,
      ((t - 2 * sigma) * deltaI sigma + a * sigma * (tau - sigma) * deltaBeta sigma)

/-- Definitional expression for `fEstPaper`. -/
theorem fEstPaper_def (a tau : ℝ) (deltaI deltaBeta : ℝ → ℝ) (t : ℝ) :
    fEstPaper a tau deltaI deltaBeta t =
      -(6 / tau ^ 3) *
        ∫ sigma in (t - tau)..t,
          ((t - 2 * sigma) * deltaI sigma + a * sigma * (tau - sigma) * deltaBeta sigma) := by
  rfl

/-- Pointwise evaluation of `fEstPaper`. -/
@[simp, grind =]
lemma fEstPaper_apply (a tau : ℝ) (deltaI deltaBeta : ℝ → ℝ) (t : ℝ) :
    fEstPaper a tau deltaI deltaBeta t =
      -(6 / tau ^ 3) *
        ∫ sigma in (t - tau)..t,
          ((t - 2 * sigma) * deltaI sigma + a * sigma * (tau - sigma) * deltaBeta sigma) := by
  rfl

/-- At `t = τ` (i.e., over `[0, τ]`), `fEstPaper` agrees identically with the shifted
sliding-window algebraic estimator `Dynamics.mfcAlgebraicEst`. -/
theorem fEstPaper_eq_mfcAlgebraicEst_at_window (a tau : ℝ) (deltaI deltaBeta : ℝ → ℝ) :
    fEstPaper a tau deltaI deltaBeta tau =
      Dynamics.mfcAlgebraicEst a tau deltaI deltaBeta tau := by
  rw [fEstPaper_apply, sub_self, Dynamics.mfcAlgebraicEst_eq_at_window]

/-- **Counterexample to unshifted window weights for `t ≠ τ`**: for `a = 1`, `tau = 1`,
`deltaI(σ) = σ`, and `deltaBeta(σ) = 0` (which solves the ultra-local model with constant `F ≡ 1`),
`fEstPaper` at `t = 2` evaluates to `10 ≠ 1`, whereas the shifted estimator
`Dynamics.mfcAlgebraicEst` recovers `1`. -/
theorem erratum_fEstPaper_counterexample :
    ∃ (deltaI deltaBeta : ℝ → ℝ),
      Dynamics.IsUltraLocalSol (fun _ ↦ 1) 1 deltaBeta deltaI ∧
      fEstPaper 1 1 deltaI deltaBeta 2 ≠ 1 ∧
      Dynamics.mfcAlgebraicEst 1 1 deltaI deltaBeta 2 = 1 := by
  refine ⟨fun sigma ↦ sigma, fun _ ↦ 0, fun t ↦ ?_, ?_, ?_⟩
  · refine (hasDerivAt_id t).congr_deriv ?_
    norm_num
  · rw [fEstPaper_apply]
    norm_num
    let P : ℝ → ℝ := fun sigma ↦ sigma ^ 2 - (2 / 3 : ℝ) * sigma ^ 3
    have hP : ∀ sigma ∈ uIcc (1 : ℝ) 2,
        HasDerivAt P ((2 - 2 * sigma) * sigma) sigma := fun sigma _ ↦ by
      have hd2 := (hasDerivAt_id sigma).mul (hasDerivAt_id sigma)
      have hd3 := hd2.mul (hasDerivAt_id sigma)
      convert (hd2.sub (hd3.const_mul (2 / 3 : ℝ))).congr_deriv ?_ using 1
      · ext x
        dsimp only [P, Pi.sub_apply, Pi.mul_apply, id_eq]
        ring
      · dsimp only [Pi.mul_apply, id_eq]
        ring
    have hint : IntervalIntegrable (fun sigma : ℝ ↦ (2 - 2 * sigma) * sigma) volume 1 2 :=
      (by fun_prop : Continuous fun sigma : ℝ ↦ (2 - 2 * sigma) * sigma).intervalIntegrable 1 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
    dsimp only [P]
    norm_num
  · exact Dynamics.mfcAlgebraicEst_eq_const zero_lt_one continuous_id.continuousOn
      (fun t _ ↦ by refine (hasDerivAt_id t).congr_deriv ?_; norm_num)
      intervalIntegrable_const

end AlgebraicEstimator

/-! ### 3. Algebraic Estimation of the Time-Varying Recovery Rate `γ` -/

section RecoveryRateEstimator

/-- Verbatim recovery rate estimator `\eqref{estim}`:
`γ_est(t) = (dI_est(t) - β(t) * I(t) * S(t)) / I(t)`. -/
noncomputable def gammaEstPaper (beta S I dI_est : ℝ → ℝ) (t : ℝ) : ℝ :=
  (dI_est t - beta t * I t * S t) / I t

/-- Definitional expression for `gammaEstPaper`. -/
theorem gammaEstPaper_def (beta S I dI_est : ℝ → ℝ) (t : ℝ) :
    gammaEstPaper beta S I dI_est t = (dI_est t - beta t * I t * S t) / I t := by rfl

/-- Pointwise evaluation of `gammaEstPaper`. -/
@[simp, grind =]
lemma gammaEstPaper_apply (beta S I dI_est : ℝ → ℝ) (t : ℝ) :
    gammaEstPaper beta S I dI_est t = (dI_est t - beta t * I t * S t) / I t := by rfl

/-- Sign-corrected algebraic recovery rate estimator:
`γ_est_repaired(t) = (β(t) * I(t) * S(t) - dI_est(t)) / I(t)`. -/
noncomputable def gammaEstRepaired (beta S I dI_est : ℝ → ℝ) (t : ℝ) : ℝ :=
  (beta t * I t * S t - dI_est t) / I t

/-- Definitional expression for `gammaEstRepaired`. -/
theorem gammaEstRepaired_def (beta S I dI_est : ℝ → ℝ) (t : ℝ) :
    gammaEstRepaired beta S I dI_est t = (beta t * I t * S t - dI_est t) / I t := by rfl

/-- Pointwise evaluation of `gammaEstRepaired`. -/
@[simp, grind =]
lemma gammaEstRepaired_apply (beta S I dI_est : ℝ → ℝ) (t : ℝ) :
    gammaEstRepaired beta S I dI_est t = (beta t * I t * S t - dI_est t) / I t := by rfl

/-- **Exact recovery of `γ(t)` under exact derivative estimation**: along any time-varying SIR
trajectory with `I t ≠ 0`, if `dI_est t = deriv I t`, then
`gammaEstRepaired beta S I dI_est t = gamma t`. -/
theorem gammaEstRepaired_exact {gamma beta S I R dI_est : ℝ → ℝ}
    (hsol : IsTimeVaryingSIRSolution gamma beta S I R) {t : ℝ} (hIt : I t ≠ 0)
    (hest : dI_est t = deriv I t) :
    gammaEstRepaired beta S I dI_est t = gamma t := by
  rw [gammaEstRepaired_apply, hest, ← sir_timeVarying_gamma_identifiable hsol hIt]

/-- **Estimation error bound for `gammaEstRepaired`**: along any time-varying SIR trajectory with
`0 < I t`, `|gammaEstRepaired beta S I dI_est t - gamma t| = |dI_est t - deriv I t| / I t`. -/
theorem gammaEstRepaired_error_bound {gamma beta S I R dI_est : ℝ → ℝ}
    (hsol : IsTimeVaryingSIRSolution gamma beta S I R) {t : ℝ} (hIt : 0 < I t) :
    |gammaEstRepaired beta S I dI_est t - gamma t| = |dI_est t - deriv I t| / I t := by
  have hgamma : gamma t = (beta t * I t * S t - deriv I t) / I t :=
    sir_timeVarying_gamma_identifiable hsol hIt.ne'
  rw [gammaEstRepaired_apply, hgamma, ← sub_div, abs_div, abs_of_pos hIt]
  congr 1
  rw [← abs_neg]
  congr 1
  ring

/-- **Counterexample to the sign-reversed algebraic recovery rate estimator `gammaEstPaper`**:
on an interior normalized SIR trajectory with `S + I + R = 1`, `S, I, β, γ > 0`, and `R ≥ 0`
for `t ≥ 0`, exact derivative estimation `dI_est = deriv I` yields `gammaEstPaper ≠ γ 0`
while `gammaEstRepaired` recovers `γ 0` exactly. -/
theorem erratum_estim_counterexample :
    ∃ (gamma beta S I R dI_est : ℝ → ℝ),
      IsTimeVaryingSIRSolution gamma beta S I R ∧
      (∀ t : ℝ, S t + I t + R t = 1) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < S t ∧ 0 < I t ∧ 0 ≤ R t ∧ 0 < beta t ∧ 0 < gamma t) ∧
      dI_est 0 = deriv I 0 ∧
      gammaEstPaper beta S I dI_est 0 ≠ gamma 0 ∧
      gammaEstRepaired beta S I dI_est 0 = gamma 0 := by
  obtain ⟨gamma, beta, S, I, R, hsol, hnorm, hpos, hne⟩ := erratum_bb_counterexample
  have hI0_ne : I 0 ≠ 0 := (hpos 0 le_rfl).2.1.ne'
  refine ⟨gamma, beta, S, I, R, deriv I, hsol, hnorm, hpos, rfl, ?_, ?_⟩
  · simpa only [gammaEstPaper_apply] using hne
  · exact gammaEstRepaired_exact hsol hI0_ne rfl

end RecoveryRateEstimator

end Papers.arxiv_2110_01712
