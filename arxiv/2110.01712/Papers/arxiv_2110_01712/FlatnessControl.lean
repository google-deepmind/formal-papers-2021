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

public import Papers.arxiv_2110_01712.Models
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Flatness-Based Open-Loop Social Distancing Control

This module formalizes Section 3 (``) of Fliess, Join, and d'Onofrio
(`arXiv:2110.01712v2`):

1. **Exponential reference trajectories and open-loop control**:
   - `iRef`, `rRef`, `sRef`, and `betaFlat` (`CovidMATHMOD22_arXiv.tex:206-212`).
   - Initial values, population normalization `sRef + iRef + rRef = 1`, positivity and invariant
     bounds on `[0, ∞)` under `γ * I₀ < λ < γ`, and exact SIR trajectory verification
     `isSIRSolution_flatnessReference`.
2. **Asymptotic steady-state formulas**:
   - `sInf` (`S(∞) = 1 - γ * I₀ / λ`, `\eqref{susc}`) and `betaInf`
     (`λ * (γ - λ) / (λ - γ * I₀)`, `\eqref{rat}`).
   - Convergence `tendsto_iRef_atTop`, `tendsto_rRef_atTop`, `tendsto_sRef_atTop`, and
     `tendsto_betaFlat_atTop` as `t → +∞`.
3. **Acceptable long-run distancing rate `λ_accept` and monotone comparison**:
   - `deltaAccept`, `lambdaAccept`, and `sAcceptInf` (`CovidMATHMOD22_arXiv.tex:226-244`).
   - Discriminant positivity `deltaAccept_pos`, quadratic root identity `lambdaAccept_root`,
     fundamental inequality `gamma * I₀ < lambdaAccept < gamma` (`lambdaAccept_bounds`), boundary
     limits `tendsto_betaInf_nhdsGT` and `tendsto_betaInf_nhdsLT`, and strict monotonicity
     `sInf_lt_sAcceptInf`.

## Main declarations

* `iRef`, `rRef`, `sRef`, `betaFlat`, `sRef_add_iRef_add_rRef`, `reference_bounds_of_nonneg`,
  `isSIRSolution_flatnessReference`.
* `sInf`, `betaInf`, `tendsto_iRef_atTop`, `tendsto_rRef_atTop`, `tendsto_sRef_atTop`,
  `tendsto_betaFlat_atTop`, `flat_rate_bounds_of_pos`.
* `deltaAccept`, `lambdaAccept`, `sAcceptInf`, `deltaAccept_pos`, `lambdaAccept_root`,
  `lambdaAccept_bounds`, `betaInf_lambdaAccept_eq`, `tendsto_betaInf_nhdsGT`,
  `tendsto_betaInf_nhdsLT`, `sInf_strictMono`, `sInf_lt_sAcceptInf`.

## Source correspondence

- `CovidMATHMOD22_arXiv.tex` (`arXiv:2110.01712v2`,
  Section ``):
  - Reference trajectories & control (`CovidMATHMOD22_arXiv.tex:206-212`): `iRef`, `rRef`,
    `sRef`, `betaFlat`, `sRef_add_iRef_add_rRef`, `isSIRSolution_flatnessReference`.
  - `\eqref{rat}`, `\eqref{ineq1}`, `\eqref{susc}`: `betaInf`, `sInf`, `tendsto_betaFlat_atTop`,
    `tendsto_sRef_atTop`, `flat_rate_bounds_of_pos`.
  - Acceptable distancing rate (`CovidMATHMOD22_arXiv.tex:226-244`): `deltaAccept`,
    `lambdaAccept`, `sAcceptInf`, `lambdaAccept_root`, `lambdaAccept_bounds`,
    `tendsto_betaInf_nhdsGT`, `tendsto_betaInf_nhdsLT`, `sInf_lt_sAcceptInf`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2110_01712

/-! ### 1. Reference Trajectories and Open-Loop Flatness Control -/

section ReferenceTrajectories

/-- Exponential infectious reference trajectory `I_reference(t) = I₀ * exp (-lam * t)`. -/
noncomputable def iRef (I₀ lam t : ℝ) : ℝ :=
  I₀ * Real.exp (-lam * t)

/-- Definitional expression for `iRef`. -/
theorem iRef_def (I₀ lam t : ℝ) :
    iRef I₀ lam t = I₀ * Real.exp (-lam * t) := by rfl

/-- Pointwise evaluation of `iRef`. -/
@[simp, grind =]
lemma iRef_apply (I₀ lam t : ℝ) :
    iRef I₀ lam t = I₀ * Real.exp (-lam * t) := by rfl

/-- Recovered reference trajectory `R_reference(t) = (gamma * I₀ / lam) * (1 - exp (-lam * t))`
normalized so that `R_reference(0) = 0`. -/
noncomputable def rRef (gamma I₀ lam t : ℝ) : ℝ :=
  (gamma * I₀ / lam) * (1 - Real.exp (-lam * t))

/-- Definitional expression for `rRef`. -/
theorem rRef_def (gamma I₀ lam t : ℝ) :
    rRef gamma I₀ lam t = (gamma * I₀ / lam) * (1 - Real.exp (-lam * t)) := by rfl

/-- Pointwise evaluation of `rRef`. -/
@[simp, grind =]
lemma rRef_apply (gamma I₀ lam t : ℝ) :
    rRef gamma I₀ lam t = (gamma * I₀ / lam) * (1 - Real.exp (-lam * t)) := by rfl

/-- Susceptible reference trajectory
`S_reference(t) = 1 - (gamma * I₀ / lam) * (1 - exp (-lam * t)) - I₀ * exp (-lam * t)`. -/
noncomputable def sRef (gamma I₀ lam t : ℝ) : ℝ :=
  1 - (gamma * I₀ / lam) * (1 - Real.exp (-lam * t)) - I₀ * Real.exp (-lam * t)

/-- Definitional expression for `sRef`. -/
theorem sRef_def (gamma I₀ lam t : ℝ) :
    sRef gamma I₀ lam t =
      1 - (gamma * I₀ / lam) * (1 - Real.exp (-lam * t)) - I₀ * Real.exp (-lam * t) := by rfl

/-- Pointwise evaluation of `sRef`. -/
@[simp, grind =]
lemma sRef_apply (gamma I₀ lam t : ℝ) :
    sRef gamma I₀ lam t =
      1 - (gamma * I₀ / lam) * (1 - Real.exp (-lam * t)) - I₀ * Real.exp (-lam * t) := by rfl

/-- Open-loop flatness-based infection rate
`β_flat(t) = (gamma - lam) / S_reference(t)`. -/
noncomputable def betaFlat (gamma I₀ lam t : ℝ) : ℝ :=
  (gamma - lam) / sRef gamma I₀ lam t

/-- Definitional expression for `betaFlat`. -/
theorem betaFlat_def (gamma I₀ lam t : ℝ) :
    betaFlat gamma I₀ lam t = (gamma - lam) / sRef gamma I₀ lam t := by rfl

/-- Pointwise evaluation of `betaFlat`. -/
@[simp, grind =]
lemma betaFlat_apply (gamma I₀ lam t : ℝ) :
    betaFlat gamma I₀ lam t = (gamma - lam) / sRef gamma I₀ lam t := by rfl

/-- Initial value `iRef I₀ lam 0 = I₀`. -/
theorem iRef_zero (I₀ lam : ℝ) : iRef I₀ lam 0 = I₀ := by
  simp [iRef_apply]

/-- Initial value `rRef gamma I₀ lam 0 = 0`. -/
theorem rRef_zero (gamma I₀ lam : ℝ) : rRef gamma I₀ lam 0 = 0 := by
  simp [rRef_apply]

/-- Initial value `sRef gamma I₀ lam 0 = 1 - I₀`. -/
theorem sRef_zero (gamma I₀ lam : ℝ) : sRef gamma I₀ lam 0 = 1 - I₀ := by
  simp [sRef_apply]

/-- Population conservation along the reference trajectories: `S_ref(t) + I_ref(t) + R_ref(t) = 1`.
-/
theorem sRef_add_iRef_add_rRef (gamma I₀ lam t : ℝ) :
    sRef gamma I₀ lam t + iRef I₀ lam t + rRef gamma I₀ lam t = 1 := by
  rw [sRef_apply, iRef_apply, rRef_apply]
  ring

/-- Algebraic decomposition `sRef gamma I₀ lam t = (1 - gamma * I₀ / lam) +
(I₀ * (gamma - lam) / lam) * exp (-lam * t)`. -/
theorem sRef_eq_split {gamma I₀ lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    sRef gamma I₀ lam t =
      (1 - gamma * I₀ / lam) + (I₀ * (gamma - lam) / lam) * Real.exp (-lam * t) := by
  rw [sRef_apply]
  field_simp [hlam]
  ring

/-- Under `0 < I₀`, `0 < gamma`, and `gamma * I₀ < lam < gamma`, `sRef` stays strictly above its
positive asymptotic limit `1 - gamma * I₀ / lam > 0` for every `t : ℝ`. -/
theorem sRef_pos {gamma I₀ lam : ℝ} (hI₀ : 0 < I₀) (hgamma : 0 < gamma)
    (hlo : gamma * I₀ < lam) (hhi : lam < gamma) (t : ℝ) :
    1 - gamma * I₀ / lam < sRef gamma I₀ lam t ∧ 0 < sRef gamma I₀ lam t := by
  have hlam : 0 < lam := lt_trans (mul_pos hgamma hI₀) hlo
  have h1 : 0 < 1 - gamma * I₀ / lam := by
    rw [sub_pos, div_lt_one hlam]
    exact hlo
  have h2 : 0 < (I₀ * (gamma - lam) / lam) * Real.exp (-lam * t) := by
    have hdiff : 0 < gamma - lam := sub_pos.mpr hhi
    positivity
  rw [sRef_eq_split hlam.ne' t]
  exact ⟨by linarith, by linarith⟩

/-- Under `0 < I₀`, `0 < gamma`, `gamma * I₀ < lam < gamma`, and `0 ≤ t`, all reference
compartments and the open-loop control `betaFlat` are positive (`rRef ≥ 0`). -/
theorem reference_bounds_of_nonneg {gamma I₀ lam t : ℝ} (hI₀ : 0 < I₀) (hgamma : 0 < gamma)
    (hlo : gamma * I₀ < lam) (hhi : lam < gamma) (ht : 0 ≤ t) :
    0 < sRef gamma I₀ lam t ∧
    0 < iRef I₀ lam t ∧
    0 ≤ rRef gamma I₀ lam t ∧
    0 < betaFlat gamma I₀ lam t := by
  have hlam : 0 < lam := lt_trans (mul_pos hgamma hI₀) hlo
  have hS : 0 < sRef gamma I₀ lam t := (sRef_pos hI₀ hgamma hlo hhi t).2
  have hI : 0 < iRef I₀ lam t := by
    rw [iRef_apply]
    positivity
  have hR : 0 ≤ rRef gamma I₀ lam t := by
    rw [rRef_apply]
    have hexp_le : Real.exp (-lam * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hsub : 0 ≤ 1 - Real.exp (-lam * t) := sub_nonneg.mpr hexp_le
    positivity
  have hbeta : 0 < betaFlat gamma I₀ lam t := by
    rw [betaFlat_apply]
    exact div_pos (sub_pos.mpr hhi) hS
  exact ⟨hS, hI, hR, hbeta⟩

/-- **Exact SIR feasibility of the flatness-based open-loop strategy**: under `0 < I₀`,
`0 < gamma`, and `gamma * I₀ < lam < gamma`, `(sRef, iRef, rRef)` with control `betaFlat` is a
global classical solution of `\eqref{SIR}` with `sRef + iRef + rRef = 1`. -/
theorem isSIRSolution_flatnessReference {gamma I₀ lam : ℝ} (hI₀ : 0 < I₀) (hgamma : 0 < gamma)
    (hlo : gamma * I₀ < lam) (hhi : lam < gamma) :
    IsSIRSolution gamma (betaFlat gamma I₀ lam)
      (sRef gamma I₀ lam) (iRef I₀ lam) (rRef gamma I₀ lam) ∧
      ∀ t : ℝ, sRef gamma I₀ lam t + iRef I₀ lam t + rRef gamma I₀ lam t = 1 := by
  have hlam : 0 < lam := lt_trans (mul_pos hgamma hI₀) hlo
  rw [isSIRSolution_iff]
  refine ⟨fun t ↦ ?_, sRef_add_iRef_add_rRef gamma I₀ lam⟩
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
      (-lam * Real.exp (-lam * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    simpa [mul_comm] using hlin.exp
  have hI_deriv : HasDerivAt (iRef I₀ lam) (-lam * iRef I₀ lam t) t := by
    have hfun : iRef I₀ lam = fun s ↦ I₀ * Real.exp (-lam * s) := rfl
    rw [iRef_apply, hfun]
    refine (hexp_deriv.const_mul I₀).congr_deriv ?_
    ring
  have hR_deriv : HasDerivAt (rRef gamma I₀ lam) (gamma * iRef I₀ lam t) t := by
    have hfun : rRef gamma I₀ lam = fun s ↦ (gamma * I₀ / lam) * (1 - Real.exp (-lam * s)) := rfl
    rw [hfun, iRef_apply]
    refine (((hasDerivAt_const t (1 : ℝ)).sub hexp_deriv).const_mul
      (gamma * I₀ / lam)).congr_deriv ?_
    field_simp [hlam.ne']
    ring
  have hS_deriv : HasDerivAt (sRef gamma I₀ lam) (-(gamma - lam) * iRef I₀ lam t) t := by
    have hfun : sRef gamma I₀ lam = fun s ↦ 1 - rRef gamma I₀ lam s - iRef I₀ lam s :=
      funext fun s ↦ by linarith [sRef_add_iRef_add_rRef gamma I₀ lam s]
    rw [hfun]
    refine (((hasDerivAt_const t (1 : ℝ)).sub hR_deriv).sub hI_deriv).congr_deriv ?_
    ring
  have hS_ne : sRef gamma I₀ lam t ≠ 0 := (sRef_pos hI₀ hgamma hlo hhi t).2.ne'
  refine ⟨?_, ?_, hR_deriv⟩
  · refine hS_deriv.congr_deriv ?_
    rw [betaFlat_apply]
    field_simp [hS_ne]
  · refine hI_deriv.congr_deriv ?_
    rw [betaFlat_apply]
    field_simp [hS_ne]
    ring

end ReferenceTrajectories

/-! ### 2. Asymptotic Limits of Reference State and Open-Loop Control -/

section Asymptotics

/-- Asymptotic susceptible fraction `S(∞) = 1 - gamma * I₀ / lam` (`\eqref{susc}`). -/
noncomputable def sInf (gamma I₀ lam : ℝ) : ℝ :=
  1 - gamma * I₀ / lam

/-- Definitional expression for `sInf`. -/
theorem sInf_def (gamma I₀ lam : ℝ) :
    sInf gamma I₀ lam = 1 - gamma * I₀ / lam := by rfl

/-- Pointwise evaluation of `sInf`. -/
@[simp, grind =]
lemma sInf_apply (gamma I₀ lam : ℝ) :
    sInf gamma I₀ lam = 1 - gamma * I₀ / lam := by rfl

/-- Asymptotic open-loop infection rate `β_flat(∞) = lam * (gamma - lam) / (lam - gamma * I₀)`
(`\eqref{rat}`). -/
noncomputable def betaInf (gamma I₀ lam : ℝ) : ℝ :=
  lam * (gamma - lam) / (lam - gamma * I₀)

/-- Definitional expression for `betaInf`. -/
theorem betaInf_def (gamma I₀ lam : ℝ) :
    betaInf gamma I₀ lam = lam * (gamma - lam) / (lam - gamma * I₀) := by rfl

/-- Pointwise evaluation of `betaInf`. -/
@[simp, grind =]
lemma betaInf_apply (gamma I₀ lam : ℝ) :
    betaInf gamma I₀ lam = lam * (gamma - lam) / (lam - gamma * I₀) := by rfl

private lemma tendsto_exp_neg_mul_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ lam * t) atTop atTop := tendsto_id.const_mul_atTop hlam
  have harg : Tendsto (fun t : ℝ ↦ -(lam * t)) atTop atBot := tendsto_neg_atTop_atBot.comp hsub
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg

/-- For `0 < lam`, `iRef I₀ lam t → 0` as `t → +∞`. -/
theorem tendsto_iRef_atTop (I₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (iRef I₀ lam) atTop (𝓝 0) := by
  have hfun : iRef I₀ lam = fun t ↦ I₀ * Real.exp (-lam * t) := rfl
  rw [hfun]
  simpa only [mul_zero] using (tendsto_exp_neg_mul_atTop hlam).const_mul I₀

/-- For `0 < lam`, `rRef gamma I₀ lam t → gamma * I₀ / lam` as `t → +∞`. -/
theorem tendsto_rRef_atTop (gamma I₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (rRef gamma I₀ lam) atTop (𝓝 (gamma * I₀ / lam)) := by
  have hfun : rRef gamma I₀ lam = fun t ↦ (gamma * I₀ / lam) * (1 - Real.exp (-lam * t)) := rfl
  rw [hfun]
  have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_exp_neg_mul_atTop hlam)
  simpa only [sub_zero, mul_one] using h1.const_mul (gamma * I₀ / lam)

/-- **Asymptotic susceptible limit (`\eqref{susc}`)**: for `0 < lam`,
`sRef gamma I₀ lam t → sInf gamma I₀ lam = 1 - gamma * I₀ / lam` as `t → +∞`. -/
theorem tendsto_sRef_atTop (gamma I₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (sRef gamma I₀ lam) atTop (𝓝 (sInf gamma I₀ lam)) := by
  have hfun : sRef gamma I₀ lam = fun t ↦ 1 - rRef gamma I₀ lam t - iRef I₀ lam t :=
    funext fun t ↦ by linarith [sRef_add_iRef_add_rRef gamma I₀ lam t]
  rw [hfun, sInf_apply]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_rRef_atTop gamma I₀ hlam)
  simpa only [sub_zero] using hlim.sub (tendsto_iRef_atTop I₀ hlam)

/-- **Asymptotic open-loop control limit (`\eqref{rat}`)**: under `0 < I₀`, `0 < gamma`, and
`gamma * I₀ < lam`, `betaFlat gamma I₀ lam t → betaInf gamma I₀ lam` as `t → +∞`. -/
theorem tendsto_betaFlat_atTop {gamma I₀ lam : ℝ} (hI₀ : 0 < I₀) (hgamma : 0 < gamma)
    (hlo : gamma * I₀ < lam) :
    Tendsto (betaFlat gamma I₀ lam) atTop (𝓝 (betaInf gamma I₀ lam)) := by
  have hlam : 0 < lam := lt_trans (mul_pos hgamma hI₀) hlo
  have hsInf_ne : sInf gamma I₀ lam ≠ 0 := by
    rw [sInf_apply]
    have hpos : 0 < 1 - gamma * I₀ / lam := by
      rw [sub_pos, div_lt_one hlam]
      exact hlo
    exact hpos.ne'
  have hfun : betaFlat gamma I₀ lam = fun t ↦ (gamma - lam) / sRef gamma I₀ lam t := rfl
  rw [hfun]
  have hlim : Tendsto (fun t : ℝ ↦ (gamma - lam) / sRef gamma I₀ lam t)
      atTop (𝓝 ((gamma - lam) / sInf gamma I₀ lam)) :=
    tendsto_const_nhds.div (tendsto_sRef_atTop gamma I₀ hlam) hsInf_ne
  have heq : (gamma - lam) / sInf gamma I₀ lam = betaInf gamma I₀ lam := by
    rw [sInf_apply, betaInf_apply]
    have hdiff : lam - gamma * I₀ ≠ 0 := (sub_pos.mpr hlo).ne'
    field_simp [hlam.ne', hdiff]
  rwa [heq] at hlim

/-- Forward deduction of the decay-exponent admissibility band `gamma * I₀ < lam < gamma` from
strictly positive decay rate `0 < lam`, asymptotic susceptible fraction `0 < sInf gamma I₀ lam`,
and positive open-loop control `0 < betaFlat gamma I₀ lam t` with `0 < sRef gamma I₀ lam t`. -/
theorem flat_rate_bounds_of_pos {gamma I₀ lam t : ℝ} (hlam : 0 < lam)
    (hsInf_pos : 0 < sInf gamma I₀ lam) (hS_pos : 0 < sRef gamma I₀ lam t)
    (hbeta_pos : 0 < betaFlat gamma I₀ lam t) :
    gamma * I₀ < lam ∧ lam < gamma := by
  rw [sInf_apply, sub_pos, div_lt_one hlam] at hsInf_pos
  rw [betaFlat_apply] at hbeta_pos
  have hnum : 0 < gamma - lam := (div_pos_iff_of_pos_right hS_pos).mp hbeta_pos
  exact ⟨hsInf_pos, sub_pos.mp hnum⟩

end Asymptotics

/-! ### 3. Acceptable Long-Run Distancing Rate `λ_accept` and Monotonicity -/

section AcceptableControl

/-- Discriminant `Δ_accept = (gamma - betaAccept)^2 + 4 * gamma * I₀ * betaAccept` of the
quadratic equation determining `λ_accept`. -/
def deltaAccept (gamma I₀ betaAccept : ℝ) : ℝ :=
  (gamma - betaAccept) ^ 2 + 4 * gamma * I₀ * betaAccept

/-- Definitional expression for `deltaAccept`. -/
theorem deltaAccept_def (gamma I₀ betaAccept : ℝ) :
    deltaAccept gamma I₀ betaAccept =
      (gamma - betaAccept) ^ 2 + 4 * gamma * I₀ * betaAccept := by rfl

/-- Pointwise evaluation of `deltaAccept`. -/
@[simp, grind =]
lemma deltaAccept_apply (gamma I₀ betaAccept : ℝ) :
    deltaAccept gamma I₀ betaAccept =
      (gamma - betaAccept) ^ 2 + 4 * gamma * I₀ * betaAccept := by rfl

/-- Decay exponent `λ_accept = (gamma - betaAccept + √Δ_accept) / 2` achieving the target
asymptotic infection rate `betaAccept`. -/
noncomputable def lambdaAccept (gamma I₀ betaAccept : ℝ) : ℝ :=
  (gamma - betaAccept + Real.sqrt (deltaAccept gamma I₀ betaAccept)) / 2

/-- Definitional expression for `lambdaAccept`. -/
theorem lambdaAccept_def (gamma I₀ betaAccept : ℝ) :
    lambdaAccept gamma I₀ betaAccept =
      (gamma - betaAccept + Real.sqrt (deltaAccept gamma I₀ betaAccept)) / 2 := by rfl

/-- Pointwise evaluation of `lambdaAccept`. -/
@[simp, grind =]
lemma lambdaAccept_apply (gamma I₀ betaAccept : ℝ) :
    lambdaAccept gamma I₀ betaAccept =
      (gamma - betaAccept + Real.sqrt (deltaAccept gamma I₀ betaAccept)) / 2 := by rfl

/-- Asymptotic susceptible fraction
`S_accept(∞) = sInf gamma I₀ (lambdaAccept gamma I₀ betaAccept)`. -/
noncomputable def sAcceptInf (gamma I₀ betaAccept : ℝ) : ℝ :=
  sInf gamma I₀ (lambdaAccept gamma I₀ betaAccept)

/-- Definitional expression for `sAcceptInf`. -/
theorem sAcceptInf_def (gamma I₀ betaAccept : ℝ) :
    sAcceptInf gamma I₀ betaAccept = sInf gamma I₀ (lambdaAccept gamma I₀ betaAccept) := by rfl

/-- Pointwise evaluation of `sAcceptInf`. -/
@[simp, grind =]
lemma sAcceptInf_apply (gamma I₀ betaAccept : ℝ) :
    sAcceptInf gamma I₀ betaAccept = sInf gamma I₀ (lambdaAccept gamma I₀ betaAccept) := by rfl

/-- When `0 < gamma`, `0 < I₀`, and `0 < betaAccept`, the discriminant `deltaAccept` is strictly
positive. -/
theorem deltaAccept_pos {gamma I₀ betaAccept : ℝ} (hgamma : 0 < gamma) (hI₀ : 0 < I₀)
    (hbeta : 0 < betaAccept) :
    0 < deltaAccept gamma I₀ betaAccept := by
  rw [deltaAccept_apply]
  have hsq : 0 ≤ (gamma - betaAccept) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * gamma * I₀ * betaAccept := by positivity
  linarith

/-- `lambdaAccept` solves `lam ^ 2 + (betaAccept - gamma) * lam - gamma * I₀ * betaAccept = 0`. -/
theorem lambdaAccept_root {gamma I₀ betaAccept : ℝ} (hgamma : 0 < gamma) (hI₀ : 0 < I₀)
    (hbeta : 0 < betaAccept) :
    let lam := lambdaAccept gamma I₀ betaAccept
    lam ^ 2 + (betaAccept - gamma) * lam - gamma * I₀ * betaAccept = 0 := by
  dsimp only
  have hdelta := (deltaAccept_pos hgamma hI₀ hbeta).le
  have hsq : Real.sqrt (deltaAccept gamma I₀ betaAccept) ^ 2 = deltaAccept gamma I₀ betaAccept :=
    Real.sq_sqrt hdelta
  rw [lambdaAccept_apply, deltaAccept_apply]
  rw [deltaAccept_apply] at hsq
  linear_combination hsq / 4

/-- **Fundamental admissibility inequality**: for `0 < I₀ < 1`, `0 < gamma`, and `0 < betaAccept`,
`gamma * I₀ < lambdaAccept gamma I₀ betaAccept < gamma`. -/
theorem lambdaAccept_bounds {gamma I₀ betaAccept : ℝ} (hI₀_pos : 0 < I₀) (hI₀_lt : I₀ < 1)
    (hgamma : 0 < gamma) (hbeta : 0 < betaAccept) :
    gamma * I₀ < lambdaAccept gamma I₀ betaAccept ∧
      lambdaAccept gamma I₀ betaAccept < gamma := by
  have hdelta_pos : 0 < deltaAccept gamma I₀ betaAccept := deltaAccept_pos hgamma hI₀_pos hbeta
  have hsq : Real.sqrt (deltaAccept gamma I₀ betaAccept) ^ 2 = deltaAccept gamma I₀ betaAccept :=
    Real.sq_sqrt hdelta_pos.le
  constructor
  · rw [lambdaAccept_apply]
    have hdiff_lt : (2 * gamma * I₀ - (gamma - betaAccept)) ^ 2 <
        deltaAccept gamma I₀ betaAccept := by
      rw [deltaAccept_apply]
      have hpos : 0 < 4 * gamma ^ 2 * I₀ * (1 - I₀) := by
        have h1 : 0 < 1 - I₀ := sub_pos.mpr hI₀_lt
        positivity
      nlinarith
    have hsqrt_gt : 2 * gamma * I₀ - (gamma - betaAccept) <
        Real.sqrt (deltaAccept gamma I₀ betaAccept) := by
      nlinarith [Real.sqrt_pos.mpr hdelta_pos]
    linarith
  · rw [lambdaAccept_apply]
    have hsum_pos : 0 < gamma + betaAccept := by linarith
    have hdiff_gt : deltaAccept gamma I₀ betaAccept < (gamma + betaAccept) ^ 2 := by
      rw [deltaAccept_apply]
      have hpos : 0 < 4 * gamma * betaAccept * (1 - I₀) := by
        have h1 : 0 < 1 - I₀ := sub_pos.mpr hI₀_lt
        positivity
      nlinarith
    have hsqrt_lt : Real.sqrt (deltaAccept gamma I₀ betaAccept) < gamma + betaAccept := by
      nlinarith [Real.sqrt_pos.mpr hdelta_pos]
    linarith

/-- Evaluating the asymptotic infection rate `betaInf` at `lambdaAccept` recovers `betaAccept`. -/
theorem betaInf_lambdaAccept_eq {gamma I₀ betaAccept : ℝ} (hI₀_pos : 0 < I₀) (hI₀_lt : I₀ < 1)
    (hgamma : 0 < gamma) (hbeta : 0 < betaAccept) :
    betaInf gamma I₀ (lambdaAccept gamma I₀ betaAccept) = betaAccept := by
  have hlo : gamma * I₀ < lambdaAccept gamma I₀ betaAccept :=
    (lambdaAccept_bounds hI₀_pos hI₀_lt hgamma hbeta).1
  have hroot := lambdaAccept_root hgamma hI₀_pos hbeta
  dsimp only at hroot
  rw [betaInf_apply]
  have hden : lambdaAccept gamma I₀ betaAccept - gamma * I₀ ≠ 0 := (sub_pos.mpr hlo).ne'
  field_simp [hden]
  linarith

/-- **Lower boundary limit**: for `0 < I₀ < 1` and `0 < gamma`,
`betaInf gamma I₀ lam → +∞` as `lam → (gamma * I₀)⁺`. -/
theorem tendsto_betaInf_nhdsGT {gamma I₀ : ℝ} (hI₀_pos : 0 < I₀) (hI₀_lt : I₀ < 1)
    (hgamma : 0 < gamma) :
    Tendsto (betaInf gamma I₀) (𝓝[>] (gamma * I₀)) atTop := by
  have hnum_pos : 0 < (gamma * I₀) * (gamma - gamma * I₀) := by
    have h1 : 0 < gamma * I₀ := mul_pos hgamma hI₀_pos
    have h2 : 0 < gamma - gamma * I₀ := by nlinarith
    exact mul_pos h1 h2
  have hnum : Tendsto (fun lam : ℝ ↦ lam * (gamma - lam))
      (𝓝[>] (gamma * I₀)) (𝓝 ((gamma * I₀) * (gamma - gamma * I₀))) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousWithinAt
  have hden : Tendsto (fun lam : ℝ ↦ lam - gamma * I₀) (𝓝[>] (gamma * I₀)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun lam : ℝ ↦ lam - gamma * I₀) (gamma * I₀) := by fun_prop
      have htend : Tendsto (fun lam : ℝ ↦ lam - gamma * I₀) (𝓝 (gamma * I₀)) (𝓝 0) := by
        simpa only [sub_self] using hcont.tendsto
      exact htend.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact sub_pos.mpr hlam
  have hinv : Tendsto (fun lam : ℝ ↦ (lam - gamma * I₀)⁻¹) (𝓝[>] (gamma * I₀)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hfun : betaInf gamma I₀ =
      fun lam ↦ (lam * (gamma - lam)) * (lam - gamma * I₀)⁻¹ := funext fun lam ↦ by
    rw [betaInf_apply, div_eq_mul_inv]
  rw [hfun]
  exact Tendsto.pos_mul_atTop hnum_pos hnum hinv

/-- **Upper boundary limit**: for `I₀ < 1` and `0 < gamma`,
`betaInf gamma I₀ lam → 0` as `lam → gamma⁻`. -/
theorem tendsto_betaInf_nhdsLT {gamma I₀ : ℝ} (hI₀_lt : I₀ < 1) (hgamma : 0 < gamma) :
    Tendsto (betaInf gamma I₀) (𝓝[<] gamma) (𝓝 0) := by
  have hden_ne : gamma - gamma * I₀ ≠ 0 := by
    have hpos : 0 < gamma - gamma * I₀ := by nlinarith
    exact hpos.ne'
  have hcont : ContinuousAt (betaInf gamma I₀) gamma := by
    have hfun : betaInf gamma I₀ = fun lam ↦ lam * (gamma - lam) / (lam - gamma * I₀) := rfl
    rw [hfun]
    exact ((continuous_id.mul (continuous_const.sub continuous_id)).continuousAt).div
      ((continuous_id.sub continuous_const).continuousAt) hden_ne
  have hval : betaInf gamma I₀ gamma = 0 := by
    simp [betaInf_apply]
  rw [← hval]
  exact hcont.continuousWithinAt

/-- Strict monotonicity of the asymptotic susceptible fraction `sInf gamma I₀ lam` with respect to
the decay exponent `lam > 0` when `0 < gamma` and `0 < I₀`. -/
theorem sInf_strictMono {gamma I₀ lam₁ lam₂ : ℝ} (hgamma : 0 < gamma) (hI₀ : 0 < I₀)
    (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) :
    sInf gamma I₀ lam₁ < sInf gamma I₀ lam₂ := by
  rw [sInf_apply, sInf_apply]
  have hnum : 0 < gamma * I₀ := mul_pos hgamma hI₀
  have hdiv : gamma * I₀ / lam₂ < gamma * I₀ / lam₁ :=
    div_lt_div_of_pos_left hnum hlam₁ hlt
  linarith

/-- **Susceptible comparison**: relaxing long-run distancing
(`gamma * I₀ < lam < lambdaAccept gamma I₀ betaAccept`) strictly lowers the asymptotic uninfected
fraction: `sInf gamma I₀ lam < sAcceptInf gamma I₀ betaAccept`. -/
theorem sInf_lt_sAcceptInf {gamma I₀ betaAccept lam : ℝ} (hI₀_pos : 0 < I₀) (hgamma : 0 < gamma)
    (hlo : gamma * I₀ < lam) (hlt : lam < lambdaAccept gamma I₀ betaAccept) :
    sInf gamma I₀ lam < sAcceptInf gamma I₀ betaAccept := by
  have hlam : 0 < lam := lt_trans (mul_pos hgamma hI₀_pos) hlo
  rw [sAcceptInf_apply]
  exact sInf_strictMono hgamma hI₀_pos hlam hlt

end AcceptableControl

end Papers.arxiv_2110_01712
