module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01970.ClosedLoopBounds
public import Papers.arxiv_2101_01970.MonteCarloScheme

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moment-Driven Predictive Control (MdPC), Uniform Dwell Times, Erratum 3, and Remark 4.1

Formalizes Section 4 of Albi, Herty, Kalise, and Segala, *Moment-Driven Predictive Control of
Mean-Field Collective Dynamics* (`arXiv:2101.01970v2`), under standard Lean axioms:
1. Repaired gap indicators (`mdpcVarianceGap`, `mdpcInexactVarianceGap`, `mdpcMeanDeviation`),
   joint continuity on `[t₀, T] × [t₀, T]`, and mean-field deviation bounds.
2. Trigger times (`mdpcTriggerSet`, `mdpcNextTime`, `mdpcRecalTime`), uniform dwell times, and
   finite-step termination for Algorithm 1 (`MdPC(σ²)`) and Algorithm 2 (`MdPC(m₁, σ²)`).
3. Erratum 3 disproof of `printedMdpcMeanIndicator` (Zeno collapse and wrong limit).
4. Remark 4.1 discrete every-step reset (using the stabilizing Section 4 `+ν⁻¹` controls) and
   continuous-time diagonal reset variance ODE recovery.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Section 4 (`\eqref{discreteMF_FFA}`, `\eqref{eq:OCctrl_disc}`, `\eqref{eq:chk_bound}`,
    Algorithm 1 `\label{alg:MPCsigma}`, lines 605–633): `mdpcVarianceGap`,
    `abs_sub_le_mdpcVarianceGap_of_openLoop`, `mdpcSigmaNextTime`,
    `mdpcSigma_dwellTime_and_termination`.
  * Section 4 (`\eqref{discreteMF_FFA_0}`, `\eqref{eq:OCctrl_0_disc}`, `\eqref{eq:chk_bound_0}`,
    `\eqref{eq:chk_ave}`, Algorithm 2 `\label{alg:MPCm_sigma}`, lines 634–674):
    `mdpcInexactVarianceGap`, `abs_sub_le_mdpcInexactVarianceGap_of_inexact`, `mdpcMeanDeviation`,
    `norm_firstMoment_sub_fst_inexact_eq`,
    `norm_firstMoment_fst_inexact_le_of_mdpcMeanDeviation_le_one`, `mdpcMeanVarStep`,
    `mdpcMeanVar_dwellTime_and_termination`.
  * Section 4 Remark 4.1 (`\eqref{discreteMF_FBA}`, lines 677–685):
    `mfmcStabilizingOpenLoopCtrl_eq_closedLoop_of_everyStep_reset`,
    `mfmcNonlinearStep_stabilizingOpenLoop_eq_closedLoop_of_everyStep_reset`,
    `mfmcStabilizingInexactCtrl_reset_eq_closedLoop`,
    `mfmcStabilizingInexactCtrl_reinit_eq_closedLoop`,
    `mfmcNonlinearStep_stabilizingInexact_reinit_eq_closedLoop`,
    `jointCorrelation_mul_sqrt_eq_measureVariance_of_map_diag`,
    `hasDerivAt_measureVariance_fst_openLoop_of_map_diag`,
    `hasDerivAt_measureVariance_fst_inexact_of_map_diag`.

## Formalization notes
* `\eqref{eq:chk_bound}` (`AHKS21.tex:615, 644`) and `\eqref{eq:chk_bound_0}` (`AHKS21.tex:646`):
  repaired with `max 0` around `1 - B⁺` and upper integral limit `t` in `mdpcVarianceGap` and
  `mdpcInexactVarianceGap`.
* `\eqref{eq:chk_ave}` (`AHKS21.tex:650`): `printedMdpcMeanIndicator` causes immediate Zeno
  collapse (`erratum3_printedMeanIndicator_zeno_at_zero`,
  `erratum3_printedMeanIndicator_nextTime_zero`,
  `erratum3_printedMeanIndicator_zeno_at_positive_recal`,
  `erratum3_printedMeanIndicator_wrong_limit_example`); repaired via `mdpcMeanDeviation`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2101_01970

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

section Indicators

private lemma varianceGap_diff_nonneg {a b t₀ t Bplus Bminus : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t₀ ≤ t) (hBp : 0 ≤ Bplus) (hBm : 0 ≤ Bminus) :
    0 ≤ exp (2 * a * (t - t₀)) * (1 + Bminus) ^ 2 -
      exp (-2 * b * (t - t₀)) * (max 0 (1 - Bplus)) ^ 2 := by
  have hdt : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  have h1 : exp (-2 * b * (t - t₀)) * (max 0 (1 - Bplus)) ^ 2 ≤ 1 * 1 :=
    mul_le_mul (exp_le_one_iff.mpr (by nlinarith))
      (by nlinarith [le_max_left (0 : ℝ) (1 - Bplus), max_le zero_le_one (sub_le_self 1 hBp)])
      (sq_nonneg _) zero_le_one
  have h2 : (1 : ℝ) * 1 ≤ exp (2 * a * (t - t₀)) * (1 + Bminus) ^ 2 :=
    mul_le_mul (one_le_exp (by nlinarith)) (by nlinarith) zero_le_one (exp_pos _).le
  linarith

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {t₀ T : ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ T)) :
    ContinuousOn (fun r ↦ ∫ s in t₀..r, f s) (Set.Icc t₀ T) := by
  rcases le_or_gt t₀ T with ht₀T | hT
  · simpa only [uIcc_of_le ht₀T] using continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc ht₀T) left_mem_uIcc
  · simp [Set.Icc_eq_empty hT.not_ge]

private lemma continuousOn_slice_Icc {f : ℝ → ℝ → ℝ} {t₀ T s : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc t₀ T ×ˢ Set.Icc t₀ T))
    (hs : s ∈ Set.Icc t₀ T) : ContinuousOn (f s) (Set.Icc s T) :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hr ↦ ⟨hs, ⟨hs.1.trans hr.1, hr.2⟩⟩

private lemma continuousOn_factor_integral {α φ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {t₀ T : ℝ}
    (hα : ContinuousOn α (Set.Icc t₀ T)) (hφ : ContinuousOn φ (Set.Icc t₀ T))
    (hg : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, g s t = α s * ∫ r in s..t, φ r) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  rcases le_or_gt t₀ T with _ | hT
  · let F : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, φ u
    have hF : ContinuousOn F (Set.Icc t₀ T) := continuousOn_primitive_Icc hφ
    have hii : ∀ x ∈ Set.Icc t₀ T, IntervalIntegrable φ volume t₀ x := fun x hx ↦
      (hφ.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    let S := Set.Icc t₀ T ×ˢ Set.Icc t₀ T
    exact ((hα.comp continuousOn_fst fun p (hp : p ∈ S) ↦ hp.1).mul
      ((hF.comp continuousOn_snd fun p (hp : p ∈ S) ↦ hp.2).sub
        (hF.comp continuousOn_fst fun p (hp : p ∈ S) ↦ hp.1))).congr
      fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, F]
        rw [hg s hs t ht, ← integral_interval_sub_left (hii t ht) (hii s hs)]
  · simp [Set.Icc_eq_empty hT.not_ge]

private lemma continuousOn_riccatiEnvelopeBPlus (pbar ν c : ℝ) {kd : ℝ → ℝ} {t₀ T : ℝ}
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ riccatiEnvelopeBPlus pbar ν c kd p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  let G : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, kd u
  have hG : ContinuousOn G (Set.Icc t₀ T) := continuousOn_primitive_Icc hkd
  have hβ : ContinuousOn (fun r ↦ riccatiBeta pbar ν kd t₀ r) (Set.Icc t₀ T) := by
    simp_rw [riccatiBeta_apply]
    exact Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)).sub (continuousOn_const.mul hG))
  let φ : ℝ → ℝ := fun r ↦ riccatiBeta pbar ν kd t₀ r * kd r * exp (c * r)
  have hφ : ContinuousOn φ (Set.Icc t₀ T) := (hβ.mul hkd).mul
    (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := c)).mul continuousOn_id))
  let α : ℝ → ℝ := fun s ↦ ν⁻¹ * exp (pbar * (s - t₀) + ν⁻¹ * G s - c * s)
  have hα : ContinuousOn α (Set.Icc t₀ T) := continuousOn_const.mul <|
    Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)).add (continuousOn_const.mul hG)).sub
      (continuousOn_const.mul continuousOn_id))
  have hii : ∀ x ∈ Set.Icc t₀ T, IntervalIntegrable kd volume t₀ x := fun x hx ↦
    (hkd.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  refine continuousOn_factor_integral hα hφ fun s hs t ht ↦ ?_
  have hcongr : ∀ r ∈ Set.uIcc s t, riccatiBeta pbar ν kd s r * kd r * exp (c * (r - s)) =
      exp (pbar * (s - t₀) + ν⁻¹ * G s - c * s) * φ r := fun r hr ↦ by
    simp only [φ, riccatiBeta_apply, G,
      ← integral_interval_sub_left (hii r (uIcc_subset_Icc hs ht hr)) (hii s hs)]
    rw [mul_right_comm _ (kd r) (exp (c * (r - s))), mul_right_comm _ (kd r) (exp (c * r)),
      ← mul_assoc _ _ (kd r), ← exp_add, ← exp_add, ← exp_add]
    congr 2; ring
  rw [riccatiEnvelopeBPlus_apply, integral_congr hcongr, intervalIntegral.integral_const_mul]
  dsimp only [α]; ring

private lemma continuousOn_riccatiEnvelopeBMinus (pbar ν c : ℝ) {kd : ℝ → ℝ} {t₀ T : ℝ}
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ riccatiEnvelopeBMinus pbar ν c kd p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  simpa only [riccatiEnvelopeBMinus_apply, ← riccatiEnvelopeBPlus_apply] using
    continuousOn_riccatiEnvelopeBPlus pbar ν (-c) hkd

private lemma continuousOn_inexactEnvelopeBPlus (ν c : ℝ) {kd : ℝ → ℝ} {t₀ T : ℝ}
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ inexactEnvelopeBPlus ν c kd p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  let φ : ℝ → ℝ := fun r ↦ kd r * exp (c * r)
  have hφ : ContinuousOn φ (Set.Icc t₀ T) := hkd.mul
    (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := c)).mul continuousOn_id))
  have hα : ContinuousOn (fun s ↦ ν⁻¹ * exp (-c * s)) (Set.Icc t₀ T) := continuousOn_const.mul
    (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -c)).mul continuousOn_id))
  refine continuousOn_factor_integral hα hφ fun s _ t _ ↦ ?_
  have hcongr : ∀ r ∈ Set.uIcc s t, kd r * exp (c * (r - s)) = exp (-c * s) * φ r := fun r _ ↦ by
    simp only [φ]; rw [mul_left_comm, ← exp_add]; congr 2; ring
  rw [inexactEnvelopeBPlus_apply, integral_congr hcongr, intervalIntegral.integral_const_mul]; ring

private lemma continuousOn_inexactEnvelopeBMinus (ν c : ℝ) {kd : ℝ → ℝ} {t₀ T : ℝ}
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ inexactEnvelopeBMinus ν c kd p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  simpa only [inexactEnvelopeBMinus_apply, ← inexactEnvelopeBPlus_apply] using
    continuousOn_inexactEnvelopeBPlus ν (-c) hkd

private lemma continuousOn_varianceGap_core (σ₀ a b t₀ T : ℝ) {Bp Bm : ℝ → ℝ → ℝ}
    (hBp : ContinuousOn (fun p : ℝ × ℝ ↦ Bp p.1 p.2) (Set.Icc t₀ T ×ˢ Set.Icc t₀ T))
    (hBm : ContinuousOn (fun p : ℝ × ℝ ↦ Bm p.1 p.2) (Set.Icc t₀ T ×ˢ Set.Icc t₀ T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ σ₀ * (exp (2 * a * (p.2 - p.1)) * (1 + Bm p.1 p.2) ^ 2 -
      exp (-2 * b * (p.2 - p.1)) * (max 0 (1 - Bp p.1 p.2)) ^ 2))
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  have hdt : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - p.1) (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) :=
    continuousOn_snd.sub continuousOn_fst
  have hmax : ContinuousOn (fun p : ℝ × ℝ ↦ max (0 : ℝ) (1 - Bp p.1 p.2))
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) :=
    (continuous_const.max continuous_id).comp_continuousOn
      ((continuousOn_const (c := (1 : ℝ))).sub hBp)
  exact continuousOn_const.mul
    (((Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := 2 * a)).mul hdt)).mul
        ((continuousOn_const.add hBm).pow 2)).sub
      ((Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -2 * b)).mul hdt)).mul
        (hmax.pow 2)))

/-- Repaired open-loop variance gap indicator (`\eqref{eq:chk_bound}`) on `[t₀, t]`. -/
noncomputable def mdpcVarianceGap (σ₀ a b pbar ν : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  σ₀ * (exp (2 * a * (t - t₀)) * (1 + riccatiEnvelopeBMinus pbar ν a kd t₀ t) ^ 2 -
    exp (-2 * b * (t - t₀)) * (max 0 (1 - riccatiEnvelopeBPlus pbar ν b kd t₀ t)) ^ 2)
/-- Defining equality for `mdpcVarianceGap`. -/
theorem mdpcVarianceGap_def (σ₀ a b pbar ν : ℝ) (kd : ℝ → ℝ) :
    mdpcVarianceGap σ₀ a b pbar ν kd = fun t₀ t ↦
      σ₀ * (exp (2 * a * (t - t₀)) * (1 + riccatiEnvelopeBMinus pbar ν a kd t₀ t) ^ 2 -
        exp (-2 * b * (t - t₀)) * (max 0 (1 - riccatiEnvelopeBPlus pbar ν b kd t₀ t)) ^ 2) :=
  by rfl
/-- Evaluation of `mdpcVarianceGap`. -/
@[simp, grind =] theorem mdpcVarianceGap_apply (σ₀ a b pbar ν : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) :
    mdpcVarianceGap σ₀ a b pbar ν kd t₀ t =
      σ₀ * (exp (2 * a * (t - t₀)) * (1 + riccatiEnvelopeBMinus pbar ν a kd t₀ t) ^ 2 -
        exp (-2 * b * (t - t₀)) * (max 0 (1 - riccatiEnvelopeBPlus pbar ν b kd t₀ t)) ^ 2) :=
  by rfl
/-- Initial vanishing `mdpcVarianceGap σ₀ a b pbar ν kd t₀ t₀ = 0`. -/
theorem mdpcVarianceGap_self (σ₀ a b pbar ν : ℝ) (kd : ℝ → ℝ) (t₀ : ℝ) :
    mdpcVarianceGap σ₀ a b pbar ν kd t₀ t₀ = 0 := by simp [mdpcVarianceGap_apply]
/-- Nonnegativity of `mdpcVarianceGap`. -/
theorem mdpcVarianceGap_nonneg {σ₀ a b pbar ν t₀ t : ℝ} {kd : ℝ → ℝ}
    (hσ : 0 ≤ σ₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) : 0 ≤ mdpcVarianceGap σ₀ a b pbar ν kd t₀ t :=
  mul_nonneg hσ (varianceGap_diff_nonneg ha hb ht
    (riccatiEnvelopeBPlus_nonneg hν ht hkd) (riccatiEnvelopeBMinus_nonneg hν ht hkd))
/-- Monotonicity of `mdpcVarianceGap` in `σ₀`. -/
theorem mdpcVarianceGap_mono_sigma {σ₁ σ₂ a b pbar ν t₀ t : ℝ} {kd : ℝ → ℝ}
    (hσ : σ₁ ≤ σ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) :
    mdpcVarianceGap σ₁ a b pbar ν kd t₀ t ≤ mdpcVarianceGap σ₂ a b pbar ν kd t₀ t :=
  mul_le_mul_of_nonneg_right hσ (varianceGap_diff_nonneg ha hb ht
    (riccatiEnvelopeBPlus_nonneg hν ht hkd) (riccatiEnvelopeBMinus_nonneg hν ht hkd))
/-- Joint continuity of `(s, t) ↦ mdpcVarianceGap σ₀ a b pbar ν kd s t` on `[t₀, T] × [t₀, T]`. -/
theorem continuousOn_mdpcVarianceGap (σ₀ a b pbar ν : ℝ) {kd : ℝ → ℝ} {t₀ T : ℝ}
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mdpcVarianceGap σ₀ a b pbar ν kd p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  simpa only [mdpcVarianceGap_apply] using continuousOn_varianceGap_core σ₀ a b t₀ T
    (continuousOn_riccatiEnvelopeBPlus _ _ _ hkd) (continuousOn_riccatiEnvelopeBMinus _ _ _ hkd)

/-- Open-loop variance enclosure width bound: any `m` in the repaired open-loop variance
enclosure interval `[L, U]` satisfies `|measureVariance (lam t).fst - m| ≤ mdpcVarianceGap`. -/
theorem abs_sub_le_mdpcVarianceGap_of_openLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν : ℝ} (hν : 0 < ν) {kd ko : ℝ → ℝ}
    {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    (hkd_nn : ∀ r ∈ Set.Icc t₀ T, 0 ≤ kd r)
    (hvar₀ : measureVariance (lam₀ : Measure (Phase(d))).snd =
      measureVariance (lam₀ : Measure (Phase(d))).fst)
    {t m : ℝ} (ht : t ∈ Set.Icc t₀ T)
    (hm : m ∈ Set.Icc
      (measureVariance (lam₀ : Measure (Phase(d))).fst * exp (-2 * b * (t - t₀)) *
        (max 0 (1 - riccatiEnvelopeBPlus pbar ν b kd t₀ t)) ^ 2)
      (measureVariance (lam₀ : Measure (Phase(d))).fst * exp (2 * a * (t - t₀)) *
        (1 + riccatiEnvelopeBMinus pbar ν a kd t₀ t) ^ 2)) :
    |measureVariance (lam t : Measure (Phase(d))).fst - m| ≤
      mdpcVarianceGap (measureVariance (lam₀ : Measure (Phase(d))).fst) a b pbar ν kd t₀ t := by
  have hb := measureVariance_fst_openLoop_bounds hPc hPsymm hPb hν h hkd hko hkd_nn hvar₀ ht
  rw [mdpcVarianceGap_apply, abs_sub_le_iff]; constructor <;> linarith [hb.1, hb.2, hm.1, hm.2]

/-- Repaired inexact open-loop variance gap indicator (`\eqref{eq:chk_bound_0}`) on `[t₀, t]`. -/
noncomputable def mdpcInexactVarianceGap (σ₀ a b ν : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  σ₀ * (exp (2 * a * (t - t₀)) * (1 + inexactEnvelopeBMinus ν a kd t₀ t) ^ 2 -
    exp (-2 * b * (t - t₀)) * (max 0 (1 - inexactEnvelopeBPlus ν b kd t₀ t)) ^ 2)
/-- Defining equality for `mdpcInexactVarianceGap`. -/
theorem mdpcInexactVarianceGap_def (σ₀ a b ν : ℝ) (kd : ℝ → ℝ) :
    mdpcInexactVarianceGap σ₀ a b ν kd = fun t₀ t ↦
      σ₀ * (exp (2 * a * (t - t₀)) * (1 + inexactEnvelopeBMinus ν a kd t₀ t) ^ 2 -
        exp (-2 * b * (t - t₀)) * (max 0 (1 - inexactEnvelopeBPlus ν b kd t₀ t)) ^ 2) := by rfl
/-- Evaluation of `mdpcInexactVarianceGap`. -/
@[simp, grind =] theorem mdpcInexactVarianceGap_apply (σ₀ a b ν : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) :
    mdpcInexactVarianceGap σ₀ a b ν kd t₀ t =
      σ₀ * (exp (2 * a * (t - t₀)) * (1 + inexactEnvelopeBMinus ν a kd t₀ t) ^ 2 -
        exp (-2 * b * (t - t₀)) * (max 0 (1 - inexactEnvelopeBPlus ν b kd t₀ t)) ^ 2) := by rfl
/-- Initial vanishing `mdpcInexactVarianceGap σ₀ a b ν kd t₀ t₀ = 0`. -/
theorem mdpcInexactVarianceGap_self (σ₀ a b ν : ℝ) (kd : ℝ → ℝ) (t₀ : ℝ) :
    mdpcInexactVarianceGap σ₀ a b ν kd t₀ t₀ = 0 := by simp [mdpcInexactVarianceGap_apply]
/-- Nonnegativity of `mdpcInexactVarianceGap`. -/
theorem mdpcInexactVarianceGap_nonneg {σ₀ a b ν t₀ t : ℝ} {kd : ℝ → ℝ}
    (hσ : 0 ≤ σ₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) : 0 ≤ mdpcInexactVarianceGap σ₀ a b ν kd t₀ t :=
  mul_nonneg hσ (varianceGap_diff_nonneg ha hb ht
    (inexactEnvelopeBPlus_nonneg hν ht hkd) (inexactEnvelopeBMinus_nonneg hν ht hkd))
/-- Monotonicity of `mdpcInexactVarianceGap` in `σ₀`. -/
theorem mdpcInexactVarianceGap_mono_sigma {σ₁ σ₂ a b ν t₀ t : ℝ} {kd : ℝ → ℝ}
    (hσ : σ₁ ≤ σ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) :
    mdpcInexactVarianceGap σ₁ a b ν kd t₀ t ≤ mdpcInexactVarianceGap σ₂ a b ν kd t₀ t :=
  mul_le_mul_of_nonneg_right hσ (varianceGap_diff_nonneg ha hb ht
    (inexactEnvelopeBPlus_nonneg hν ht hkd) (inexactEnvelopeBMinus_nonneg hν ht hkd))
/-- Joint continuity of `(s, t) ↦ mdpcInexactVarianceGap σ₀ a b ν kd s t` on `[t₀, T] × [t₀, T]`. -/
theorem continuousOn_mdpcInexactVarianceGap (σ₀ a b ν : ℝ) {kd : ℝ → ℝ} {t₀ T : ℝ}
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mdpcInexactVarianceGap σ₀ a b ν kd p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  simpa only [mdpcInexactVarianceGap_apply] using continuousOn_varianceGap_core σ₀ a b t₀ T
    (continuousOn_inexactEnvelopeBPlus ν b hkd) (continuousOn_inexactEnvelopeBMinus ν a hkd)

/-- Inexact open-loop variance enclosure width bound: any `m` in `[L, U]` satisfies
`|measureVariance (lam t).fst - m| ≤ mdpcInexactVarianceGap`. -/
theorem abs_sub_le_mdpcInexactVarianceGap_of_inexact {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} (hν : 0 < ν) {kd ko : ℝ → ℝ}
    {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    (hkd_nn : ∀ r ∈ Set.Icc t₀ T, 0 ≤ kd r)
    (hvar₀ : measureVariance (lam₀ : Measure (Phase(d))).snd =
      measureVariance (lam₀ : Measure (Phase(d))).fst)
    {t m : ℝ} (ht : t ∈ Set.Icc t₀ T)
    (hm : m ∈ Set.Icc
      (measureVariance (lam₀ : Measure (Phase(d))).fst * exp (-2 * b * (t - t₀)) *
        (max 0 (1 - inexactEnvelopeBPlus ν b kd t₀ t)) ^ 2)
      (measureVariance (lam₀ : Measure (Phase(d))).fst * exp (2 * a * (t - t₀)) *
        (1 + inexactEnvelopeBMinus ν a kd t₀ t) ^ 2)) :
    |measureVariance (lam t : Measure (Phase(d))).fst - m| ≤
      mdpcInexactVarianceGap (measureVariance (lam₀ : Measure (Phase(d))).fst) a b ν kd t₀ t := by
  have hb := measureVariance_fst_inexact_bounds hPc hPsymm hPb hν h hkd hko hkd_nn hvar₀ ht
  rw [mdpcInexactVarianceGap_apply, abs_sub_le_iff]
  constructor <;> linarith [hb.1, hb.2, hm.1, hm.2]

/-- Repaired relative first-moment deviation indicator (`\eqref{eq:chk_ave}`). -/
noncomputable def mdpcMeanDeviation (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  |ν⁻¹ * ∫ s in t₀..t, (kd s + ko s)|
/-- Defining equality for `mdpcMeanDeviation`. -/
theorem mdpcMeanDeviation_def (ν : ℝ) (kd ko : ℝ → ℝ) :
    mdpcMeanDeviation ν kd ko = fun t₀ t ↦ |ν⁻¹ * ∫ s in t₀..t, (kd s + ko s)| := by rfl
/-- Evaluation of `mdpcMeanDeviation`. -/
@[simp, grind =] theorem mdpcMeanDeviation_apply (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ t : ℝ) :
    mdpcMeanDeviation ν kd ko t₀ t = |ν⁻¹ * ∫ s in t₀..t, (kd s + ko s)| := by rfl
/-- Initial vanishing `mdpcMeanDeviation ν kd ko t₀ t₀ = 0`. -/
theorem mdpcMeanDeviation_self (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ : ℝ) :
    mdpcMeanDeviation ν kd ko t₀ t₀ = 0 := by simp [mdpcMeanDeviation_apply]
/-- Nonnegativity of `mdpcMeanDeviation`. -/
theorem mdpcMeanDeviation_nonneg (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ t : ℝ) :
    0 ≤ mdpcMeanDeviation ν kd ko t₀ t := abs_nonneg _
/-- Joint continuity of `(s, t) ↦ mdpcMeanDeviation ν kd ko s t` on `[t₀, T] × [t₀, T]`. -/
theorem continuousOn_mdpcMeanDeviation (ν : ℝ) {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mdpcMeanDeviation ν kd ko p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.Icc t₀ T) := by
  have hsum : ContinuousOn (fun u ↦ kd u + ko u) (Set.Icc t₀ T) := hkd.add hko
  simpa only [mdpcMeanDeviation_apply] using
    (continuousOn_factor_integral (continuousOn_const (c := ν⁻¹)) hsum fun _ _ _ _ ↦ rfl).abs

/-- Exact relative mean deviation identity along an aligned `IsMeanFieldInexactSol`. -/
theorem norm_firstMoment_sub_fst_inexact_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    (hm₀ : firstMoment (lam₀ : Measure (Phase(d))).fst =
      firstMoment (lam₀ : Measure (Phase(d))).snd)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ‖firstMoment (lam t : Measure (Phase(d))).fst -
        firstMoment (lam₀ : Measure (Phase(d))).fst‖ =
      mdpcMeanDeviation ν kd ko t₀ t * ‖firstMoment (lam₀ : Measure (Phase(d))).fst‖ := by
  rw [firstMoment_fst_inexact_eq hPm hPsymm hPb h ht, ← hm₀, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_eq_abs, mdpcMeanDeviation_apply]

/-- Mean contraction bound along an aligned `IsMeanFieldInexactSol` when `0 ≤ kd + ko` on `[t₀, t]`
and `mdpcMeanDeviation ν kd ko t₀ t ≤ 1`. -/
theorem norm_firstMoment_fst_inexact_le_of_mdpcMeanDeviation_le_one {d : ℕ}
    {P : Euc(d) → Euc(d) → ℝ} (hPm : Measurable (Function.uncurry P))
    (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {ν : ℝ} (hν : 0 < ν) {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    (hm₀ : firstMoment (lam₀ : Measure (Phase(d))).fst =
      firstMoment (lam₀ : Measure (Phase(d))).snd)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) (hsum_nn : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s + ko s)
    (hdev : mdpcMeanDeviation ν kd ko t₀ t ≤ 1) :
    ‖firstMoment (lam t : Measure (Phase(d))).fst‖ =
        (1 - mdpcMeanDeviation ν kd ko t₀ t) * ‖firstMoment (lam₀ : Measure (Phase(d))).fst‖ ∧
      ‖firstMoment (lam t : Measure (Phase(d))).fst‖ ≤
        ‖firstMoment (lam₀ : Measure (Phase(d))).fst‖ := by
  have hdev_eq : mdpcMeanDeviation ν kd ko t₀ t = ν⁻¹ * ∫ s in t₀..t, (kd s + ko s) :=
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν.le)
      (intervalIntegral.integral_nonneg ht.1 hsum_nn))
  have hnorm_eq : ‖firstMoment (lam t : Measure (Phase(d))).fst‖ =
      (1 - mdpcMeanDeviation ν kd ko t₀ t) * ‖firstMoment (lam₀ : Measure (Phase(d))).fst‖ := by
    rw [firstMoment_fst_inexact_eq_of_eq hPm hPsymm hPb h hm₀ ht, ← hdev_eq, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hdev)]
  exact ⟨hnorm_eq, hnorm_eq ▸ mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self 1 (mdpcMeanDeviation_nonneg ν kd ko t₀ t))⟩

end Indicators

section TriggerTimes

/-- Trigger time candidate set `{ t ∈ Set.Ioc s T | δ < gap s t }` after time `s`. -/
def mdpcTriggerSet (gap : ℝ → ℝ → ℝ) (s T δ : ℝ) : Set ℝ := { t ∈ Set.Ioc s T | δ < gap s t }
/-- Defining equality for `mdpcTriggerSet`. -/
theorem mdpcTriggerSet_def (gap : ℝ → ℝ → ℝ) (s T δ : ℝ) :
    mdpcTriggerSet gap s T δ = { t ∈ Set.Ioc s T | δ < gap s t } := by rfl
/-- Membership characterization for `mdpcTriggerSet`. -/
@[simp, grind =] theorem mem_mdpcTriggerSet_iff (gap : ℝ → ℝ → ℝ) (s T δ t : ℝ) :
    t ∈ mdpcTriggerSet gap s T δ ↔ t ∈ Set.Ioc s T ∧ δ < gap s t := by rfl

/-- Next recalibration trigger time after `s` on horizon `T` for gap `gap` and threshold `δ`. -/
noncomputable def mdpcNextTime (gap : ℝ → ℝ → ℝ) (s T δ : ℝ) : ℝ := by classical
  exact if (mdpcTriggerSet gap s T δ).Nonempty then sInf (mdpcTriggerSet gap s T δ) else T
/-- Characterization of `mdpcNextTime` when the trigger set is nonempty. -/
@[simp] theorem mdpcNextTime_eq_sInf {gap : ℝ → ℝ → ℝ} {s T δ : ℝ}
    (hne : (mdpcTriggerSet gap s T δ).Nonempty) :
    mdpcNextTime gap s T δ = sInf (mdpcTriggerSet gap s T δ) := by
  classical simp [mdpcNextTime, hne]
/-- Characterization of `mdpcNextTime` when the trigger set is empty. -/
@[simp] theorem mdpcNextTime_eq_horizon {gap : ℝ → ℝ → ℝ} {s T δ : ℝ}
    (hne : ¬(mdpcTriggerSet gap s T δ).Nonempty) :
    mdpcNextTime gap s T δ = T := by classical simp [mdpcNextTime, hne]
/-- Explicit `if ... then ... else ...` equivalence for `mdpcNextTime`. -/
theorem mdpcNextTime_eq_ite (gap : ℝ → ℝ → ℝ) (s T δ : ℝ)
    [Decidable (mdpcTriggerSet gap s T δ).Nonempty] :
    mdpcNextTime gap s T δ =
      if (mdpcTriggerSet gap s T δ).Nonempty then sInf (mdpcTriggerSet gap s T δ) else T := by
  by_cases hne : (mdpcTriggerSet gap s T δ).Nonempty <;> simp [hne]
/-- Fixed point at the horizon: `mdpcNextTime gap T T δ = T`. -/
@[simp] theorem mdpcNextTime_self (gap : ℝ → ℝ → ℝ) (T δ : ℝ) :
    mdpcNextTime gap T T δ = T :=
  mdpcNextTime_eq_horizon fun ⟨_, ht, _⟩ ↦ lt_irrefl T (ht.1.trans_le ht.2)

/-- Recalibration time sequence generated by iterating `step : ℝ → ℝ` from `t₀`. -/
def mdpcRecalTime (step : ℝ → ℝ) (t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | k + 1 => step (mdpcRecalTime step t₀ k)
/-- Initial recalibration time `mdpcRecalTime step t₀ 0 = t₀`. -/
@[simp] theorem mdpcRecalTime_zero (step : ℝ → ℝ) (t₀ : ℝ) :
    mdpcRecalTime step t₀ 0 = t₀ := by rfl
/-- Step recurrence `mdpcRecalTime step t₀ (k + 1) = step (mdpcRecalTime step t₀ k)`. -/
@[simp] theorem mdpcRecalTime_succ (step : ℝ → ℝ) (t₀ : ℝ) (k : ℕ) :
    mdpcRecalTime step t₀ (k + 1) = step (mdpcRecalTime step t₀ k) := by rfl

/-- Compactness uniform dwell-time lemma: any jointly continuous gap on `[t₀, T] × [t₀, T]`
vanishing on the diagonal stays strictly below `δ > 0` on `[s, s + h) ∩ [s, T]`. -/
theorem exists_uniform_dwellTime_of_continuousOn {gap : ℝ → ℝ → ℝ} {t₀ T δ : ℝ}
    (hgap : ContinuousOn (fun p : ℝ × ℝ ↦ gap p.1 p.2) (Set.Icc t₀ T ×ˢ Set.Icc t₀ T))
    (hdiag : ∀ s ∈ Set.Icc t₀ T, gap s s = 0) (hδ : 0 < δ) :
    ∃ h > 0, ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc s T, t < s + h → |gap s t| < δ := by
  obtain ⟨h, hh, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hgap) δ hδ
  refine ⟨h, hh, fun s hs t ht hlt ↦ ?_⟩
  have hprod : dist (s, t) (s, s) < h := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1),
      max_eq_right (sub_nonneg.mpr ht.1)]; linarith
  simpa only [Real.dist_eq, hdiag s hs, sub_zero] using
    hdist (s, t) ⟨hs, ⟨hs.1.trans ht.1, ht.2⟩⟩ (s, s) ⟨hs, hs⟩ hprod

/-- Range containment `mdpcNextTime gap s T δ ∈ Set.Icc s T` whenever `s ≤ T`. -/
theorem mdpcNextTime_mem_Icc {gap : ℝ → ℝ → ℝ} {s T δ : ℝ} (hsT : s ≤ T) :
    mdpcNextTime gap s T δ ∈ Set.Icc s T := by
  by_cases hne : (mdpcTriggerSet gap s T δ).Nonempty
  · rw [mdpcNextTime_eq_sInf hne]; obtain ⟨t₀, ht₀⟩ := hne
    have hbdd : BddBelow (mdpcTriggerSet gap s T δ) := ⟨s, fun _ hu ↦ hu.1.1.le⟩
    exact ⟨le_csInf ⟨t₀, ht₀⟩ fun _ hu ↦ hu.1.1.le, (csInf_le hbdd ht₀).trans ht₀.1.2⟩
  · rw [mdpcNextTime_eq_horizon hne]; exact ⟨hsT, le_rfl⟩

/-- Lower step bound for `mdpcNextTime`: if `gap s t ≤ δ` on `[s, s + h) ∩ [s, T]`, then either
`mdpcNextTime gap s T δ = T` or `s + h ≤ mdpcNextTime gap s T δ`. -/
theorem mdpcNextTime_step_ge {gap : ℝ → ℝ → ℝ} {s T δ h : ℝ}
    (hdwell : ∀ t ∈ Set.Icc s T, t < s + h → gap s t ≤ δ) :
    mdpcNextTime gap s T δ = T ∨ s + h ≤ mdpcNextTime gap s T δ := by
  by_cases hne : (mdpcTriggerSet gap s T δ).Nonempty
  · right; rw [mdpcNextTime_eq_sInf hne]
    exact le_csInf hne fun t ht ↦ by_contra fun hlt ↦
      (not_lt_of_ge (hdwell t ⟨ht.1.1.le, ht.1.2⟩ (not_le.mp hlt))) ht.2
  · left; exact mdpcNextTime_eq_horizon hne

/-- Threshold equality at an active trigger time: if `mdpcTriggerSet gap s T δ` is nonempty and
`gap s` is continuous on `[s, T]` with `gap s s ≤ δ`, then `mdpcNextTime < T` and
`gap s (mdpcNextTime gap s T δ) = δ`. -/
theorem mdpcNextTime_eq_threshold {gap : ℝ → ℝ → ℝ} {s T δ : ℝ} (hsT : s ≤ T)
    (hcont : ContinuousOn (gap s) (Set.Icc s T)) (h0 : gap s s ≤ δ)
    (hne : (mdpcTriggerSet gap s T δ).Nonempty) :
    mdpcNextTime gap s T δ < T ∧ gap s (mdpcNextTime gap s T δ) = δ := by
  set tstar := mdpcNextTime gap s T δ
  have htstar_eq : tstar = sInf (mdpcTriggerSet gap s T δ) := mdpcNextTime_eq_sInf hne
  have htstar_mem : tstar ∈ Set.Icc s T := mdpcNextTime_mem_Icc hsT
  have hbdd : BddBelow (mdpcTriggerSet gap s T δ) := ⟨s, fun _ hu ↦ hu.1.1.le⟩
  have hle : gap s tstar ≤ δ := (eq_or_lt_of_le htstar_mem.1).elim (· ▸ h0) fun h_lt ↦
    by_contra fun hgt ↦ by
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp (hcont tstar htstar_mem)
        (gap s tstar - δ) (sub_pos.mpr (not_le.mp hgt))
      let u : ℝ := max ((s + tstar) / 2) (tstar - r / 2)
      have hu_lt : u < tstar := max_lt (by linarith) (by linarith)
      have hu_gt : s < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hdu := hr ⟨hu_gt.le, hu_lt.le.trans htstar_mem.2⟩ <| by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
        linarith [le_max_right ((s + tstar) / 2) (tstar - r / 2)]
      rw [Real.dist_eq, abs_lt] at hdu
      have hu_mem : u ∈ mdpcTriggerSet gap s T δ :=
        ⟨⟨hu_gt, hu_lt.le.trans htstar_mem.2⟩, by linarith⟩
      linarith [hu_lt, htstar_eq ▸ csInf_le hbdd hu_mem]
  have hge : δ ≤ gap s tstar := by_contra fun hlt ↦ by
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp (hcont tstar htstar_mem)
      (δ - gap s tstar) (sub_pos.mpr (not_le.mp hlt))
    obtain ⟨u, hu, hu_lt⟩ :=
      exists_lt_of_csInf_lt hne (htstar_eq ▸ lt_add_of_pos_right tstar hr_pos)
    have hdu := hr ⟨hu.1.1.le, hu.1.2⟩ <| by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (htstar_eq ▸ csInf_le hbdd hu))]; linarith
    rw [Real.dist_eq, abs_lt] at hdu; linarith [hu.2]
  refine ⟨lt_of_le_of_ne htstar_mem.2 fun hT ↦ ?_, le_antisymm hle hge⟩
  obtain ⟨u, hu⟩ := hne
  linarith [hu.2, le_antisymm (hu.1.2.trans_eq hT.symm) (htstar_eq ▸ csInf_le hbdd hu) ▸ hle]

/-- Gap invariant on `[s, mdpcNextTime gap s T δ]`: for continuous `gap s` on `[s, T]` with
`gap s s ≤ δ`, every `t ∈ Set.Icc s (mdpcNextTime gap s T δ)` satisfies `gap s t ≤ δ`. -/
theorem mdpcNextTime_gap_le {gap : ℝ → ℝ → ℝ} {s T δ : ℝ} (hsT : s ≤ T)
    (hcont : ContinuousOn (gap s) (Set.Icc s T)) (h0 : gap s s ≤ δ) :
    ∀ t ∈ Set.Icc s (mdpcNextTime gap s T δ), gap s t ≤ δ := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hst
  · exact h0
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · by_cases hne : (mdpcTriggerSet gap s T δ).Nonempty
      · exact (mdpcNextTime_eq_threshold hsT hcont h0 hne).2.le
      · rw [mdpcNextTime_eq_horizon hne] at hst ⊢
        exact by_contra fun hgt ↦ hne ⟨T, ⟨hst, le_rfl⟩, not_le.mp hgt⟩
    · by_contra! hgt
      have htrig : t ∈ mdpcTriggerSet gap s T δ :=
        ⟨⟨hst, hlt.le.trans (mdpcNextTime_mem_Icc hsT).2⟩, hgt⟩
      have hbdd : BddBelow (mdpcTriggerSet gap s T δ) := ⟨s, fun _ hu ↦ hu.1.1.le⟩
      linarith [mdpcNextTime_eq_sInf ⟨t, htrig⟩ ▸ csInf_le hbdd htrig]

/-- Generic finite-step termination: a monotone `step` with uniform dwell time `h > 0` on
`[t₀, T)` and `step T = T` reaches `T` in at most `Nat.floor ((T - t₀) / h) + 1` steps. -/
theorem mdpcRecalTime_finite_termination {step : ℝ → ℝ} {t₀ T h : ℝ} (ht₀T : t₀ ≤ T) (hh : 0 < h)
    (hstep : ∀ s ∈ Set.Ico t₀ T, s ≤ step s ∧ step s ≤ T ∧ (step s = T ∨ s + h ≤ step s))
    (hT : step T = T) :
    (∀ k : ℕ, t₀ ≤ mdpcRecalTime step t₀ k ∧
        mdpcRecalTime step t₀ k ≤ mdpcRecalTime step t₀ (k + 1) ∧
        mdpcRecalTime step t₀ k ≤ T) ∧
      mdpcRecalTime step t₀ (Nat.floor ((T - t₀) / h) + 1) = T := by
  have hall : ∀ s ∈ Set.Icc t₀ T, s ≤ step s ∧ step s ≤ T := fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h_eq ↦ by rw [h_eq, hT]; exact ⟨le_rfl, le_rfl⟩)
      fun h_lt ↦ let ⟨h1, h2, _⟩ := hstep s ⟨hs.1, h_lt⟩; ⟨h1, h2⟩
  have hmono : ∀ k : ℕ, t₀ ≤ mdpcRecalTime step t₀ k ∧ mdpcRecalTime step t₀ k ≤ T :=
    Nat.rec ⟨le_rfl, ht₀T⟩ fun k ih ↦ ⟨ih.1.trans (hall _ ih).1, (hall _ ih).2⟩
  have hprog : ∀ k : ℕ,
      mdpcRecalTime step t₀ k = T ∨ t₀ + (k : ℝ) * h ≤ mdpcRecalTime step t₀ k :=
    Nat.rec (Or.inr (by simp)) fun k ih ↦ (eq_or_lt_of_le (hmono k).2).elim
      (fun hkT ↦ Or.inl (by rw [mdpcRecalTime_succ, hkT, hT])) fun hk_lt ↦
      ih.elim (fun h_eq ↦ absurd h_eq hk_lt.ne) fun _ ↦
        (hstep _ ⟨(hmono k).1, hk_lt⟩).2.2.elim (fun hsT ↦ Or.inl (by rw [mdpcRecalTime_succ, hsT]))
          fun _ ↦ Or.inr (by rw [mdpcRecalTime_succ, Nat.cast_succ]; linarith)
  refine ⟨fun k ↦ ⟨(hmono k).1, (hall _ (hmono k)).1, (hmono k).2⟩, ?_⟩
  rcases hprog (Nat.floor ((T - t₀) / h) + 1) with hKT | hK
  · exact hKT
  · have hlt : (T - t₀) / h < (↑(Nat.floor ((T - t₀) / h) + 1) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hh).mp hlt, hK, (hmono (Nat.floor ((T - t₀) / h) + 1)).2]

private lemma nextTime_dwell_props {gap gapMax : ℝ → ℝ → ℝ} {t₀ T δ h s : ℝ}
    (hs : s ∈ Set.Ico t₀ T) (hmono : ∀ t ∈ Set.Icc s T, gap s t ≤ gapMax s t)
    (hdwell : ∀ s' ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc s' T, t < s' + h → |gapMax s' t| < δ) :
    s ≤ mdpcNextTime gap s T δ ∧ mdpcNextTime gap s T δ ≤ T ∧
      (mdpcNextTime gap s T δ = T ∨ s + h ≤ mdpcNextTime gap s T δ) :=
  let hm := mdpcNextTime_mem_Icc (gap := gap) (δ := δ) hs.2.le
  ⟨hm.1, hm.2, mdpcNextTime_step_ge fun t ht hlt ↦
    ((hmono t ht).trans (le_abs_self _)).trans (hdwell s (Ico_subset_Icc_self hs) t ht hlt).le⟩

/-- Next recalibration trigger time for Algorithm 1 (`MdPC(σ²)`) from `s` with variance `σ₀`. -/
noncomputable def mdpcSigmaNextTime (σ₀ a b pbar ν : ℝ) (kd : ℝ → ℝ) (s T δ : ℝ) : ℝ :=
  mdpcNextTime (mdpcVarianceGap σ₀ a b pbar ν kd) s T δ
/-- Defining equality for `mdpcSigmaNextTime`. -/
theorem mdpcSigmaNextTime_def (σ₀ a b pbar ν : ℝ) (kd : ℝ → ℝ) :
    mdpcSigmaNextTime σ₀ a b pbar ν kd =
      fun s T δ ↦ mdpcNextTime (mdpcVarianceGap σ₀ a b pbar ν kd) s T δ := by rfl
/-- Evaluation of `mdpcSigmaNextTime`. -/
@[simp, grind =] theorem mdpcSigmaNextTime_apply (σ₀ a b pbar ν : ℝ) (kd : ℝ → ℝ) (s T δ : ℝ) :
    mdpcSigmaNextTime σ₀ a b pbar ν kd s T δ =
      mdpcNextTime (mdpcVarianceGap σ₀ a b pbar ν kd) s T δ := by rfl

/-- Algorithm 1 (`MdPC(σ²)`): uniform positive dwell time, per-interval variance gap `≤ δ`,
and finite-step termination for any uniformly bounded nonnegative variance profile `σ_fn`. -/
theorem mdpcSigma_dwellTime_and_termination {a b pbar ν t₀ T δ σMax : ℝ} {kd σ_fn : ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (hδ : 0 < δ)
    (hkd_cont : ContinuousOn kd (Set.Icc t₀ T)) (hkd_nn : ∀ r ∈ Set.Icc t₀ T, 0 ≤ kd r)
    (hσ_bd : ∀ s ∈ Set.Icc t₀ T, 0 ≤ σ_fn s ∧ σ_fn s ≤ σMax) :
    let step := fun s ↦ mdpcSigmaNextTime (σ_fn s) a b pbar ν kd s T δ
    ∃ h > 0,
      (∀ k : ℕ, t₀ ≤ mdpcRecalTime step t₀ k ∧
        mdpcRecalTime step t₀ k ≤ mdpcRecalTime step t₀ (k + 1) ∧
        mdpcRecalTime step t₀ k ≤ T) ∧
      (∀ k : ℕ, ∀ t ∈ Set.Icc (mdpcRecalTime step t₀ k) (mdpcRecalTime step t₀ (k + 1)),
        mdpcVarianceGap (σ_fn (mdpcRecalTime step t₀ k)) a b pbar ν kd
          (mdpcRecalTime step t₀ k) t ≤ δ) ∧
      mdpcRecalTime step t₀ (Nat.floor ((T - t₀) / h) + 1) = T := by
  intro step
  obtain ⟨h, hh, hdwell⟩ := exists_uniform_dwellTime_of_continuousOn
    (continuousOn_mdpcVarianceGap σMax a b pbar ν hkd_cont)
    (fun s _ ↦ mdpcVarianceGap_self σMax a b pbar ν kd s) hδ
  have hstep : ∀ s ∈ Set.Ico t₀ T, s ≤ step s ∧ step s ≤ T ∧ (step s = T ∨ s + h ≤ step s) := by
    refine fun s hs ↦ ?_
    simpa only [step, mdpcSigmaNextTime_apply] using nextTime_dwell_props hs
      (fun t ht ↦ mdpcVarianceGap_mono_sigma (pbar := pbar)
        (hσ_bd s (Ico_subset_Icc_self hs)).2 ha hb hν ht.1
        fun r hr ↦ hkd_nn r (Set.Icc_subset_Icc hs.1 ht.2 hr)) hdwell
  obtain ⟨hseq, hterm⟩ := mdpcRecalTime_finite_termination ht₀T hh hstep (by simp [step])
  refine ⟨h, hh, hseq, fun k t ht ↦ ?_, hterm⟩
  simp only [mdpcRecalTime_succ, step, mdpcSigmaNextTime_apply] at ht
  have hk_cc : mdpcRecalTime step t₀ k ∈ Set.Icc t₀ T := ⟨(hseq k).1, (hseq k).2.2⟩
  exact mdpcNextTime_gap_le hk_cc.2 (continuousOn_slice_Icc
    (continuousOn_mdpcVarianceGap _ a b pbar ν hkd_cont) hk_cc)
    (by rw [mdpcVarianceGap_self]; exact hδ.le) t ht

/-- Next recalibration time for Algorithm 2 (`MdPC(m₁, σ²)`) taking the earlier trigger between
the inexact variance gap (`≤ δ`) and the relative mean deviation (`≤ τ`). -/
noncomputable def mdpcMeanVarStep (σ_fn : ℝ → ℝ) (a b ν : ℝ) (kd ko : ℝ → ℝ)
    (T δ τ s : ℝ) : ℝ :=
  min (mdpcNextTime (fun u v ↦ mdpcInexactVarianceGap (σ_fn u) a b ν kd u v) s T δ)
    (mdpcNextTime (mdpcMeanDeviation ν kd ko) s T τ)
/-- Defining equality for `mdpcMeanVarStep`. -/
theorem mdpcMeanVarStep_def (σ_fn : ℝ → ℝ) (a b ν : ℝ) (kd ko : ℝ → ℝ) (T δ τ : ℝ) :
    mdpcMeanVarStep σ_fn a b ν kd ko T δ τ = fun s ↦
      min (mdpcNextTime (fun u v ↦ mdpcInexactVarianceGap (σ_fn u) a b ν kd u v) s T δ)
        (mdpcNextTime (mdpcMeanDeviation ν kd ko) s T τ) := by rfl
/-- Evaluation of `mdpcMeanVarStep`. -/
@[simp, grind =] theorem mdpcMeanVarStep_apply (σ_fn : ℝ → ℝ) (a b ν : ℝ) (kd ko : ℝ → ℝ)
    (T δ τ s : ℝ) :
    mdpcMeanVarStep σ_fn a b ν kd ko T δ τ s =
      min (mdpcNextTime (fun u v ↦ mdpcInexactVarianceGap (σ_fn u) a b ν kd u v) s T δ)
        (mdpcNextTime (mdpcMeanDeviation ν kd ko) s T τ) := by rfl

/-- Algorithm 2 (`MdPC(m₁, σ²)`): uniform positive dwell time, simultaneous per-interval variance
gap (`≤ δ`) and mean deviation (`≤ τ`) guarantees, and finite-step termination. -/
theorem mdpcMeanVar_dwellTime_and_termination {a b ν t₀ T δ τ σMax : ℝ} {kd ko σ_fn : ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (hδ : 0 < δ) (hτ : 0 < τ)
    (hkd_cont : ContinuousOn kd (Set.Icc t₀ T)) (hko_cont : ContinuousOn ko (Set.Icc t₀ T))
    (hkd_nn : ∀ r ∈ Set.Icc t₀ T, 0 ≤ kd r)
    (hσ_bd : ∀ s ∈ Set.Icc t₀ T, 0 ≤ σ_fn s ∧ σ_fn s ≤ σMax) :
    let step := mdpcMeanVarStep σ_fn a b ν kd ko T δ τ
    ∃ h > 0,
      (∀ k : ℕ, t₀ ≤ mdpcRecalTime step t₀ k ∧
        mdpcRecalTime step t₀ k ≤ mdpcRecalTime step t₀ (k + 1) ∧
        mdpcRecalTime step t₀ k ≤ T) ∧
      (∀ k : ℕ, ∀ t ∈ Set.Icc (mdpcRecalTime step t₀ k) (mdpcRecalTime step t₀ (k + 1)),
        mdpcInexactVarianceGap (σ_fn (mdpcRecalTime step t₀ k)) a b ν kd
            (mdpcRecalTime step t₀ k) t ≤ δ ∧
          mdpcMeanDeviation ν kd ko (mdpcRecalTime step t₀ k) t ≤ τ) ∧
      mdpcRecalTime step t₀ (Nat.floor ((T - t₀) / h) + 1) = T := by
  intro step
  obtain ⟨h₁, hh₁, hdwell₁⟩ := exists_uniform_dwellTime_of_continuousOn
    (continuousOn_mdpcInexactVarianceGap σMax a b ν hkd_cont)
    (fun s _ ↦ mdpcInexactVarianceGap_self σMax a b ν kd s) hδ
  obtain ⟨h₂, hh₂, hdwell₂⟩ := exists_uniform_dwellTime_of_continuousOn
    (continuousOn_mdpcMeanDeviation ν hkd_cont hko_cont)
    (fun s _ ↦ mdpcMeanDeviation_self ν kd ko s) hτ
  let h : ℝ := min h₁ h₂
  have hh : 0 < h := lt_min hh₁ hh₂
  have hstep : ∀ s ∈ Set.Ico t₀ T, s ≤ step s ∧ step s ≤ T ∧ (step s = T ∨ s + h ≤ step s) := by
    intro s hs
    have h1 := nextTime_dwell_props
      (gap := fun u v ↦ mdpcInexactVarianceGap (σ_fn u) a b ν kd u v) hs
      (fun t ht ↦ mdpcInexactVarianceGap_mono_sigma (hσ_bd s (Ico_subset_Icc_self hs)).2
        ha hb hν ht.1 fun r hr ↦ hkd_nn r (Set.Icc_subset_Icc hs.1 ht.2 hr)) hdwell₁
    have h2 := nextTime_dwell_props (gap := mdpcMeanDeviation ν kd ko) hs
      (fun _ _ ↦ le_rfl) hdwell₂
    simp only [step, mdpcMeanVarStep_apply]
    refine ⟨le_min h1.1 h2.1, min_le_of_left_le h1.2.1, ?_⟩
    rcases h1.2.2 with h1T | _ <;> rcases h2.2.2 with h2T | _
    · exact Or.inl (by rw [h1T, h2T, min_self])
    all_goals exact Or.inr (le_min
      (by linarith [min_le_left h₁ h₂, min_le_right h₁ h₂, h1.2.1, h2.2.1])
      (by linarith [min_le_left h₁ h₂, min_le_right h₁ h₂, h1.2.1, h2.2.1]))
  obtain ⟨hseq, hterm⟩ := mdpcRecalTime_finite_termination ht₀T hh hstep
    (by simp [step, mdpcMeanVarStep_apply])
  refine ⟨h, hh, hseq, fun k t ht ↦ ?_, hterm⟩
  simp only [mdpcRecalTime_succ, step, mdpcMeanVarStep_apply] at ht
  have hk_cc : mdpcRecalTime step t₀ k ∈ Set.Icc t₀ T := ⟨(hseq k).1, (hseq k).2.2⟩
  exact ⟨mdpcNextTime_gap_le hk_cc.2 (continuousOn_slice_Icc
      (continuousOn_mdpcInexactVarianceGap _ a b ν hkd_cont) hk_cc)
      (by rw [mdpcInexactVarianceGap_self]; exact hδ.le) t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
    mdpcNextTime_gap_le hk_cc.2 (continuousOn_slice_Icc
      (continuousOn_mdpcMeanDeviation ν hkd_cont hko_cont) hk_cc)
      (by rw [mdpcMeanDeviation_self]; exact hτ.le) t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩

end TriggerTimes

section Erratum3

/-- Erroneous printed first-moment indicator `\eqref{eq:chk_ave}`. -/
noncomputable def printedMdpcMeanIndicator (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  |1 - ν⁻¹ * ∫ s in t₀..(t - t₀), (kd s + ko s)|
/-- Defining equality for `printedMdpcMeanIndicator`. -/
theorem printedMdpcMeanIndicator_def (ν : ℝ) (kd ko : ℝ → ℝ) :
    printedMdpcMeanIndicator ν kd ko =
      fun t₀ t ↦ |1 - ν⁻¹ * ∫ s in t₀..(t - t₀), (kd s + ko s)| := by rfl
/-- Evaluation of `printedMdpcMeanIndicator`. -/
@[simp, grind =] theorem printedMdpcMeanIndicator_apply (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ t : ℝ) :
    printedMdpcMeanIndicator ν kd ko t₀ t =
      |1 - ν⁻¹ * ∫ s in t₀..(t - t₀), (kd s + ko s)| := by rfl

/-- Erratum 3 (Zeno collapse at `t₀ = 0`): for `τ < 1`, `0 < T`, and continuous `kd, ko` on
`[0, T]`, `printedMdpcMeanIndicator ν kd ko 0 t > τ` on a nontrivial `(0, δ')`. -/
theorem erratum3_printedMeanIndicator_zeno_at_zero {τ ν T : ℝ} {kd ko : ℝ → ℝ}
    (hτ : τ < 1) (hT : 0 < T) (hkd : ContinuousOn kd (Set.Icc 0 T))
    (hko : ContinuousOn ko (Set.Icc 0 T)) :
    ∃ δ' ∈ Set.Ioo 0 T, ∀ t ∈ Set.Ioo 0 δ', τ < printedMdpcMeanIndicator ν kd ko 0 t := by
  have hf_cont : ContinuousOn (printedMdpcMeanIndicator ν kd ko 0) (Set.Icc 0 T) :=
    (((continuousOn_const (c := (1 : ℝ))).sub ((continuousOn_const (c := ν⁻¹)).mul
      (continuousOn_primitive_Icc (hkd.add hko)))).abs).congr
        fun _ _ ↦ by simp [printedMdpcMeanIndicator_apply]
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp
    (hf_cont 0 ⟨le_rfl, hT.le⟩) (1 - τ) (sub_pos.mpr hτ)
  refine ⟨min r T / 2, ⟨half_pos (lt_min hr_pos hT), by linarith [min_le_right r T]⟩,
    fun t ht ↦ ?_⟩
  have hd := hr ⟨ht.1.le, by linarith [ht.2, min_le_right r T]⟩ <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2, min_le_left r T]
  rw [show printedMdpcMeanIndicator ν kd ko 0 0 = 1 by simp, Real.dist_eq, abs_lt] at hd
  linarith

/-- Erratum 3 (trigger collapse at `t₀ = 0`): `mdpcNextTime` for `printedMdpcMeanIndicator` at
`t₀ = 0` collapses immediately to `0` whenever `τ < 1` and `0 < T`. -/
theorem erratum3_printedMeanIndicator_nextTime_zero {τ ν T : ℝ} {kd ko : ℝ → ℝ}
    (hτ : τ < 1) (hT : 0 < T) (hkd : ContinuousOn kd (Set.Icc 0 T))
    (hko : ContinuousOn ko (Set.Icc 0 T)) :
    mdpcNextTime (printedMdpcMeanIndicator ν kd ko) 0 T τ = 0 := by
  obtain ⟨δ', hδ', hgt⟩ := erratum3_printedMeanIndicator_zeno_at_zero hτ hT hkd hko
  set S := mdpcTriggerSet (printedMdpcMeanIndicator ν kd ko) 0 T τ
  have hmem : ∀ r ∈ Set.Ioo 0 δ', r ∈ S := fun r hr ↦ ⟨⟨hr.1, (hr.2.trans hδ'.2).le⟩, hgt r hr⟩
  have hne : S.Nonempty := ⟨δ' / 2, hmem _ ⟨half_pos hδ'.1, half_lt_self hδ'.1⟩⟩
  have hbdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1.le⟩
  rw [mdpcNextTime_eq_sInf hne]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hne fun _ hu ↦ hu.1.1.le)
  linarith [min_le_left ε δ', csInf_le hbdd (hmem (min ε δ' / 2)
    ⟨half_pos (lt_min hε hδ'.1), (half_lt_self (lt_min hε hδ'.1)).trans_le (min_le_right _ _)⟩)]

/-- Erratum 3 (Zeno collapse at positive recalibration times): for `0 < t₀ < T`, `τ ≤ 1`,
`0 < ν`, and positive continuous `kd + ko` on `[0, T]`, `printedMdpcMeanIndicator > τ` on
`(t₀, min T (2 * t₀))`. -/
theorem erratum3_printedMeanIndicator_zeno_at_positive_recal {t₀ T τ ν : ℝ} {kd ko : ℝ → ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ < T) (hτ_le : τ ≤ 1) (hν : 0 < ν)
    (hkd : ContinuousOn kd (Set.Icc 0 T)) (hko : ContinuousOn ko (Set.Icc 0 T))
    (hpos : ∀ s ∈ Set.Icc 0 T, 0 < kd s + ko s) :
    ∀ t ∈ Set.Ioo t₀ (min T (2 * t₀)), τ < printedMdpcMeanIndicator ν kd ko t₀ t := by
  intro t ht
  have hsub_lt : t - t₀ < t₀ := by linarith [lt_of_lt_of_le ht.2 (min_le_right _ _)]
  have hsub_Icc : Set.Icc (t - t₀) t₀ ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (sub_pos.mpr ht.1).le ht₀T.le
  have hint_pos : 0 < ∫ s in (t - t₀)..t₀, (kd s + ko s) :=
    integral_pos hsub_lt ((hkd.add hko).mono hsub_Icc)
      (fun s hs ↦ (hpos s (hsub_Icc (Ioc_subset_Icc_self hs))).le)
      ⟨t₀, ⟨hsub_lt.le, le_rfl⟩, hpos t₀ ⟨ht₀.le, ht₀T.le⟩⟩
  rw [printedMdpcMeanIndicator_apply, integral_symm]
  have hmul := mul_neg_of_pos_of_neg (inv_pos.mpr hν) (neg_neg_of_pos hint_pos)
  exact lt_of_le_of_lt hτ_le (lt_of_lt_of_le (by linarith) (le_abs_self _))

/-- Erratum 3 counterexample: at `t₀ = 2, t = 3, ν = 1, kd = ko ≡ 1`, the printed indicator
yields `3` while `mdpcMeanDeviation` yields `2`. -/
theorem erratum3_printedMeanIndicator_wrong_limit_example :
    printedMdpcMeanIndicator 1 (fun _ ↦ 1) (fun _ ↦ 1) 2 3 = 3 ∧
      mdpcMeanDeviation 1 (fun _ ↦ 1) (fun _ ↦ 1) 2 3 = 2 := by
  simp [printedMdpcMeanIndicator_apply, mdpcMeanDeviation_apply]; norm_num

end Erratum3

section Remark41

/-- Remark 4.1 (discrete every-step reset, Section 4 `+ν⁻¹` sign `\eqref{eq:OCctrl_disc}` /
`\eqref{discreteMF_FBA}`): resetting `w n = v n` at every discrete step collapses
`mfmcStabilizingOpenLoopCtrl` to `mfmcStabilizingClosedLoopCtrl`. -/
theorem mfmcStabilizingOpenLoopCtrl_eq_closedLoop_of_everyStep_reset {d NT Ns : ℕ} (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ) {v w : Fin (NT + 1) → Fin Ns → Euc(d)}
    (hw : ∀ n : Fin (NT + 1), w n = v n) :
    mfmcStabilizingOpenLoopCtrl ν kd ko w = mfmcStabilizingClosedLoopCtrl ν kd ko v := by
  ext n i k; simp [mfmcStabilizingOpenLoopCtrl_apply, mfmcStabilizingClosedLoopCtrl_apply, hw n]

/-- Remark 4.1 (discrete every-step reset, Section 4 `+ν⁻¹` step): the nonlinear MFMC forward
step `\eqref{discreteMF_FFA}` with `mfmcStabilizingOpenLoopCtrl` reduces identically to
`\eqref{discreteMF_FBA}` with `mfmcStabilizingClosedLoopCtrl`. -/
theorem mfmcNonlinearStep_stabilizingOpenLoop_eq_closedLoop_of_everyStep_reset
    {d NT Ns M : ℕ} (P : Euc(d) → Euc(d) → ℝ) (dt ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (sub : Fin Ns → Fin M → Fin Ns) {v w : Fin (NT + 1) → Fin Ns → Euc(d)}
    (hw : ∀ n : Fin (NT + 1), w n = v n) (n : Fin (NT + 1)) :
    mfmcNonlinearStep P dt (v n) sub (mfmcStabilizingOpenLoopCtrl ν kd ko w n) =
      mfmcNonlinearStep P dt (v n) sub (mfmcStabilizingClosedLoopCtrl ν kd ko v n) := by
  rw [mfmcStabilizingOpenLoopCtrl_eq_closedLoop_of_everyStep_reset ν kd ko hw]

/-- Remark 4.1 (discrete every-step reset, `\eqref{eq:OCctrl_0_disc}`): resetting `v⁰` to `v n`
turns the `+ν⁻¹` Section 4 feedback `ν⁻¹ • (kd n • v n i + ko n • m̂₁(v n))` into
`mfmcStabilizingClosedLoopCtrl`. -/
theorem mfmcStabilizingInexactCtrl_reset_eq_closedLoop {d NT Ns : ℕ} (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ) (v : Fin (NT + 1) → Fin Ns → Euc(d))
    (n : Fin (NT + 1)) (i : Fin Ns) :
    ν⁻¹ • (kd n • v n i + ko n • mfmcSampleMean (v n)) =
      mfmcStabilizingClosedLoopCtrl ν kd ko v n i :=
  (mfmcStabilizingClosedLoopCtrl_apply ν kd ko v n i).symm

/-- Remark 4.1 (discrete every-step reinitialization, `\eqref{discreteMF_FFA_0}`): along a
constant reinitialized trajectory `fun _ ↦ v n`, `mfmcStabilizingInexactCtrl` coincides with
`mfmcStabilizingClosedLoopCtrl`. -/
theorem mfmcStabilizingInexactCtrl_reinit_eq_closedLoop {d NT Ns : ℕ} (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ) (v : Fin (NT + 1) → Fin Ns → Euc(d))
    (n : Fin (NT + 1)) (i : Fin Ns) :
    mfmcStabilizingInexactCtrl ν kd ko (fun _ ↦ v n) n i =
      mfmcStabilizingClosedLoopCtrl ν kd ko v n i := by
  simp [mfmcStabilizingInexactCtrl_apply, mfmcStabilizingClosedLoopCtrl_apply]

/-- Remark 4.1 (discrete every-step reinitialization forward step): reinitializing
`\eqref{discreteMF_FFA_0}` at each step `n` recovers the closed-loop forward step
`\eqref{discreteMF_FBA}`. -/
theorem mfmcNonlinearStep_stabilizingInexact_reinit_eq_closedLoop {d NT Ns M : ℕ}
    (P : Euc(d) → Euc(d) → ℝ) (dt ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → Euc(d)) (sub : Fin Ns → Fin M → Fin Ns)
    (n : Fin (NT + 1)) :
    mfmcNonlinearStep P dt (v n) sub
        (mfmcStabilizingInexactCtrl ν kd ko (fun _ ↦ v n) n) =
      mfmcNonlinearStep P dt (v n) sub (mfmcStabilizingClosedLoopCtrl ν kd ko v n) := by
  rw [show mfmcStabilizingInexactCtrl ν kd ko (fun _ ↦ v n) n =
      mfmcStabilizingClosedLoopCtrl ν kd ko v n from
    funext (mfmcStabilizingInexactCtrl_reinit_eq_closedLoop ν kd ko v n)]

/-- Every-step reset equivalence (printed Section 5 `-ν⁻¹` sign convention `\eqref{eq:OLctrl}` /
`\eqref{eq:CLctrl}`): `w = v` yields `mfmcClosedLoopCtrl`. -/
theorem mfmcOpenLoopCtrl_eq_closedLoop_of_everyStep_reset {d NT Ns : ℕ} (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ) {v w : Fin (NT + 1) → Fin Ns → Euc(d)}
    (hw : ∀ n : Fin (NT + 1), w n = v n) :
    mfmcOpenLoopCtrl ν kd ko w = mfmcClosedLoopCtrl ν kd ko v :=
  funext fun n ↦ mfmcOpenLoopCtrl_eq_mfmcClosedLoopCtrl_of_eq ν kd ko (hw n)

/-- Nonlinear MFMC step reduction (printed Section 5 `-ν⁻¹` sign convention): every-step resets
reduce `mfmcOpenLoopCtrl` to `mfmcClosedLoopCtrl`. -/
theorem mfmcNonlinearStep_openLoop_eq_closedLoop_of_everyStep_reset {d NT Ns M : ℕ}
    (P : Euc(d) → Euc(d) → ℝ) (dt ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (sub : Fin Ns → Fin M → Fin Ns) {v w : Fin (NT + 1) → Fin Ns → Euc(d)}
    (hw : ∀ n : Fin (NT + 1), w n = v n) (n : Fin (NT + 1)) :
    mfmcNonlinearStep P dt (v n) sub (mfmcOpenLoopCtrl ν kd ko w n) =
      mfmcNonlinearStep P dt (v n) sub (mfmcClosedLoopCtrl ν kd ko v n) := by
  rw [mfmcOpenLoopCtrl_eq_mfmcClosedLoopCtrl_of_eq ν kd ko (hw n)]

/-- Inexact step reset (printed Section 5 `-ν⁻¹` sign convention): feedback evaluated on `v n` is
`mfmcClosedLoopCtrl`. -/
theorem mfmcInexactCtrl_reset_eq_closedLoop {d NT Ns : ℕ} (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ) (v : Fin (NT + 1) → Fin Ns → Euc(d))
    (n : Fin (NT + 1)) (i : Fin Ns) :
    -ν⁻¹ • (kd n • v n i + ko n • mfmcSampleMean (v n)) = mfmcClosedLoopCtrl ν kd ko v n i :=
  (mfmcClosedLoopCtrl_apply ν kd ko v n i).symm

/-- Inexact reinitialization (printed Section 5 `-ν⁻¹` sign convention): freezing
`mfmcInexactCtrl` at `v n` yields `mfmcClosedLoopCtrl`. -/
theorem mfmcInexactCtrl_reinit_eq_closedLoop {d NT Ns : ℕ} (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ) (v : Fin (NT + 1) → Fin Ns → Euc(d))
    (n : Fin (NT + 1)) (i : Fin Ns) :
    mfmcInexactCtrl ν kd ko (fun _ ↦ v n) n i = mfmcClosedLoopCtrl ν kd ko v n i := by
  rw [mfmcInexactCtrl_apply, mfmcClosedLoopCtrl_apply]

/-- Along any compactly supported diagonal coupling `lam = g.map (fun v ↦ (v, v))`, the
correlation-variance factor equals `measureVariance g`. -/
theorem jointCorrelation_mul_sqrt_eq_measureVariance_of_map_diag {d : ℕ}
    {lam : Measure (Phase(d))} [IsProbabilityMeasure lam] {g : Measure (Euc(d))} {R : ℝ}
    (hsupp : IsSupportedInBall lam R) (hdiag : lam = g.map (fun v ↦ (v, v))) :
    jointCorrelation lam * sqrt (measureVariance lam.snd * measureVariance lam.fst) =
      measureVariance g := by
  rw [← jointCovariance_eq_jointCorrelation_mul_sqrt hsupp, hdiag, jointCovariance_map_diag]

/-- Remark 4.1 (continuous-time diagonal reset, open-loop): at any interior `t ∈ Set.Ioo t₀ T`
where `lam t = g.map (fun v ↦ (v, v))`, the variance derivative matches `\eqref{sigma_CL}`. -/
theorem hasDerivAt_measureVariance_fst_openLoop_of_map_diag {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) {g : Measure (Euc(d))}
    (hdiag : (lam t : Measure (Phase(d))) = g.map (fun v ↦ (v, v))) :
    HasDerivAt (fun r ↦ measureVariance (lam r : Measure (Phase(d))).fst)
      ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂g ∂g) - 2 * (kd t / ν) * measureVariance g) t := by
  obtain ⟨_, ⟨R, hsupp⟩, _, _⟩ := isMeanFieldOpenLoopSol_iff.mp h
  refine (hasDerivAt_measureVariance_fst_openLoop hPc hPsymm hPb h hkd hko ht).congr_deriv ?_
  rw [mul_assoc (2 * (kd t / ν)), jointCorrelation_mul_sqrt_eq_measureVariance_of_map_diag
    (hsupp t (Ioo_subset_Icc_self ht)) hdiag, hdiag, fst_map_diag]

/-- Remark 4.1 (continuous-time diagonal reset, inexact): at any interior `t ∈ Set.Ioo t₀ T`
where `lam t = g.map (fun v ↦ (v, v))`, the variance derivative matches `\eqref{sigma_CL}`. -/
theorem hasDerivAt_measureVariance_fst_inexact_of_map_diag {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) {g : Measure (Euc(d))}
    (hdiag : (lam t : Measure (Phase(d))) = g.map (fun v ↦ (v, v))) :
    HasDerivAt (fun r ↦ measureVariance (lam r : Measure (Phase(d))).fst)
      ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂g ∂g) - 2 * (kd t / ν) * measureVariance g) t := by
  obtain ⟨_, ⟨R, hsupp⟩, _, _⟩ := isMeanFieldInexactSol_iff.mp h
  refine (hasDerivAt_measureVariance_fst_inexact hPc hPsymm hPb h hkd hko ht).congr_deriv ?_
  rw [(h.snd_eq (Ioo_subset_Icc_self ht)).symm, mul_assoc (2 * (kd t / ν)),
    jointCorrelation_mul_sqrt_eq_measureVariance_of_map_diag (hsupp t (Ioo_subset_Icc_self ht))
      hdiag, hdiag, fst_map_diag]

end Remark41

end Papers.arxiv_2101_01970
