/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, "Optimal Polynomial
   Approximants in $L^p$", arXiv:2112.14002v3, https://arxiv.org/abs/2112.14002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14002.Defs
public import Papers.arxiv_2112_14002.L2Theory
public import Papers.arxiv_2112_14002.Orthogonality

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.RadialUniqueness
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Optimal Polynomial Approximants in $L^p$: Hardy Space Reduction to $H^2$

This module formalizes Theorem 4.5 (`\label{4.7}`) of Raymond Centner's paper
*Optimal Polynomial Approximants in $L^p$* (`arXiv:2112.14002v3`) under standard Lean axioms:

- `ae_ne_zero_boundaryLp_of_ne_zero` and `integrable_log_norm_boundaryLp_of_ne_zero`: for any
  nonzero $f \in H^p(\mathbb{D})$ ($1 \le p < \infty$), the boundary function $f^*$ is nonzero
  almost everywhere on $\mathbb{T}$ and $\log |f^*| \in L^1(\mathbb{T})$.
- **Theorem 4.5 (`opa_eq_opaTwo_hardy_outer`)**: for $2 \le p < \infty$,
  $f \in H^p(\mathbb{D}) \setminus \{0\}$, and $n \in \mathbb{N}$, if
  $g = \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2} \not\equiv 0$, then there exists a zero-free outer
  function $h \in H^2(\mathbb{D})$ such that $f h \in H^2(\mathbb{D}) \setminus \{0\}$ and
  $q_{n,p}[f, 1] = q_{n,2}[f h, h]$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial

namespace Papers.arxiv_2112_14002

/-! ### Section 1: Circle Measure, Subsequences, and Elementary Inequalities -/

private lemma isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change IsProbabilityMeasure PolydiscHardyCore.unitCircleMeasure
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  infer_instance

private lemma circleMeasure_eq_volume :
    circleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change PolydiscHardyCore.unitCircleMeasure = _
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

private lemma circleZ_eq_toCircle (θ : AddCircle (1 : ℝ)) :
    circleZ θ = (AddCircle.toCircle θ : ℂ) := by
  change PolydiscHardyCore.circleChar θ = _
  rw [PolydiscHardyCore.circleChar_def]
  simp [fourier_apply]

private lemma circleZ_injective_aux : Function.Injective circleZ := by
  intro θ₁ θ₂
  refine QuotientAddGroup.induction_on θ₁ fun x ↦ ?_
  refine QuotientAddGroup.induction_on θ₂ fun y hxy ↦ ?_
  change PolydiscHardyCore.circleChar (x : AddCircle (1 : ℝ)) =
    PolydiscHardyCore.circleChar (y : AddCircle (1 : ℝ)) at hxy
  rw [PolydiscHardyCore.circleChar_coe_real, PolydiscHardyCore.circleChar_coe_real,
    Complex.exp_eq_exp_iff_exists_int] at hxy
  obtain ⟨k, hk⟩ := hxy
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hxy' : (x : ℂ) = (y : ℂ) + (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) +
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((y : ℂ) + (k : ℂ)) := by ring
  have hxyR : x = y + (k : ℝ) := by
    apply Complex.ofReal_injective
    simpa using hxy'
  rw [QuotientAddGroup.eq]
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  linarith

private lemma mul_circleZ_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleZ θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

private lemma exists_subseq_ae_tendsto_boundaryLp {p : ℝ} [Fact (1 ≤ p)]
    (f : Complex.DiskHardySpace p) {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1)
    (hr_tend : Tendsto r atTop (𝓝[<] (1 : ℝ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ θ ∂circleMeasure,
        Tendsto (fun k ↦ f ((r (φ k) : ℂ) * circleZ θ)) atTop
          (𝓝 ((Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hlim_lp : Tendsto (fun k ↦
      Complex.DiskHardySpace.radialSliceLp p (r k) (hr k).1 (hr k).2 f)
      atTop (𝓝 (Complex.DiskHardySpace.boundaryLp p f)) := by
    have h := (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp p f).comp hr_tend
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, dite_eq_left (hr k)]
  have hlim_eLp : Tendsto (fun k ↦
      eLpNorm ((fun θ ↦ f ((r k : ℂ) * circleZ θ)) -
        (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ))
        (ENNReal.ofReal p) circleMeasure) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦
        ‖Complex.DiskHardySpace.radialSliceLp p (r k) (hr k).1 (hr k).2 f -
          Complex.DiskHardySpace.boundaryLp p f‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim_lp
    have hofReal : Tendsto (fun k ↦
        ENNReal.ofReal ‖Complex.DiskHardySpace.radialSliceLp p (r k) (hr k).1 (hr k).2 f -
          Complex.DiskHardySpace.boundaryLp p f‖) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    refine hofReal.congr fun k ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (Complex.DiskHardySpace.radialSliceLp p (r k) (hr k).1 (hr k).2 f)
        (Complex.DiskHardySpace.boundaryLp p f),
      Complex.DiskHardySpace.radialSliceLp_ae_eq (r k) (hr k).1 (hr k).2 f] with θ h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
  have htm : TendstoInMeasure circleMeasure (fun k θ ↦ f ((r k : ℂ) * circleZ θ)) atTop
      (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp_ne hlim_eLp
  exact htm.exists_seq_tendsto_ae

private lemma posLog_norm_le_norm_rpow {p : ℝ} (hp1 : 1 ≤ p) (z : ℂ) :
    log⁺ ‖z‖ ≤ ‖z‖ ^ p := by
  by_cases h1 : ‖z‖ ≤ 1
  · rw [(Real.posLog_eq_zero_iff ‖z‖).mpr (by rw [abs_of_nonneg (norm_nonneg z)]; exact h1)]
    exact Real.rpow_nonneg (norm_nonneg z) p
  · push Not at h1
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg z)]; exact h1.le)]
    have hlog : Real.log ‖z‖ ≤ ‖z‖ := (Real.log_le_sub_one_of_pos (zero_lt_one.trans h1)).trans
      (by linarith)
    have hpow : ‖z‖ ≤ ‖z‖ ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1.le hp1
    exact hlog.trans hpow

private lemma circleAverage_posLog_norm_le {p : ℝ} [Fact (1 ≤ p)]
    (f : Complex.DiskHardySpace p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ log⁺ ‖f z‖) 0 r ≤ ‖f‖ ^ p := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have havg : Real.circleAverage (fun z ↦ log⁺ ‖f z‖) 0 r =
      ∫ θ, log⁺ ‖f ((r : ℂ) * circleZ θ)‖ ∂circleMeasure := by
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
      (fun z ↦ log⁺ ‖f z‖) 0 r
    rw [← h]
    change _ = ∫ θ, log⁺ ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖
      ∂PolydiscHardyCore.unitCircleMeasure
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [add_zero, ← circleZ_eq_toCircle]
  rw [havg]
  have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ f ((r : ℂ) * circleZ θ)) :=
    f.continuousOn.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      fun θ ↦ mul_circleZ_mem_ball hr0 hr1 θ
  have hint1 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ log⁺ ‖f ((r : ℂ) * circleZ θ)‖)
      circleMeasure :=
    (Real.continuous_posLog.comp hcont.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖f ((r : ℂ) * circleZ θ)‖ ^ p)
      circleMeasure :=
    (hcont.norm.rpow_const fun _ ↦ Or.inr (le_trans zero_le_one Fact.out))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hint1 hint2 fun θ ↦ posLog_norm_le_norm_rpow Fact.out _).trans ?_
  exact f.radialMean_le_norm_rpow ⟨hr0, hr1⟩

private lemma integrable_norm_rpow_lp {p : ℝ} (hp : 0 < p) (u : LpCircle (ENNReal.ofReal p)) :
    Integrable (fun θ ↦ ‖u θ‖ ^ p) circleMeasure :=
  (Lp.memLp u).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    |>.congr (Eventually.of_forall fun θ ↦ by simp [ENNReal.toReal_ofReal hp.le])

private noncomputable def radSeq (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) / ((k : ℝ) + 1)

private lemma radSeq_mem_Ico (k : ℕ) : radSeq k ∈ Ico (1 / 2 : ℝ) 1 :=
  ⟨by
    have hle : (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ 1 / 2 :=
      div_le_self (by norm_num) (by linarith)
    dsimp only [radSeq]; linarith,
   sub_lt_self 1 (by positivity)⟩

private lemma radSeq_tendsto_nhdsWithin : Tendsto radSeq atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun k ↦ (radSeq_mem_Ico k).2)
  have h : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop
      (𝓝 ((1 : ℝ) - (1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ))
  rw [mul_zero, sub_zero] at h
  refine h.congr fun k ↦ ?_
  dsimp only [radSeq]
  ring

/-! ### Section 2: Boundary Non-Vanishing and Log-Integrability for $H^p(\mathbb{D})$ -/

/-- Any nonzero $f \in H^p(\mathbb{D})$ ($1 \le p < \infty$) has a.e. nonzero boundary values on
$\mathbb{T}$. -/
theorem ae_ne_zero_boundaryLp_of_ne_zero {p : ℝ} [Fact (1 ≤ p)]
    {f : Complex.DiskHardySpace p} (hf : f ≠ 0) :
    ∀ᵐ θ ∂circleMeasure,
      (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ ≠ 0 := by
  by_contra hnot
  rw [ae_iff] at hnot
  push Not at hnot
  obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae_tendsto_boundaryLp f
    (fun k ↦ ⟨by linarith [(radSeq_mem_Ico k).1], (radSeq_mem_Ico k).2⟩) radSeq_tendsto_nhdsWithin
  let ρ : ℕ → ℝ := fun k ↦ radSeq (φ k)
  let Z : Set (AddCircle (1 : ℝ)) :=
    {θ | (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ = 0}
  let Lset : Set (AddCircle (1 : ℝ)) :=
    {θ | Tendsto (fun k ↦ f ((ρ k : ℂ) * circleZ θ)) atTop
      (𝓝 ((Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ))}
  have hZ_ne : circleMeasure Z ≠ 0 := hnot
  have hZ_meas : MeasurableSet Z :=
    (Lp.stronglyMeasurable (Complex.DiskHardySpace.boundaryLp p f)).measurable
      (measurableSet_singleton 0)
  have hLc : circleMeasure Lsetᶜ = 0 := ae_iff.mp hae
  let N : Set (AddCircle (1 : ℝ)) := toMeasurable circleMeasure Lsetᶜ
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable circleMeasure Lsetᶜ
  have hN_zero : circleMeasure N = 0 := by
    rw [measure_toMeasurable]
    exact hLc
  have hZN_meas : MeasurableSet (Z \ N) := hZ_meas.diff hN_meas
  have hZN_ne : circleMeasure (Z \ N) ≠ 0 := by
    intro h0
    exact hZ_ne (measure_mono_null (fun θ hθ ↦ by
      by_cases hNθ : θ ∈ N
      · exact Or.inr hNθ
      · exact Or.inl ⟨hθ, hNθ⟩) (measure_union_null h0 hN_zero))
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc (0 : ℝ) (0 + 1))) circleMeasure := by
    rw [circleMeasure_eq_volume]
    exact AddCircle.measurePreserving_mk 1 0
  let S : Set ℝ := ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' (Z \ N) ∩ Ioc (0 : ℝ) 1
  have hS_ne : volume S ≠ 0 := by
    intro hS0
    apply hZN_ne
    rw [← hmp.map_eq, Measure.map_apply AddCircle.measurable_mk' hZN_meas,
      Measure.restrict_apply' measurableSet_Ioc, zero_add]
    exact hS0
  let E : Set ℝ := (fun x : ℝ ↦ x / (2 * Real.pi)) ⁻¹' S
  have hE_ne : volume E ≠ 0 := by
    intro hE0
    have hpre : E = (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * x) ⁻¹' S := by
      ext x; simp [E, div_eq_inv_mul]
    rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero Real.two_pi_pos.ne')] at hE0
    have hc : ENNReal.ofReal |(2 * Real.pi)⁻¹⁻¹| ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by
        rw [inv_inv, abs_of_pos Real.two_pi_pos]; exact Real.two_pi_pos)).ne'
    exact hS_ne ((mul_eq_zero.mp hE0).resolve_left hc)
  have hlimE : ∀ x ∈ E, Tendsto (fun k ↦ f (circleMap 0 (ρ k) x)) atTop (𝓝 0) := by
    intro x hx
    have hxS : x / (2 * Real.pi) ∈ S := hx
    have hxZ : (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ)
        ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = 0 := hxS.1.1
    have hxNotN : ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) ∉ N := hxS.1.2
    have hxL : Tendsto (fun k ↦ f ((ρ k : ℂ) *
        circleZ ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))) atTop
        (𝓝 ((Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ)
          ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))) := by
      by_contra hnotL
      exact hxNotN (subset_toMeasurable circleMeasure Lsetᶜ hnotL)
    rw [hxZ] at hxL
    refine hxL.congr fun k ↦ ?_
    congr 1
    rw [circleMap, zero_add]
    change (ρ k : ℂ) * PolydiscHardyCore.circleChar
      ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [PolydiscHardyCore.circleChar_coe_real, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    congr 1
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero]
    field_simp [h2pi]
  have hzero : EqOn f 0 (ball (0 : ℂ) 1) :=
    TauCeti.eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le f.differentiableOn
      (by norm_num : (0 : ℝ) < 1 / 2) (fun k ↦ radSeq_mem_Ico (φ k))
      (fun k ↦ circleAverage_posLog_norm_le f
        (by linarith [(radSeq_mem_Ico (φ k)).1]) (radSeq_mem_Ico (φ k)).2)
      hE_ne hlimE
  exact hf (Complex.DiskHardySpace.ext fun z hz ↦ hzero hz)

private lemma exists_forall_le_circleAverage_log_norm {f : ℂ → ℂ}
    (han : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ L : ℝ, ∀ r ∈ Ico r₀ 1, L ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 r := by
  by_cases hr₀1 : r₀ < 1
  · have hsub0 : closedBall (0 : ℂ) |r₀| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr₀]
      exact closedBall_subset_ball hr₀1
    have hmer0 : MeromorphicOn f (closedBall (0 : ℂ) |r₀|) := (han.mono hsub0).meromorphicOn
    refine ⟨(MeromorphicOn.divisor f (closedBall (0 : ℂ) |r₀|) 0 : ℝ) * Real.log r₀ +
      Real.log ‖meromorphicTrailingCoeffAt f 0‖, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := hr₀.trans_le hr.1
    have hsub : closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr_pos]
      exact closedBall_subset_ball hr.2
    have hmer : MeromorphicOn f (closedBall (0 : ℂ) |r|) := (han.mono hsub).meromorphicOn
    rw [hmer.circleAverage_log_norm hr_pos.ne']
    have h0_mem0 : (0 : ℂ) ∈ closedBall (0 : ℂ) |r₀| := mem_closedBall_self (abs_nonneg _)
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) |r| := mem_closedBall_self (abs_nonneg _)
    have hdiv0_eq : MeromorphicOn.divisor f (closedBall (0 : ℂ) |r|) 0 =
        MeromorphicOn.divisor f (closedBall (0 : ℂ) |r₀|) 0 := by
      rw [MeromorphicOn.divisor_apply hmer h0_mem, MeromorphicOn.divisor_apply hmer0 h0_mem0]
    have hdiv_nonneg : ∀ u : ℂ,
        (0 : ℝ) ≤ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |r|) u : ℝ) := by
      intro u
      by_cases hu : u ∈ closedBall (0 : ℂ) |r|
      · rw [MeromorphicOn.divisor_apply hmer hu, (han u (hsub hu)).meromorphicOrderAt_eq]
        cases analyticOrderAt f u <;> simp
      · simp [hu]
    have hdiv0_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |r₀|) 0 : ℝ) := by
      rw [← hdiv0_eq]
      exact hdiv_nonneg 0
    refine add_le_add ?_ le_rfl
    refine le_add_of_nonneg_of_le (finsum_nonneg fun u ↦ ?_) ?_
    · by_cases hu : u ∈ closedBall (0 : ℂ) |r|
      · by_cases hu0 : u = 0
        · simp [hu0]
        · refine mul_nonneg (hdiv_nonneg u) (Real.log_nonneg ?_)
          have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          have hunorm_le : ‖u‖ ≤ r := by
            simpa [mem_closedBall_zero_iff, abs_of_pos hr_pos] using hu
          simp only [zero_sub, norm_neg, ← div_eq_mul_inv]
          exact (one_le_div hunorm_pos).mpr hunorm_le
      · simp [hu]
    · rw [hdiv0_eq]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hr₀ hr.1) hdiv0_nn
  · exact ⟨0, fun r hr ↦ absurd (hr.1.trans_lt hr.2) hr₀1⟩

/-- For any nonzero $f \in H^p(\mathbb{D})$ ($1 \le p < \infty$),
$\theta \mapsto \log |f^*(e^{2\pi i \theta})|$ is integrable on $\mathbb{T}$. -/
theorem integrable_log_norm_boundaryLp_of_ne_zero {p : ℝ} [Fact (1 ≤ p)]
    {f : Complex.DiskHardySpace p} (hf : f ≠ 0) :
    Integrable (fun θ : AddCircle (1 : ℝ) ↦
      Real.log ‖(Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖)
      circleMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have han : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := f.differentiableOn.analyticOnNhd isOpen_ball
  obtain ⟨L, hL⟩ := exists_forall_le_circleAverage_log_norm han (by norm_num : (0 : ℝ) < 1 / 2)
  have hr₀_mem : ∀ k, radSeq k ∈ Ico (1 / 2 : ℝ) 1 := radSeq_mem_Ico
  obtain ⟨φ, _, hae_lim⟩ := exists_subseq_ae_tendsto_boundaryLp f
    (fun k ↦ ⟨by linarith [(hr₀_mem k).1], (hr₀_mem k).2⟩) radSeq_tendsto_nhdsWithin
  let ρ : ℕ → ℝ := fun k ↦ radSeq (φ k)
  let g_n : ℕ → AddCircle (1 : ℝ) → ℝ := fun k θ ↦ log⁺ (‖f ((ρ k : ℂ) * circleZ θ)‖⁻¹)
  have hgn_int : ∀ k, Integrable (g_n k) circleMeasure := fun k ↦ by
    have hr0 : 0 < ρ k := by linarith [(hr₀_mem (φ k)).1]
    have hci : CircleIntegrable (fun z ↦ log⁺ (‖f z‖⁻¹)) 0 (ρ k) :=
      (han.mono (by rw [abs_of_pos hr0]; exact sphere_subset_ball (hr₀_mem (φ k)).2)).meromorphicOn
        |>.circleIntegrable_posLog_inv_norm
    have hint1 : IntervalIntegrable
        (fun x : ℝ ↦ log⁺ (‖f (circleMap 0 (ρ k) (2 * Real.pi * x))‖⁻¹)) volume 0 1 := by
      simpa [div_self Real.two_pi_pos.ne'] using hci.comp_mul_left (c := 2 * Real.pi)
    have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦ f ((ρ k : ℂ) * circleZ θ) :=
      f.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        fun θ ↦ mul_circleZ_mem_ball hr0.le (hr₀_mem (φ k)).2 θ
    rw [circleMeasure_eq_volume, ← (AddCircle.measurePreserving_mk 1 0).map_eq]
    refine (integrable_map_measure
      (Real.continuous_posLog.measurable.comp hcont.norm.measurable.inv).aestronglyMeasurable
      AddCircle.measurable_mk'.aemeasurable).mpr ?_
    have hint_ioc : Integrable
        (fun x : ℝ ↦ log⁺ (‖f (circleMap 0 (ρ k) (2 * Real.pi * x))‖⁻¹))
        (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
      rw [zero_add]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
    refine hint_ioc.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def, g_n]
    congr 3
    rw [circleZ_eq_toCircle]
    simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hlint_le : ∀ k, ∫⁻ θ, ENNReal.ofReal (g_n k θ) ∂circleMeasure ≤
      ENNReal.ofReal (‖f‖ ^ p - L) := fun k ↦ by
    have hr0 : 0 < ρ k := by linarith [(hr₀_mem (φ k)).1]
    rw [← ofReal_integral_eq_lintegral_ofReal (hgn_int k)
      (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
      (fun z ↦ log⁺ (‖f z‖⁻¹)) 0 (ρ k)
    have havg_eq : ∫ θ, g_n k θ ∂circleMeasure =
        Real.circleAverage (fun z ↦ log⁺ (‖f z‖⁻¹)) 0 (ρ k) := by
      rw [← htr]
      change ∫ θ, log⁺ (‖f ((ρ k : ℂ) * PolydiscHardyCore.circleChar θ)‖⁻¹)
        ∂PolydiscHardyCore.unitCircleMeasure = _
      rw [PolydiscHardyCore.unitCircleMeasure_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [add_zero, ← circleZ_eq_toCircle]
    rw [havg_eq,
      (han.mono (by rw [abs_of_pos hr0]; exact sphere_subset_ball (hr₀_mem (φ k)).2)).meromorphicOn
        |>.circleAverage_posLog_inv_norm]
    linarith [circleAverage_posLog_norm_le f hr0.le (hr₀_mem (φ k)).2, hL (ρ k) (hr₀_mem (φ k))]
  let fb : AddCircle (1 : ℝ) → ℂ := Complex.DiskHardySpace.boundaryLp p f
  have hfb_ne : ∀ᵐ θ ∂circleMeasure, fb θ ≠ 0 := ae_ne_zero_boundaryLp_of_ne_zero hf
  have hlim_ae : ∀ᵐ θ ∂circleMeasure,
      ENNReal.ofReal (log⁺ (‖fb θ‖⁻¹)) =
        liminf (fun k ↦ ENNReal.ofReal (g_n k θ)) atTop := by
    filter_upwards [hae_lim, hfb_ne] with θ hlim hne
    have hnorm_lim : Tendsto (fun k ↦ ‖f ((ρ k : ℂ) * circleZ θ)‖⁻¹) atTop (𝓝 (‖fb θ‖⁻¹)) :=
      (tendsto_norm.comp hlim).inv₀ (norm_ne_zero_iff.mpr hne)
    have hpos_lim : Tendsto (fun k ↦ log⁺ (‖f ((ρ k : ℂ) * circleZ θ)‖⁻¹)) atTop
        (𝓝 (log⁺ (‖fb θ‖⁻¹))) :=
      Real.continuous_posLog.continuousAt.tendsto.comp hnorm_lim
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpos_lim).liminf_eq.symm
  have hinv_lint : ∫⁻ θ, ENNReal.ofReal (log⁺ (‖fb θ‖⁻¹)) ∂circleMeasure < ⊤ :=
    (lintegral_congr_ae hlim_ae).trans_le
      (lintegral_liminf_le' fun k ↦
        ENNReal.measurable_ofReal.comp_aemeasurable (hgn_int k).aemeasurable) |>.trans_lt <|
      (liminf_le_of_le (by isBoundedDefault) fun _ hb ↦ by
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans (hlint_le k)).trans_lt ENNReal.ofReal_lt_top
  have hinv_int : Integrable (fun θ ↦ log⁺ (‖fb θ‖⁻¹)) circleMeasure :=
    ⟨(Real.continuous_posLog.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable _).norm.aemeasurable.inv).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)).mpr hinv_lint⟩
  have hpos_int : Integrable (fun θ ↦ log⁺ ‖fb θ‖) circleMeasure :=
    (integrable_norm_rpow_lp hp0 (Complex.DiskHardySpace.boundaryLp p f)).mono'
      (Real.continuous_posLog.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable _).norm.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg Real.posLog_nonneg]
        exact posLog_norm_le_norm_rpow Fact.out _)
  refine (hpos_int.sub hinv_int).congr (Eventually.of_forall fun θ ↦ ?_)
  change log⁺ ‖fb θ‖ - log⁺ (‖fb θ‖⁻¹) = Real.log ‖fb θ‖
  exact Real.posLog_sub_posLog_inv

/-! ### Section 3: Herglotz Outer Function and $L^1$ Poisson Approximation -/

private noncomputable def herglotz (u : AddCircle (1 : ℝ) → ℝ) (z : ℂ) : ℂ :=
  ∫ s, ((circleZ s + z) / (circleZ s - z)) * (u s : ℂ) ∂circleMeasure

private noncomputable def poissonConv (r : ℝ) (u : AddCircle (1 : ℝ) → ℝ)
    (θ : AddCircle (1 : ℝ)) : ℝ :=
  ∫ s, PolydiscHardyCore.poissonKernel r (θ - s) * u s ∂circleMeasure

private lemma circleZ_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (s : AddCircle (1 : ℝ)) :
    circleZ s - z ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [← h, PolydiscHardyCore.norm_circleChar] at h1
  exact lt_irrefl 1 h1

private lemma integrable_herglotz_integrand {u : AddCircle (1 : ℝ) → ℝ}
    (hu : Integrable u circleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun s : AddCircle (1 : ℝ) ↦ ((circleZ s + z) / (circleZ s - z)) * (u s : ℂ))
      circleMeasure := by
  have hcont : Continuous fun s : AddCircle (1 : ℝ) ↦ (circleZ s + z) / (circleZ s - z) :=
    (PolydiscHardyCore.continuous_circleChar.add continuous_const).div
      (PolydiscHardyCore.continuous_circleChar.sub continuous_const) (circleZ_sub_ne_zero hz)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact (hu.norm.const_mul M).mono'
    (hcont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable))
    (Eventually.of_forall fun s ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM s (mem_univ s)) (norm_nonneg _))

private lemma differentiableOn_herglotz {u : AddCircle (1 : ℝ) → ℝ}
    (hu : Integrable u circleMeasure) :
    DifferentiableOn ℂ (herglotz u) (ball (0 : ℂ) 1) := by
  intro w₀ hw₀
  set ε : ℝ := (1 - ‖w₀‖) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith [mem_ball_zero_iff.mp hw₀]
  have hball : ball w₀ ε ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w w₀, mem_ball_iff_norm.mp hw, hε_def]
  let F : ℂ → AddCircle (1 : ℝ) → ℂ := fun w s ↦
    ((circleZ s + w) / (circleZ s - w)) * (u s : ℂ)
  let F' : ℂ → AddCircle (1 : ℝ) → ℂ := fun w s ↦
    (2 * circleZ s / (circleZ s - w) ^ 2) * (u s : ℂ)
  have hF' : AEStronglyMeasurable (F' w₀) circleMeasure :=
    (((continuous_const.mul PolydiscHardyCore.continuous_circleChar).div
      ((PolydiscHardyCore.continuous_circleChar.sub continuous_const).pow 2)
      fun s ↦ pow_ne_zero 2 (circleZ_sub_ne_zero hw₀ s)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun s ↦ (2 / ε ^ 2) * ‖u s‖) (ball_mem_nhds w₀ hε)
    (by
      filter_upwards [ball_mem_nhds w₀ hε] with w hw
      exact (integrable_herglotz_integrand hu (hball hw)).aestronglyMeasurable)
    (integrable_herglotz_integrand hu hw₀) hF'
    (Eventually.of_forall fun s w hw ↦ by
      dsimp only [F']
      rw [norm_mul, norm_div, norm_mul, norm_pow, PolydiscHardyCore.norm_circleChar,
        Complex.norm_ofNat, mul_one, Complex.norm_real]
      gcongr
      have h1 := mem_ball_iff_norm.mp hw
      have h2 := norm_sub_norm_le (circleZ s) w
      have h3 := norm_le_norm_add_norm_sub' w w₀
      rw [PolydiscHardyCore.norm_circleChar] at h2
      linarith [hε_def])
    (hu.norm.const_mul (2 / ε ^ 2))
    (Eventually.of_forall fun s w hw ↦
      ((((hasDerivAt_id' w).const_add (circleZ s)).div
        ((hasDerivAt_id' w).const_sub (circleZ s))
        (circleZ_sub_ne_zero (hball hw) s)).mul_const (u s : ℂ)).congr_deriv (by ring))
    ).2.differentiableAt.differentiableWithinAt

private lemma re_herglotz_kernel_eq_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ s : AddCircle (1 : ℝ)) :
    ((circleZ s + (r : ℂ) * circleZ θ) / (circleZ s - (r : ℂ) * circleZ θ)).re =
      PolydiscHardyCore.poissonKernel r (θ - s) := by
  set ζ : ℂ := circleZ s
  set a : ℂ := (r : ℂ) * circleZ (θ - s)
  have hζ_ne : ζ ≠ 0 := PolydiscHardyCore.circleChar_ne_zero s
  have hζa : ζ * a = (r : ℂ) * circleZ θ := by
    dsimp only [ζ, a]
    rw [show circleZ s * ((r : ℂ) * circleZ (θ - s)) =
      (r : ℂ) * (circleZ s * circleZ (θ - s)) by ring]
    rw [← PolydiscHardyCore.circleChar_add, add_sub_cancel]
  have hdiv : (ζ + (r : ℂ) * circleZ θ) / (ζ - (r : ℂ) * circleZ θ) = (1 + a) / (1 - a) := by
    rw [← hζa, show ζ + ζ * a = ζ * (1 + a) by ring, show ζ - ζ * a = ζ * (1 - a) by ring,
      mul_div_mul_left _ _ hζ_ne]
  rw [hdiv, PolydiscHardyCore.poissonKernel_def]
  have ha_norm : ‖a‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, PolydiscHardyCore.norm_circleChar,
      mul_one]
  have hden_ne : (1 : ℂ) - a ≠ 0 := by
    intro h0
    have ha1 : a = 1 := (sub_eq_zero.mp h0).symm
    rw [ha1, norm_one] at ha_norm
    linarith
  have hrewrite : (1 + a) / (1 - a) =
      ((1 + a) * star (1 - a)) / ((‖(1 : ℂ) - a‖ ^ 2 : ℝ) : ℂ) := by
    have hns : ((‖(1 : ℂ) - a‖ ^ 2 : ℝ) : ℂ) = (1 - a) * star (1 - a) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hns, mul_div_mul_right _ _ (star_ne_zero.mpr hden_ne)]
  rw [hrewrite, Complex.div_ofReal_re]
  congr 1
  simp only [star_sub, star_one, Complex.star_def, mul_sub, add_mul, one_mul, mul_one,
    Complex.sub_re, Complex.add_re, Complex.one_re, Complex.conj_re]
  have hprod : (a * (starRingEnd ℂ) a).re = r ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, ha_norm]
  linarith

private lemma re_herglotz_mul_circleZ {u : AddCircle (1 : ℝ) → ℝ}
    (hu : Integrable u circleMeasure) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) :
    (herglotz u ((r : ℂ) * circleZ θ)).re = poissonConv r u θ := by
  dsimp only [herglotz, poissonConv]
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm
      (integrable_herglotz_integrand hu (mul_circleZ_mem_ball hr0 hr1 θ))]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  change (((circleZ s + (r : ℂ) * circleZ θ) /
    (circleZ s - (r : ℂ) * circleZ θ)) * (u s : ℂ)).re = _
  rw [mul_comm, Complex.re_ofReal_mul, mul_comm, re_herglotz_kernel_eq_poissonKernel hr0 hr1 θ s]

private lemma integrable_poissonKernel_mul {u : AddCircle (1 : ℝ) → ℝ}
    (hu : Integrable u circleMeasure) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) :
    Integrable (fun s ↦ PolydiscHardyCore.poissonKernel r (θ - s) * u s) circleMeasure := by
  have hcont : Continuous fun s : AddCircle (1 : ℝ) ↦ PolydiscHardyCore.poissonKernel r (θ - s) :=
    (PolydiscHardyCore.continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)
  refine (hu.norm.const_mul ((1 + r) / (1 - r))).mono'
    (hcont.aestronglyMeasurable.mul hu.aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 _)]
  exact mul_le_mul_of_nonneg_right (PolydiscHardyCore.poissonKernel_le hr0 hr1 _) (norm_nonneg _)

private lemma exp_poissonConv_le {u : AddCircle (1 : ℝ) → ℝ}
    (hu : Integrable u circleMeasure)
    (hexp : Integrable (fun s ↦ Real.exp (u s)) circleMeasure)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    Real.exp (poissonConv r u θ) ≤ poissonConv r (fun s ↦ Real.exp (u s)) θ := by
  let K : AddCircle (1 : ℝ) → ℝ := fun s ↦ PolydiscHardyCore.poissonKernel r (θ - s)
  have hK_nn : ∀ s, 0 ≤ K s := fun s ↦ PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 (θ - s)
  have hK_cont : Continuous K :=
    (PolydiscHardyCore.continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)
  let fK : AddCircle (1 : ℝ) → ℝ≥0∞ := ENNReal.ofReal ∘ K
  have hfK_meas : Measurable fK := ENNReal.measurable_ofReal.comp hK_cont.measurable
  let μ : Measure (AddCircle (1 : ℝ)) := circleMeasure.withDensity fK
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ, fK, Function.comp_def]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall hK_nn),
      PolydiscHardyCore.integral_poissonKernel_sub hr0 hr1 θ, ENNReal.ofReal_one]
  have htoReal : ∀ s, (fK s).toReal = K s := fun s ↦
    ENNReal.toReal_ofReal (hK_nn s)
  have hlt_top : ∀ᵐ s ∂circleMeasure, fK s < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hu_μ : Integrable u μ := by
    dsimp only [μ]
    rw [integrable_withDensity_iff_integrable_smul' hfK_meas hlt_top]
    simpa only [smul_eq_mul, htoReal] using integrable_poissonKernel_mul hu hr0 hr1 θ
  have hexp_μ : Integrable (Real.exp ∘ u) μ := by
    dsimp only [μ]
    rw [integrable_withDensity_iff_integrable_smul' hfK_meas hlt_top]
    simpa only [Function.comp_def, smul_eq_mul, htoReal] using
      integrable_poissonKernel_mul hexp hr0 hr1 θ
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) hu_μ hexp_μ
  have hint_u : ∫ s, u s ∂μ = poissonConv r u θ := by
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul hfK_meas hlt_top]
    simp only [smul_eq_mul, htoReal, poissonConv, K]
  have hint_exp : ∫ s, Real.exp (u s) ∂μ = poissonConv r (fun s ↦ Real.exp (u s)) θ := by
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul hfK_meas hlt_top]
    simp only [smul_eq_mul, htoReal, poissonConv, K]
  rwa [hint_u, hint_exp] at hjensen

private lemma integrable_poissonKernel_prod {v : AddCircle (1 : ℝ) → ℝ}
    (hv : Integrable v circleMeasure) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      PolydiscHardyCore.poissonKernel r (p.1 - p.2) * v p.2)
      (circleMeasure.prod circleMeasure) := by
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have hK_cont : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      PolydiscHardyCore.poissonKernel r (p.1 - p.2)) :=
    (PolydiscHardyCore.continuous_poissonKernel hr0 hr1).comp (continuous_fst.sub continuous_snd)
  have hdom : Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      ((1 + r) / (1 - r)) * ‖v p.2‖) (circleMeasure.prod circleMeasure) :=
    (integrable_const ((1 + r) / (1 - r))).mul_prod hv.norm
  exact hdom.mono' (hK_cont.aestronglyMeasurable.mul hv.aestronglyMeasurable.comp_snd)
    (Eventually.of_forall fun p ↦ by
      rw [norm_mul, Real.norm_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 _)]
      exact mul_le_mul_of_nonneg_right (PolydiscHardyCore.poissonKernel_le hr0 hr1 _)
        (norm_nonneg _))

private lemma integral_poissonConv {v : AddCircle (1 : ℝ) → ℝ} (hv : Integrable v circleMeasure)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ, poissonConv r v θ ∂circleMeasure = ∫ s, v s ∂circleMeasure := by
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  dsimp only [poissonConv]
  rw [integral_integral_swap (integrable_poissonKernel_prod hv hr0 hr1)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [integral_mul_const]
  have hsym : ∫ θ, PolydiscHardyCore.poissonKernel r (θ - s) ∂circleMeasure = 1 := by
    have heq : (fun θ : AddCircle (1 : ℝ) ↦ PolydiscHardyCore.poissonKernel r (θ - s)) =
        fun θ ↦ PolydiscHardyCore.poissonKernel r (s - θ) := by
      funext θ
      rw [← PolydiscHardyCore.poissonKernel_neg, neg_sub]
    rw [heq]
    exact PolydiscHardyCore.integral_poissonKernel_sub hr0 hr1 s
  rw [hsym, one_mul]

private lemma integral_exp_poissonConv_le {u : AddCircle (1 : ℝ) → ℝ}
    (hu : Integrable u circleMeasure)
    (hexp : Integrable (fun s ↦ Real.exp (u s)) circleMeasure)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ, Real.exp (poissonConv r u θ) ∂circleMeasure ≤ ∫ s, Real.exp (u s) ∂circleMeasure := by
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have h_int_rhs : Integrable (poissonConv r (fun s ↦ Real.exp (u s))) circleMeasure :=
    (integrable_poissonKernel_prod hexp hr0 hr1).integral_prod_left
  have hmeas_lhs : AEStronglyMeasurable (fun θ ↦ Real.exp (poissonConv r u θ)) circleMeasure :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (integrable_poissonKernel_prod hu hr0 hr1).integral_prod_left.aestronglyMeasurable
  have h_int_lhs : Integrable (fun θ ↦ Real.exp (poissonConv r u θ)) circleMeasure :=
    h_int_rhs.mono' hmeas_lhs (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact exp_poissonConv_le hu hexp hr0 hr1 θ)
  exact (integral_mono h_int_lhs h_int_rhs (exp_poissonConv_le hu hexp hr0 hr1)).trans_eq
    (integral_poissonConv hexp hr0 hr1)

private lemma integral_abs_poissonConv_le {v : AddCircle (1 : ℝ) → ℝ}
    (hv : Integrable v circleMeasure) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ, |poissonConv r v θ| ∂circleMeasure ≤ ∫ s, |v s| ∂circleMeasure := by
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have h_int_l : Integrable (fun θ ↦ |poissonConv r v θ|) circleMeasure :=
    (integrable_poissonKernel_prod hv hr0 hr1).integral_prod_left.abs
  have h_int_r : Integrable (poissonConv r (fun s ↦ |v s|)) circleMeasure :=
    (integrable_poissonKernel_prod hv.abs hr0 hr1).integral_prod_left
  refine (integral_mono h_int_l h_int_r fun θ ↦ ?_).trans_eq (integral_poissonConv hv.abs hr0 hr1)
  dsimp only [poissonConv]
  refine abs_integral_le_integral_abs.trans_eq
    (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 _)]

private lemma tendsto_integral_abs_poissonConv_sub_continuous (φ : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun r : ℝ ↦ ∫ θ, |poissonConv r φ θ - φ θ| ∂circleMeasure) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have hφ_int : Integrable (φ : AddCircle (1 : ℝ) → ℝ) circleMeasure :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_univ 0))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
  let Kset : Set (AddCircle (1 : ℝ)) := {t | δ ≤ dist t 0}
  have hK_compact : IsCompact Kset :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hK_pos : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Kset, c ≤ ‖(1 : ℂ) - circleZ t‖ := by
    rcases Kset.eq_empty_or_nonempty with hEmp | hNe
    · exact ⟨1, zero_lt_one, fun t ht ↦ by rw [hEmp] at ht; exact ht.elim⟩
    · obtain ⟨t₀, ht₀, hmin⟩ := hK_compact.exists_isMinOn hNe
        (continuous_const.sub PolydiscHardyCore.continuous_circleChar).norm.continuousOn
      have ht₀_ne : t₀ ≠ 0 := by
        intro h0
        have hle : δ ≤ dist t₀ 0 := ht₀
        rw [h0, dist_self] at hle
        linarith
      have hc_pos : 0 < ‖(1 : ℂ) - circleZ t₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro h1
        exact ht₀_ne (circleZ_injective_aux (h1.symm.trans PolydiscHardyCore.circleChar_zero.symm))
      exact ⟨‖(1 : ℂ) - circleZ t₀‖, hc_pos, fun t ht ↦ hmin ht⟩
  obtain ⟨c, hc_pos, hc_le⟩ := hK_pos
  have htail_lim : Tendsto (fun r : ℝ ↦ (2 * M) * ((1 - r ^ 2) / (c / 2) ^ 2)) (𝓝[<] (1 : ℝ))
      (𝓝 0) := by
    have hcont : Continuous fun r : ℝ ↦ (2 * M) * ((1 - r ^ 2) / (c / 2) ^ 2) := by fun_prop
    have hval : (2 * M) * ((1 - (1 : ℝ) ^ 2) / (c / 2) ^ 2) = 0 := by ring
    exact (hcont.tendsto' 1 0 hval).mono_left nhdsWithin_le_nhds
  have htail_ev := htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
  have hr_c_ev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 1 - c / 2 ≤ r := by
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 (by positivity : (0 : ℝ) < c / 2))] with r hr
    exact hr.1.le
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, hr_c_ev, htail_ev] with r hr hr_c htail
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hpt : ∀ θ : AddCircle (1 : ℝ), |poissonConv r φ θ - φ θ| ≤
      ε / 2 + (2 * M) * ((1 - r ^ 2) / (c / 2) ^ 2) := fun θ ↦ by
    have hsub : poissonConv r φ θ - φ θ =
        ∫ s, PolydiscHardyCore.poissonKernel r (θ - s) * (φ s - φ θ) ∂circleMeasure := by
      have h1 : φ θ = ∫ s, PolydiscHardyCore.poissonKernel r (θ - s) * φ θ ∂circleMeasure := by
        rw [integral_mul_const, PolydiscHardyCore.integral_poissonKernel_sub hr.1 hr.2 θ, one_mul]
      conv_lhs => rw [h1]
      dsimp only [poissonConv]
      rw [← integral_sub (integrable_poissonKernel_mul hφ_int hr.1 hr.2 θ)
        (integrable_poissonKernel_mul (integrable_const _) hr.1 hr.2 θ)]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
    rw [hsub]
    refine abs_integral_le_integral_abs.trans ?_
    have hint_l : Integrable (fun s ↦
        |PolydiscHardyCore.poissonKernel r (θ - s) * (φ s - φ θ)|) circleMeasure :=
      (integrable_poissonKernel_mul (hφ_int.sub (integrable_const _)) hr.1 hr.2 θ).abs
    have hint_r : Integrable (fun s ↦
        PolydiscHardyCore.poissonKernel r (θ - s) * (ε / 2) +
          (2 * M) * ((1 - r ^ 2) / (c / 2) ^ 2)) circleMeasure :=
      (integrable_poissonKernel_mul (integrable_const _) hr.1 hr.2 θ).add (integrable_const _)
    refine (integral_mono hint_l hint_r fun s ↦ ?_).trans_eq ?_
    · rw [abs_mul, abs_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr.1 hr.2 _)]
      by_cases hdist : dist s θ < δ
      · have hφ_lt : |φ s - φ θ| < ε / 2 := by
          simpa [Real.dist_eq] using hδ hdist
        have h1 : PolydiscHardyCore.poissonKernel r (θ - s) * |φ s - φ θ| ≤
            PolydiscHardyCore.poissonKernel r (θ - s) * (ε / 2) :=
          mul_le_mul_of_nonneg_left hφ_lt.le (PolydiscHardyCore.poissonKernel_nonneg hr.1 hr.2 _)
        have h2 : 0 ≤ (2 * M) * ((1 - r ^ 2) / (c / 2) ^ 2) := by
          have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          positivity
        linarith
      · push Not at hdist
        have hmemK : θ - s ∈ Kset := by
          change δ ≤ dist (θ - s) 0
          rwa [dist_zero_right, ← dist_eq_norm, dist_comm]
        have hden_ge : c / 2 ≤ ‖(1 : ℂ) - (r : ℂ) * circleZ (θ - s)‖ := by
          have htri := norm_sub_norm_le ((1 : ℂ) - circleZ (θ - s))
            (((r - 1 : ℝ) : ℂ) * circleZ (θ - s))
          have hsub_eq : (1 : ℂ) - circleZ (θ - s) - ((r - 1 : ℝ) : ℂ) * circleZ (θ - s) =
              1 - (r : ℂ) * circleZ (θ - s) := by push_cast; ring
          rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2),
            PolydiscHardyCore.norm_circleChar, mul_one] at htri
          linarith [hc_le (θ - s) hmemK]
        have hK_le : PolydiscHardyCore.poissonKernel r (θ - s) ≤ (1 - r ^ 2) / (c / 2) ^ 2 := by
          rw [PolydiscHardyCore.poissonKernel_def]
          exact div_le_div_of_nonneg_left (by nlinarith [hr.1, hr.2]) (by positivity)
            (pow_le_pow_left₀ (by positivity) hden_ge 2)
        have hφ_le : |φ s - φ θ| ≤ 2 * M := by
          have h1 : |φ s| ≤ M := by simpa [Real.norm_eq_abs] using hM s (mem_univ s)
          have h2 : |φ θ| ≤ M := by simpa [Real.norm_eq_abs] using hM θ (mem_univ θ)
          linarith [abs_sub (φ s) (φ θ)]
        have hprod : PolydiscHardyCore.poissonKernel r (θ - s) * |φ s - φ θ| ≤
            (2 * M) * ((1 - r ^ 2) / (c / 2) ^ 2) := by
          calc
            PolydiscHardyCore.poissonKernel r (θ - s) * |φ s - φ θ|
                ≤ ((1 - r ^ 2) / (c / 2) ^ 2) * (2 * M) :=
              mul_le_mul hK_le hφ_le (abs_nonneg _) (by
                have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
                positivity)
            _ = (2 * M) * ((1 - r ^ 2) / (c / 2) ^ 2) := by ring
        have hnn : 0 ≤ PolydiscHardyCore.poissonKernel r (θ - s) * (ε / 2) :=
          mul_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr.1 hr.2 _) (by positivity)
        linarith
    · rw [integral_add (integrable_poissonKernel_mul (integrable_const _) hr.1 hr.2 θ)
        (integrable_const _), integral_mul_const,
        PolydiscHardyCore.integral_poissonKernel_sub hr.1 hr.2 θ, one_mul,
        integral_const, probReal_univ, one_smul]
  have hint_all : Integrable (fun θ ↦ |poissonConv r φ θ - φ θ|) circleMeasure :=
    ((integrable_poissonKernel_prod hφ_int hr.1 hr.2).integral_prod_left.sub hφ_int).abs
  have hle_int := integral_mono hint_all (integrable_const _) hpt
  rw [integral_const, probReal_univ, one_smul] at hle_int
  linarith

private lemma tendsto_integral_abs_poissonConv_sub {u : AddCircle (1 : ℝ) → ℝ}
    (hu : Integrable u circleMeasure) :
    Tendsto (fun r : ℝ ↦ ∫ θ, |poissonConv r u θ - u θ| ∂circleMeasure) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu_mem : MemLp u 1 circleMeasure := memLp_one_iff_integrable.mpr hu
  have hdense := ContinuousMap.toLp_denseRange (p := 1) ℝ circleMeasure ℝ ENNReal.one_ne_top
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
    (hdense (hu_mem.toLp u)) (ε / 3) (by positivity)
  have hdiff_int : ∫ θ, |u θ - φ θ| ∂circleMeasure < ε / 3 := by
    rw [dist_eq_norm, Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)] at hdist
    have hcongr : ∫⁻ θ, ‖(hu_mem.toLp u - ContinuousMap.toLp 1 circleMeasure ℝ φ) θ‖ₑ
        ∂circleMeasure = ENNReal.ofReal (∫ θ, |u θ - φ θ| ∂circleMeasure) := by
      have hφ_int : Integrable (φ : AddCircle (1 : ℝ) → ℝ) circleMeasure :=
        φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hdiff_abs : Integrable (fun θ ↦ |u θ - φ θ|) circleMeasure := (hu.sub hφ_int).abs
      rw [ofReal_integral_eq_lintegral_ofReal hdiff_abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hu_mem.toLp u) (ContinuousMap.toLp 1 circleMeasure ℝ φ),
        hu_mem.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := 1) (μ := circleMeasure) (𝕜 := ℝ) φ] with θ h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, ← ofReal_norm, Real.norm_eq_abs]
    rw [hcongr, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
    exact hdist
  have hφ_lim := Metric.tendsto_nhds.mp (tendsto_integral_abs_poissonConv_sub_continuous φ)
    (ε / 3) (by positivity)
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, hφ_lim] with r hr hφ_r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hφ_r ⊢
  have hφ_int : Integrable (φ : AddCircle (1 : ℝ) → ℝ) circleMeasure :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlin : ∀ θ, poissonConv r u θ - u θ =
      poissonConv r (fun s ↦ u s - φ s) θ + (poissonConv r φ θ - φ θ) + (φ θ - u θ) := fun θ ↦ by
    have hsub : poissonConv r (fun s ↦ u s - φ s) θ = poissonConv r u θ - poissonConv r φ θ := by
      dsimp only [poissonConv]
      rw [← integral_sub (integrable_poissonKernel_mul hu hr.1 hr.2 θ)
        (integrable_poissonKernel_mul hφ_int hr.1 hr.2 θ)]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
    linarith
  have h1_int : Integrable (fun θ ↦ |poissonConv r (fun s ↦ u s - φ s) θ|) circleMeasure :=
    (integrable_poissonKernel_prod (hu.sub hφ_int) hr.1 hr.2).integral_prod_left.abs
  have h2_int : Integrable (fun θ ↦ |poissonConv r φ θ - φ θ|) circleMeasure :=
    ((integrable_poissonKernel_prod hφ_int hr.1 hr.2).integral_prod_left.sub hφ_int).abs
  have h3_int : Integrable (fun θ ↦ |u θ - φ θ|) circleMeasure := (hu.sub hφ_int).abs
  have h0_int : Integrable (fun θ ↦ |poissonConv r u θ - u θ|) circleMeasure :=
    ((integrable_poissonKernel_prod hu hr.1 hr.2).integral_prod_left.sub hu).abs
  have h12_int : Integrable (fun θ ↦
      |poissonConv r (fun s ↦ u s - φ s) θ| + |poissonConv r φ θ - φ θ|) circleMeasure :=
    h1_int.add h2_int
  have hle : ∫ θ, |poissonConv r u θ - u θ| ∂circleMeasure ≤
      (∫ θ, |poissonConv r (fun s ↦ u s - φ s) θ| ∂circleMeasure) +
      (∫ θ, |poissonConv r φ θ - φ θ| ∂circleMeasure) +
      (∫ θ, |u θ - φ θ| ∂circleMeasure) := by
    rw [← integral_add h1_int h2_int, ← integral_add h12_int h3_int]
    refine integral_mono h0_int (h12_int.add h3_int) fun θ ↦ ?_
    rw [hlin θ]
    calc
      |poissonConv r (fun s ↦ u s - φ s) θ + (poissonConv r φ θ - φ θ) + (φ θ - u θ)|
          ≤ |poissonConv r (fun s ↦ u s - φ s) θ + (poissonConv r φ θ - φ θ)| + |φ θ - u θ| :=
        abs_add_le _ _
      _ ≤ |poissonConv r (fun s ↦ u s - φ s) θ| + |poissonConv r φ θ - φ θ| + |u θ - φ θ| := by
        rw [abs_sub_comm (φ θ) (u θ)]
        linarith [abs_add_le (poissonConv r (fun s ↦ u s - φ s) θ) (poissonConv r φ θ - φ θ)]
  have hsub_int : Integrable (fun s ↦ u s - φ s) circleMeasure := hu.sub hφ_int
  have hcontr := integral_abs_poissonConv_le hsub_int hr.1 hr.2
  linarith

private lemma young_sq_sq_le_rpow {p : ℝ} (hp : 2 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * b ^ 2 ≤ a ^ p + b ^ (2 * p / (p - 2)) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hp0 : 0 < p := by linarith
  by_cases h : b ^ (2 / (p - 2)) ≤ a
  · have hb_le : b ≤ a ^ ((p - 2) / 2) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hb _) h (show 0 ≤ (p - 2) / 2 by positivity)
      rw [← Real.rpow_mul hb, show 2 / (p - 2) * ((p - 2) / 2) = 1 by field_simp [hp2.ne'],
        Real.rpow_one] at h1
      exact h1
    have hb2 : b ^ 2 ≤ a ^ (p - 2) := by
      have h1 := pow_le_pow_left₀ hb hb_le 2
      rw [← Real.rpow_natCast (a ^ ((p - 2) / 2)) 2, ← Real.rpow_mul ha, Nat.cast_ofNat,
        show (p - 2) / 2 * 2 = p - 2 by ring] at h1
      exact h1
    have hmul : a ^ 2 * b ^ 2 ≤ a ^ 2 * a ^ (p - 2) := mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)
    have hap : a ^ 2 * a ^ (p - 2) = a ^ p := by
      by_cases ha0 : a = 0
      · simp [ha0, Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_natCast a 2, ← Real.rpow_add (lt_of_le_of_ne ha (Ne.symm ha0)),
          Nat.cast_ofNat, show (2 : ℝ) + (p - 2) = p by ring]
    linarith [Real.rpow_nonneg hb (2 * p / (p - 2))]
  · push Not at h
    have ha2 : a ^ 2 ≤ b ^ (4 / (p - 2)) := by
      have h1 := pow_le_pow_left₀ ha h.le 2
      rw [← Real.rpow_natCast (b ^ (2 / (p - 2))) 2, ← Real.rpow_mul hb, Nat.cast_ofNat,
        show 2 / (p - 2) * 2 = 4 / (p - 2) by ring] at h1
      exact h1
    have hmul : a ^ 2 * b ^ 2 ≤ b ^ (4 / (p - 2)) * b ^ 2 :=
      mul_le_mul_of_nonneg_right ha2 (sq_nonneg b)
    have hbp : b ^ (4 / (p - 2)) * b ^ 2 = b ^ (2 * p / (p - 2)) := by
      by_cases hb0 : b = 0
      · simp [hb0, Real.zero_rpow (show 2 * p / (p - 2) ≠ 0 by positivity)]
      · rw [← Real.rpow_natCast b 2, ← Real.rpow_add (lt_of_le_of_ne hb (Ne.symm hb0)),
          Nat.cast_ofNat]
        congr 1; field_simp [hp2.ne']; ring
    linarith [Real.rpow_nonneg ha p]

private lemma exists_outer_diskHardySpace_two {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (f F : Complex.DiskHardySpace p) (hF : F ≠ 0) :
    ∃ (h fh : Complex.DiskHardySpace 2),
      (∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, fh z = f z * h z) ∧
      (∀ᵐ θ ∂circleMeasure,
        ‖(Complex.DiskHardySpace.boundaryLp 2 h : AddCircle (1 : ℝ) → ℂ) θ‖ =
          ‖(Complex.DiskHardySpace.boundaryLp p F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ ((p - 2) / 2)) ∧
      ((Complex.DiskHardySpace.boundaryLp 2 fh : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
        fun θ ↦ (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ *
          (Complex.DiskHardySpace.boundaryLp 2 h : AddCircle (1 : ℝ) → ℂ) θ) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  let F_bd : LpCircle (ENNReal.ofReal p) := Complex.DiskHardySpace.boundaryLp p F
  have hF_ae : ∀ᵐ θ ∂circleMeasure, F_bd θ ≠ 0 := ae_ne_zero_boundaryLp_of_ne_zero hF
  let w : AddCircle (1 : ℝ) → ℝ := fun θ ↦ ((p - 2) / 2) * Real.log ‖F_bd θ‖
  have hw_int : Integrable w circleMeasure :=
    (integrable_log_norm_boundaryLp_of_ne_zero hF).const_mul ((p - 2) / 2)
  let h_fn : ℂ → ℂ := fun z ↦ Complex.exp (herglotz w z)
  have hh_diff : DifferentiableOn ℂ h_fn (ball (0 : ℂ) 1) := (differentiableOn_herglotz hw_int).cexp
  have hF_p_int : Integrable (fun θ ↦ ‖F_bd θ‖ ^ p) circleMeasure :=
    integrable_norm_rpow_lp hp0 F_bd
  have hexp_2w_ae : (fun s ↦ Real.exp (2 * w s)) =ᵐ[circleMeasure]
      fun s ↦ ‖F_bd s‖ ^ (p - 2) := by
    filter_upwards [hF_ae] with s hs
    dsimp only [w]
    rw [show 2 * ((p - 2) / 2 * Real.log ‖F_bd s‖) = (p - 2) * Real.log ‖F_bd s‖ by ring,
      mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hs)]
  have hexp_2w_int : Integrable (fun s ↦ Real.exp (2 * w s)) circleMeasure := by
    have hpow_int : Integrable (fun s ↦ ‖F_bd s‖ ^ (p - 2)) circleMeasure := by
      refine (hF_p_int.add (integrable_const (1 : ℝ))).mono'
        ((Real.continuous_rpow_const hp2.le).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable F_bd).norm)
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      change ‖F_bd s‖ ^ (p - 2) ≤ ‖F_bd s‖ ^ p + 1
      by_cases h1 : ‖F_bd s‖ ≤ 1
      · linarith [Real.rpow_le_one (norm_nonneg _) h1 hp2.le,
          Real.rpow_nonneg (norm_nonneg (F_bd s)) p]
      · push Not at h1
        linarith [Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : p - 2 ≤ p)]
    exact hpow_int.congr hexp_2w_ae.symm
  let q : ℝ := 2 * p / (p - 2)
  have hq_pos : 0 < q := by positivity
  have hexp_qw_ae : (fun s ↦ Real.exp (q * w s)) =ᵐ[circleMeasure] fun s ↦ ‖F_bd s‖ ^ p := by
    filter_upwards [hF_ae] with s hs
    dsimp only [q, w]
    rw [show 2 * p / (p - 2) * ((p - 2) / 2 * Real.log ‖F_bd s‖) = p * Real.log ‖F_bd s‖ by
      field_simp [hp2.ne'],
      mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hs)]
  have hexp_qw_int : Integrable (fun s ↦ Real.exp (q * w s)) circleMeasure :=
    hF_p_int.congr hexp_qw_ae.symm
  have hnorm_h_rpow : ∀ (α : ℝ) {r : ℝ}, 0 ≤ r → r < 1 → ∀ θ : AddCircle (1 : ℝ),
      ‖h_fn ((r : ℂ) * circleZ θ)‖ ^ α = Real.exp (poissonConv r (fun s ↦ α * w s) θ) := by
    intro α r hr0 hr1 θ
    dsimp only [h_fn]
    rw [Complex.norm_exp, re_herglotz_mul_circleZ hw_int hr0 hr1 θ, ← Real.exp_mul]
    congr 1
    dsimp only [poissonConv]
    rw [mul_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
  have hh_bound : Complex.DiskHardySpace.SatisfiesHardyBound 2 h_fn := by
    refine ⟨∫ s, Real.exp (2 * w s) ∂circleMeasure, fun r hr ↦ ?_⟩
    rw [Complex.DiskHardySpace.radialMean_def]
    have heq : (fun θ ↦ ‖h_fn ((r : ℂ) * circleZ θ)‖ ^ (2 : ℝ)) =
        fun θ ↦ Real.exp (poissonConv r (fun s ↦ 2 * w s) θ) :=
      funext (hnorm_h_rpow 2 hr.1 hr.2)
    rw [heq]
    exact integral_exp_poissonConv_le (hw_int.const_mul 2) hexp_2w_int hr.1 hr.2
  let h : Complex.DiskHardySpace 2 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn h_fn hh_diff hh_bound
  have hh_apply : ∀ z ∈ ball (0 : ℂ) 1, h z = h_fn z := fun z hz ↦
    Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hh_diff hh_bound hz
  have hfh_diff : DifferentiableOn ℂ (fun z ↦ f z * h z) (ball (0 : ℂ) 1) :=
    f.differentiableOn.mul h.differentiableOn
  have hfh_bound : Complex.DiskHardySpace.SatisfiesHardyBound 2 (fun z ↦ f z * h z) := by
    refine ⟨‖f‖ ^ p + ∫ s, Real.exp (q * w s) ∂circleMeasure, fun r hr ↦ ?_⟩
    rw [Complex.DiskHardySpace.radialMean_def]
    have hcont_f : Continuous fun θ : AddCircle (1 : ℝ) ↦ f ((r : ℂ) * circleZ θ) :=
      f.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        fun θ ↦ mul_circleZ_mem_ball hr.1 hr.2 θ
    have hcont_h : Continuous fun θ : AddCircle (1 : ℝ) ↦ h ((r : ℂ) * circleZ θ) :=
      h.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        fun θ ↦ mul_circleZ_mem_ball hr.1 hr.2 θ
    have hint_lhs : Integrable
        (fun θ ↦ ‖f ((r : ℂ) * circleZ θ) * h ((r : ℂ) * circleZ θ)‖ ^ (2 : ℝ))
        circleMeasure :=
      ((hcont_f.mul hcont_h).norm.rpow_const fun _ ↦ Or.inr (by norm_num))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_fp : Integrable (fun θ ↦ ‖f ((r : ℂ) * circleZ θ)‖ ^ p) circleMeasure :=
      (hcont_f.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_hq : Integrable (fun θ ↦ ‖h ((r : ℂ) * circleZ θ)‖ ^ q) circleMeasure :=
      (hcont_h.norm.rpow_const fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle1 : ∫ θ, ‖f ((r : ℂ) * circleZ θ) * h ((r : ℂ) * circleZ θ)‖ ^ (2 : ℝ) ∂circleMeasure ≤
        (∫ θ, ‖f ((r : ℂ) * circleZ θ)‖ ^ p ∂circleMeasure) +
          (∫ θ, ‖h ((r : ℂ) * circleZ θ)‖ ^ q ∂circleMeasure) := by
      rw [← integral_add hint_fp hint_hq]
      refine integral_mono hint_lhs (hint_fp.add hint_hq) fun θ ↦ ?_
      rw [norm_mul, Real.rpow_two, mul_pow]
      exact young_sq_sq_le_rpow hp (norm_nonneg _) (norm_nonneg _)
    have hle_f : ∫ θ, ‖f ((r : ℂ) * circleZ θ)‖ ^ p ∂circleMeasure ≤ ‖f‖ ^ p :=
      f.radialMean_le_norm_rpow hr
    have hle_h : ∫ θ, ‖h ((r : ℂ) * circleZ θ)‖ ^ q ∂circleMeasure ≤
        ∫ s, Real.exp (q * w s) ∂circleMeasure := by
      have heq : (fun θ ↦ ‖h ((r : ℂ) * circleZ θ)‖ ^ q) =
          fun θ ↦ Real.exp (poissonConv r (fun s ↦ q * w s) θ) := by
        funext θ
        rw [hh_apply _ (mul_circleZ_mem_ball hr.1 hr.2 θ), hnorm_h_rpow q hr.1 hr.2 θ]
      rw [heq]
      exact integral_exp_poissonConv_le (hw_int.const_mul q) hexp_qw_int hr.1 hr.2
    linarith
  let fh : Complex.DiskHardySpace 2 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn (fun z ↦ f z * h z) hfh_diff hfh_bound
  have hfh_apply : ∀ z ∈ ball (0 : ℂ) 1, fh z = f z * h z := fun z hz ↦
    Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hfh_diff hfh_bound hz
  have hr₀_mem : ∀ k, radSeq k ∈ Ico (0 : ℝ) 1 := fun k ↦
    ⟨by linarith [(radSeq_mem_Ico k).1], (radSeq_mem_Ico k).2⟩
  have hr₀_tend : Tendsto radSeq atTop (𝓝[<] (1 : ℝ)) := radSeq_tendsto_nhdsWithin
  obtain ⟨φ₁, hφ₁, hae_f⟩ := exists_subseq_ae_tendsto_boundaryLp f hr₀_mem hr₀_tend
  obtain ⟨φ₂, hφ₂, hae_h⟩ := exists_subseq_ae_tendsto_boundaryLp h
    (fun k ↦ hr₀_mem (φ₁ k)) (hr₀_tend.comp hφ₁.tendsto_atTop)
  obtain ⟨φ₃, hφ₃, hae_fh⟩ := exists_subseq_ae_tendsto_boundaryLp fh
    (fun k ↦ hr₀_mem (φ₁ (φ₂ k)))
    ((hr₀_tend.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop)
  let r₃ : ℕ → ℝ := fun k ↦ radSeq (φ₁ (φ₂ (φ₃ k)))
  have hr₃_mem : ∀ k, r₃ k ∈ Ico (0 : ℝ) 1 := fun k ↦ hr₀_mem _
  have hr₃_tend : Tendsto r₃ atTop (𝓝[<] (1 : ℝ)) :=
    ((hr₀_tend.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop).comp hφ₃.tendsto_atTop
  have hpois_tm : TendstoInMeasure circleMeasure (fun k θ ↦ poissonConv (r₃ k) w θ) atTop w := by
    have hL1 : Tendsto (fun k ↦ ∫ θ, |poissonConv (r₃ k) w θ - w θ| ∂circleMeasure) atTop (𝓝 0) :=
      (tendsto_integral_abs_poissonConv_sub hw_int).comp hr₃_tend
    have heLp : Tendsto (fun k ↦ eLpNorm ((fun θ ↦ poissonConv (r₃ k) w θ) - w) 1 circleMeasure)
        atTop (𝓝 0) := by
      have hof : Tendsto (fun k ↦
          ENNReal.ofReal (∫ θ, |poissonConv (r₃ k) w θ - w θ| ∂circleMeasure)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp hL1
      refine hof.congr fun k ↦ ?_
      have hint_d : Integrable ((fun θ ↦ poissonConv (r₃ k) w θ) - w) circleMeasure :=
        (integrable_poissonKernel_prod hw_int (hr₃_mem k).1 (hr₃_mem k).2).integral_prod_left.sub
          hw_int
      have hint_d_abs : Integrable (fun θ ↦ |poissonConv (r₃ k) w θ - w θ|) circleMeasure :=
        hint_d.abs
      rw [eLpNorm_one_eq_lintegral_eNorm hint_d.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hint_d_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun θ ↦ by rw [← ofReal_norm, Real.norm_eq_abs]; rfl
    exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp
  obtain ⟨φ₄, hφ₄, hae_w⟩ := hpois_tm.exists_seq_tendsto_ae
  refine ⟨h, fh, fun z hz ↦ ?_, hfh_apply, ?_, ?_⟩
  · rw [hh_apply z hz]; exact Complex.exp_ne_zero _
  · filter_upwards [hae_h, hae_w, hF_ae] with θ hlim_h hlim_w hneF
    have h1 : Tendsto (fun k ↦ ‖h ((r₃ (φ₄ k) : ℂ) * circleZ θ)‖) atTop
        (𝓝 ‖(Complex.DiskHardySpace.boundaryLp 2 h : AddCircle (1 : ℝ) → ℂ) θ‖) :=
      (tendsto_norm.comp hlim_h).comp (hφ₃.tendsto_atTop.comp hφ₄.tendsto_atTop)
    have h2 : Tendsto (fun k ↦ ‖h ((r₃ (φ₄ k) : ℂ) * circleZ θ)‖) atTop (𝓝 (Real.exp (w θ))) := by
      refine (Real.continuous_exp.continuousAt.tendsto.comp hlim_w).congr fun k ↦ ?_
      have hmem := mul_circleZ_mem_ball (hr₃_mem (φ₄ k)).1 (hr₃_mem (φ₄ k)).2 θ
      rw [hh_apply _ hmem]
      dsimp only [h_fn]
      rw [Complex.norm_exp, re_herglotz_mul_circleZ hw_int (hr₃_mem (φ₄ k)).1 (hr₃_mem (φ₄ k)).2 θ]
      rfl
    have heq := tendsto_nhds_unique h1 h2
    rw [heq]
    dsimp only [w]
    rw [mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hneF)]
  · filter_upwards [hae_f, hae_h, hae_fh] with θ hf_l hh_l hfh_l
    have hf' := hf_l.comp (hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop)
    have hh' := hh_l.comp hφ₃.tendsto_atTop
    have hprod_lim : Tendsto (fun k ↦ fh ((r₃ k : ℂ) * circleZ θ)) atTop
        (𝓝 ((Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ *
          (Complex.DiskHardySpace.boundaryLp 2 h : AddCircle (1 : ℝ) → ℂ) θ)) := by
      refine (hf'.mul hh').congr fun k ↦ ?_
      exact (hfh_apply _ (mul_circleZ_mem_ball (hr₃_mem k).1 (hr₃_mem k).2 θ)).symm
    exact tendsto_nhds_unique hfh_l hprod_lim

/-! ### Section 4: Reduction from $H^p$ to $H^2$ with Zero-Free Weight -/

/-- Canonical isometric boundary map $H^2(\mathbb{D}) \to L^2(\mathbb{T})$, transporting
`Complex.DiskHardySpace.boundaryLp 2` along `ENNReal.ofReal 2 = 2`. -/
noncomputable def boundaryLpTwo : Complex.DiskHardySpace 2 →ₗᵢ[ℂ] LpCircle 2 where
  toFun f :=
    (show MemLp (Complex.DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) 2 circleMeasure by
      simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 f)
    ).toLp _
  map_add' f g := by
    apply Lp.ext
    have hfg : MemLp (Complex.DiskHardySpace.boundaryLp 2 (f + g) : AddCircle (1 : ℝ) → ℂ) 2
        circleMeasure := by
      simpa only [ENNReal.ofReal_ofNat] using
        Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 (f + g))
    have hf : MemLp (Complex.DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) 2
        circleMeasure := by
      simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 f)
    have hg : MemLp (Complex.DiskHardySpace.boundaryLp 2 g : AddCircle (1 : ℝ) → ℂ) 2
        circleMeasure := by
      simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 g)
    filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp _) (hg.toLp _),
      hf.coeFn_toLp, hg.coeFn_toLp,
      Lp.coeFn_add (Complex.DiskHardySpace.boundaryLp 2 f)
        (Complex.DiskHardySpace.boundaryLp 2 g)] with θ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, map_add, h5, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    have hcf : MemLp (Complex.DiskHardySpace.boundaryLp 2 (c • f) : AddCircle (1 : ℝ) → ℂ) 2
        circleMeasure := by
      simpa only [ENNReal.ofReal_ofNat] using
        Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 (c • f))
    have hf : MemLp (Complex.DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) 2
        circleMeasure := by
      simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 f)
    filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul c (hf.toLp _), hf.coeFn_toLp,
      Lp.coeFn_smul c (Complex.DiskHardySpace.boundaryLp 2 f)] with θ h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul, h4, Pi.smul_apply]
  norm_map' f := by
    have hf : MemLp (Complex.DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) 2
        circleMeasure := by
      simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 f)
    change ‖hf.toLp _‖ = ‖f‖
    rw [← (Complex.DiskHardySpace.boundaryLp 2).norm_map f, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae hf.coeFn_toLp]
    exact congrArg ENNReal.toReal
      (congrArg (fun r ↦ eLpNorm
        (Complex.DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) r circleMeasure)
        (ENNReal.ofReal_ofNat 2).symm)

/-- Almost-everywhere identification of `boundaryLpTwo f` with
`Complex.DiskHardySpace.boundaryLp 2 f`. -/
theorem boundaryLpTwo_ae_eq (f : Complex.DiskHardySpace 2) :
    (boundaryLpTwo f : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
      (Complex.DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) := by
  have hf : MemLp (Complex.DiskHardySpace.boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) 2
      circleMeasure := by
    simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 f)
  exact hf.coeFn_toLp

/-- For $2 \le p < \infty$, $f \in H^p(\mathbb{D}) \setminus \{0\}$, and $n \in \mathbb{N}$, if
$g := \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2} \not\equiv 0$, then there exists a function
$h \in H^2(\mathbb{D})$ which is zero-free in $\mathbb{D}$ such that
$f h \in H^2(\mathbb{D}) \setminus \{0\}$ and $q_{n,p}[f, 1] = q_{n,2}[f h, h]$. -/
theorem opa_eq_opaTwo_hardy_outer {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (n : ℕ) (f : Complex.DiskHardySpace p) (hf : f ≠ 0)
    (hg : opaWeight p hp2 n (Complex.DiskHardySpace.boundaryLp p f)
      (fun h ↦ hf ((Complex.DiskHardySpace.boundaryLp p).injective (by simpa using h))) ≠ 0) :
    ∃ (h fh : Complex.DiskHardySpace 2) (hfh : boundaryLpTwo fh ≠ 0),
      (∀ z ∈ Metric.ball (0 : ℂ) 1, h z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, fh z = f z * h z) ∧
      ((boundaryLpTwo fh : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
        fun θ ↦ (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ *
          (boundaryLpTwo h : AddCircle (1 : ℝ) → ℂ) θ) ∧
      opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (fun h ↦ hf ((Complex.DiskHardySpace.boundaryLp p).injective (by simpa using h))) =
        opaTwo n (boundaryLpTwo fh) (boundaryLpTwo h) hfh := by
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt
  · have hf_bd : boundaryLpTwo f ≠ 0 :=
      fun h0 ↦ hf (boundaryLpTwo.injective (by simpa using h0))
    have h1_ae : (boundaryLpTwo (constOneHardy 2) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [boundaryLpTwo_ae_eq (constOneHardy 2),
        constOneLp_ae_eq (ENNReal.ofReal 2)] with θ h1 h2
      rw [h1, boundaryLp_constOneHardy 2, h2]
    refine ⟨constOneHardy 2, f, hf_bd, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_, ?_⟩
    · rw [constOneHardy_apply_of_mem 2 hz]; exact one_ne_zero
    · rw [constOneHardy_apply_of_mem 2 hz, mul_one]
    · filter_upwards [boundaryLpTwo_ae_eq f, h1_ae] with θ hfθ h1θ
      rw [hfθ, h1θ, mul_one]
    · have hnorm_eq : ∀ q : ℂ[X],
          ‖polyMulLp (ENNReal.ofReal 2) (Complex.DiskHardySpace.boundaryLp 2 f) q -
              constOneLp (ENNReal.ofReal 2)‖ =
            ‖polyMulLp 2 (boundaryLpTwo f) q - boundaryLpTwo (constOneHardy 2)‖ := fun q ↦ by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine (congrArg (fun r ↦ eLpNorm
          ((polyMulLp (ENNReal.ofReal 2) (Complex.DiskHardySpace.boundaryLp 2 f) q -
            constOneLp (ENNReal.ofReal 2) : LpCircle (ENNReal.ofReal 2)) :
            AddCircle (1 : ℝ) → ℂ) r circleMeasure) (ENNReal.ofReal_ofNat 2)).trans ?_
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub
            (polyMulLp (ENNReal.ofReal 2) (Complex.DiskHardySpace.boundaryLp 2 f) q)
            (constOneLp (ENNReal.ofReal 2)),
          Lp.coeFn_sub (polyMulLp 2 (boundaryLpTwo f) q) (boundaryLpTwo (constOneHardy 2)),
          polyMulLp_ae_eq (ENNReal.ofReal 2) (Complex.DiskHardySpace.boundaryLp 2 f) q,
          polyMulLp_ae_eq 2 (boundaryLpTwo f) q,
          constOneLp_ae_eq (ENNReal.ofReal 2),
          boundaryLpTwo_ae_eq f, h1_ae] with θ hs1 hs2 hm1 hm2 hc1 hfθ h1θ
        rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, hm1, hm2, hc1, hfθ, h1θ]
      rw [opaTwo_def, eq_opa_iff, isOPA_iff_forall_le]
      have hopa := isOPA_iff_forall_le.mp
        (opa_isOPA (one_lt_ofReal_of_two_le (le_refl 2)) ENNReal.ofReal_ne_top n
          (Complex.DiskHardySpace.boundaryLp 2 f) (constOneLp (ENNReal.ofReal 2))
          (fun h ↦ hf ((Complex.DiskHardySpace.boundaryLp 2).injective (by simpa using h))))
      refine ⟨hopa.1, fun q hq ↦ ?_⟩
      rw [← hnorm_eq, ← hnorm_eq]
      exact hopa.2 q hq
  · set f_bd := Complex.DiskHardySpace.boundaryLp p f
    have hf_bd : f_bd ≠ 0 :=
      fun h0 ↦ hf ((Complex.DiskHardySpace.boundaryLp p).injective (by simpa [f_bd] using h0))
    set Q := opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n f_bd
      (constOneLp (ENNReal.ofReal p)) hf_bd
    let F_H : Complex.DiskHardySpace p := polyMulHardy p Q f - constOneHardy p
    have hF_bd : Complex.DiskHardySpace.boundaryLp p F_H =
        polyMulLp (ENNReal.ofReal p) f_bd Q - constOneLp (ENNReal.ofReal p) := by
      dsimp only [F_H]
      rw [map_sub, boundaryLp_polyMulHardy, boundaryLp_constOneHardy]
    have hF_ne : F_H ≠ 0 := by
      intro hF0
      apply hg
      apply Lp.ext
      have hF_bd0 : polyMulLp (ENNReal.ofReal p) f_bd Q - constOneLp (ENNReal.ofReal p) = 0 := by
        rw [← hF_bd, hF0, map_zero]
      have hF_ae0 : ((polyMulLp (ENNReal.ofReal p) f_bd Q -
          constOneLp (ENNReal.ofReal p) : LpCircle (ENNReal.ofReal p)) :
          AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] 0 := by
        rw [hF_bd0]
        exact Lp.coeFn_zero ℂ (ENNReal.ofReal p) circleMeasure
      filter_upwards [norm_sq_opaWeight_ae_eq hp2 n f_bd hf_bd,
        hF_ae0, Lp.coeFn_zero ℂ 2 circleMeasure] with θ hsq hzero hz2
      change ‖(opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ‖ ^ 2 =
        ‖((polyMulLp (ENNReal.ofReal p) f_bd Q -
          constOneLp (ENNReal.ofReal p) : LpCircle (ENNReal.ofReal p)) :
          AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) at hsq
      rw [hzero, Pi.zero_apply, norm_zero, Real.zero_rpow (show p - 2 ≠ 0 by linarith)] at hsq
      have hnorm0 : ‖(opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ‖ = 0 :=
        sq_eq_zero_iff.mp hsq
      rw [norm_eq_zero.mp hnorm0, hz2]
      rfl
    obtain ⟨h, fh, hh_ne, hfh_eq, hh_norm_ae, hfh_bd_ae⟩ :=
      exists_outer_diskHardySpace_two hp_gt f F_H hF_ne
    have hh_eq_g_norm : ∀ᵐ θ ∂circleMeasure,
        ‖(boundaryLpTwo h : AddCircle (1 : ℝ) → ℂ) θ‖ =
          ‖(opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ‖ := by
      filter_upwards [boundaryLpTwo_ae_eq h, hh_norm_ae,
        norm_sq_opaWeight_ae_eq hp2 n f_bd hf_bd] with θ hh2 hhθ hgθ
      rw [hh2]
      rw [hF_bd] at hhθ
      have hsq_eq : ‖(Complex.DiskHardySpace.boundaryLp 2 h : AddCircle (1 : ℝ) → ℂ) θ‖ ^ 2 =
          ‖(opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ‖ ^ 2 := by
        rw [hhθ, hgθ, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
        congr 1; ring
      nlinarith [norm_nonneg ((Complex.DiskHardySpace.boundaryLp 2 h : AddCircle (1 : ℝ) → ℂ) θ),
        norm_nonneg ((opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ)]
    have hfh_bd2_ae : (boundaryLpTwo fh : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
        fun θ ↦ f_bd θ * (boundaryLpTwo h : AddCircle (1 : ℝ) → ℂ) θ := by
      filter_upwards [boundaryLpTwo_ae_eq fh, boundaryLpTwo_ae_eq h, hfh_bd_ae] with θ h1 h2 h3
      rw [h1, h2, h3]
    have hfg_ne : opaWeightMul p hp2 n f_bd hf_bd ≠ 0 := by
      intro h0
      have hae_zero : ∀ᵐ θ ∂circleMeasure,
          (opaWeightMul p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ = 0 := by
        rw [h0]; exact Lp.coeFn_zero ℂ 2 circleMeasure
      have hcontra : ∀ᵐ θ : AddCircle (1 : ℝ) ∂circleMeasure, False := by
        filter_upwards [hae_zero, opaWeightMul_ae_eq hp2 n f_bd hf_bd,
          norm_sq_opaWeight_ae_eq hp2 n f_bd hf_bd,
          ae_ne_zero_boundaryLp_of_ne_zero hf,
          ae_ne_zero_boundaryLp_of_ne_zero hF_ne] with θ h0θ hmul hsq hfθ hFθ
        rw [hF_bd] at hFθ
        have hgθ : (opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ ≠ 0 := by
          intro hg0
          rw [hg0, norm_zero, zero_pow two_ne_zero] at hsq
          exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hFθ) (p - 2)).ne hsq
        rw [h0θ] at hmul
        exact mul_ne_zero hfθ hgθ hmul.symm
      rw [ae_iff] at hcontra
      simp at hcontra
    have hfh_norm_eq : ‖boundaryLpTwo fh‖ = ‖opaWeightMul p hp2 n f_bd hf_bd‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [hfh_bd2_ae, opaWeightMul_ae_eq hp2 n f_bd hf_bd, hh_eq_g_norm] with θ h1 h2 h3
      rw [h1, h2, norm_mul, norm_mul, h3]
    have hfh_ne : boundaryLpTwo fh ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hfh_norm_eq
      exact hfg_ne (norm_eq_zero.mp hfh_norm_eq.symm)
    have hQ_fg : Q = opaTwo n (opaWeightMul p hp2 n f_bd hf_bd)
        (opaWeight p hp2 n f_bd hf_bd) hfg_ne :=
      opa_eq_opaTwo_weightMul hp2 n f_bd hf_bd hfg_ne
    have hQ_isOPA_fg : IsOPA 2 n (opaWeightMul p hp2 n f_bd hf_bd)
        (opaWeight p hp2 n f_bd hf_bd) Q := by
      rw [hQ_fg]
      exact opa_isOPA one_lt_two_ennreal ENNReal.ofNat_ne_top n _ _ hfg_ne
    have hnorm_eq : ∀ q : ℂ[X],
        ‖polyMulLp 2 (boundaryLpTwo fh) q - boundaryLpTwo h‖ =
          ‖polyMulLp 2 (opaWeightMul p hp2 n f_bd hf_bd) q -
            opaWeight p hp2 n f_bd hf_bd‖ := fun q ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Lp.coeFn_sub (polyMulLp 2 (boundaryLpTwo fh) q) (boundaryLpTwo h),
        Lp.coeFn_sub (polyMulLp 2 (opaWeightMul p hp2 n f_bd hf_bd) q)
          (opaWeight p hp2 n f_bd hf_bd),
        polyMulLp_ae_eq 2 (boundaryLpTwo fh) q,
        polyMulLp_ae_eq 2 (opaWeightMul p hp2 n f_bd hf_bd) q,
        hfh_bd2_ae, opaWeightMul_ae_eq hp2 n f_bd hf_bd, hh_eq_g_norm]
        with θ hs1 hs2 hm1 hm2 hfhθ hfgθ hhg
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, hm1, hm2, hfhθ, hfgθ]
      have hfac1 : q.eval (circleZ θ) * (f_bd θ * (boundaryLpTwo h : AddCircle (1 : ℝ) → ℂ) θ) -
          (boundaryLpTwo h : AddCircle (1 : ℝ) → ℂ) θ =
        (q.eval (circleZ θ) * f_bd θ - 1) * (boundaryLpTwo h : AddCircle (1 : ℝ) → ℂ) θ := by ring
      have hfac2 : q.eval (circleZ θ) * (f_bd θ *
            (opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ) -
          (opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ =
        (q.eval (circleZ θ) * f_bd θ - 1) *
          (opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) θ := by ring
      rw [hfac1, hfac2, norm_mul, norm_mul, hhg]
    refine ⟨h, fh, hfh_ne, hh_ne, hfh_eq, hfh_bd2_ae, ?_⟩
    rw [opaTwo_def, eq_opa_iff, isOPA_iff_forall_le]
    have hmin := isOPA_iff_forall_le.mp hQ_isOPA_fg
    refine ⟨hmin.1, fun q hq ↦ ?_⟩
    rw [hnorm_eq Q, hnorm_eq q]
    exact hmin.2 q hq

end Papers.arxiv_2112_14002
