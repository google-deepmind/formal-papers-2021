module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.PWZIntegral
public import «Papers».arxiv_2104_06542.RiemannStieltjes

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Gaussian Processes `\mathcal{Z}_k` on `C_{a,b}[0, T]`

This module formalizes Section 2 (`\label{sec:GP}`, `main.tex` lines 373--489) of Jae Gil Choi,
*Cameron--Storvick theorem associated with Gaussian paths on function space*
(`arXiv:2104.06542v2`):

* The Gaussian path operator `\mathcal{Z}_k : C_{a,b}[0, T] → C_{a,b}[0, T]`
  (`\eqref{eq:g-process}`, `main.tex` line 402), showing:
  - sample-path continuity `\mathcal{Z}_k(x, ·) ∈ C_{a,b}[0, T]` for all `x ∈ C_{a,b}[0, T]` when
    `Dk` is of bounded variation (`main.tex` line 428);
  - almost-everywhere agreement `\mathcal{Z}_k(x, t) = (k ⊙ Φ_t, x)^~` (`\eqref{eq:g-process}`);
  - identity specialization `\mathcal{Z}_b(x, ·) = x` for all `x ∈ C_{a,b}[0, T]` (`main.tex`
    line 429) and deterministic evaluation `\mathcal{Z}_k(u, ·) = u ⊙ k` for `u ∈ C'_{a,b}[0, T]`;
  - mean function `\gamma_k(t) = \int_0^t Dk(u)\,da(u)`, covariance function
    `\beta_k(\min(s, t)) = \int_0^{\min(s, t)} (Dk(u))^2\,db(u)`, and `IsGaussianProcess`
    characterization (Remark 2.1(ii), `main.tex` lines 406--424 and 466--468);
  - the Paley--Wiener--Zygmund composition law `(w, \mathcal{Z}_k(x, ·))^~ = (w ⊙ k, x)^~`
    (`\eqref{eq:Z-bsic-p}`, `main.tex` lines 441--444).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.06542».GBMPParams.gaussianPath`: the Gaussian process
  `\mathcal{Z}_k(x, ·) ∈ C_{a,b}[0, T]` (`\eqref{eq:g-process}`).
* `Papers.«arxiv-2104.06542».GBMPParams.eval_gaussianPath_eq_pwzIntegral_ae`: almost-everywhere
  agreement `\mathcal{Z}_k(x, t) = (k ⊙ Φ_t, x)^~` (`\eqref{eq:g-process}`).
* `Papers.«arxiv-2104.06542».GBMPParams.meanFunc`,
  `Papers.«arxiv-2104.06542».GBMPParams.varFunc`,
  `Papers.«arxiv-2104.06542».GBMPParams.hasLaw_eval_gaussianPath`,
  `Papers.«arxiv-2104.06542».GBMPParams.covariance_eval_gaussianPath`,
  `Papers.«arxiv-2104.06542».GBMPParams.isGaussianProcess_eval_gaussianPath`: mean `\gamma_k`,
  variance `\beta_k`, covariance `\beta_k(\min(s, t))`, and Gaussian process property of
  `\mathcal{Z}_k`.
* `Papers.«arxiv-2104.06542».GBMPParams.tendsto_eLpNorm_pwzPartialSum_gaussianPath`,
  `Papers.«arxiv-2104.06542».GBMPParams.pwzIntegral_gaussianPath_ae_of_ae_hasPWZIntegral`:
  the PWZ composition law `(w, \mathcal{Z}_k(x, ·))^~ = (w ⊙ k, x)^~` (`\eqref{eq:Z-bsic-p}`).

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 2 (`\label{sec:GP}`,
  lines 373--489, `\eqref{eq:g-process}`, `\eqref{eq:Z-bsic-p}`, Remark 2.1(ii)).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace GBMPParams

variable (P : GBMPParams)

/-! ### 1. The Gaussian path process `\mathcal{Z}_k(x, ·) ∈ C_{a,b}[0, T]` -/

/-- The Gaussian path process `\mathcal{Z}_k(x, t) = \int_0^t Dk(s)\,dx(s)` (`\eqref{eq:g-process}`,
`main.tex` lines 401--403 and 428), realized as a continuous path in `C_{a,b}[0, T]` for every
`k ∈ C^*_{a,b}[0, T]` and every `x ∈ C_{a,b}[0, T]`. -/
noncomputable def gaussianPath (k : P.CameronMartinStar) (x : PathSpace P) : PathSpace P :=
  ⟨⟨fun t ↦ P.rsIntegral0 k.dk x t.1, P.continuous_rsIntegral0 k.hdk x⟩,
    by simp [coe_zeroTime]⟩

theorem gaussianPath_def (k : P.CameronMartinStar) (x : PathSpace P) :
    P.gaussianPath k x =
      ⟨⟨fun t ↦ P.rsIntegral0 k.dk x t.1, P.continuous_rsIntegral0 k.hdk x⟩,
        by simp [coe_zeroTime]⟩ := by
  rfl

@[simp, grind =]
theorem eval_gaussianPath (k : P.CameronMartinStar) (x : PathSpace P) (t : P.TimeInterval) :
    PathSpace.eval t (P.gaussianPath k x) = P.rsIntegral0 k.dk x t.1 := by
  rw [gaussianPath_def, PathSpace.eval_apply]
  rfl

/-- Measurability of `x ↦ \mathcal{Z}_k(x, ·)` on `C_{a,b}[0, T]`. -/
theorem measurable_gaussianPath (k : P.CameronMartinStar) :
    Measurable (P.gaussianPath k) := by
  refine PathSpace.measurable_mk (ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_) _
  have hmeas_sum (n : ℕ) : Measurable (fun x : PathSpace P ↦ P.rsSum k.dk x t.1 n) := by
    simp_rw [P.rsSum_def]
    refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
    exact (PathSpace.measurable_extendReal _).sub (PathSpace.measurable_extendReal _)
  have heq_f : (fun x : PathSpace P ↦ (P.gaussianPath k x).toContinuousMap t) =
      fun x ↦ limUnder atTop (fun n ↦ P.rsSum k.dk x t.1 n) := by
    ext x
    rw [← PathSpace.eval_apply, P.eval_gaussianPath, P.rsIntegral0_def]
  change Measurable (fun x : PathSpace P ↦ (P.gaussianPath k x).toContinuousMap t)
  rw [heq_f]
  exact (StronglyMeasurable.limUnder fun n ↦ (hmeas_sum n).stronglyMeasurable).measurable

@[simp, grind =]
theorem gaussianPath_zero_path (k : P.CameronMartinStar) :
    P.gaussianPath k 0 = 0 := by
  ext t
  have h0 : (0 : PathSpace P) = (0 : ℝ) • (0 : PathSpace P) := by ext s; simp
  obtain ⟨hbv, _⟩ := (isPiecewiseContBVOn_iff (P := P)).mp k.hdk
  rw [eval_gaussianPath]
  conv_lhs => rw [h0]
  rw [P.rsIntegral0_smul_path hbv 0 0 t.2, zero_mul, PathSpace.eval_zero_path]

theorem gaussianPath_add_path (k : P.CameronMartinStar) (x y : PathSpace P) :
    P.gaussianPath k (x + y) = P.gaussianPath k x + P.gaussianPath k y := by
  ext t
  obtain ⟨hbv, _⟩ := (isPiecewiseContBVOn_iff (P := P)).mp k.hdk
  rw [PathSpace.eval_add, eval_gaussianPath, eval_gaussianPath, eval_gaussianPath]
  exact P.rsIntegral0_add_path hbv x y t.2

theorem gaussianPath_smul_path (k : P.CameronMartinStar) (c : ℝ) (x : PathSpace P) :
    P.gaussianPath k (c • x) = c • P.gaussianPath k x := by
  ext t
  obtain ⟨hbv, _⟩ := (isPiecewiseContBVOn_iff (P := P)).mp k.hdk
  rw [PathSpace.eval_smul, eval_gaussianPath, eval_gaussianPath]
  exact P.rsIntegral0_smul_path hbv c x t.2

theorem gaussianPath_sub_path (k : P.CameronMartinStar) (x y : PathSpace P) :
    P.gaussianPath k (x - y) = P.gaussianPath k x - P.gaussianPath k y := by
  ext t
  obtain ⟨hbv, _⟩ := (isPiecewiseContBVOn_iff (P := P)).mp k.hdk
  rw [PathSpace.eval_sub, eval_gaussianPath, eval_gaussianPath, eval_gaussianPath]
  exact P.rsIntegral0_sub_path hbv x y t.2

/-- Identity specialization `\mathcal{Z}_b(x, ·) = x` for all `x ∈ C_{a,b}[0, T]` (`main.tex`
line 429). -/
@[simp, grind =]
theorem gaussianPath_varStar (x : PathSpace P) :
    P.gaussianPath (CameronMartinStar.varStar P) x = x := by
  ext t
  rw [eval_gaussianPath]
  have hdk : (CameronMartinStar.varStar P).dk = fun _ ↦ (1 : ℝ) := by
    ext s; exact CameronMartinStar.dk_varStar (P := P) s
  rw [hdk]
  exact P.rsIntegral0_one x t

/-- Deterministic evaluation `\mathcal{Z}_k(u, ·) = u ⊙ k` for every `u ∈ C'_{a,b}[0, T]`. -/
theorem gaussianPath_toPath (k : P.CameronMartinStar) (u : P.CameronMartinSpace) :
    P.gaussianPath k u.toPath = (P.hadamardProd u k).toPath := by
  ext t
  rw [eval_gaussianPath, P.rsIntegral0_toPath k.hdk u t, P.eval_hadamardProd u k t]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

/-! ### 2. PWZ representation `\mathcal{Z}_k(x, t) = (k ⊙ Φ_t, x)^~` (`\eqref{eq:g-process}`) -/

private theorem derivOp_sum_ae_eq {ι : Type*} (s : Finset ι) (f : ι → P.CameronMartinSpace) :
    (∑ i ∈ s, f i).derivOp =ᵐ[volume.restrict (Icc 0 P.T)]
      fun r ↦ ∑ i ∈ s, (f i).derivOp r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by
      ext t; simp
    rw [hz]
    filter_upwards [CameronMartinSpace.derivOp_smul_ae_eq (P := P) (0 : ℝ) 0] with r hr
    rw [hr, zero_mul]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [CameronMartinSpace.derivOp_add_ae_eq (P := P) (f a) (∑ i ∈ s, f i),
      ih] with r h1 h2
    rw [h1, h2]

private theorem dyadicSubdiv_mem_timeInterval (t : P.TimeInterval) (n : ℕ) {j : ℕ}
    (hj : j ≤ 2 ^ n) : dyadicSubdiv t.1 n j ∈ Icc 0 P.T := by
  have ht0 : 0 ≤ t.1 := t.2.1
  refine ⟨by rw [dyadicSubdiv_def]; positivity, ?_⟩
  have hle : dyadicSubdiv t.1 n j ≤ dyadicSubdiv t.1 n (2 ^ n) := by
    rw [dyadicSubdiv_def, dyadicSubdiv_def]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)) ht0
  have hpow : dyadicSubdiv t.1 n (2 ^ n) = t.1 := by
    rw [dyadicSubdiv_def]
    simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
  linarith [t.2.2]

private theorem dyadicSubdiv_mono_time (t : P.TimeInterval) (n : ℕ) {j₁ j₂ : ℕ}
    (h : j₁ ≤ j₂) : dyadicSubdiv t.1 n j₁ ≤ dyadicSubdiv t.1 n j₂ := by
  rw [dyadicSubdiv_def, dyadicSubdiv_def]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) t.2.1

/-- Under `gbmpFromWiener`, `\mathcal{Z}_k(gbmpFromWiener ω, t)` agrees almost surely with the
Wiener integral `I(toTimeLp (k ⊙ Φ_t))(ω)` plus `(k ⊙ Φ_t, a)_{C'_{a,b}}`. -/
theorem eval_gaussianPath_gbmpFromWiener_ae (k : P.CameronMartinStar) (t : P.TimeInterval) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      PathSpace.eval t (P.gaussianPath k (P.gbmpFromWiener ω)) =
        (isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal
          (P.toTimeLp (P.hadamardProd k.toCM (P.stepStar t)))) ω +
          P.cameronMartinInner (P.hadamardProd k.toCM (P.stepStar t))
            (CameronMartinSpace.driftElem P) := by
  let hB := isPreBrownianReal_wienerCoord
  by_cases ht0 : t.1 = 0
  · have ht_eq : t = P.zeroTime := Subtype.ext (by rw [P.coe_zeroTime, ht0])
    subst ht_eq
    have hstep0 : P.stepCM P.zeroTime = 0 := by
      ext τ
      rw [P.eval_stepCM P.zeroTime τ, P.coe_zeroTime, min_eq_right τ.2.1, P.hb_zero,
        CameronMartinSpace.toPath_zero, PathSpace.eval_zero_path]
    have hhad0 : P.hadamardProd k.toCM (P.stepStar P.zeroTime) = 0 := by
      ext τ
      rw [P.eval_hadamardProd, CameronMartinSpace.toPath_zero, PathSpace.eval_zero_path,
        intervalIntegral.integral_of_le τ.2.1]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hnot : s ∉ Icc (0 : ℝ) (P.zeroTime : ℝ) := fun h ↦ by
        rw [P.coe_zeroTime] at h; exact not_lt.mpr h.2 hs.1
      rw [P.dk_stepStar, indicator_of_notMem hnot, mul_zero, zero_mul]
    have hto0 : P.toTimeLp (P.hadamardProd k.toCM (P.stepStar P.zeroTime)) = 0 := by
      rw [hhad0]
      have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by
        ext τ; simp
      rw [hz, P.toTimeLp_smul, zero_smul]
    have hwi0 : ∀ᵐ ω ∂canonicalWienerMeasure,
        (hB.wienerIntegralL2 P.bEndNNReal
          (P.toTimeLp (P.hadamardProd k.toCM (P.stepStar P.zeroTime)))) ω = 0 := by
      rw [hto0, map_zero]
      exact Lp.coeFn_zero ℝ 2 canonicalWienerMeasure
    filter_upwards [hwi0] with ω hω
    rw [eval_gaussianPath, coe_zeroTime, P.rsIntegral0_zero_time, hω, zero_add, hhad0,
      P.cameronMartinInner_zero_left]
  have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  obtain ⟨hbv, S, hcont⟩ := (isPiecewiseContBVOn_iff (P := P)).mp k.hdk
  obtain ⟨M, _, hM⟩ := P.exists_bound_of_isPiecewiseContBVOn k.hdk
  let sPt (n j : ℕ) : P.TimeInterval :=
    ⟨projIcc 0 P.T P.hT.le (dyadicSubdiv t.1 n j), (projIcc 0 P.T P.hT.le _).2⟩
  have hsPt_eq {n j : ℕ} (hj : j ≤ 2 ^ n) :
      (sPt n j : ℝ) = dyadicSubdiv t.1 n j :=
    congrArg Subtype.val (projIcc_of_mem P.hT.le (P.dyadicSubdiv_mem_timeInterval t n hj))
  let w_n (n : ℕ) : P.CameronMartinSpace :=
    ∑ j ∈ Finset.range (2 ^ n),
      k.dk (dyadicSubdiv t.1 n j) • (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j))
  let d_n (n : ℕ) : ℝ :=
    P.rsSum k.dk (CameronMartinSpace.driftElem P).toPath t.1 n
  have hrs_ae (n : ℕ) : ∀ᵐ ω ∂canonicalWienerMeasure,
      P.rsSum k.dk (P.gbmpFromWiener ω) t.1 n =
        (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n))) ω + d_n n := by
    have hterm_ae : ∀ᵐ ω ∂canonicalWienerMeasure, ∀ j ∈ Finset.range (2 ^ n),
        (P.gbmpFromWiener ω).extendReal (dyadicSubdiv t.1 n (j + 1)) -
          (P.gbmpFromWiener ω).extendReal (dyadicSubdiv t.1 n j) =
        (hB.wienerIntegralL2 P.bEndNNReal
          (P.toTimeLp (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j)))) ω +
          ((CameronMartinSpace.driftElem P).toPath.extendReal (dyadicSubdiv t.1 n (j + 1)) -
            (CameronMartinSpace.driftElem P).toPath.extendReal (dyadicSubdiv t.1 n j)) := by
      refine (eventually_all_finset (Finset.range (2 ^ n))).mpr fun j hj ↦ ?_
      have hj_lt : j < 2 ^ n := Finset.mem_range.mp hj
      have hle_b : P.bNNReal (sPt n j) ≤ P.bNNReal (sPt n (j + 1)) := by
        rw [← NNReal.coe_le_coe, P.coe_bNNReal, P.coe_bNNReal, hsPt_eq hj_lt.le,
          hsPt_eq (Nat.succ_le_of_lt hj_lt)]
        exact P.monotoneOn_b (P.dyadicSubdiv_mem_timeInterval t n hj_lt.le)
          (P.dyadicSubdiv_mem_timeInterval t n (Nat.succ_le_of_lt hj_lt))
          (P.dyadicSubdiv_mono_time t n (Nat.le_succ j))
      have hle_end : P.bNNReal (sPt n (j + 1)) ≤ P.bEndNNReal := by
        rw [← NNReal.coe_le_coe, P.coe_bNNReal, coe_bEndNNReal]
        exact P.monotoneOn_b (sPt n (j + 1)).2 (right_mem_Icc.mpr P.hT.le) (sPt n (j + 1)).2.2
      have hto_sub : P.toTimeLp (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j)) =
          indicatorConstLp 2
            (s := Ioc (P.bNNReal (sPt n j)) (P.bNNReal (sPt n (j + 1))))
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
        rw [P.toTimeLp_sub, P.toTimeLp_stepCM, P.toTimeLp_stepCM]
        apply Lp.ext
        filter_upwards [
          Lp.coeFn_sub
            (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
              (s := Ioc (0 : ℝ≥0) (P.bNNReal (sPt n (j + 1))))
              measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ))
            (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
              (s := Ioc (0 : ℝ≥0) (P.bNNReal (sPt n j)))
              measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)),
          indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
            (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
            (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
            (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
          with v hsub h1 h0 hdiff
        rw [hsub, Pi.sub_apply, h1, h0, hdiff]
        by_cases hv0 : 0 < v
        · by_cases hv1 : v ≤ P.bNNReal (sPt n j)
          · have hm0 : v ∈ Ioc 0 (P.bNNReal (sPt n j)) := ⟨hv0, hv1⟩
            have hm1 : v ∈ Ioc 0 (P.bNNReal (sPt n (j + 1))) := ⟨hv0, hv1.trans hle_b⟩
            have hmd : v ∉ Ioc (P.bNNReal (sPt n j)) (P.bNNReal (sPt n (j + 1))) :=
              fun h ↦ not_le.mpr h.1 hv1
            simp [hm0, hm1, hmd]
          · push Not at hv1
            by_cases hv2 : v ≤ P.bNNReal (sPt n (j + 1))
            · have hm0 : v ∉ Ioc 0 (P.bNNReal (sPt n j)) := fun h ↦ not_lt.mpr h.2 hv1
              have hm1 : v ∈ Ioc 0 (P.bNNReal (sPt n (j + 1))) := ⟨hv0, hv2⟩
              have hmd : v ∈ Ioc (P.bNNReal (sPt n j)) (P.bNNReal (sPt n (j + 1))) := ⟨hv1, hv2⟩
              simp [hm0, hm1, hmd]
            · push Not at hv2
              have hm0 : v ∉ Ioc 0 (P.bNNReal (sPt n j)) := fun h ↦ not_lt.mpr (h.2.trans hle_b) hv2
              have hm1 : v ∉ Ioc 0 (P.bNNReal (sPt n (j + 1))) := fun h ↦ not_lt.mpr h.2 hv2
              have hmd : v ∉ Ioc (P.bNNReal (sPt n j)) (P.bNNReal (sPt n (j + 1))) :=
                fun h ↦ not_lt.mpr h.2 hv2
              simp [hm0, hm1, hmd]
        · have hm0 : v ∉ Ioc 0 (P.bNNReal (sPt n j)) := fun h ↦ hv0 h.1
          have hm1 : v ∉ Ioc 0 (P.bNNReal (sPt n (j + 1))) := fun h ↦ hv0 h.1
          have hmd : v ∉ Ioc (P.bNNReal (sPt n j)) (P.bNNReal (sPt n (j + 1))) :=
            fun h ↦ hv0 ((zero_le (a := P.bNNReal (sPt n j))).trans_lt h.1)
          simp [hm0, hm1, hmd]
      rw [hto_sub]
      have hwi_j := hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le P.bEndNNReal hle_b (1 : ℝ)
      rw [one_smul, min_eq_left hle_end, min_eq_left (hle_b.trans hle_end)] at hwi_j
      rw [hwi_j]
      filter_upwards [Lp.coeFn_sub (hB.toL2 (P.bNNReal (sPt n (j + 1))))
          (hB.toL2 (P.bNNReal (sPt n j))),
        hB.coeFn_toL2 (P.bNNReal (sPt n (j + 1))),
        hB.coeFn_toL2 (P.bNNReal (sPt n j))] with ω hsub h2 h1
      rw [hsub, Pi.sub_apply, h2, h1]
      have he0 := (P.gbmpFromWiener ω).extendReal_coe (sPt n j)
      have he1 := (P.gbmpFromWiener ω).extendReal_coe (sPt n (j + 1))
      have hd0 := (CameronMartinSpace.driftElem P).toPath.extendReal_coe (sPt n j)
      have hd1 := (CameronMartinSpace.driftElem P).toPath.extendReal_coe (sPt n (j + 1))
      rw [← hsPt_eq hj_lt.le, ← hsPt_eq (Nat.succ_le_of_lt hj_lt), he0, he1, hd0, hd1,
        P.eval_gbmpFromWiener, P.eval_gbmpFromWiener,
        CameronMartinSpace.toPath_driftElem, PathSpace.eval_driftPath, PathSpace.eval_driftPath]
      simp only [wienerCoord_def]
      ring
    have hto_wn : P.toTimeLp (w_n n) =
        ∑ j ∈ Finset.range (2 ^ n),
          k.dk (dyadicSubdiv t.1 n j) •
            P.toTimeLp (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j)) := by
      dsimp only [w_n]
      induction (2 ^ n) with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by
          ext τ; simp
        rw [hz, P.toTimeLp_smul, zero_smul]
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, P.toTimeLp_add, ih, P.toTimeLp_smul]
    have hlin : hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n)) =
        ∑ j ∈ Finset.range (2 ^ n),
          k.dk (dyadicSubdiv t.1 n j) •
            hB.wienerIntegralL2 P.bEndNNReal
              (P.toTimeLp (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j))) := by
      rw [hto_wn, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    rw [hlin]
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range (2 ^ n))
      (fun j ↦ k.dk (dyadicSubdiv t.1 n j) •
        hB.wienerIntegralL2 P.bEndNNReal
          (P.toTimeLp (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j))))
    have hcoe_terms : ∀ᵐ ω ∂canonicalWienerMeasure, ∀ j ∈ Finset.range (2 ^ n),
        (k.dk (dyadicSubdiv t.1 n j) •
          hB.wienerIntegralL2 P.bEndNNReal
            (P.toTimeLp (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j))) :
          Lp ℝ 2 canonicalWienerMeasure) ω =
        k.dk (dyadicSubdiv t.1 n j) *
          (hB.wienerIntegralL2 P.bEndNNReal
            (P.toTimeLp (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j)))) ω := by
      refine (eventually_all_finset (Finset.range (2 ^ n))).mpr fun j _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (k.dk (dyadicSubdiv t.1 n j))
        (hB.wienerIntegralL2 P.bEndNNReal
          (P.toTimeLp (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j))))] with ω h1
      rw [h1, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hterm_ae, hcoe_sum, hcoe_terms] with ω hterms hsum hsm
    rw [hsum, Finset.sum_apply]
    simp only [P.rsSum_def, d_n]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hterms j hj, hsm j hj]
    ring
  have hd_tend : Tendsto d_n atTop
      (𝓝 (P.cameronMartinInner (P.hadamardProd k.toCM (P.stepStar t))
        (CameronMartinSpace.driftElem P))) := by
    have hlim := P.tendsto_rsSum hbv (CameronMartinSpace.driftElem P).toPath t.2
    have heq_int : P.rsIntegral0 k.dk (CameronMartinSpace.driftElem P).toPath t.1 =
        P.cameronMartinInner (P.hadamardProd k.toCM (P.stepStar t))
          (CameronMartinSpace.driftElem P) := by
      rw [P.rsIntegral0_toPath k.hdk (CameronMartinSpace.driftElem P) t,
        P.driftInner_hadamardProd, intervalIntegral.integral_of_le t.2.1,
        ← integral_Icc_eq_integral_Ioc]
      have hsub : Icc (0 : ℝ) t.1 ⊆ Icc 0 P.T := Icc_subset_Icc_right t.2.2
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      have hae_drift : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T →
          (CameronMartinSpace.driftElem P).derivOp s = deriv P.a s / P.bDeriv s :=
        (ae_restrict_iff' measurableSet_Icc).mp
          (CameronMartinSpace.derivOp_driftElem_ae_eq (P := P))
      have hae_k : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T → k.dk s = k.toCM.derivOp s :=
        (ae_restrict_iff' measurableSet_Icc).mp k.dk_ae_eq_derivOp
      filter_upwards [hae_drift, hae_k] with s hs_drift hs_k
      by_cases hsT : s ∈ Icc 0 P.T
      · rw [indicator_of_mem hsT]
        by_cases hst : s ∈ Icc (0 : ℝ) t.1
        · rw [indicator_of_mem hst]
          rw [hs_drift hsT, ← hs_k hsT, P.dk_stepStar, indicator_of_mem hst]
          have hbnz : P.bDeriv s ≠ 0 := (P.bDeriv_pos hsT).ne'
          field_simp [hbnz]
        · rw [indicator_of_notMem hst, P.dk_stepStar, indicator_of_notMem hst]
          ring
      · have hs_not_t : s ∉ Icc (0 : ℝ) t.1 := fun h ↦ hsT (hsub h)
        simp [hsT, hs_not_t]
    rwa [heq_int] at hlim
  -- Countable null set of all dyadic grid points, endpoints, and discontinuities of `k.dk`
  let D_grid : Set ℝ := ⋃ (n : ℕ), ⋃ (j ∈ Finset.range (2 ^ n + 1)), {dyadicSubdiv t.1 n j}
  let D_all : Set ℝ := D_grid ∪ ({0, t.1, P.T} ∪ (↑S : Set ℝ))
  have hD_null : volume D_all = 0 := by
    refine measure_union_null (measure_iUnion_null fun n ↦ ?_)
      (measure_union_null ?_ ((Finset.finite_toSet S).measure_zero volume))
    · exact ((Finset.finite_toSet _).biUnion fun _ _ ↦ finite_singleton _).measure_zero volume
    · exact ((finite_singleton 0).union ((finite_singleton t.1).union
        (finite_singleton P.T))).measure_zero volume
  -- Pointwise formula away from `D_all`
  let w_inf : P.CameronMartinSpace := P.hadamardProd k.toCM (P.stepStar t)
  have hpointwise : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Icc 0 P.T),
      s ∉ D_all →
      (w_n n - w_inf).derivOp s =
        if s < t.1 then
          k.dk (dyadicSubdiv t.1 n ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊) - k.dk s
        else 0 := by
    intro n
    have hae_sub := CameronMartinSpace.derivOp_sub_ae_eq (P := P) (w_n n) w_inf
    have hae_sum := P.derivOp_sum_ae_eq (Finset.range (2 ^ n))
      (fun j ↦ k.dk (dyadicSubdiv t.1 n j) • (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j)))
    have hae_terms : ∀ᵐ s ∂volume.restrict (Icc 0 P.T), ∀ j ∈ Finset.range (2 ^ n),
        (k.dk (dyadicSubdiv t.1 n j) •
          (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j))).derivOp s =
        k.dk (dyadicSubdiv t.1 n j) *
          ((Icc (0 : ℝ) (dyadicSubdiv t.1 n (j + 1))).indicator (fun _ ↦ (1 : ℝ)) s -
            (Icc (0 : ℝ) (dyadicSubdiv t.1 n j)).indicator (fun _ ↦ (1 : ℝ)) s) := by
      refine (eventually_all_finset (Finset.range (2 ^ n))).mpr fun j hj ↦ ?_
      have hj_lt : j < 2 ^ n := Finset.mem_range.mp hj
      have h1 := (P.stepStar (sPt n (j + 1))).dk_ae_eq_derivOp
      have h2 := (P.stepStar (sPt n j)).dk_ae_eq_derivOp
      rw [P.toCM_stepStar] at h1 h2
      filter_upwards [CameronMartinSpace.derivOp_smul_ae_eq (P := P) (k.dk (dyadicSubdiv t.1 n j))
          (P.stepCM (sPt n (j + 1)) - P.stepCM (sPt n j)),
        CameronMartinSpace.derivOp_sub_ae_eq (P := P) (P.stepCM (sPt n (j + 1)))
          (P.stepCM (sPt n j)), h1, h2] with s hs1 hs2 hs3 hs4
      rw [hs1, hs2, ← hs3, ← hs4, P.dk_stepStar, P.dk_stepStar, hsPt_eq hj_lt.le,
        hsPt_eq (Nat.succ_le_of_lt hj_lt)]
    have hae_winf : w_inf.derivOp =ᵐ[volume.restrict (Icc 0 P.T)]
        fun s ↦ k.dk s * (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s := by
      filter_upwards [P.derivOp_hadamardProd_ae_eq k.toCM (P.stepStar t),
        k.dk_ae_eq_derivOp] with s hs1 hs2
      rw [hs1, ← hs2, P.dk_stepStar]
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_sub, hae_sum, hae_terms,
      hae_winf] with s hs_icc hsub hsum hterms hwinf hs_notD
    rw [hsub, hsum, Finset.sum_congr rfl hterms, hwinf]
    have hs_not_grid : ∀ r ≤ 2 ^ n, s ≠ dyadicSubdiv t.1 n r := by
      intro r hr heq
      refine hs_notD (Or.inl (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨r, ?_, heq⟩⟩))
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
    have hs_ne0 : s ≠ 0 := fun h ↦ hs_notD (Or.inr (Or.inl (Or.inl h)))
    have hs_net : s ≠ t.1 := fun h ↦ hs_notD (Or.inr (Or.inl (Or.inr (Or.inl h))))
    have hs_pos : 0 < s := lt_of_le_of_ne hs_icc.1 (Ne.symm hs_ne0)
    by_cases hst : s < t.1
    · simp only [hst, ↓reduceIte]
      let j₀ := ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊
      have hj₀_lt : j₀ < 2 ^ n := by
        rw [Nat.floor_lt (by positivity)]
        have h1 : s / t.1 < 1 := (div_lt_one ht_pos).mpr hst
        have h2 : (s / t.1) * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        exact h2
      have hge_j₀ : dyadicSubdiv t.1 n j₀ < s := by
        refine lt_of_le_of_ne ?_ (hs_not_grid j₀ hj₀_lt.le).symm
        rw [dyadicSubdiv_def]
        have hfl : (j₀ : ℝ) ≤ (s / t.1) * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
        calc ((j₀ : ℝ) / (2 : ℝ) ^ n) * t.1
            ≤ (((s / t.1) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n) * t.1 := by gcongr
          _ = s := by
              rw [mul_div_cancel_right₀ _ (pow_ne_zero n two_ne_zero),
                div_mul_cancel₀ _ ht_pos.ne']
      have hlt_j₀1 : s < dyadicSubdiv t.1 n (j₀ + 1) := by
        rw [dyadicSubdiv_def]
        push_cast
        have hfl : (s / t.1) * (2 : ℝ) ^ n < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        calc s = (((s / t.1) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n) * t.1 := by
              rw [mul_div_cancel_right₀ _ (pow_ne_zero n two_ne_zero),
                div_mul_cancel₀ _ ht_pos.ne']
          _ < (((j₀ : ℝ) + 1) / (2 : ℝ) ^ n) * t.1 := by gcongr
      have hsingle : ∀ j ∈ Finset.range (2 ^ n),
          k.dk (dyadicSubdiv t.1 n j) *
            ((Icc (0 : ℝ) (dyadicSubdiv t.1 n (j + 1))).indicator (fun _ ↦ (1 : ℝ)) s -
              (Icc (0 : ℝ) (dyadicSubdiv t.1 n j)).indicator (fun _ ↦ (1 : ℝ)) s) =
          if j = j₀ then k.dk (dyadicSubdiv t.1 n j₀) else 0 := by
        intro j _
        by_cases hjj₀ : j = j₀
        · subst hjj₀
          have hm1 : s ∈ Icc 0 (dyadicSubdiv t.1 n (j₀ + 1)) := ⟨hs_icc.1, hlt_j₀1.le⟩
          have hm0 : s ∉ Icc 0 (dyadicSubdiv t.1 n j₀) := fun h ↦ not_le.mpr hge_j₀ h.2
          simp [hm1, hm0]
        · simp only [hjj₀, ↓reduceIte]
          rcases lt_or_gt_of_ne hjj₀ with hlt | hgt
          · have hle_j : dyadicSubdiv t.1 n (j + 1) ≤ dyadicSubdiv t.1 n j₀ :=
              P.dyadicSubdiv_mono_time t n (Nat.succ_le_of_lt hlt)
            have hm1 : s ∉ Icc 0 (dyadicSubdiv t.1 n (j + 1)) :=
              fun h ↦ not_lt.mpr (h.2.trans hle_j) hge_j₀
            have hm0 : s ∉ Icc 0 (dyadicSubdiv t.1 n j) :=
              fun h ↦ not_lt.mpr
                (h.2.trans ((P.dyadicSubdiv_mono_time t n (Nat.le_succ j)).trans hle_j)) hge_j₀
            simp [hm1, hm0]
          · have hge_j : dyadicSubdiv t.1 n (j₀ + 1) ≤ dyadicSubdiv t.1 n j :=
              P.dyadicSubdiv_mono_time t n (Nat.succ_le_of_lt hgt)
            have hm0 : s ∈ Icc 0 (dyadicSubdiv t.1 n j) := ⟨hs_icc.1, hlt_j₀1.le.trans hge_j⟩
            have hm1 : s ∈ Icc 0 (dyadicSubdiv t.1 n (j + 1)) :=
              ⟨hs_icc.1, hlt_j₀1.le.trans
                (hge_j.trans (P.dyadicSubdiv_mono_time t n (Nat.le_succ j)))⟩
            simp [hm1, hm0]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
      have hj₀_mem : j₀ ∈ Finset.range (2 ^ n) := Finset.mem_range.mpr hj₀_lt
      have hs_t : s ∈ Icc (0 : ℝ) t.1 := ⟨hs_icc.1, hst.le⟩
      simp [hj₀_mem, hs_t]
      ring
    · simp only [hst, ↓reduceIte]
      have hgt : t.1 < s := lt_of_le_of_ne (not_lt.mp hst) (Ne.symm hs_net)
      have hzero_term : ∀ j ∈ Finset.range (2 ^ n),
          k.dk (dyadicSubdiv t.1 n j) *
            ((Icc (0 : ℝ) (dyadicSubdiv t.1 n (j + 1))).indicator (fun _ ↦ (1 : ℝ)) s -
              (Icc (0 : ℝ) (dyadicSubdiv t.1 n j)).indicator (fun _ ↦ (1 : ℝ)) s) = 0 := by
        intro j hj
        have hj_lt : j < 2 ^ n := Finset.mem_range.mp hj
        have hle1 : dyadicSubdiv t.1 n (j + 1) ≤ t.1 := by
          calc dyadicSubdiv t.1 n (j + 1) ≤ dyadicSubdiv t.1 n (2 ^ n) :=
                P.dyadicSubdiv_mono_time t n (Nat.succ_le_of_lt hj_lt)
            _ = t.1 := by
              rw [dyadicSubdiv_def]
              simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
        have hm1 : s ∉ Icc 0 (dyadicSubdiv t.1 n (j + 1)) :=
          fun h ↦ not_lt.mpr (h.2.trans hle1) hgt
        have hm0 : s ∉ Icc 0 (dyadicSubdiv t.1 n j) :=
          fun h ↦ not_lt.mpr
            (h.2.trans ((P.dyadicSubdiv_mono_time t n (Nat.le_succ j)).trans hle1)) hgt
        simp [hm1, hm0]
      have hm_t : s ∉ Icc (0 : ℝ) t.1 := fun h ↦ not_lt.mpr h.2 hgt
      simp [Finset.sum_congr rfl hzero_term, hm_t]
  have hw_tend : Tendsto (fun n ↦ P.toTimeLp (w_n n)) atTop (𝓝 (P.toTimeLp w_inf)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_eq (n : ℕ) : ‖P.toTimeLp (w_n n) - P.toTimeLp w_inf‖ ^ 2 =
        ∫ s in Icc 0 P.T, P.bDeriv s * ((w_n n - w_inf).derivOp s) ^ 2 := by
      rw [← P.toTimeLp_sub, P.norm_sq_toTimeLp, cameronMartinNormSq_def, cameronMartinInner_def,
        P.integral_bMeasure]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [smul_eq_mul, sq]
    have hsq_tend : Tendsto
        (fun n ↦ ∫ s in Icc 0 P.T, P.bDeriv s * ((w_n n - w_inf).derivOp s) ^ 2)
        atTop (𝓝 0) := by
      have h0_eq : (𝓝 (0 : ℝ)) = 𝓝 (∫ _s in Icc 0 P.T, (0 : ℝ)) := by simp
      rw [h0_eq]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun s ↦ P.bDeriv s * (2 * M) ^ 2) ?_ ?_ ?_ ?_
      · intro n
        have hm_b : AEStronglyMeasurable P.bDeriv (volume.restrict (Icc 0 P.T)) :=
          P.continuousOn_bDeriv.aestronglyMeasurable measurableSet_Icc
        have hm_d : AEStronglyMeasurable (w_n n - w_inf).derivOp (volume.restrict (Icc 0 P.T)) := by
          have hb_ac_inv : volume.restrict (Icc 0 P.T) ≪ P.bMeasure := by
            rw [bMeasure_def]
            refine withDensity_absolutelyContinuous' P.aemeasurable_bDeriv.ennreal_ofReal ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact (ENNReal.ofReal_pos.mpr (P.bDeriv_pos hs)).ne'
          exact ((isMemL2ab_iff (P := P)).mp
            (w_n n - w_inf).isMemL2ab_derivOp).1.aestronglyMeasurable.mono_ac hb_ac_inv
        exact hm_b.mul (hm_d.pow 2)
      · exact ((P.continuousOn_bDeriv.integrableOn_Icc).mul_const ((2 * M) ^ 2))
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hD_null), hpointwise n] with s hs_icc hs_notD hpw
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.bDeriv_pos hs_icc), abs_sq, hpw hs_notD]
        refine mul_le_mul_of_nonneg_left ?_ (P.bDeriv_pos hs_icc).le
        split_ifs with hst
        · have hs0 : 0 ≤ s := hs_icc.1
          let j₀ := ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊
          have hj₀_lt : j₀ < 2 ^ n := by
            rw [Nat.floor_lt (mul_nonneg (div_nonneg hs0 ht_pos.le) (by positivity))]
            have h1 : s / t.1 < 1 := (div_lt_one ht_pos).mpr hst
            have h2 : (s / t.1) * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
              push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
            exact h2
          have hmem_j₀ := P.dyadicSubdiv_mem_timeInterval t n hj₀_lt.le
          have hbd1 := hM _ hmem_j₀
          have hbd2 := hM s hs_icc
          have habs : |k.dk (dyadicSubdiv t.1 n j₀) - k.dk s| ≤ 2 * M := by
            calc |k.dk (dyadicSubdiv t.1 n j₀) - k.dk s|
                ≤ |k.dk (dyadicSubdiv t.1 n j₀)| + |k.dk s| := abs_sub _ _
              _ ≤ M + M := add_le_add hbd1 hbd2
              _ = 2 * M := by ring
          exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
        · simp [sq_nonneg]
      · filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hD_null),
          ae_all_iff.mpr hpointwise] with s hs_icc hs_notD hpw
        have hs0 : 0 ≤ s := hs_icc.1
        have hdiff_tend : Tendsto (fun n ↦ (w_n n - w_inf).derivOp s) atTop (𝓝 0) := by
          simp_rw [fun n ↦ hpw n hs_notD]
          by_cases hst : s < t.1
          · simp only [hst, ↓reduceIte]
            have hs_notS : s ∉ S := fun h ↦ hs_notD (Or.inr (Or.inr (Finset.mem_coe.mpr h)))
            have hcont_s : ContinuousWithinAt k.dk (Icc 0 P.T \ ↑S) s := hcont s ⟨hs_icc, hs_notS⟩
            have hgrid_tend :
                Tendsto (fun n ↦ dyadicSubdiv t.1 n ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊) atTop (𝓝 s) := by
              rw [tendsto_iff_dist_tendsto_zero]
              refine squeeze_zero (g := fun n ↦ t.1 / (2 : ℝ) ^ n) (fun _ ↦ dist_nonneg)
                (fun n ↦ ?_) ?_
              · rw [Real.dist_eq, abs_of_nonpos]
                · rw [dyadicSubdiv_def]
                  have hfl : (s / t.1) * (2 : ℝ) ^ n - 1 <
                      (⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ : ℝ) := by
                    linarith [Nat.lt_floor_add_one ((s / t.1) * (2 : ℝ) ^ n)]
                  have hmul : (((s / t.1) * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n) * t.1 ≤
                      ((⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) * t.1 := by gcongr
                  have hsimp : (((s / t.1) * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n) * t.1 =
                      s - t.1 / (2 : ℝ) ^ n := by
                    rw [sub_div, sub_mul, mul_div_cancel_right₀ _ (pow_ne_zero n two_ne_zero),
                      div_mul_cancel₀ _ ht_pos.ne', one_div, inv_mul_eq_div]
                  linarith
                · rw [dyadicSubdiv_def]
                  have hfl : (⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ (s / t.1) * (2 : ℝ) ^ n :=
                    Nat.floor_le (mul_nonneg (div_nonneg hs0 ht_pos.le) (by positivity))
                  have hmul : ((⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) * t.1 ≤
                      (((s / t.1) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n) * t.1 := by gcongr
                  rw [mul_div_cancel_right₀ _ (pow_ne_zero n two_ne_zero),
                    div_mul_cancel₀ _ ht_pos.ne'] at hmul
                  linarith
              · simpa using tendsto_const_nhds.div_atTop
                  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
            have hdiff_mem : Icc 0 P.T \ ↑S ∈ 𝓝[Icc 0 P.T] s := by
              rw [Set.sdiff_eq]
              exact inter_mem_nhdsWithin _
                (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hs_notS)
            have hgrid_within : Tendsto
                (fun n ↦ dyadicSubdiv t.1 n ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊)
                atTop (𝓝[Icc 0 P.T] s) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgrid_tend
                (Eventually.of_forall fun n ↦ ?_)
              have hj₀_lt : ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊ < 2 ^ n := by
                rw [Nat.floor_lt (mul_nonneg (div_nonneg hs0 ht_pos.le) (by positivity))]
                have h1 : s / t.1 < 1 := (div_lt_one ht_pos).mpr hst
                have h2 : (s / t.1) * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
                  push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
                exact h2
              exact P.dyadicSubdiv_mem_timeInterval t n hj₀_lt.le
            have hgrid_within_s : Tendsto
                (fun n ↦ dyadicSubdiv t.1 n ⌊(s / t.1) * (2 : ℝ) ^ n⌋₊)
                atTop (𝓝[Icc 0 P.T \ ↑S] s) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgrid_tend
                (hgrid_within.eventually hdiff_mem)
            simpa [sub_self] using
              (hcont_s.tendsto.comp hgrid_within_s).sub (tendsto_const_nhds (x := k.dk s))
          · simp only [hst, ↓reduceIte]
            exact tendsto_const_nhds
        simpa using tendsto_const_nhds.mul (hdiff_tend.pow 2)
    have hnorm_sq : Tendsto (fun n ↦ ‖P.toTimeLp (w_n n) - P.toTimeLp w_inf‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hsq_eq]; exact hsq_tend
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  -- Pass from `Lp` convergence to convergence in measure and equate with `tendsto_rsSum`
  have hwi_tend : Tendsto
      (fun n ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n)) :
        Lp ℝ 2 canonicalWienerMeasure))
      atTop (𝓝 (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w_inf))) :=
    (hB.wienerIntegralL2 P.bEndNNReal).continuous.tendsto _ |>.comp hw_tend
  have hsum_tend_prob : TendstoInMeasure canonicalWienerMeasure
      (fun n ω ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n))) ω + d_n n)
      atTop
      (fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w_inf)) ω +
        P.cameronMartinInner w_inf (CameronMartinSpace.driftElem P)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hwi_m := (tendstoInMeasure_iff_norm.mp (tendstoInMeasure_of_tendsto_Lp hwi_tend))
      (ε / 2) (half_pos hε)
    have hconst : ∀ᶠ n in atTop,
        ‖d_n n - P.cameronMartinInner w_inf (CameronMartinSpace.driftElem P)‖ < ε / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hd_tend).eventually
        (Iio_mem_nhds (half_pos hε))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
      hwi_m (Eventually.of_forall fun _ ↦ by simp) ?_
    filter_upwards [hconst] with n hn
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt; push Not at hlt
    have htr : ‖((hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n))) ω + d_n n) -
        ((hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w_inf)) ω +
          P.cameronMartinInner w_inf (CameronMartinSpace.driftElem P))‖ < ε := by
      calc ‖((hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n))) ω + d_n n) -
              ((hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w_inf)) ω +
                P.cameronMartinInner w_inf (CameronMartinSpace.driftElem P))‖
          = ‖((hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n))) ω -
                (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w_inf)) ω) +
              (d_n n - P.cameronMartinInner w_inf (CameronMartinSpace.driftElem P))‖ := by
            congr 1; ring
        _ ≤ ‖(hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n))) ω -
                (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w_inf)) ω‖ +
              ‖d_n n - P.cameronMartinInner w_inf (CameronMartinSpace.driftElem P)‖ :=
            norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hlt hn
        _ = ε := add_halves ε
    exact not_le_of_gt htr hω
  have hrs_meas (n : ℕ) : Measurable (fun ω ↦ P.rsSum k.dk (P.gbmpFromWiener ω) t.1 n) := by
    simp_rw [P.rsSum_def]
    refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
    exact ((PathSpace.measurable_extendReal _).comp P.measurable_gbmpFromWiener).sub
      ((PathSpace.measurable_extendReal _).comp P.measurable_gbmpFromWiener)
  have hrs_tend_prob : TendstoInMeasure canonicalWienerMeasure
      (fun n ω ↦ P.rsSum k.dk (P.gbmpFromWiener ω) t.1 n)
      atTop
      (fun ω ↦ PathSpace.eval t (P.gaussianPath k (P.gbmpFromWiener ω))) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hrs_meas n).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [P.eval_gaussianPath]
        exact P.tendsto_rsSum hbv (P.gbmpFromWiener ω) t.2)
  have hrs_tend_prob' : TendstoInMeasure canonicalWienerMeasure
      (fun n ω ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (w_n n))) ω + d_n n)
      atTop
      (fun ω ↦ PathSpace.eval t (P.gaussianPath k (P.gbmpFromWiener ω))) :=
    hrs_tend_prob.congr' (Eventually.of_forall hrs_ae) EventuallyEq.rfl
  exact tendstoInMeasure_ae_unique hrs_tend_prob' hsum_tend_prob

/-- Almost-everywhere PWZ representation `\mathcal{Z}_k(x, t) = (k ⊙ Φ_t, x)^~`
(`\eqref{eq:g-process}`, `main.tex` line 402) under `gbmpMeasure`. -/
theorem eval_gaussianPath_eq_pwzIntegral_ae (k : P.CameronMartinStar) (t : P.TimeInterval) :
    ∀ᵐ x ∂P.gbmpMeasure,
      PathSpace.eval t (P.gaussianPath k x) =
        P.pwzIntegral (P.hadamardProd k.toCM (P.stepStar t)) x := by
  change ∀ᵐ x ∂P.gbmpMeasure,
    (PathSpace.eval t ∘ P.gaussianPath k) x =
      P.pwzIntegral (P.hadamardProd k.toCM (P.stepStar t)) x
  rw [gbmpMeasure_def, ae_map_iff P.measurable_gbmpFromWiener.aemeasurable
    (measurableSet_eq_fun
      ((PathSpace.measurable_eval t).comp (P.measurable_gaussianPath k))
      (P.measurable_pwzIntegral _))]
  refine (P.eval_gaussianPath_gbmpFromWiener_ae k t).mp ?_
  filter_upwards [P.pwzIntegral_gbmpFromWiener_ae (P.hadamardProd k.toCM (P.stepStar t))]
    with ω h2 h1
  exact h1.trans h2.symm

/-! ### 3. Mean `\gamma_k`, variance `\beta_k`, covariance, and Gaussian process property -/

/-- Mean function `\gamma_k(t) = \int_0^t Dk(u)\,da(u)` of `\mathcal{Z}_k` (`main.tex` line 406). -/
noncomputable def meanFunc (k : P.CameronMartinStar) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, k.dk u * deriv P.a u

/-- Variance function `\beta_k(t) = \int_0^t (Dk(u))^2\,db(u)` of `\mathcal{Z}_k`
(`main.tex` line 408). -/
noncomputable def varFunc (k : P.CameronMartinStar) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (k.dk u) ^ 2 * P.bDeriv u

theorem meanFunc_eq_cameronMartinInner (k : P.CameronMartinStar) (t : P.TimeInterval) :
    P.meanFunc k t.1 =
      P.cameronMartinInner (P.hadamardProd k.toCM (P.stepStar t))
        (CameronMartinSpace.driftElem P) := by
  rw [meanFunc, P.driftInner_hadamardProd, intervalIntegral.integral_of_le t.2.1,
    ← integral_Icc_eq_integral_Ioc]
  have hsub : Icc (0 : ℝ) t.1 ⊆ Icc 0 P.T := Icc_subset_Icc_right t.2.2
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  have hae_k := (ae_restrict_iff' measurableSet_Icc).mp k.dk_ae_eq_derivOp
  filter_upwards [hae_k] with s hs_k
  by_cases hsT : s ∈ Icc 0 P.T
  · rw [indicator_of_mem hsT, ← hs_k hsT, P.dk_stepStar]
    by_cases hst : s ∈ Icc (0 : ℝ) t.1
    · simp [hst, mul_comm]
    · simp [hst]
  · have hs_not_t : s ∉ Icc (0 : ℝ) t.1 := fun h ↦ hsT (hsub h)
    simp [hsT, hs_not_t]

theorem varFunc_min_eq_cameronMartinInner (k : P.CameronMartinStar) (s t : P.TimeInterval) :
    P.varFunc k (min s.1 t.1) =
      P.cameronMartinInner (P.hadamardProd k.toCM (P.stepStar s))
        (P.hadamardProd k.toCM (P.stepStar t)) := by
  have hmin0 : 0 ≤ min s.1 t.1 := le_min s.2.1 t.2.1
  have hminT : min s.1 t.1 ≤ P.T := (min_le_left _ _).trans s.2.2
  rw [varFunc, cameronMartinInner_def, P.integral_bMeasure,
    intervalIntegral.integral_of_le hmin0, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  have hae1 := (ae_restrict_iff' measurableSet_Icc).mp
    (P.derivOp_hadamardProd_ae_eq k.toCM (P.stepStar s))
  have hae2 := (ae_restrict_iff' measurableSet_Icc).mp
    (P.derivOp_hadamardProd_ae_eq k.toCM (P.stepStar t))
  have hae_k := (ae_restrict_iff' measurableSet_Icc).mp k.dk_ae_eq_derivOp
  filter_upwards [hae1, hae2, hae_k] with u hu1 hu2 huk
  by_cases huT : u ∈ Icc 0 P.T
  · rw [indicator_of_mem huT]
    change (Icc (0 : ℝ) (min s.1 t.1)).indicator (fun r ↦ (k.dk r) ^ 2 * P.bDeriv r) u =
      P.bDeriv u * ((P.hadamardProd k.toCM (P.stepStar s)).derivOp u *
        (P.hadamardProd k.toCM (P.stepStar t)).derivOp u)
    rw [hu1 huT, hu2 huT, ← huk huT, P.dk_stepStar, P.dk_stepStar]
    by_cases hu_min : u ∈ Icc (0 : ℝ) (min s.1 t.1)
    · have hus : u ∈ Icc (0 : ℝ) s.1 := ⟨hu_min.1, hu_min.2.trans (min_le_left _ _)⟩
      have hut : u ∈ Icc (0 : ℝ) t.1 := ⟨hu_min.1, hu_min.2.trans (min_le_right _ _)⟩
      simp [hu_min, hus, hut]; ring
    · have hnot : ¬ (u ∈ Icc (0 : ℝ) s.1 ∧ u ∈ Icc (0 : ℝ) t.1) := by
        rintro ⟨hs', ht'⟩
        exact hu_min ⟨hs'.1, le_min hs'.2 ht'.2⟩
      by_cases hus : u ∈ Icc (0 : ℝ) s.1
      · have hut : u ∉ Icc (0 : ℝ) t.1 := fun h ↦ hnot ⟨hus, h⟩
        simp [hu_min, hus, hut]
      · simp [hu_min, hus]
  · have hu_min : u ∉ Icc (0 : ℝ) (min s.1 t.1) := fun h ↦ huT ⟨h.1, h.2.trans hminT⟩
    simp [huT, hu_min]

theorem varFunc_eq_cameronMartinNormSq (k : P.CameronMartinStar) (t : P.TimeInterval) :
    P.varFunc k t.1 = P.cameronMartinNormSq (P.hadamardProd k.toCM (P.stepStar t)) := by
  have h := P.varFunc_min_eq_cameronMartinInner k t t
  rwa [min_self, cameronMartinInner_self] at h

theorem varFunc_nonneg (k : P.CameronMartinStar) (t : P.TimeInterval) :
    0 ≤ P.varFunc k t.1 := by
  rw [P.varFunc_eq_cameronMartinNormSq]
  exact P.cameronMartinNormSq_nonneg _

/-- One-dimensional Gaussian marginals
`\mathcal{Z}_k(\cdot, t) ~ \mathcal{N}(\gamma_k(t), \beta_k(t))` under `gbmpMeasure`
(`main.tex` lines 406--424). -/
theorem hasLaw_eval_gaussianPath (k : P.CameronMartinStar) (t : P.TimeInterval) :
    HasLaw (fun x : PathSpace P ↦ PathSpace.eval t (P.gaussianPath k x))
      (gaussianReal (P.meanFunc k t.1) (Real.toNNReal (P.varFunc k t.1)))
      P.gbmpMeasure := by
  have hnn : Real.toNNReal (P.varFunc k t.1) =
      ‖P.toTimeLp (P.hadamardProd k.toCM (P.stepStar t))‖₊ ^ 2 := by
    ext
    rw [Real.coe_toNNReal _ (P.varFunc_nonneg k t), NNReal.coe_pow, coe_nnNorm,
      P.norm_sq_toTimeLp, ← P.varFunc_eq_cameronMartinNormSq]
  rw [hnn, P.meanFunc_eq_cameronMartinInner]
  have hpwz := P.hasLaw_pwzIntegral_gbmpMeasure (P.hadamardProd k.toCM (P.stepStar t))
  refine ⟨((PathSpace.measurable_eval t).comp (P.measurable_gaussianPath k)).aemeasurable, ?_⟩
  rw [Measure.map_congr (P.eval_gaussianPath_eq_pwzIntegral_ae k t), hpwz.map_eq]

/-- Mean formula `E_x[\mathcal{Z}_k(x, t)] = \gamma_k(t)` (`main.tex` line 413). -/
theorem integral_eval_gaussianPath (k : P.CameronMartinStar) (t : P.TimeInterval) :
    ∫ x, PathSpace.eval t (P.gaussianPath k x) ∂P.gbmpMeasure = P.meanFunc k t.1 := by
  rw [(P.hasLaw_eval_gaussianPath k t).integral_eq, integral_id_gaussianReal]

/-- Covariance formula
`Cov(\mathcal{Z}_k(\cdot, s), \mathcal{Z}_k(\cdot, t)) = \beta_k(\min(s, t))`
(`main.tex` lines 420--423). -/
theorem covariance_eval_gaussianPath (k : P.CameronMartinStar) (s t : P.TimeInterval) :
    cov[fun x ↦ PathSpace.eval s (P.gaussianPath k x),
      fun x ↦ PathSpace.eval t (P.gaussianPath k x); P.gbmpMeasure] =
      P.varFunc k (min s.1 t.1) := by
  let hB := isPreBrownianReal_wienerCoord
  let fs := P.toTimeLp (P.hadamardProd k.toCM (P.stepStar s))
  let ft := P.toTimeLp (P.hadamardProd k.toCM (P.stepStar t))
  have hmeas_s : Measurable (fun x : PathSpace P ↦ PathSpace.eval s (P.gaussianPath k x)) :=
    (PathSpace.measurable_eval s).comp (P.measurable_gaussianPath k)
  have hmeas_t : Measurable (fun x : PathSpace P ↦ PathSpace.eval t (P.gaussianPath k x)) :=
    (PathSpace.measurable_eval t).comp (P.measurable_gaussianPath k)
  rw [gbmpMeasure_def, covariance_map hmeas_s.aestronglyMeasurable hmeas_t.aestronglyMeasurable
    P.measurable_gbmpFromWiener.aemeasurable]
  have hae_s :
      ((fun x ↦ PathSpace.eval s (P.gaussianPath k x)) ∘ P.gbmpFromWiener)
        =ᵐ[canonicalWienerMeasure]
      fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal fs) ω + P.meanFunc k s.1 := by
    filter_upwards [P.eval_gaussianPath_gbmpFromWiener_ae k s] with ω hω
    change PathSpace.eval s (P.gaussianPath k (P.gbmpFromWiener ω)) = _
    rw [hω, P.meanFunc_eq_cameronMartinInner]
  have hae_t :
      ((fun x ↦ PathSpace.eval t (P.gaussianPath k x)) ∘ P.gbmpFromWiener)
        =ᵐ[canonicalWienerMeasure]
      fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal ft) ω + P.meanFunc k t.1 := by
    filter_upwards [P.eval_gaussianPath_gbmpFromWiener_ae k t] with ω hω
    change PathSpace.eval t (P.gaussianPath k (P.gbmpFromWiener ω)) = _
    rw [hω, P.meanFunc_eq_cameronMartinInner]
  have hcov_ae :
      cov[(fun x ↦ PathSpace.eval s (P.gaussianPath k x)) ∘ P.gbmpFromWiener,
        (fun x ↦ PathSpace.eval t (P.gaussianPath k x)) ∘ P.gbmpFromWiener;
        canonicalWienerMeasure] =
      cov[fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal fs) ω + P.meanFunc k s.1,
        fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal ft) ω + P.meanFunc k t.1;
        canonicalWienerMeasure] := by
    simp only [covariance]
    rw [integral_congr_ae hae_s, integral_congr_ae hae_t]
    refine integral_congr_ae ?_
    filter_upwards [hae_s, hae_t] with ω h1 h2
    rw [h1, h2]
  rw [hcov_ae,
    covariance_add_const_left ((Lp.memLp _).integrable one_le_two) (P.meanFunc k s.1),
    covariance_add_const_right ((Lp.memLp _).integrable one_le_two) (P.meanFunc k t.1),
    hB.covariance_wienerIntegralL2 P.bEndNNReal fs ft, P.inner_toTimeLp,
    P.varFunc_min_eq_cameronMartinInner]

/-- Remark 2.1(ii) (`main.tex` lines 409 and 466--468): `\mathcal{Z}_k` is a Gaussian process on
`C_{a,b}[0, T]` with mean `\gamma_k` and covariance `\beta_k(\min(s, t))`. -/
theorem isGaussianProcess_eval_gaussianPath (k : P.CameronMartinStar) :
    IsGaussianProcess
      (fun (t : P.TimeInterval) (x : PathSpace P) ↦ PathSpace.eval t (P.gaussianPath k x))
      P.gbmpMeasure := by
  let hB := isPreBrownianReal_wienerCoord
  refine ⟨fun I ↦ ?_⟩
  have hmeas_I : Measurable
      (fun x : PathSpace P ↦ I.restrict (fun t ↦ PathSpace.eval t (P.gaussianPath k x))) :=
    measurable_pi_iff.mpr fun i ↦ (PathSpace.measurable_eval i.1).comp (P.measurable_gaussianPath k)
  let f_I (i : I) : Lp ℝ 2 (timeMeasure P.bEndNNReal) :=
    P.toTimeLp (P.hadamardProd k.toCM (P.stepStar i.1))
  let Y (ω : C(ℝ≥0, ℝ)) (i : I) : ℝ :=
    (hB.wienerIntegralL2 P.bEndNNReal (f_I i)) ω + P.meanFunc k i.1.1
  have hae_vec :
      (fun x : PathSpace P ↦ I.restrict (fun t ↦ PathSpace.eval t (P.gaussianPath k x))) ∘
        P.gbmpFromWiener =ᵐ[canonicalWienerMeasure] Y := by
    have hall : ∀ᵐ ω ∂canonicalWienerMeasure, ∀ i : I,
        PathSpace.eval i.1 (P.gaussianPath k (P.gbmpFromWiener ω)) = Y ω i := by
      rw [ae_all_iff]
      intro i
      filter_upwards [P.eval_gaussianPath_gbmpFromWiener_ae k i.1] with ω hω
      simp only [Y, f_I]
      rw [hω, P.meanFunc_eq_cameronMartinInner]
    filter_upwards [hall] with ω hω
    ext i
    exact hω i
  have haemeas_Y : AEMeasurable Y canonicalWienerMeasure :=
    aemeasurable_pi_iff.mpr fun i ↦ ((Lp.stronglyMeasurable _).aemeasurable).add_const _
  refine ⟨hmeas_I.aemeasurable, ?_⟩
  rw [gbmpMeasure_def, Measure.map_map hmeas_I P.measurable_gbmpFromWiener,
    Measure.map_congr hae_vec]
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  let c : I → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_decomp (v : I → ℝ) : L v = ∑ i : I, c i * v i := by
    have hv : v = ∑ i : I, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let h_Lp : Lp ℝ 2 (timeMeasure P.bEndNNReal) := ∑ i : I, c i • f_I i
  let μ_L : ℝ := ∑ i : I, c i * P.meanFunc k i.1.1
  refine ⟨μ_L, ‖h_Lp‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas_Y]
  have hae_LY : L ∘ Y =ᵐ[canonicalWienerMeasure]
      fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal h_Lp) ω + μ_L := by
    have hlin : hB.wienerIntegralL2 P.bEndNNReal h_Lp =
        ∑ i : I, c i • hB.wienerIntegralL2 P.bEndNNReal (f_I i) := by
      simp [h_Lp, map_sum, map_smul]
    rw [hlin]
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
      (fun i : I ↦ c i • hB.wienerIntegralL2 P.bEndNNReal (f_I i))
    have hcoe_terms : ∀ᵐ ω ∂canonicalWienerMeasure, ∀ i : I,
        (c i • hB.wienerIntegralL2 P.bEndNNReal (f_I i) :
          Lp ℝ 2 canonicalWienerMeasure) ω =
        c i * (hB.wienerIntegralL2 P.bEndNNReal (f_I i)) ω := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (c i) (hB.wienerIntegralL2 P.bEndNNReal (f_I i))] with ω h1
      rw [h1, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
    simp only [Function.comp_apply, hL_decomp, Y, μ_L]
    rw [hsum, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hterms i, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Measure.map_congr hae_LY]
  have hlaw : HasLaw
      (fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal h_Lp) ω + μ_L)
      (gaussianReal μ_L (‖h_Lp‖₊ ^ 2)) canonicalWienerMeasure := by
    refine ⟨((Lp.stronglyMeasurable _).aemeasurable).add_const μ_L, ?_⟩
    have hmap_eq : canonicalWienerMeasure.map
        (fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal h_Lp) ω + μ_L) =
        (canonicalWienerMeasure.map
          (hB.wienerIntegralL2 P.bEndNNReal h_Lp)).map (· + μ_L) :=
      (Measure.map_map (measurable_id.add_const μ_L) (Lp.stronglyMeasurable _).measurable).symm
    rw [hmap_eq, (hB.hasLaw_wienerIntegralL2 P.bEndNNReal h_Lp).map_eq,
      gaussianReal_map_add_const, zero_add]
  exact hlaw.map_eq

/-! ### 4. PWZ composition law `(w, \mathcal{Z}_k(x, ·))^~ = (w ⊙ k, x)^~` (`\eqref{eq:Z-bsic-p}`)
-/

private theorem hadamardProd_stepCM_eq (k : P.CameronMartinStar) (t : P.TimeInterval) :
    P.hadamardProd (P.stepCM t) k = P.hadamardProd k.toCM (P.stepStar t) := by
  ext τ
  rw [P.eval_hadamardProd, P.eval_hadamardProd]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc 0 τ.1 ⊆ Icc 0 P.T := by
    rw [uIoc_of_le τ.2.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right τ.2.2)
  have hae_step := (ae_restrict_iff' measurableSet_Icc).mp (P.stepStar t).dk_ae_eq_derivOp
  have hae_k := (ae_restrict_iff' measurableSet_Icc).mp k.dk_ae_eq_derivOp
  filter_upwards [hae_step, hae_k] with s hstep hk hs_mem
  rw [← P.toCM_stepStar t, ← hstep (hsub hs_mem), P.dk_stepStar, ← hk (hsub hs_mem)]
  ring

theorem basisStieltjesIntegral_gaussianPath_ae (j : ℕ) (k : P.CameronMartinStar) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.basisStieltjesIntegral j (P.gaussianPath k x) =
        P.pwzIntegral (P.hadamardProd (P.haarBasis j) k) x := by
  simp_rw [P.basisStieltjesIntegral_def]
  split_ifs with hj0
  · subst hj0
    filter_upwards [P.eval_gaussianPath_eq_pwzIntegral_ae k P.endTime,
      P.pwzIntegral_smul_ae (Real.sqrt (P.b P.T))⁻¹
        (P.hadamardProd (P.stepCM P.endTime) k)] with x heval hsmul
    rw [heval, ← P.hadamardProd_stepCM_eq k P.endTime, ← hsmul, ← P.hadamardProd_smul_left,
      ← P.haarBasis_zero]
  · set m := Nat.log 2 j
    set c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
    filter_upwards [P.eval_gaussianPath_eq_pwzIntegral_ae k (P.haarMidTime j),
      P.eval_gaussianPath_eq_pwzIntegral_ae k (P.haarLeftTime j),
      P.eval_gaussianPath_eq_pwzIntegral_ae k (P.haarRightTime j),
      P.pwzIntegral_add_ae
        (P.hadamardProd (P.stepCM (P.haarMidTime j)) k)
        ((-1 : ℝ) • P.hadamardProd (P.stepCM (P.haarLeftTime j)) k),
      P.pwzIntegral_smul_ae (-1 : ℝ) (P.hadamardProd (P.stepCM (P.haarLeftTime j)) k),
      P.pwzIntegral_add_ae
        (P.hadamardProd (P.stepCM (P.haarRightTime j)) k)
        ((-1 : ℝ) • P.hadamardProd (P.stepCM (P.haarMidTime j)) k),
      P.pwzIntegral_smul_ae (-1 : ℝ) (P.hadamardProd (P.stepCM (P.haarMidTime j)) k),
      P.pwzIntegral_smul_ae c
        (P.hadamardProd (P.stepCM (P.haarMidTime j) - P.stepCM (P.haarLeftTime j)) k),
      P.pwzIntegral_smul_ae c
        (P.hadamardProd (P.stepCM (P.haarRightTime j) - P.stepCM (P.haarMidTime j)) k),
      P.pwzIntegral_add_ae
        (P.hadamardProd (c • (P.stepCM (P.haarMidTime j) - P.stepCM (P.haarLeftTime j))) k)
        ((-1 : ℝ) •
          P.hadamardProd (c • (P.stepCM (P.haarRightTime j) - P.stepCM (P.haarMidTime j))) k),
      P.pwzIntegral_smul_ae (-1 : ℝ)
        (P.hadamardProd (c • (P.stepCM (P.haarRightTime j) - P.stepCM (P.haarMidTime j))) k)]
      with x hm hl hr hsub1 hneg1 hsub2 hneg2 hsm1 hsm2 htot hnegtot
    rw [hm, hl, hr, ← P.hadamardProd_stepCM_eq k (P.haarMidTime j),
      ← P.hadamardProd_stepCM_eq k (P.haarLeftTime j),
      ← P.hadamardProd_stepCM_eq k (P.haarRightTime j)]
    have hdiff1 : P.hadamardProd (P.stepCM (P.haarMidTime j)) k +
        (-1 : ℝ) • P.hadamardProd (P.stepCM (P.haarLeftTime j)) k =
        P.hadamardProd (P.stepCM (P.haarMidTime j) - P.stepCM (P.haarLeftTime j)) k := by
      rw [← P.hadamardProd_smul_left (-1 : ℝ), ← P.hadamardProd_add_left,
        neg_one_smul, ← sub_eq_add_neg]
    have hdiff2 : P.hadamardProd (P.stepCM (P.haarRightTime j)) k +
        (-1 : ℝ) • P.hadamardProd (P.stepCM (P.haarMidTime j)) k =
        P.hadamardProd (P.stepCM (P.haarRightTime j) - P.stepCM (P.haarMidTime j)) k := by
      rw [← P.hadamardProd_smul_left (-1 : ℝ), ← P.hadamardProd_add_left,
        neg_one_smul, ← sub_eq_add_neg]
    have h1 : P.pwzIntegral (P.hadamardProd (P.stepCM (P.haarMidTime j)) k) x -
        P.pwzIntegral (P.hadamardProd (P.stepCM (P.haarLeftTime j)) k) x =
        P.pwzIntegral
          (P.hadamardProd (P.stepCM (P.haarMidTime j) - P.stepCM (P.haarLeftTime j)) k) x := by
      rw [← hdiff1, hsub1, hneg1]; ring
    have h2 : P.pwzIntegral (P.hadamardProd (P.stepCM (P.haarRightTime j)) k) x -
        P.pwzIntegral (P.hadamardProd (P.stepCM (P.haarMidTime j)) k) x =
        P.pwzIntegral
          (P.hadamardProd (P.stepCM (P.haarRightTime j) - P.stepCM (P.haarMidTime j)) k) x := by
      rw [← hdiff2, hsub2, hneg2]; ring
    rw [h1, h2, ← hsm1, ← hsm2, ← P.hadamardProd_smul_left, ← P.hadamardProd_smul_left]
    have htot_eq :
        P.hadamardProd (c • (P.stepCM (P.haarMidTime j) - P.stepCM (P.haarLeftTime j))) k +
          (-1 : ℝ) •
            P.hadamardProd (c • (P.stepCM (P.haarRightTime j) - P.stepCM (P.haarMidTime j))) k =
        P.hadamardProd (P.haarBasis j) k := by
      rw [← P.hadamardProd_smul_left (-1 : ℝ), ← P.hadamardProd_add_left,
        neg_one_smul, ← sub_eq_add_neg, P.haarBasis_ne_zero hj0]
    rw [← htot_eq, htot, hnegtot]
    ring

theorem pwzPartialSum_gaussianPath_ae (w : P.CameronMartinSpace)
    (k : P.CameronMartinStar) (n : ℕ) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.pwzPartialSum w n (P.gaussianPath k x) =
        P.pwzIntegral
          (P.hadamardProd
            (∑ j ∈ Finset.range n, P.cameronMartinInner w (P.haarBasis j) • P.haarBasis j) k)
          x := by
  induction n with
  | zero =>
    have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by ext t; simp
    filter_upwards [P.pwzIntegral_smul_ae (0 : ℝ) 0] with x hx
    simp only [P.pwzPartialSum_def, Finset.range_zero, Finset.sum_empty]
    rw [P.hadamardProd_zero_left, hz, hx, zero_mul]
  | succ m ih =>
    let S_m := ∑ j ∈ Finset.range m, P.cameronMartinInner w (P.haarBasis j) • P.haarBasis j
    let term_m := P.cameronMartinInner w (P.haarBasis m) • P.haarBasis m
    filter_upwards [ih, P.basisStieltjesIntegral_gaussianPath_ae m k,
      P.pwzIntegral_smul_ae (P.cameronMartinInner w (P.haarBasis m))
        (P.hadamardProd (P.haarBasis m) k),
      P.pwzIntegral_add_ae (P.hadamardProd S_m k) (P.hadamardProd term_m k)]
      with x h1 h2 h3 h4
    rw [P.pwzPartialSum_def, Finset.sum_range_succ, ← P.pwzPartialSum_def w m (P.gaussianPath k x),
      h1, h2, ← h3, ← P.hadamardProd_smul_left, ← h4, ← P.hadamardProd_add_left]
    simp only [S_m, term_m, Finset.sum_range_succ]

/-- `L^2(gbmpMeasure)` convergence of the PWZ partial sums `pwzPartialSum w n (\mathcal{Z}_k(x, ·))`
to `(w ⊙ k, x)^~` (`\eqref{eq:Z-bsic-p}`, `main.tex` line 442). -/
theorem tendsto_eLpNorm_pwzPartialSum_gaussianPath (w : P.CameronMartinSpace)
    (k : P.CameronMartinStar) :
    Tendsto
      (fun n ↦ eLpNorm
        (fun x ↦ P.pwzPartialSum w n (P.gaussianPath k x) -
          P.pwzIntegral (P.hadamardProd w k) x)
        2 P.gbmpMeasure)
      atTop (𝓝 0) := by
  let hB := isPreBrownianReal_wienerCoord
  obtain ⟨M, hM0, hM⟩ := P.exists_bound_of_isPiecewiseContBVOn k.hdk
  let S (n : ℕ) : P.CameronMartinSpace :=
    ∑ j ∈ Finset.range n, P.cameronMartinInner w (P.haarBasis j) • P.haarBasis j
  have hS_toLp (n : ℕ) : P.toTimeLp (S n) =
      ∑ j ∈ Finset.range n, ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j := by
    dsimp only [S]
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by ext t; simp
      rw [hz, P.toTimeLp_smul, zero_smul]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, P.toTimeLp_add, ih,
        P.toTimeLp_smul, P.toTimeLp_haarBasis, ← P.toTimeLp_haarBasis m, P.inner_toTimeLp]
  have hhad_tend : Tendsto (fun n ↦ P.toTimeLp (P.hadamardProd (S n) k)) atTop
      (𝓝 (P.toTimeLp (P.hadamardProd w k))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_bound (n : ℕ) :
        ‖P.toTimeLp (P.hadamardProd (S n) k) - P.toTimeLp (P.hadamardProd w k)‖ ≤
          M * ‖P.toTimeLp (S n) - P.toTimeLp w‖ := by
      have hsq : ‖P.toTimeLp (P.hadamardProd (S n) k) - P.toTimeLp (P.hadamardProd w k)‖ ^ 2 ≤
          (M * ‖P.toTimeLp (S n) - P.toTimeLp w‖) ^ 2 := by
        have hsub_had : P.hadamardProd (S n) k - P.hadamardProd w k =
            P.hadamardProd (S n - w) k := by
          rw [sub_eq_add_neg, ← neg_one_smul ℝ (P.hadamardProd w k),
            ← P.hadamardProd_smul_left (-1 : ℝ) w k,
            ← P.hadamardProd_add_left, neg_one_smul, ← sub_eq_add_neg]
        rw [← P.toTimeLp_sub, hsub_had, P.norm_sq_toTimeLp, P.cameronMartinNormSq_hadamardProd,
          mul_pow, ← P.toTimeLp_sub, P.norm_sq_toTimeLp, cameronMartinNormSq_def,
          cameronMartinInner_def, ← integral_const_mul]
        have hint_lhs : Integrable
            (fun t ↦ (S n - w).derivOp t ^ 2 * k.dk t ^ 2) P.bMeasure := by
          have hmem := ((isMemL2ab_iff (P := P)).mp
            (P.isMemL2ab_derivOp_mul_dk (S n - w) k)).1
          simpa only [mul_pow] using hmem.integrable_sq
        have hint_rhs : Integrable
            (fun t ↦ M ^ 2 * ((S n - w).derivOp t * (S n - w).derivOp t)) P.bMeasure := by
          have hmem := ((isMemL2ab_iff (P := P)).mp (S n - w).isMemL2ab_derivOp).1
          exact (hmem.integrable_sq.const_mul (M ^ 2)).congr
            (Eventually.of_forall fun _ ↦ by simp [sq])
        refine integral_mono_ae hint_lhs hint_rhs ?_
        have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
          rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
        filter_upwards [hb_ac.ae_le (ae_restrict_mem measurableSet_Icc)] with s hs_icc
        have hM_sq : k.dk s ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM s hs_icc) 2
        nlinarith [sq_nonneg ((S n - w).derivOp s)]
      exact le_of_sq_le_sq hsq (mul_nonneg hM0 (norm_nonneg _))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_bound ?_
    have hproj := tendsto_iff_norm_sub_tendsto_zero.mp (P.tendsto_haarTimeProj (P.toTimeLp w))
    simp_rw [hS_toLp]
    simpa [← P.toTimeLp_sub] using hproj.const_mul M
  -- Compare `eLpNorm` under `gbmpMeasure` via `gbmpFromWiener`
  have heLp_eq (n : ℕ) :
      eLpNorm
        (fun x ↦ P.pwzPartialSum w n (P.gaussianPath k x) -
          P.pwzIntegral (P.hadamardProd w k) x)
        2 P.gbmpMeasure =
      ENNReal.ofReal
        ‖(hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd (S n) k))) -
          (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd w k))) +
          Lp.const 2 canonicalWienerMeasure
            (P.cameronMartinInner (P.hadamardProd (S n) k) (CameronMartinSpace.driftElem P) -
              P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P))‖ := by
    have hmeas_diff : Measurable
        (fun x ↦ P.pwzPartialSum w n (P.gaussianPath k x) -
          P.pwzIntegral (P.hadamardProd w k) x) :=
      ((P.measurable_pwzPartialSum w n).comp (P.measurable_gaussianPath k)).sub
        (P.measurable_pwzIntegral _)
    rw [gbmpMeasure_def,
      eLpNorm_map_measure hmeas_diff.aestronglyMeasurable P.measurable_gbmpFromWiener.aemeasurable]
    let wi_diff : Lp ℝ 2 canonicalWienerMeasure :=
      (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd (S n) k))) -
        (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd w k))) +
        Lp.const 2 canonicalWienerMeasure
          (P.cameronMartinInner (P.hadamardProd (S n) k) (CameronMartinSpace.driftElem P) -
            P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P))
    have hae_comp :
        ((fun x ↦ P.pwzPartialSum w n (P.gaussianPath k x) -
          P.pwzIntegral (P.hadamardProd w k) x) ∘ P.gbmpFromWiener) =ᵐ[canonicalWienerMeasure]
        (wi_diff : C(ℝ≥0, ℝ) → ℝ) := by
      have hae_ps : ∀ᵐ ω ∂canonicalWienerMeasure,
          P.pwzPartialSum w n (P.gaussianPath k (P.gbmpFromWiener ω)) =
            P.pwzIntegral (P.hadamardProd (S n) k) (P.gbmpFromWiener ω) := by
        have hpred : ∀ᵐ x ∂P.gbmpMeasure,
            (P.pwzPartialSum w n ∘ P.gaussianPath k) x =
              P.pwzIntegral (P.hadamardProd (S n) k) x :=
          P.pwzPartialSum_gaussianPath_ae w k n
        rw [gbmpMeasure_def, ae_map_iff P.measurable_gbmpFromWiener.aemeasurable
          (measurableSet_eq_fun
            ((P.measurable_pwzPartialSum w n).comp (P.measurable_gaussianPath k))
            (P.measurable_pwzIntegral _))] at hpred
        exact hpred
      filter_upwards [hae_ps,
        P.pwzIntegral_gbmpFromWiener_ae (P.hadamardProd (S n) k),
        P.pwzIntegral_gbmpFromWiener_ae (P.hadamardProd w k),
        Lp.coeFn_add
          ((hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd (S n) k))) -
            (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd w k))))
          (Lp.const 2 canonicalWienerMeasure
            (P.cameronMartinInner (P.hadamardProd (S n) k) (CameronMartinSpace.driftElem P) -
              P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P))),
        Lp.coeFn_sub
          (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd (S n) k)))
          (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd w k))),
        Lp.coeFn_const (μ := canonicalWienerMeasure) (p := 2)
          (P.cameronMartinInner (P.hadamardProd (S n) k) (CameronMartinSpace.driftElem P) -
            P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P))]
        with ω h1 h2 h3 h4 h5 h6
      simp only [Function.comp_apply, wi_diff]
      rw [h1, h2, h3, h4, Pi.add_apply, h5, Pi.sub_apply, h6, Function.const_apply]
      ring
    rw [eLpNorm_congr_ae hae_comp, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  simp_rw [heLp_eq]
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  have h1 : Tendsto
      (fun n ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd (S n) k))) -
        (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp (P.hadamardProd w k))))
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      have ht := ((hB.wienerIntegralL2 P.bEndNNReal).continuous.tendsto _).comp hhad_tend
      simpa [tendsto_iff_norm_sub_tendsto_zero] using ht
  have h2 : Tendsto
      (fun n ↦ Lp.const 2 canonicalWienerMeasure
        (P.cameronMartinInner (P.hadamardProd (S n) k) (CameronMartinSpace.driftElem P) -
          P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P)))
      atTop (𝓝 0) := by
    rw [← map_zero (Lp.const 2 canonicalWienerMeasure)]
    refine (Lp.constL 2 canonicalWienerMeasure ℝ).continuous.tendsto 0 |>.comp ?_
    have hinner : Tendsto
        (fun n ↦ ⟪P.toTimeLp (P.hadamardProd (S n) k),
          P.toTimeLp (CameronMartinSpace.driftElem P)⟫_ℝ)
        atTop
        (𝓝 ⟪P.toTimeLp (P.hadamardProd w k),
          P.toTimeLp (CameronMartinSpace.driftElem P)⟫_ℝ) :=
      hhad_tend.inner tendsto_const_nhds
    simp_rw [P.inner_toTimeLp] at hinner
    simpa [sub_self] using hinner.sub
      (tendsto_const_nhds
        (x := P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P)))
  simpa using (h1.add h2).norm

/-- PWZ composition law `(w, \mathcal{Z}_k(x, ·))^~ = (w ⊙ k, x)^~` (`\eqref{eq:Z-bsic-p}`,
`main.tex` line 442) whenever `(w, \mathcal{Z}_k(x, ·))^~` exists `μ`-almost surely. -/
theorem pwzIntegral_gaussianPath_ae_of_ae_hasPWZIntegral (w : P.CameronMartinSpace)
    (k : P.CameronMartinStar)
    (hhas : ∀ᵐ x ∂P.gbmpMeasure, P.HasPWZIntegral w (P.gaussianPath k x)) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.pwzIntegral w (P.gaussianPath k x) = P.pwzIntegral (P.hadamardProd w k) x := by
  have hmeas_ps (n : ℕ) : Measurable (fun x ↦ P.pwzPartialSum w n (P.gaussianPath k x)) :=
    (P.measurable_pwzPartialSum w n).comp (P.measurable_gaussianPath k)
  have ht1 : TendstoInMeasure P.gbmpMeasure
      (fun n x ↦ P.pwzPartialSum w n (P.gaussianPath k x)) atTop
      (fun x ↦ P.pwzIntegral w (P.gaussianPath k x)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas_ps n).aestronglyMeasurable) ?_
    filter_upwards [hhas] with x hx
    obtain ⟨L, hL⟩ := P.hasPWZIntegral_iff.mp hx
    rwa [P.pwzIntegral_eq_of_tendsto hL]
  have ht2 : TendstoInMeasure P.gbmpMeasure
      (fun n x ↦ P.pwzPartialSum w n (P.gaussianPath k x)) atTop
      (fun x ↦ P.pwzIntegral (P.hadamardProd w k) x) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (P.tendsto_eLpNorm_pwzPartialSum_gaussianPath w k)
  exact tendstoInMeasure_ae_unique ht1 ht2

end GBMPParams

end Papers.arxiv_2104_06542
