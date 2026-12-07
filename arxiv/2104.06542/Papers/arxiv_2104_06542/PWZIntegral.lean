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

public import «Papers».arxiv_2104_06542.HaarBasis
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Process.Filtration

/-!
# Paley--Wiener--Zygmund Stochastic Integral `(w, x)^~` on `C_{a,b}[0, T]`

This module formalizes item (iii) of Section 1 (`main.tex`, lines 345--360) of Jae Gil Choi,
*Cameron--Storvick theorem associated with Gaussian paths on function space*
(`arXiv:2104.06542v2`):

* The Riemann--Stieltjes integrals `∫_0^T De_n(t) dx(t)` of the dyadic Haar derivatives against
  continuous paths `x ∈ C_{a,b}[0, T]`.
* The Paley--Wiener--Zygmund (PWZ) stochastic integral
  `(w, x)^~ = lim_{n → ∞} ∫_0^T ∑_{j=0}^{n-1} (w, e_j)_{C'_{a,b}} De_j(t) dx(t)`
  (`main.tex` line 354) and its existence predicate `HasPWZIntegral`.
* Almost-everywhere existence of `(w, x)^~` under `gbmpMeasure`, proved via `L²`-bounded discrete
  martingale convergence (`Martingale.ae_tendsto_limitProcess_of_eLpNorm_bdd`) and uniqueness of
  limits in measure (`tendstoInMeasure_ae_unique`), together with its exact representation in terms
  of `wienerIntegralL2` on `canonicalWienerMeasure`.
* Exact Gaussian law `\mathcal{N}((w, a)_{C'_{a,b}}, ‖w‖²_{C'_{a,b}})`, moments, variance,
  almost-sure linearity in `w`, step-function identity `(Φ_t, x)^~ = x(t)`, and deterministic
  agreement `(w, u)^~ = (w, u)_{C'_{a,b}}` for `u ∈ C'_{a,b}[0, T]`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.06542».GBMPParams.basisStieltjesIntegral`: Riemann--Stieltjes integral
  `∫_0^T De_n(t) dx(t)`.
* `Papers.«arxiv-2104.06542».GBMPParams.pwzPartialSum`,
  `Papers.«arxiv-2104.06542».GBMPParams.HasPWZIntegral`,
  `Papers.«arxiv-2104.06542».GBMPParams.pwzIntegral`: PWZ partial sums, existence predicate, and
  PWZ stochastic integral `(w, x)^~`.
* `Papers.«arxiv-2104.06542».GBMPParams.ae_hasPWZIntegral_gbmpMeasure`,
  `Papers.«arxiv-2104.06542».GBMPParams.hasLaw_pwzIntegral_gbmpMeasure`,
  `Papers.«arxiv-2104.06542».GBMPParams.pwzIntegral_toPath`,
  `Papers.«arxiv-2104.06542».GBMPParams.pwzIntegral_stepCM_ae`: almost-everywhere existence,
  Gaussian law, deterministic inner-product evaluation, and step-function evaluation.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 1 (item (iii),
  lines 345--360) and Section 2 (`Φ_t`, line 396).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace GBMPParams

variable (P : GBMPParams)

/-! ### 1. Riemann--Stieltjes integrals of the dyadic Haar kernels `De_n` -/

/-- Riemann--Stieltjes integral `∫_0^T De_n(t) dx(t)` of the `n`-th dyadic Haar derivative kernel
against a continuous path `x ∈ C_{a,b}[0, T]` (`main.tex` line 355). -/
noncomputable def basisStieltjesIntegral (n : ℕ) (x : PathSpace P) : ℝ :=
  if n = 0 then
    (Real.sqrt (P.b P.T))⁻¹ * PathSpace.eval P.endTime x
  else
    let m := Nat.log 2 n
    let c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
    c * (PathSpace.eval (P.haarMidTime n) x - PathSpace.eval (P.haarLeftTime n) x) -
      c * (PathSpace.eval (P.haarRightTime n) x - PathSpace.eval (P.haarMidTime n) x)

theorem basisStieltjesIntegral_def (n : ℕ) (x : PathSpace P) :
    P.basisStieltjesIntegral n x =
      if n = 0 then
        (Real.sqrt (P.b P.T))⁻¹ * PathSpace.eval P.endTime x
      else
        let m := Nat.log 2 n
        let c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
        c * (PathSpace.eval (P.haarMidTime n) x - PathSpace.eval (P.haarLeftTime n) x) -
          c * (PathSpace.eval (P.haarRightTime n) x - PathSpace.eval (P.haarMidTime n) x) := by
  rfl

theorem measurable_basisStieltjesIntegral (n : ℕ) :
    Measurable (P.basisStieltjesIntegral n) := by
  unfold basisStieltjesIntegral
  split_ifs
  · exact measurable_const.mul (PathSpace.measurable_eval P.endTime)
  · exact (measurable_const.mul
        ((PathSpace.measurable_eval _).sub (PathSpace.measurable_eval _))).sub
      (measurable_const.mul
        ((PathSpace.measurable_eval _).sub (PathSpace.measurable_eval _)))

@[simp, grind =]
theorem basisStieltjesIntegral_zero_path (n : ℕ) :
    P.basisStieltjesIntegral n 0 = 0 := by
  simp only [basisStieltjesIntegral, PathSpace.eval_zero_path]
  split_ifs <;> ring

@[simp, grind =]
theorem basisStieltjesIntegral_add (n : ℕ) (x y : PathSpace P) :
    P.basisStieltjesIntegral n (x + y) =
      P.basisStieltjesIntegral n x + P.basisStieltjesIntegral n y := by
  simp only [basisStieltjesIntegral, PathSpace.eval_add]
  split_ifs <;> ring

@[simp, grind =]
theorem basisStieltjesIntegral_smul (n : ℕ) (r : ℝ) (x : PathSpace P) :
    P.basisStieltjesIntegral n (r • x) = r * P.basisStieltjesIntegral n x := by
  simp only [basisStieltjesIntegral, PathSpace.eval_smul]
  split_ifs <;> ring

private theorem eval_sub_eq_inner_toTimeLp (u : P.CameronMartinSpace)
    {t₁ t₂ : P.TimeInterval} (hle : t₁ ≤ t₂) :
    PathSpace.eval t₂ u.toPath - PathSpace.eval t₁ u.toPath =
      ⟪P.toTimeLp u,
        indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc (P.bNNReal t₁) (P.bNNReal t₂)) measurableSet_Ioc
          (measure_ne_top _ _) (1 : ℝ)⟫_ℝ := by
  have hint_all : IntegrableOn (fun s ↦ u.derivOp s * P.bDeriv s) (Icc 0 P.T) volume :=
    P.integrableOn_mul_bDeriv_of_isMemL2ab u.isMemL2ab_derivOp
  have hdiff : PathSpace.eval t₂ u.toPath - PathSpace.eval t₁ u.toPath =
      ∫ s in Ioc t₁.1 t₂.1, u.derivOp s * P.bDeriv s := by
    rw [u.eval_eq_integral_derivOp t₂, u.eval_eq_integral_derivOp t₁,
      ← intervalIntegral.integral_of_le hle]
    have h12 : (∫ s in (0 : ℝ)..t₁.1, u.derivOp s * P.bDeriv s) +
        (∫ s in t₁.1..t₂.1, u.derivOp s * P.bDeriv s) =
        ∫ s in (0 : ℝ)..t₂.1, u.derivOp s * P.bDeriv s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le t₁.2.1).mpr
          (hint_all.mono_set (Icc_subset_Icc_right t₁.2.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
          (hint_all.mono_set (Icc_subset_Icc t₁.2.1 t₂.2.2)))
    linarith
  rw [hdiff, L2.inner_def]
  have hae_u : ∀ᵐ v : ℝ≥0 ∂timeMeasure P.bEndNNReal,
      inner ℝ ((P.toTimeLp u) v)
          ((indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (P.bNNReal t₁) (P.bNNReal t₂)) measurableSet_Ioc
            (measure_ne_top _ _) (1 : ℝ)) v) =
        (Ioc (P.b t₁.1) (P.b t₂.1)).indicator (fun r ↦ u.derivOp (P.bInv r)) (v : ℝ) := by
    filter_upwards [P.coeFn_toTimeLp u,
      indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
        (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with v hv1 hv2
    rw [hv1, hv2, RCLike.inner_apply, conj_trivial]
    by_cases hv : v ∈ Ioc (P.bNNReal t₁) (P.bNNReal t₂)
    · have hv' : (v : ℝ) ∈ Ioc (P.b t₁.1) (P.b t₂.1) := by
        rw [← P.coe_bNNReal t₁, ← P.coe_bNNReal t₂]
        exact ⟨NNReal.coe_lt_coe.mpr hv.1, NNReal.coe_le_coe.mp hv.2⟩
      simp [hv, hv']
    · have hv' : (v : ℝ) ∉ Ioc (P.b t₁.1) (P.b t₂.1) := by
        rw [← P.coe_bNNReal t₁, ← P.coe_bNNReal t₂]
        rintro ⟨h1, h2⟩
        exact hv ⟨NNReal.coe_lt_coe.mp h1, NNReal.coe_le_coe.mp h2⟩
      simp [hv, hv']
  rw [integral_congr_ae hae_u,
    P.integral_timeMeasure_bEnd_eq_bMeasure
      (fun r ↦ (Ioc (P.b t₁.1) (P.b t₂.1)).indicator (fun y ↦ u.derivOp (P.bInv y)) r),
    P.integral_bMeasure]
  have hIoo : volume.restrict (Ioo 0 P.T) = volume.restrict (Icc 0 P.T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [← hIoo, ← integral_indicator (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 P.T)),
    ← integral_indicator (μ := volume) (f := fun s ↦ u.derivOp s * P.bDeriv s)
      (measurableSet_Ioc : MeasurableSet (Ioc t₁.1 t₂.1))]
  refine integral_congr_ae ?_
  have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have hneT : ∀ᵐ s : ℝ ∂volume, s ≠ P.T := compl_mem_ae_iff.mpr (measure_singleton P.T)
  filter_upwards [hne0, hneT] with s hs0 hsT
  by_cases hs_ioo : s ∈ Ioo 0 P.T
  · have hs_icc : s ∈ Icc 0 P.T := Ioo_subset_Icc_self hs_ioo
    rw [indicator_of_mem hs_ioo, smul_eq_mul]
    by_cases hs_ioc : s ∈ Ioc t₁.1 t₂.1
    · have hb_ioc : P.b s ∈ Ioc (P.b t₁.1) (P.b t₂.1) :=
        ⟨P.strictMonoOn_b t₁.2 hs_icc hs_ioc.1, P.monotoneOn_b hs_icc t₂.2 hs_ioc.2⟩
      simp [hs_ioc, hb_ioc, P.bInv_b hs_icc, mul_comm]
    · have hb_not : P.b s ∉ Ioc (P.b t₁.1) (P.b t₂.1) := by
        rintro ⟨h1, h2⟩
        refine hs_ioc ⟨?_, ?_⟩
        · by_contra hle1; push Not at hle1
          linarith [P.monotoneOn_b hs_icc t₁.2 hle1]
        · by_contra hgt2; push Not at hgt2
          linarith [P.strictMonoOn_b t₂.2 hs_icc hgt2]
      simp [hs_ioc, hb_not]
  · have hs_not_icc : s ∉ Icc 0 P.T := fun h ↦
      hs_ioo ⟨lt_of_le_of_ne h.1 (Ne.symm hs0), lt_of_le_of_ne h.2 hsT⟩
    have hs_not_ioc : s ∉ Ioc t₁.1 t₂.1 := fun h ↦
      hs_not_icc (Ioc_subset_Icc_self.trans (Icc_subset_Icc t₁.2.1 t₂.2.2) h)
    simp [hs_ioo, hs_not_ioc]

/-- On a Cameron--Martin path `u.toPath`, `∫_0^T De_n(t) du(t) = (u, e_n)_{C'_{a,b}}`. -/
theorem basisStieltjesIntegral_toPath (n : ℕ) (u : P.CameronMartinSpace) :
    P.basisStieltjesIntegral n u.toPath = P.cameronMartinInner u (P.haarBasis n) := by
  rw [← P.inner_toTimeLp, P.toTimeLp_haarBasis]
  unfold basisStieltjesIntegral
  split_ifs with hn0
  · subst hn0
    rw [P.haarTimeLp_zero_eq]
    have hzero : PathSpace.eval P.zeroTime u.toPath = 0 := PathSpace.eval_zero u.toPath
    have hle : P.zeroTime ≤ P.endTime :=
      Subtype.mk_le_mk.mpr (by rw [P.coe_zeroTime, P.coe_endTime]; exact P.hT.le)
    have hsub := P.eval_sub_eq_inner_toTimeLp u hle
    rw [hzero, sub_zero, P.bNNReal_zero] at hsub
    have hb_eq : P.bNNReal P.endTime = P.bEndNNReal := by
      ext; rw [P.coe_bNNReal, coe_bEndNNReal, P.coe_endTime]
    rw [hb_eq] at hsub
    rw [hsub]
    have hsmul : indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
          (measure_ne_top _ _) (Real.sqrt (P.b P.T))⁻¹ =
        (Real.sqrt (P.b P.T))⁻¹ •
          indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
            (measure_ne_top _ _) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (Real.sqrt (P.b P.T))⁻¹),
        Lp.coeFn_smul (Real.sqrt (P.b P.T))⁻¹
          (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
            (measure_ne_top _ _) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
        with v hv1 hv2 hv3
      rw [hv1, hv2, Pi.smul_apply, smul_eq_mul, hv3]
      by_cases hv : v ∈ Ioc (0 : ℝ≥0) P.bEndNNReal <;> simp [hv]
    rw [hsmul, inner_smul_right]
  · rw [P.haarTimeLp_ne_zero_eq hn0,
      P.eval_sub_eq_inner_toTimeLp u (P.haarLeftTime_le_haarMidTime hn0),
      P.eval_sub_eq_inner_toTimeLp u (P.haarMidTime_le_haarRightTime hn0),
      P.bNNReal_haarLeftTime hn0, P.bNNReal_haarMidTime hn0, P.bNNReal_haarRightTime hn0]
    set m := Nat.log 2 n
    set k := n - 2 ^ m
    set c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
    have hsmul1 (a b : ℝ≥0) :
        c • indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) =
        indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c := by
      apply Lp.ext
      filter_upwards [
        Lp.coeFn_smul c (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := c)]
        with v hv1 hv2 hv3
      rw [hv1, Pi.smul_apply, smul_eq_mul, hv2, hv3]
      by_cases hv : v ∈ Ioc a b <;> simp [hv]
    dsimp only [m, c]
    rw [inner_sub_right, ← hsmul1, ← hsmul1, inner_smul_right, inner_smul_right]

/-! ### 2. Connection to the Wiener integral on `canonicalWienerMeasure` -/

/-- Coordinate evaluation process `ω ↦ ω(u)` on `C(ℝ≥0, ℝ)`. -/
def wienerCoord (u : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ω u

@[simp, grind =]
theorem wienerCoord_def (u : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : wienerCoord u ω = ω u := by
  rfl

/-- Coordinate evaluation on `C(ℝ≥0, ℝ)` under `canonicalWienerMeasure` is a real pre-Brownian
motion. -/
theorem isPreBrownianReal_wienerCoord :
    IsPreBrownianReal wienerCoord canonicalWienerMeasure :=
  isBrownianReal_eval_canonicalWienerMeasure.toIsPreBrownianReal

private theorem wiener_sub_eq_wienerIntegralL2_ae {u₁ u₂ : ℝ≥0}
    (hu12 : u₁ ≤ u₂) (hu2 : u₂ ≤ P.bEndNNReal) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      ω u₂ - ω u₁ =
        (isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal
          (indicatorConstLp 2 (s := Ioc u₁ u₂) measurableSet_Ioc
            (measure_ne_top _ _) (1 : ℝ))) ω := by
  let hB := isPreBrownianReal_wienerCoord
  have hwi := hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le P.bEndNNReal hu12 (1 : ℝ)
  rw [one_smul, min_eq_left hu2, min_eq_left (hu12.trans hu2)] at hwi
  rw [hwi]
  filter_upwards [Lp.coeFn_sub (hB.toL2 u₂) (hB.toL2 u₁),
    hB.coeFn_toL2 u₂, hB.coeFn_toL2 u₁] with ω hsub h2 h1
  rw [hsub, Pi.sub_apply, h2, h1]
  rfl

/-- Under `gbmpFromWiener`, `∫_0^T De_n(t) dx(t)` equals the Wiener integral of the `n`-th Haar
time function plus the drift inner product `(a, e_n)_{C'_{a,b}}`. -/
theorem basisStieltjesIntegral_gbmpFromWiener_ae (n : ℕ) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      P.basisStieltjesIntegral n (P.gbmpFromWiener ω) =
        (isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp n)) ω +
          P.cameronMartinInner (CameronMartinSpace.driftElem P) (P.haarBasis n) := by
  let hB := isPreBrownianReal_wienerCoord
  have hdecomp (ω : C(ℝ≥0, ℝ)) :
      P.gbmpFromWiener ω =
        ⟨⟨fun t ↦ ω (P.bNNReal t) - ω 0,
            (ω.continuous.comp P.continuous_bNNReal).sub continuous_const⟩,
          by simp⟩ + (CameronMartinSpace.driftElem P).toPath := by
    ext t
    rw [PathSpace.eval_add, CameronMartinSpace.toPath_driftElem, PathSpace.eval_driftPath,
      P.eval_gbmpFromWiener, PathSpace.eval_apply]
    simp only [ContinuousMap.coe_mk]
  by_cases hn0 : n = 0
  · subst hn0
    have hae_w := P.wiener_sub_eq_wienerIntegralL2_ae
      (zero_le : (0 : ℝ≥0) ≤ P.bEndNNReal) le_rfl
    have hsmul_wi : hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp 0) =
        (Real.sqrt (P.b P.T))⁻¹ •
          hB.wienerIntegralL2 P.bEndNNReal
            (indicatorConstLp 2 (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
              (measure_ne_top _ _) (1 : ℝ)) := by
      rw [← map_smul]
      congr 1
      apply Lp.ext
      rw [P.haarTimeLp_zero_eq]
      filter_upwards [
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (Real.sqrt (P.b P.T))⁻¹),
        Lp.coeFn_smul (Real.sqrt (P.b P.T))⁻¹
          (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
            (measure_ne_top _ _) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
        with v hv1 hv2 hv3
      rw [hv1, hv2, Pi.smul_apply, smul_eq_mul, hv3]
      by_cases hv : v ∈ Ioc (0 : ℝ≥0) P.bEndNNReal <;> simp [hv]
    filter_upwards [hae_w, Lp.coeFn_smul (Real.sqrt (P.b P.T))⁻¹
      (hB.wienerIntegralL2 P.bEndNNReal
        (indicatorConstLp 2 (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
          (measure_ne_top _ _) (1 : ℝ)))] with ω hω hsm
    rw [hdecomp ω, P.basisStieltjesIntegral_add,
      P.basisStieltjesIntegral_toPath 0 (CameronMartinSpace.driftElem P), hsmul_wi, hsm,
      Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [basisStieltjesIntegral, ↓reduceIte, PathSpace.eval_apply,
      ContinuousMap.coe_mk]
    have hb_eq : P.bNNReal P.endTime = P.bEndNNReal := by
      ext; rw [P.coe_bNNReal, coe_bEndNNReal, P.coe_endTime]
    rw [hb_eq, hω]
  · set m := Nat.log 2 n
    set k := n - 2 ^ m
    set c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
    have hk : k < 2 ^ m := by
      have hlt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hge : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
      rw [pow_succ] at hlt; omega
    have hk1 : 2 * k + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hk2 : 2 * k + 2 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    have h01_grid : P.dyadicGrid (m + 1) (2 * k) ≤ P.dyadicGrid (m + 1) (2 * k + 1) :=
      P.dyadicGrid_mono _ (Nat.le_succ _)
    have h12_grid : P.dyadicGrid (m + 1) (2 * k + 1) ≤ P.dyadicGrid (m + 1) (2 * k + 2) :=
      P.dyadicGrid_mono _ (Nat.le_succ _)
    have hle1 : P.dyadicGrid (m + 1) (2 * k + 1) ≤ P.bEndNNReal := by
      rw [← P.dyadicGrid_two_pow (m + 1)]; exact P.dyadicGrid_mono _ hk1
    have hle2 : P.dyadicGrid (m + 1) (2 * k + 2) ≤ P.bEndNNReal := by
      rw [← P.dyadicGrid_two_pow (m + 1)]; exact P.dyadicGrid_mono _ hk2
    let I1 := indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
      (s := Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)))
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
    let I2 := indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
      (s := Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)))
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
    have hhaar_eq : P.haarTimeLp n = c • I1 - c • I2 := by
      apply Lp.ext
      rw [P.haarTimeLp_ne_zero_eq hn0]
      dsimp only [m, k, c, I1, I2]
      filter_upwards [
        Lp.coeFn_sub
          (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)))
            measurableSet_Ioc (measure_ne_top _ _) c)
          (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)))
            measurableSet_Ioc (measure_ne_top _ _) c),
        Lp.coeFn_sub
          (c • indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)))
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ))
          (c • indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)))
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)),
        Lp.coeFn_smul c (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)),
        Lp.coeFn_smul c (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)))
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := c),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := c),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
        with v h1 h2 h3 h4 h5 h6 h7 h8
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul,
        h4, Pi.smul_apply, smul_eq_mul, h5, h6, h7, h8]
      by_cases hvA : v ∈ Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)) <;>
        by_cases hvB : v ∈ Ioc (P.dyadicGrid (m + 1) (2 * k + 1))
          (P.dyadicGrid (m + 1) (2 * k + 2)) <;>
        simp [hvA, hvB]
    have hwi_eq : hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp n) =
        c • hB.wienerIntegralL2 P.bEndNNReal I1 - c • hB.wienerIntegralL2 P.bEndNNReal I2 := by
      rw [hhaar_eq, map_sub, map_smul, map_smul]
    filter_upwards [P.wiener_sub_eq_wienerIntegralL2_ae h01_grid hle1,
      P.wiener_sub_eq_wienerIntegralL2_ae h12_grid hle2,
      Lp.coeFn_sub (c • hB.wienerIntegralL2 P.bEndNNReal I1)
        (c • hB.wienerIntegralL2 P.bEndNNReal I2),
      Lp.coeFn_smul c (hB.wienerIntegralL2 P.bEndNNReal I1),
      Lp.coeFn_smul c (hB.wienerIntegralL2 P.bEndNNReal I2)]
      with ω hw1 hw2 hsub hsm1 hsm2
    rw [hdecomp ω, P.basisStieltjesIntegral_add,
      P.basisStieltjesIntegral_toPath n (CameronMartinSpace.driftElem P),
      hwi_eq, hsub, Pi.sub_apply, hsm1, Pi.smul_apply, smul_eq_mul,
      hsm2, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [basisStieltjesIntegral, hn0, ↓reduceIte, m, c, PathSpace.eval_apply,
      ContinuousMap.coe_mk]
    have hs1 : (ω (P.bNNReal (P.haarMidTime n)) - ω 0) -
        (ω (P.bNNReal (P.haarLeftTime n)) - ω 0) =
        ω (P.dyadicGrid (m + 1) (2 * k + 1)) - ω (P.dyadicGrid (m + 1) (2 * k)) := by
      rw [P.bNNReal_haarMidTime hn0, P.bNNReal_haarLeftTime hn0]; ring
    have hs2 : (ω (P.bNNReal (P.haarRightTime n)) - ω 0) -
        (ω (P.bNNReal (P.haarMidTime n)) - ω 0) =
        ω (P.dyadicGrid (m + 1) (2 * k + 2)) - ω (P.dyadicGrid (m + 1) (2 * k + 1)) := by
      rw [P.bNNReal_haarRightTime hn0, P.bNNReal_haarMidTime hn0]; ring
    rw [hs1, hs2, hw1, hw2]

/-! ### 3. PWZ stochastic integral `(w, x)^~` and almost-everywhere convergence -/

/-- `n`-th partial sum `∫_0^T ∑_{j=0}^{n-1} (w, e_j)_{C'_{a,b}} De_j(t) dx(t)` of the PWZ
stochastic integral (`main.tex` line 355). -/
noncomputable def pwzPartialSum (w : P.CameronMartinSpace) (n : ℕ) (x : PathSpace P) : ℝ :=
  ∑ j ∈ Finset.range n, P.cameronMartinInner w (P.haarBasis j) * P.basisStieltjesIntegral j x

theorem pwzPartialSum_def (w : P.CameronMartinSpace) (n : ℕ) (x : PathSpace P) :
    P.pwzPartialSum w n x =
      ∑ j ∈ Finset.range n,
        P.cameronMartinInner w (P.haarBasis j) * P.basisStieltjesIntegral j x := by
  rfl

theorem measurable_pwzPartialSum (w : P.CameronMartinSpace) (n : ℕ) :
    Measurable (P.pwzPartialSum w n) :=
  Finset.measurable_fun_sum _ fun j _ ↦
    measurable_const.mul (P.measurable_basisStieltjesIntegral j)

/-- Existence predicate for the Paley--Wiener--Zygmund stochastic integral `(w, x)^~`
(`main.tex` lines 353--357). -/
def HasPWZIntegral (w : P.CameronMartinSpace) (x : PathSpace P) : Prop :=
  ∃ L : ℝ, Tendsto (fun n ↦ P.pwzPartialSum w n x) atTop (𝓝 L)

theorem hasPWZIntegral_iff {w : P.CameronMartinSpace} {x : PathSpace P} :
    P.HasPWZIntegral w x ↔ ∃ L : ℝ, Tendsto (fun n ↦ P.pwzPartialSum w n x) atTop (𝓝 L) := by
  rfl

/-- The Paley--Wiener--Zygmund (PWZ) stochastic integral `(w, x)^~` on `C_{a,b}[0, T]`, defined as
`lim_{n → ∞} ∫_0^T ∑_{j=0}^{n-1} (w, e_j)_{C'_{a,b}} De_j(t) dx(t)` when the limit exists, and
totalized to `0` otherwise (`main.tex` lines 354--357). -/
noncomputable def pwzIntegral (w : P.CameronMartinSpace) (x : PathSpace P) : ℝ :=
  let := Classical.propDecidable (P.HasPWZIntegral w x)
  if P.HasPWZIntegral w x then limUnder atTop (fun n ↦ P.pwzPartialSum w n x) else 0

theorem pwzIntegral_def (w : P.CameronMartinSpace) (x : PathSpace P) :
    P.pwzIntegral w x =
      let := Classical.propDecidable (P.HasPWZIntegral w x)
      if P.HasPWZIntegral w x then limUnder atTop (fun n ↦ P.pwzPartialSum w n x) else 0 := by
  rfl

theorem pwzIntegral_eq_of_tendsto {w : P.CameronMartinSpace} {x : PathSpace P} {L : ℝ}
    (hL : Tendsto (fun n ↦ P.pwzPartialSum w n x) atTop (𝓝 L)) :
    P.pwzIntegral w x = L := by
  have hhas : P.HasPWZIntegral w x := ⟨L, hL⟩
  rw [pwzIntegral_def]
  dsimp only
  split_ifs
  exact hL.limUnder_eq

theorem pwzIntegral_eq_zero_of_not_hasPWZIntegral {w : P.CameronMartinSpace} {x : PathSpace P}
    (hnot : ¬ P.HasPWZIntegral w x) :
    P.pwzIntegral w x = 0 := by
  rw [pwzIntegral_def]
  dsimp only
  split_ifs
  rfl

theorem measurable_pwzIntegral (w : P.CameronMartinSpace) :
    Measurable (P.pwzIntegral w) := by
  classical
  have hset : MeasurableSet {x : PathSpace P | P.HasPWZIntegral w x} :=
    measurableSet_exists_tendsto fun n ↦ P.measurable_pwzPartialSum w n
  have hlim : Measurable (fun x : PathSpace P ↦ limUnder atTop (fun n ↦ P.pwzPartialSum w n x)) :=
    (StronglyMeasurable.limUnder fun n ↦
      (P.measurable_pwzPartialSum w n).stronglyMeasurable).measurable
  convert Measurable.ite hset hlim measurable_const using 2
  rw [pwzIntegral_def]

private theorem iIndepFun_wienerIntegralL2_haarTimeLp :
    iIndepFun (fun n (ω : C(ℝ≥0, ℝ)) ↦
      (isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp n)) ω)
      canonicalWienerMeasure := by
  let hB := isPreBrownianReal_wienerCoord
  let Z : ℕ → C(ℝ≥0, ℝ) → ℝ :=
    fun n ω ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp n)) ω
  rw [iIndepFun_iff_finset]
  intro S
  have hG : HasGaussianLaw (fun ω (i : S) ↦ Z i.1 ω) canonicalWienerMeasure := by
    have haemeas : AEMeasurable (fun ω (i : S) ↦ Z i.1 ω) canonicalWienerMeasure :=
      aemeasurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
    refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let α : S → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq (v : S → ℝ) : L v = ∑ i : S, α i * v i := by
      have hv : v = ∑ i : S, v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let f : Lp ℝ 2 (timeMeasure P.bEndNNReal) := ∑ i : S, α i • P.haarTimeLp i.1
    refine ⟨0, ‖f‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
    have hae : L ∘ (fun ω (i : S) ↦ Z i.1 ω) =ᵐ[canonicalWienerMeasure]
        hB.wienerIntegralL2 P.bEndNNReal f := by
      have hlin : hB.wienerIntegralL2 P.bEndNNReal f =
          ∑ i : S, α i • hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp i.1) := by
        simp [f, map_sum, map_smul]
      rw [hlin]
      have hcoe_sum := Lp.coeFn_finsetSum (s := (Finset.univ : Finset S))
        (fun i ↦ α i • hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp i.1))
      have hcoe_terms : ∀ᶠ ω in ae canonicalWienerMeasure, ∀ i ∈ (Finset.univ : Finset S),
          (α i • hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp i.1) :
            Lp ℝ 2 canonicalWienerMeasure) ω = α i * Z i.1 ω := by
        refine eventually_all_finset (Finset.univ : Finset S) |>.mpr fun i _ ↦ ?_
        filter_upwards [Lp.coeFn_smul (α i)
          (hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp i.1))] with ω h1
        rw [h1, Pi.smul_apply, smul_eq_mul]
      filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
      simp only [Function.comp_apply, hL_eq]
      rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]
    rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 P.bEndNNReal f).map_eq]
  refine hG.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
  rw [hB.covariance_wienerIntegralL2,
    orthonormal_iff_ite.mp P.orthonormal_haarTimeLp i.1 j.1,
    ite_eq_right_iff]
  intro heq
  exact absurd (Subtype.ext heq) hij

private theorem ae_tendsto_haarMartingale (w : P.CameronMartinSpace) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      Tendsto
        (fun n ↦ ∑ j ∈ Finset.range n,
          P.cameronMartinInner w (P.haarBasis j) *
            (isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp j)) ω)
        atTop
        (𝓝 ((isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)) ω)) := by
  let hB := isPreBrownianReal_wienerCoord
  let c : ℕ → ℝ := fun j ↦ P.cameronMartinInner w (P.haarBasis j)
  let Z : ℕ → C(ℝ≥0, ℝ) → ℝ :=
    fun j ω ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp j)) ω
  let Z' : ℕ → C(ℝ≥0, ℝ) → ℝ
    | 0, _ => 0
    | j + 1, ω => Z j ω
  have hZ'_meas : ∀ k, StronglyMeasurable (Z' k) := by
    rintro (_ | j)
    · exact stronglyMeasurable_const
    · exact Lp.stronglyMeasurable _
  have hZ'_indep : iIndepFun Z' canonicalWienerMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S E hE
    by_cases h0 : 0 ∈ S
    · let S' : Finset ℕ := (S.erase 0).image Nat.pred
      have hS'_inj : Set.InjOn Nat.pred (S.erase 0 : Set ℕ) := by
        intro a ha b hb hab
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
        have hpred : a.pred = b.pred := hab
        simp only [Nat.pred_eq_sub_one] at hpred
        omega
      by_cases hE0 : (0 : ℝ) ∈ E 0
      · have hset_eq : (⋂ i ∈ S, Z' i ⁻¹' E i) = ⋂ j ∈ S', Z j ⁻¹' E (j + 1) := by
          ext ω; simp only [mem_iInter, mem_preimage, S', Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro h j ⟨a, ⟨ha0, haS⟩, rfl⟩
            have h1 := h a haS
            cases a with
            | zero => exact absurd rfl ha0
            | succ m => simpa [Z'] using h1
          · rintro h a haS
            cases a with
            | zero => simpa [Z'] using hE0
            | succ m => exact h m ⟨m + 1, ⟨Nat.succ_ne_zero m, haS⟩, rfl⟩
        have hprod_eq : (∏ i ∈ S, canonicalWienerMeasure (Z' i ⁻¹' E i)) =
            ∏ j ∈ S', canonicalWienerMeasure (Z j ⁻¹' E (j + 1)) := by
          rw [← Finset.mul_prod_erase S _ h0]
          have h0_meas : canonicalWienerMeasure (Z' 0 ⁻¹' E 0) = 1 := by
            have : Z' 0 ⁻¹' E 0 = univ := by ext ω; simp [Z', hE0]
            rw [this, measure_univ]
          rw [h0_meas, one_mul, Finset.prod_image hS'_inj]
          refine Finset.prod_congr rfl fun a ha ↦ ?_
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          cases a with
          | zero => exact absurd rfl ha0
          | succ m => rfl
        rw [hset_eq, hprod_eq]
        exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
          P.iIndepFun_wienerIntegralL2_haarTimeLp) S' (sets := fun j ↦ E (j + 1))
          (fun j hj ↦ by
            obtain ⟨a, ha_er, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨ha0, haS⟩ := Finset.mem_erase.mp ha_er
            cases a with
            | zero => exact absurd rfl ha0
            | succ m => exact hE (m + 1) haS)
      · have hemp : (⋂ i ∈ S, Z' i ⁻¹' E i) = ∅ := by
          ext ω; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false]
          intro h; exact hE0 (h 0 h0)
        have hzero : canonicalWienerMeasure (Z' 0 ⁻¹' E 0) = 0 := by
          have : Z' 0 ⁻¹' E 0 = ∅ := by ext ω; simp [Z', hE0]
          rw [this, measure_empty]
        rw [hemp, measure_empty, ← Finset.mul_prod_erase S _ h0, hzero, zero_mul]
    · let S' : Finset ℕ := S.image Nat.pred
      have hS'_inj : Set.InjOn Nat.pred (S : Set ℕ) := by
        intro a ha b hb hab
        have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
        have hb0 : b ≠ 0 := fun h ↦ h0 (h ▸ hb)
        have hpred : a.pred = b.pred := hab
        simp only [Nat.pred_eq_sub_one] at hpred
        omega
      have hset_eq : (⋂ i ∈ S, Z' i ⁻¹' E i) = ⋂ j ∈ S', Z j ⁻¹' E (j + 1) := by
        ext ω; simp only [mem_iInter, mem_preimage, S', Finset.mem_image]
        constructor
        · rintro h j ⟨a, haS, rfl⟩
          have ha0 : a ≠ 0 := fun h' ↦ h0 (h' ▸ haS)
          cases a with
          | zero => exact absurd rfl ha0
          | succ m => simpa [Z'] using h (m + 1) haS
        · rintro h a haS
          have ha0 : a ≠ 0 := fun h' ↦ h0 (h' ▸ haS)
          cases a with
          | zero => exact absurd rfl ha0
          | succ m => exact h m ⟨m + 1, haS, rfl⟩
      have hprod_eq : (∏ i ∈ S, canonicalWienerMeasure (Z' i ⁻¹' E i)) =
          ∏ j ∈ S', canonicalWienerMeasure (Z j ⁻¹' E (j + 1)) := by
        rw [Finset.prod_image hS'_inj]
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        have ha0 : a ≠ 0 := fun h' ↦ h0 (h' ▸ ha)
        cases a with
        | zero => exact absurd rfl ha0
        | succ m => rfl
      rw [hset_eq, hprod_eq]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        P.iIndepFun_wienerIntegralL2_haarTimeLp) S' (sets := fun j ↦ E (j + 1))
        (fun j hj ↦ by
          obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hj
          have ha0 : a ≠ 0 := fun h' ↦ h0 (h' ▸ haS)
          cases a with
          | zero => exact absurd rfl ha0
          | succ m => exact hE (m + 1) haS)
  let ℱ : Filtration ℕ inferInstance := Filtration.natural Z' hZ'_meas
  let M : ℕ → C(ℝ≥0, ℝ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, c j * Z' (j + 1) ω
  have hM_adp : StronglyAdapted ℱ M := by
    intro n
    refine Finset.stronglyMeasurable_fun_sum (Finset.range n) fun j hj ↦ ?_
    have hsm_j : StronglyMeasurable[ℱ (j + 1)] (Z' (j + 1)) := by
      have hle : MeasurableSpace.comap (Z' (j + 1)) Real.measurableSpace ≤ ℱ (j + 1) :=
        le_iSup₂ (f := fun k (_ : k ≤ j + 1) ↦ MeasurableSpace.comap (Z' k) Real.measurableSpace)
          (j + 1) le_rfl
      exact (comap_measurable (Z' (j + 1)) |>.mono hle le_rfl).stronglyMeasurable
    exact stronglyMeasurable_const.mul
      (hsm_j.mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))
  have hM_int : ∀ n, Integrable (M n) canonicalWienerMeasure := by
    intro n
    dsimp only [M]
    induction n with
    | zero => simp
    | succ k ih =>
      have hstep : (fun ω ↦ ∑ j ∈ Finset.range (k + 1), c j * Z' (j + 1) ω) =
          (fun ω ↦ ∑ j ∈ Finset.range k, c j * Z' (j + 1) ω) +
            (fun ω ↦ c k * Z' (k + 1) ω) := by
        ext ω; simp [Finset.sum_range_succ]
      rw [hstep]
      have hz_int : Integrable (fun ω ↦ Z' (k + 1) ω) canonicalWienerMeasure :=
        (Lp.memLp (hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp k))).integrable one_le_two
      exact ih.add (hz_int.const_mul _)
  have hM_mart : Martingale M ℱ canonicalWienerMeasure := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_adp hM_int fun n ↦ ?_
    have hdiff : M (n + 1) - M n = fun ω ↦ c n * Z' (n + 1) ω := by
      ext ω; simp [M, Finset.sum_range_succ]
    rw [hdiff]
    have hce := hZ'_indep.condExp_natural_ae_eq_of_lt hZ'_meas (Nat.lt_succ_self n)
    have hsm : canonicalWienerMeasure[(fun ω ↦ c n * Z' (n + 1) ω) | ℱ n] =ᵐ[canonicalWienerMeasure]
        c n • canonicalWienerMeasure[Z' (n + 1) | ℱ n] :=
      condExp_smul (c n) (Z' (n + 1)) (ℱ n)
    filter_upwards [hsm, hce] with ω h1 h2
    dsimp only [Z'] at h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul,
      hB.integral_wienerIntegralL2_eq_zero P.bEndNNReal (P.haarTimeLp n), mul_zero]
    rfl
  let S_Lp (n : ℕ) : Lp ℝ 2 (timeMeasure P.bEndNNReal) :=
    ∑ j ∈ Finset.range n, c j • P.haarTimeLp j
  have hM_ae_Lp (n : ℕ) :
      M n =ᵐ[canonicalWienerMeasure] hB.wienerIntegralL2 P.bEndNNReal (S_Lp n) := by
    have hlin : hB.wienerIntegralL2 P.bEndNNReal (S_Lp n) =
        ∑ j ∈ Finset.range n, c j • hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp j) := by
      simp [S_Lp, map_sum, map_smul]
    rw [hlin]
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range n)
      (fun j ↦ c j • hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp j))
    have hcoe_terms : ∀ᶠ ω in ae canonicalWienerMeasure, ∀ j ∈ Finset.range n,
        (c j • hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp j) :
          Lp ℝ 2 canonicalWienerMeasure) ω = c j * Z j ω := by
      refine eventually_all_finset (Finset.range n) |>.mpr fun j _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (c j)
        (hB.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp j))] with ω h1
      rw [h1, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
    rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]
  have hS_norm_le (n : ℕ) : ‖S_Lp n‖ ≤ ‖P.toTimeLp w‖ := by
    have horth_rem : ∀ j ∈ Finset.range n,
        ⟪P.toTimeLp w - S_Lp n, P.haarTimeLp j⟫_ℝ = 0 := by
      intro j hj
      rw [inner_sub_left, sum_inner]
      have horth := orthonormal_iff_ite.mp P.orthonormal_haarTimeLp
      have hc_eq : c j = ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ := by
        dsimp only [c]
        rw [← P.toTimeLp_haarBasis j, P.inner_toTimeLp]
      simp only [inner_smul_left, RCLike.conj_to_real, horth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', hj, ↓reduceIte, hc_eq, sub_self]
    have horth_s : ⟪P.toTimeLp w - S_Lp n, S_Lp n⟫_ℝ = 0 := by
      simp only [S_Lp, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [horth_rem j hj, mul_zero]
    have hpyth : ‖P.toTimeLp w‖ ^ 2 = ‖P.toTimeLp w - S_Lp n‖ ^ 2 + ‖S_Lp n‖ ^ 2 := by
      have hsum : (P.toTimeLp w - S_Lp n) + S_Lp n = P.toTimeLp w := sub_add_cancel _ _
      conv_lhs => rw [← hsum]
      rw [norm_add_sq_real, horth_s, mul_zero, add_zero]
    nlinarith [norm_nonneg (P.toTimeLp w), norm_nonneg (S_Lp n),
      sq_nonneg ‖P.toTimeLp w - S_Lp n‖]
  have hM_bdd : ∀ n, eLpNorm (M n) 2 canonicalWienerMeasure ≤ ‖P.toTimeLp w‖₊ := by
    intro n
    rw [eLpNorm_congr_ae (hM_ae_Lp n), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      ← Lp.norm_def, hB.norm_wienerIntegralL2, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (hS_norm_le n)
  have hae_lim := hM_mart.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hM_bdd
  have hS_tend : Tendsto S_Lp atTop (𝓝 (P.toTimeLp w)) := by
    have hc_eq (j : ℕ) : c j = ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ := by
      dsimp only [c]
      rw [← P.toTimeLp_haarBasis j, P.inner_toTimeLp]
    have hS_eq : S_Lp = fun n ↦
        ∑ j ∈ Finset.range n, ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j := by
      funext n; simp only [S_Lp, hc_eq]
    rw [hS_eq]
    exact P.tendsto_haarTimeProj (P.toTimeLp w)
  have hwi_tend : Tendsto (fun n ↦ hB.wienerIntegralL2 P.bEndNNReal (S_Lp n)) atTop
      (𝓝 (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w))) :=
    ((hB.wienerIntegralL2 P.bEndNNReal).continuous.tendsto _).comp hS_tend
  have heLp_tend : Tendsto
      (fun n ↦ eLpNorm (M n - ⇑(hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w))) 2
        canonicalWienerMeasure) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦
        ‖hB.wienerIntegralL2 P.bEndNNReal (S_Lp n) -
          hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hwi_tend
    have hcoe : (fun n ↦ ENNReal.ofReal
          ‖hB.wienerIntegralL2 P.bEndNNReal (S_Lp n) -
            hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)‖) =
        fun n ↦ eLpNorm (M n - ⇑(hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w))) 2
          canonicalWienerMeasure := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hM_ae_Lp n,
        Lp.coeFn_sub (hB.wienerIntegralL2 P.bEndNNReal (S_Lp n))
          (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w))] with ω h1 h2
      rw [Pi.sub_apply, h1, h2, Pi.sub_apply]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  have hmeas_wi := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp_tend
  have hmeas_lim := tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((hM_adp n).mono (ℱ.le n)).aestronglyMeasurable) hae_lim
  have hlim_eq : ℱ.limitProcess M canonicalWienerMeasure =ᵐ[canonicalWienerMeasure]
      ⇑(hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)) :=
    tendstoInMeasure_ae_unique hmeas_lim hmeas_wi
  filter_upwards [hae_lim, hlim_eq] with ω h1 h2
  rwa [h2] at h1

private theorem tendsto_drift_series (w : P.CameronMartinSpace) :
    Tendsto
      (fun n ↦ ∑ j ∈ Finset.range n,
        P.cameronMartinInner w (P.haarBasis j) *
          P.cameronMartinInner (CameronMartinSpace.driftElem P) (P.haarBasis j))
      atTop (𝓝 (P.cameronMartinInner w (CameronMartinSpace.driftElem P))) := by
  let S (n : ℕ) : P.CameronMartinSpace :=
    ∑ j ∈ Finset.range n, P.cameronMartinInner w (P.haarBasis j) • P.haarBasis j
  have hto (n : ℕ) : P.toTimeLp (S n) =
      ∑ j ∈ Finset.range n, ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j := by
    dsimp only [S]
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by
        ext t; simp
      rw [hz, P.toTimeLp_smul, zero_smul]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, P.toTimeLp_add, ih,
        P.toTimeLp_smul, P.toTimeLp_haarBasis, ← P.toTimeLp_haarBasis k, P.inner_toTimeLp]
  have hsum_eq (n : ℕ) :
      (∑ j ∈ Finset.range n,
        P.cameronMartinInner w (P.haarBasis j) *
          P.cameronMartinInner (CameronMartinSpace.driftElem P) (P.haarBasis j)) =
      P.cameronMartinInner (S n) (CameronMartinSpace.driftElem P) := by
    rw [← P.inner_toTimeLp, hto n, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, ← P.toTimeLp_haarBasis j, P.inner_toTimeLp,
      P.inner_toTimeLp, P.cameronMartinInner_comm (CameronMartinSpace.driftElem P)]
  simp_rw [hsum_eq]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero
    (g := fun n ↦ ‖P.toTimeLp (S n) - P.toTimeLp w‖ *
      ‖P.toTimeLp (CameronMartinSpace.driftElem P)‖)
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · rw [Real.dist_eq, ← P.inner_toTimeLp, ← P.inner_toTimeLp, ← inner_sub_left]
    exact abs_real_inner_le_norm _ _
  · simp_rw [hto]
    have hnorm : Tendsto
        (fun n ↦ ‖(∑ j ∈ Finset.range n, ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j) -
          P.toTimeLp w‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (P.tendsto_haarTimeProj (P.toTimeLp w))
    have h0 : (0 : ℝ) = 0 * ‖P.toTimeLp (CameronMartinSpace.driftElem P)‖ := by simp
    rw [h0]
    exact hnorm.mul_const _

/-- Under `gbmpFromWiener`, the PWZ partial sums converge almost surely to the Wiener integral
`hB.wienerIntegralL2 b(T) (toTimeLp w)` plus `(w, a)_{C'_{a,b}}`. -/
theorem ae_tendsto_pwzPartialSum_gbmpFromWiener (w : P.CameronMartinSpace) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      Tendsto (fun n ↦ P.pwzPartialSum w n (P.gbmpFromWiener ω)) atTop
        (𝓝 ((isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)) ω +
          P.cameronMartinInner w (CameronMartinSpace.driftElem P))) := by
  have hae_all : ∀ᵐ ω ∂canonicalWienerMeasure, ∀ j : ℕ,
      P.basisStieltjesIntegral j (P.gbmpFromWiener ω) =
        (isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp j)) ω +
          P.cameronMartinInner (CameronMartinSpace.driftElem P) (P.haarBasis j) :=
    ae_all_iff.mpr P.basisStieltjesIntegral_gbmpFromWiener_ae
  filter_upwards [hae_all, P.ae_tendsto_haarMartingale w] with ω hj hmart
  have hpart (n : ℕ) : P.pwzPartialSum w n (P.gbmpFromWiener ω) =
      (∑ j ∈ Finset.range n,
        P.cameronMartinInner w (P.haarBasis j) *
          (isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal (P.haarTimeLp j)) ω) +
      (∑ j ∈ Finset.range n,
        P.cameronMartinInner w (P.haarBasis j) *
          P.cameronMartinInner (CameronMartinSpace.driftElem P) (P.haarBasis j)) := by
    simp only [pwzPartialSum, hj, mul_add, Finset.sum_add_distrib]
  simp_rw [hpart]
  exact hmart.add (P.tendsto_drift_series w)

/-- Almost-everywhere existence of `(w, gbmpFromWiener ω)^~` under `canonicalWienerMeasure`. -/
theorem ae_hasPWZIntegral_gbmpFromWiener (w : P.CameronMartinSpace) :
    ∀ᵐ ω ∂canonicalWienerMeasure, P.HasPWZIntegral w (P.gbmpFromWiener ω) := by
  filter_upwards [P.ae_tendsto_pwzPartialSum_gbmpFromWiener w] with ω hω
  exact ⟨_, hω⟩

/-- Almost-everywhere evaluation `(w, gbmpFromWiener ω)^~ = I(toTimeLp w)(ω) + (w, a)_{C'_{a,b}}`.
-/
theorem pwzIntegral_gbmpFromWiener_ae (w : P.CameronMartinSpace) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      P.pwzIntegral w (P.gbmpFromWiener ω) =
        (isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)) ω +
          P.cameronMartinInner w (CameronMartinSpace.driftElem P) := by
  filter_upwards [P.ae_tendsto_pwzPartialSum_gbmpFromWiener w] with ω hω
  exact P.pwzIntegral_eq_of_tendsto hω

/-- For every `w ∈ C'_{a,b}[0, T]`, the PWZ stochastic integral `(w, x)^~` exists for
`μ`-almost every `x ∈ C_{a,b}[0, T]` (`main.tex` lines 358--359). -/
theorem ae_hasPWZIntegral_gbmpMeasure (w : P.CameronMartinSpace) :
    ∀ᵐ x ∂P.gbmpMeasure, P.HasPWZIntegral w x := by
  unfold HasPWZIntegral
  rw [gbmpMeasure_def, ae_map_iff P.measurable_gbmpFromWiener.aemeasurable
    (measurableSet_exists_tendsto fun n ↦ P.measurable_pwzPartialSum w n)]
  exact P.ae_hasPWZIntegral_gbmpFromWiener w

/-! ### 4. Gaussian distribution, moments, linearity, and special evaluations of `(w, x)^~` -/

/-- Exact Gaussian law `(w, ·)^~ ~ 𝒩((w, a)_{C'_{a,b}}, ‖w‖²_{C'_{a,b}})` under `gbmpMeasure`. -/
theorem hasLaw_pwzIntegral_gbmpMeasure (w : P.CameronMartinSpace) :
    HasLaw (P.pwzIntegral w)
      (gaussianReal (P.cameronMartinInner w (CameronMartinSpace.driftElem P))
        (‖P.toTimeLp w‖₊ ^ 2))
      P.gbmpMeasure := by
  let hB := isPreBrownianReal_wienerCoord
  let μ_w : ℝ := P.cameronMartinInner w (CameronMartinSpace.driftElem P)
  have hcomp : HasLaw
      (fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)) ω + μ_w)
      (gaussianReal μ_w (‖P.toTimeLp w‖₊ ^ 2))
      canonicalWienerMeasure := by
    refine ⟨((Lp.stronglyMeasurable _).aemeasurable).add_const μ_w, ?_⟩
    have hmap_eq : canonicalWienerMeasure.map
        (fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)) ω + μ_w) =
        (canonicalWienerMeasure.map
          (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w))).map (· + μ_w) :=
      (Measure.map_map (measurable_id.add_const μ_w) (Lp.stronglyMeasurable _).measurable).symm
    rw [hmap_eq, (hB.hasLaw_wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)).map_eq,
      gaussianReal_map_add_const, zero_add]
  have hae : P.pwzIntegral w ∘ P.gbmpFromWiener =ᵐ[canonicalWienerMeasure]
      fun ω ↦ (hB.wienerIntegralL2 P.bEndNNReal (P.toTimeLp w)) ω + μ_w :=
    P.pwzIntegral_gbmpFromWiener_ae w
  refine ⟨(P.measurable_pwzIntegral w).aemeasurable, ?_⟩
  rw [gbmpMeasure_def,
    Measure.map_map (P.measurable_pwzIntegral w) P.measurable_gbmpFromWiener,
    Measure.map_congr hae, hcomp.map_eq]

/-- `(w, ·)^~` has a Gaussian law under `gbmpMeasure`. -/
theorem hasGaussianLaw_pwzIntegral_gbmpMeasure (w : P.CameronMartinSpace) :
    HasGaussianLaw (P.pwzIntegral w) P.gbmpMeasure := by
  refine ⟨(P.measurable_pwzIntegral w).aemeasurable, ?_⟩
  rw [(P.hasLaw_pwzIntegral_gbmpMeasure w).map_eq]
  infer_instance

/-- `(w, ·)^~` belongs to `L^p(gbmpMeasure)` for every finite `p : ℝ≥0`. -/
theorem memLp_pwzIntegral_gbmpMeasure (w : P.CameronMartinSpace) (p : ℝ≥0) :
    MemLp (P.pwzIntegral w) p P.gbmpMeasure :=
  (P.hasGaussianLaw_pwzIntegral_gbmpMeasure w).memLp ENNReal.coe_ne_top

/-- `(w, ·)^~` is `gbmpMeasure`-integrable for every `w ∈ C'_{a,b}[0, T]`. -/
theorem integrable_pwzIntegral_gbmpMeasure (w : P.CameronMartinSpace) :
    Integrable (P.pwzIntegral w) P.gbmpMeasure :=
  (P.hasGaussianLaw_pwzIntegral_gbmpMeasure w).integrable

/-- Mean `E_x[(w, x)^~] = (w, a)_{C'_{a,b}}`. -/
theorem integral_pwzIntegral_gbmpMeasure (w : P.CameronMartinSpace) :
    ∫ x, P.pwzIntegral w x ∂P.gbmpMeasure =
      P.cameronMartinInner w (CameronMartinSpace.driftElem P) := by
  rw [(P.hasLaw_pwzIntegral_gbmpMeasure w).integral_eq, integral_id_gaussianReal]

/-- Variance `Var[(w, ·)^~] = ‖w‖²_{C'_{a,b}}`. -/
theorem variance_pwzIntegral_gbmpMeasure (w : P.CameronMartinSpace) :
    Var[P.pwzIntegral w; P.gbmpMeasure] = P.cameronMartinNormSq w := by
  have hl := P.hasLaw_pwzIntegral_gbmpMeasure w
  have hv : Var[P.pwzIntegral w; P.gbmpMeasure] =
      Var[id; gaussianReal (P.cameronMartinInner w (CameronMartinSpace.driftElem P))
        (‖P.toTimeLp w‖₊ ^ 2)] :=
    hl.variance_eq
  rw [hv, variance_id_gaussianReal, NNReal.coe_pow, coe_nnNorm, P.norm_sq_toTimeLp]

/-- Almost-sure additivity `(w₁ + w₂, x)^~ = (w₁, x)^~ + (w₂, x)^~` under `gbmpMeasure`. -/
theorem pwzIntegral_add_ae (w₁ w₂ : P.CameronMartinSpace) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.pwzIntegral (w₁ + w₂) x = P.pwzIntegral w₁ x + P.pwzIntegral w₂ x := by
  filter_upwards [P.ae_hasPWZIntegral_gbmpMeasure w₁,
    P.ae_hasPWZIntegral_gbmpMeasure w₂] with x ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  have hsum : Tendsto (fun n ↦ P.pwzPartialSum (w₁ + w₂) n x) atTop (𝓝 (L₁ + L₂)) := by
    have heq (n : ℕ) : P.pwzPartialSum (w₁ + w₂) n x =
        P.pwzPartialSum w₁ n x + P.pwzPartialSum w₂ n x := by
      simp only [pwzPartialSum, P.cameronMartinInner_add_left, add_mul, Finset.sum_add_distrib]
    simp_rw [heq]
    exact hL₁.add hL₂
  exact P.pwzIntegral_eq_of_tendsto hsum |>.trans (by
    rw [P.pwzIntegral_eq_of_tendsto hL₁, P.pwzIntegral_eq_of_tendsto hL₂])

/-- Almost-sure homogeneity `(c • w, x)^~ = c * (w, x)^~` under `gbmpMeasure`. -/
theorem pwzIntegral_smul_ae (c : ℝ) (w : P.CameronMartinSpace) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.pwzIntegral (c • w) x = c * P.pwzIntegral w x := by
  filter_upwards [P.ae_hasPWZIntegral_gbmpMeasure w] with x ⟨L, hL⟩
  have hsmul : Tendsto (fun n ↦ P.pwzPartialSum (c • w) n x) atTop (𝓝 (c * L)) := by
    have heq (n : ℕ) : P.pwzPartialSum (c • w) n x = c * P.pwzPartialSum w n x := by
      simp only [pwzPartialSum, P.cameronMartinInner_smul_left, mul_assoc, Finset.mul_sum]
    simp_rw [heq]
    exact hL.const_mul c
  rw [P.pwzIntegral_eq_of_tendsto hsmul, P.pwzIntegral_eq_of_tendsto hL]

/-- Convergence of the PWZ partial sums to `(w, u)_{C'_{a,b}}` on every `u ∈ C'_{a,b}[0, T]`. -/
theorem tendsto_pwzPartialSum_toPath (w u : P.CameronMartinSpace) :
    Tendsto (fun n ↦ P.pwzPartialSum w n u.toPath) atTop (𝓝 (P.cameronMartinInner w u)) := by
  let S (n : ℕ) : P.CameronMartinSpace :=
    ∑ j ∈ Finset.range n, P.cameronMartinInner w (P.haarBasis j) • P.haarBasis j
  have hto (n : ℕ) : P.toTimeLp (S n) =
      ∑ j ∈ Finset.range n, ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j := by
    dsimp only [S]
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by
        ext t; simp
      rw [hz, P.toTimeLp_smul, zero_smul]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, P.toTimeLp_add, ih,
        P.toTimeLp_smul, P.toTimeLp_haarBasis, ← P.toTimeLp_haarBasis k, P.inner_toTimeLp]
  have hsum_eq (n : ℕ) : P.pwzPartialSum w n u.toPath = P.cameronMartinInner (S n) u := by
    rw [← P.inner_toTimeLp, hto n, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [basisStieltjesIntegral_toPath, inner_smul_left, RCLike.conj_to_real,
      ← P.toTimeLp_haarBasis j, P.inner_toTimeLp, P.inner_toTimeLp, P.cameronMartinInner_comm u]
  simp_rw [hsum_eq]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero
    (g := fun n ↦ ‖P.toTimeLp (S n) - P.toTimeLp w‖ * ‖P.toTimeLp u‖)
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · rw [Real.dist_eq, ← P.inner_toTimeLp, ← P.inner_toTimeLp, ← inner_sub_left]
    exact abs_real_inner_le_norm _ _
  · simp_rw [hto]
    have hnorm : Tendsto
        (fun n ↦ ‖(∑ j ∈ Finset.range n, ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j) -
          P.toTimeLp w‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (P.tendsto_haarTimeProj (P.toTimeLp w))
    have h0 : (0 : ℝ) = 0 * ‖P.toTimeLp u‖ := by simp
    rw [h0]
    exact hnorm.mul_const _

/-- Deterministic PWZ existence: for every `w, u ∈ C'_{a,b}[0, T]`, `(w, u)^~` exists
(`main.tex` line 1033). -/
theorem hasPWZIntegral_toPath (w u : P.CameronMartinSpace) :
    P.HasPWZIntegral w u.toPath :=
  ⟨P.cameronMartinInner w u, P.tendsto_pwzPartialSum_toPath w u⟩

/-- For every `w, u ∈ C'_{a,b}[0, T]`, `(w, u)^~ = (w, u)_{C'_{a,b}}` (`main.tex` line 1033). -/
theorem pwzIntegral_toPath (w u : P.CameronMartinSpace) :
    P.pwzIntegral w u.toPath = P.cameronMartinInner w u :=
  P.pwzIntegral_eq_of_tendsto (P.tendsto_pwzPartialSum_toPath w u)

theorem pwzPartialSum_add_path (w : P.CameronMartinSpace) (n : ℕ) (x y : PathSpace P) :
    P.pwzPartialSum w n (x + y) = P.pwzPartialSum w n x + P.pwzPartialSum w n y := by
  simp only [pwzPartialSum, P.basisStieltjesIntegral_add, mul_add, Finset.sum_add_distrib]

theorem pwzPartialSum_smul_path (w : P.CameronMartinSpace) (n : ℕ) (c : ℝ) (x : PathSpace P) :
    P.pwzPartialSum w n (c • x) = c * P.pwzPartialSum w n x := by
  simp only [pwzPartialSum, P.basisStieltjesIntegral_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem hasPWZIntegral_add_toPath_iff (w u : P.CameronMartinSpace) (x : PathSpace P) :
    P.HasPWZIntegral w (x + u.toPath) ↔ P.HasPWZIntegral w x := by
  have hu := P.tendsto_pwzPartialSum_toPath w u
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L - P.cameronMartinInner w u, ?_⟩
    have heq (n : ℕ) : P.pwzPartialSum w n x =
        P.pwzPartialSum w n (x + u.toPath) - P.pwzPartialSum w n u.toPath := by
      rw [P.pwzPartialSum_add_path]; ring
    simp_rw [heq]
    exact hL.sub hu
  · rintro ⟨L, hL⟩
    refine ⟨L + P.cameronMartinInner w u, ?_⟩
    simp_rw [P.pwzPartialSum_add_path]
    exact hL.add hu

theorem pwzIntegral_add_toPath_of_hasPWZIntegral {w u : P.CameronMartinSpace} {x : PathSpace P}
    (hx : P.HasPWZIntegral w x) :
    P.pwzIntegral w (x + u.toPath) = P.pwzIntegral w x + P.cameronMartinInner w u := by
  obtain ⟨L, hL⟩ := hx
  have hsum : Tendsto (fun n ↦ P.pwzPartialSum w n (x + u.toPath)) atTop
      (𝓝 (L + P.cameronMartinInner w u)) := by
    simp_rw [P.pwzPartialSum_add_path]
    exact hL.add (P.tendsto_pwzPartialSum_toPath w u)
  rw [P.pwzIntegral_eq_of_tendsto hsum, P.pwzIntegral_eq_of_tendsto hL]

theorem pwzIntegral_add_toPath_of_not_hasPWZIntegral {w u : P.CameronMartinSpace}
    {x : PathSpace P} (hx : ¬ P.HasPWZIntegral w x) :
    P.pwzIntegral w (x + u.toPath) = 0 := by
  refine P.pwzIntegral_eq_zero_of_not_hasPWZIntegral ?_
  rwa [P.hasPWZIntegral_add_toPath_iff]

@[simp, grind =]
theorem pwzIntegral_zero_path (w : P.CameronMartinSpace) :
    P.pwzIntegral w 0 = 0 := by
  have h0 : Tendsto (fun n ↦ P.pwzPartialSum w n 0) atTop (𝓝 0) := by
    simp [pwzPartialSum]
  exact P.pwzIntegral_eq_of_tendsto h0

theorem hasPWZIntegral_smul_path_iff (w : P.CameronMartinSpace) {c : ℝ} (hc : c ≠ 0)
    (x : PathSpace P) :
    P.HasPWZIntegral w (c • x) ↔ P.HasPWZIntegral w x := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨c⁻¹ * L, ?_⟩
    have heq (n : ℕ) : P.pwzPartialSum w n x = c⁻¹ * P.pwzPartialSum w n (c • x) := by
      rw [P.pwzPartialSum_smul_path, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    simp_rw [heq]
    exact hL.const_mul c⁻¹
  · rintro ⟨L, hL⟩
    refine ⟨c * L, ?_⟩
    simp_rw [P.pwzPartialSum_smul_path]
    exact hL.const_mul c

theorem pwzIntegral_smul_path (w : P.CameronMartinSpace) (c : ℝ) (x : PathSpace P) :
    P.pwzIntegral w (c • x) = c * P.pwzIntegral w x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hx : P.HasPWZIntegral w x
    · obtain ⟨L, hL⟩ := hx
      have hsc : Tendsto (fun n ↦ P.pwzPartialSum w n (c • x)) atTop (𝓝 (c * L)) := by
        simp_rw [P.pwzPartialSum_smul_path]
        exact hL.const_mul c
      rw [P.pwzIntegral_eq_of_tendsto hsc, P.pwzIntegral_eq_of_tendsto hL]
    · have hnot : ¬ P.HasPWZIntegral w (c • x) := by
        rwa [P.hasPWZIntegral_smul_path_iff w hc x]
      rw [P.pwzIntegral_eq_zero_of_not_hasPWZIntegral hnot,
        P.pwzIntegral_eq_zero_of_not_hasPWZIntegral hx, mul_zero]

/-- Step-function PWZ identity `(Φ_t, x)^~ = x(t)` for `μ`-almost every `x ∈ C_{a,b}[0, T]`
(`main.tex` lines 396 and 429). -/
theorem pwzIntegral_stepCM_ae (t : P.TimeInterval) :
    ∀ᵐ x ∂P.gbmpMeasure, P.pwzIntegral (P.stepCM t) x = PathSpace.eval t x := by
  rw [gbmpMeasure_def, ae_map_iff P.measurable_gbmpFromWiener.aemeasurable
    (measurableSet_eq_fun (P.measurable_pwzIntegral (P.stepCM t)) (PathSpace.measurable_eval t))]
  have hb_le : P.bNNReal t ≤ P.bEndNNReal := by
    rw [← NNReal.coe_le_coe, P.coe_bNNReal, coe_bEndNNReal]
    exact P.monotoneOn_b t.2 (right_mem_Icc.mpr P.hT.le) t.2.2
  have hae_w := P.wiener_sub_eq_wienerIntegralL2_ae (zero_le : (0 : ℝ≥0) ≤ P.bNNReal t) hb_le
  have hsub_drift := P.eval_sub_eq_inner_toTimeLp (CameronMartinSpace.driftElem P)
    (Subtype.mk_le_mk.mpr (by rw [P.coe_zeroTime]; exact t.2.1) : P.zeroTime ≤ t)
  have hae_drift :
      P.cameronMartinInner (P.stepCM t) (CameronMartinSpace.driftElem P) = P.a t.1 := by
    rw [P.bNNReal_zero] at hsub_drift
    rw [P.cameronMartinInner_comm, ← P.inner_toTimeLp, P.toTimeLp_stepCM, ← hsub_drift,
      CameronMartinSpace.toPath_driftElem, PathSpace.eval_driftPath, PathSpace.eval_driftPath,
      P.coe_zeroTime, P.ha_zero, sub_zero]
  filter_upwards [P.pwzIntegral_gbmpFromWiener_ae (P.stepCM t), hae_w] with ω hpwz hw
  rw [hpwz, P.toTimeLp_stepCM, ← hw, hae_drift, P.eval_gbmpFromWiener]

end GBMPParams

end Papers.arxiv_2104_06542
