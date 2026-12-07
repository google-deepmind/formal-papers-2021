module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.EffectiveDiffusivityLp

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Itô–Taylor Cross-Term Estimate (lines 706–723) for `arxiv-2106.00953`

This module formalizes the one-step Itô–Taylor expansion and uniform $\mathcal{O}(1/N)$
cross-term error estimate (lines 706–723) from Section 4.4 (`sec:EstimateEffectiveDiffusivity`)
of `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):

1. **Cross-term kernel**: `crossTermIntegrand`, `continuous_crossTermIntegrand`, and
   `integral_schemePath2D_cross_eq`.
2. **Uniform Itô–Taylor bound**: `ito_taylor_cross_term_pointwise` (third-order Taylor expansion
   with Gaussian parity cancellation and uniform $C^3$ bounds) and `ito_taylor_cross_term_le`
   for both components `c = 0` (`discreteCell1`) and `c = 1` (`shiftedVel2`).

## Main declarations

* `Papers.«arxiv-2106.00953».crossTermIntegrand`,
  `Papers.«arxiv-2106.00953».continuous_crossTermIntegrand`,
  `Papers.«arxiv-2106.00953».integral_schemePath2D_cross_eq`
* `Papers.«arxiv-2106.00953».ito_taylor_cross_term_pointwise`,
  `Papers.«arxiv-2106.00953».ito_taylor_cross_term_le`,
  `Papers.«arxiv-2106.00953».ito_taylor_cross_term_zero_le`,
  `Papers.«arxiv-2106.00953».ito_taylor_cross_term_one_le`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 4.4 (`sec:EstimateEffectiveDiffusivity`), lines 706–727.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section ItoTaylorCrossTerm

private abbrev probP2D : Measure (ℕ → Fin 2 → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)

/-- Normalized one-step cross-term expectation kernel
$(1/\Delta t)\,\mathbb{E}[w(t_{k+1}, X^{k+1})(X^{k+1}_c - X^k_c) \mid (t_k, X^k) = p]$ on
`SpaceTimeTorus 2`. -/
def crossTermIntegrand (v : VelocityField 2) (σ : ℝ) (N : ℕ) (c : Fin 2)
    (g w : SpaceTimeTorus 2 → ℝ) (p : SpaceTimeTorus 2) : ℝ :=
  let dt : ℝ := 1 / (N : ℝ)
  (N : ℝ) * ∫ ζ : Fin 2 → ℝ,
    w (p.1 + (dt : UnitAddCircle),
        torusStepDet2D v dt p.1 p.2 + fun i ↦ ((σ * Real.sqrt dt * ζ i : ℝ) : UnitAddCircle)) *
      (dt * g (p.1 + ((dt / 2 : ℝ) : UnitAddCircle), p.2) + σ * Real.sqrt dt * ζ c)
    ∂stdGaussian2D

/-- Continuity of `crossTermIntegrand` on `SpaceTimeTorus 2` when `g` and `w` are continuous. -/
theorem continuous_crossTermIntegrand (v : VelocityField 2) (σ : ℝ) (N : ℕ) (c : Fin 2)
    {g w : SpaceTimeTorus 2 → ℝ} (hg : Continuous g) (hw : Continuous w) :
    Continuous (crossTermIntegrand v σ N c g w) := by
  let dt : ℝ := 1 / (N : ℝ)
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  let Mgnn : ℝ := max Mg 0
  let Mwnn : ℝ := max Mw 0
  have hMg_bd : ∀ q, |g q| ≤ Mgnn := fun q ↦
    (Real.norm_eq_abs _ ▸ hMg q (mem_univ q)).trans (le_max_left _ _)
  have hMw_bd : ∀ q, |w q| ≤ Mwnn := fun q ↦
    (Real.norm_eq_abs _ ▸ hMw q (mem_univ q)).trans (le_max_left _ _)
  refine continuous_const.mul ?_
  let F : SpaceTimeTorus 2 → (Fin 2 → ℝ) → ℝ := fun p ζ ↦
    w (p.1 + (dt : UnitAddCircle),
        torusStepDet2D v dt p.1 p.2 + fun i ↦ ((σ * Real.sqrt dt * ζ i : ℝ) : UnitAddCircle)) *
      (dt * g (p.1 + ((dt / 2 : ℝ) : UnitAddCircle), p.2) + σ * Real.sqrt dt * ζ c)
  let bound : (Fin 2 → ℝ) → ℝ := fun ζ ↦ Mwnn * (dt * Mgnn + |σ| * Real.sqrt dt * (1 + ‖ζ‖))
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) stdGaussian2D := fun p ↦ by
    refine Continuous.aestronglyMeasurable ?_
    refine (hw.comp (continuous_const.prodMk (continuous_const.add
      (continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp
        (continuous_const.mul (continuous_apply i)))))).mul
      (continuous_const.add (continuous_const.mul (continuous_apply c)))
  have hF_cont : ∀ᵐ ζ ∂stdGaussian2D, Continuous (fun p ↦ F p ζ) :=
    Eventually.of_forall fun ζ ↦ by
      refine (hw.comp ((continuous_fst.add continuous_const).prodMk
        ((continuous_torusStepDet2D v dt).add continuous_const))).mul
        ((continuous_const.mul (hg.comp ((continuous_fst.add continuous_const).prodMk
          continuous_snd))).add continuous_const)
  have hF_bd : ∀ p : SpaceTimeTorus 2, ∀ᵐ ζ ∂stdGaussian2D, ‖F p ζ‖ ≤ bound ζ := fun p ↦
    Eventually.of_forall fun ζ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hMw_bd _) ?_ (abs_nonneg _) (le_max_right _ _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by dsimp only [dt]; positivity), abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg dt)]
      have hζ : |ζ c| ≤ 1 + ‖ζ‖ := by
        have := norm_le_pi_norm ζ c; rw [Real.norm_eq_abs] at this; linarith
      have hg_bd : dt * |g (p.1 + ((dt / 2 : ℝ) : UnitAddCircle), p.2)| ≤ dt * Mgnn :=
        mul_le_mul_of_nonneg_left (hMg_bd _) (by dsimp only [dt]; positivity)
      have hζ_bd : |σ| * Real.sqrt dt * |ζ c| ≤ |σ| * Real.sqrt dt * (1 + ‖ζ‖) :=
        mul_le_mul_of_nonneg_left hζ (by positivity)
      exact add_le_add hg_bd hζ_bd
  have h1_int : Integrable (fun ζ : Fin 2 → ℝ ↦ |σ| * Real.sqrt dt * (1 + ‖ζ‖)) stdGaussian2D := by
    refine ((integrable_one_add_norm_pow_stdGaussian2D 1).const_mul
      (|σ| * Real.sqrt dt)).congr ?_
    exact Eventually.of_forall fun ζ ↦ by simp only [pow_one]
  have hbound_int : Integrable bound stdGaussian2D := by
    exact ((integrable_const (dt * Mgnn)).add h1_int).const_mul Mwnn
  exact continuous_of_dominated hF_meas hF_bd hbound_int hF_cont

/-- Pathwise conditioning identity for the one-step cross term:
`N * E[w(t_{k+1}, X^{k+1}) * (X^{k+1} c - X^k c)] = E[crossTermIntegrand ... (t_k, X^k)]`. -/
theorem integral_schemePath2D_cross_eq (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    (x₀ : Fin 2 → ℝ) (c : Fin 2) {w : SpaceTimeTorus 2 → ℝ} (hw : IsSmoothSpaceTime 2 w)
    (k : ℕ) :
    let dt : ℝ := 1 / (N : ℝ)
    (N : ℝ) * ∫ ξ,
        w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
          (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c)
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) =
      ∫ ξ, crossTermIntegrand v σ N c (driftAtStep v dt c) w
        (spaceTimeLift ((k : ℝ) * dt) (schemePath2D v σ dt ξ x₀ k))
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  intro dt
  let g := driftAtStep v dt c
  have hg_sm := driftAtStep_smooth v dt c
  obtain ⟨Mg, hMg_nn, hMg⟩ := hg_sm.exists_abs_le
  obtain ⟨Mw, hMw_nn, hMw⟩ := hw.exists_abs_le
  have hdt_nn : 0 ≤ dt := by dsimp only [dt]; positivity
  let τk : ℝ := (k : ℝ) * dt
  let Φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦
    w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (liftStep2D v σ dt τk q.2 q.1)) *
      (dt * g (spaceTimeLift (τk + dt / 2) q.1) + σ * Real.sqrt dt * q.2 c)
  have hΦ_meas : Measurable Φ :=
    (hw.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
      (measurable_liftStep2D_prod v σ dt τk)))).mul
      ((measurable_const.mul ((measurable_driftAtStep_on_x v dt (τk + dt / 2) c).comp
        measurable_fst)).add (measurable_const.mul ((measurable_pi_apply c).comp measurable_snd)))
  have hΦ_bd : ∀ x ζ : Fin 2 → ℝ,
      |Φ (x, ζ)| ≤ Mw * (dt * Mg + |σ| * Real.sqrt dt) * (1 + ‖x‖) * (1 + ‖ζ‖) ^ 1 :=
    fun x ζ ↦ by
      rw [pow_one, abs_mul]
      have hζ : |ζ c| ≤ 1 + ‖ζ‖ := by
        have := norm_le_pi_norm ζ c; rw [Real.norm_eq_abs] at this; linarith
      have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h2 : |dt * g (spaceTimeLift (τk + dt / 2) x) + σ * Real.sqrt dt * ζ c| ≤
          (dt * Mg + |σ| * Real.sqrt dt) * (1 + ‖ζ‖) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hdt_nn, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg dt)]
        have h1 : dt * |g (spaceTimeLift (τk + dt / 2) x)| ≤ dt * Mg * (1 + ‖ζ‖) := by
          calc dt * |g (spaceTimeLift (τk + dt / 2) x)| ≤ dt * Mg := by gcongr; exact hMg _
            _ ≤ dt * Mg * (1 + ‖ζ‖) :=
              le_mul_of_one_le_right (mul_nonneg hdt_nn hMg_nn) (by linarith [norm_nonneg ζ])
        have h3 : |σ| * Real.sqrt dt * |ζ c| ≤ |σ| * Real.sqrt dt * (1 + ‖ζ‖) := by gcongr
        linarith
      calc |w _| * |dt * g _ + σ * Real.sqrt dt * ζ c|
          ≤ Mw * ((dt * Mg + |σ| * Real.sqrt dt) * (1 + ‖ζ‖)) :=
            mul_le_mul (hMw _) h2 (abs_nonneg _) hMw_nn
        _ ≤ Mw * ((dt * Mg + |σ| * Real.sqrt dt) * (1 + ‖ζ‖)) * (1 + ‖x‖) :=
            le_mul_of_one_le_right (by positivity) hx
        _ = Mw * (dt * Mg + |σ| * Real.sqrt dt) * (1 + ‖x‖) * (1 + ‖ζ‖) := by ring
  have hcond := (integrable_schemePath2DFrom_comp_noise v σ dt 0 x₀ k hΦ_meas hΦ_bd).2
  have hinner : ∀ x : Fin 2 → ℝ,
      (N : ℝ) * (∫ ζ : Fin 2 → ℝ, Φ (x, ζ) ∂stdGaussian2D) =
        crossTermIntegrand v σ N c g w (spaceTimeLift τk x) := fun x ↦ by
    dsimp only [crossTermIntegrand, Φ]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    have hτ1 : (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle) =
        (spaceTimeLift τk x).1 + (dt : UnitAddCircle) := by
      simp only [spaceTimeLift_apply, τk, ← QuotientAddGroup.mk_add]; congr 1; push_cast; ring
    have hτ2 : ((τk + dt / 2 : ℝ) : UnitAddCircle) =
        (spaceTimeLift τk x).1 + ((dt / 2 : ℝ) : UnitAddCircle) := by
      simp only [spaceTimeLift_apply, ← QuotientAddGroup.mk_add]
    have hdet := torusStepDet2D_coe v dt τk x
    have hsp : (spaceTimeLift τk x).2 = fun i ↦ (x i : UnitAddCircle) := by rw [spaceTimeLift_apply]
    have hw_arg : spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (liftStep2D v σ dt τk ζ x) =
        ((spaceTimeLift τk x).1 + (dt : UnitAddCircle),
          torusStepDet2D v dt (spaceTimeLift τk x).1 (spaceTimeLift τk x).2 +
            fun i ↦ ((σ * Real.sqrt dt * ζ i : ℝ) : UnitAddCircle)) := by
      rw [spaceTimeLift_apply, hτ1]
      refine Prod.ext rfl (funext fun i ↦ ?_)
      have hspτ : (spaceTimeLift τk x).1 = (τk : UnitAddCircle) := by rw [spaceTimeLift_apply]
      dsimp only [Pi.add_apply]
      rw [hsp, liftStep2D_apply, QuotientAddGroup.mk_add, hspτ, congrFun hdet i]
    have hg_arg : spaceTimeLift (τk + dt / 2) x =
        ((spaceTimeLift τk x).1 + ((dt / 2 : ℝ) : UnitAddCircle), (spaceTimeLift τk x).2) := by
      rw [spaceTimeLift_apply, hsp]; exact Prod.ext hτ2 rfl
    dsimp only
    rw [hw_arg, hg_arg]
  have hleft_eq : (fun ξ : ℕ → Fin 2 → ℝ ↦
      Φ (schemePath2DFrom v σ dt 0 ξ x₀ k, ξ k)) =
      fun ξ ↦ w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
        (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) := by
    ext ξ
    have hs := schemePath2D_step_sub_eq v σ dt ξ x₀ k c
    have htime : τk + dt / 2 = ((k : ℝ) + 1 / 2) * dt := by dsimp only [τk]; ring
    rw [← htime] at hs
    dsimp only [Φ]
    rw [← schemePath2D_def v σ dt ξ x₀, hs, schemePath2D_succ]
  rw [hleft_eq] at hcond
  simp_rw [← schemePath2D_def v σ dt _ x₀] at hcond
  rw [hcond, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ hinner _)

private lemma fderiv_liftFun2_unitVec {w : SpaceTimeTorus 2 → ℝ} (hw : IsSmoothSpaceTime 2 w)
    (c : Fin 2) (q : STVec) :
    fderiv ℝ (liftFun2 w) q ((0 : ℝ), (Pi.single c (1 : ℝ) : Fin 2 → ℝ)) =
      liftFun2 (partialSpace c w) q := by
  have hd : HasDerivAt (fun s : ℝ ↦ q + s • ((0 : ℝ), (Pi.single c (1 : ℝ) : Fin 2 → ℝ)))
      ((0 : ℝ), (Pi.single c (1 : ℝ) : Fin 2 → ℝ)) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ),
      (Pi.single c (1 : ℝ) : Fin 2 → ℝ))).const_add q
    simpa only [one_smul] using h
  have hcomp := ((contDiff_liftFun2 hw).differentiable (by decide)
    (q + (0 : ℝ) • ((0 : ℝ), (Pi.single c (1 : ℝ) : Fin 2 → ℝ)))).hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [zero_smul, add_zero] at hcomp
  have hfn : (fun s : ℝ ↦ liftFun2 w (q + s • ((0 : ℝ), (Pi.single c (1 : ℝ) : Fin 2 → ℝ)))) =
      fun s : ℝ ↦ w ((spaceTimeLift q.1 q.2).1, fun j ↦ (spaceTimeLift q.1 q.2).2 j +
        if j = c then (s : UnitAddCircle) else 0) := funext fun s ↦ by
    simp only [liftFun2_apply, spaceTimeLift_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply]
    congr 2; ext j; by_cases hj : j = c <;> simp [hj, QuotientAddGroup.mk_add]
  rw [← hcomp.deriv]
  dsimp only [Function.comp_def]
  rw [hfn, liftFun2_apply, partialSpace_apply]

private lemma iteratedDeriv_comp_affine {W : STVec → ℝ} (hW : ContDiff ℝ ∞ W) (q u : STVec)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ W (q + s • u)) t =
      iteratedFDeriv ℝ k W (q + t • u) (fun _ ↦ u) := by
  let ι : ℝ →ᴬ[ℝ] STVec :=
    { toFun := fun s ↦ q + s • u
      linear := LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) u
      map_vadd' := fun p v ↦ by simp [add_smul, add_comm, add_assoc]
      cont := by fun_prop }
  have hι_eval : ι.contLinear 1 = u := by simp [ι]
  have hTS := hW.ftaylorSeries
  have hTS_comp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (W ∘ ⇑ι)
      (fun y n ↦ (ftaylorSeries ℝ W (ι y) n).compContinuousLinearMap fun _ ↦ ι.contLinear) :=
    hasFTaylorSeriesUpToOn_univ_iff.mp
      ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ι)
  have hcomp1 := hTS_comp.eq_iteratedFDeriv (m := k) (by simp) t
  have hcomp2 : ftaylorSeries ℝ W (ι t) k = iteratedFDeriv ℝ k W (ι t) :=
    hTS.eq_iteratedFDeriv (m := k) (by simp) (ι t)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change (iteratedFDeriv ℝ k (W ∘ ⇑ι) t) (fun _ ↦ (1 : ℝ)) = _
  rw [← hcomp1, ContinuousMultilinearMap.compContinuousLinearMap_apply, hι_eval, hcomp2]
  rfl

private lemma cmm_fin2_add (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ STVec) ℝ)
    (a b : STVec) :
    M (fun _ ↦ a + b) = M (fun _ ↦ a) + M ![a, b] + M ![b, a] + M (fun _ ↦ b) := by
  have h0 : (fun _ : Fin 2 ↦ a + b) = Function.update ![0, a + b] 0 (a + b) := by
    funext i; fin_cases i <;> rfl
  have h0a : Function.update ![0, a + b] 0 a = Function.update ![a, 0] 1 (a + b) := by
    funext i; fin_cases i <;> rfl
  have h0b : Function.update ![0, a + b] 0 b = Function.update ![b, 0] 1 (a + b) := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![a, 0] 1 a = fun _ ↦ a := by funext i; fin_cases i <;> rfl
  have h2 : Function.update ![a, 0] 1 b = ![a, b] := by funext i; fin_cases i <;> rfl
  have h3 : Function.update ![b, 0] 1 a = ![b, a] := by funext i; fin_cases i <;> rfl
  have h4 : Function.update ![b, 0] 1 b = fun _ ↦ b := by funext i; fin_cases i <;> rfl
  rw [h0, M.map_update_add, h0a, h0b, M.map_update_add, M.map_update_add, h1, h2, h3, h4]; ring

private lemma cmm_fin2_neg (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ STVec) ℝ)
    (a : STVec) : M (fun _ ↦ -a) = M (fun _ ↦ a) := by
  have h : (fun _ : Fin 2 ↦ -a) = fun i : Fin 2 ↦ (-1 : ℝ) • a := by
    funext i; simp
  rw [h, M.map_smul_univ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ a)]
  simp

private lemma abs_cmm2_le {M : STVec [×2]→L[ℝ] ℝ} {B2 a b : ℝ} (hB2 : 0 ≤ B2) (hM : ‖M‖ ≤ B2)
    (ha : 0 ≤ a) {u v : STVec} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    |M ![u, v]| ≤ B2 * a * b := by
  rw [← Real.norm_eq_abs]
  refine (M.le_opNorm ![u, v]).trans ?_
  rw [Fin.prod_univ_two]
  exact (mul_le_mul hM (mul_le_mul hu hv (norm_nonneg _) ha) (by positivity) hB2).trans_eq
    (by ring)

private lemma itoT2_pt_bound {W : STVec → ℝ} {q uDet uNoiseζ : STVec}
    {B2 Cd σ h dt g_mid Mg : ℝ} {c : Fin 2} {ζ : Fin 2 → ℝ}
    (hB2 : 0 ≤ B2) (hCd : 0 ≤ Cd) (hdt : 0 ≤ dt) (hh : 0 ≤ h) (hh_sq : h ^ 2 = dt)
    (hMg : 0 ≤ Mg) (hg : |g_mid| ≤ Mg) (h2 : ‖iteratedFDeriv ℝ 2 W q‖ ≤ B2)
    (huDet : ‖uDet‖ ≤ Cd * dt) (huNoise : ‖uNoiseζ‖ ≤ |σ| * h * ‖ζ‖) :
    |(1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet) * (dt * g_mid) +
        (iteratedFDeriv ℝ 2 W q ![uDet, uNoiseζ] +
          iteratedFDeriv ℝ 2 W q ![uNoiseζ, uDet]) * (σ * h * ζ c) +
        iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoiseζ) * (dt * g_mid))| ≤
      ((1 / 2 : ℝ) * B2 * Cd ^ 2 * dt ^ 3 * Mg + B2 * Cd * σ ^ 2 * dt ^ 2 +
        (1 / 2 : ℝ) * B2 * σ ^ 2 * dt ^ 2 * Mg) * (1 + ‖ζ‖) ^ 2 := by
  have h1ζ : 1 ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have h12 : 1 ≤ (1 + ‖ζ‖) ^ 2 := one_le_pow₀ h1ζ
  have hp3 : ‖uNoiseζ‖ ≤ |σ| * h * (1 + ‖ζ‖) :=
    huNoise.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ζ]) (by positivity))
  have heq_d : (fun _ : Fin 2 ↦ uDet) = ![uDet, uDet] := by funext i; fin_cases i <;> rfl
  have heq_n : (fun _ : Fin 2 ↦ uNoiseζ) = ![uNoiseζ, uNoiseζ] := by funext i; fin_cases i <;> rfl
  have h20 : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet)| ≤ B2 * (Cd * dt) ^ 2 := by
    rw [heq_d]; exact (abs_cmm2_le hB2 h2 (by positivity) huDet huDet).trans_eq (by ring)
  have h21 : |iteratedFDeriv ℝ 2 W q ![uDet, uNoiseζ]| ≤
      B2 * (Cd * dt) * (|σ| * h * (1 + ‖ζ‖)) :=
    abs_cmm2_le hB2 h2 (by positivity) huDet hp3
  have h22 : |iteratedFDeriv ℝ 2 W q ![uNoiseζ, uDet]| ≤
      B2 * (|σ| * h * (1 + ‖ζ‖)) * (Cd * dt) :=
    abs_cmm2_le hB2 h2 (by positivity) hp3 huDet
  have h23 : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoiseζ)| ≤ B2 * (|σ| * h * (1 + ‖ζ‖)) ^ 2 := by
    rw [heq_n]; exact (abs_cmm2_le hB2 h2 (by positivity) hp3 hp3).trans_eq (by ring)
  have hζ1 : |ζ c| ≤ 1 + ‖ζ‖ := by
    have := norm_le_pi_norm ζ c; rw [Real.norm_eq_abs] at this; linarith
  have ha : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet) * (dt * g_mid)| ≤
      B2 * (Cd * dt) ^ 2 * (dt * Mg) * (1 + ‖ζ‖) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hdt]
    exact (mul_le_mul h20 (mul_le_mul_of_nonneg_left hg hdt) (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) h12)
  have hb : |(iteratedFDeriv ℝ 2 W q ![uDet, uNoiseζ] +
        iteratedFDeriv ℝ 2 W q ![uNoiseζ, uDet]) * (σ * h * ζ c)| ≤
      2 * (B2 * (Cd * dt) * (|σ| * h * (1 + ‖ζ‖))) * (|σ| * h * (1 + ‖ζ‖)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh]
    refine mul_le_mul ((abs_add_le _ _).trans (by linarith)) (by gcongr) (by positivity)
      (by positivity)
  have hc : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoiseζ) * (dt * g_mid)| ≤
      B2 * (|σ| * h * (1 + ‖ζ‖)) ^ 2 * (dt * Mg) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hdt]
    exact mul_le_mul h23 (mul_le_mul_of_nonneg_left hg hdt) (by positivity) (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |_ + _ + _|
      ≤ (1 / 2 : ℝ) * (|_ + _| + |_|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * ((|_| + |_|) + |_|) := by gcongr; exact abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ((B2 * (Cd * dt) ^ 2 * (dt * Mg) * (1 + ‖ζ‖) ^ 2 +
          2 * (B2 * (Cd * dt) * (|σ| * h * (1 + ‖ζ‖))) * (|σ| * h * (1 + ‖ζ‖))) +
          B2 * (|σ| * h * (1 + ‖ζ‖)) ^ 2 * (dt * Mg)) := by gcongr
    _ = ((1 / 2 : ℝ) * B2 * Cd ^ 2 * dt ^ 3 * Mg + B2 * Cd * (|σ| ^ 2) * (h ^ 2 * dt) +
          (1 / 2 : ℝ) * B2 * (|σ| ^ 2) * (h ^ 2 * dt) * Mg) * (1 + ‖ζ‖) ^ 2 := by ring
    _ = _ := by rw [sq_abs, hh_sq, ← sq]

private lemma itoT3_pt_bound {B3 Cd Cu Mg σ dt h remζ g_mid : ℝ} {c : Fin 2}
    {uDet uNoiseζ uζ : STVec} {ζ : Fin 2 → ℝ}
    (hB3 : 0 ≤ B3) (hCd : 0 ≤ Cd) (hMg : 0 ≤ Mg) (hdt : 0 ≤ dt) (hh : 0 ≤ h)
    (hh_le : h ≤ 1) (hh_sq : h ^ 2 = dt) (hCu : Cu = Cd + |σ|) (hu_eq : uζ = uDet + uNoiseζ)
    (huDet : ‖uDet‖ ≤ Cd * dt) (huNoise : ‖uNoiseζ‖ ≤ |σ| * h * ‖ζ‖)
    (hrem : |remζ| ≤ (1 / 2 : ℝ) * B3 * ‖uζ‖ ^ 3) (hg : |g_mid| ≤ Mg) :
    |remζ * (dt * g_mid + σ * h * ζ c)| ≤
      (1 / 2 : ℝ) * B3 * Cu ^ 3 * (Mg + |σ|) * dt ^ 2 * (1 + ‖ζ‖) ^ 4 := by
  have h1ζ : 1 ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have hu_ζ : ‖uζ‖ ≤ h * Cu * (1 + ‖ζ‖) := by
    have h1 : ‖uDet‖ ≤ h * Cd := calc
      ‖uDet‖ ≤ Cd * dt := huDet
      _ = Cd * (h * h) := by rw [← sq, hh_sq]
      _ ≤ Cd * (h * 1) := by gcongr
      _ = h * Cd := by ring
    have h2 : ‖uNoiseζ‖ ≤ h * |σ| * (1 + ‖ζ‖) := calc
      ‖uNoiseζ‖ ≤ |σ| * h * ‖ζ‖ := huNoise
      _ ≤ |σ| * h * (1 + ‖ζ‖) := by gcongr; linarith
      _ = h * |σ| * (1 + ‖ζ‖) := by ring
    calc ‖uζ‖ = ‖uDet + uNoiseζ‖ := by rw [hu_eq]
      _ ≤ ‖uDet‖ + ‖uNoiseζ‖ := norm_add_le _ _
      _ ≤ h * Cd * (1 + ‖ζ‖) + h * |σ| * (1 + ‖ζ‖) :=
          add_le_add (le_mul_of_one_le_right (by positivity) h1ζ |>.trans' h1) h2
      _ = h * Cu * (1 + ‖ζ‖) := by rw [hCu]; ring
  have hdx_ζ : |dt * g_mid + σ * h * ζ c| ≤ h * (Mg + |σ|) * (1 + ‖ζ‖) := by
    have hζ1 : |ζ c| ≤ 1 + ‖ζ‖ := by
      have := norm_le_pi_norm ζ c; rw [Real.norm_eq_abs] at this; linarith
    have h1 : dt * |g_mid| ≤ h * Mg := calc
      dt * |g_mid| ≤ (h * h) * Mg := by
        rw [← sq, hh_sq]; exact mul_le_mul_of_nonneg_left hg hdt
      _ ≤ (h * 1) * Mg := by gcongr
      _ = h * Mg := by ring
    calc |dt * g_mid + σ * h * ζ c|
        ≤ dt * |g_mid| + |σ| * h * |ζ c| := (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_of_nonneg hdt, abs_mul, abs_mul, abs_of_nonneg hh])
      _ ≤ h * Mg * (1 + ‖ζ‖) + h * |σ| * (1 + ‖ζ‖) :=
          add_le_add (le_mul_of_one_le_right (by positivity) h1ζ |>.trans' h1)
            (by calc |σ| * h * |ζ c| ≤ |σ| * h * (1 + ‖ζ‖) := by gcongr
              _ = h * |σ| * (1 + ‖ζ‖) := by ring)
      _ = h * (Mg + |σ|) * (1 + ‖ζ‖) := by ring
  rw [abs_mul]
  calc |remζ| * |dt * g_mid + σ * h * ζ c|
      ≤ ((1 / 2 : ℝ) * B3 * ‖uζ‖ ^ 3) * (h * (Mg + |σ|) * (1 + ‖ζ‖)) :=
        mul_le_mul hrem hdx_ζ (abs_nonneg _) (by positivity)
    _ ≤ ((1 / 2 : ℝ) * B3 * (h * Cu * (1 + ‖ζ‖)) ^ 3) * (h * (Mg + |σ|) * (1 + ‖ζ‖)) := by
        gcongr
    _ = (1 / 2 : ℝ) * B3 * Cu ^ 3 * (Mg + |σ|) * (h ^ 2 * h ^ 2) * (1 + ‖ζ‖) ^ 4 := by ring
    _ = (1 / 2 : ℝ) * B3 * Cu ^ 3 * (Mg + |σ|) * dt ^ 2 * (1 + ‖ζ‖) ^ 4 := by rw [hh_sq, ← sq]

/-- Uniform pointwise Itô–Taylor cross-term bound `(706)`–`(723)`: for any uniform `Mg ≥ 0` and
$C^3$ bounds `B j ≥ 0` (`j ≤ 3`), there exists `C ≥ 0` (independent of `N`, `g`, `w`, `p`) such
that `|crossTermIntegrand v σ N c g w p - (w p * g (p + 1/(2N)) + σ² ∂_{x_c} w p)| ≤ C / N`. -/
theorem ito_taylor_cross_term_pointwise (v : VelocityField 2) (σ : ℝ) (c : Fin 2)
    {Mg : ℝ} (hMg_nn : 0 ≤ Mg) {B : ℕ → ℝ} (hB_nn : ∀ j ≤ 3, 0 ≤ B j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {g w : SpaceTimeTorus 2 → ℝ},
      IsSmoothSpaceTime 2 g → IsSmoothSpaceTime 2 w →
      (∀ p, |g p| ≤ Mg) →
      (∀ j ≤ 3, ∀ q : STVec, ‖iteratedFDeriv ℝ j (liftFun2 w) q‖ ≤ B j) →
      ∀ p : SpaceTimeTorus 2,
        |crossTermIntegrand v σ N c g w p -
            (w p * g (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) +
              σ ^ 2 * partialSpace c w p)| ≤ C / (N : ℝ) := by
  obtain ⟨M0, hM0_nn, hM0⟩ := (v.smooth 0).exists_abs_le
  obtain ⟨M1, hM1_nn, hM1⟩ := (v.smooth 1).exists_abs_le
  let I2 : ℝ := ∫ ζ : Fin 2 → ℝ, (1 + ‖ζ‖) ^ 2 ∂stdGaussian2D
  let I4 : ℝ := ∫ ζ : Fin 2 → ℝ, (1 + ‖ζ‖) ^ 4 ∂stdGaussian2D
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ by positivity
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ ↦ by positivity
  let Cd : ℝ := 1 + M0 + M1
  let Cu : ℝ := Cd + |σ|
  let C : ℝ := B 1 * Cd * Mg + (1 / 2 : ℝ) * B 2 * Cd ^ 2 * Mg * I2 +
    B 2 * Cd * σ ^ 2 * I2 + (1 / 2 : ℝ) * B 2 * σ ^ 2 * Mg * I2 +
    (1 / 2 : ℝ) * B 3 * Cu ^ 3 * (Mg + |σ|) * I4
  have hB1_nn : 0 ≤ B 1 := hB_nn 1 (by decide)
  have hB2_nn : 0 ≤ B 2 := hB_nn 2 (by decide)
  have hB3_nn : 0 ≤ B 3 := hB_nn 3 (by decide)
  refine ⟨C, by positivity, fun {N} hN {g w} _hw_unused hw hMg hB p ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let dt : ℝ := 1 / (N : ℝ)
  let h : ℝ := Real.sqrt dt
  have hdt_pos : 0 < dt := by positivity
  have hdt_le : dt ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNpos.le
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg dt
  have hh_le : h ≤ 1 := Real.sqrt_le_one.mpr hdt_le
  have hh_sq : h ^ 2 = dt := Real.sq_sqrt hdt_pos.le
  obtain ⟨τ₀, hτ₀⟩ := QuotientAddGroup.mk_surjective p.1
  choose x₀ hx₀ using fun i : Fin 2 ↦ QuotientAddGroup.mk_surjective (p.2 i)
  let q : STVec := (τ₀, x₀)
  have hqp : spaceTimeLift q.1 q.2 = p := by
    rw [spaceTimeLift_apply]; exact Prod.ext hτ₀ (funext hx₀)
  let g_mid : ℝ := g (p.1 + ((dt / 2 : ℝ) : UnitAddCircle), p.2)
  have hg_mid_eq : g (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) = g_mid := by
    congr 2; dsimp only [dt]; ring_nf
  let W : STVec → ℝ := liftFun2 w
  have hW_cd : ContDiff ℝ ∞ W := contDiff_liftFun2 hw
  let v0m : ℝ := v.val 0 (p.1 + ((dt / 2 : ℝ) : UnitAddCircle), p.2)
  let v1m : ℝ := shiftedVel2 v dt (p.1 + ((dt / 2 : ℝ) : UnitAddCircle), p.2)
  let uDet : STVec := (dt, ![dt * v0m, dt * v1m])
  let uNoise : (Fin 2 → ℝ) → STVec := fun ζ ↦ (0, fun i ↦ σ * h * ζ i)
  let u : (Fin 2 → ℝ) → STVec := fun ζ ↦ uDet + uNoise ζ
  have hCd_nn : 0 ≤ Cd := by positivity
  have huDet_norm : ‖uDet‖ ≤ Cd * dt := by
    rw [Prod.norm_def, Real.norm_of_nonneg hdt_pos.le]
    refine max_le (by linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ Cd) hdt_pos.le]) ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCd_nn hdt_pos.le)]
    intro i; fin_cases i
    · change |dt * v0m| ≤ Cd * dt
      rw [abs_mul, abs_of_nonneg hdt_pos.le]
      have h1 : |v0m| ≤ Cd := by linarith [hM0 (p.1 + ((dt / 2 : ℝ) : UnitAddCircle), p.2)]
      nlinarith
    · change |dt * v1m| ≤ Cd * dt
      rw [abs_mul, abs_of_nonneg hdt_pos.le]
      have h1 : |v1m| ≤ Cd := by
        have hsv : |v1m| ≤ M1 := by simpa [v1m, shiftedVel2_apply] using hM1 _
        linarith
      nlinarith
  have huNoise_norm : ∀ ζ : Fin 2 → ℝ, ‖uNoise ζ‖ ≤ |σ| * h * ‖ζ‖ := fun ζ ↦ by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    dsimp only [uNoise]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hh_nn]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ζ i)
      (by positivity)
  have huNoise_neg : ∀ ζ : Fin 2 → ℝ, uNoise (-ζ) = -uNoise ζ := fun ζ ↦ by
    ext <;> simp [uNoise, mul_neg]
  have hu_step : ∀ ζ : Fin 2 → ℝ, spaceTimeLift (q + u ζ).1 (q + u ζ).2 =
      (p.1 + (dt : UnitAddCircle),
        torusStepDet2D v dt p.1 p.2 + fun i ↦ ((σ * h * ζ i : ℝ) : UnitAddCircle)) := fun ζ ↦ by
    have hp1 : (q.1 : UnitAddCircle) = p.1 := hτ₀
    have hv0_coe : v.val 0 (p.1 + ((dt / 2 : ℝ) : UnitAddCircle), p.2) = v0m := rfl
    have hv1_coe : v.val 1 (p.1 + ((dt / 2 : ℝ) : UnitAddCircle),
        ![p.2 0 + ((dt * v0m : ℝ) : UnitAddCircle), p.2 1]) = v1m := by
      dsimp only [v1m]; rw [shiftedVel2_apply]
    rw [spaceTimeLift_apply]
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · change ((q.1 + (dt + 0) : ℝ) : UnitAddCircle) = p.1 + (dt : UnitAddCircle)
      rw [add_zero, QuotientAddGroup.mk_add, hp1]
    · fin_cases i
      · change ((q.2 0 + (dt * v0m + σ * h * ζ 0) : ℝ) : UnitAddCircle) =
          torusStepDet2D v dt p.1 p.2 0 + ((σ * h * ζ 0 : ℝ) : UnitAddCircle)
        rw [torusStepDet2D_zero, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hx₀ 0,
          hv0_coe, add_assoc]
      · change ((q.2 1 + (dt * v1m + σ * h * ζ 1) : ℝ) : UnitAddCircle) =
          torusStepDet2D v dt p.1 p.2 1 + ((σ * h * ζ 1 : ℝ) : UnitAddCircle)
        rw [torusStepDet2D_one, torusStepDet2D_zero, QuotientAddGroup.mk_add,
          QuotientAddGroup.mk_add, hx₀ 1, hv0_coe, hv1_coe, add_assoc]
  let rem : (Fin 2 → ℝ) → ℝ := fun ζ ↦
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 * iteratedDeriv 3 (fun s : ℝ ↦ W (q + s • u ζ)) t
  have htay : ∀ ζ : Fin 2 → ℝ,
      W (q + u ζ) = W q + fderiv ℝ W q (u ζ) +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 W q (fun _ ↦ u ζ) + rem ζ := fun ζ ↦ by
    let ψ : ℝ → ℝ := fun s ↦ W (q + s • u ζ)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      hW_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := (1 : ℝ)) (n := 2)
      (hψ_cd.contDiffOn.of_le (by simp))
    have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact uniqueDiffOn_Icc zero_lt_one
    have hid : ∀ k : ℕ, iteratedDerivWithin k ψ (uIcc (0 : ℝ) 1) 0 = iteratedDeriv k ψ 0 :=
      fun k ↦ iteratedDerivWithin_eq_iteratedDeriv huniq
        (hψ_cd.contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))) left_mem_uIcc
    have h0 : iteratedDeriv 0 ψ 0 = W q := by simp [ψ]
    have h1 : iteratedDeriv 1 ψ 0 = fderiv ℝ W q (u ζ) := by
      rw [iteratedDeriv_comp_affine hW_cd q (u ζ) 1 0, zero_smul, add_zero,
        iteratedFDeriv_one_apply]
    have h2 : iteratedDeriv 2 ψ 0 = iteratedFDeriv ℝ 2 W q (fun _ ↦ u ζ) := by
      rw [iteratedDeriv_comp_affine hW_cd q (u ζ) 2 0, zero_smul, add_zero]
    have hpol : taylorWithinEval ψ 2 (uIcc (0 : ℝ) 1) 0 1 =
        W q + fderiv ℝ W q (u ζ) + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 W q (fun _ ↦ u ζ) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp_rw [hid, sub_zero, one_pow, smul_eq_mul, h0, h1, h2]
      norm_num [Nat.factorial]
    have hint_eq : (∫ t in (0 : ℝ)..1,
        ((1 - t) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ)) •
          iteratedDerivWithin (2 + 1) ψ (uIcc (0 : ℝ) 1) t) = rem ζ := by
      dsimp only [rem]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq
        (hψ_cd.contDiffAt.of_le (by simp : ((2 + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))) ht, smul_eq_mul]
      norm_num [Nat.factorial]
      ring
    rw [hpol, hint_eq] at hrem
    simp only [ψ, one_smul] at hrem
    linarith [hrem]
  have hrem_bd : ∀ ζ : Fin 2 → ℝ, |rem ζ| ≤ (1 / 2 : ℝ) * B 3 * ‖u ζ‖ ^ 3 := fun ζ ↦ by
    dsimp only [rem]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hbd_s : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖(1 - t) ^ 2 * iteratedDeriv 3 (fun s : ℝ ↦ W (q + s • u ζ)) t‖ ≤ B 3 * ‖u ζ‖ ^ 3 :=
      fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have h1t : |(1 - t) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one,
            abs_of_nonneg (by linarith [ht.2])]
          linarith [ht.1]
        have hd3 := iteratedDeriv_comp_affine hW_cd q (u ζ) 3 t
        have hnorm3 : |iteratedDeriv 3 (fun s : ℝ ↦ W (q + s • u ζ)) t| ≤ B 3 * ‖u ζ‖ ^ 3 := by
          rw [hd3, ← Real.norm_eq_abs]
          refine ((iteratedFDeriv ℝ 3 W (q + t • u ζ)).le_opNorm (fun _ ↦ u ζ)).trans ?_
          simp only [Finset.prod_const, Finset.card_fin]
          exact mul_le_mul_of_nonneg_right (hB 3 (by decide) _) (pow_nonneg (norm_nonneg _) 3)
        rw [Real.norm_eq_abs, abs_mul]
        calc |(1 - t) ^ 2| * |iteratedDeriv 3 (fun s : ℝ ↦ W (q + s • u ζ)) t|
            ≤ 1 * (B 3 * ‖u ζ‖ ^ 3) := mul_le_mul h1t hnorm3 (abs_nonneg _) zero_le_one
          _ = B 3 * ‖u ζ‖ ^ 3 := one_mul _
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hint_le
    linarith
  let δx : (Fin 2 → ℝ) → ℝ := fun ζ ↦ dt * g_mid + σ * h * ζ c
  let T1 : (Fin 2 → ℝ) → ℝ := fun _ ↦ fderiv ℝ W q uDet * (dt * g_mid)
  let T2 : (Fin 2 → ℝ) → ℝ := fun ζ ↦
    (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet) * (dt * g_mid) +
      (iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ] + iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]) *
        (σ * h * ζ c) +
      iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ) * (dt * g_mid))
  let T3 : (Fin 2 → ℝ) → ℝ := fun ζ ↦ rem ζ * δx ζ
  let Todd : (Fin 2 → ℝ) → ℝ := fun ζ ↦
    W q * (σ * h * ζ c) + fderiv ℝ W q uDet * (σ * h * ζ c) +
      fderiv ℝ W q (uNoise ζ) * (dt * g_mid) +
      (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet) * (σ * h * ζ c) +
        (iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ] + iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]) *
          (dt * g_mid) +
        iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ) * (σ * h * ζ c))
  let Tquad : (Fin 2 → ℝ) → ℝ := fun ζ ↦ fderiv ℝ W q (uNoise ζ) * (σ * h * ζ c)
  have hmain_split : ∀ ζ : Fin 2 → ℝ,
      W (q + u ζ) * δx ζ = dt * (w p * g_mid) + Tquad ζ + Todd ζ + T1 ζ + T2 ζ + T3 ζ :=
    fun ζ ↦ by
      rw [htay ζ, cmm_fin2_add (iteratedFDeriv ℝ 2 W q) uDet (uNoise ζ),
        ContinuousLinearMap.map_add]
      have hWq : W q = w p := by dsimp only [W]; rw [liftFun2_apply, hqp]
      dsimp only [T1, T2, T3, Todd, Tquad, δx]
      rw [hWq]
      ring
  have hTquad_split : ∀ ζ : Fin 2 → ℝ,
      Tquad ζ = σ ^ 2 * dt * (liftFun2 (partialSpace 0 w) q * (ζ 0 * ζ c) +
        liftFun2 (partialSpace 1 w) q * (ζ 1 * ζ c)) := fun ζ ↦ by
    have hun : uNoise ζ = (σ * h * ζ 0) • ((0 : ℝ), (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)) +
        (σ * h * ζ 1) • ((0 : ℝ), (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) := by
      refine Prod.ext (by simp [uNoise]) (funext fun i ↦ ?_)
      fin_cases i <;> simp [uNoise]
    dsimp only [Tquad]
    rw [hun, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      fderiv_liftFun2_unitVec hw 0 q, fderiv_liftFun2_unitVec hw 1 q, ← hh_sq]
    ring
  have hTquad_int : Integrable Tquad stdGaussian2D := by
    change Integrable (fun ζ ↦ Tquad ζ) stdGaussian2D
    simp_rw [hTquad_split]
    exact (((integrable_eval_mul_stdGaussian2D 0 c).const_mul _).add
      ((integrable_eval_mul_stdGaussian2D 1 c).const_mul _)).const_mul _
  have hTquad_val : (∫ ζ : Fin 2 → ℝ, Tquad ζ ∂stdGaussian2D) = dt * (σ ^ 2 * partialSpace c w p) :=
    by
      have hsplit' : ∀ ζ : Fin 2 → ℝ, Tquad ζ = σ ^ 2 * dt *
          (partialSpace 0 w p * (ζ 0 * ζ c) + partialSpace 1 w p * (ζ 1 * ζ c)) := fun ζ ↦ by
        rw [hTquad_split, liftFun2_apply, liftFun2_apply, hqp]
      simp_rw [hsplit', integral_const_mul,
        integral_add ((integrable_eval_mul_stdGaussian2D 0 c).const_mul _)
          ((integrable_eval_mul_stdGaussian2D 1 c).const_mul _),
        integral_const_mul, integral_stdGaussian2D_eval_mul_eval]
      fin_cases c <;> simp <;> ring
  have hTodd_zero : (∫ ζ : Fin 2 → ℝ, Todd ζ ∂stdGaussian2D) = 0 := by
    have hflip : ∀ ζ : Fin 2 → ℝ, Todd (-ζ) = -Todd ζ := fun ζ ↦ by
      have hneg1 : fderiv ℝ W q (uNoise (-ζ)) = -fderiv ℝ W q (uNoise ζ) := by
        rw [huNoise_neg, ContinuousLinearMap.map_neg]
      have hneg2a : iteratedFDeriv ℝ 2 W q ![uDet, uNoise (-ζ)] =
          -iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ] := by
        have ha : ![uDet, uNoise (-ζ)] =
            Function.update ![uDet, uNoise ζ] 1 ((-1 : ℝ) • uNoise ζ) := by
          funext i; fin_cases i <;> simp [huNoise_neg]
        have hb : Function.update ![uDet, uNoise ζ] 1 (uNoise ζ) = ![uDet, uNoise ζ] := by
          funext i; fin_cases i <;> rfl
        rw [ha, (iteratedFDeriv ℝ 2 W q).map_update_smul, hb, neg_one_smul]
      have hneg2b : iteratedFDeriv ℝ 2 W q ![uNoise (-ζ), uDet] =
          -iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet] := by
        have ha : ![uNoise (-ζ), uDet] =
            Function.update ![uNoise ζ, uDet] 0 ((-1 : ℝ) • uNoise ζ) := by
          funext i; fin_cases i <;> simp [huNoise_neg]
        have hb : Function.update ![uNoise ζ, uDet] 0 (uNoise ζ) = ![uNoise ζ, uDet] := by
          funext i; fin_cases i <;> rfl
        rw [ha, (iteratedFDeriv ℝ 2 W q).map_update_smul, hb, neg_one_smul]
      have hneg2c : iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise (-ζ)) =
          iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ) := by
        rw [huNoise_neg, cmm_fin2_neg]
      dsimp only [Todd]
      simp only [Pi.neg_apply]
      rw [hneg1, hneg2a, hneg2b, hneg2c]
      ring
    have hsym := integral_stdGaussian2D_neg Todd
    simp_rw [hflip, integral_neg] at hsym
    linarith
  have hc_un : Continuous uNoise := continuous_const.prodMk
    (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i))
  have hc1 : Continuous fun ζ : Fin 2 → ℝ ↦ fderiv ℝ W q (uNoise ζ) :=
    (fderiv ℝ W q).continuous.comp hc_un
  have hc2a : Continuous fun ζ : Fin 2 → ℝ ↦ iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ] :=
    (iteratedFDeriv ℝ 2 W q).cont.comp (continuous_pi fun j ↦ by
      fin_cases j <;> [exact continuous_const; exact hc_un])
  have hc2b : Continuous fun ζ : Fin 2 → ℝ ↦ iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet] :=
    (iteratedFDeriv ℝ 2 W q).cont.comp (continuous_pi fun j ↦ by
      fin_cases j <;> [exact hc_un; exact continuous_const])
  have hc2c : Continuous fun ζ : Fin 2 → ℝ ↦ iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ) :=
    (iteratedFDeriv ℝ 2 W q).cont.comp (continuous_pi fun _ ↦ hc_un)
  have hTodd_int : Integrable Todd stdGaussian2D := by
    refine ((integrable_one_add_norm_pow_stdGaussian2D 3).const_mul
      ((|W q| * (|σ| * h) + |fderiv ℝ W q uDet| * (|σ| * h) +
        B 1 * (|σ| * h) * (dt * Mg) +
        (1 / 2 : ℝ) * (B 2 * ‖uDet‖ ^ 2 * (|σ| * h) +
          2 * B 2 * ‖uDet‖ * (|σ| * h) * (dt * Mg) +
          B 2 * (|σ| * h) ^ 2 * (|σ| * h))))).mono'
      (Continuous.aestronglyMeasurable <| by fun_prop) (Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hζ1 : |ζ c| ≤ 1 + ‖ζ‖ := by
      have := norm_le_pi_norm ζ c; rw [Real.norm_eq_abs] at this; linarith
    have hp3 : ‖uNoise ζ‖ ≤ |σ| * h * (1 + ‖ζ‖) :=
      (huNoise_norm ζ).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ζ])
        (by positivity))
    have hb1 : |fderiv ℝ W q (uNoise ζ)| ≤ B 1 * (|σ| * h) * (1 + ‖ζ‖) := by
      rw [← Real.norm_eq_abs]
      have h1 : ‖iteratedFDeriv ℝ 1 W q (fun _ ↦ uNoise ζ)‖ ≤ B 1 * (|σ| * h) * (1 + ‖ζ‖) := by
        have hle := (iteratedFDeriv ℝ 1 W q).le_opNorm (fun _ ↦ uNoise ζ)
        simp only [Finset.prod_const, Finset.card_fin, pow_one] at hle
        calc ‖iteratedFDeriv ℝ 1 W q (fun _ ↦ uNoise ζ)‖
            ≤ ‖iteratedFDeriv ℝ 1 W q‖ * ‖uNoise ζ‖ := hle
          _ ≤ B 1 * (|σ| * h * (1 + ‖ζ‖)) :=
              mul_le_mul (hB 1 (by decide) q) hp3 (norm_nonneg _) hB1_nn
          _ = B 1 * (|σ| * h) * (1 + ‖ζ‖) := by ring
      simpa only [iteratedFDeriv_one_apply] using h1
    have heq_d : (fun _ : Fin 2 ↦ uDet) = ![uDet, uDet] := by funext i; fin_cases i <;> rfl
    have heq_n : (fun _ : Fin 2 ↦ uNoise ζ) = ![uNoise ζ, uNoise ζ] := by
      funext i; fin_cases i <;> rfl
    have hb2a : |iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ]| ≤ B 2 * ‖uDet‖ * (|σ| * h) * (1 + ‖ζ‖) :=
      (abs_cmm2_le hB2_nn (hB 2 (by decide) q) (norm_nonneg _) le_rfl hp3).trans_eq (by ring)
    have hb2b : |iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]| ≤ B 2 * ‖uDet‖ * (|σ| * h) * (1 + ‖ζ‖) :=
      (abs_cmm2_le hB2_nn (hB 2 (by decide) q) (by positivity) hp3 le_rfl).trans_eq (by ring)
    have hb2c : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ)| ≤
        B 2 * (|σ| * h) ^ 2 * (1 + ‖ζ‖) ^ 2 := by
      rw [heq_n]
      exact (abs_cmm2_le hB2_nn (hB 2 (by decide) q) (by positivity) hp3 hp3).trans_eq (by ring)
    have hb2d : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet)| ≤ B 2 * ‖uDet‖ ^ 2 := by
      rw [heq_d]
      exact (abs_cmm2_le hB2_nn (hB 2 (by decide) q) (norm_nonneg _) le_rfl le_rfl).trans_eq
        (by ring)
    dsimp only [Todd]
    have hg_le' : |g_mid| ≤ Mg := hMg _
    have h13 : (1 + ‖ζ‖) ≤ (1 + ‖ζ‖) ^ 3 :=
      le_self_pow₀ (by linarith [norm_nonneg ζ]) (by decide)
    have h23 : (1 + ‖ζ‖) ^ 2 ≤ (1 + ‖ζ‖) ^ 3 :=
      pow_le_pow_right₀ (by linarith [norm_nonneg ζ]) (by decide)
    have htri : |Todd ζ| ≤ |W q| * (|σ| * h * |ζ c|) + |fderiv ℝ W q uDet| * (|σ| * h * |ζ c|) +
        |fderiv ℝ W q (uNoise ζ)| * (dt * |g_mid|) +
        (1 / 2 : ℝ) * (|iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet)| * (|σ| * h * |ζ c|) +
          (|iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ]| +
            |iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]|) * (dt * |g_mid|) +
          |iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ)| * (|σ| * h * |ζ c|)) := by
      have ha1 : |W q * (σ * h * ζ c)| = |W q| * (|σ| * h * |ζ c|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh_nn]
      have ha2 : |fderiv ℝ W q uDet * (σ * h * ζ c)| =
          |fderiv ℝ W q uDet| * (|σ| * h * |ζ c|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh_nn]
      have ha3 : |fderiv ℝ W q (uNoise ζ) * (dt * g_mid)| =
          |fderiv ℝ W q (uNoise ζ)| * (dt * |g_mid|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdt_pos.le]
      have hb0a : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet) * (σ * h * ζ c)| =
          |iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet)| * (|σ| * h * |ζ c|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh_nn]
      have hb0b : |(iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ] +
            iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]) * (dt * g_mid)| ≤
          (|iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ]| +
            |iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]|) * (dt * |g_mid|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdt_pos.le]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
      have hb0c : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ) * (σ * h * ζ c)| =
          |iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ)| * (|σ| * h * |ζ c|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh_nn]
      have hb_all : |(1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet) * (σ * h * ζ c) +
            (iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ] +
              iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]) * (dt * g_mid) +
            iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ) * (σ * h * ζ c))| ≤
          (1 / 2 : ℝ) * (|iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet)| * (|σ| * h * |ζ c|) +
            (|iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ]| +
              |iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]|) * (dt * |g_mid|) +
            |iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ)| * (|σ| * h * |ζ c|)) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
        exact add_le_add ((abs_add_le _ _).trans (add_le_add hb0a.le hb0b)) hb0c.le
      dsimp only [Todd]
      refine (abs_add_le _ _).trans (add_le_add ?_ hb_all)
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ha1.le ha2.le)) ha3.le)
    have h1 : |W q| * (|σ| * h * |ζ c|) ≤ |W q| * (|σ| * h * (1 + ‖ζ‖) ^ 3) := by
      have := hζ1.trans h13; gcongr
    have h2 : |fderiv ℝ W q uDet| * (|σ| * h * |ζ c|) ≤
        |fderiv ℝ W q uDet| * (|σ| * h * (1 + ‖ζ‖) ^ 3) := by
      have := hζ1.trans h13; gcongr
    have h3 : |fderiv ℝ W q (uNoise ζ)| * (dt * |g_mid|) ≤
        (B 1 * (|σ| * h) * (1 + ‖ζ‖) ^ 3) * (dt * Mg) := by
      have hb1' : |fderiv ℝ W q (uNoise ζ)| ≤ B 1 * (|σ| * h) * (1 + ‖ζ‖) ^ 3 :=
        hb1.trans (mul_le_mul_of_nonneg_left h13 (by positivity))
      gcongr
    have h4 : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uDet)| * (|σ| * h * |ζ c|) ≤
        B 2 * ‖uDet‖ ^ 2 * (|σ| * h * (1 + ‖ζ‖) ^ 3) := by
      have hζ3 := hζ1.trans h13
      exact mul_le_mul hb2d (mul_le_mul_of_nonneg_left hζ3 (by positivity)) (by positivity)
        (by positivity)
    have h5 : (|iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ]| +
          |iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]|) * (dt * |g_mid|) ≤
        2 * (B 2 * ‖uDet‖ * (|σ| * h) * (1 + ‖ζ‖) ^ 3) * (dt * Mg) := by
      have h2a : |iteratedFDeriv ℝ 2 W q ![uDet, uNoise ζ]| ≤
          B 2 * ‖uDet‖ * (|σ| * h) * (1 + ‖ζ‖) ^ 3 :=
        hb2a.trans (mul_le_mul_of_nonneg_left h13 (by positivity))
      have h2b : |iteratedFDeriv ℝ 2 W q ![uNoise ζ, uDet]| ≤
          B 2 * ‖uDet‖ * (|σ| * h) * (1 + ‖ζ‖) ^ 3 :=
        hb2b.trans (mul_le_mul_of_nonneg_left h13 (by positivity))
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hg_le' hdt_pos.le)
        (by positivity) (by positivity)
    have h6 : |iteratedFDeriv ℝ 2 W q (fun _ ↦ uNoise ζ)| * (|σ| * h * |ζ c|) ≤
        (B 2 * (|σ| * h) ^ 2 * (1 + ‖ζ‖) ^ 2) * (|σ| * h * (1 + ‖ζ‖)) := by
      gcongr
    have hrw : (|W q| * (|σ| * h * (1 + ‖ζ‖) ^ 3) +
          |fderiv ℝ W q uDet| * (|σ| * h * (1 + ‖ζ‖) ^ 3) +
          (B 1 * (|σ| * h) * (1 + ‖ζ‖) ^ 3) * (dt * Mg) +
          (1 / 2 : ℝ) * (B 2 * ‖uDet‖ ^ 2 * (|σ| * h * (1 + ‖ζ‖) ^ 3) +
            2 * (B 2 * ‖uDet‖ * (|σ| * h) * (1 + ‖ζ‖) ^ 3) * (dt * Mg) +
            (B 2 * (|σ| * h) ^ 2 * (1 + ‖ζ‖) ^ 2) * (|σ| * h * (1 + ‖ζ‖)))) =
        (|W q| * (|σ| * h) + |fderiv ℝ W q uDet| * (|σ| * h) + B 1 * (|σ| * h) * (dt * Mg) +
          (1 / 2 : ℝ) * (B 2 * ‖uDet‖ ^ 2 * (|σ| * h) + 2 * B 2 * ‖uDet‖ * (|σ| * h) * (dt * Mg) +
            B 2 * (|σ| * h) ^ 2 * (|σ| * h))) * (1 + ‖ζ‖) ^ 3 := by ring
    linarith [htri, h1, h2, h3, h4, h5, h6, hrw]
  have hT2_pt : ∀ ζ : Fin 2 → ℝ, |T2 ζ| ≤
      ((1 / 2 : ℝ) * B 2 * Cd ^ 2 * dt ^ 3 * Mg + B 2 * Cd * σ ^ 2 * dt ^ 2 +
        (1 / 2 : ℝ) * B 2 * σ ^ 2 * dt ^ 2 * Mg) * (1 + ‖ζ‖) ^ 2 := fun ζ ↦
    itoT2_pt_bound (hB_nn 2 (by decide)) hCd_nn hdt_pos.le hh_nn hh_sq hMg_nn (hMg _)
      (hB 2 (by decide) q) huDet_norm (huNoise_norm ζ)
  have hT3_pt : ∀ ζ : Fin 2 → ℝ, |T3 ζ| ≤
      (1 / 2 : ℝ) * B 3 * Cu ^ 3 * (Mg + |σ|) * dt ^ 2 * (1 + ‖ζ‖) ^ 4 := fun ζ ↦
    itoT3_pt_bound (hB_nn 3 (by decide)) hCd_nn hMg_nn hdt_pos.le hh_nn hh_le hh_sq rfl rfl
      huDet_norm (huNoise_norm ζ) (hrem_bd ζ) (hMg _)
  have hT1_int : Integrable T1 stdGaussian2D := integrable_const _
  have hT2_int : Integrable T2 stdGaussian2D :=
    ((integrable_one_add_norm_pow_stdGaussian2D 2).const_mul
      ((1 / 2 : ℝ) * B 2 * Cd ^ 2 * dt ^ 3 * Mg + B 2 * Cd * σ ^ 2 * dt ^ 2 +
        (1 / 2 : ℝ) * B 2 * σ ^ 2 * dt ^ 2 * Mg)).mono'
      (Continuous.aestronglyMeasurable <| by fun_prop)
      (Eventually.of_forall fun ζ ↦ by rw [Real.norm_eq_abs]; exact hT2_pt ζ)
  have hT3_int : Integrable T3 stdGaussian2D := by
    have hcont_rem : Continuous rem := by
      have heq : rem = fun ζ ↦ W (q + u ζ) - W q - fderiv ℝ W q (u ζ) -
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 W q (fun _ ↦ u ζ) := funext fun ζ ↦ by
        linarith [htay ζ]
      rw [heq]
      have hu_cont : Continuous u := continuous_const.add hc_un
      fun_prop
    refine ((integrable_one_add_norm_pow_stdGaussian2D 4).const_mul
      ((1 / 2 : ℝ) * B 3 * Cu ^ 3 * (Mg + |σ|) * dt ^ 2)).mono'
      (Continuous.aestronglyMeasurable <| by fun_prop)
      (Eventually.of_forall fun ζ ↦ by rw [Real.norm_eq_abs]; exact hT3_pt ζ)
  have hcross_eq : crossTermIntegrand v σ N c g w p =
      (N : ℝ) * ∫ ζ : Fin 2 → ℝ, W (q + u ζ) * δx ζ ∂stdGaussian2D := by
    dsimp only [crossTermIntegrand]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [W, δx]
    rw [liftFun2_apply w, hu_step ζ]
  rw [hcross_eq, hg_mid_eq]
  have heq_int : (∫ ζ : Fin 2 → ℝ, W (q + u ζ) * δx ζ ∂stdGaussian2D) =
      dt * (w p * g_mid + σ ^ 2 * partialSpace c w p) +
        ∫ ζ : Fin 2 → ℝ, (T1 ζ + T2 ζ + T3 ζ) ∂stdGaussian2D := by
    simp_rw [hmain_split]
    have hc_int : Integrable (fun _ : Fin 2 → ℝ ↦ dt * (w p * g_mid)) stdGaussian2D :=
      integrable_const _
    have hs0 : Integrable (fun ζ ↦ dt * (w p * g_mid) + Tquad ζ) stdGaussian2D :=
      hc_int.add hTquad_int
    have hs1 : Integrable (fun ζ ↦ dt * (w p * g_mid) + Tquad ζ + Todd ζ) stdGaussian2D :=
      hs0.add hTodd_int
    have hs2 : Integrable (fun ζ ↦ dt * (w p * g_mid) + Tquad ζ + Todd ζ + T1 ζ) stdGaussian2D :=
      hs1.add hT1_int
    have hs3 : Integrable (fun ζ ↦ dt * (w p * g_mid) + Tquad ζ + Todd ζ + T1 ζ + T2 ζ)
        stdGaussian2D := hs2.add hT2_int
    have hT12 : Integrable (fun ζ : Fin 2 → ℝ ↦ T1 ζ + T2 ζ) stdGaussian2D := hT1_int.add hT2_int
    rw [integral_add hs3 hT3_int, integral_add hs2 hT2_int, integral_add hs1 hT1_int,
      integral_add hs0 hTodd_int, integral_add hc_int hTquad_int,
      integral_const, probReal_univ, one_smul, hTquad_val, hTodd_zero, add_zero,
      integral_add hT12 hT3_int, integral_add hT1_int hT2_int]
    ring
  rw [heq_int, mul_add]
  have hdtN : (N : ℝ) * (dt * (w p * g_mid + σ ^ 2 * partialSpace c w p)) =
      w p * g_mid + σ ^ 2 * partialSpace c w p := by
    dsimp only [dt]; field_simp [hNpos.ne']
  rw [hdtN, add_sub_cancel_left, abs_mul, abs_of_nonneg hNpos.le]
  have hT1_bd : |∫ ζ : Fin 2 → ℝ, T1 ζ ∂stdGaussian2D| ≤ B 1 * Cd * Mg * dt ^ 2 := by
    dsimp only [T1]
    rw [integral_const, probReal_univ, one_smul, abs_mul, abs_mul, abs_of_nonneg hdt_pos.le]
    have hb1 : |fderiv ℝ W q uDet| ≤ B 1 * (Cd * dt) := by
      rw [← Real.norm_eq_abs]
      have h1 : ‖iteratedFDeriv ℝ 1 W q (fun _ ↦ uDet)‖ ≤ B 1 * (Cd * dt) := by
        have hle := (iteratedFDeriv ℝ 1 W q).le_opNorm (fun _ ↦ uDet)
        simp only [Finset.prod_const, Finset.card_fin, pow_one] at hle
        exact hle.trans (mul_le_mul (hB 1 (by decide) q) huDet_norm (norm_nonneg _)
          (hB_nn 1 (by decide)))
      simpa only [iteratedFDeriv_one_apply] using h1
    calc |fderiv ℝ W q uDet| * (dt * |g_mid|)
        ≤ (B 1 * (Cd * dt)) * (dt * Mg) := by gcongr; exact hMg _
      _ = B 1 * Cd * Mg * dt ^ 2 := by ring
  have hT2_bd : |∫ ζ : Fin 2 → ℝ, T2 ζ ∂stdGaussian2D| ≤
      ((1 / 2 : ℝ) * B 2 * Cd ^ 2 * Mg * I2 + B 2 * Cd * σ ^ 2 * I2 +
        (1 / 2 : ℝ) * B 2 * σ ^ 2 * Mg * I2) * dt ^ 2 := by
    have hint_le := integral_mono hT2_int.abs
      ((integrable_one_add_norm_pow_stdGaussian2D 2).const_mul _) hT2_pt
    rw [integral_const_mul] at hint_le
    refine abs_integral_le_integral_abs.trans (hint_le.trans ?_)
    have hdt3 : dt ^ 3 ≤ dt ^ 2 := by nlinarith [sq_nonneg dt]
    calc ((1 / 2 : ℝ) * B 2 * Cd ^ 2 * dt ^ 3 * Mg + B 2 * Cd * σ ^ 2 * dt ^ 2 +
          (1 / 2 : ℝ) * B 2 * σ ^ 2 * dt ^ 2 * Mg) * I2
        ≤ ((1 / 2 : ℝ) * B 2 * Cd ^ 2 * dt ^ 2 * Mg + B 2 * Cd * σ ^ 2 * dt ^ 2 +
            (1 / 2 : ℝ) * B 2 * σ ^ 2 * dt ^ 2 * Mg) * I2 := by
          gcongr
      _ = ((1 / 2 : ℝ) * B 2 * Cd ^ 2 * Mg * I2 + B 2 * Cd * σ ^ 2 * I2 +
            (1 / 2 : ℝ) * B 2 * σ ^ 2 * Mg * I2) * dt ^ 2 := by ring
  have hT3_bd : |∫ ζ : Fin 2 → ℝ, T3 ζ ∂stdGaussian2D| ≤
      (1 / 2 : ℝ) * B 3 * Cu ^ 3 * (Mg + |σ|) * I4 * dt ^ 2 := by
    have hint_le := integral_mono hT3_int.abs
      ((integrable_one_add_norm_pow_stdGaussian2D 4).const_mul _) hT3_pt
    rw [integral_const_mul] at hint_le
    exact abs_integral_le_integral_abs.trans (hint_le.trans_eq (by ring))
  have hsum_bd : |∫ ζ : Fin 2 → ℝ, (T1 ζ + T2 ζ + T3 ζ) ∂stdGaussian2D| ≤ C * dt ^ 2 := by
    have hT12 : Integrable (fun ζ : Fin 2 → ℝ ↦ T1 ζ + T2 ζ) stdGaussian2D := hT1_int.add hT2_int
    rw [integral_add hT12 hT3_int, integral_add hT1_int hT2_int]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    exact (add_le_add (add_le_add hT1_bd hT2_bd) hT3_bd).trans_eq (by dsimp only [C]; ring)
  calc (N : ℝ) * |∫ ζ : Fin 2 → ℝ, (T1 ζ + T2 ζ + T3 ζ) ∂stdGaussian2D|
      ≤ (N : ℝ) * (C * dt ^ 2) := mul_le_mul_of_nonneg_left hsum_bd hNpos.le
    _ = C / (N : ℝ) := by dsimp only [dt]; field_simp [hNpos.ne']

/-- Uniform `O(1/N)` Itô–Taylor cross-term estimate `(722)` for `c : Fin 2` along
`w = discreteCell2D v σ N (driftAtStep v (1 / N) c)`. -/
theorem ito_taylor_cross_term_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) (c : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ p : SpaceTimeTorus 2,
      |crossTermIntegrand v σ N c (driftAtStep v (1 / (N : ℝ)) c)
          (discreteCell2D v σ N (driftAtStep v (1 / (N : ℝ)) c)) p -
          (discreteCell2D v σ N (driftAtStep v (1 / (N : ℝ)) c) p *
            driftAtStep v (1 / (N : ℝ)) c
              (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) +
            σ ^ 2 * partialSpace c
              (discreteCell2D v σ N (driftAtStep v (1 / (N : ℝ)) c)) p)| ≤
        C / (N : ℝ) := by
  have hB : ∃ B : ℕ → ℝ, (∀ j ≤ 3, 0 ≤ B j) ∧ ∀ {N : ℕ}, 0 < N → ∀ j ≤ 3, ∀ q : STVec,
      ‖iteratedFDeriv ℝ j (liftFun2 (discreteCell2D v σ N (driftAtStep v (1 / (N : ℝ)) c))) q‖ ≤
        B j := by
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · choose Bf hBf_nn hBf_bd using fun j : ℕ ↦
        discreteCell2D_uniform_norm_iteratedFDeriv_le v hσ 0 j
      exact ⟨Bf, fun j _ ↦ hBf_nn j, fun {N} hN j _ q ↦ by
        simpa only [driftAtStep_zero] using hBf_bd j hN q⟩
    · choose Bs hBs_nn hBs_bd using fun j : ℕ ↦
        discreteCell2D_shiftedVel2_uniform_norm_iteratedFDeriv_le v hσ j
      exact ⟨Bs, fun j _ ↦ hBs_nn j, fun {N} hN j _ q ↦ by
        simpa only [driftAtStep_one] using hBs_bd j hN q⟩
  obtain ⟨B, hB_nn, hB_bd⟩ := hB
  obtain ⟨C, hC_nn, hC⟩ :=
    ito_taylor_cross_term_pointwise v σ c (supNorm_nonneg (v.val c)) hB_nn
  refine ⟨C, hC_nn, fun {N} hN p ↦ ?_⟩
  exact hC hN (driftAtStep_smooth v (1 / (N : ℝ)) c)
    (discreteCell2D_lemma v hσ hN (driftAtStep_smooth v (1 / (N : ℝ)) c)
      (driftAtStep_meanZero v (1 / (N : ℝ)) c)).1
    (abs_driftAtStep_le v (1 / (N : ℝ)) c) (hB_bd hN) p

/-- Specialization of `ito_taylor_cross_term_le` to `c = 0` (`discreteCell1` and `v.val 0`). -/
theorem ito_taylor_cross_term_zero_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ p : SpaceTimeTorus 2,
      |crossTermIntegrand v σ N 0 (v.val 0) (discreteCell1 v σ N) p -
          (discreteCell1 v σ N p *
            v.val 0 (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) +
            σ ^ 2 * partialSpace 0 (discreteCell1 v σ N) p)| ≤ C / (N : ℝ) := by
  simpa only [driftAtStep_zero, discreteCell1_def] using ito_taylor_cross_term_le v hσ 0

/-- Specialization of `ito_taylor_cross_term_le` to `c = 1` (`shiftedVel2`). -/
theorem ito_taylor_cross_term_one_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ p : SpaceTimeTorus 2,
      |crossTermIntegrand v σ N 1 (shiftedVel2 v (1 / (N : ℝ)))
          (discreteCell2D v σ N (shiftedVel2 v (1 / (N : ℝ)))) p -
          (discreteCell2D v σ N (shiftedVel2 v (1 / (N : ℝ))) p *
            shiftedVel2 v (1 / (N : ℝ))
              (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) +
            σ ^ 2 * partialSpace 1
              (discreteCell2D v σ N (shiftedVel2 v (1 / (N : ℝ)))) p)| ≤ C / (N : ℝ) := by
  simpa only [driftAtStep_one] using ito_taylor_cross_term_le v hσ 1

end ItoTaylorCrossTerm

end Papers.arxiv_2106_00953
