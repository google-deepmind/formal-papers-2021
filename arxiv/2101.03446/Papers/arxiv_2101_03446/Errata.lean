module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.ErrataExpansions
public import Papers.arxiv_2101_03446.MainConvergence
public import Papers.arxiv_2101_03446.Schemes

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Joint Standing-Hypothesis Witness, Contraction, Constant, and SOFA Notes (`arXiv:2101.03446v2`)

Provides `joint_standing_hypotheses_witness` together with machine-checked counterexample and
comparison theorems for Notes 5–11 under `Formalization Notes` in
`Papers/arxiv-2101.03446/README.md` (contraction rate `min` vs `max`, error-flow initial
position discrepancy, missing `σ` in `C_4`, constant definitions for `C_6`, `C_8`, `C_9`,
`C_11`, and the `d`-dimensional SOFA Jacobian determinant exponent).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section JointStandingWitness

/-- **Joint standing-hypothesis non-vacuity witness**: exhibits concrete positive parameters
(`d = 1`, `m = 1`, `M = 1`, `M₂ = 0`, `M₃ = 0`, `γ = 3`, `u = 1`, `lam = 1 / 2`, `h = 1 / 10`,
`h_max = 1`) on `Euc 1` jointly inhabiting `HasULDBounds`, `HasLipschitzHessian`,
`HasLipschitzThirdDeriv`, `0 < alphaValRep`, probability-measure normalization of `posGibbs` and
`uldGibbs`, and strict positivity of `mainConstC1`, `mainConstC2`, and `mainConstC3`. -/
theorem joint_standing_hypotheses_witness :
    Nontrivial (Euc 1) ∧
      HasULDBounds 1 1 (quadPotential 1) ∧
      HasLipschitzHessian 0 (quadPotential 1) ∧
      HasLipschitzThirdDeriv 0 (quadPotential 1) ∧
      (2 : ℝ) * (1 / 2) < 3 ∧
      alphaValRep 3 1 1 1 (1 / 2) = 3 / 8 ∧
      0 < alphaValRep 3 1 1 1 (1 / 2) ∧
      IsProbabilityMeasure (posGibbs (quadPotential 1)) ∧
      IsProbabilityMeasure (uldGibbs 1 (quadPotential 1)) ∧
      0 < mainConstC1 3 1 1 1 (1 / 2) 1 ∧
      0 < mainConstC2 3 1 1 1 0 (1 / 2) 1 ∧
      0 < mainConstC3 3 1 1 1 0 0 (1 / 2) 1 := by
  have hnt : Nontrivial (Euc 1) := ⟨⟨euc1Unit, 0, euc1Unit_ne_zero⟩⟩
  have hα_eq : alphaValRep 3 1 1 1 (1 / 2) = 3 / 8 := by
    rw [alphaValRep_def]
    norm_num
  have hα_pos : 0 < alphaValRep 3 1 1 1 (1 / 2) := by linarith
  have hlam : (2 : ℝ) * (1 / 2) < 3 := by norm_num
  refine ⟨hnt, hasULDBounds_quadPotential 1, hasLipschitzHessian_quadPotential 1,
    hasLipschitzThirdDeriv_quadPotential 1, hlam, hα_eq, hα_pos,
    isProbabilityMeasure_posGibbs (hasC1ULDBounds_quadPotential 1),
    isProbabilityMeasure_uldGibbs zero_lt_one (hasC1ULDBounds_quadPotential 1),
    mainConstC1_pos (by norm_num) zero_lt_one zero_le_one hlam hα_pos zero_lt_one,
    mainConstC2_pos (by norm_num) zero_lt_one zero_le_one le_rfl hlam hα_pos zero_lt_one,
    mainConstC3_pos (by norm_num) zero_lt_one zero_le_one le_rfl hlam hα_pos zero_lt_one⟩


end JointStandingWitness

section ContractionAndErrorFlowNotes

/-- **Note 5a (`Section 3.5` `L731` & `Appendix B` `L1451–1455`)**: at `γ = 2`, `u = 5`,
`m = 1`, `M = 1`, `lam = 0`, the repaired contraction rate `alphaValRep` is `-1 / 2 < 0`, whereas
the printed `max` formula `alphaVal` is `+5 / 2 > 0`. -/
theorem alphaValRep_lt_alphaVal :
    alphaValRep 2 5 1 1 0 = -(1 / 2 : ℝ) ∧
      alphaVal 2 5 1 1 0 = 5 / 2 ∧
      alphaValRep 2 5 1 1 0 < alphaVal 2 5 1 1 0 := by
  rw [alphaValRep_def, alphaVal_def]
  norm_num

/-- **Note 5b (`Section 3.5`, `.tex` line 759, `L759`)**: at `γ = 3`, `u = 1`, `m = 1`, `M = 2`,
`lam = 0` (where `(γ - lam)^2 - u M = 7 ≠ 1 = u m - lam^2` and both are positive), the leading
asymptotic constant `constLeadC1Rep` (`min` denominator) is strictly greater than `constLeadC1`
(`max` denominator). -/
theorem constLeadC1_ne_constLeadC1Rep :
    0 < alphaValRep 3 1 1 2 0 ∧
      constLeadC1 3 1 1 2 0 < constLeadC1Rep 3 1 1 2 0 := by
  have hα : 0 < alphaValRep 3 1 1 2 0 := by rw [alphaValRep_def]; norm_num
  have hmin : min ((3 - (0 : ℝ)) ^ 2 - 1 * 2) (1 * 1 - (0 : ℝ) ^ 2) = 1 := by norm_num
  have hmax : max ((3 - (0 : ℝ)) ^ 2 - 1 * 2) (1 * 1 - (0 : ℝ) ^ 2) = 7 := by norm_num
  have hrep := (constLeadC1Rep_eq 1 (γ := 3) (u := 1) (m := 1) (M := 2) (lam := 0)
    (by norm_num) (by rw [hmin]; norm_num)).symm
  refine ⟨hα, ?_⟩
  rw [hrep, constLeadC1_def, alphaValRep_def, hmin, hmax]
  rw [constC6Rep_def, constC3_def, constC2_def, constCB_def, constCK_def, constC_two, sigmaVal_def]
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero, mul_one]
  have hsqrt10 : √2 * √5 = √10 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsqrt15 : √2 * √30 = 2 * √15 := by
    rw [← Real.sqrt_mul (by norm_num)]
    calc √(2 * 30) = √(2 ^ 2 * 15) := by norm_num
      _ = 2 * √15 := by rw [Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  have hnum_pos : 0 < √(2 * 3 : ℝ) * (√2 / 3 + (√10 + √15) / 15) := by positivity
  have hdiv3 : √2 / (3 - (0 : ℝ)) * (1 / (1 / (3 - 0))) = √2 := by norm_num
  rw [hdiv3]
  have hrhs_eq : √2 * (1 * 2 * (√(2 * 3) * (2 / 3 * (1 + √5 / 5)) + √(2 * 3) * (√30 / 15))) =
      2 * √(2 * 3) * 2 * (√2 / 3 + (√10 + √15) / 15) := by
    linear_combination (4 / 15 : ℝ) * √(2 * 3) * hsqrt10 + (2 / 15 : ℝ) * √(2 * 3) * hsqrt15
  rw [hrhs_eq]
  linarith

/-- **Note 5c flow counterexample (`thm:exp_contract`, `.tex` lines 1421–1456)**: on `Euc 1` with
`f = quadPotential 1` (`HasULDBounds 1 1`), `γ = 2 > 0`, `u = 5 > 0`, `lam = 0` (`2 * lam < γ`),
and zero noise increments, the literal `max` rate `alphaVal 2 5 1 1 0 = 5 / 2 > 0` fails: there
exist initial states `z₁, z₂` and step size `h > 0` such that the `(λ, η)`-transformed error
strictly increases (`> exp (-alphaVal * h) * ‖y_0‖`). -/
theorem errata_exp_contract_literal_alphaVal_false :
    let hf := hasULDBounds_quadPotential 1
    let z₁ : Euc2 1 := vec2 euc1Unit ((-2 : ℝ) • euc1Unit)
    let z₂ : Euc2 1 := 0
    HasULDBounds 1 1 (quadPotential 1) ∧ (0 : ℝ) ≤ 0 ∧ (2 : ℝ) * 0 < 2 ∧
      ∃ h > 0,
        Real.exp (-alphaVal 2 5 1 1 0 * h) * ‖coordTransform 2 0 (z₁ - z₂)‖ <
          ‖coordTransform 2 0
            (arcFlowFrom hf.toHasC1ULDBounds 2 5 h 0 0 0 z₁ h -
              arcFlowFrom hf.toHasC1ULDBounds 2 5 h 0 0 0 z₂ h)‖ := by
  let hf := hasULDBounds_quadPotential 1
  let hf1 := hf.toHasC1ULDBounds
  let z₁ : Euc2 1 := vec2 euc1Unit ((-2 : ℝ) • euc1Unit)
  let z₂ : Euc2 1 := 0
  refine ⟨hf, le_rfl, by norm_num, ?_⟩
  -- Notice `shiftedOdeField` at `W_n = H_n = K_n = 0` is independent of `h`
  have hindep : ∀ h τ : ℝ, ∀ z : Euc2 1,
      arcFlowFrom hf1 2 5 h 0 0 0 z τ = arcFlowFrom hf1 2 5 1 0 0 0 z τ := fun h τ z ↦ by
    have hfield : shiftedOdeField 2 5 h (quadPotential 1) 0 0 0 =
        shiftedOdeField 2 5 1 (quadPotential 1) 0 0 0 := by
      funext w; apply vec2_ext <;> simp [shiftedOdeField_def]
    have hd : ∀ s : ℝ, HasDerivAt (arcFlowFrom hf1 2 5 h 0 0 0 z)
        (shiftedOdeField 2 5 1 (quadPotential 1) 0 0 0
          (arcFlowFrom hf1 2 5 h 0 0 0 z s)) s := fun s ↦ by
      rw [← hfield]; exact hasDerivAt_arcFlowFrom hf1 2 5 h 0 0 0 z s
    have heq := ODE.eq_globalSolution (shiftedOdeField 2 5 1 (quadPotential 1) 0 0 0)
      (lipschitzWith_shiftedOdeField hf1 2 5 1 0 0 0) hd
    rw [arcFlowFrom_zero] at heq
    exact congrFun heq τ
  let Y : ℝ → Euc2 1 := fun τ ↦
    coordTransform 2 0 (arcFlowFrom hf1 2 5 1 0 0 0 z₁ τ - arcFlowFrom hf1 2 5 1 0 0 0 z₂ τ)
  let E : ℝ → ℝ := fun τ ↦ ‖Y τ‖ ^ 2
  let Lc : Euc2 1 →L[ℝ] Euc2 1 :=
    { toLinearMap :=
        { toFun := coordTransform 2 0
          map_add' := coordTransform_add 2 0
          map_smul' := fun c a ↦ by
            apply vec2_ext <;>
              simp only [coordTransform_def, PiLp.smul_apply, vec2_zero, vec2_one,
                RingHom.id_apply] <;>
              module }
      cont := continuous_coordTransform 2 0 }
  have hY0 : Y 0 = vec2 ((-2 : ℝ) • euc1Unit) 0 := by
    change coordTransform 2 0 (arcFlowFrom hf1 2 5 1 0 0 0 z₁ 0 -
      arcFlowFrom hf1 2 5 1 0 0 0 z₂ 0) = _
    rw [arcFlowFrom_zero, arcFlowFrom_zero]
    apply vec2_ext <;>
    · ext i; fin_cases i
      simp only [coordTransform_def, etaVal_def, z₁, z₂, vec2_zero, vec2_one,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      ring
  have hY_deriv0 : HasDerivAt Y (vec2 (-euc1Unit) ((-5 : ℝ) • euc1Unit)) 0 := by
    have hdΔ := (hasDerivAt_arcFlowFrom hf1 2 5 1 0 0 0 z₁ 0).sub
      (hasDerivAt_arcFlowFrom hf1 2 5 1 0 0 0 z₂ 0)
    have hdLc := Lc.hasFDerivAt.comp_hasDerivAt 0 hdΔ
    refine hdLc.congr_deriv ?_
    rw [arcFlowFrom_zero, arcFlowFrom_zero, shiftedOdeField_sub_eq_uldDrift_sub]
    apply vec2_ext <;>
    · ext i; fin_cases i
      simp only [Lc, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        coordTransform_def, etaVal_def, uldDrift_def, gradient_quadPotential, id_eq, z₁, z₂,
        vec2_zero, vec2_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring
  have hE_deriv0 : HasDerivAt E 4 0 := by
    have hi := hY_deriv0.inner ℝ hY_deriv0
    refine (hi.congr_of_eventuallyEq
      (.of_forall fun τ ↦ (real_inner_self_eq_norm_sq (Y τ)).symm)).congr_deriv ?_
    rw [hY0, inner_vec2, inner_vec2, inner_zero_left, inner_zero_right,
      real_inner_comm (-2 • euc1Unit) (-euc1Unit)]
    have h1 : ⟪(-2 : ℝ) • euc1Unit, -euc1Unit⟫_ℝ = 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp
    rw [h1]; norm_num
  have hslope := hE_deriv0.tendsto_slope_zero_right
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (0 : ℝ) < h⁻¹ • (E (0 + h) - E 0) :=
    tendsto_const_nhds.eventually_lt hslope (by norm_num)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let h := ε / 2
  have hh_pos : 0 < h := half_pos hε_pos
  have hh_dist : dist h 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; dsimp only [h]; linarith
  refine ⟨h, hh_pos, ?_⟩
  have hslope_pos : 0 < h⁻¹ * (E h - E 0) := by
    simpa [zero_add, smul_eq_mul] using hε hh_dist hh_pos
  have hEh_gt : 0 < E h - E 0 := by
    have hm := mul_lt_mul_of_pos_left hslope_pos hh_pos
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] at hm
    exact hm
  have hE0_eq : E 0 = ‖coordTransform 2 0 (z₁ - z₂)‖ ^ 2 := by
    dsimp [E, Y]; rw [arcFlowFrom_zero, arcFlowFrom_zero]
  have hnorm_lt : ‖coordTransform 2 0 (z₁ - z₂)‖ < ‖Y h‖ := by
    have hsq_lt : ‖coordTransform 2 0 (z₁ - z₂)‖ ^ 2 < ‖Y h‖ ^ 2 := by
      dsimp [E] at hEh_gt; linarith
    nlinarith [norm_nonneg (coordTransform 2 0 (z₁ - z₂)), norm_nonneg (Y h)]
  have hy0_pos : 0 < ‖coordTransform 2 0 (z₁ - z₂)‖ := by
    have : coordTransform 2 0 (z₁ - z₂) = Y 0 := by
      dsimp [Y]; rw [arcFlowFrom_zero, arcFlowFrom_zero]
    rw [this, hY0, norm_vec2_eq]
    simp [norm_smul, norm_euc1Unit]
  have hexp_le : Real.exp (-alphaVal 2 5 1 1 0 * h) ≤ 1 := by
    have hα2 : alphaVal 2 5 1 1 0 = 5 / 2 := by rw [alphaVal_def]; norm_num
    rw [hα2]
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [hindep h h z₁, hindep h h z₂]
  calc Real.exp (-alphaVal 2 5 1 1 0 * h) * ‖coordTransform 2 0 (z₁ - z₂)‖
      ≤ 1 * ‖coordTransform 2 0 (z₁ - z₂)‖ :=
        mul_le_mul_of_nonneg_right hexp_le hy0_pos.le
    _ = ‖coordTransform 2 0 (z₁ - z₂)‖ := one_mul _
    _ < ‖Y h‖ := hnorm_lt

/-- **Note 6a (`Appendix B`, `.tex` line 1475)**: whenever `u > 0`, `M > 0`, `2 * lam < γ`, and
`h ≥ 0`, `constC1 γ u M lam h < constC1Rep γ u M lam h`. -/
theorem constC1_lt_constC1Rep {γ u M lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u) (hM : 0 < M)
    (hlam : 2 * lam < γ) (hh : 0 ≤ h) :
    constC1 γ u M lam h < constC1Rep γ u M lam h := by
  rw [constC1Rep_def]
  have hsub : 0 < etaVal γ lam - lam := by rw [etaVal_def]; linarith
  have hextra : 0 < (2 * u * M / (etaVal γ lam - lam)) *
      (1 + (1 / 2) * (γ + u * M * h) * h * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2)) := by
    positivity
  linarith

/-- **Note 6b flow counterexample (`thm:error_flow`, `.tex` line 1475)**: on `Euc 1` with
`f = quadPotential 1` (`HasULDBounds 1 1`), `γ = 1 > 0`, `u = 4 > 0`, `lam = 0` (`2 * lam < γ`),
zero noise increments, and initial states `z₁ = vec2 euc1Unit 0`, `z₂ = 0` (matching velocities
`z₁ 1 = z₂ 1 = 0` with nonzero position discrepancy `z₁ 0 ≠ z₂ 0`), there exists `h > 0` such that
`‖\widetilde{y}_1 - y_0‖ > constC1 1 4 1 0 h * h * ‖y_0‖`. -/
theorem errata_error_flow_literal_constC1_false :
    let hf := hasULDBounds_quadPotential 1
    let z₁ : Euc2 1 := vec2 euc1Unit 0
    let z₂ : Euc2 1 := 0
    HasULDBounds 1 1 (quadPotential 1) ∧ z₁ 1 = z₂ 1 ∧
      ∃ h > 0,
        constC1 1 4 1 0 h * h * ‖coordTransform 1 0 (z₁ - z₂)‖ <
          ‖coordTransform 1 0
              (arcFlowFrom hf.toHasC1ULDBounds 1 4 h 0 0 0 z₁ h -
                arcFlowFrom hf.toHasC1ULDBounds 1 4 h 0 0 0 z₂ h) -
            coordTransform 1 0 (z₁ - z₂)‖ := by
  let hf := hasULDBounds_quadPotential 1
  let hf1 := hf.toHasC1ULDBounds
  let z₁ : Euc2 1 := vec2 euc1Unit 0
  let z₂ : Euc2 1 := 0
  refine ⟨hf, rfl, ?_⟩
  have hindep : ∀ h τ : ℝ, ∀ z : Euc2 1,
      arcFlowFrom hf1 1 4 h 0 0 0 z τ = arcFlowFrom hf1 1 4 1 0 0 0 z τ := fun h τ z ↦ by
    have hfield : shiftedOdeField 1 4 h (quadPotential 1) 0 0 0 =
        shiftedOdeField 1 4 1 (quadPotential 1) 0 0 0 := by
      funext w; apply vec2_ext <;> simp [shiftedOdeField_def]
    have hd : ∀ s : ℝ, HasDerivAt (arcFlowFrom hf1 1 4 h 0 0 0 z)
        (shiftedOdeField 1 4 1 (quadPotential 1) 0 0 0
          (arcFlowFrom hf1 1 4 h 0 0 0 z s)) s := fun s ↦ by
      rw [← hfield]; exact hasDerivAt_arcFlowFrom hf1 1 4 h 0 0 0 z s
    have heq := ODE.eq_globalSolution (shiftedOdeField 1 4 1 (quadPotential 1) 0 0 0)
      (lipschitzWith_shiftedOdeField hf1 1 4 1 0 0 0) hd
    rw [arcFlowFrom_zero] at heq
    exact congrFun heq τ
  let Lc : Euc2 1 →L[ℝ] Euc2 1 :=
    { toLinearMap :=
        { toFun := coordTransform 1 0
          map_add' := coordTransform_add 1 0
          map_smul' := fun c a ↦ by
            apply vec2_ext <;>
              simp only [coordTransform_def, PiLp.smul_apply, vec2_zero, vec2_one,
                RingHom.id_apply] <;>
              module }
      cont := continuous_coordTransform 1 0 }
  let D : ℝ → Euc2 1 := fun τ ↦
    coordTransform 1 0
      (arcFlowFrom hf1 1 4 1 0 0 0 z₁ τ - arcFlowFrom hf1 1 4 1 0 0 0 z₂ τ) -
      coordTransform 1 0 (z₁ - z₂)
  have hD0 : D 0 = 0 := by
    dsimp [D]; rw [arcFlowFrom_zero, arcFlowFrom_zero, sub_self]
  have hD_deriv0 : HasDerivAt D (vec2 ((-4 : ℝ) • euc1Unit) ((-4 : ℝ) • euc1Unit)) 0 := by
    have hdΔ := (hasDerivAt_arcFlowFrom hf1 1 4 1 0 0 0 z₁ 0).sub
      (hasDerivAt_arcFlowFrom hf1 1 4 1 0 0 0 z₂ 0)
    have hdLc := (Lc.hasFDerivAt.comp_hasDerivAt 0 hdΔ).sub_const (coordTransform 1 0 (z₁ - z₂))
    refine hdLc.congr_deriv ?_
    rw [arcFlowFrom_zero, arcFlowFrom_zero, shiftedOdeField_sub_eq_uldDrift_sub]
    apply vec2_ext <;>
    · ext i; fin_cases i
      simp only [Lc, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        coordTransform_def, etaVal_def, uldDrift_def, gradient_quadPotential, id_eq, z₁, z₂,
        vec2_zero, vec2_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring
  have hnorm_deriv : ‖vec2 ((-4 : ℝ) • euc1Unit) ((-4 : ℝ) • euc1Unit)‖ = 4 * √2 := by
    rw [norm_vec2_eq, norm_smul, Real.norm_eq_abs, norm_euc1Unit]
    calc √((|-4| * 1) ^ 2 + (|-4| * 1) ^ 2 : ℝ)
        = √(4 ^ 2 * 2) := by congr 1; norm_num
      _ = 4 * √2 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hslope_norm : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • D h‖) (𝓝[>] 0) (𝓝 (4 * √2)) := by
    have ht := hD_deriv0.tendsto_slope_zero_right.norm
    rw [hnorm_deriv] at ht
    refine ht.congr fun h ↦ ?_
    simp [hD0]
  have hc1_cont : Continuous (fun h : ℝ ↦ constC1 1 4 1 0 h) := by
    simp only [constC1_def, etaVal_def]; fun_prop
  have hc1_0 : constC1 1 4 1 0 0 = √2 := by
    simp [constC1_def, etaVal_def]
  have hev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 3 * √2 < ‖h⁻¹ • D h‖ :=
    tendsto_const_nhds.eventually_lt hslope_norm
      (by linarith [Real.sqrt_pos.mpr zero_lt_two])
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), constC1 1 4 1 0 h < 2 * √2 :=
    (hc1_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by rw [hc1_0]; linarith [Real.sqrt_pos.mpr zero_lt_two])
  have hev_both := hev1.and hev2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_both
  obtain ⟨ε, hε_pos, hε⟩ := hev_both
  let h := ε / 2
  have hh_pos : 0 < h := half_pos hε_pos
  have hh_dist : dist h 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; dsimp only [h]; linarith
  obtain ⟨hgt, hlt⟩ := hε hh_dist hh_pos
  refine ⟨h, hh_pos, ?_⟩
  have hy0_norm : ‖coordTransform 1 0 (z₁ - z₂)‖ = 1 := by
    have hc : coordTransform 1 0 (z₁ - z₂) = vec2 0 euc1Unit := by
      apply vec2_ext <;> simp [coordTransform_def, etaVal_def, z₁, z₂]
    rw [hc, norm_vec2_eq, norm_euc1Unit]; simp
  rw [hy0_norm, mul_one, hindep h h z₁, hindep h h z₂]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)] at hgt
  have hm := mul_lt_mul_of_pos_left hgt hh_pos
  rw [← mul_assoc h h⁻¹, mul_inv_cancel₀ hh_pos.ne', one_mul] at hm
  have hc_mul : constC1 1 4 1 0 h * h < 2 * √2 * h :=
    mul_lt_mul_of_pos_right hlt hh_pos
  have h23 : 2 * √2 * h < h * (3 * √2) := by
    have : 0 < √2 * h := by positivity
    linarith
  exact hc_mul.trans (h23.trans hm)

end ContractionAndErrorFlowNotes

section AppendixConstantsAndSOFANotes

/-- **Note 7a (`Appendices C–D`, `.tex` lines 1558, 1747, 1833)**: whenever `p ∈ {2, 4, 8}`,
`1 < sigmaVal γ u`, and `0 < h`, omitting `σ` from `constCB d p` makes `constC4Paper`,
`constCAbsWVPaper`, and `constCWVPaper` strictly smaller than `constC4Rep`, `constCAbsWVRep`,
and `constCWVRep`. -/
theorem constC4Paper_lt_constC4Rep_of_one_lt_sigma (d : ℕ) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) {γ u M h : ℝ} (hσ : 1 < sigmaVal γ u) (hh : 0 < h) :
    constC4Paper d p γ u M h < constC4Rep d p γ u M h ∧
      constCAbsWVPaper d p γ u M h < constCAbsWVRep d p γ u M h ∧
      constCWVPaper d p γ u M h < constCWVRep d p γ u M h := by
  have : 0 < constC d p := by
    rcases hp with rfl | rfl | rfl
    · rw [constC_two]; exact zero_lt_one
    · exact zero_lt_one.trans_le (one_le_constC_four d)
    · exact zero_lt_one.trans_le (one_le_constC_eight d)
  have hcb_pos : 0 < constCB d p := by rw [constCB_def]; positivity
  have hc4 : constC4Paper d p γ u M h < constC4Rep d p γ u M h := by
    rw [constC4Paper_def, constC4Rep_def]
    nlinarith
  refine ⟨hc4, ?_, ?_⟩
  · rw [constCAbsWVPaper_def, constCAbsWVRep_def]
    have hsq : 0 < √h := Real.sqrt_pos.mpr hh
    nlinarith [mul_lt_mul_of_pos_right hc4 hsq]
  · rw [constCWVPaper_def, constCWVRep_def]
    linarith

private lemma lpNorm_pi_add_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {X Y : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    lpNorm P p (X + Y) ≤ lpNorm P p X + lpNorm P p Y :=
  lpNorm_add_le hp hX hY

private lemma lpNorm_pi_sub_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {X Y : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    lpNorm P p (X - Y) ≤ lpNorm P p X + lpNorm P p Y := by
  rw [sub_eq_add_neg]
  exact (lpNorm_pi_add_le hp hX hY.neg).trans_eq
    (by rw [show (-Y) = fun ω ↦ -Y ω from rfl, lpNorm_neg])

private lemma lpNorm_pi_smul {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (c : ℝ) (X : Ω → E) :
    lpNorm P 2 (c • X) = |c| * lpNorm P 2 X :=
  lpNorm_smul P zero_lt_two c X

private lemma errata_c4_pathwise_decomp (hf1 : HasC1ULDBounds 1 1 (quadPotential 1))
    {h : ℝ} {t : ℕ → ℝ} (ht : IsTimeGrid t) (hsub10 : t 1 - t 0 = h)
    {W : ℝ → Euc 1} (hWc : Continuous W) :
    (12 * sigmaVal 1 50) • brownianK W (t 0) (t 1) =
      (uldV 1 50 (quadPotential 1) W 0 (t 1) - arcV hf1 1 50 t W 0 0 (t 1)) +
        ((∫ r in (t 0)..(t 1),
            (uldV 1 50 (quadPotential 1) W 0 (max 0 r) - arcV hf1 1 50 t W 0 0 r)) +
          (50 : ℝ) • (∫ r in (t 0)..(t 1),
            (uldX 1 50 (quadPotential 1) W 0 (max 0 r) - arcX hf1 1 50 t W 0 0 r)) -
          (sigmaVal 1 50 * h) • (brownianH W (t 0) (t 1) + (6 : ℝ) • brownianK W (t 0) (t 1))) := by
  have hexp := arcV_sub_uldV_eq_integral hf1 1 50 ht hWc 0 0 ⟨ht.le_succ 0, le_rfl⟩
  have hB0 : brownianBridgePiecewise W (t 0) (t 1) (t 1) = 0 :=
    brownianBridgePiecewise_self_right _ (ht.strictMono 0).ne
  have hdiv1 : (t 1 - t 0) / stepSize t 0 = 1 := by
    rw [stepSize_def, div_self (sub_ne_zero.mpr (ht.strictMono 0).ne')]
  have hiv_eq : (∫ r in (t 0)..(t 1),
        (uldV 1 50 (quadPotential 1) W 0 r - arcV hf1 1 50 t W 0 0 r)) =
      ∫ r in (t 0)..(t 1),
        (uldV 1 50 (quadPotential 1) W 0 (max 0 r) - arcV hf1 1 50 t W 0 0 r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (ht.le_succ 0)] at hr
    rw [max_eq_right ((ht.nonneg 0).trans hr.1)]
  have hix_eq : (∫ r in (t 0)..(t 1),
        (gradient (quadPotential 1) (uldX 1 50 (quadPotential 1) W 0 r) -
          gradient (quadPotential 1) (arcX hf1 1 50 t W 0 0 r))) =
      ∫ r in (t 0)..(t 1),
        (uldX 1 50 (quadPotential 1) W 0 (max 0 r) - arcX hf1 1 50 t W 0 0 r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (ht.le_succ 0)] at hr
    rw [gradient_quadPotential, id_eq, id_eq, max_eq_right ((ht.nonneg 0).trans hr.1)]
  rw [hB0, brownianBridgePiecewise_self_left, sub_self, smul_zero, sub_zero, hdiv1, mul_one,
    hiv_eq, hix_eq, hsub10] at hexp
  calc (12 * sigmaVal 1 50) • brownianK W (t 0) (t 1)
      = -(arcV hf1 1 50 t W 0 0 (t 1) - uldV 1 50 (quadPotential 1) W 0 (t 1)) +
          ((1 : ℝ) • (∫ r in (t 0)..(t 1),
              (uldV 1 50 (quadPotential 1) W 0 (max 0 r) - arcV hf1 1 50 t W 0 0 r)) +
            (50 : ℝ) • (∫ r in (t 0)..(t 1),
              (uldX 1 50 (quadPotential 1) W 0 (max 0 r) - arcX hf1 1 50 t W 0 0 r)) -
            (1 * sigmaVal 1 50 * h) •
              (brownianH W (t 0) (t 1) + (6 : ℝ) • brownianK W (t 0) (t 1))) := by
        rw [hexp]; module
    _ = (uldV 1 50 (quadPotential 1) W 0 (t 1) - arcV hf1 1 50 t W 0 0 (t 1)) +
          ((∫ r in (t 0)..(t 1),
              (uldV 1 50 (quadPotential 1) W 0 (max 0 r) - arcV hf1 1 50 t W 0 0 r)) +
            (50 : ℝ) • (∫ r in (t 0)..(t 1),
              (uldX 1 50 (quadPotential 1) W 0 (max 0 r) - arcX hf1 1 50 t W 0 0 r)) -
            (sigmaVal 1 50 * h) •
              (brownianH W (t 0) (t 1) + (6 : ℝ) • brownianK W (t 0) (t 1))) := by
        simp only [one_mul, one_smul]; abel

private lemma errata_c4_k_norm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ → Ω → Euc 1} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    {h : ℝ} (hh_pos : 0 < h) {t : ℕ → ℝ} (ht : IsTimeGrid t) (hsub10 : t 1 - t 0 = h) :
    lpNorm P 2 (fun ω ↦ (12 * sigmaVal 1 50) • brownianK (fun τ ↦ W τ ω) (t 0) (t 1)) =
      2 * √5 * √h := by
  obtain ⟨_, _, hK_law, _⟩ := hk_st_laws_and_indep hW (ht.nonneg 0) (ht.le_succ 0)
  have hσ_eq : sigmaVal 1 50 = 10 := by
    rw [sigmaVal_def]
    calc √(2 * 1 * 50 : ℝ) = √(10 ^ 2 : ℝ) := by norm_num
      _ = 10 := Real.sqrt_sq (by norm_num)
  rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    lpNorm_multivariateGaussian_scale
      (div_nonneg (sub_nonneg.mpr (ht.le_succ 0)) (by norm_num)) hK_law (p := 2) (Or.inl rfl)]
  rw [hσ_eq, hsub10, constC_two, Nat.cast_one, Real.sqrt_one, mul_one, mul_one,
    abs_of_nonneg (by norm_num), Real.sqrt_div hh_pos.le 720]
  have h720 : √(720 : ℝ) = 12 * √5 := by
    rw [show (720 : ℝ) = 12 ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [h720]
  have h5 : (10 : ℝ) / √5 = 2 * √5 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  calc (12 * 10 : ℝ) * (√h / (12 * √5))
      = (10 / √5) * √h := by field_simp
    _ = 2 * √5 * √h := by rw [h5]

private lemma errata_c4_int_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc 1} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) (hf1 : HasC1ULDBounds 1 1 (quadPotential 1))
    {h : ℝ} (hh_pos : 0 < h) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    (hstep : stepSize t 0 = h) (hsub10 : t 1 - t 0 = h) :
    MemLp (fun ω ↦ uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (t 1) -
        arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 (t 1)) (ENNReal.ofReal 2) P ∧
      MemLp (fun ω ↦ ∫ r in (t 0)..(t 1),
          (uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
            arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) (ENNReal.ofReal 2) P ∧
      lpNorm P 2 (fun ω ↦ ∫ r in (t 0)..(t 1),
          (uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
            arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) ≤
        constC2 1 2 1 50 1 h * h * √h ∧
      MemLp (fun ω ↦ ∫ r in (t 0)..(t 1),
          (uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
            arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) (ENNReal.ofReal 2) P ∧
      lpNorm P 2 (fun ω ↦ ∫ r in (t 0)..(t 1),
          (uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
            arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) ≤
        (1 / 2) * constC3 1 2 1 50 1 h * h ^ 2 * √h := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hz₀_sm : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ (0 : Euc2 1)) := stronglyMeasurable_const
  have hz₀_mem : MemLp (fun _ : Ω ↦ (0 : Euc2 1)) (ENNReal.ofReal 2) P := memLp_const 0
  have hz₀_mem_nat : MemLp (fun _ : Ω ↦ (0 : Euc2 1)) (ENNReal.ofReal ((2 : ℕ) : ℝ)) P :=
    memLp_const 0
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf1 1 50 ht hz₀_sm one_le_two hz₀_mem 0
  obtain ⟨hc2_bd, hc3_bd, _⟩ := lpNorm_inside_estimate hW hf1 zero_le_one
    (by norm_num : (0 : ℝ) ≤ 50) ht hz₀_sm (Or.inl rfl) hz₀_mem_nat 0
  obtain ⟨hzv_unc, hzx_unc⟩ := stronglyMeasurable_uncurry_uld_sub_arc hW hf1 1 50 ht hz₀_sm 0
  have hzv_bd : ∀ r ∈ Icc (t 0) (t 1), ∀ ω,
      ‖uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
        arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r‖ ≤ 2 * B ω := fun r hr ω ↦ by
    have ⟨h1, h2⟩ := hB_bd r hr ω
    rw [max_eq_right ((ht.nonneg 0).trans hr.1)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_snd_le_vec2 _) (norm_snd_le_vec2 _)).trans (by linarith))
  have hzx_bd : ∀ r ∈ Icc (t 0) (t 1), ∀ ω,
      ‖uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
        arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r‖ ≤ 2 * B ω := fun r hr ω ↦ by
    have ⟨h1, h2⟩ := hB_bd r hr ω
    rw [max_eq_right ((ht.nonneg 0).trans hr.1)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_fst_le_vec2 _) (norm_fst_le_vec2 _)).trans (by linarith))
  have hzv_cont : ∀ ω, ContinuousOn
      (fun s ↦ uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 s) -
        arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 s) (Icc (t 0) (t 1)) := fun ω ↦
    (((continuous_uldV hf1 1 50 (hW.continuous_path ω) 0).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0)).continuousOn
  have hzx_cont : ∀ ω, ContinuousOn
      (fun s ↦ uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 s) -
        arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 s) (Icc (t 0) (t 1)) := fun ω ↦
    (((continuous_uldX hf1 1 50 (hW.continuous_path ω) 0).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0)).continuousOn
  have hzv_mem : ∀ r ∈ Icc (t 0) (t 1), MemLp
      (fun ω ↦ uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
        arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r) (ENNReal.ofReal 2) P := fun r hr ↦
    (hB_mem.const_mul 2).mono'
      (hzv_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzv_bd r hr ω)
  have hzx_mem : ∀ r ∈ Icc (t 0) (t 1), MemLp
      (fun ω ↦ uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
        arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r) (ENNReal.ofReal 2) P := fun r hr ↦
    (hB_mem.const_mul 2).mono'
      (hzx_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzx_bd r hr ω)
  obtain ⟨hIv_mem, hIv_le⟩ := memLp_and_lpNorm_intervalIntegral_le (ht.le_succ 0)
    ⟨ht.le_succ 0, le_rfl⟩ one_le_two hzv_unc hzv_cont hzv_mem (hB_mem.const_mul 2) hzv_bd
  obtain ⟨hIx_mem, hIx_le⟩ := memLp_and_lpNorm_intervalIntegral_le (ht.le_succ 0)
    ⟨ht.le_succ 0, le_rfl⟩ one_le_two hzx_unc hzx_cont hzx_mem (hB_mem.const_mul 2) hzx_bd
  have hV_mem : MemLp (fun ω ↦ uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (t 1) -
      arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 (t 1)) (ENNReal.ofReal 2) P := by
    have heq : (fun ω ↦ uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (t 1) -
        arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 (t 1)) =
        fun ω ↦ uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 (t 1)) -
          arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 (t 1) := by
      funext ω; rw [max_eq_right (ht.nonneg 1)]
    rw [heq]; exact hzv_mem (t 1) ⟨ht.le_succ 0, le_rfl⟩
  have hIv_bd : lpNorm P 2 (fun ω ↦ ∫ r in (t 0)..(t 1),
      (uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
        arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) ≤ constC2 1 2 1 50 1 h * h * √h := by
    have hcgr : (∫ r in (t 0)..(t 1), lpNorm P 2 (fun ω ↦
          uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
            arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) =
        ∫ r in (t 0)..(t 1), lpNorm P 2 (fun ω ↦
          uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 r -
            arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (ht.le_succ 0)] at hr
      exact lpNorm_congr_ae 2 (ae_of_all P fun ω ↦ by rw [max_eq_right ((ht.nonneg 0).trans hr.1)])
    have hc2_end := hc2_bd (t 1) ⟨ht.le_succ 0, le_rfl⟩
    rw [Nat.cast_ofNat, hstep, hsub10, Nat.cast_one, Real.sqrt_one, mul_one] at hc2_end
    have hh32 : h ^ ((3 : ℝ) / 2) = h * √h := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh_pos.le (by norm_num)]
      congr 1; norm_num
    rw [hh32] at hc2_end
    exact (hIv_le.trans_eq hcgr).trans (by simpa only [mul_assoc] using hc2_end)
  have hIx_bd : lpNorm P 2 (fun ω ↦ ∫ r in (t 0)..(t 1),
      (uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
        arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) ≤
      (1 / 2) * constC3 1 2 1 50 1 h * h ^ 2 * √h := by
    have hpt : ∀ r ∈ uIcc (t 0) (t 1), lpNorm P 2 (fun ω ↦
          uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
            arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r) ≤
        (constC3 1 2 1 50 1 h * √h) * (r - t 0) := fun r hr ↦ by
      rw [uIcc_of_le (ht.le_succ 0)] at hr
      have hcgr : lpNorm P 2 (fun ω ↦
            uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
              arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r) =
          lpNorm P 2 (fun ω ↦
            uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 r -
              arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r) :=
        lpNorm_congr_ae 2 (ae_of_all P fun ω ↦ by rw [max_eq_right ((ht.nonneg 0).trans hr.1)])
      have hc3_r := hc3_bd r hr
      rw [Nat.cast_ofNat, hstep, Nat.cast_one, Real.sqrt_one, mul_one] at hc3_r
      rwa [hcgr]
    have hzx_lp_c : ContinuousOn (fun r ↦ lpNorm P 2 (fun ω ↦
        uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
          arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) (Icc (t 0) (t 1)) :=
      continuousOn_lpNorm_of_dominated (ht.le_succ 0) one_le_two hzx_cont
        (fun r hr ↦ (hzx_mem r hr).aestronglyMeasurable) (hB_mem.const_mul 2) hzx_bd
    have hi_lin : IntervalIntegrable
        (fun r : ℝ ↦ (constC3 1 2 1 50 1 h * √h) * (r - t 0)) volume (t 0) (t 1) :=
      ((continuous_id'.sub continuous_const).const_mul _).intervalIntegrable (t 0) (t 1)
    have hm := intervalIntegral.integral_mono_on (ht.le_succ 0)
      (hzx_lp_c.intervalIntegrable_of_Icc (μ := volume) (ht.le_succ 0)) hi_lin
      (fun r hr ↦ hpt r (by rwa [uIcc_of_le (ht.le_succ 0)]))
    rw [intervalIntegral.integral_const_mul, integral_sub_const_one, hsub10] at hm
    exact (hIx_le.trans hm).trans_eq (by ring)
  exact ⟨hV_mem, hIv_mem, hIv_bd, hIx_mem, hIx_bd⟩

private lemma errata_c4_step_lower_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc 1} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) (hf1 : HasC1ULDBounds 1 1 (quadPotential 1))
    {h : ℝ} (hh_pos : 0 < h) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    (hstep : stepSize t 0 = h) (hsub10 : t 1 - t 0 = h) :
    2 * √5 * √h - constC3 1 2 1 50 1 h * (1 + 25 * h) * h * √h ≤
      lpNorm P 2 (fun ω ↦ uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (t 1) -
        arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 (t 1)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hV_mem, hIv_mem, hIv_bd, hIx_mem, hIx_bd⟩ :=
    errata_c4_int_bounds hW hf1 hh_pos ht hstep hsub10
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg 0) (ht.strictMono 0)
  have hHK_mem : MemLp (fun ω ↦ brownianH (fun τ ↦ W τ ω) (t 0) (t 1) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t 0) (t 1)) (ENNReal.ofReal 2) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal 2) (by simp)
  have hHK_le := lpNorm_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg 0) (ht.strictMono 0)
    (p := 2) (Or.inl rfl)
  rw [Nat.cast_ofNat, hsub10, Nat.cast_one, Real.sqrt_one, mul_one] at hHK_le
  have hdecomp : (fun ω ↦ (12 * sigmaVal 1 50) • brownianK (fun τ ↦ W τ ω) (t 0) (t 1)) =
      (fun ω ↦ uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (t 1) -
          arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 (t 1)) +
        (((fun ω ↦ ∫ r in (t 0)..(t 1),
              (uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
                arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) +
            (50 : ℝ) • (fun ω ↦ ∫ r in (t 0)..(t 1),
              (uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
                arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r))) -
          (sigmaVal 1 50 * h) • (fun ω ↦ brownianH (fun τ ↦ W τ ω) (t 0) (t 1) +
            (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t 0) (t 1))) :=
    funext fun ω ↦ errata_c4_pathwise_decomp hf1 ht hsub10 (hW.continuous_path ω)
  have htri := lpNorm_pi_add_le one_le_two hV_mem
    ((hIv_mem.add (hIx_mem.const_smul (50 : ℝ))).sub (hHK_mem.const_smul (sigmaVal 1 50 * h)))
  rw [← hdecomp, errata_c4_k_norm hW.toIsStandardBrownianVec hh_pos ht hsub10] at htri
  have h50_bd : lpNorm P 2 ((50 : ℝ) • fun ω ↦ ∫ r in (t 0)..(t 1),
        (uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
          arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) ≤
      25 * constC3 1 2 1 50 1 h * h ^ 2 * √h := by
    rw [lpNorm_pi_smul, abs_of_nonneg (by norm_num)]
    calc 50 * lpNorm P 2 (fun ω ↦ ∫ r in (t 0)..(t 1),
            (uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
              arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r))
        ≤ 50 * ((1 / 2) * constC3 1 2 1 50 1 h * h ^ 2 * √h) :=
          mul_le_mul_of_nonneg_left hIx_bd (by norm_num)
      _ = 25 * constC3 1 2 1 50 1 h * h ^ 2 * √h := by ring
  have hHK_bd : lpNorm P 2 ((sigmaVal 1 50 * h) • fun ω ↦ brownianH (fun τ ↦ W τ ω) (t 0) (t 1) +
        (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t 0) (t 1)) ≤
      sigmaVal 1 50 * constCK 1 2 * h * √h := by
    have hσh_nn : 0 ≤ sigmaVal 1 50 * h := mul_nonneg (sigmaVal_nonneg 1 50) hh_pos.le
    rw [lpNorm_pi_smul, abs_of_nonneg hσh_nn, hHK_le]
    exact le_of_eq (by ring)
  have hR_le : lpNorm P 2 (((fun ω ↦ ∫ r in (t 0)..(t 1),
            (uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
              arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) +
          (50 : ℝ) • (fun ω ↦ ∫ r in (t 0)..(t 1),
            (uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
              arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r))) -
        (sigmaVal 1 50 * h) • (fun ω ↦ brownianH (fun τ ↦ W τ ω) (t 0) (t 1) +
          (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t 0) (t 1))) ≤
      constC3 1 2 1 50 1 h * (1 + 25 * h) * h * √h :=
    calc _ ≤ lpNorm P 2 ((fun ω ↦ ∫ r in (t 0)..(t 1),
                (uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
                  arcV hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r)) +
              (50 : ℝ) • (fun ω ↦ ∫ r in (t 0)..(t 1),
                (uldX 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (max 0 r) -
                  arcX hf1 1 50 t (fun τ ↦ W τ ω) 0 0 r))) +
            lpNorm P 2 ((sigmaVal 1 50 * h) • fun ω ↦ brownianH (fun τ ↦ W τ ω) (t 0) (t 1) +
              (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t 0) (t 1)) :=
          lpNorm_pi_sub_le one_le_two (hIv_mem.add (hIx_mem.const_smul (50 : ℝ)))
            (hHK_mem.const_smul (sigmaVal 1 50 * h))
      _ ≤ (constC2 1 2 1 50 1 h * h * √h + 25 * constC3 1 2 1 50 1 h * h ^ 2 * √h) +
            sigmaVal 1 50 * constCK 1 2 * h * √h :=
          add_le_add ((lpNorm_pi_add_le one_le_two hIv_mem (hIx_mem.const_smul (50 : ℝ))).trans
            (add_le_add hIv_bd h50_bd)) hHK_bd
      _ = constC3 1 2 1 50 1 h * (1 + 25 * h) * h * √h := by rw [constC3_def]; ring
  exact sub_le_iff_le_add.mpr (htri.trans (add_le_add le_rfl hR_le))

/-- **Note 7b stochastic `L_2` counterexample (`thm:inside_estimate`, `.tex` line 1558)**: on any
filtered Brownian motion `(Ω, ℱ, W, P)` in dimension `d = 1`, for `γ = 1 > 0`, `u = 50 > 0`
(`σ = 10 > 1`), `f = quadPotential 1` (`HasULDBounds 1 1`), and `z₀ = 0`, there exists `h > 0`
such that at `r = t_1 = h ∈ [t_0, t_1]`, `‖v_r - \wv_r‖_{L_2}` strictly exceeds the literal
`constC4Paper 1 2 1 50 1 h * √1 * √(r - t_0)` bound. -/
theorem errata_first_estimates_literal_constC4Paper_false {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc 1} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) :
    let hf := hasULDBounds_quadPotential 1
    ∃ h > 0,
      let t := constGrid h
      constC4Paper 1 2 1 50 1 (stepSize t 0) * √(1 : ℝ) * √(t 1 - t 0) <
        lpNorm P 2 (fun ω ↦
          uldV 1 50 (quadPotential 1) (fun τ ↦ W τ ω) 0 (t 1) -
            arcV hf.toHasC1ULDBounds 1 50 t (fun τ ↦ W τ ω) 0 0 (t 1)) := by
  let remFn : ℝ → ℝ := fun h ↦ 2 * constC3 1 2 1 50 1 h * (1 + 25 * h) * h
  have hrem_cont : Continuous remFn := by
    dsimp [remFn]; simp only [constC3_def, constC2_def]; fun_prop
  have hrem0 : remFn 0 = 0 := by dsimp [remFn]; ring
  have hgap_pos : 0 < (9 / 5 : ℝ) * √5 - 1 := by
    have hsq5 : (2 : ℝ) < √5 := by
      rw [show (2 : ℝ) = √(2 ^ 2 : ℝ) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), remFn h < (9 / 5 : ℝ) * √5 - 1 :=
    (hrem_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by rw [hrem0]; exact hgap_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  obtain ⟨h, hh_pos, hh_lt_ε⟩ : ∃ h, 0 < h ∧ h < ε := ⟨ε / 2, half_pos hε_pos, half_lt_self hε_pos⟩
  have hh_dist : dist h 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact hh_lt_ε
  have hsmall := hε hh_dist hh_pos
  refine ⟨h, hh_pos, ?_⟩
  dsimp only
  have hstep : stepSize (constGrid h) 0 = h := stepSize_constGrid h 0
  have hsub10 : constGrid h 1 - constGrid h 0 = h := by simp [constGrid_def]
  have hlow := errata_c4_step_lower_bound hW (hasULDBounds_quadPotential 1).toHasC1ULDBounds
    hh_pos (isTimeGrid_constGrid hh_pos) hstep hsub10
  rw [hstep, hsub10, Real.sqrt_one, mul_one, constC4Paper_def, constCB_def, constC_two, mul_one]
  have hlt_coef : (1 + √5 / 5) + constC3 1 2 1 50 1 h * (1 + 1 / 2 * 50 * 1 * h) * h <
      2 * √5 - constC3 1 2 1 50 1 h * (1 + 25 * h) * h := by
    dsimp [remFn] at hsmall; linarith
  have hmul_sq : ((1 + √5 / 5) + constC3 1 2 1 50 1 h * (1 + 1 / 2 * 50 * 1 * h) * h) * √h <
      2 * √5 * √h - constC3 1 2 1 50 1 h * (1 + 25 * h) * h * √h := by
    calc ((1 + √5 / 5) + constC3 1 2 1 50 1 h * (1 + 1 / 2 * 50 * 1 * h) * h) * √h
        < (2 * √5 - constC3 1 2 1 50 1 h * (1 + 25 * h) * h) * √h :=
          mul_lt_mul_of_pos_right hlt_coef (Real.sqrt_pos.mpr hh_pos)
      _ = 2 * √5 * √h - constC3 1 2 1 50 1 h * (1 + 25 * h) * h * √h := by ring
  exact hmul_sq.trans_le hlow

/-- **Note 8a (`thm:first_local_estimate`, `.tex` lines 1642, 1662)**: whenever `p ∈ {2, 4, 8}`,
`γ > 0`, `u > 0`, `M > 0`, `lam < γ`, and `h > 0`, `constC6Lam < constC6LamRep`. -/
theorem constC6Lam_lt_constC6LamRep (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    {γ u M lam h : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 < M) (hlam : lam < γ) (hh : 0 < h) :
    constC6Lam d p γ u M lam h < constC6LamRep d p γ u M lam h := by
  rw [constC6Lam_def, constC6LamRep_def, constC3_def]
  have hc_pos : 0 < constC d p := by
    rcases hp with rfl | rfl | rfl
    · rw [constC_two]; exact zero_lt_one
    · exact zero_lt_one.trans_le (one_le_constC_four d)
    · exact zero_lt_one.trans_le (one_le_constC_eight d)
  have : 0 < constCK d p := by rw [constCK_def]; positivity
  have : 0 < sigmaVal γ u := by rw [sigmaVal_def]; exact Real.sqrt_pos.mpr (by positivity)
  have : 0 < γ - lam := sub_pos.mpr hlam
  have hgap : 0 < (1 / 6) * (γ - lam) * u * M * (sigmaVal γ u * constCK d p) * h := by positivity
  linarith [hgap]

/-- **Note 8b (`thm:first_local_estimate_y`, `.tex` line 1672)**: whenever `γ > 0`, `u > 0`,
`M > 0`, and `h > 0`, `constC6 < constC6Rep`. -/
theorem constC6_lt_constC6Rep (d : ℕ) {γ u M h : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 < M)
    (hh : 0 < h) :
    constC6 d γ u M h < constC6Rep d γ u M h := by
  rw [constC6_def, constC6Rep_def, constC3_def]
  have : 0 < constCK d 2 := by rw [constCK_def, constC_two]; positivity
  have : 0 < sigmaVal γ u := by rw [sigmaVal_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hgap : 0 < (1 / 6) * γ * (u * M * (sigmaVal γ u * constCK d 2)) * h := by positivity
  linarith [hgap]

/-- **Note 9 (`thm:second_local_estimate_y`, `.tex` line 2022)**: for `d = 1`, `γ > 0`, `u > 0`,
`M ≥ 0`, and `h ≥ 0`, `constC8Paper` is independent of `M₂` (misnumbering `2 u C_7` as `2 u C_6`),
so there exists `M₂ > 0` with `constC8Paper 1 γ u M h < constC8YRep 1 γ u M M₂ h`. -/
theorem constC8Paper_lt_constC8YRep_of_large_M2 {γ u M h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM : 0 ≤ M) (hh : 0 ≤ h) :
    ∃ M₂ > 0, constC8Paper 1 γ u M h < constC8YRep 1 γ u M M₂ h := by
  have : 0 < sigmaVal γ u := by rw [sigmaVal_def]; exact Real.sqrt_pos.mpr (by positivity)
  have : 0 < constCX 1 4 u := by
    rw [constCX_def]; have := one_le_constC_four 1; positivity
  have : 0 < constCWX 1 4 γ u M h := by
    rw [constCWX_def]
    have := constC3_nonneg 1 4 hγ.le hu.le hM hh
    positivity
  have : 0 < constCK 1 4 := by
    rw [constCK_def]; have := one_le_constC_four 1; positivity
  let K : ℝ := (1 / 6) * constC3 1 4 γ u M h * constCAbsWVRep 1 4 γ u M h +
    (4 / 35) * constC4Rep 1 4 γ u M h * constCX 1 4 u +
    (1 / 6) * sigmaVal γ u * constCWX 1 4 γ u M h * constCK 1 4
  have hK_pos : 0 < K := by
    dsimp [K]
    have t1 : 0 ≤ (1 / 6) * constC3 1 4 γ u M h * constCAbsWVRep 1 4 γ u M h := by
      have := constC3_nonneg 1 4 hγ.le hu.le hM hh
      have := constCAbsWVRep_nonneg 1 4 hγ.le hu.le hM hh
      positivity
    have t2 : 0 ≤ (4 / 35) * constC4Rep 1 4 γ u M h * constCX 1 4 u := by
      have := constC4Rep_nonneg 1 4 hγ.le hu.le hM hh
      positivity
    have t3 : 0 < (1 / 6) * sigmaVal γ u * constCWX 1 4 γ u M h * constCK 1 4 := by positivity
    linarith
  let M₂ : ℝ := max 1 ((constC6 1 γ u M h + 1) / K)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M₂, hM₂_pos, ?_⟩
  have hMK : constC6 1 γ u M h + 1 ≤ M₂ * K := by
    have hle : (constC6 1 γ u M h + 1) / K ≤ M₂ := le_max_right _ _
    have hm := mul_le_mul_of_nonneg_right hle hK_pos.le
    rwa [div_mul_cancel₀ _ hK_pos.ne'] at hm
  have hc7_gt : constC6 1 γ u M h < constC7Rep 1 γ u M M₂ h := by
    rw [constC7Rep_def]
    have htail_nn : 0 ≤ M * ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((8 / 105) * γ * constC4Rep 1 2 γ u M h + (1 / 6) * γ * sigmaVal γ u * constCK 1 2 +
          (1 / 24) * u * M * constC3 1 2 γ u M h * h) := by
      have := constC4Rep_nonneg 1 2 hγ.le hu.le hM hh
      have := constCK_nonneg 1 2
      have := constC3_nonneg 1 2 hγ.le hu.le hM hh
      positivity
    dsimp [K] at hMK
    linarith
  rw [constC8Paper_def, constC8YRep_def]
  nlinarith [mul_lt_mul_of_pos_left hc7_gt (show 0 < 2 * u by positivity)]

/-- **Note 9b (`thm:fx_hessian_estimate`, `.tex` line 1931, and `thm:const_step_med_estimate` /
`cor:hessian_order`, `.tex` lines 2036, 2053)**: when `M₂ = 0`, `M > 0`, `γ > 0`,
`1 < sigmaVal γ u`, and `h ≥ 0`, `constC7 d γ u M 0 h < constC7Rep d γ u M 0 h`; moreover,
whenever `γ > 0`, `1 / 2 ≤ u`, `M ≥ 0`, `M₂ ≥ 0`, and `h ≥ 0`,
`constC7Rep d γ u M M₂ h < constC8YRep d γ u M M₂ h` (so at `joint_standing_hypotheses_witness`
parameters `d = 1, γ = 3, u = 1, M = 1, M₂ = 0, h = 1`, the printed `C_7` at `L2036, L2053`
satisfies `constC7 < constC7Rep < constC8YRep`). -/
theorem constC7_lt_constC7Rep_of_M2_zero (d : ℕ) (hd : 0 < d) {γ u M h : ℝ}
    (hγ : 0 < γ) (hM : 0 < M) (hσ : 1 < sigmaVal γ u) :
    constC7 d γ u M 0 h < constC7Rep d γ u M 0 h := by
  rw [constC7_def, constC7Rep_def]
  simp only [zero_mul, zero_add]
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have hcb_pos : 0 < constCB d 2 := by rw [constCB_def, constC_two]; positivity
  have hc4_lt : constC4Paper d 2 γ u M h < constC4Rep d 2 γ u M h := by
    rw [constC4Paper_def, constC4Rep_def]
    nlinarith
  gcongr

theorem constC7Rep_lt_constC8YRep (d : ℕ) (hd : 0 < d) {γ u M M₂ h : ℝ}
    (hγ : 0 < γ) (hu : 1 / 2 ≤ u) (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) (hh : 0 ≤ h) :
    constC7Rep d γ u M M₂ h < constC8YRep d γ u M M₂ h := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hc7_nn : 0 ≤ constC7Rep d γ u M M₂ h :=
    constC7Rep_nonneg d hγ.le hu_pos.le hM hM₂ hh
  have hc2_nn : 0 ≤ constC2 d 2 γ u M h := constC2_nonneg d 2 hγ.le hu_pos.le hM hh
  have hc3_nn : 0 ≤ constC3 d 2 γ u M h := constC3_nonneg d 2 hγ.le hu_pos.le hM hh
  have hσ_pos : 0 < sigmaVal γ u := by rw [sigmaVal_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hck_pos : 0 < constCK d 2 := by rw [constCK_def, constC_two]; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have h2u : constC7Rep d γ u M M₂ h ≤ 2 * u * constC7Rep d γ u M M₂ h := by
    nlinarith
  have htail_pos : 0 < (1 / 6 : ℝ) * γ * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
      (γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
        γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 4 : ℝ) * γ * u * M * constC3 d 2 γ u M h * h) := by
    have hpos_term : 0 < γ ^ 2 * sigmaVal γ u * constCK d 2 := by positivity
    have h1 : 0 ≤ γ ^ 2 * constC2 d 2 γ u M h := by positivity
    have h2 : 0 ≤ u * M * constC3 d 2 γ u M h := by positivity
    have h3 : 0 ≤ (1 / 4 : ℝ) * γ * u * M * constC3 d 2 γ u M h * h := by positivity
    have hsum : 0 < γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
        γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 4 : ℝ) * γ * u * M * constC3 d 2 γ u M h * h := by linarith
    positivity
  rw [constC8YRep_def]
  linarith

theorem constC7_lt_constC8YRep_at_witness :
    constC7 1 3 1 1 0 1 < constC7Rep 1 3 1 1 0 1 ∧
      constC7Rep 1 3 1 1 0 1 < constC8YRep 1 3 1 1 0 1 := by
  have hσ : 1 < sigmaVal 3 1 := by
    rw [sigmaVal_def, show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨constC7_lt_constC7Rep_of_M2_zero 1 one_pos (by norm_num) one_pos hσ,
    constC7Rep_lt_constC8YRep 1 one_pos (by norm_num) (by norm_num) zero_le_one le_rfl zero_le_one⟩

/-- **Note 10a (`thm:fx_third_estimate`, `.tex` lines 2136–2137)**: whenever `1 ≤ sigmaVal γ u`,
`M₂ > 0`, `u > 0`, `M ≥ 0`, and `h ≥ 0`, `constC9 < constC9Rep` (since `14 / 25 < 2 / 3`,
`1 / 6 < 2 / 9`, and `constCWVPaper ≤ constCWVRep`). -/
theorem constC9_lt_constC9Rep (d : ℕ) {γ u M M₂ h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM : 0 ≤ M) (hM₂ : 0 < M₂) (hσ : 1 ≤ sigmaVal γ u) (hh : 0 ≤ h) :
    constC9 d γ u M M₂ h < constC9Rep d γ u M M₂ h := by
  rw [constC9_def, constC9Rep_def]
  have hcb_nn := constCB_nonneg d 4
  have hc4_le : constC4Paper d 4 γ u M h ≤ constC4Rep d 4 γ u M h := by
    rw [constC4Paper_def, constC4Rep_def]
    nlinarith [mul_le_mul_of_nonneg_right hσ hcb_nn]
  have hcwv_le : constCWVPaper d 4 γ u M h ≤ constCWVRep d 4 γ u M h := by
    rw [constCWVPaper_def, constCWVRep_def]; linarith
  have hcwv_p_nn : 0 ≤ constCWVPaper d 4 γ u M h := by
    rw [constCWVPaper_def]
    exact add_nonneg (constCV_nonneg d 4 hγ.le hu.le hM hh)
      (constC4Paper_nonneg d 4 hγ.le hu.le hM hh)
  have hck_pos : 0 < constCK d 4 := by
    rw [constCK_def]; have := one_le_constC_four d; positivity
  have hcv_pos : 0 < constCV d 4 γ u M h := by
    rw [constCV_def]
    have h42 : (4 : ℕ) ≠ 2 := by decide
    simp only [h42, ↓reduceIte]
    have := one_le_constC_four d
    have : 0 ≤ constCAbsV d 4 u := constCAbsV_nonneg d 4
    positivity
  have h1 : constCWVPaper d 4 γ u M h ^ 2 ≤ constCWVRep d 4 γ u M h ^ 2 :=
    pow_le_pow_left₀ hcwv_p_nn hcwv_le 2
  have h2 : (14 / 25) * constCWVPaper d 4 γ u M h * constCK d 4 ≤
      (2 / 3) * constCWVRep d 4 γ u M h * (sigmaVal γ u * constCK d 4) := by
    have hck_le : constCK d 4 ≤ sigmaVal γ u * constCK d 4 := by
      nlinarith
    have hprod : constCWVPaper d 4 γ u M h * constCK d 4 ≤
        constCWVRep d 4 γ u M h * (sigmaVal γ u * constCK d 4) :=
      mul_le_mul hcwv_le hck_le hck_pos.le (hcwv_p_nn.trans hcwv_le)
    nlinarith [mul_nonneg hcwv_p_nn hck_pos.le]
  have h3 : constCK d 4 ^ 2 ≤ (sigmaVal γ u * constCK d 4) ^ 2 :=
    pow_le_pow_left₀ hck_pos.le (by nlinarith) 2
  have h4 : (1 / 6) * constCV d 4 γ u M h ^ 2 < (2 / 9) * constCV d 4 γ u M h ^ 2 := by
    have := sq_pos_of_pos hcv_pos
    linarith
  have hinner : (2 / 9) * constCWVPaper d 4 γ u M h ^ 2 +
        (14 / 25) * constCWVPaper d 4 γ u M h * constCK d 4 +
        (1 / 2) * constCK d 4 ^ 2 + (1 / 6) * constCV d 4 γ u M h ^ 2 <
      (2 / 9) * constCWVRep d 4 γ u M h ^ 2 +
        (2 / 3) * constCWVRep d 4 γ u M h * (sigmaVal γ u * constCK d 4) +
        (1 / 2) * (sigmaVal γ u * constCK d 4) ^ 2 +
        (2 / 9) * constCV d 4 γ u M h ^ 2 := by
    linarith
  nlinarith [mul_lt_mul_of_pos_left hinner hM₂]

/-- **Note 10b (`thm:const_step_high_estimate`, `.tex` line 2237 vs line 2277)**: at `M₃ = 0`
(e.g. `quadPotential 1`), `constC8Third = 0`, whereas `constC8YRep > 0`; for `1 ≤ constC8YRep`,
the literal `constC11Paper` (which uses `constC8Third` in term 2 and omits `(C_8^{rep})^2` in
term 3) is strictly smaller than `constC11FullRep`. -/
theorem constC11Paper_lt_constC11FullRep :
    let α := alphaValRep 3 1 1 1 0
    0 < α ∧
      constC11Paper 1 3 1 1 1 0 0 1 α < constC11FullRep 1 3 1 1 1 1 0 0 1 := by
  let α := alphaValRep 3 1 1 1 0
  have hα : 0 < α := by dsimp [α]; rw [alphaValRep_def]; norm_num
  refine ⟨hα, ?_⟩
  have hc8_zero : constC8Third 1 3 1 1 0 1 = 0 := by
    rw [constC8Third_def, constC8_1_def, constC8_2_def]; ring
  have hc9_le : constC9 1 3 1 1 1 1 < constC9Rep 1 3 1 1 1 1 :=
    constC9_lt_constC9Rep 1 (by norm_num) zero_lt_one zero_le_one zero_lt_one
      (by rw [sigmaVal_def]; rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
      zero_le_one
  have h3nn : (0 : ℝ) ≤ 3 := by norm_num
  have hc9_nn : 0 ≤ constC9 1 3 1 1 1 1 := by
    rw [constC9_def]
    have : 0 ≤ constCWVPaper 1 4 3 1 1 1 := by
      rw [constCWVPaper_def]
      exact add_nonneg (constCV_nonneg 1 4 h3nn zero_le_one zero_le_one zero_le_one)
        (constC4Paper_nonneg 1 4 h3nn zero_le_one zero_le_one zero_le_one)
    have := constCV_nonneg 1 4 h3nn zero_le_one zero_le_one zero_le_one
    have := constCK_nonneg 1 4
    have := constC5_nonneg 1 2 h3nn zero_le_one zero_le_one zero_le_one
    have := constC5_nonneg 1 4 h3nn zero_le_one zero_le_one zero_le_one
    have := constCAbsV_nonneg 1 4 (u := 1)
    positivity
  have hc10_le : constC10 1 3 1 1 1 0 1 < constC10Rep 1 3 1 1 1 0 1 := by
    rw [constC10_def, constC10Rep_def, hc8_zero]
    have hd1 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
    rw [hd1]
    linarith
  have hc10_nn : 0 ≤ constC10 1 3 1 1 1 0 1 := by
    rw [constC10_def, hc8_zero]
    have hd1 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
    rw [hd1]
    have := constC3_nonneg 1 2 h3nn zero_le_one zero_le_one zero_le_one
    have := constC5_nonneg 1 2 h3nn zero_le_one zero_le_one zero_le_one
    positivity
  have hc1_lt : constC1 3 1 1 0 1 < constC1Rep 3 1 1 0 1 :=
    constC1_lt_constC1Rep h3nn zero_lt_one zero_lt_one (by norm_num) zero_le_one
  have hc1_nn : 0 ≤ constC1 3 1 1 0 1 :=
    constC1_nonneg h3nn zero_le_one zero_le_one (by norm_num) zero_le_one
  have hc8y_ge1 : 1 ≤ constC8YRep 1 3 1 1 1 1 := by
    rw [constC8YRep_def, constC7Rep_def]
    have hd1 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
    rw [hd1]
    have hc3_4 := constC3_nonneg 1 4 h3nn zero_le_one zero_le_one zero_le_one
    have := constC3_nonneg 1 2 h3nn zero_le_one zero_le_one zero_le_one
    have := constC2_nonneg 1 2 h3nn zero_le_one zero_le_one zero_le_one
    have hc4_4 := constC4Rep_nonneg 1 4 h3nn zero_le_one zero_le_one zero_le_one
    have := constC4Rep_nonneg 1 2 h3nn zero_le_one zero_le_one zero_le_one
    have habswv := constCAbsWVRep_nonneg 1 4 h3nn zero_le_one zero_le_one zero_le_one
    have hcx := constCX_nonneg 1 4 (u := 1)
    have hcwx := constCWX_nonneg 1 4 h3nn zero_le_one zero_le_one zero_le_one
    have hck4 := constCK_nonneg 1 4
    have : 2 ≤ sigmaVal 3 1 :=
      calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
        _ ≤ √(2 * 3 * 1) := Real.sqrt_le_sqrt (by norm_num)
        _ = sigmaVal 3 1 := (sigmaVal_def 3 1).symm
    have : 1 / 3 ≤ constCK 1 2 := by
      rw [constCK_def, constC_two, mul_one]
      have : (5 : ℝ) ≤ √30 :=
        calc (5 : ℝ) = √(5 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ √30 := Real.sqrt_le_sqrt (by norm_num)
      linarith
    have : 9 * 2 * (1 / 3) ≤ 9 * sigmaVal 3 1 * constCK 1 2 := by
      nlinarith
    have : (1 / 6 : ℝ) * 3 * (3 ^ 2 * sigmaVal 3 1 * constCK 1 2) ≥ 3 := by
      linarith
    nlinarith [mul_nonneg hc3_4 habswv, mul_nonneg hc4_4 hcx,
      mul_nonneg (mul_nonneg (sigmaVal_nonneg 3 1) hcwx) hck4]
  rw [constC11Paper_def, constC11FullRep_def, hc8_zero]
  have hd1 : (((1 : ℕ) : ℝ))⁻¹ = 1 := by norm_num
  rw [hd1]
  have ht1 : (2 / α) * constC10 1 3 1 1 1 0 1 ^ 2 <
      (2 / α) * constC10Rep 1 3 1 1 1 0 1 ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc10_le hc10_nn two_ne_zero) (by positivity)
  have ht2 : (0 : ℝ) ^ 2 * 1 ≤ constC8YRep 1 3 1 1 1 1 ^ 2 * 1 := by
    simpa using sq_nonneg (constC8YRep 1 3 1 1 1 1)
  have ht3 : (2 / α) * Real.exp (2 * α * 1) * constC1 3 1 1 0 1 ^ 2 * 1 * 1 ≤
      (2 / α) * Real.exp (2 * α * 1) * constC1Rep 3 1 1 0 1 ^ 2 *
        constC8YRep 1 3 1 1 1 1 ^ 2 * 1 * 1 := by
    have hc1_sq : constC1 3 1 1 0 1 ^ 2 ≤ constC1Rep 3 1 1 0 1 ^ 2 :=
      pow_le_pow_left₀ hc1_nn hc1_lt.le 2
    have hc8_sq : 1 ≤ constC8YRep 1 3 1 1 1 1 ^ 2 := by nlinarith
    have hpos_pre : 0 ≤ (2 / α) * Real.exp (2 * α * 1) := by positivity
    calc (2 / α) * Real.exp (2 * α * 1) * constC1 3 1 1 0 1 ^ 2 * 1 * 1
        = ((2 / α) * Real.exp (2 * α * 1)) * (constC1 3 1 1 0 1 ^ 2 * 1) := by ring
      _ ≤ ((2 / α) * Real.exp (2 * α * 1)) *
            (constC1Rep 3 1 1 0 1 ^ 2 * constC8YRep 1 3 1 1 1 1 ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hc1_sq hc8_sq zero_le_one (sq_nonneg _)) hpos_pre
      _ = (2 / α) * Real.exp (2 * α * 1) * constC1Rep 3 1 1 0 1 ^ 2 *
            constC8YRep 1 3 1 1 1 1 ^ 2 * 1 * 1 := by ring
  linarith

/-- **Note 11 (`Section 3.4`, `.tex` line 718)**: for every dimension `d ≥ 2`, `γ ≠ 0`, and `h ≠ 0`,
the phase-volume Jacobian determinant of `sofaStep` on `ℝ^{2d}` is `exp (-γ * d * h)`, which
differs from the `d = 1` scalar-block expression `exp (-γ * h)` printed at line 718 (while still
independent of `(x_n, v_n)`, so quasi-symplecticity holds in every dimension). -/
theorem errata_sofaStep_det_ne_literal_exp {d : ℕ} (hd : 2 ≤ d) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) {γ h : ℝ} (hγ : γ ≠ 0) (hh : h ≠ 0)
    (σ u : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) :
    LinearMap.det
      ((fderiv ℝ
        (euc2SumEquiv d ∘ sofaStep γ σ u h f W_n H_n K_n ∘ (euc2SumEquiv d).symm)
        (euc2SumEquiv d z)).toLinearMap) = Real.exp (-γ * (d : ℝ) * h) ∧
      Real.exp (-γ * (d : ℝ) * h) ≠ Real.exp (-γ * h) := by
  refine ⟨det_fderiv_sofaStep_eq_exp hf γ σ u h W_n H_n K_n z, fun hcontra ↦ ?_⟩
  have hexp := Real.exp_injective hcontra
  have hd_gt : (1 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hd
  have hprod : γ * h * ((d : ℝ) - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hγh | hd1
  · exact mul_ne_zero hγ hh hγh
  · linarith

end AppendixConstantsAndSOFANotes

end Papers.arxiv_2101_03446
