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

public import Papers.arxiv_2101_03446.IntegralExpansions
public import Papers.arxiv_2101_03446.TaylorExpansions
public import Papers.arxiv_2101_03446.ThirdOrderTaylor

import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Witness Potentials and Path / Taylor / Integral Expansion Notes (`arXiv:2101.03446v2`)

Constructs the canonical smooth strongly convex potentials `quadPotential` and `sinQuadPotential`
together with machine-checked witnesses and exact difference formulas for Notes 1–4 under
`Formalization Notes` in `Papers/arxiv-2101.03446/README.md` (piecewise-linear path integrals
in Section 3.2, high-order ULD and CDE Taylor expansions in Section 3.1, and the velocity
integral expansion signs in Appendix A).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section WitnessPotentials

/-- Standard isotropic quadratic potential `f(x) = (1 / 2) ‖x‖^2` on `Euc d`. -/
noncomputable def quadPotential (d : ℕ) (x : Euc d) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

lemma quadPotential_def (d : ℕ) (x : Euc d) :
    quadPotential d x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

private lemma quadPotential_eq_inner (d : ℕ) (x : Euc d) :
    quadPotential d x = (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by
  rw [quadPotential_def, real_inner_self_eq_norm_sq]

/-- Smoothness (`C^n` for all `n`) of `quadPotential d`. -/
theorem contDiff_quadPotential (d : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (quadPotential d) := by
  have heq : quadPotential d = fun x : Euc d ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ :=
    funext (quadPotential_eq_inner d)
  rw [heq]
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

/-- Fréchet derivative of `quadPotential d` at `x` is `innerSL ℝ x`. -/
theorem hasFDerivAt_quadPotential {d : ℕ} (x : Euc d) :
    HasFDerivAt (quadPotential d) (innerSL ℝ x) x := by
  have hq : HasFDerivAt (fun z : Euc d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ) using 1
  refine hq.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  ring

/-- The gradient of `quadPotential d` is the identity map `id`. -/
theorem gradient_quadPotential (d : ℕ) :
    gradient (quadPotential d) = id := by
  ext x i
  have hdual : (InnerProductSpace.toDual ℝ (Euc d) x : Euc d →L[ℝ] ℝ) = innerSL ℝ x := by
    ext v; simp
  have hg : HasGradientAt (quadPotential d) x x := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact hasFDerivAt_quadPotential x
  rw [hg.gradient, id_eq]

/-- `quadPotential d` satisfies `HasC1ULDBounds 1 1`. -/
theorem hasC1ULDBounds_quadPotential (d : ℕ) :
    HasC1ULDBounds 1 1 (quadPotential d) where
  hm := zero_lt_one
  hM := zero_le_one
  contDiff := contDiff_quadPotential d 1
  strongConvex := TauCeti.strongConvexOn_half_mul_norm_sq 1
  lipGrad := by
    rw [gradient_quadPotential]
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa using hasFDerivAt_quadPotential x
    · simp

/-- `quadPotential d` satisfies `HasULDBounds 1 1`. -/
theorem hasULDBounds_quadPotential (d : ℕ) :
    HasULDBounds 1 1 (quadPotential d) where
  hm := zero_lt_one
  hM := zero_le_one
  contDiff := contDiff_quadPotential d 2
  strongConvex := TauCeti.strongConvexOn_half_mul_norm_sq 1
  lipGrad := (hasC1ULDBounds_quadPotential d).lipGrad

/-- The Hessian operator of `quadPotential d` at every point is `id`. -/
theorem hessianOperator_quadPotential (d : ℕ) (x : Euc d) :
    hessianOperator (quadPotential d) x = ContinuousLinearMap.id ℝ (Euc d) := by
  have hd1 := (hasULDBounds_quadPotential d).hasFDerivAt_hessian x
  have hd2 : HasFDerivAt (gradient (quadPotential d)) (ContinuousLinearMap.id ℝ (Euc d)) x := by
    rw [gradient_quadPotential]
    exact hasFDerivAt_id x
  exact hd1.unique hd2

/-- `quadPotential d` satisfies `HasLipschitzHessian 0`. -/
theorem hasLipschitzHessian_quadPotential (d : ℕ) :
    HasLipschitzHessian 0 (quadPotential d) where
  hM₂ := le_rfl
  lipHess x y := by simp [hessianOperator_quadPotential]

/-- The third derivative operator of `quadPotential d` vanishes identically. -/
theorem thirdDerivMap_quadPotential (d : ℕ) (x : Euc d) :
    thirdDerivMap (quadPotential d) x = 0 := by
  have hd1 := hasFDerivAt_thirdDeriv_of_three (contDiff_quadPotential d 3) x
  have hh : hessianOperator (quadPotential d) =
      fun _ : Euc d ↦ ContinuousLinearMap.id ℝ (Euc d) :=
    funext (hessianOperator_quadPotential d)
  have hd2 : HasFDerivAt (hessianOperator (quadPotential d))
      (0 : Euc d →L[ℝ] Euc d →L[ℝ] Euc d) x := by
    rw [hh]
    exact hasFDerivAt_const (ContinuousLinearMap.id ℝ (Euc d)) x
  exact hd1.unique hd2

/-- `quadPotential d` satisfies `HasLipschitzThirdDeriv 0`. -/
theorem hasLipschitzThirdDeriv_quadPotential (d : ℕ) :
    HasLipschitzThirdDeriv 0 (quadPotential d) where
  hM₃ := le_rfl
  contDiff := contDiff_quadPotential d 3
  lipThird x y := by simp [thirdDerivMap_quadPotential]

/-- Standard unit basis vector `e₀ = (1) ∈ Euc 1`. -/
noncomputable def euc1Unit : Euc 1 :=
  EuclideanSpace.single 0 (1 : ℝ)

@[simp]
lemma euc1Unit_zero : euc1Unit 0 = 1 := by
  simp [euc1Unit]

lemma norm_euc1Unit : ‖euc1Unit‖ = 1 := by
  have hsq : ‖euc1Unit‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp
  nlinarith [norm_nonneg euc1Unit]

lemma euc1Unit_ne_zero : euc1Unit ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Euc 1 ↦ v 0) h
  simp at h0


end WitnessPotentials

section PiecewisePathNotes

/-- **Note 1 (`Section 3.2`, `.tex` line 605)**: for `s = 0 < a = 1 / 2 < t = 1`, `b = 0`, and
`c = euc1Unit`, the exact single integral of `twoPiecePath` is `(1 / 4) • euc1Unit` (matching
`((t - s) / 2) • b + ((t - a) / 2) • c` in `twoPiecePath_integral`), which differs from the printed
`((t - s) / 2) • (b + c) = (1 / 2) • euc1Unit`. -/
theorem errata_twoPiecePath_integral_ne_literal :
    ∫ r in (0 : ℝ)..1,
        (twoPiecePath 0 (1 / 2) 1 (0 : Euc 1) euc1Unit r -
          twoPiecePath 0 (1 / 2) 1 (0 : Euc 1) euc1Unit 0) =
      (1 / 4 : ℝ) • euc1Unit ∧
    ∫ r in (0 : ℝ)..1,
        (twoPiecePath 0 (1 / 2) 1 (0 : Euc 1) euc1Unit r -
          twoPiecePath 0 (1 / 2) 1 (0 : Euc 1) euc1Unit 0) ≠
      ((1 - 0) / 2 : ℝ) • ((0 : Euc 1) + euc1Unit) := by
  have hint := twoPiecePath_integral (s := 0) (a := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    (0 : Euc 1) euc1Unit
  have hval : ((1 - 0) / 2 : ℝ) • (0 : Euc 1) + ((1 - 1 / 2) / 2 : ℝ) • euc1Unit =
      (1 / 4 : ℝ) • euc1Unit := by
    ext i; fin_cases i; simp; norm_num
  rw [hval] at hint
  refine ⟨hint, ?_⟩
  rw [hint]
  intro hcontra
  have h0 := congrArg (fun v : Euc 1 ↦ v 0) hcontra
  simp at h0

/-- Literal three-piece path formula printed at `.tex` lines 653–656 (omitting `+ W s` on the
interior open interval `r ∈ (s, t)`). -/
noncomputable def literalThreePiecePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) : E :=
  if r = s then W s
  else if r = t then W t
  else (brownianH W s t + (6 : ℝ) • brownianK W s t) +
    ((r - s) / (t - s)) • ((W t - W s) - (12 : ℝ) • brownianK W s t)

/-- **Note 2 (`Section 3.2`, `.tex` lines 654–657)**: for the continuous path `W r = r • euc1Unit`
(`W 0 = 0`) on `[s, t] = [1, 2]`, omitting `+ W s` on `(s, t)` yields
`∫_{1}^{2} (X_r - X_1) dr = (-1 / 2) • euc1Unit ≠ (1 / 2) • euc1Unit = ∫_{1}^{2} (W_r - W_1) dr`,
whereas `shiftedPiecewisePath` (with `+ W s` restored) matches `∫_{1}^{2} (W_r - W_1) dr`. -/
theorem errata_literalThreePiecePath_integral_ne :
    let W : ℝ → Euc 1 := fun r ↦ r • euc1Unit
    W 0 = 0 ∧ Continuous W ∧
      ∫ r in (1 : ℝ)..2,
          (literalThreePiecePath W 1 2 r - literalThreePiecePath W 1 2 1) ≠
        ∫ r in (1 : ℝ)..2, (W r - W 1) ∧
      ∫ r in (1 : ℝ)..2,
          (shiftedPiecewisePath W 1 2 r - shiftedPiecewisePath W 1 2 1) =
        ∫ r in (1 : ℝ)..2, (W r - W 1) := by
  let W : ℝ → Euc 1 := fun r ↦ r • euc1Unit
  have hW0 : W 0 = 0 := by simp [W]
  have hWc : Continuous W := continuous_id.smul continuous_const
  have hbr : ∀ r : ℝ, (W r - W 1) - ((r - 1) / (2 - 1 : ℝ)) • (W 2 - W 1) = 0 := fun r ↦ by
    ext i; fin_cases i; simp [W]; ring
  have hH : brownianH W 1 2 = 0 := by
    rw [brownianH_def]; simp [hbr]
  have hK : brownianK W 1 2 = 0 := by
    rw [brownianK_def]; simp [hbr]
  have hae : ∀ᵐ r ∂volume, r ∈ uIoc (1 : ℝ) 2 →
      literalThreePiecePath W 1 2 r - literalThreePiecePath W 1 2 1 =
        (r - 2) • euc1Unit := by
    have h1 : ∀ᵐ r : ℝ ∂volume, r ≠ 1 := ae_iff.mpr (by simp)
    have h2 : ∀ᵐ r : ℝ ∂volume, r ≠ 2 := ae_iff.mpr (by simp)
    filter_upwards [h1, h2] with r hr1 hr2 _
    simp only [literalThreePiecePath, hr1, hr2, ↓reduceIte, hH, hK, smul_zero, add_zero, sub_zero]
    ext i; fin_cases i; simp [W]; ring
  have hlit : ∫ r in (1 : ℝ)..2,
      (literalThreePiecePath W 1 2 r - literalThreePiecePath W 1 2 1) =
        (-1 / 2 : ℝ) • euc1Unit := by
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_id' 1 2)
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    ext i; fin_cases i; simp; norm_num
  have htrue : ∫ r in (1 : ℝ)..2, (W r - W 1) = (1 / 2 : ℝ) • euc1Unit := by
    have hpt : (fun r : ℝ ↦ W r - W 1) = fun r ↦ (r - 1) • euc1Unit := by
      funext r; ext i; fin_cases i; simp [W]
    rw [hpt, intervalIntegral.integral_smul_const, integral_sub_const_one]
    ext i; fin_cases i; simp; norm_num
  refine ⟨hW0, hWc, ?_, shiftedPiecewisePath_integral one_lt_two hWc.continuousOn⟩
  rw [hlit, htrue]
  intro hcontra
  have h0 := congrArg (fun v : Euc 1 ↦ v 0) hcontra
  simp at h0
  norm_num at h0

end PiecewisePathNotes

section HighOrderTaylorNotes

/-- Literal velocity remainder `R^v` printed at `.tex` line 536 (`eq:complex_v_remainder`), writing
`v r₂` instead of `v r₂ - σ • (W r₂ - W s)` inside the fourth triple integral. -/
noncomputable def uldTaylorRemVLiteral {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (s t : ℝ) : Euc d :=
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let σ := sigmaVal γ u
  let xs := x s
  let vs := v s
  (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      γ • (u • hessianOperator f xs (v r₃ - vs - σ • (W r₃ - W s)) -
        γ ^ 2 • (v r₃ - vs - σ • (W r₃ - W s)))) +
    (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      u • (u • hessianOperator f xs (gradient f (x r₃) - gradient f xs) -
        γ ^ 2 • (gradient f (x r₃) - gradient f xs))) +
    (u * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (hessianOperator f (x r₃) (v r₃) - hessianOperator f xs vs)) -
    u • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (thirdDerivMap f (x r₃) (v r₃) (v r₂) - thirdDerivMap f xs vs vs)) -
    (σ * u) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (thirdDerivMap f (x r₃) (v r₃) (W r₂ - W s) -
        thirdDerivMap f xs vs (W r₂ - W s)))

/-- **Note 3a (`Section 3.1`, `.tex` line 536)**: `uldTaylorRemVLiteral` minus the repaired
`uldTaylorRemV` equals the double-counted triple integral
`-(σ * u) • ∫_{s}^{t} ∫_{s}^{r_1} ∫_{s}^{r_2} ∇³f(x_{r_3})(v_{r_3}, W_{s,r_2})`. -/
theorem uldTaylorRemVLiteral_sub_uldTaylorRemV {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : ContDiff ℝ 3 f) (γ u : ℝ)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (s t : ℝ) :
    uldTaylorRemVLiteral γ u f W z₀ s t - uldTaylorRemV γ u f W z₀ s t =
      -(sigmaVal γ u * u) • ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
        thirdDerivMap f (uldX γ u f W z₀ r₃) (uldV γ u f W z₀ r₃) (W r₂ - W s) := by
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let σ := sigmaVal γ u
  let T : ℝ → Euc d →L[ℝ] Euc d := fun r₃ ↦ thirdDerivMap f (x r₃) (v r₃)
  have hx_c : Continuous x := continuous_uldX hf.toHasC1ULDBounds γ u hW z₀
  have hv_c : Continuous v := continuous_uldV hf.toHasC1ULDBounds γ u hW z₀
  have hT_c : Continuous T := ((continuous_thirdDerivMap_of_three hf3).comp hx_c).clm_apply hv_c
  have hdw_c : Continuous fun r₂ ↦ W r₂ - W s := hW.sub continuous_const
  have hcancel : uldTaylorRemVLiteral γ u f W z₀ s t - uldTaylorRemV γ u f W z₀ s t =
      u • ((∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s))) -
        (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
          (T r₃ (v r₂) - T s (v s)))) := by
    change ((_ + _ + _ - u • _ - _) - (_ + _ + _ - u • _ - _)) = _
    module
  rw [hcancel]
  have hinner : ∀ r₁ : ℝ,
      (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s))) -
        (∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (T r₃ (v r₂) - T s (v s))) =
      -σ • ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, T r₃ (W r₂ - W s) := fun r₁ ↦ by
    have hc1 : Continuous fun r₂ ↦ ∫ r₃ in s..r₂, (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s)) := by
      have hsub1 : ∀ r₂, ∫ r₃ in s..r₂, (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s)) =
          (∫ r₃ in s..r₂, T r₃) (v r₂ - σ • (W r₂ - W s)) - (r₂ - s) • T s (v s) := fun r₂ ↦ by
        rw [intervalIntegral.integral_sub
          ((hT_c.clm_apply continuous_const).intervalIntegrable s r₂) intervalIntegrable_const,
          intervalIntegral.integral_const]
        congr 1
        exact (ContinuousLinearMap.apply ℝ (Euc d) (v r₂ - σ • (W r₂ - W s))
          ).intervalIntegral_comp_comm (hT_c.intervalIntegrable s r₂)
      simp_rw [hsub1]
      exact ((continuous_iterated_one hT_c s).clm_apply (hv_c.sub (hdw_c.const_smul σ))).sub
        ((continuous_id.sub continuous_const).smul continuous_const)
    have hc2 : Continuous fun r₂ ↦ ∫ r₃ in s..r₂, (T r₃ (v r₂) - T s (v s)) := by
      have hsub2 : ∀ r₂, ∫ r₃ in s..r₂, (T r₃ (v r₂) - T s (v s)) =
          (∫ r₃ in s..r₂, T r₃) (v r₂) - (r₂ - s) • T s (v s) := fun r₂ ↦ by
        rw [intervalIntegral.integral_sub
          ((hT_c.clm_apply continuous_const).intervalIntegrable s r₂) intervalIntegrable_const,
          intervalIntegral.integral_const]
        congr 1
        exact (ContinuousLinearMap.apply ℝ (Euc d) (v r₂)).intervalIntegral_comp_comm
          (hT_c.intervalIntegrable s r₂)
      simp_rw [hsub2]
      exact ((continuous_iterated_one hT_c s).clm_apply hv_c).sub
        ((continuous_id.sub continuous_const).smul continuous_const)
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable s r₁) (hc2.intervalIntegrable s r₁)]
    have hcongr : ∀ r₂ : ℝ,
        (∫ r₃ in s..r₂, (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s))) -
          (∫ r₃ in s..r₂, (T r₃ (v r₂) - T s (v s))) =
        -σ • ∫ r₃ in s..r₂, T r₃ (W r₂ - W s) := fun r₂ ↦ by
      have hi1 : IntervalIntegrable
          (fun r₃ ↦ T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s)) volume s r₂ :=
        ((hT_c.clm_apply continuous_const).sub continuous_const).intervalIntegrable s r₂
      have hi2 : IntervalIntegrable
          (fun r₃ ↦ T r₃ (v r₂) - T s (v s)) volume s r₂ :=
        ((hT_c.clm_apply continuous_const).sub continuous_const).intervalIntegrable s r₂
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hpt : (fun r₃ ↦ (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s)) -
            (T r₃ (v r₂) - T s (v s))) =
          fun r₃ ↦ (-σ) • T r₃ (W r₂ - W s) := by
        funext r₃; simp only [map_sub, map_smul, neg_smul]; abel
      rw [hpt, intervalIntegral.integral_smul]
    simp_rw [hcongr, intervalIntegral.integral_smul]
  have h1_c : Continuous fun r₁ ↦
      ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s)) := by
    have hsub1 : ∀ r₂, ∫ r₃ in s..r₂, (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s)) =
        (∫ r₃ in s..r₂, T r₃) (v r₂ - σ • (W r₂ - W s)) - (r₂ - s) • T s (v s) := fun r₂ ↦ by
      rw [intervalIntegral.integral_sub
        ((hT_c.clm_apply continuous_const).intervalIntegrable s r₂) intervalIntegrable_const,
        intervalIntegral.integral_const]
      congr 1
      exact (ContinuousLinearMap.apply ℝ (Euc d) (v r₂ - σ • (W r₂ - W s))
        ).intervalIntegral_comp_comm (hT_c.intervalIntegrable s r₂)
    have hg1 : Continuous fun r₂ ↦ ∫ r₃ in s..r₂, (T r₃ (v r₂ - σ • (W r₂ - W s)) - T s (v s)) := by
      simp_rw [hsub1]
      exact ((continuous_iterated_one hT_c s).clm_apply (hv_c.sub (hdw_c.const_smul σ))).sub
        ((continuous_id.sub continuous_const).smul continuous_const)
    exact continuous_iterated_one hg1 s
  have h2_c : Continuous fun r₁ ↦
      ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, (T r₃ (v r₂) - T s (v s)) := by
    have hsub2 : ∀ r₂, ∫ r₃ in s..r₂, (T r₃ (v r₂) - T s (v s)) =
        (∫ r₃ in s..r₂, T r₃) (v r₂) - (r₂ - s) • T s (v s) := fun r₂ ↦ by
      rw [intervalIntegral.integral_sub
        ((hT_c.clm_apply continuous_const).intervalIntegrable s r₂) intervalIntegrable_const,
        intervalIntegral.integral_const]
      congr 1
      exact (ContinuousLinearMap.apply ℝ (Euc d) (v r₂)).intervalIntegral_comp_comm
        (hT_c.intervalIntegrable s r₂)
    have hg2 : Continuous fun r₂ ↦ ∫ r₃ in s..r₂, (T r₃ (v r₂) - T s (v s)) := by
      simp_rw [hsub2]
      exact ((continuous_iterated_one hT_c s).clm_apply hv_c).sub
        ((continuous_id.sub continuous_const).smul continuous_const)
    exact continuous_iterated_one hg2 s
  rw [← intervalIntegral.integral_sub (h1_c.intervalIntegrable s t) (h2_c.intervalIntegrable s t)]
  simp_rw [hinner, intervalIntegral.integral_smul]
  rw [smul_smul]
  congr 1
  dsimp [σ]
  ring

private lemma innerSL_euc1Unit_apply (z : Euc 1) :
    (innerSL ℝ euc1Unit) z = z 0 := by
  rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]; simp

/-- Non-quadratic smooth strongly convex potential
`sinQuadPotential x = (1 / 2) ‖x‖^2 + (1 / 4) sin(x_0)` on `Euc 1`, having nonzero third
derivative at `0`. -/
noncomputable def sinQuadPotential (x : Euc 1) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 4 : ℝ) * Real.sin (x 0)

/-- `sinQuadPotential` is smooth (`C^n` for all `n`). -/
theorem contDiff_sinQuadPotential (n : WithTop ℕ∞) :
    ContDiff ℝ n sinQuadPotential := by
  have heq : sinQuadPotential =
      fun x : Euc 1 ↦ quadPotential 1 x + (1 / 4 : ℝ) * Real.sin ((innerSL ℝ euc1Unit) x) := by
    funext x
    rw [sinQuadPotential, quadPotential_def, innerSL_euc1Unit_apply]
  rw [heq]
  exact (contDiff_quadPotential 1 n).add
    (contDiff_const.mul (Real.contDiff_sin.comp (innerSL ℝ euc1Unit).contDiff))

private lemma hasFDerivAt_sinQuadPotential (x : Euc 1) :
    HasFDerivAt sinQuadPotential
      (innerSL ℝ (x + ((1 / 4 : ℝ) * Real.cos (x 0)) • euc1Unit)) x := by
  let p0 : Euc 1 →L[ℝ] ℝ := innerSL ℝ euc1Unit
  have hd_sin : HasFDerivAt (fun z : Euc 1 ↦ (1 / 4 : ℝ) * Real.sin (z 0))
      (((1 / 4 : ℝ) * Real.cos (x 0)) • p0) x := by
    have h1 := ((Real.hasDerivAt_sin (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt).const_mul
      (1 / 4 : ℝ)
    refine (h1.congr_of_eventuallyEq
      (.of_forall fun z ↦ by
        dsimp only [Function.comp_apply, p0]
        rw [innerSL_euc1Unit_apply])).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, p0, innerSL_euc1Unit_apply]
    ring
  refine ((hasFDerivAt_quadPotential x).add hd_sin).congr_fderiv ?_
  ext v
  simp only [add_apply, innerSL_apply_apply, smul_apply, p0, inner_add_left,
    real_inner_smul_left, smul_eq_mul]

private lemma gradient_sinQuadPotential (x : Euc 1) :
    gradient sinQuadPotential x = x + ((1 / 4 : ℝ) * Real.cos (x 0)) • euc1Unit := by
  have hdual : (InnerProductSpace.toDual ℝ (Euc 1)
        (x + ((1 / 4 : ℝ) * Real.cos (x 0)) • euc1Unit) : Euc 1 →L[ℝ] ℝ) =
      innerSL ℝ (x + ((1 / 4 : ℝ) * Real.cos (x 0)) • euc1Unit) := by
    ext v; simp
  have hg : HasGradientAt sinQuadPotential
      (x + ((1 / 4 : ℝ) * Real.cos (x 0)) • euc1Unit) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact hasFDerivAt_sinQuadPotential x
  exact hg.gradient

/-- `sinQuadPotential` satisfies `HasULDBounds (3 / 4) (5 / 4)`. -/
theorem hasULDBounds_sinQuadPotential :
    HasULDBounds (3 / 4) (5 / 4) sinQuadPotential where
  hm := by norm_num
  hM := by norm_num
  contDiff := contDiff_sinQuadPotential 2
  strongConvex := by
    rw [strongConvexOn_iff_convex]
    let g : ℝ → ℝ := fun r ↦ (1 / 8 : ℝ) * r ^ 2 + (1 / 4 : ℝ) * Real.sin r
    let g' : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * r + (1 / 4 : ℝ) * Real.cos r
    let g'' : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) - (1 / 4 : ℝ) * Real.sin r
    have hsupp : ∀ u v : ℝ, g u + g' u * (v - u) ≤ g v := fun u v ↦ by
      let F : ℝ → ℝ := fun s ↦ g s + g' s * (v - s)
      have hFd : ∀ s ∈ uIcc u v, HasDerivAt F ((v - s) * g'' s) s := fun s _ ↦ by
        have dg : HasDerivAt g (g' s) s := by
          have d1 := ((hasDerivAt_id s).fun_pow 2).const_mul (1 / 8 : ℝ)
          have d2 := (Real.hasDerivAt_sin s).const_mul (1 / 4 : ℝ)
          refine (d1.add d2).congr_deriv ?_
          dsimp [g']; ring
        have dg' : HasDerivAt g' (g'' s) s := by
          have d1 := (hasDerivAt_id s).const_mul (1 / 4 : ℝ)
          have d2 := (Real.hasDerivAt_cos s).const_mul (1 / 4 : ℝ)
          refine (d1.add d2).congr_deriv ?_
          dsimp [g'']; ring
        refine (dg.add (dg'.mul ((hasDerivAt_const s v).sub (hasDerivAt_id s)))).congr_deriv ?_
        dsimp; ring
      have hFi : IntervalIntegrable (fun s ↦ (v - s) * g'' s) volume u v :=
        ((continuous_const.sub continuous_id).mul
          (continuous_const.sub (Real.continuous_sin.const_mul _))).intervalIntegrable u v
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hFi
      have hFv : F v = g v := by simp [F]
      have hFu : F u = g u + g' u * (v - u) := rfl
      have hg''_nn : ∀ s : ℝ, 0 ≤ g'' s := fun s ↦ by
        dsimp [g'']; linarith [Real.sin_le_one s]
      rcases le_total u v with huv | hvu
      · have hint_nn : 0 ≤ ∫ s in u..v, (v - s) * g'' s :=
          intervalIntegral.integral_nonneg huv fun s hs ↦
            mul_nonneg (sub_nonneg.mpr hs.2) (hg''_nn s)
        linarith
      · rw [intervalIntegral.integral_symm v u] at hftc
        have hint_nn : 0 ≤ ∫ s in v..u, (s - v) * g'' s :=
          intervalIntegral.integral_nonneg hvu fun s hs ↦
            mul_nonneg (sub_nonneg.mpr hs.1) (hg''_nn s)
        have hneg : ∫ s in v..u, (v - s) * g'' s = -∫ s in v..u, (s - v) * g'' s := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
        linarith
    have hg_conv : ConvexOn ℝ univ g := by
      refine ⟨convex_univ, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      let z := a * r₁ + b * r₂
      change g z ≤ a * g r₁ + b * g r₂
      have h1 := mul_le_mul_of_nonneg_left (hsupp z r₁) ha
      have h2 := mul_le_mul_of_nonneg_left (hsupp z r₂) hb
      have hcomb : a * (g z + g' z * (r₁ - z)) + b * (g z + g' z * (r₂ - z)) = g z := by
        have hz_eq : a * (r₁ - z) + b * (r₂ - z) = 0 := by
          dsimp [z]
          calc a * (r₁ - (a * r₁ + b * r₂)) + b * (r₂ - (a * r₁ + b * r₂))
              = (1 - (a + b)) * (a * r₁ + b * r₂) := by ring
            _ = 0 := by rw [hab]; ring
        calc a * (g z + g' z * (r₁ - z)) + b * (g z + g' z * (r₂ - z))
            = (a + b) * g z + g' z * (a * (r₁ - z) + b * (r₂ - z)) := by ring
          _ = 1 * g z + g' z * 0 := by rw [hab, hz_eq]
          _ = g z := by ring
      linarith
    have heq : (fun x : Euc 1 ↦ sinQuadPotential x - (3 / 4 : ℝ) / 2 * ‖x‖ ^ 2) =
        g ∘ (innerSL ℝ euc1Unit).toLinearMap := by
      funext x
      have hnx : ‖x‖ ^ 2 = (x 0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp
      change sinQuadPotential x - (3 / 4 : ℝ) / 2 * ‖x‖ ^ 2 = g ((innerSL ℝ euc1Unit) x)
      rw [innerSL_euc1Unit_apply, sinQuadPotential, hnx]
      dsimp [g]; ring
    rw [heq]
    simpa using hg_conv.comp_linearMap (innerSL ℝ euc1Unit).toLinearMap
  lipGrad := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [gradient_sinQuadPotential x]
      exact hasFDerivAt_sinQuadPotential x
    · rw [gradient_sinQuadPotential x, gradient_sinQuadPotential y]
      have hnx : ∀ w : Euc 1, ‖w‖ = |w 0| := fun w ↦ by
        have hsq : ‖w‖ ^ 2 = |w 0| ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, sq_abs]; simp
        exact (sq_eq_sq₀ (norm_nonneg w) (abs_nonneg _)).mp hsq
      rw [hnx, hnx]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, euc1Unit_zero, smul_eq_mul,
        mul_one]
      have hcos := Real.abs_cos_sub_cos_le (x 0) (y 0)
      calc |(x 0 + 1 / 4 * Real.cos (x 0)) - (y 0 + 1 / 4 * Real.cos (y 0))|
          = |(x 0 - y 0) + (1 / 4) * (Real.cos (x 0) - Real.cos (y 0))| := by ring_nf
        _ ≤ |x 0 - y 0| + |(1 / 4 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))| := abs_add_le _ _
        _ = |x 0 - y 0| + (1 / 4) * |Real.cos (x 0) - Real.cos (y 0)| := by
            congr 1; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        _ ≤ |x 0 - y 0| + (1 / 4) * |x 0 - y 0| := by linarith
        _ = (5 / 4) * |x 0 - y 0| := by ring

/-- **Note 3a counterexample (`thm:ULD_Taylor`, `.tex` line 536)**: under all standing and local
hypotheses (`d = 1`, `γ = 1 > 0`, `u = 1 > 0`, `HasULDBounds (3 / 4) (5 / 4) sinQuadPotential`,
`ContDiff ℝ 3 sinQuadPotential`, continuous path `W r = r • euc1Unit` with `W 0 = 0`, and
`z₀ = vec2 0 euc1Unit`), there exists `h > 0` for which `uldV` does NOT equal
`uldTaylorMainV + uldTaylorRemVLiteral`. -/
theorem errata_uld_taylor_literal_remV_false :
    let W : ℝ → Euc 1 := fun r ↦ r • euc1Unit
    let z₀ : Euc2 1 := vec2 0 euc1Unit
    HasULDBounds (3 / 4) (5 / 4) sinQuadPotential ∧
      ContDiff ℝ 3 sinQuadPotential ∧ W 0 = 0 ∧ Continuous W ∧
      ∃ h > 0,
        uldV 1 1 sinQuadPotential W z₀ h ≠
          uldTaylorMainV 1 1 sinQuadPotential W z₀ 0 h +
            uldTaylorRemVLiteral 1 1 sinQuadPotential W z₀ 0 h := by
  let W : ℝ → Euc 1 := fun r ↦ r • euc1Unit
  let z₀ : Euc2 1 := vec2 0 euc1Unit
  have hf := hasULDBounds_sinQuadPotential
  have hf3 := contDiff_sinQuadPotential 3
  have hWc : Continuous W := continuous_id.smul continuous_const
  refine ⟨hf, hf3, by simp, hWc, ?_⟩
  let p0 : Euc 1 →L[ℝ] ℝ := innerSL ℝ euc1Unit
  let j0 : ℝ →L[ℝ] Euc 1 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) euc1Unit
  have hhess : ∀ x : Euc 1, hessianOperator sinQuadPotential x =
      ContinuousLinearMap.id ℝ (Euc 1) - ((1 / 4 : ℝ) * Real.sin (x 0)) • (j0.comp p0) :=
    fun x ↦ by
      have hd1 := hf.hasFDerivAt_hessian x
      have hd_cos : HasFDerivAt (fun z : Euc 1 ↦ ((1 / 4 : ℝ) * Real.cos (p0 z)) • euc1Unit)
          (-(((1 / 4 : ℝ) * Real.sin (x 0)) • (j0.comp p0))) x := by
        have hc := ((Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt).const_mul
          (1 / 4 : ℝ)
        have hj := j0.hasFDerivAt.comp x hc
        refine (hj.congr_of_eventuallyEq
          (.of_forall fun z ↦ by simp [j0])).congr_fderiv ?_
        ext v i
        simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          PiLp.neg_apply, PiLp.smul_apply, j0, p0, innerSL_euc1Unit_apply, smul_eq_mul]
        ring
      have hd2 : HasFDerivAt (gradient sinQuadPotential)
          (ContinuousLinearMap.id ℝ (Euc 1) -
            ((1 / 4 : ℝ) * Real.sin (x 0)) • (j0.comp p0)) x := by
        have hid : HasFDerivAt (fun z : Euc 1 ↦ z) (ContinuousLinearMap.id ℝ (Euc 1)) x :=
          hasFDerivAt_id x
        exact ((hid.add hd_cos).congr_of_eventuallyEq
          (.of_forall fun z ↦ by
            change gradient sinQuadPotential z =
              z + ((1 / 4 : ℝ) * Real.cos ((innerSL ℝ euc1Unit) z)) • euc1Unit
            rw [innerSL_euc1Unit_apply, gradient_sinQuadPotential])
          ).congr_fderiv (sub_eq_add_neg _ _).symm
      exact hd1.unique hd2
  have hthird0 : thirdDerivMap sinQuadPotential 0 euc1Unit euc1Unit 0 = -(1 / 4 : ℝ) := by
    have hd1 := hasFDerivAt_thirdDeriv_of_three hf3 0
    have hd_sin : HasFDerivAt
        (fun x : Euc 1 ↦ ContinuousLinearMap.id ℝ (Euc 1) -
          ((1 / 4 : ℝ) * Real.sin (p0 x)) • (j0.comp p0))
        (-((1 / 4 : ℝ) • ((ContinuousLinearMap.smulRight p0 (j0.comp p0))))) 0 := by
      have hs := ((Real.hasDerivAt_sin (p0 0)).comp_hasFDerivAt 0 p0.hasFDerivAt).const_mul
        (1 / 4 : ℝ)
      have h2 := hs.smul_const (j0.comp p0)
      have h3 := (hasFDerivAt_const (ContinuousLinearMap.id ℝ (Euc 1)) 0).sub h2
      refine h3.congr_fderiv ?_
      ext v w i
      simp [j0, p0, innerSL_euc1Unit_apply]
      ring
    have hd2 : HasFDerivAt (hessianOperator sinQuadPotential)
        (-((1 / 4 : ℝ) • (ContinuousLinearMap.smulRight p0 (j0.comp p0)))) 0 := by
      have hheq : hessianOperator sinQuadPotential =
          fun x : Euc 1 ↦ ContinuousLinearMap.id ℝ (Euc 1) -
            ((1 / 4 : ℝ) * Real.sin (p0 x)) • (j0.comp p0) := by
        funext x
        rw [hhess x]
        dsimp only [p0]
        rw [innerSL_euc1Unit_apply]
      rw [hheq]; exact hd_sin
    have heq := hd1.unique hd2
    rw [heq]
    dsimp only [p0, j0]
    simp [innerSL_euc1Unit_apply]
  let φ : ℝ → ℝ := fun r ↦
    thirdDerivMap sinQuadPotential (uldX 1 1 sinQuadPotential W z₀ r)
      (uldV 1 1 sinQuadPotential W z₀ r) euc1Unit 0
  have hφ_cont : Continuous φ := by
    have hx_c := continuous_uldX hf.toHasC1ULDBounds 1 1 hWc z₀
    have hv_c := continuous_uldV hf.toHasC1ULDBounds 1 1 hWc z₀
    have hT : Continuous fun r : ℝ ↦
        thirdDerivMap sinQuadPotential (uldX 1 1 sinQuadPotential W z₀ r)
          (uldV 1 1 sinQuadPotential W z₀ r) euc1Unit :=
      (((continuous_thirdDerivMap_of_three hf3).comp hx_c).clm_apply hv_c).clm_apply
        (continuous_const : Continuous fun _ : ℝ ↦ euc1Unit)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp hT
  have hφ0 : φ 0 = -(1 / 4 : ℝ) := by
    simpa [φ, z₀] using hthird0
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), φ r < -(1 / 8 : ℝ) :=
    hφ_cont.continuousAt.eventually_lt continuousAt_const (by rw [hφ0]; norm_num)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let h := ε / 2
  have hh_pos : 0 < h := half_pos hε_pos
  refine ⟨h, hh_pos, fun hcontra ↦ ?_⟩
  have hφ_le : ∀ r ∈ Icc 0 h, φ r ≤ -(1 / 8 : ℝ) := fun r hr ↦ by
    have hd : dist r 0 < ε := by
      dsimp [h] at hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2]
    exact (hε hd).le
  have htaylor := (uld_taylor_expansion hf hf3 1 1 hWc z₀ 0 h).2
  have hdiff := uldTaylorRemVLiteral_sub_uldTaylorRemV hf hf3 1 1 hWc z₀ 0 h
  have hzero_vec : (uldTaylorMainV 1 1 sinQuadPotential W z₀ 0 h +
        uldTaylorRemVLiteral 1 1 sinQuadPotential W z₀ 0 h) -
      uldV 1 1 sinQuadPotential W z₀ h = 0 := sub_eq_zero.mpr hcontra.symm
  have hzero_rem : uldTaylorRemVLiteral 1 1 sinQuadPotential W z₀ 0 h -
      uldTaylorRemV 1 1 sinQuadPotential W z₀ 0 h = 0 := by
    rw [htaylor] at hzero_vec
    calc uldTaylorRemVLiteral 1 1 sinQuadPotential W z₀ 0 h -
            uldTaylorRemV 1 1 sinQuadPotential W z₀ 0 h
        = (uldTaylorMainV 1 1 sinQuadPotential W z₀ 0 h +
            uldTaylorRemVLiteral 1 1 sinQuadPotential W z₀ 0 h) -
          (uldTaylorMainV 1 1 sinQuadPotential W z₀ 0 h +
            uldTaylorRemV 1 1 sinQuadPotential W z₀ 0 h) := by abel
      _ = 0 := hzero_vec
  rw [hdiff, mul_one] at hzero_rem
  have hcoord := congrArg (fun v : Euc 1 ↦ v 0) hzero_rem
  have hσ_pos : 0 < sigmaVal 1 1 := by
    rw [sigmaVal_def]; exact Real.sqrt_pos.mpr (by positivity)
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, neg_eq_zero,
    mul_eq_zero] at hcoord
  have hint0 : (∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂,
      thirdDerivMap sinQuadPotential (uldX 1 1 sinQuadPotential W z₀ r₃)
        (uldV 1 1 sinQuadPotential W z₀ r₃) (W r₂ - W 0)) 0 = 0 :=
    hcoord.resolve_left hσ_pos.ne'
  have hproj_comm : (∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂,
        thirdDerivMap sinQuadPotential (uldX 1 1 sinQuadPotential W z₀ r₃)
          (uldV 1 1 sinQuadPotential W z₀ r₃) (W r₂ - W 0)) 0 =
      ∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, r₂ * φ r₃ := by
    have hx_c := continuous_uldX hf.toHasC1ULDBounds 1 1 hWc z₀
    have hv_c := continuous_uldV hf.toHasC1ULDBounds 1 1 hWc z₀
    have hT_c : Continuous fun r₃ ↦ thirdDerivMap sinQuadPotential
        (uldX 1 1 sinQuadPotential W z₀ r₃) (uldV 1 1 sinQuadPotential W z₀ r₃) euc1Unit :=
      (((continuous_thirdDerivMap_of_three hf3).comp hx_c).clm_apply hv_c).clm_apply
        continuous_const
    have hrew : ∀ r₂ r₃ : ℝ,
        thirdDerivMap sinQuadPotential (uldX 1 1 sinQuadPotential W z₀ r₃)
          (uldV 1 1 sinQuadPotential W z₀ r₃) (W r₂ - W 0) =
        r₂ • thirdDerivMap sinQuadPotential (uldX 1 1 sinQuadPotential W z₀ r₃)
          (uldV 1 1 sinQuadPotential W z₀ r₃) euc1Unit := fun r₂ r₃ ↦ by
      simp [W, map_smul]
    simp_rw [hrew, intervalIntegral.integral_smul]
    have hg_c : Continuous fun r₂ ↦ r₂ • ∫ r₃ in (0 : ℝ)..r₂,
        thirdDerivMap sinQuadPotential (uldX 1 1 sinQuadPotential W z₀ r₃)
          (uldV 1 1 sinQuadPotential W z₀ r₃) euc1Unit :=
      continuous_id.smul (continuous_iterated_one hT_c 0)
    rw [← innerSL_euc1Unit_apply]
    change p0 (∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, _) = _
    rw [← p0.intervalIntegral_comp_comm ((continuous_iterated_one hg_c 0).intervalIntegrable 0 h)]
    refine intervalIntegral.integral_congr fun r₁ _ ↦ ?_
    rw [← p0.intervalIntegral_comp_comm (hg_c.intervalIntegrable 0 r₁)]
    refine intervalIntegral.integral_congr fun r₂ _ ↦ ?_
    rw [map_smul, ← p0.intervalIntegral_comp_comm (hT_c.intervalIntegrable 0 r₂),
      smul_eq_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r₃ _ ↦ by
      change r₂ * (innerSL ℝ euc1Unit _) = r₂ * φ r₃
      rw [innerSL_euc1Unit_apply]
  rw [hproj_comm] at hint0
  have hinner_le : ∀ r₁ ∈ Icc 0 h,
      (∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, r₂ * φ r₃) ≤
        -(1 / 24 : ℝ) * r₁ ^ 3 := fun r₁ hr₁ ↦ by
    have hr₂_le : ∀ r₂ ∈ Icc 0 r₁,
        (∫ r₃ in (0 : ℝ)..r₂, r₂ * φ r₃) ≤ -(1 / 8 : ℝ) * r₂ ^ 2 := fun r₂ hr₂ ↦ by
      have hi_c1 : IntervalIntegrable (fun r₃ ↦ r₂ * φ r₃) volume 0 r₂ :=
        (continuous_const.mul hφ_cont).intervalIntegrable 0 r₂
      have hi_c2 : IntervalIntegrable (fun _ : ℝ ↦ r₂ * -(1 / 8 : ℝ)) volume 0 r₂ :=
        intervalIntegrable_const
      have hm := intervalIntegral.integral_mono_on hr₂.1 hi_c1 hi_c2
        (fun r₃ hr₃ ↦ mul_le_mul_of_nonneg_left
          (hφ_le r₃ ⟨hr₃.1, (hr₃.2.trans hr₂.2).trans hr₁.2⟩) hr₂.1)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      exact hm.trans_eq (by ring)
    have hi_lhs : IntervalIntegrable (fun r₂ ↦ ∫ r₃ in (0 : ℝ)..r₂, r₂ * φ r₃) volume 0 r₁ := by
      have hfac : (fun r₂ ↦ ∫ r₃ in (0 : ℝ)..r₂, r₂ * φ r₃) =
          fun r₂ ↦ r₂ * ∫ r₃ in (0 : ℝ)..r₂, φ r₃ :=
        funext fun r₂ ↦ intervalIntegral.integral_const_mul r₂ φ
      rw [hfac]
      exact (continuous_id.mul (continuous_iterated_one hφ_cont 0)).intervalIntegrable 0 r₁
    have hm1 := intervalIntegral.integral_mono_on hr₁.1 hi_lhs
      (Continuous.intervalIntegrable (by fun_prop) 0 r₁) hr₂_le
    have hpow2 : ∫ r₂ in (0 : ℝ)..r₁, -(1 / 8 : ℝ) * r₂ ^ 2 = -(1 / 24 : ℝ) * r₁ ^ 3 := by
      have hrew2 : (fun r₂ : ℝ ↦ -(1 / 8 : ℝ) * r₂ ^ 2) =
          fun r₂ ↦ -(1 / 8 : ℝ) * (r₂ - 0) ^ 2 := by funext r₂; ring
      rw [hrew2, intervalIntegral.integral_const_mul, integral_sub_const_two]
      ring
    linarith
  have hi_outer : IntervalIntegrable
      (fun r₁ ↦ ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, r₂ * φ r₃) volume 0 h := by
    have hfac : (fun r₂ ↦ ∫ r₃ in (0 : ℝ)..r₂, r₂ * φ r₃) =
        fun r₂ ↦ r₂ * ∫ r₃ in (0 : ℝ)..r₂, φ r₃ :=
      funext fun r₂ ↦ intervalIntegral.integral_const_mul r₂ φ
    simp_rw [hfac]
    exact (continuous_iterated_one
      (continuous_id.mul (continuous_iterated_one hφ_cont 0)) 0).intervalIntegrable 0 h
  have houter := intervalIntegral.integral_mono_on hh_pos.le hi_outer
    (Continuous.intervalIntegrable (by fun_prop) 0 h) hinner_le
  have hpow3 : ∫ r₁ in (0 : ℝ)..h, -(1 / 24 : ℝ) * r₁ ^ 3 = -(1 / 96 : ℝ) * h ^ 4 := by
    have hrew3 : (fun r₁ : ℝ ↦ -(1 / 24 : ℝ) * r₁ ^ 3) =
        fun r₁ ↦ -(1 / 24 : ℝ) * (r₁ - 0) ^ 3 := by funext r₁; ring
    rw [hrew3, intervalIntegral.integral_const_mul, integral_sub_const_three]
    ring
  rw [hint0, hpow3] at houter
  have hh4_pos : 0 < (1 / 96 : ℝ) * h ^ 4 := by positivity
  linarith

/-- Literal leading polynomial + path-integral terms of `\overline{x}_t` printed at `.tex` line 576
(`thm:CDE_Taylor`), writing `xs + h • xs` in place of `xs + h • vs`. -/
noncomputable def cdeTaylorLiteralMainX {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (X : ℝ → Euc d)
    (z₀ : Euc2 d) (s t : ℝ) : Euc d :=
  let x := uldX γ u f X z₀
  let v := uldV γ u f X z₀
  let σ := sigmaVal γ u
  let xs := x s
  let vs := v s
  let h := t - s
  xs + h • xs - ((1 / 2 : ℝ) * h ^ 2) • (γ • vs + u • gradient f xs) +
    σ • (∫ r in s..t, (X r - X s)) -
    (σ * γ) • (∫ r₁ in s..t, ∫ r₂ in s..r₁, (X r₂ - X s)) +
    ((1 / 6 : ℝ) * h ^ 3) •
      (γ ^ 2 • vs + (γ * u) • gradient f xs - u • hessianOperator f xs vs) +
    σ • (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂,
      (γ ^ 2 • (X r₃ - X s) - u • hessianOperator f xs (X r₃ - X s))) -
    ((1 / 24 : ℝ) * h ^ 4) •
      (γ ^ 2 • (γ • vs + u • gradient f xs) -
        u • hessianOperator f xs (γ • vs + u • gradient f xs) -
        (u * γ) • hessianOperator f xs vs + u • thirdDerivMap f xs vs vs)

/-- Exact difference `(t - s) • (x̄_s - v̄_s)` between the literal `L576` `cdeTaylorLiteralMainX`
and the repaired `uldTaylorMainX`. -/
theorem cdeTaylorLiteralMainX_sub_uldTaylorMainX {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ)
    (X : ℝ → Euc d) (z₀ : Euc2 d) (s t : ℝ) :
    cdeTaylorLiteralMainX γ u f X z₀ s t - uldTaylorMainX γ u f X z₀ s t =
      (t - s) • (uldX γ u f X z₀ s - uldV γ u f X z₀ s) := by
  change ((uldX γ u f X z₀ s + (t - s) • uldX γ u f X z₀ s - _ + _ - _ + _ + _ - _) -
      (uldX γ u f X z₀ s + (t - s) • uldV γ u f X z₀ s - _ + _ - _ + _ + _ - _)) = _
  module

/-- **Note 3b counterexample (`thm:CDE_Taylor`, `.tex` line 576)**: under all standing and local
hypotheses (`d = 1`, `γ = 3 > 0`, `u = 1 > 0`, `HasULDBounds 1 1 (quadPotential 1)`,
`ContDiff ℝ 3 (quadPotential 1)`, bounded-variation continuous path `X = 0`, `z₀ = vec2 euc1Unit 0`,
`s = 0 < t = 1 / 10`), the literal `xs + h • xs` formula fails. -/
theorem errata_cde_taylor_literal_xs_h_false :
    let X : ℝ → Euc 1 := fun _ ↦ 0
    let z₀ : Euc2 1 := vec2 euc1Unit 0
    HasULDBounds 1 1 (quadPotential 1) ∧ ContDiff ℝ 3 (quadPotential 1) ∧ Continuous X ∧
      uldX 3 1 (quadPotential 1) X z₀ (1 / 10) ≠
        cdeTaylorLiteralMainX 3 1 (quadPotential 1) X z₀ 0 (1 / 10) +
          uldTaylorRemX 3 1 (quadPotential 1) X z₀ 0 (1 / 10) := by
  let X : ℝ → Euc 1 := fun _ ↦ 0
  let z₀ : Euc2 1 := vec2 euc1Unit 0
  refine ⟨hasULDBounds_quadPotential 1, contDiff_quadPotential 1 3, continuous_const,
    fun hcontra ↦ ?_⟩
  have htaylor := (cde_taylor_expansion (hasULDBounds_quadPotential 1)
    (contDiff_quadPotential 1 3) 3 1 (X := X) continuous_const z₀ 0 (1 / 10)).1
  have hdiff := cdeTaylorLiteralMainX_sub_uldTaylorMainX 3 1 (quadPotential 1) X z₀ 0 (1 / 10)
  have hzero : cdeTaylorLiteralMainX 3 1 (quadPotential 1) X z₀ 0 (1 / 10) -
      uldTaylorMainX 3 1 (quadPotential 1) X z₀ 0 (1 / 10) = 0 := by
    rw [htaylor] at hcontra
    calc cdeTaylorLiteralMainX 3 1 (quadPotential 1) X z₀ 0 (1 / 10) -
            uldTaylorMainX 3 1 (quadPotential 1) X z₀ 0 (1 / 10)
        = (cdeTaylorLiteralMainX 3 1 (quadPotential 1) X z₀ 0 (1 / 10) +
            uldTaylorRemX 3 1 (quadPotential 1) X z₀ 0 (1 / 10)) -
          (uldTaylorMainX 3 1 (quadPotential 1) X z₀ 0 (1 / 10) +
            uldTaylorRemX 3 1 (quadPotential 1) X z₀ 0 (1 / 10)) := by abel
      _ = 0 := sub_eq_zero.mpr hcontra.symm
  rw [hdiff, uldX_zero, uldV_zero] at hzero
  have h0 := congrArg (fun v : Euc 1 ↦ v 0) hzero
  simp [z₀] at h0

end HighOrderTaylorNotes

section VelocityIntegralExpansionNote

/-- **Note 4 (`thm:v_integral_expansion`, `.tex` lines 1297–1298)**: the literal right-hand side
(with `+γ^2` and `+γ u` signs on the triple integrals) minus the true left-hand side equals
`(2 * γ ^ 2) • ∫∫∫ (v_{r_3} - \wv_{r_3}) + (2 * γ * u) • ∫∫∫ (∇f(x_{r_3}) - ∇f(\wx_{r_3}))`. -/
theorem v_integral_expansion_literal_sub_lhs {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) :
    let a := t n
    let b := t (n + 1)
    let h := stepSize t n
    let σ := sigmaVal γ u
    let H_n := brownianH W a b
    let K_n := brownianK W a b
    let Iv3 := ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂,
      (uldV γ u f W z₀ r₃ - arcV hf γ u t W z₀ n r₃)
    let Ig2 := ∫ r₁ in a..b, ∫ r₂ in a..r₁,
      (gradient f (uldX γ u f W z₀ r₂) - gradient f (arcX hf γ u t W z₀ n r₂))
    let Ig3 := ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂,
      (gradient f (uldX γ u f W z₀ r₃) - gradient f (arcX hf γ u t W z₀ n r₃))
    (γ ^ 2 • Iv3 + u • Ig2 + ((1 / 6 : ℝ) * γ ^ 2 * σ * h ^ 3) • (H_n + (6 : ℝ) • K_n) +
        (γ * u) • Ig3) -
      ((∫ r in a..b, (arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r)) +
        (σ * h) • (H_n + (6 : ℝ) • K_n)) =
      (2 * γ ^ 2) • Iv3 + (2 * (γ * u)) • Ig3 := by
  have hexp := arcV_sub_uldV_integral_expansion hf γ u ht hW z₀ n
  dsimp only at hexp ⊢
  rw [hexp]
  module

private lemma poly_deriv_step (a₃ a₄ a₅ a₆ r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 + a₆ * x ^ 6)
      (3 * a₃ * r ^ 2 + 4 * a₄ * r ^ 3 + 5 * a₅ * r ^ 4 + 6 * a₆ * r ^ 5) r := by
  have d3 := ((hasDerivAt_id r).fun_pow 3).const_mul a₃
  have d4 := ((hasDerivAt_id r).fun_pow 4).const_mul a₄
  have d5 := ((hasDerivAt_id r).fun_pow 5).const_mul a₅
  have d6 := ((hasDerivAt_id r).fun_pow 6).const_mul a₆
  refine (((d3.add d4).add d5).add d6).congr_deriv ?_
  dsimp; ring

/-- **Note 4 counterexample (`thm:v_integral_expansion`, `.tex` lines 1297–1298)**: on `Euc 1`
with `γ = 1 > 0`, `u = 1 > 0`, `f = quadPotential 1` (`HasULDBounds 1 1`), `t = constGrid 1`
(`h = 1 > 0`), `z₀ = 0`, and an explicit degree-6 polynomial path `W` (`W 0 = 0`, `Continuous W`),
the literal `+γ^2, +γ u` sign formula in `thm:v_integral_expansion` fails (`LHS ≠ Literal RHS`). -/
theorem errata_v_integral_expansion_literal_false :
    ∃ W : ℝ → Euc 1, W 0 = 0 ∧ Continuous W ∧
      let hf1 := hasC1ULDBounds_quadPotential 1
      let f := quadPotential 1
      let t := constGrid 1
      let H₀ := brownianH W (t 0) (t 1)
      let K₀ := brownianK W (t 0) (t 1)
      (∫ r in (t 0)..(t 1), (arcV hf1 1 1 t W 0 0 r - uldV 1 1 f W 0 r)) +
          (sigmaVal 1 1 * stepSize t 0) • (H₀ + (6 : ℝ) • K₀) ≠
        (1 : ℝ) ^ 2 • (∫ r₁ in (t 0)..(t 1), ∫ r₂ in (t 0)..r₁, ∫ r₃ in (t 0)..r₂,
            (uldV 1 1 f W 0 r₃ - arcV hf1 1 1 t W 0 0 r₃)) +
          (1 : ℝ) • (∫ r₁ in (t 0)..(t 1), ∫ r₂ in (t 0)..r₁,
            (gradient f (uldX 1 1 f W 0 r₂) - gradient f (arcX hf1 1 1 t W 0 0 r₂))) +
          ((1 / 6 : ℝ) * 1 ^ 2 * sigmaVal 1 1 * stepSize t 0 ^ 3) • (H₀ + (6 : ℝ) • K₀) +
          (1 * 1 : ℝ) • (∫ r₁ in (t 0)..(t 1), ∫ r₂ in (t 0)..r₁, ∫ r₃ in (t 0)..r₂,
            (gradient f (uldX 1 1 f W 0 r₃) - gradient f (arcX hf1 1 1 t W 0 0 r₃))) := by
  let a₄ : ℝ := -(342261 / 109903)
  let a₅ : ℝ := 3500091 / 1099030
  let a₆ : ℝ := -(592004 / 549515)
  let qQ : ℝ → ℝ := fun r ↦ r ^ 3 + a₄ * r ^ 4 + a₅ * r ^ 5 + a₆ * r ^ 6
  let qX : ℝ → ℝ := fun r ↦ 3 * r ^ 2 + 4 * a₄ * r ^ 3 + 5 * a₅ * r ^ 4 + 6 * a₆ * r ^ 5
  let qV : ℝ → ℝ := fun r ↦ 6 * r + 12 * a₄ * r ^ 2 + 20 * a₅ * r ^ 3 + 30 * a₆ * r ^ 4
  let qW : ℝ → ℝ := fun r ↦ qV r + qX r + qQ r
  let W : ℝ → Euc 1 := fun r ↦ ((1 / √2 : ℝ) * qW r) • euc1Unit
  have hW0 : W 0 = 0 := by simp [W, qW, qV, qX, qQ]
  have hWc : Continuous W := by
    dsimp [W, qW, qV, qX, qQ]; fun_prop
  refine ⟨W, hW0, hWc, ?_⟩
  dsimp only
  intro hcontra
  let hf1 := hasC1ULDBounds_quadPotential 1
  let f := quadPotential 1
  let t := constGrid 1
  have ht : IsTimeGrid t := isTimeGrid_constGrid zero_lt_one
  have ht0 : t 0 = 0 := by simp [t, constGrid_def]
  have ht1 : t 1 = 1 := by simp [t, constGrid_def]
  have hW1 : W 1 = 0 := by
    have hqW1 : qW 1 = 0 := by dsimp [qW, qV, qX, qQ, a₄, a₅, a₆]; norm_num
    simp [W, hqW1]
  have hM0 : brownianM W 0 1 = 0 := by
    rw [brownianM_def]
    have hpt : (fun r ↦ W r - W 0) = fun r ↦ ((1 / √2 : ℝ) * qW r) • euc1Unit := by
      funext r; rw [hW0, sub_zero]
    rw [hpt, intervalIntegral.integral_smul_const]
    let P_w : ℝ → ℝ := fun r ↦
      3 * r ^ 2 + (1 + 4 * a₄) * r ^ 3 + (1 / 4 + a₄ + 5 * a₅) * r ^ 4 +
        (1 / 5 * a₄ + a₅ + 6 * a₆) * r ^ 5 + (1 / 6 * a₅ + a₆) * r ^ 6 + (1 / 7 * a₆) * r ^ 7
    have hd_w : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt P_w (qW r) r := fun r _ ↦ by
      have d2 := ((hasDerivAt_id r).fun_pow 2).const_mul 3
      have d3 := ((hasDerivAt_id r).fun_pow 3).const_mul (1 + 4 * a₄)
      have d4 := ((hasDerivAt_id r).fun_pow 4).const_mul (1 / 4 + a₄ + 5 * a₅)
      have d5 := ((hasDerivAt_id r).fun_pow 5).const_mul (1 / 5 * a₄ + a₅ + 6 * a₆)
      have d6 := ((hasDerivAt_id r).fun_pow 6).const_mul (1 / 6 * a₅ + a₆)
      have d7 := ((hasDerivAt_id r).fun_pow 7).const_mul (1 / 7 * a₆)
      refine (((((d2.add d3).add d4).add d5).add d6).add d7).congr_deriv ?_
      dsimp [qW, qV, qX, qQ]; ring
    have hint_w : ∫ r in (0 : ℝ)..1, (1 / √2 : ℝ) * qW r = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd_w
          (by dsimp [qW, qV, qX, qQ]; exact Continuous.intervalIntegrable (by fun_prop) 0 1)]
      have hP : P_w 1 - P_w 0 = 0 := by dsimp [P_w, a₄, a₅, a₆]; norm_num
      rw [hP, mul_zero]
    rw [hint_w, zero_smul]
  have hN0 : brownianN W 0 1 = 0 := by
    rw [brownianN_def]
    have hpt : (fun r ↦ (r - 0) • (W r - W 0)) =
        fun r ↦ ((1 / √2 : ℝ) * (r * qW r)) • euc1Unit := by
      funext r; rw [hW0, sub_zero, sub_zero, smul_smul]; congr 1; ring
    rw [hpt, intervalIntegral.integral_smul_const]
    let P_rw : ℝ → ℝ := fun r ↦
      2 * r ^ 3 + (3 / 4 + 3 * a₄) * r ^ 4 + (1 / 5 + 4 / 5 * a₄ + 4 * a₅) * r ^ 5 +
        (1 / 6 * a₄ + 5 / 6 * a₅ + 5 * a₆) * r ^ 6 +
        (1 / 7 * a₅ + 6 / 7 * a₆) * r ^ 7 + (1 / 8 * a₆) * r ^ 8
    have hd_rw : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt P_rw (r * qW r) r := fun r _ ↦ by
      have d3 := ((hasDerivAt_id r).fun_pow 3).const_mul 2
      have d4 := ((hasDerivAt_id r).fun_pow 4).const_mul (3 / 4 + 3 * a₄)
      have d5 := ((hasDerivAt_id r).fun_pow 5).const_mul (1 / 5 + 4 / 5 * a₄ + 4 * a₅)
      have d6 := ((hasDerivAt_id r).fun_pow 6).const_mul (1 / 6 * a₄ + 5 / 6 * a₅ + 5 * a₆)
      have d7 := ((hasDerivAt_id r).fun_pow 7).const_mul (1 / 7 * a₅ + 6 / 7 * a₆)
      have d8 := ((hasDerivAt_id r).fun_pow 8).const_mul (1 / 8 * a₆)
      refine (((((d3.add d4).add d5).add d6).add d7).add d8).congr_deriv ?_
      dsimp [qW, qV, qX, qQ]; ring
    have hint_rw : ∫ r in (0 : ℝ)..1, (1 / √2 : ℝ) * (r * qW r) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd_rw
          (by dsimp [qW, qV, qX, qQ]; exact Continuous.intervalIntegrable (by fun_prop) 0 1)]
      have hP : P_rw 1 - P_rw 0 = 0 := by dsimp [P_rw, a₄, a₅, a₆]; norm_num
      rw [hP, mul_zero]
    rw [hint_rw, zero_smul]
  have hH0 : brownianH W 0 1 = 0 := by
    have hm := brownianM_eq zero_le_one hWc.continuousOn
    simp [hM0, hW1, hW0] at hm
    exact hm.symm
  have hK0 : brownianK W 0 1 = 0 := by
    have hn := brownianN_eq zero_le_one hWc.continuousOn
    rw [hN0, hH0, hW1, hW0] at hn
    simpa using hn
  have harc0 : ∀ r : ℝ, arcX hf1 1 1 t W 0 0 r = 0 ∧ arcV hf1 1 1 t W 0 0 r = 0 := fun r ↦ by
    have hzero_sol : ∀ s : ℝ,
        HasDerivAt (fun _ : ℝ ↦ (0 : Euc2 1))
          (shiftedOdeField 1 1 1 f 0 0 0 ((fun _ : ℝ ↦ (0 : Euc2 1)) s)) s := fun s ↦ by
      have hf0 : shiftedOdeField 1 1 1 f 0 0 0 (0 : Euc2 1) = 0 := by
        apply vec2_ext <;> simp [shiftedOdeField_def, f, gradient_quadPotential]
      rw [hf0]; exact hasDerivAt_const s 0
    have heq := ODE.eq_globalSolution (shiftedOdeField 1 1 1 f 0 0 0)
      (lipschitzWith_shiftedOdeField hf1 1 1 1 0 0 0) hzero_sol
    have hflow0 : arcFlow hf1 1 1 t W 0 0 r = 0 := by
      change ODE.globalSolution (shiftedOdeField 1 1 (stepSize t 0) f
        (W (t 1) - W (t 0)) (brownianH W (t 0) (t 1)) (brownianK W (t 0) (t 1))) _
        (uldFlow 1 1 f W 0 (t 0)) (r - t 0) = 0
      have hst : stepSize t 0 = 1 := stepSize_constGrid 1 0
      simp only [ht0, ht1, hst, hW1, hW0, sub_self, sub_zero, hH0, hK0, uldFlow_zero]
      exact (congrFun heq r).symm
    exact ⟨by rw [arcX_def, hflow0]; rfl, by rw [arcV_def, hflow0]; rfl⟩
  let γ_sol : ℝ → Euc2 1 := fun r ↦ vec2 (qX r • euc1Unit) (qV r • euc1Unit)
  have hsol : ProbabilityTheory.SolvesAdditiveIntegralEqOn 1 (uldDrift 1 1 f)
      (uldNoisePath 1 1 W) 0 γ_sol := by
    rw [ProbabilityTheory.solvesAdditiveIntegralEqOn_iff]
    refine ⟨?_, fun r _ ↦ ?_⟩
    · have hcx : Continuous fun r ↦ qX r • euc1Unit := by dsimp [qX]; fun_prop
      have hcv : Continuous fun r ↦ qV r • euc1Unit := by dsimp [qV]; fun_prop
      exact (continuous_vec2.comp (hcx.prodMk hcv)).continuousOn
    · have hdQ : ∀ s ∈ uIcc (0 : ℝ) r, HasDerivAt qQ (qX s) s := fun s _ ↦ by
        simpa [qQ, qX] using poly_deriv_step 1 a₄ a₅ a₆ s
      have hdX : ∀ s ∈ uIcc (0 : ℝ) r, HasDerivAt qX (qV s) s := fun s _ ↦ by
        have d2 := ((hasDerivAt_id s).fun_pow 2).const_mul 3
        have d3 := ((hasDerivAt_id s).fun_pow 3).const_mul (4 * a₄)
        have d4 := ((hasDerivAt_id s).fun_pow 4).const_mul (5 * a₅)
        have d5 := ((hasDerivAt_id s).fun_pow 5).const_mul (6 * a₆)
        refine (((d2.add d3).add d4).add d5).congr_deriv ?_
        dsimp [qV]; ring
      have hiX : ∫ s in (0 : ℝ)..r, qX s = qQ r := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ
          (by dsimp [qX]; exact Continuous.intervalIntegrable (by fun_prop) 0 r)]
        simp [qQ]
      have hiV : ∫ s in (0 : ℝ)..r, qV s = qX r := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdX
          (by dsimp [qV]; exact Continuous.intervalIntegrable (by fun_prop) 0 r)]
        simp [qX]
      have hdr_pt : (fun s ↦ uldDrift 1 1 f (γ_sol s)) =
          fun s ↦ vec2 (qV s • euc1Unit) ((-(qV s + qX s)) • euc1Unit) := by
        funext s
        apply vec2_ext
        · simp [uldDrift_def, γ_sol]
        · simp only [uldDrift_def, γ_sol, vec2_zero, vec2_one, f, gradient_quadPotential, id_eq]
          ext i; fin_cases i; simp; ring
      let L_v : ℝ × ℝ →L[ℝ] Euc2 1 :=
        { toLinearMap :=
            { toFun := fun p ↦ vec2 (p.1 • euc1Unit) (p.2 • euc1Unit)
              map_add' := fun p q ↦ by apply vec2_ext <;> simp [add_smul]
              map_smul' := fun c p ↦ by apply vec2_ext <;> simp [mul_smul] }
          cont := continuous_vec2.comp
            ((continuous_fst.smul continuous_const).prodMk
              (continuous_snd.smul continuous_const)) }
      have hint_dr : ∫ s in (0 : ℝ)..r, uldDrift 1 1 f (γ_sol s) =
          vec2 (qX r • euc1Unit) ((-(qX r + qQ r)) • euc1Unit) := by
        have hcomp : (fun s ↦ uldDrift 1 1 f (γ_sol s)) =
            fun s ↦ L_v (qV s, -(qV s + qX s)) := hdr_pt
        have hp_c : Continuous fun s : ℝ ↦ (qV s, -(qV s + qX s)) := by
          dsimp [qV, qX]; fun_prop
        rw [hcomp, L_v.intervalIntegral_comp_comm (hp_c.intervalIntegrable 0 r)]
        have hp_int : ∫ s in (0 : ℝ)..r, (qV s, -(qV s + qX s)) = (qX r, -(qX r + qQ r)) := by
          have hc1 : Continuous qV := by dsimp [qV]; fun_prop
          have hc2 : Continuous qX := by dsimp [qX]; fun_prop
          ext
          · change (ContinuousLinearMap.fst ℝ ℝ ℝ)
                (∫ s in (0 : ℝ)..r, (qV s, -(qV s + qX s))) = qX r
            rw [← (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm
              (hp_c.intervalIntegrable 0 r)]
            exact hiV
          · change (ContinuousLinearMap.snd ℝ ℝ ℝ)
                (∫ s in (0 : ℝ)..r, (qV s, -(qV s + qX s))) = -(qX r + qQ r)
            rw [← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm
              (hp_c.intervalIntegrable 0 r)]
            change ∫ s in (0 : ℝ)..r, -(qV s + qX s) = _
            rw [intervalIntegral.integral_neg,
              intervalIntegral.integral_add (hc1.intervalIntegrable 0 r)
                (hc2.intervalIntegrable 0 r), hiV, hiX]
        rw [hp_int]; rfl
      rw [hint_dr, zero_add]
      have hσ : sigmaVal 1 1 = √2 := by rw [sigmaVal_def]; norm_num
      have hσW : sigmaVal 1 1 • W r = qW r • euc1Unit := by
        dsimp only [W]; rw [hσ, smul_smul]; congr 1; field_simp
      apply vec2_ext
      · simp [uldNoisePath_def, γ_sol]
      · suffices qV r • euc1Unit = (-(qX r + qQ r)) • euc1Unit + qW r • euc1Unit by
          simpa [uldNoisePath_def, γ_sol, hW0, hσW]
        dsimp only [qW]
        rw [← add_smul]
        congr 1
        ring
  have hflow_eq := ProbabilityTheory.eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn
    (lipschitzWith_uldDrift hf1 1 1) (continuous_uldNoisePath 1 1 hWc) hsol
  have hdiff_id := v_integral_expansion_literal_sub_lhs hf1 1 1 ht hWc 0 0
  dsimp only [f, t, hf1] at hdiff_id hcontra
  have hzero_rhs : (2 * (1 : ℝ) ^ 2) •
        (∫ r₁ in (t 0)..(t 1), ∫ r₂ in (t 0)..r₁, ∫ r₃ in (t 0)..r₂,
          (uldV 1 1 f W 0 r₃ - arcV hf1 1 1 t W 0 0 r₃)) +
      (2 * (1 * 1 : ℝ)) •
        (∫ r₁ in (t 0)..(t 1), ∫ r₂ in (t 0)..r₁, ∫ r₃ in (t 0)..r₂,
          (gradient f (uldX 1 1 f W 0 r₃) - gradient f (arcX hf1 1 1 t W 0 0 r₃))) = 0 := by
    rw [← hdiff_id]
    exact sub_eq_zero.mpr hcontra.symm
  dsimp only [f] at hzero_rhs
  simp only [ht0, ht1, gradient_quadPotential, id_eq] at hzero_rhs
  have hiv_val : ∫ r₁ in (0 : ℝ)..1, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂,
      (uldV 1 1 f W 0 r₃ - arcV hf1 1 1 t W 0 0 r₃) =
      (∫ r₁ in (0 : ℝ)..1, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, qV r₃) • euc1Unit := by
    have hc1 : ∀ r₁ ∈ uIcc (0 : ℝ) 1,
        ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂,
          (uldV 1 1 f W 0 r₃ - arcV hf1 1 1 t W 0 0 r₃) =
        (∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, qV r₃) • euc1Unit := fun r₁ hr₁ ↦ by
      rw [uIcc_of_le zero_le_one] at hr₁
      have hc2 : ∀ r₂ ∈ uIcc (0 : ℝ) r₁,
          ∫ r₃ in (0 : ℝ)..r₂, (uldV 1 1 f W 0 r₃ - arcV hf1 1 1 t W 0 0 r₃) =
          (∫ r₃ in (0 : ℝ)..r₂, qV r₃) • euc1Unit := fun r₂ hr₂ ↦ by
        rw [uIcc_of_le hr₁.1] at hr₂
        rw [← intervalIntegral.integral_smul_const]
        refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
        rw [uIcc_of_le hr₂.1] at hr₃
        have hmem : r₃ ∈ Icc (0 : ℝ) 1 := ⟨hr₃.1, (hr₃.2.trans hr₂.2).trans hr₁.2⟩
        have hu3 : uldV 1 1 f W 0 r₃ = qV r₃ • euc1Unit := by
          rw [uldV_def, uldFlow_def, ← hflow_eq hmem]; rfl
        rw [hu3, (harc0 r₃).2, sub_zero]
      rw [intervalIntegral.integral_congr hc2, intervalIntegral.integral_smul_const]
    rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_smul_const]
  have hix_val : ∫ r₁ in (0 : ℝ)..1, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂,
      (uldX 1 1 f W 0 r₃ - arcX hf1 1 1 t W 0 0 r₃) =
      (∫ r₁ in (0 : ℝ)..1, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, qX r₃) • euc1Unit := by
    have hc1 : ∀ r₁ ∈ uIcc (0 : ℝ) 1,
        ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂,
          (uldX 1 1 f W 0 r₃ - arcX hf1 1 1 t W 0 0 r₃) =
        (∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, qX r₃) • euc1Unit := fun r₁ hr₁ ↦ by
      rw [uIcc_of_le zero_le_one] at hr₁
      have hc2 : ∀ r₂ ∈ uIcc (0 : ℝ) r₁,
          ∫ r₃ in (0 : ℝ)..r₂, (uldX 1 1 f W 0 r₃ - arcX hf1 1 1 t W 0 0 r₃) =
          (∫ r₃ in (0 : ℝ)..r₂, qX r₃) • euc1Unit := fun r₂ hr₂ ↦ by
        rw [uIcc_of_le hr₁.1] at hr₂
        rw [← intervalIntegral.integral_smul_const]
        refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
        rw [uIcc_of_le hr₂.1] at hr₃
        have hmem : r₃ ∈ Icc (0 : ℝ) 1 := ⟨hr₃.1, (hr₃.2.trans hr₂.2).trans hr₁.2⟩
        have hu3 : uldX 1 1 f W 0 r₃ = qX r₃ • euc1Unit := by
          rw [uldX_def, uldFlow_def, ← hflow_eq hmem]; rfl
        rw [hu3, (harc0 r₃).1, sub_zero]
      rw [intervalIntegral.integral_congr hc2, intervalIntegral.integral_smul_const]
    rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_smul_const]
  rw [hiv_val, hix_val] at hzero_rhs
  have hdQ : ∀ a b : ℝ, ∫ s in a..b, qX s = qQ b - qQ a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by simpa [qQ, qX] using poly_deriv_step 1 a₄ a₅ a₆ s)
      (by dsimp [qX]; exact Continuous.intervalIntegrable (by fun_prop) a b)
  have hdX : ∀ a b : ℝ, ∫ s in a..b, qV s = qX b - qX a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by
        have d2 := ((hasDerivAt_id s).fun_pow 2).const_mul 3
        have d3 := ((hasDerivAt_id s).fun_pow 3).const_mul (4 * a₄)
        have d4 := ((hasDerivAt_id s).fun_pow 4).const_mul (5 * a₅)
        have d5 := ((hasDerivAt_id s).fun_pow 5).const_mul (6 * a₆)
        refine (((d2.add d3).add d4).add d5).congr_deriv ?_
        dsimp [qV]; ring)
      (by dsimp [qV]; exact Continuous.intervalIntegrable (by fun_prop) a b)
  let R1 : ℝ → ℝ := fun r ↦
    (1 / 4 : ℝ) * r ^ 4 + (1 / 5 * a₄) * r ^ 5 + (1 / 6 * a₅) * r ^ 6 + (1 / 7 * a₆) * r ^ 7
  let R2 : ℝ → ℝ := fun r ↦
    (1 / 20 : ℝ) * r ^ 5 + (1 / 30 * a₄) * r ^ 6 + (1 / 42 * a₅) * r ^ 7 + (1 / 56 * a₆) * r ^ 8
  have hdR1 : ∀ a b : ℝ, ∫ s in a..b, qQ s = R1 b - R1 a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by
        have d4 := ((hasDerivAt_id s).fun_pow 4).const_mul (1 / 4 : ℝ)
        have d5 := ((hasDerivAt_id s).fun_pow 5).const_mul (1 / 5 * a₄)
        have d6 := ((hasDerivAt_id s).fun_pow 6).const_mul (1 / 6 * a₅)
        have d7 := ((hasDerivAt_id s).fun_pow 7).const_mul (1 / 7 * a₆)
        refine (((d4.add d5).add d6).add d7).congr_deriv ?_
        dsimp [qQ]; ring)
      (by dsimp [qQ]; exact Continuous.intervalIntegrable (by fun_prop) a b)
  have hdR2 : ∀ a b : ℝ, ∫ s in a..b, R1 s = R2 b - R2 a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by
        have d5 := ((hasDerivAt_id s).fun_pow 5).const_mul (1 / 20 : ℝ)
        have d6 := ((hasDerivAt_id s).fun_pow 6).const_mul (1 / 30 * a₄)
        have d7 := ((hasDerivAt_id s).fun_pow 7).const_mul (1 / 42 * a₅)
        have d8 := ((hasDerivAt_id s).fun_pow 8).const_mul (1 / 56 * a₆)
        refine (((d5.add d6).add d7).add d8).congr_deriv ?_
        dsimp [R1]; ring)
      (by dsimp [R1]; exact Continuous.intervalIntegrable (by fun_prop) a b)
  have htri_v : ∫ r₁ in (0 : ℝ)..1, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, qV r₃ = R1 1 := by
    have h1 : ∀ r₂, ∫ r₃ in (0 : ℝ)..r₂, qV r₃ = qX r₂ := fun r₂ ↦ by simp [hdX 0 r₂, qX]
    have h2 : ∀ r₁, ∫ r₂ in (0 : ℝ)..r₁, qX r₂ = qQ r₁ := fun r₁ ↦ by simp [hdQ 0 r₁, qQ]
    simp_rw [h1, h2]
    simp [hdR1 0 1, R1]
  have htri_x : ∫ r₁ in (0 : ℝ)..1, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, qX r₃ = R2 1 := by
    have h1 : ∀ r₂, ∫ r₃ in (0 : ℝ)..r₂, qX r₃ = qQ r₂ := fun r₂ ↦ by simp [hdQ 0 r₂, qQ]
    have h2 : ∀ r₁, ∫ r₂ in (0 : ℝ)..r₁, qQ r₂ = R1 r₁ := fun r₁ ↦ by simp [hdR1 0 r₁, R1]
    simp_rw [h1, h2]
    simp [hdR2 0 1, R2]
  rw [htri_v, htri_x] at hzero_rhs
  have h0 := congrArg (fun v : Euc 1 ↦ v 0) hzero_rhs
  simp only [PiLp.add_apply, PiLp.smul_apply, euc1Unit_zero, smul_eq_mul, mul_one,
    PiLp.zero_apply] at h0
  dsimp [R1, R2, a₄, a₅, a₆] at h0
  norm_num at h0

end VelocityIntegralExpansionNote

end Papers.arxiv_2101_03446
