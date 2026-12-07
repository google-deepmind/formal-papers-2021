module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amie Albrecht, Phil Howlett, Peter Pudney
   (compiled TeX header order: Phil Howlett, Peter Pudney, Amie Albrecht), "Optimal driving
   strategies for a fleet of trains on level track with prescribed intermediate signal times and
   safe separation", arXiv:2104.00135v4, https://arxiv.org/abs/2104.00135.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00135.IntermediateConstraints

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cost Gradients with Respect to Signal Times and Progressive Multi-Stage Equations

This module formalizes the partial derivatives of optimal journey tractive cost with respect to
prescribed intermediate and final signal times $(h_1, h_2)$ from `arXiv:2104.00135v4` for both
two-speedhold and rapid-transit-final-section two-section strategies, together with the progressive
three-stage traversal-time equations, speed-ordering comparisons, and coasting-reversal behavior in
Lean under standard Lean axioms.

## Main declarations

* Two-speedhold cost-time sensitivity relations and gradients:
  `Papers.arxiv_2104_00135.case1Time1_deriv_rel`,
  `Papers.arxiv_2104_00135.case1Time2_deriv_rel`,
  `Papers.arxiv_2104_00135.hasDerivAt_case1Cost_param`,
  `Papers.arxiv_2104_00135.hasDerivAt_case1Cost_h₁`,
  `Papers.arxiv_2104_00135.hasDerivAt_case1Cost_h₂`.
* Rapid-transit-final-section cost-time elimination identities and gradients:
  `Papers.arxiv_2104_00135.case2_accelCost_elim`,
  `Papers.arxiv_2104_00135.case2_accelCost_elim_h₁`,
  `Papers.arxiv_2104_00135.case2_accelCost_elim_h₂`,
  `Papers.arxiv_2104_00135.hasDerivAt_case2Cost_param`,
  `Papers.arxiv_2104_00135.hasDerivAt_case2Cost_h₁`,
  `Papers.arxiv_2104_00135.hasDerivAt_case2Cost_h₂`.
* Progressive multi-stage calculation equations, speed comparisons, and coasting reversal:
  `Papers.arxiv_2104_00135.progStage1Time`,
  `Papers.arxiv_2104_00135.progStage2Time1`,
  `Papers.arxiv_2104_00135.progStage2Time2`,
  `Papers.arxiv_2104_00135.progStage3Time1`,
  `Papers.arxiv_2104_00135.progStage3Time2`,
  `Papers.arxiv_2104_00135.progStage3Time3`,
  `Papers.arxiv_2104_00135.progStage3CoastTime1`,
  `Papers.arxiv_2104_00135.progStage2_speeds_lt_and_gt`,
  `Papers.arxiv_2104_00135.progStage3_speeds_comparison`,
  `Papers.arxiv_2104_00135.progStage3_no_accel_of_V₂_le_V₁₂`,
  `Papers.arxiv_2104_00135.progStage3_coasting_reversal`.

## Source correspondence

* `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`):
  * Appendix A.2, Eqs. (62)–(88) (lines 1412–1567):
    `case1Time1_deriv_rel`, `case1Time2_deriv_rel`, `hasDerivAt_case1Cost_param`,
    `hasDerivAt_case1Cost_h₁`, `hasDerivAt_case1Cost_h₂`, `case2_accelCost_elim`,
    `case2_accelCost_elim_h₁`, `case2_accelCost_elim_h₂`, `hasDerivAt_case2Cost_param`,
    `hasDerivAt_case2Cost_h₁`, `hasDerivAt_case2Cost_h₂`.
  * §8 (lines 565–589):
    `progStage1Time`, `progStage2Time1`, `progStage2Time2`, `progStage3Time1`, `progStage3Time2`,
    `progStage3Time3`, `progStage3CoastTime1`, `progStage2_speeds_lt_and_gt`,
    `progStage3_speeds_comparison`, `progStage3_no_accel_of_V₂_le_V₁₂`,
    `progStage3_coasting_reversal`.

## Formalization Notes

* Intermediate algebra displays in Appendix A.2 (lines 1440, 1445, 1455, 1520,
  1525, and 1535 of `arXiv:2104.00135v4`, `tsft_arxiv_20220616.tex`; also cross-referenced in
  `README.md#formalization-notes`) contain minor typographical slips in intermediate
  partial-derivative terms (such as writing $\xi_2 \partial V_2 / \partial h_1$ where
  $\xi_1 \partial V_1 / \partial h_2$ is intended on line 1440, omitting the $U_2$ boundary term on
  lines 1445 and 1455, writing $t_b'(U_1)$ for $t_b'(U_2)$ on lines 1520 and 1525, and omitting
  $\xi_1$ on line 1535) that cancel out in the final gradient identities Eqs. (71), (72), (86),
  and (88). All intermediate sensitivity identities and final cost gradients are proved in exact
  form here.
-/

public section

namespace Papers.arxiv_2104_00135

private lemma accelTimeIntegrand_def (M : TrainPerformance) (v : ℝ) :
    accelTimeIntegrand M v = 1 / (M.tractionBound v - M.resistance v) := by rfl

private lemma accelDistIntegrand_def (M : TrainPerformance) (v : ℝ) :
    accelDistIntegrand M v = v / (M.tractionBound v - M.resistance v) := by rfl

private lemma accelCostIntegrand_def (M : TrainPerformance) (v : ℝ) :
    accelCostIntegrand M v = v * M.tractionBound v / (M.tractionBound v - M.resistance v) := by rfl

private lemma coastTimeIntegrand_def (R : TrainResistance) (v : ℝ) :
    coastTimeIntegrand R v = 1 / R.resistance v := by rfl

private lemma coastDistIntegrand_def (R : TrainResistance) (v : ℝ) :
    coastDistIntegrand R v = v / R.resistance v := by rfl

private lemma hasDerivAt_integral_upper {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hmem : b ∈ s) (hcont : ContinuousOn f s)
    (hint : IntervalIntegrable f MeasureTheory.volume a b) :
    HasDerivAt (fun w ↦ ∫ v in a..w, f v) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right hint
    ⟨s, hs.mem_nhds hmem, hcont.aestronglyMeasurable hs.measurableSet⟩
    (hcont.continuousAt (hs.mem_nhds hmem))

private lemma hasDerivAt_integral_endpoints {f a b : ℝ → ℝ} {a' b' s₀ : ℝ}
    {sa sb : Set ℝ} (hsa : IsOpen sa) (hmem_a : a s₀ ∈ sa) (hsb : IsOpen sb) (hmem_b : b s₀ ∈ sb)
    (hcont_a : ContinuousOn f sa) (hcont_b : ContinuousOn f sb)
    (hint : IntervalIntegrable f MeasureTheory.volume (a s₀) (b s₀))
    (ha : HasDerivAt a a' s₀) (hb : HasDerivAt b b' s₀) :
    HasDerivAt (fun s ↦ ∫ v in a s..b s, f v) (f (b s₀) * b' - f (a s₀) * a') s₀ := by
  have hca : ContinuousAt f (a s₀) := hcont_a.continuousAt (hsa.mem_nhds hmem_a)
  have hcb : ContinuousAt f (b s₀) := hcont_b.continuousAt (hsb.mem_nhds hmem_b)
  have hfd := intervalIntegral.integral_hasFDerivAt hint
    ⟨sa, hsa.mem_nhds hmem_a, hcont_a.aestronglyMeasurable hsa.measurableSet⟩
    ⟨sb, hsb.mem_nhds hmem_b, hcont_b.aestronglyMeasurable hsb.measurableSet⟩ hca hcb
  have hcomp := (hfd.comp s₀ (ha.prodMk hb)).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-! ### Cost Gradients with Respect to Prescribed Signal Times -/

/-- Differentiating the first-section time constraint $\tau_1(U_1(s), V_1(s)) = h_1(s)$ yields
$\xi_1 V_1'(s) = -V_1^2 h_1'(s) + V_1 (V_1 - U_1) t_a'(U_1) U_1'(s)$. -/
theorem case1Time1_deriv_rel (M : TrainPerformance) (x₀ x₁ : ℝ) {u₁ v₁ h₁ : ℝ → ℝ}
    {u₁' v₁' h₁' s₀ : ℝ} (hu₁ : 0 < u₁ s₀) (hu₁_sup : u₁ s₀ < M.vSup) (hv₁ : 0 < v₁ s₀)
    (hdu₁ : HasDerivAt u₁ u₁' s₀) (hdv₁ : HasDerivAt v₁ v₁' s₀) (hdh₁ : HasDerivAt h₁ h₁' s₀)
    (htime₁ : ∀ᶠ s in nhds s₀, case1Time1 M x₀ x₁ (u₁ s) (v₁ s) = h₁ s) :
    case1Hold1 M x₀ x₁ (u₁ s₀) * v₁' =
      -(v₁ s₀) ^ 2 * h₁' +
        v₁ s₀ * (v₁ s₀ - u₁ s₀) * accelTimeIntegrand M (u₁ s₀) * u₁' := by
  have hd_u := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hu₁ hu₁_sup).1.comp s₀ hdu₁
  have ht_u := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hu₁ hu₁_sup).2.1.comp s₀ hdu₁
  have hh₁ : HasDerivAt (fun s ↦ case1Hold1 M x₀ x₁ (u₁ s))
      (-accelDistIntegrand M (u₁ s₀) * u₁') s₀ := by
    simp only [case1Hold1_def]
    exact ((hasDerivAt_const s₀ (x₁ - x₀)).fun_sub hd_u).congr_deriv (by ring)
  have hdiv := hh₁.fun_div hdv₁ hv₁.ne'
  have hτ₁ : HasDerivAt (fun s ↦ case1Time1 M x₀ x₁ (u₁ s) (v₁ s))
      (accelTimeIntegrand M (u₁ s₀) * u₁' +
        ((-accelDistIntegrand M (u₁ s₀) * u₁') * v₁ s₀ -
          case1Hold1 M x₀ x₁ (u₁ s₀) * v₁') / (v₁ s₀) ^ 2) s₀ := by
    simp only [case1Time1_def]
    exact ht_u.fun_add hdiv
  have heq := hτ₁.unique (hdh₁.congr_of_eventuallyEq htime₁)
  rw [accelDistIntegrand_eq_mul] at heq
  have hmul := congrArg (fun z ↦ (v₁ s₀) ^ 2 * z) heq
  field_simp [hv₁.ne'] at hmul
  linarith

/-- Differentiating the second-section time constraint $\tau_2(U_1(s), U_2(s), V_2(s)) =
h_2(s) - h_1(s)$ yields $\xi_2 V_2'(s) = V_2^2 (h_1'(s) - h_2'(s)) - V_2 (V_2 - U_1) t_a'(U_1)
U_1'(s) - V_2 (V_2 - U_2) (|t_c'(U_2)| - |t_b'(U_2)|) U_2'(s)$. -/
theorem case1Time2_deriv_rel (M : TrainPerformance) (x₁ x₂ : ℝ) {u₁ u₂ v₂ h₁ h₂ : ℝ → ℝ}
    {u₁' u₂' v₂' h₁' h₂' s₀ : ℝ} (hu₁ : 0 < u₁ s₀) (hu₁_sup : u₁ s₀ < M.vSup)
    (hu₂ : 0 < u₂ s₀) (hv₂ : 0 < v₂ s₀) (hv₂_sup : v₂ s₀ < M.vSup)
    (hdu₁ : HasDerivAt u₁ u₁' s₀) (hdu₂ : HasDerivAt u₂ u₂' s₀) (hdv₂ : HasDerivAt v₂ v₂' s₀)
    (hdh₁ : HasDerivAt h₁ h₁' s₀) (hdh₂ : HasDerivAt h₂ h₂' s₀)
    (htime₂ : ∀ᶠ s in nhds s₀, case1Time2 M x₁ x₂ (u₁ s) (u₂ s) (v₂ s) = h₂ s - h₁ s) :
    case1Hold2 M x₁ x₂ (u₁ s₀) (u₂ s₀) (v₂ s₀) * v₂' =
      (v₂ s₀) ^ 2 * (h₁' - h₂') -
        v₂ s₀ * (v₂ s₀ - u₁ s₀) * accelTimeIntegrand M (u₁ s₀) * u₁' -
        v₂ s₀ * (v₂ s₀ - u₂ s₀) *
          (coastTimeIntegrand M.toTrainResistance (u₂ s₀) - brakeTimeIntegrand M (u₂ s₀)) *
          u₂' := by
  have had := hasDerivAt_integral_endpoints isOpen_Ioo ⟨hu₁, hu₁_sup⟩ isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelDistIntegrand M hu₁.le hv₂.le hu₁_sup hv₂_sup) hdu₁ hdv₂
  have hat := hasDerivAt_integral_endpoints isOpen_Ioo ⟨hu₁, hu₁_sup⟩ isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
    ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelTimeIntegrand M hu₁.le hv₂.le hu₁_sup hv₂_sup) hdu₁ hdv₂
  have hcd := hasDerivAt_integral_endpoints isOpen_Ioi hu₂ isOpen_Ioi hv₂
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu₂ hv₂) hdu₂ hdv₂
  have hct := hasDerivAt_integral_endpoints isOpen_Ioi hu₂ isOpen_Ioi hv₂
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu₂ hv₂) hdu₂ hdv₂
  have hbd := (hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeDistIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeDistIntegrand M le_rfl hu₂.le)).comp s₀ hdu₂
  have hbt := (hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeTimeIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeTimeIntegrand M le_rfl hu₂.le)).comp s₀ hdu₂
  have hh₂ : HasDerivAt (fun s ↦ case1Hold2 M x₁ x₂ (u₁ s) (u₂ s) (v₂ s))
      (-(accelDistIntegrand M (v₂ s₀) + coastDistIntegrand M.toTrainResistance (v₂ s₀)) * v₂' +
        accelDistIntegrand M (u₁ s₀) * u₁' +
        (coastDistIntegrand M.toTrainResistance (u₂ s₀) - brakeDistIntegrand M (u₂ s₀)) * u₂')
      s₀ := by
    simp only [case1Hold2_def]
    have h1 := (((hasDerivAt_const s₀ (x₂ - x₁)).fun_sub had).fun_sub hcd).fun_sub hbd
    exact h1.congr_deriv (by ring)
  have hτ₂ : HasDerivAt (fun s ↦ case1Time2 M x₁ x₂ (u₁ s) (u₂ s) (v₂ s))
      ((accelTimeIntegrand M (v₂ s₀) * v₂' - accelTimeIntegrand M (u₁ s₀) * u₁') +
        (coastTimeIntegrand M.toTrainResistance (v₂ s₀) * v₂' -
          coastTimeIntegrand M.toTrainResistance (u₂ s₀) * u₂') +
        brakeTimeIntegrand M (u₂ s₀) * u₂' +
        ((-(accelDistIntegrand M (v₂ s₀) + coastDistIntegrand M.toTrainResistance (v₂ s₀)) * v₂' +
          accelDistIntegrand M (u₁ s₀) * u₁' +
          (coastDistIntegrand M.toTrainResistance (u₂ s₀) - brakeDistIntegrand M (u₂ s₀)) * u₂') *
            v₂ s₀ -
          case1Hold2 M x₁ x₂ (u₁ s₀) (u₂ s₀) (v₂ s₀) * v₂') / (v₂ s₀) ^ 2) s₀ := by
    simp only [case1Time2_def]
    exact ((hat.fun_add hct).fun_add hbt).fun_add (hh₂.fun_div hdv₂ hv₂.ne')
  have heq := hτ₂.unique ((hdh₂.fun_sub hdh₁).congr_of_eventuallyEq htime₂)
  rw [accelDistIntegrand_eq_mul, coastDistIntegrand_eq_mul, accelDistIntegrand_eq_mul,
    coastDistIntegrand_eq_mul, brakeDistIntegrand_eq_mul] at heq
  have hmul := congrArg (fun z ↦ (v₂ s₀) ^ 2 * z) heq
  field_simp [hv₂.ne'] at hmul
  linarith

/-- General one-dimensional chain-rule derivative of `case1Cost` along any differentiable
parameter family satisfying the first- and second-section time constraints:
$dJ / ds = (\psi(V_2) - \psi(V_1)) h_1'(s) - \psi(V_2) h_2'(s)$. -/
theorem hasDerivAt_case1Cost_param (M : TrainPerformance) (x₀ x₁ x₂ : ℝ)
    {v₁ v₂ h₁ h₂ : ℝ → ℝ} {v₁' v₂' h₁' h₂' s₀ : ℝ}
    (hv₁ : 0 < v₁ s₀) (hv₂ : 0 < v₂ s₀) (hv₂_sup : v₂ s₀ < M.vSup) (hvv : v₁ s₀ ≠ v₂ s₀)
    (hu₁_sup : M.switchingSpeed (v₁ s₀) (v₂ s₀) < M.vSup)
    (hdv₁ : HasDerivAt v₁ v₁' s₀) (hdv₂ : HasDerivAt v₂ v₂' s₀)
    (hdu₁ : DifferentiableAt ℝ (fun s ↦ M.switchingSpeed (v₁ s) (v₂ s)) s₀)
    (hdu₂ : DifferentiableAt ℝ (fun s ↦ M.brakingSpeed (v₂ s)) s₀)
    (hdh₁ : HasDerivAt h₁ h₁' s₀) (hdh₂ : HasDerivAt h₂ h₂' s₀)
    (htime₁ : ∀ᶠ s in nhds s₀,
      case1Time1 M x₀ x₁ (M.switchingSpeed (v₁ s) (v₂ s)) (v₁ s) = h₁ s)
    (htime₂ : ∀ᶠ s in nhds s₀,
      case1Time2 M x₁ x₂ (M.switchingSpeed (v₁ s) (v₂ s)) (M.brakingSpeed (v₂ s)) (v₂ s) =
        h₂ s - h₁ s) :
    HasDerivAt (fun s ↦ case1Cost M x₀ x₁ x₂ (M.switchingSpeed (v₁ s) (v₂ s))
        (M.brakingSpeed (v₂ s)) (v₁ s) (v₂ s))
      ((M.psi (v₂ s₀) - M.psi (v₁ s₀)) * h₁' - M.psi (v₂ s₀) * h₂') s₀ := by
  let u₁ : ℝ → ℝ := fun s ↦ M.switchingSpeed (v₁ s) (v₂ s)
  let u₂ : ℝ → ℝ := fun s ↦ M.brakingSpeed (v₂ s)
  have hu₁ : 0 < u₁ s₀ := M.switchingSpeed_pos hv₁.le hv₂.le hvv
  have hu₂ : 0 < u₂ s₀ := M.brakingSpeed_pos hv₂
  have hrel₁ := case1Time1_deriv_rel M x₀ x₁ hu₁ hu₁_sup hv₁ hdu₁.hasDerivAt hdv₁ hdh₁ htime₁
  have hrel₂ := case1Time2_deriv_rel M x₁ x₂ hu₁ hu₁_sup hu₂ hv₂ hv₂_sup
    hdu₁.hasDerivAt hdu₂.hasDerivAt hdv₂ hdh₁ hdh₂ htime₂
  have hac := ((hasDerivAt_accel_upper M le_rfl M.vSup_pos hv₂ hv₂_sup).2.2).comp s₀ hdv₂
  have had_u :=
    ((hasDerivAt_accel_upper M le_rfl M.vSup_pos hu₁ hu₁_sup).1).comp s₀ hdu₁.hasDerivAt
  have had_2 := hasDerivAt_integral_endpoints isOpen_Ioo ⟨hu₁, hu₁_sup⟩ isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelDistIntegrand M hu₁.le hv₂.le hu₁_sup hv₂_sup) hdu₁.hasDerivAt hdv₂
  have hcd := hasDerivAt_integral_endpoints isOpen_Ioi hu₂ isOpen_Ioi hv₂
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu₂ hv₂) hdu₂.hasDerivAt hdv₂
  have hbd := (hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeDistIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeDistIntegrand M le_rfl hu₂.le)).comp s₀ hdu₂.hasDerivAt
  have hh₁ : HasDerivAt (fun s ↦ case1Hold1 M x₀ x₁ (u₁ s))
      (-accelDistIntegrand M (u₁ s₀) * deriv u₁ s₀) s₀ := by
    simp only [case1Hold1_def]
    exact ((hasDerivAt_const s₀ (x₁ - x₀)).fun_sub had_u).congr_deriv (by ring)
  have hh₂ : HasDerivAt (fun s ↦ case1Hold2 M x₁ x₂ (u₁ s) (u₂ s) (v₂ s))
      (-(accelDistIntegrand M (v₂ s₀) + coastDistIntegrand M.toTrainResistance (v₂ s₀)) * v₂' +
        accelDistIntegrand M (u₁ s₀) * deriv u₁ s₀ +
        (coastDistIntegrand M.toTrainResistance (u₂ s₀) - brakeDistIntegrand M (u₂ s₀)) *
          deriv u₂ s₀) s₀ := by
    simp only [case1Hold2_def]
    have h1 := (((hasDerivAt_const s₀ (x₂ - x₁)).fun_sub had_2).fun_sub hcd).fun_sub hbd
    exact h1.congr_deriv (by ring)
  have hr₁ := ((M.differentiableOn_resistance (v₁ s₀) hv₁.le).hasDerivAt).comp s₀ hdv₁
  have hr₂ := ((M.differentiableOn_resistance (v₂ s₀) hv₂.le).hasDerivAt).comp s₀ hdv₂
  have hJ : HasDerivAt (fun s ↦ case1Cost M x₀ x₁ x₂ (u₁ s) (u₂ s) (v₁ s) (v₂ s))
      (accelCostIntegrand M (v₂ s₀) * v₂' +
        (deriv M.resistance (v₁ s₀) * v₁' * case1Hold1 M x₀ x₁ (u₁ s₀) +
          M.resistance (v₁ s₀) * (-accelDistIntegrand M (u₁ s₀) * deriv u₁ s₀)) +
        (deriv M.resistance (v₂ s₀) * v₂' * case1Hold2 M x₁ x₂ (u₁ s₀) (u₂ s₀) (v₂ s₀) +
          M.resistance (v₂ s₀) *
            (-(accelDistIntegrand M (v₂ s₀) + coastDistIntegrand M.toTrainResistance (v₂ s₀)) *
                v₂' +
              accelDistIntegrand M (u₁ s₀) * deriv u₁ s₀ +
              (coastDistIntegrand M.toTrainResistance (u₂ s₀) - brakeDistIntegrand M (u₂ s₀)) *
                deriv u₂ s₀))) s₀ := by
    simp only [case1Cost_def]
    exact (hac.fun_add (hr₁.fun_mul hh₁)).fun_add (hr₂.fun_mul hh₂)
  refine hJ.congr_deriv ?_
  have hcancel_v₂ : accelCostIntegrand M (v₂ s₀) -
      M.resistance (v₂ s₀) *
        (accelDistIntegrand M (v₂ s₀) + coastDistIntegrand M.toTrainResistance (v₂ s₀)) = 0 := by
    have hr : M.resistance (v₂ s₀) ≠ 0 := (M.resistance_pos hv₂).ne'
    have hHr : M.tractionBound (v₂ s₀) - M.resistance (v₂ s₀) ≠ 0 :=
      (M.tractionBound_sub_resistance_pos hv₂.le hv₂_sup).ne'
    simp only [accelCostIntegrand_def, accelDistIntegrand_def, coastDistIntegrand_def]
    field_simp
    ring
  have hsub₁ : deriv M.resistance (v₁ s₀) * v₁' * case1Hold1 M x₀ x₁ (u₁ s₀) =
      -M.psi (v₁ s₀) * h₁' +
        (M.psi (v₁ s₀) - M.psi (v₁ s₀) * (u₁ s₀ / v₁ s₀)) * accelTimeIntegrand M (u₁ s₀) *
          deriv u₁ s₀ := by
    have h1 := congrArg (fun z ↦ deriv M.resistance (v₁ s₀) * z) hrel₁
    have hpsi : deriv M.resistance (v₁ s₀) * (v₁ s₀) ^ 2 = M.psi (v₁ s₀) := by
      rw [TrainResistance.psi_def]; ring
    have hpsi' : deriv M.resistance (v₁ s₀) * (v₁ s₀ * (v₁ s₀ - u₁ s₀)) =
        M.psi (v₁ s₀) - M.psi (v₁ s₀) * (u₁ s₀ / v₁ s₀) := by
      rw [TrainResistance.psi_def]
      field_simp [hv₁.ne']
    calc deriv M.resistance (v₁ s₀) * v₁' * case1Hold1 M x₀ x₁ (u₁ s₀)
        = deriv M.resistance (v₁ s₀) * (case1Hold1 M x₀ x₁ (u₁ s₀) * v₁') := by ring
      _ = -(deriv M.resistance (v₁ s₀) * (v₁ s₀) ^ 2) * h₁' +
            deriv M.resistance (v₁ s₀) * (v₁ s₀ * (v₁ s₀ - u₁ s₀)) *
              accelTimeIntegrand M (u₁ s₀) * deriv u₁ s₀ := by rw [h1]; ring
      _ = _ := by rw [hpsi, hpsi']
  have hsub₂ : deriv M.resistance (v₂ s₀) * v₂' * case1Hold2 M x₁ x₂ (u₁ s₀) (u₂ s₀) (v₂ s₀) =
      M.psi (v₂ s₀) * (h₁' - h₂') -
        (M.psi (v₂ s₀) - M.psi (v₂ s₀) * (u₁ s₀ / v₂ s₀)) * accelTimeIntegrand M (u₁ s₀) *
          deriv u₁ s₀ -
        (M.psi (v₂ s₀) - M.psi (v₂ s₀) * (u₂ s₀ / v₂ s₀)) *
          (coastTimeIntegrand M.toTrainResistance (u₂ s₀) - brakeTimeIntegrand M (u₂ s₀)) *
          deriv u₂ s₀ := by
    have h2 := congrArg (fun z ↦ deriv M.resistance (v₂ s₀) * z) hrel₂
    have hpsi : deriv M.resistance (v₂ s₀) * (v₂ s₀) ^ 2 = M.psi (v₂ s₀) := by
      rw [TrainResistance.psi_def]; ring
    have hpsiu₁ : deriv M.resistance (v₂ s₀) * (v₂ s₀ * (v₂ s₀ - u₁ s₀)) =
        M.psi (v₂ s₀) - M.psi (v₂ s₀) * (u₁ s₀ / v₂ s₀) := by
      rw [TrainResistance.psi_def]
      field_simp [hv₂.ne']
    have hpsiu₂ : deriv M.resistance (v₂ s₀) * (v₂ s₀ * (v₂ s₀ - u₂ s₀)) =
        M.psi (v₂ s₀) - M.psi (v₂ s₀) * (u₂ s₀ / v₂ s₀) := by
      rw [TrainResistance.psi_def]
      field_simp [hv₂.ne']
    calc deriv M.resistance (v₂ s₀) * v₂' * case1Hold2 M x₁ x₂ (u₁ s₀) (u₂ s₀) (v₂ s₀)
        = deriv M.resistance (v₂ s₀) * (case1Hold2 M x₁ x₂ (u₁ s₀) (u₂ s₀) (v₂ s₀) * v₂') := by
          ring
      _ = (deriv M.resistance (v₂ s₀) * (v₂ s₀) ^ 2) * (h₁' - h₂') -
            deriv M.resistance (v₂ s₀) * (v₂ s₀ * (v₂ s₀ - u₁ s₀)) *
              accelTimeIntegrand M (u₁ s₀) * deriv u₁ s₀ -
            deriv M.resistance (v₂ s₀) * (v₂ s₀ * (v₂ s₀ - u₂ s₀)) *
              (coastTimeIntegrand M.toTrainResistance (u₂ s₀) - brakeTimeIntegrand M (u₂ s₀)) *
              deriv u₂ s₀ := by rw [h2]; ring
      _ = _ := by rw [hpsi, hpsiu₁, hpsiu₂]
  have hphi₁ := M.phi_add_psi hv₁.le
  have hphi₂ := M.phi_add_psi hv₂.le
  rw [TrainResistance.phi_def] at hphi₁ hphi₂
  have hcan_u₁ :
      M.psi (v₁ s₀) - M.psi (v₁ s₀) * (u₁ s₀ / v₁ s₀) -
        (M.psi (v₂ s₀) - M.psi (v₂ s₀) * (u₁ s₀ / v₂ s₀)) +
        (M.resistance (v₂ s₀) - M.resistance (v₁ s₀)) * u₁ s₀ = 0 := by
    have hc1 := M.switchingSpeed_linear_cancel hv₁.le hv₂.le
    change (M.phiDeriv (v₂ s₀) - M.phiDeriv (v₁ s₀)) * u₁ s₀ +
      M.psi (v₁ s₀) - M.psi (v₂ s₀) = 0 at hc1
    have hmul : v₁ s₀ * v₂ s₀ *
        (M.psi (v₁ s₀) - M.psi (v₁ s₀) * (u₁ s₀ / v₁ s₀) -
          (M.psi (v₂ s₀) - M.psi (v₂ s₀) * (u₁ s₀ / v₂ s₀)) +
          (M.resistance (v₂ s₀) - M.resistance (v₁ s₀)) * u₁ s₀) = 0 := by
      field_simp [hv₁.ne', hv₂.ne']
      linear_combination v₁ s₀ * v₂ s₀ * hc1 - u₁ s₀ * v₂ s₀ * hphi₁ + u₁ s₀ * v₁ s₀ * hphi₂
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hv₁.ne' hv₂.ne')
  have hcan_u₂ :
      -(M.psi (v₂ s₀) - M.psi (v₂ s₀) * (u₂ s₀ / v₂ s₀)) + M.resistance (v₂ s₀) * u₂ s₀ = 0 := by
    have hc2 := M.phiDeriv_mul_brakingSpeed_sub_psi hv₂
    change M.phiDeriv (v₂ s₀) * u₂ s₀ - M.psi (v₂ s₀) = 0 at hc2
    have hmul : v₂ s₀ *
        (-(M.psi (v₂ s₀) - M.psi (v₂ s₀) * (u₂ s₀ / v₂ s₀)) + M.resistance (v₂ s₀) * u₂ s₀) =
        0 := by
      field_simp [hv₂.ne']
      linear_combination v₂ s₀ * hc2 + u₂ s₀ * hphi₂
    exact (mul_eq_zero.mp hmul).resolve_left hv₂.ne'
  rw [hsub₁, hsub₂]
  rw [accelDistIntegrand_eq_mul M (u₁ s₀),
    coastDistIntegrand_eq_mul M.toTrainResistance (u₂ s₀),
    brakeDistIntegrand_eq_mul M (u₂ s₀)]
  linear_combination v₂' * hcancel_v₂ +
    accelTimeIntegrand M (u₁ s₀) * deriv u₁ s₀ * hcan_u₁ +
    (coastTimeIntegrand M.toTrainResistance (u₂ s₀) - brakeTimeIntegrand M (u₂ s₀)) *
      deriv u₂ s₀ * hcan_u₂

/-- Partial derivative of `case1Cost` with respect to $h_1$ with $h_2$ held fixed:
$\partial J / \partial h_1 = \psi(V_2) - \psi(V_1)$. -/
theorem hasDerivAt_case1Cost_h₁ (M : TrainPerformance) (x₀ x₁ x₂ h₂₀ : ℝ)
    {v₁ v₂ : ℝ → ℝ} {v₁' v₂' h₁₀ : ℝ}
    (hv₁ : 0 < v₁ h₁₀) (hv₂ : 0 < v₂ h₁₀) (hv₂_sup : v₂ h₁₀ < M.vSup) (hvv : v₁ h₁₀ ≠ v₂ h₁₀)
    (hu₁_sup : M.switchingSpeed (v₁ h₁₀) (v₂ h₁₀) < M.vSup)
    (hdv₁ : HasDerivAt v₁ v₁' h₁₀) (hdv₂ : HasDerivAt v₂ v₂' h₁₀)
    (hdu₁ : DifferentiableAt ℝ (fun h₁ ↦ M.switchingSpeed (v₁ h₁) (v₂ h₁)) h₁₀)
    (hdu₂ : DifferentiableAt ℝ (fun h₁ ↦ M.brakingSpeed (v₂ h₁)) h₁₀)
    (htime₁ : ∀ᶠ h₁ in nhds h₁₀,
      case1Time1 M x₀ x₁ (M.switchingSpeed (v₁ h₁) (v₂ h₁)) (v₁ h₁) = h₁)
    (htime₂ : ∀ᶠ h₁ in nhds h₁₀,
      case1Time2 M x₁ x₂ (M.switchingSpeed (v₁ h₁) (v₂ h₁)) (M.brakingSpeed (v₂ h₁)) (v₂ h₁) =
        h₂₀ - h₁) :
    HasDerivAt (fun h₁ ↦ case1Cost M x₀ x₁ x₂ (M.switchingSpeed (v₁ h₁) (v₂ h₁))
        (M.brakingSpeed (v₂ h₁)) (v₁ h₁) (v₂ h₁))
      (M.psi (v₂ h₁₀) - M.psi (v₁ h₁₀)) h₁₀ := by
  have hg := hasDerivAt_case1Cost_param M x₀ x₁ x₂ hv₁ hv₂ hv₂_sup hvv hu₁_sup
    hdv₁ hdv₂ hdu₁ hdu₂ (hasDerivAt_id' h₁₀) (hasDerivAt_const h₁₀ h₂₀) htime₁ htime₂
  simpa using hg

/-- Partial derivative of `case1Cost` with respect to $h_2$ with $h_1$ held fixed:
$\partial J / \partial h_2 = -\psi(V_2)$. -/
theorem hasDerivAt_case1Cost_h₂ (M : TrainPerformance) (x₀ x₁ x₂ h₁₀ : ℝ)
    {v₁ v₂ : ℝ → ℝ} {v₁' v₂' h₂₀ : ℝ}
    (hv₁ : 0 < v₁ h₂₀) (hv₂ : 0 < v₂ h₂₀) (hv₂_sup : v₂ h₂₀ < M.vSup) (hvv : v₁ h₂₀ ≠ v₂ h₂₀)
    (hu₁_sup : M.switchingSpeed (v₁ h₂₀) (v₂ h₂₀) < M.vSup)
    (hdv₁ : HasDerivAt v₁ v₁' h₂₀) (hdv₂ : HasDerivAt v₂ v₂' h₂₀)
    (hdu₁ : DifferentiableAt ℝ (fun h₂ ↦ M.switchingSpeed (v₁ h₂) (v₂ h₂)) h₂₀)
    (hdu₂ : DifferentiableAt ℝ (fun h₂ ↦ M.brakingSpeed (v₂ h₂)) h₂₀)
    (htime₁ : ∀ᶠ h₂ in nhds h₂₀,
      case1Time1 M x₀ x₁ (M.switchingSpeed (v₁ h₂) (v₂ h₂)) (v₁ h₂) = h₁₀)
    (htime₂ : ∀ᶠ h₂ in nhds h₂₀,
      case1Time2 M x₁ x₂ (M.switchingSpeed (v₁ h₂) (v₂ h₂)) (M.brakingSpeed (v₂ h₂)) (v₂ h₂) =
        h₂ - h₁₀) :
    HasDerivAt (fun h₂ ↦ case1Cost M x₀ x₁ x₂ (M.switchingSpeed (v₁ h₂) (v₂ h₂))
        (M.brakingSpeed (v₂ h₂)) (v₁ h₂) (v₂ h₂))
      (-M.psi (v₂ h₂₀)) h₂₀ := by
  have hg := hasDerivAt_case1Cost_param M x₀ x₁ x₂ hv₁ hv₂ hv₂_sup hvv hu₁_sup
    hdv₁ hdv₂ hdu₁ hdu₂ (hasDerivAt_const h₂₀ h₁₀) (hasDerivAt_id' h₂₀) htime₁ htime₂
  simpa using hg

/-- Elimination identity for the second-section peak-speed tractive cost derivative in the
rapid-transit second-section setting. -/
theorem case2_accelCost_elim (M : TrainPerformance) (x₁ x₂ : ℝ)
    {u₁ u₂ v₂ h₁ h₂ : ℝ → ℝ} {u₁' u₂' v₂' h₁' h₂' s₀ : ℝ}
    (hu₁ : 0 < u₁ s₀) (hu₁_sup : u₁ s₀ < M.vSup)
    (hu₂ : 0 < u₂ s₀) (hu₂_lt : u₂ s₀ < v₂ s₀) (hv₂_sup : v₂ s₀ < M.vSup)
    (hdu₁ : HasDerivAt u₁ u₁' s₀) (hdu₂ : HasDerivAt u₂ u₂' s₀) (hdv₂ : HasDerivAt v₂ v₂' s₀)
    (hdh₁ : HasDerivAt h₁ h₁' s₀) (hdh₂ : HasDerivAt h₂ h₂' s₀)
    (hdist₂ : ∀ᶠ s in nhds s₀, case1Hold2 M x₁ x₂ (u₁ s) (u₂ s) (v₂ s) = 0)
    (htime₂ : ∀ᶠ s in nhds s₀, case2Time2 M (u₁ s) (u₂ s) (v₂ s) = h₂ s - h₁ s) :
    accelCostIntegrand M (v₂ s₀) * v₂' =
      (M.phi (v₂ s₀) * u₂ s₀ / (v₂ s₀ - u₂ s₀)) * (h₁' - h₂') +
        (M.phi (v₂ s₀) * (u₁ s₀ - u₂ s₀) / (v₂ s₀ - u₂ s₀)) *
          accelTimeIntegrand M (u₁ s₀) * u₁' := by
  have hv₂ : 0 < v₂ s₀ := hu₂.trans hu₂_lt
  have had := hasDerivAt_integral_endpoints isOpen_Ioo ⟨hu₁, hu₁_sup⟩ isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelDistIntegrand M hu₁.le hv₂.le hu₁_sup hv₂_sup) hdu₁ hdv₂
  have hat := hasDerivAt_integral_endpoints isOpen_Ioo ⟨hu₁, hu₁_sup⟩ isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
    ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelTimeIntegrand M hu₁.le hv₂.le hu₁_sup hv₂_sup) hdu₁ hdv₂
  have hcd := hasDerivAt_integral_endpoints isOpen_Ioi hu₂ isOpen_Ioi hv₂
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu₂ hv₂) hdu₂ hdv₂
  have hct := hasDerivAt_integral_endpoints isOpen_Ioi hu₂ isOpen_Ioi hv₂
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu₂ hv₂) hdu₂ hdv₂
  have hbd := (hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeDistIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeDistIntegrand M le_rfl hu₂.le)).comp s₀ hdu₂
  have hbt := (hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeTimeIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeTimeIntegrand M le_rfl hu₂.le)).comp s₀ hdu₂
  have hh₂ : HasDerivAt (fun s ↦ case1Hold2 M x₁ x₂ (u₁ s) (u₂ s) (v₂ s))
      (-(accelDistIntegrand M (v₂ s₀) + coastDistIntegrand M.toTrainResistance (v₂ s₀)) * v₂' +
        accelDistIntegrand M (u₁ s₀) * u₁' +
        (coastDistIntegrand M.toTrainResistance (u₂ s₀) - brakeDistIntegrand M (u₂ s₀)) * u₂')
      s₀ := by
    simp only [case1Hold2_def]
    have h1 := (((hasDerivAt_const s₀ (x₂ - x₁)).fun_sub had).fun_sub hcd).fun_sub hbd
    exact h1.congr_deriv (by ring)
  have hτ₂ : HasDerivAt (fun s ↦ case2Time2 M (u₁ s) (u₂ s) (v₂ s))
      ((accelTimeIntegrand M (v₂ s₀) + coastTimeIntegrand M.toTrainResistance (v₂ s₀)) * v₂' -
        accelTimeIntegrand M (u₁ s₀) * u₁' -
        (coastTimeIntegrand M.toTrainResistance (u₂ s₀) - brakeTimeIntegrand M (u₂ s₀)) * u₂')
      s₀ := by
    simp only [case2Time2_def]
    have h1 := (hat.fun_add hct).fun_add hbt
    exact h1.congr_deriv (by ring)
  have hd_zero := hh₂.unique ((hasDerivAt_const s₀ 0).congr_of_eventuallyEq hdist₂)
  have ht_diff := hτ₂.unique ((hdh₂.fun_sub hdh₁).congr_of_eventuallyEq htime₂)
  rw [accelDistIntegrand_eq_mul, coastDistIntegrand_eq_mul, accelDistIntegrand_eq_mul,
    coastDistIntegrand_eq_mul, brakeDistIntegrand_eq_mul] at hd_zero
  have hcomb :
      (v₂ s₀ - u₂ s₀) *
          (accelTimeIntegrand M (v₂ s₀) + coastTimeIntegrand M.toTrainResistance (v₂ s₀)) * v₂' +
        (u₂ s₀ - u₁ s₀) * accelTimeIntegrand M (u₁ s₀) * u₁' = u₂ s₀ * (h₁' - h₂') := by
    linear_combination -hd_zero - u₂ s₀ * ht_diff
  have hr : M.resistance (v₂ s₀) ≠ 0 := (M.resistance_pos hv₂).ne'
  have hHr : M.tractionBound (v₂ s₀) - M.resistance (v₂ s₀) ≠ 0 :=
    (M.tractionBound_sub_resistance_pos hv₂.le hv₂_sup).ne'
  have hvu : v₂ s₀ - u₂ s₀ ≠ 0 := (sub_pos.mpr hu₂_lt).ne'
  have hfac : accelCostIntegrand M (v₂ s₀) =
      M.phi (v₂ s₀) *
        (accelTimeIntegrand M (v₂ s₀) + coastTimeIntegrand M.toTrainResistance (v₂ s₀)) := by
    simp only [accelCostIntegrand_def, accelTimeIntegrand_def, coastTimeIntegrand_def,
      TrainResistance.phi_def]
    field_simp
    ring
  calc accelCostIntegrand M (v₂ s₀) * v₂'
      = (M.phi (v₂ s₀) / (v₂ s₀ - u₂ s₀)) *
          ((v₂ s₀ - u₂ s₀) *
            (accelTimeIntegrand M (v₂ s₀) + coastTimeIntegrand M.toTrainResistance (v₂ s₀)) *
            v₂') := by rw [hfac]; field_simp [hvu]
    _ = (M.phi (v₂ s₀) / (v₂ s₀ - u₂ s₀)) *
          (u₂ s₀ * (h₁' - h₂') - (u₂ s₀ - u₁ s₀) * accelTimeIntegrand M (u₁ s₀) * u₁') := by
        rw [eq_sub_iff_add_eq.mpr hcomb]
    _ = (M.phi (v₂ s₀) * u₂ s₀ / (v₂ s₀ - u₂ s₀)) * (h₁' - h₂') +
          (M.phi (v₂ s₀) * (u₁ s₀ - u₂ s₀) / (v₂ s₀ - u₂ s₀)) *
            accelTimeIntegrand M (u₁ s₀) * u₁' := by ring

/-- Specialization of `case2_accelCost_elim` to varying $h_1$ with $h_2$ held fixed. -/
theorem case2_accelCost_elim_h₁ (M : TrainPerformance) (x₁ x₂ h₂₀ : ℝ)
    {u₁ u₂ v₂ : ℝ → ℝ} {u₁' u₂' v₂' h₁₀ : ℝ}
    (hu₁ : 0 < u₁ h₁₀) (hu₁_sup : u₁ h₁₀ < M.vSup)
    (hu₂ : 0 < u₂ h₁₀) (hu₂_lt : u₂ h₁₀ < v₂ h₁₀) (hv₂_sup : v₂ h₁₀ < M.vSup)
    (hdu₁ : HasDerivAt u₁ u₁' h₁₀) (hdu₂ : HasDerivAt u₂ u₂' h₁₀) (hdv₂ : HasDerivAt v₂ v₂' h₁₀)
    (hdist₂ : ∀ᶠ h₁ in nhds h₁₀, case1Hold2 M x₁ x₂ (u₁ h₁) (u₂ h₁) (v₂ h₁) = 0)
    (htime₂ : ∀ᶠ h₁ in nhds h₁₀, case2Time2 M (u₁ h₁) (u₂ h₁) (v₂ h₁) = h₂₀ - h₁) :
    accelCostIntegrand M (v₂ h₁₀) * v₂' =
      M.phi (v₂ h₁₀) * u₂ h₁₀ / (v₂ h₁₀ - u₂ h₁₀) +
        (M.phi (v₂ h₁₀) * (u₁ h₁₀ - u₂ h₁₀) / (v₂ h₁₀ - u₂ h₁₀)) *
          accelTimeIntegrand M (u₁ h₁₀) * u₁' := by
  have he := case2_accelCost_elim M x₁ x₂ hu₁ hu₁_sup hu₂ hu₂_lt hv₂_sup hdu₁ hdu₂ hdv₂
    (hasDerivAt_id' h₁₀) (hasDerivAt_const h₁₀ h₂₀) hdist₂ htime₂
  simpa using he

/-- Specialization of `case2_accelCost_elim` to varying $h_2$ with $h_1$ held fixed. -/
theorem case2_accelCost_elim_h₂ (M : TrainPerformance) (x₁ x₂ h₁₀ : ℝ)
    {u₁ u₂ v₂ : ℝ → ℝ} {u₁' u₂' v₂' h₂₀ : ℝ}
    (hu₁ : 0 < u₁ h₂₀) (hu₁_sup : u₁ h₂₀ < M.vSup)
    (hu₂ : 0 < u₂ h₂₀) (hu₂_lt : u₂ h₂₀ < v₂ h₂₀) (hv₂_sup : v₂ h₂₀ < M.vSup)
    (hdu₁ : HasDerivAt u₁ u₁' h₂₀) (hdu₂ : HasDerivAt u₂ u₂' h₂₀) (hdv₂ : HasDerivAt v₂ v₂' h₂₀)
    (hdist₂ : ∀ᶠ h₂ in nhds h₂₀, case1Hold2 M x₁ x₂ (u₁ h₂) (u₂ h₂) (v₂ h₂) = 0)
    (htime₂ : ∀ᶠ h₂ in nhds h₂₀, case2Time2 M (u₁ h₂) (u₂ h₂) (v₂ h₂) = h₂ - h₁₀) :
    accelCostIntegrand M (v₂ h₂₀) * v₂' =
      -(M.phi (v₂ h₂₀) * u₂ h₂₀ / (v₂ h₂₀ - u₂ h₂₀)) +
        (M.phi (v₂ h₂₀) * (u₁ h₂₀ - u₂ h₂₀) / (v₂ h₂₀ - u₂ h₂₀)) *
          accelTimeIntegrand M (u₁ h₂₀) * u₁' := by
  have he := case2_accelCost_elim M x₁ x₂ hu₁ hu₁_sup hu₂ hu₂_lt hv₂_sup hdu₁ hdu₂ hdv₂
    (hasDerivAt_const h₂₀ h₁₀) (hasDerivAt_id' h₂₀) hdist₂ htime₂
  simpa using he

/-- General one-dimensional chain-rule derivative of `case2Cost` along any differentiable
parameter family satisfying the second-section zero-hold distance constraint and both section time
constraints:
$dJ / ds = (\varphi(V_2) U_2 / (V_2 - U_2) - \psi(V_1)) h_1'(s) -
(\varphi(V_2) U_2 / (V_2 - U_2)) h_2'(s)$. -/
theorem hasDerivAt_case2Cost_param (M : TrainPerformance) (x₀ x₁ x₂ : ℝ)
    {u₂ v₁ v₂ h₁ h₂ : ℝ → ℝ} {u₂' v₁' v₂' h₁' h₂' s₀ : ℝ}
    (hv₁ : 0 < v₁ s₀) (hv₁_lt : v₁ s₀ < v₂ s₀) (hv₂_sup : v₂ s₀ < M.vSup)
    (hu₂_lo : M.brakingSpeed (v₂ s₀) ≤ u₂ s₀) (hu₂_lt : u₂ s₀ < v₂ s₀)
    (hu₁_sup : M.rapidSwitchingSpeed (u₂ s₀) (v₁ s₀) (v₂ s₀) < M.vSup)
    (hdu₂ : HasDerivAt u₂ u₂' s₀) (hdv₁ : HasDerivAt v₁ v₁' s₀) (hdv₂ : HasDerivAt v₂ v₂' s₀)
    (hdu₁ : DifferentiableAt ℝ (fun s ↦ M.rapidSwitchingSpeed (u₂ s) (v₁ s) (v₂ s)) s₀)
    (hdh₁ : HasDerivAt h₁ h₁' s₀) (hdh₂ : HasDerivAt h₂ h₂' s₀)
    (hdist₂ : ∀ᶠ s in nhds s₀,
      case1Hold2 M x₁ x₂ (M.rapidSwitchingSpeed (u₂ s) (v₁ s) (v₂ s)) (u₂ s) (v₂ s) = 0)
    (htime₁ : ∀ᶠ s in nhds s₀,
      case1Time1 M x₀ x₁ (M.rapidSwitchingSpeed (u₂ s) (v₁ s) (v₂ s)) (v₁ s) = h₁ s)
    (htime₂ : ∀ᶠ s in nhds s₀,
      case2Time2 M (M.rapidSwitchingSpeed (u₂ s) (v₁ s) (v₂ s)) (u₂ s) (v₂ s) = h₂ s - h₁ s) :
    HasDerivAt (fun s ↦ case2Cost M x₀ x₁
        (M.rapidSwitchingSpeed (u₂ s) (v₁ s) (v₂ s)) (v₁ s) (v₂ s))
      ((M.phi (v₂ s₀) * u₂ s₀ / (v₂ s₀ - u₂ s₀) - M.psi (v₁ s₀)) * h₁' -
        (M.phi (v₂ s₀) * u₂ s₀ / (v₂ s₀ - u₂ s₀)) * h₂') s₀ := by
  let u₁ : ℝ → ℝ := fun s ↦ M.rapidSwitchingSpeed (u₂ s) (v₁ s) (v₂ s)
  have hv₂ : 0 < v₂ s₀ := hv₁.trans hv₁_lt
  have hu₂ : 0 < u₂ s₀ := (M.brakingSpeed_pos hv₂).trans_le hu₂_lo
  have hu₁ : 0 < u₁ s₀ :=
    hv₁.trans (M.lt_rapidSwitchingSpeed_and_lt hv₁.le hv₁_lt hu₂_lo hu₂_lt).1
  have hrel₁ := case1Time1_deriv_rel M x₀ x₁ hu₁ hu₁_sup hv₁ hdu₁.hasDerivAt hdv₁ hdh₁ htime₁
  have helim := case2_accelCost_elim M x₁ x₂ hu₁ hu₁_sup hu₂ hu₂_lt hv₂_sup
    hdu₁.hasDerivAt hdu₂ hdv₂ hdh₁ hdh₂ hdist₂ htime₂
  have hac := ((hasDerivAt_accel_upper M le_rfl M.vSup_pos hv₂ hv₂_sup).2.2).comp s₀ hdv₂
  have had_u :=
    ((hasDerivAt_accel_upper M le_rfl M.vSup_pos hu₁ hu₁_sup).1).comp s₀ hdu₁.hasDerivAt
  have hh₁ : HasDerivAt (fun s ↦ case1Hold1 M x₀ x₁ (u₁ s))
      (-accelDistIntegrand M (u₁ s₀) * deriv u₁ s₀) s₀ := by
    simp only [case1Hold1_def]
    exact ((hasDerivAt_const s₀ (x₁ - x₀)).fun_sub had_u).congr_deriv (by ring)
  have hr₁ := ((M.differentiableOn_resistance (v₁ s₀) hv₁.le).hasDerivAt).comp s₀ hdv₁
  have hJ : HasDerivAt (fun s ↦ case2Cost M x₀ x₁ (u₁ s) (v₁ s) (v₂ s))
      (accelCostIntegrand M (v₂ s₀) * v₂' +
        (deriv M.resistance (v₁ s₀) * v₁' * case1Hold1 M x₀ x₁ (u₁ s₀) +
          M.resistance (v₁ s₀) * (-accelDistIntegrand M (u₁ s₀) * deriv u₁ s₀))) s₀ := by
    simp only [case2Cost_def]
    exact hac.fun_add (hr₁.fun_mul hh₁)
  refine hJ.congr_deriv ?_
  have hsub₁ : deriv M.resistance (v₁ s₀) * v₁' * case1Hold1 M x₀ x₁ (u₁ s₀) =
      -M.psi (v₁ s₀) * h₁' +
        (M.psi (v₁ s₀) - M.psi (v₁ s₀) * (u₁ s₀ / v₁ s₀)) * accelTimeIntegrand M (u₁ s₀) *
          deriv u₁ s₀ := by
    have h1 := congrArg (fun z ↦ deriv M.resistance (v₁ s₀) * z) hrel₁
    have hpsi : deriv M.resistance (v₁ s₀) * (v₁ s₀) ^ 2 = M.psi (v₁ s₀) := by
      rw [TrainResistance.psi_def]; ring
    have hpsi' : deriv M.resistance (v₁ s₀) * (v₁ s₀ * (v₁ s₀ - u₁ s₀)) =
        M.psi (v₁ s₀) - M.psi (v₁ s₀) * (u₁ s₀ / v₁ s₀) := by
      rw [TrainResistance.psi_def]
      field_simp [hv₁.ne']
    calc deriv M.resistance (v₁ s₀) * v₁' * case1Hold1 M x₀ x₁ (u₁ s₀)
        = deriv M.resistance (v₁ s₀) * (case1Hold1 M x₀ x₁ (u₁ s₀) * v₁') := by ring
      _ = -(deriv M.resistance (v₁ s₀) * (v₁ s₀) ^ 2) * h₁' +
            deriv M.resistance (v₁ s₀) * (v₁ s₀ * (v₁ s₀ - u₁ s₀)) *
              accelTimeIntegrand M (u₁ s₀) * deriv u₁ s₀ := by rw [h1]; ring
      _ = _ := by rw [hpsi, hpsi']
  have hphi₁ := M.phi_add_psi hv₁.le
  rw [TrainResistance.phi_def] at hphi₁
  have hden := (M.rapidSwitchingSpeed_denom_pos hv₁.le hv₁_lt hu₂_lo hu₂_lt).ne'
  have hcan := M.rapidSwitchingSpeed_linear_cancel hden
  change (M.phi (v₂ s₀) / (v₂ s₀ - u₂ s₀) - M.phiDeriv (v₁ s₀)) * u₁ s₀ =
    M.phi (v₂ s₀) * u₂ s₀ / (v₂ s₀ - u₂ s₀) - M.psi (v₁ s₀) at hcan
  have hvu : v₂ s₀ - u₂ s₀ ≠ 0 := (sub_pos.mpr hu₂_lt).ne'
  have hcan_u₁ :
      M.phi (v₂ s₀) * (u₁ s₀ - u₂ s₀) / (v₂ s₀ - u₂ s₀) +
        (M.psi (v₁ s₀) - M.psi (v₁ s₀) * (u₁ s₀ / v₁ s₀)) -
        M.resistance (v₁ s₀) * u₁ s₀ = 0 := by
    have hcan' : M.phi (v₂ s₀) * u₁ s₀ - (v₂ s₀ - u₂ s₀) * M.phiDeriv (v₁ s₀) * u₁ s₀ =
        M.phi (v₂ s₀) * u₂ s₀ - (v₂ s₀ - u₂ s₀) * M.psi (v₁ s₀) := by
      field_simp [hvu] at hcan
      linarith
    have hmul : v₁ s₀ * (v₂ s₀ - u₂ s₀) *
        (M.phi (v₂ s₀) * (u₁ s₀ - u₂ s₀) / (v₂ s₀ - u₂ s₀) +
          (M.psi (v₁ s₀) - M.psi (v₁ s₀) * (u₁ s₀ / v₁ s₀)) -
          M.resistance (v₁ s₀) * u₁ s₀) = 0 := by
      field_simp [hvu, hv₁.ne']
      linear_combination v₁ s₀ * hcan' - u₁ s₀ * (v₂ s₀ - u₂ s₀) * hphi₁
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hv₁.ne' hvu)
  rw [helim, hsub₁, accelDistIntegrand_eq_mul M (u₁ s₀)]
  linear_combination accelTimeIntegrand M (u₁ s₀) * deriv u₁ s₀ * hcan_u₁

/-- Partial derivative of `case2Cost` with respect to $h_1$ with $h_2$ held fixed:
$\partial J / \partial h_1 = \varphi(V_2) U_2 / (V_2 - U_2) - \psi(V_1)$. -/
theorem hasDerivAt_case2Cost_h₁ (M : TrainPerformance) (x₀ x₁ x₂ h₂₀ : ℝ)
    {u₂ v₁ v₂ : ℝ → ℝ} {u₂' v₁' v₂' h₁₀ : ℝ}
    (hv₁ : 0 < v₁ h₁₀) (hv₁_lt : v₁ h₁₀ < v₂ h₁₀) (hv₂_sup : v₂ h₁₀ < M.vSup)
    (hu₂_lo : M.brakingSpeed (v₂ h₁₀) ≤ u₂ h₁₀) (hu₂_lt : u₂ h₁₀ < v₂ h₁₀)
    (hu₁_sup : M.rapidSwitchingSpeed (u₂ h₁₀) (v₁ h₁₀) (v₂ h₁₀) < M.vSup)
    (hdu₂ : HasDerivAt u₂ u₂' h₁₀) (hdv₁ : HasDerivAt v₁ v₁' h₁₀) (hdv₂ : HasDerivAt v₂ v₂' h₁₀)
    (hdu₁ : DifferentiableAt ℝ (fun h₁ ↦ M.rapidSwitchingSpeed (u₂ h₁) (v₁ h₁) (v₂ h₁)) h₁₀)
    (hdist₂ : ∀ᶠ h₁ in nhds h₁₀,
      case1Hold2 M x₁ x₂ (M.rapidSwitchingSpeed (u₂ h₁) (v₁ h₁) (v₂ h₁)) (u₂ h₁) (v₂ h₁) = 0)
    (htime₁ : ∀ᶠ h₁ in nhds h₁₀,
      case1Time1 M x₀ x₁ (M.rapidSwitchingSpeed (u₂ h₁) (v₁ h₁) (v₂ h₁)) (v₁ h₁) = h₁)
    (htime₂ : ∀ᶠ h₁ in nhds h₁₀,
      case2Time2 M (M.rapidSwitchingSpeed (u₂ h₁) (v₁ h₁) (v₂ h₁)) (u₂ h₁) (v₂ h₁) = h₂₀ - h₁) :
    HasDerivAt (fun h₁ ↦ case2Cost M x₀ x₁
        (M.rapidSwitchingSpeed (u₂ h₁) (v₁ h₁) (v₂ h₁)) (v₁ h₁) (v₂ h₁))
      (M.phi (v₂ h₁₀) * u₂ h₁₀ / (v₂ h₁₀ - u₂ h₁₀) - M.psi (v₁ h₁₀)) h₁₀ := by
  have hg := hasDerivAt_case2Cost_param M x₀ x₁ x₂ hv₁ hv₁_lt hv₂_sup hu₂_lo hu₂_lt hu₁_sup
    hdu₂ hdv₁ hdv₂ hdu₁ (hasDerivAt_id' h₁₀) (hasDerivAt_const h₁₀ h₂₀) hdist₂ htime₁ htime₂
  simpa using hg

/-- Partial derivative of `case2Cost` with respect to $h_2$ with $h_1$ held fixed:
$\partial J / \partial h_2 = -\varphi(V_2) U_2 / (V_2 - U_2)$. -/
theorem hasDerivAt_case2Cost_h₂ (M : TrainPerformance) (x₀ x₁ x₂ h₁₀ : ℝ)
    {u₂ v₁ v₂ : ℝ → ℝ} {u₂' v₁' v₂' h₂₀ : ℝ}
    (hv₁ : 0 < v₁ h₂₀) (hv₁_lt : v₁ h₂₀ < v₂ h₂₀) (hv₂_sup : v₂ h₂₀ < M.vSup)
    (hu₂_lo : M.brakingSpeed (v₂ h₂₀) ≤ u₂ h₂₀) (hu₂_lt : u₂ h₂₀ < v₂ h₂₀)
    (hu₁_sup : M.rapidSwitchingSpeed (u₂ h₂₀) (v₁ h₂₀) (v₂ h₂₀) < M.vSup)
    (hdu₂ : HasDerivAt u₂ u₂' h₂₀) (hdv₁ : HasDerivAt v₁ v₁' h₂₀) (hdv₂ : HasDerivAt v₂ v₂' h₂₀)
    (hdu₁ : DifferentiableAt ℝ (fun h₂ ↦ M.rapidSwitchingSpeed (u₂ h₂) (v₁ h₂) (v₂ h₂)) h₂₀)
    (hdist₂ : ∀ᶠ h₂ in nhds h₂₀,
      case1Hold2 M x₁ x₂ (M.rapidSwitchingSpeed (u₂ h₂) (v₁ h₂) (v₂ h₂)) (u₂ h₂) (v₂ h₂) = 0)
    (htime₁ : ∀ᶠ h₂ in nhds h₂₀,
      case1Time1 M x₀ x₁ (M.rapidSwitchingSpeed (u₂ h₂) (v₁ h₂) (v₂ h₂)) (v₁ h₂) = h₁₀)
    (htime₂ : ∀ᶠ h₂ in nhds h₂₀,
      case2Time2 M (M.rapidSwitchingSpeed (u₂ h₂) (v₁ h₂) (v₂ h₂)) (u₂ h₂) (v₂ h₂) = h₂ - h₁₀) :
    HasDerivAt (fun h₂ ↦ case2Cost M x₀ x₁
        (M.rapidSwitchingSpeed (u₂ h₂) (v₁ h₂) (v₂ h₂)) (v₁ h₂) (v₂ h₂))
      (-(M.phi (v₂ h₂₀) * u₂ h₂₀ / (v₂ h₂₀ - u₂ h₂₀))) h₂₀ := by
  have hg := hasDerivAt_case2Cost_param M x₀ x₁ x₂ hv₁ hv₁_lt hv₂_sup hu₂_lo hu₂_lt hu₁_sup
    hdu₂ hdv₁ hdv₂ hdu₁ (hasDerivAt_const h₂₀ h₁₀) (hasDerivAt_id' h₂₀) hdist₂ htime₁ htime₂
  simpa using hg

/-! ### Progressive Multi-Stage Calculation Equations and Speed Comparisons -/

/-- Stage-1 first-section traversal time
$\int_0^{V_1} dt_a(v) + (1 / V_1)(x_1 - x_0 - \int_0^{V_1} dx_a(v))$ with speedhold continuing at
$V_1$ up to $x_1$. -/
noncomputable def progStage1Time (M : TrainPerformance) (x₀ x₁ V₁ : ℝ) : ℝ :=
  case1Time1 M x₀ x₁ V₁ V₁

/-- Unfolding lemma for `progStage1Time`. -/
theorem progStage1Time_def (M : TrainPerformance) (x₀ x₁ V₁ : ℝ) :
    progStage1Time M x₀ x₁ V₁ =
      (∫ v in 0..V₁, accelTimeIntegrand M v) +
        (x₁ - x₀ - ∫ v in 0..V₁, accelDistIntegrand M v) / V₁ := by
  rw [progStage1Time, case1Time1_def M, case1Hold1_def M]

/-- Stage-2 first-section traversal time with maximum-acceleration transition from $V_1$ to
$U_1 = U_s(V_1, V_2)$ at $x_1$. -/
noncomputable def progStage2Time1 (M : TrainPerformance) (x₀ x₁ V₁ V₂ : ℝ) : ℝ :=
  case1Time1 M x₀ x₁ (M.switchingSpeed V₁ V₂) V₁

/-- Unfolding lemma for `progStage2Time1`. -/
theorem progStage2Time1_def (M : TrainPerformance) (x₀ x₁ V₁ V₂ : ℝ) :
    progStage2Time1 M x₀ x₁ V₁ V₂ =
      (∫ v in 0..M.switchingSpeed V₁ V₂, accelTimeIntegrand M v) +
        (x₁ - x₀ - ∫ v in 0..M.switchingSpeed V₁ V₂, accelDistIntegrand M v) / V₁ := by
  rw [progStage2Time1, case1Time1_def M, case1Hold1_def M]

/-- Stage-2 second-section traversal time with acceleration from $U_1 = U_s(V_1, V_2)$ to $V_2$
and speedhold at $V_2$. -/
noncomputable def progStage2Time2 (M : TrainPerformance) (x₁ x₂ V₁ V₂ : ℝ) : ℝ :=
  (∫ v in M.switchingSpeed V₁ V₂..V₂, accelTimeIntegrand M v) +
    (x₂ - x₁ - ∫ v in M.switchingSpeed V₁ V₂..V₂, accelDistIntegrand M v) / V₂

/-- Unfolding lemma for `progStage2Time2`. -/
theorem progStage2Time2_def (M : TrainPerformance) (x₁ x₂ V₁ V₂ : ℝ) :
    progStage2Time2 M x₁ x₂ V₁ V₂ =
      (∫ v in M.switchingSpeed V₁ V₂..V₂, accelTimeIntegrand M v) +
        (x₂ - x₁ - ∫ v in M.switchingSpeed V₁ V₂..V₂, accelDistIntegrand M v) / V₂ := by rfl

/-- Stage-3 first-section traversal time with speedhold at $V_1$ and maximum-acceleration
transition to $U_1 = U_s(V_1, V_2)$. -/
noncomputable def progStage3Time1 (M : TrainPerformance) (x₀ x₁ V₁ V₂ : ℝ) : ℝ :=
  case1Time1 M x₀ x₁ (M.switchingSpeed V₁ V₂) V₁

/-- Unfolding lemma for `progStage3Time1`. -/
theorem progStage3Time1_def (M : TrainPerformance) (x₀ x₁ V₁ V₂ : ℝ) :
    progStage3Time1 M x₀ x₁ V₁ V₂ =
      (∫ v in 0..M.switchingSpeed V₁ V₂, accelTimeIntegrand M v) +
        (x₁ - x₀ - ∫ v in 0..M.switchingSpeed V₁ V₂, accelDistIntegrand M v) / V₁ := by
  rw [progStage3Time1, case1Time1_def M, case1Hold1_def M]

/-- Stage-3 second-section traversal time with acceleration from $U_1 = U_s(V_1, V_2)$ through
speedhold at $V_2$ to $U_2 = U_s(V_2, V_3)$. -/
noncomputable def progStage3Time2 (M : TrainPerformance) (x₁ x₂ V₁ V₂ V₃ : ℝ) : ℝ :=
  (∫ v in M.switchingSpeed V₁ V₂..M.switchingSpeed V₂ V₃, accelTimeIntegrand M v) +
    (x₂ - x₁ - ∫ v in M.switchingSpeed V₁ V₂..M.switchingSpeed V₂ V₃, accelDistIntegrand M v) / V₂

/-- Unfolding lemma for `progStage3Time2`. -/
theorem progStage3Time2_def (M : TrainPerformance) (x₁ x₂ V₁ V₂ V₃ : ℝ) :
    progStage3Time2 M x₁ x₂ V₁ V₂ V₃ =
      (∫ v in M.switchingSpeed V₁ V₂..M.switchingSpeed V₂ V₃, accelTimeIntegrand M v) +
        (x₂ - x₁ -
          ∫ v in M.switchingSpeed V₁ V₂..M.switchingSpeed V₂ V₃, accelDistIntegrand M v) / V₂ :=
  by rfl

/-- Stage-3 third-section traversal time with acceleration from $U_2 = U_s(V_2, V_3)$ to $V_3$
and speedhold at $V_3$. -/
noncomputable def progStage3Time3 (M : TrainPerformance) (x₂ x₃ V₂ V₃ : ℝ) : ℝ :=
  (∫ v in M.switchingSpeed V₂ V₃..V₃, accelTimeIntegrand M v) +
    (x₃ - x₂ - ∫ v in M.switchingSpeed V₂ V₃..V₃, accelDistIntegrand M v) / V₃

/-- Unfolding lemma for `progStage3Time3`. -/
theorem progStage3Time3_def (M : TrainPerformance) (x₂ x₃ V₂ V₃ : ℝ) :
    progStage3Time3 M x₂ x₃ V₂ V₃ =
      (∫ v in M.switchingSpeed V₂ V₃..V₃, accelTimeIntegrand M v) +
        (x₃ - x₂ - ∫ v in M.switchingSpeed V₂ V₃..V₃, accelDistIntegrand M v) / V₃ := by rfl

/-- Revised Stage-3 first-section traversal time when $V_2 < V_1$ reverses the transition at $x_1$
from maximum acceleration to coasting from $V_1$ down to $U_1 = U_s(V_1, V_2)$. -/
noncomputable def progStage3CoastTime1 (M : TrainPerformance) (x₀ x₁ V₁ V₂ : ℝ) : ℝ :=
  (∫ v in 0..V₁, accelTimeIntegrand M v) +
    (∫ v in M.switchingSpeed V₁ V₂..V₁, coastTimeIntegrand M.toTrainResistance v) +
    (case1Hold1 M x₀ x₁ V₁ -
      ∫ v in M.switchingSpeed V₁ V₂..V₁, coastDistIntegrand M.toTrainResistance v) / V₁

/-- Unfolding lemma for `progStage3CoastTime1`. -/
theorem progStage3CoastTime1_def (M : TrainPerformance) (x₀ x₁ V₁ V₂ : ℝ) :
    progStage3CoastTime1 M x₀ x₁ V₁ V₂ =
      (∫ v in 0..V₁, accelTimeIntegrand M v) +
        (∫ v in M.switchingSpeed V₁ V₂..V₁, coastTimeIntegrand M.toTrainResistance v) +
        (case1Hold1 M x₀ x₁ V₁ -
          ∫ v in M.switchingSpeed V₁ V₂..V₁, coastDistIntegrand M.toTrainResistance v) / V₁ :=
  by rfl

private lemma case1Hold1_antitone_on (M : TrainPerformance) (x₀ x₁ : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb_sup : b < M.vSup) :
    case1Hold1 M x₀ x₁ b ≤ case1Hold1 M x₀ x₁ a := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_accelDistIntegrand M le_rfl ha M.vSup_pos (lt_of_le_of_lt hab hb_sup))
    (intervalIntegrable_accelDistIntegrand M ha (ha.trans hab)
      (lt_of_le_of_lt hab hb_sup) hb_sup)
  have hnn : 0 ≤ ∫ v in a..b, accelDistIntegrand M v :=
    intervalIntegral.integral_nonneg hab fun v hv ↦
      div_nonneg (ha.trans hv.1)
        (M.tractionBound_sub_resistance_pos (ha.trans hv.1) (lt_of_le_of_lt hv.2 hb_sup)).le
  rw [case1Hold1_def, case1Hold1_def, ← hadj]
  linarith

private lemma progStage1_strictAnti (M : TrainPerformance) {x₀ x₁ a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb_sup : b < M.vSup)
    (hhold : 0 < case1Hold1 M x₀ x₁ b) :
    progStage1Time M x₀ x₁ b < progStage1Time M x₀ x₁ a := by
  have hderiv : ∀ V ∈ Set.Icc a b,
      HasDerivAt (progStage1Time M x₀ x₁) (-case1Hold1 M x₀ x₁ V / V ^ 2) V := by
    intro V hV
    have hV_pos : 0 < V := lt_of_lt_of_le ha hV.1
    have hV_sup : V < M.vSup := lt_of_le_of_lt hV.2 hb_sup
    have had := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hV_pos hV_sup).1
    have hat := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hV_pos hV_sup).2.1
    have hh₁ : HasDerivAt (fun w ↦ case1Hold1 M x₀ x₁ w) (-accelDistIntegrand M V) V := by
      simp only [case1Hold1_def]
      exact ((hasDerivAt_const V (x₁ - x₀)).fun_sub had).congr_deriv (by ring)
    have hτ : HasDerivAt (progStage1Time M x₀ x₁)
        (accelTimeIntegrand M V +
          (-accelDistIntegrand M V * V - case1Hold1 M x₀ x₁ V * 1) / V ^ 2) V := by
      have heq : progStage1Time M x₀ x₁ =
          fun w ↦ (∫ v in 0..w, accelTimeIntegrand M v) + case1Hold1 M x₀ x₁ w / w := by
        ext w; rw [progStage1Time_def, case1Hold1_def]
      rw [heq]
      exact hat.fun_add (hh₁.fun_div (hasDerivAt_id' V) hV_pos.ne')
    refine hτ.congr_deriv ?_
    rw [accelDistIntegrand_eq_mul]
    field_simp [hV_pos.ne']
    ring
  have hcont : ContinuousOn (progStage1Time M x₀ x₁) (Set.Icc a b) :=
    fun V hV ↦ (hderiv V hV).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (progStage1Time M x₀ x₁)
    (fun V ↦ -case1Hold1 M x₀ x₁ V / V ^ 2) hab hcont
    (fun V hV ↦ hderiv V (Set.Ioo_subset_Icc_self hV))
  have hc_pos : 0 < c := lt_of_lt_of_le ha hc.1.le
  have hc_hold : 0 < case1Hold1 M x₀ x₁ c :=
    hhold.trans_le (case1Hold1_antitone_on M x₀ x₁ hc_pos.le hc.2.le hb_sup)
  have hneg : -case1Hold1 M x₀ x₁ c / c ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_hold) (sq_pos_of_pos hc_pos)
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hab), zero_mul, sub_neg] at hneg
  exact hneg

private lemma case1Time1_strictAnti_upper (M : TrainPerformance) (x₀ x₁ : ℝ)
    {V₁ a b : ℝ} (hV₁ : 0 < V₁) (hVa : V₁ ≤ a) (hab : a < b) (hb_sup : b < M.vSup) :
    case1Time1 M x₀ x₁ b V₁ < case1Time1 M x₀ x₁ a V₁ := by
  have ha0 : 0 ≤ a := hV₁.le.trans hVa
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have ha_sup : a < M.vSup := hab.trans hb_sup
  have hint_t := intervalIntegrable_accelTimeIntegrand M ha0 hb0 ha_sup hb_sup
  have hint_d := intervalIntegrable_accelDistIntegrand M ha0 hb0 ha_sup hb_sup
  have hadj_t := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_accelTimeIntegrand M le_rfl ha0 M.vSup_pos ha_sup) hint_t
  have hadj_d := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_accelDistIntegrand M le_rfl ha0 M.vSup_pos ha_sup) hint_d
  have hdiff_eq : case1Time1 M x₀ x₁ a V₁ - case1Time1 M x₀ x₁ b V₁ =
      ∫ v in a..b, (v / V₁ - 1) * accelTimeIntegrand M v := by
    have hsplit_t : (∫ v in 0..b, accelTimeIntegrand M v) -
        (∫ v in 0..a, accelTimeIntegrand M v) = ∫ v in a..b, accelTimeIntegrand M v := by linarith
    have hsplit_d : (∫ v in 0..b, accelDistIntegrand M v) -
        (∫ v in 0..a, accelDistIntegrand M v) = ∫ v in a..b, accelDistIntegrand M v := by linarith
    have hcongr : ∫ v in a..b, (v / V₁ - 1) * accelTimeIntegrand M v =
        (1 / V₁) * (∫ v in a..b, accelDistIntegrand M v) -
          (∫ v in a..b, accelTimeIntegrand M v) := by
      have h1 : (fun v ↦ (v / V₁ - 1) * accelTimeIntegrand M v) =
          fun v ↦ (1 / V₁) * accelDistIntegrand M v - accelTimeIntegrand M v := by
        ext v; rw [accelDistIntegrand_eq_mul]; ring
      rw [h1, intervalIntegral.integral_sub (hint_d.const_mul (1 / V₁)) hint_t,
        intervalIntegral.integral_const_mul]
    rw [hcongr, ← hsplit_t, ← hsplit_d, case1Time1_def, case1Time1_def, case1Hold1_def,
      case1Hold1_def]
    ring
  rw [← sub_pos, hdiff_eq]
  have hint_pos : IntervalIntegrable (fun v ↦ (v / V₁ - 1) * accelTimeIntegrand M v)
      MeasureTheory.volume a b :=
    (((continuousOn_id.div_const V₁).sub continuousOn_const).mul
      ((continuousOn_accelTimeIntegrand M).mono fun v hv ↦
        ⟨ha0.trans (Set.uIcc_of_le hab.le ▸ hv).1,
          (Set.uIcc_of_le hab.le ▸ hv).2.trans_lt hb_sup⟩)).intervalIntegrable
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint_pos (fun v hv ↦ ?_) hab
  have hv_gt : V₁ < v := lt_of_le_of_lt hVa hv.1
  have hv_pos : 0 < v := hV₁.trans hv_gt
  have hv_sup : v < M.vSup := hv.2.trans hb_sup
  exact mul_pos (sub_pos.mpr ((one_lt_div hV₁).mpr hv_gt))
    (one_div_pos.mpr (M.tractionBound_sub_resistance_pos hv_pos.le hv_sup))

private lemma switchingSpeed_strictMono_left (R : TrainResistance) {v₁ v₂ w : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ < v₂) (hv₂w : v₂ < w) :
    R.switchingSpeed v₁ w < R.switchingSpeed v₂ w := by
  have hv₂ : 0 ≤ v₂ := hv₁.trans hv₁₂.le
  have hw : 0 ≤ w := hv₂.trans hv₂w.le
  have h1 := (R.lt_switchingSpeed_and_lt hv₁ hv₁₂).2
  have h2 := (R.lt_switchingSpeed_and_lt hv₂ hv₂w).1
  have ha₁₂ : 0 < R.phiDeriv v₂ - R.phiDeriv v₁ :=
    sub_pos.mpr (R.strictMonoOn_phiDeriv hv₁ hv₂ hv₁₂)
  have ha₂w : 0 < R.phiDeriv w - R.phiDeriv v₂ :=
    sub_pos.mpr (R.strictMonoOn_phiDeriv hv₂ hw hv₂w)
  have ha₁w : 0 < R.phiDeriv w - R.phiDeriv v₁ := by linarith
  rw [R.switchingSpeed_comm v₁ v₂, R.switchingSpeed_of_ne hv₁₂.ne', div_lt_iff₀ ha₁₂] at h1
  rw [R.switchingSpeed_comm v₂ w, R.switchingSpeed_of_ne hv₂w.ne', lt_div_iff₀ ha₂w] at h2
  rw [R.switchingSpeed_comm v₁ w, R.switchingSpeed_comm v₂ w,
    R.switchingSpeed_of_ne (hv₁₂.trans hv₂w).ne', R.switchingSpeed_of_ne hv₂w.ne',
    div_lt_div_iff₀ ha₁w ha₂w]
  nlinarith

/-- When Stage 2 accelerates through $x_1$ ($0 < V_1^{(2)} < V_2^{(2)}$) while matching the
Stage-1 arrival time $t_1$ with positive Stage-2 first-section speedhold length, the revised
first-section optimal driving speed satisfies $V_1^{(2)} < V_1^{(1)}$ together with
$V_1^{(2)} < U_s(V_1^{(2)}, V_2^{(2)}) < V_2^{(2)}$. -/
theorem progStage2_speeds_lt_and_gt (M : TrainPerformance) {x₀ x₁ V₁₁ V₁₂ V₂₂ t₁ : ℝ}
    (hV₁₁ : 0 < V₁₁) (hV₁₂ : 0 < V₁₂) (hV₁₂_lt : V₁₂ < V₂₂)
    (hU₁_sup : M.switchingSpeed V₁₂ V₂₂ < M.vSup)
    (hs1 : progStage1Time M x₀ x₁ V₁₁ = t₁)
    (hs2 : progStage2Time1 M x₀ x₁ V₁₂ V₂₂ = t₁)
    (hhold : 0 < case1Hold1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂)) :
    V₁₂ < V₁₁ ∧ V₁₂ < M.switchingSpeed V₁₂ V₂₂ ∧ M.switchingSpeed V₁₂ V₂₂ < V₂₂ := by
  have hbet := M.lt_switchingSpeed_and_lt hV₁₂.le hV₁₂_lt
  refine ⟨?_, hbet.1, hbet.2⟩
  by_contra hle
  push Not at hle
  have hV₁₂_sup : V₁₂ < M.vSup := hbet.1.trans hU₁_sup
  have hhold_V₁₂ : 0 < case1Hold1 M x₀ x₁ V₁₂ :=
    hhold.trans_le (case1Hold1_antitone_on M x₀ x₁ hV₁₂.le hbet.1.le hU₁_sup)
  have h1 : progStage2Time1 M x₀ x₁ V₁₂ V₂₂ < progStage1Time M x₀ x₁ V₁₂ :=
    case1Time1_strictAnti_upper M x₀ x₁ hV₁₂ le_rfl hbet.1 hU₁_sup
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · have h2 : progStage1Time M x₀ x₁ V₁₂ < progStage1Time M x₀ x₁ V₁₁ :=
      progStage1_strictAnti M hV₁₁ hlt hV₁₂_sup hhold_V₁₂
    linarith

/-- In the progressive three-stage calculation, when Stage 3 accelerates through both $x_1$ and
$x_2$ ($0 < V_1^{(3)} < V_2^{(3)} < V_3^{(3)}$) with a reduced second-section driving speed
$V_2^{(3)} < V_2^{(2)}$ while matching the Stage-2 first-section time $t_1$, the first-section
driving speed increases strictly ($V_1^{(2)} < V_1^{(3)}$) and both transition speeds lie strictly
between their adjacent driving speeds. -/
theorem progStage3_speeds_comparison (M : TrainPerformance) {x₀ x₁ V₁₂ V₂₂ V₁₃ V₂₃ V₃₃ t₁ : ℝ}
    (hV₁₂ : 0 < V₁₂) (hV₁₂_lt : V₁₂ < V₂₂)
    (hV₁₃ : 0 < V₁₃) (hV₁₃_lt : V₁₃ < V₂₃) (hV₂₃_lt : V₂₃ < V₃₃)
    (hV₂_drop : V₂₃ < V₂₂)
    (hU₁₂_sup : M.switchingSpeed V₁₂ V₂₂ < M.vSup)
    (hs2 : progStage2Time1 M x₀ x₁ V₁₂ V₂₂ = t₁)
    (hs3 : progStage3Time1 M x₀ x₁ V₁₃ V₂₃ = t₁)
    (hhold : 0 < case1Hold1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂)) :
    V₁₂ < V₁₃ ∧ V₁₃ < M.switchingSpeed V₁₃ V₂₃ ∧ M.switchingSpeed V₁₃ V₂₃ < V₂₃ ∧
      V₂₃ < M.switchingSpeed V₂₃ V₃₃ ∧ M.switchingSpeed V₂₃ V₃₃ < V₃₃ := by
  have hV₂₃ : 0 < V₂₃ := hV₁₃.trans hV₁₃_lt
  have hbet₁₃ := M.lt_switchingSpeed_and_lt hV₁₃.le hV₁₃_lt
  have hbet₂₃ := M.lt_switchingSpeed_and_lt hV₂₃.le hV₂₃_lt
  refine ⟨?_, hbet₁₃.1, hbet₁₃.2, hbet₂₃.1, hbet₂₃.2⟩
  by_contra hle
  push Not at hle
  have hU_lt1 : M.switchingSpeed V₁₃ V₂₃ < M.switchingSpeed V₁₃ V₂₂ :=
    M.strictMonoOn_switchingSpeed_right hV₁₃.le hV₁₃_lt (hV₁₃_lt.trans hV₂_drop) hV₂_drop
  have hU_le2 : M.switchingSpeed V₁₃ V₂₂ ≤ M.switchingSpeed V₁₂ V₂₂ := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (switchingSpeed_strictMono_left M.toTrainResistance hV₁₃.le hlt hV₁₂_lt).le
  have hU_lt : M.switchingSpeed V₁₃ V₂₃ < M.switchingSpeed V₁₂ V₂₂ := hU_lt1.trans_le hU_le2
  have htime_ge :
      case1Time1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂) V₁₂ ≤
        case1Time1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂) V₁₃ := by
    have hdiv_le : case1Hold1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂) / V₁₂ ≤
        case1Hold1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂) / V₁₃ :=
      div_le_div_of_nonneg_left hhold.le hV₁₃ hle
    rw [case1Time1_def, case1Time1_def]
    linarith
  have htime_lt :
      case1Time1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂) V₁₃ <
        case1Time1 M x₀ x₁ (M.switchingSpeed V₁₃ V₂₃) V₁₃ :=
    case1Time1_strictAnti_upper M x₀ x₁ hV₁₃ hbet₁₃.1.le hU_lt hU₁₂_sup
  change case1Time1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂) V₁₂ = t₁ at hs2
  change case1Time1 M x₀ x₁ (M.switchingSpeed V₁₃ V₂₃) V₁₃ = t₁ at hs3
  linarith

/-- When a large third-section speed demand forces the Stage-3 second-section speed $V_2^{(3)}$ at
or below $V_1^{(2)}$, no first-section speed $V_1^{(3)} \in (0, V_2^{(3)})$ can solve the
acceleration-transition equation `progStage3Time1 M x₀ x₁ V₁₃ V₂₃ = t₁`, necessitating a reversal
of the transition at $x_1$ from acceleration to coasting. -/
theorem progStage3_no_accel_of_V₂_le_V₁₂ (M : TrainPerformance) {x₀ x₁ V₁₂ V₂₂ V₁₃ V₂₃ t₁ : ℝ}
    (hV₁₂ : 0 < V₁₂) (hV₁₂_lt : V₁₂ < V₂₂)
    (hV₁₃ : 0 < V₁₃) (hV₁₃_lt : V₁₃ < V₂₃) (hV₂₃_le : V₂₃ ≤ V₁₂)
    (hU₁₂_sup : M.switchingSpeed V₁₂ V₂₂ < M.vSup)
    (hs2 : progStage2Time1 M x₀ x₁ V₁₂ V₂₂ = t₁)
    (hhold : 0 < case1Hold1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂)) :
    progStage3Time1 M x₀ x₁ V₁₃ V₂₃ ≠ t₁ := by
  intro hs3
  have hcomp := progStage3_speeds_comparison M hV₁₂ hV₁₂_lt hV₁₃ hV₁₃_lt
    (lt_add_one V₂₃) (hV₂₃_le.trans_lt hV₁₂_lt) hU₁₂_sup hs2 hs3 hhold
  linarith [hcomp.1]

/-- In the coasting-reversal regime $0 < V_2^{(3)} < V_1^{(3)}$ and $V_2^{(3)} < V_3^{(3)}$ with
$0 < V_1^{(1)} < V_{\sup}$, the first transition reverses to coasting through
$V_2^{(3)} < U_s(V_1^{(3)}, V_2^{(3)}) < V_1^{(3)}$ and matching the arrival time $t_1$ forces
$V_1^{(2)} < V_1^{(1)} < V_1^{(3)}$. -/
theorem progStage3_coasting_reversal (M : TrainPerformance)
    {x₀ x₁ V₁₁ V₁₂ V₂₂ V₁₃ V₂₃ V₃₃ t₁ : ℝ}
    (hV₁₁ : 0 < V₁₁) (hV₁₁_sup : V₁₁ < M.vSup) (hV₁₂ : 0 < V₁₂) (hV₁₂_lt : V₁₂ < V₂₂)
    (hV₂₃ : 0 < V₂₃) (hV₂₃_lt_V₁₃ : V₂₃ < V₁₃)
    (hV₂₃_lt_V₃₃ : V₂₃ < V₃₃) (hU₁₂_sup : M.switchingSpeed V₁₂ V₂₂ < M.vSup)
    (hs1 : progStage1Time M x₀ x₁ V₁₁ = t₁)
    (hs2 : progStage2Time1 M x₀ x₁ V₁₂ V₂₂ = t₁)
    (hs3 : progStage3CoastTime1 M x₀ x₁ V₁₃ V₂₃ = t₁)
    (hhold₁ : 0 < case1Hold1 M x₀ x₁ V₁₁)
    (hhold₂ : 0 < case1Hold1 M x₀ x₁ (M.switchingSpeed V₁₂ V₂₂)) :
    V₁₂ < V₁₁ ∧ V₁₁ < V₁₃ ∧
      V₂₃ < M.switchingSpeed V₁₃ V₂₃ ∧ M.switchingSpeed V₁₃ V₂₃ < V₁₃ ∧
      V₂₃ < M.switchingSpeed V₂₃ V₃₃ ∧ M.switchingSpeed V₂₃ V₃₃ < V₃₃ := by
  have hs2_res := progStage2_speeds_lt_and_gt M hV₁₁ hV₁₂ hV₁₂_lt hU₁₂_sup hs1 hs2 hhold₂
  have hbet₁₃ : V₂₃ < M.switchingSpeed V₁₃ V₂₃ ∧ M.switchingSpeed V₁₃ V₂₃ < V₁₃ := by
    rw [M.switchingSpeed_comm V₁₃ V₂₃]
    exact M.lt_switchingSpeed_and_lt hV₂₃.le hV₂₃_lt_V₁₃
  have hbet₂₃ := M.lt_switchingSpeed_and_lt hV₂₃.le hV₂₃_lt_V₃₃
  refine ⟨hs2_res.1, ?_, hbet₁₃.1, hbet₁₃.2, hbet₂₃.1, hbet₂₃.2⟩
  have hV₁₃ : 0 < V₁₃ := hV₂₃.trans hV₂₃_lt_V₁₃
  have hU₁₃_pos : 0 < M.switchingSpeed V₁₃ V₂₃ := hV₂₃.trans hbet₁₃.1
  have hint_ct := intervalIntegrable_coastTimeIntegrand M.toTrainResistance hU₁₃_pos hV₁₃
  have hint_cd := intervalIntegrable_coastDistIntegrand M.toTrainResistance hU₁₃_pos hV₁₃
  have hcoast_gt : progStage1Time M x₀ x₁ V₁₃ < progStage3CoastTime1 M x₀ x₁ V₁₃ V₂₃ := by
    have hdiff : progStage3CoastTime1 M x₀ x₁ V₁₃ V₂₃ - progStage1Time M x₀ x₁ V₁₃ =
        ∫ v in M.switchingSpeed V₁₃ V₂₃..V₁₃,
          (1 - v / V₁₃) * coastTimeIntegrand M.toTrainResistance v := by
      have h1 : (fun v ↦ (1 - v / V₁₃) * coastTimeIntegrand M.toTrainResistance v) =
          fun v ↦ coastTimeIntegrand M.toTrainResistance v -
            (1 / V₁₃) * coastDistIntegrand M.toTrainResistance v := by
        ext v; rw [coastDistIntegrand_eq_mul]; ring
      rw [h1, intervalIntegral.integral_sub hint_ct (hint_cd.const_mul (1 / V₁₃)),
        intervalIntegral.integral_const_mul, progStage3CoastTime1_def, progStage1Time_def,
        case1Hold1_def]
      ring
    rw [← sub_pos, hdiff]
    have hint_pos : IntervalIntegrable
        (fun v ↦ (1 - v / V₁₃) * coastTimeIntegrand M.toTrainResistance v)
        MeasureTheory.volume (M.switchingSpeed V₁₃ V₂₃) V₁₃ :=
      ((continuousOn_const.sub (continuousOn_id.div_const V₁₃)).mul
        ((continuousOn_coastTimeIntegrand M.toTrainResistance).mono fun v hv ↦
          lt_of_lt_of_le hU₁₃_pos (Set.uIcc_of_le hbet₁₃.2.le ▸ hv).1)).intervalIntegrable
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint_pos (fun v hv ↦ ?_) hbet₁₃.2
    have hv_pos : 0 < v := hU₁₃_pos.trans hv.1
    exact mul_pos (sub_pos.mpr ((div_lt_one hV₁₃).mpr hv.2))
      (one_div_pos.mpr (M.resistance_pos hv_pos))
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · have h1 := progStage1_strictAnti M hV₁₃ hlt hV₁₁_sup hhold₁
    linarith

end Papers.arxiv_2104_00135
