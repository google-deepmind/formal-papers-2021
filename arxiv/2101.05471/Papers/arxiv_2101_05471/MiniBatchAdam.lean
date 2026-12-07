module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Fangyu Zou, Wei
   Liu, "Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch
   Acceleration", arXiv:2101.05471 (v1), https://arxiv.org/abs/2101.05471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05471.MiniBatchLemmas

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic
import all Papers.arxiv_2101_05471.Defs

/-!
# Mini-Batch and Distributed Adam Convergence Theory (`arXiv:2101.05471v2`)

This module formalizes the main mini-batch and distributed Adam convergence results of Sections 3.3
and 3.4 (and Appendix F) of Chen, Shen, Zou, and Liu (`arXiv:2101.05471v2`) under standard Lean
axioms:

1. `sum_MVal_le_miniBatch` and `sum_MVal_le_lemma4`: mini-batch potential bounds (Lemma
   `Mtmulbit` / Lemma `lemma4`).
2. `sq_expected_sqrt_sum_grad_sq_le`: expected squared root-sum gradient bound
   (Lemma `multitau` / Lemma `lemma5`).
3. `minibatchtheorem_repaired`, `minibatchtheorem_eps_stationary`, and
   `minibatchtheorem_asymptotic`: repaired Theorem 2 (`minibatchtheorem`), `ε`-stationary
   complexity, and asymptotic scaling with `ε = 1 / (s * d)`.
4. `distributedAdamRun_spec`, `distributedAdamX_eq_miniBatchAdam`, and
   `distributedAdam_minibatchtheorem`: parameter-server equivalence of Distributed Adam
   (Algorithm 3) and Mini-Batch Adam (Algorithm 2).
5. `miniBatch_condIndep_nonvacuity`: genuine 2D stochastic non-vacuity witness on the smooth
   non-convex Geman–McClure objective over `Ω = Fin 2 → Bool` using
   `MiniBatchAssumptions.of_condIndepFun`.
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

noncomputable section

public section

/-! ### Private Parameter, Schedule, and Elementary Helpers -/

private theorem paramRestrictions_mb {T : ℕ} (hT : 1 ≤ T) {αVal βVal θVal : ℝ}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_pos : 0 < 1 - θVal / (T : ℝ)) (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1) :
    ParamRestrictions (fun _ => αVal / Real.sqrt T) (fun _ => βVal)
      (fun _ => 1 - θVal / (T : ℝ)) βVal (1 - θVal / (T : ℝ)) 1
      (fun _ => chiSeq (fun _ => αVal / Real.sqrt T) (fun _ => 1 - θVal / (T : ℝ)) 1) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hθ_lt : 1 - θVal / (T : ℝ) < 1 := by linarith [div_pos hθ hT_pos]
  have hβ_sq : βVal ^ 2 < 1 - θVal / (T : ℝ) := by
    rw [gammaVal_def] at hγ; exact (div_lt_one hθ_pos).mp hγ
  exact ⟨fun _ _ => div_pos hα (Real.sqrt_pos.mpr hT_pos), fun _ _ => hβ0, fun _ _ => le_rfl,
    hβ1, fun _ _ => hθ_pos, fun _ _ => hθ_lt, fun _ _ _ _ => le_rfl, tendsto_const_nhds,
    hβ_sq, fun _ _ _ _ => le_rfl, one_pos, fun _ _ => by rw [chiSeq_def, chiSeq_def],
    fun _ _ => by rw [one_mul, chiSeq_def, chiSeq_def]⟩

private theorem chiSeq_const_mb {T : ℕ} (hT : 1 ≤ T) {αVal θVal : ℝ} (hθ : 0 < θVal) (t : ℕ) :
    chiSeq (fun _ => αVal / Real.sqrt T) (fun _ => 1 - θVal / (T : ℝ)) t =
      αVal / Real.sqrt θVal := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  rw [chiSeq_def, sub_sub_cancel, Real.sqrt_div hθ.le]
  have h1 := (Real.sqrt_pos.mpr hT_pos).ne'
  have h2 := (Real.sqrt_pos.mpr hθ).ne'
  field_simp

private theorem prod_theta_le_one {θ : ℕ → ℝ} (hθ0 : ∀ t ≥ 1, 0 < θ t)
    (hθ1 : ∀ t ≥ 1, θ t < 1) (t i : ℕ) : thetaProd θ t i ≤ 1 := by
  rw [thetaProd_def]
  exact (Finset.prod_induction θ (fun x => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩) ⟨zero_le_one, le_rfl⟩
    (fun j hj => ⟨(hθ0 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1)).le,
      (hθ1 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1)).le⟩)).2

private theorem constC7_nonneg {αVal θVal L βVal γ G : ℝ}
    (hα : 0 ≤ αVal) (hθ : 0 < θVal) (hL : 0 ≤ L) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hG : 0 ≤ G) :
    0 ≤ constC7 αVal θVal L βVal γ G := by
  rw [constC7_def]
  have hsγ : 0 < 1 - Real.sqrt γ := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ0 hγ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1β : 0 < 1 - βVal := sub_pos.mpr hβ1
  positivity

private theorem constC8_nonneg (T s d : ℕ) {σ θVal ε αVal : ℝ} (hα : 0 < αVal) :
    0 ≤ constC8 T s d σ θVal ε αVal := by
  rw [constC8_def]; positivity

private theorem constC9_nonneg {θVal αVal : ℝ} : 0 ≤ constC9 θVal αVal := by
  rw [constC9_def]; positivity

private theorem constC10Repaired_nonneg (d s : ℕ) {βVal C₄ C₇ θVal σ ε : ℝ}
    (hβ1 : βVal < 1) (hC₄ : 0 ≤ C₄) (hC₇ : 0 ≤ C₇) (hθ : 0 ≤ θVal) (hε : 0 ≤ ε) :
    0 ≤ constC10Repaired d s βVal C₄ C₇ θVal σ ε := by
  rw [constC10Repaired_def]
  have h1β : 0 < 1 - βVal := sub_pos.mpr hβ1
  have hrp : 0 ≤ (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg (by positivity) _
  positivity

private theorem constC11Repaired_nonneg (T d : ℕ) {βVal C₇ θVal ε : ℝ}
    (hβ1 : βVal < 1) (hC₇ : 0 ≤ C₇) (hθ : 0 ≤ θVal) (hε : 0 ≤ ε) :
    0 ≤ constC11Repaired T d βVal C₇ θVal ε := by
  rw [constC11Repaired_def]
  have h1β : 0 < 1 - βVal := sub_pos.mpr hβ1
  have hrp : 0 ≤ (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg (by positivity) _
  positivity

private theorem sqrt_mul_sqrt_eq_rpow_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

/-! ### 1. Lemma `Mtmulbit` / `lemma4`: Mini-Batch Potential Bounds -/

section MiniBatchBounds

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- Lemma `Mtmulbit` (`sample.tex:1989-2006`): cumulative potential bound for Mini-Batch Adam
under constant schedule `α_t = αVal / √T`, `β_t = βVal`, `θ_t = 1 - θVal / T ≥ 1/4`. -/
theorem sum_MVal_le_miniBatch {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε αVal βVal θVal : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s T : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : 1 ≤ T) (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hα_eq : α = fun _ => αVal / Real.sqrt T)
    (hβ_eq : β = fun _ => βVal)
    (hθ_eq : θ = fun _ => 1 - θVal / (T : ℝ))
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples) :
    ∑ t ∈ Finset.Icc 1 T, MVal μ f L α β θ ε x₁ (miniBatchGrad gSamples) t ≤
      constC7 αVal θVal L βVal (gammaVal βVal (1 - θVal / (T : ℝ))) G *
        ∫ ω, (∑ t ∈ Finset.Icc 1 T,
          ‖normalizedGradSeq θ ε (miniBatchGrad gSamples) t ω‖ ^ 2) ∂μ -
      (1 - βVal) / 2 * ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        weightedNormSq (etaHatSeq ℱ μ α θ ε (miniBatchGrad gSamples) t ω)
          (gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω))) ∂μ := by
  subst hα_eq hβ_eq hθ_eq
  let θLim : ℝ := 1 - θVal / (T : ℝ)
  have hθ_pos : 0 < θLim := by linarith
  have hR := paramRestrictions_mb hT hα hβ0 hβ1 hθ hθ_pos hγ
  have hC : ThetaCutoff (fun _ => θLim) βVal θLim 0 :=
    thetaCutoff_const hR.betaMax_sq_lt_thetaLim
  have hsum := sum_MVal_le hR hC hM.toAdamAssumptions T
  dsimp only at hsum
  set γ := gammaVal βVal θLim
  set C₃ := constC3 1 (constC1 (fun _ => θLim) θLim 0) γ
    (chiSeq (fun _ => αVal / Real.sqrt T) (fun _ => θLim) 1) L βVal θLim G
  have hχ_eq : ∀ t, chiSeq (fun _ => αVal / Real.sqrt T) (fun _ => θLim) t =
      αVal / Real.sqrt θVal := fun t => chiSeq_const_mb hT hθ t
  have hγ_nn : 0 ≤ γ := hC.gammaVal_nonneg
  have hγ_lt : γ < 1 := hC.gammaVal_lt_one
  have hsγ_pos : 0 < 1 - Real.sqrt γ := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ_nn hγ_lt
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hC₂_le : constC2 βVal 1 γ θLim ≤
      2 * (2 * (βVal / (1 - βVal)) / Real.sqrt (1 - γ) + 1) ^ 2 := by
    rw [constC2_def, constC2'_def, one_mul]
    have hsθ_ge : 1 / 2 ≤ Real.sqrt θLim := by
      have h := Real.sqrt_le_sqrt hθ_ge
      rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hsqrt_le : Real.sqrt ((1 - γ) * θLim)⁻¹ ≤ 2 / Real.sqrt (1 - γ) := by
      rw [← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul h1γ_pos.le,
        div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith))
        (Real.sqrt_nonneg _)
    have hβfrac_nn : 0 ≤ βVal / (1 - βVal) := div_nonneg hβ0 (sub_pos.mpr hβ1).le
    have hterm_le : βVal / (1 - βVal) / Real.sqrt ((1 - γ) * θLim) + 1 ≤
        2 * (βVal / (1 - βVal)) / Real.sqrt (1 - γ) + 1 := by
      rw [div_eq_mul_inv (βVal / (1 - βVal)), ← Real.sqrt_inv]
      exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hsqrt_le hβfrac_nn) 1)
        (le_of_eq (by ring))
    have hnn1 : 0 ≤ βVal / (1 - βVal) / Real.sqrt ((1 - γ) * θLim) + 1 := by positivity
    nlinarith
  have hC3_mul_le : C₃ * (αVal / Real.sqrt θVal) ≤ constC7 αVal θVal L βVal γ G := by
    dsimp only [C₃]; rw [constC1_zero, constC3_def, hχ_eq 1, constC7_def]
    simp only [Real.sqrt_one, one_mul, one_pow]
    have hdiv_sq : (αVal / Real.sqrt θVal) * (αVal / Real.sqrt θVal) = αVal ^ 2 / θVal := by
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hθ.le]
    have hsθ_ne := (Real.sqrt_pos.mpr hθ).ne'
    have hθ_ne := hθ.ne'; have hsγ_ne := hsγ_pos.ne'
    rw [show (1 / (1 - Real.sqrt γ) * ((αVal / Real.sqrt θVal) * L / (1 - Real.sqrt γ) ^ 2 +
            constC2 βVal 1 γ θLim * G)) * (αVal / Real.sqrt θVal) =
          1 / (1 - Real.sqrt γ) * (αVal ^ 2 * L / (θVal * (1 - Real.sqrt γ) ^ 2) +
            constC2 βVal 1 γ θLim * G * αVal / Real.sqrt θVal) by
      calc _ = 1 / (1 - Real.sqrt γ) * (((αVal / Real.sqrt θVal) * (αVal / Real.sqrt θVal)) * L /
              (1 - Real.sqrt γ) ^ 2 + constC2 βVal 1 γ θLim * G * αVal / Real.sqrt θVal) := by ring
        _ = _ := by rw [hdiv_sq]; field_simp]
    have hG_nn := hM.G_nonneg; gcongr
  have hint_eq : ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        chiSeq (fun _ => αVal / Real.sqrt T) (fun _ => θLim) t *
          ‖normalizedGradSeq (fun _ => θLim) ε (miniBatchGrad gSamples) t ω‖ ^ 2) ∂μ =
      (αVal / Real.sqrt θVal) * ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        ‖normalizedGradSeq (fun _ => θLim) ε (miniBatchGrad gSamples) t ω‖ ^ 2) ∂μ := by
    rw [show (fun ω => ∑ t ∈ Finset.Icc 1 T, chiSeq (fun _ => αVal / Real.sqrt T)
          (fun _ => θLim) t *
          ‖normalizedGradSeq (fun _ => θLim) ε (miniBatchGrad gSamples) t ω‖ ^ 2) =
        fun ω => (αVal / Real.sqrt θVal) * ∑ t ∈ Finset.Icc 1 T,
          ‖normalizedGradSeq (fun _ => θLim) ε (miniBatchGrad gSamples) t ω‖ ^ 2 from
      funext fun ω => by simp_rw [hχ_eq, ← Finset.mul_sum], integral_const_mul]
  rw [hint_eq, ← mul_assoc] at hsum
  exact le_trans hsum (sub_le_sub_right (mul_le_mul_of_nonneg_right hC3_mul_le
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)

/-- Lemma `lemma4` (`sample.tex:620-631`): combined potential bound for Mini-Batch Adam using the
repaired normalized-gradient sum bound `expected_sum_normalizedGrad_sq_le_miniBatch_repaired`. -/
theorem sum_MVal_le_lemma4 (hd : 1 ≤ d) {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε αVal βVal θVal : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s T : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : 1 ≤ T) (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hα_eq : α = fun _ => αVal / Real.sqrt T)
    (hβ_eq : β = fun _ => βVal)
    (hθ_eq : θ = fun _ => 1 - θVal / (T : ℝ))
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples) :
    let C₇ := constC7 αVal θVal L βVal (gammaVal βVal (1 - θVal / (T : ℝ))) G
    ∑ t ∈ Finset.Icc 1 T, MVal μ f L α β θ ε x₁ (miniBatchGrad gSamples) t ≤
      4 * C₇ * (d : ℝ) * θVal +
      2 * C₇ * (d : ℝ) * (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4) +
      2 * C₇ * (d : ℝ) * (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) ^ ((1 : ℝ) / 4) *
        Real.sqrt (∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T,
          ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2) ∂μ) -
      (1 - βVal) / 2 * ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        weightedNormSq (etaHatSeq ℱ μ α θ ε (miniBatchGrad gSamples) t ω)
          (gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω))) ∂μ := by
  intro C₇
  have hMval := sum_MVal_le_miniBatch hT hα hβ0 hβ1 hθ hθ_ge hγ hα_eq hβ_eq hθ_eq hM
  have hsum_ng := expected_sum_normalizedGrad_sq_le_miniBatch_repaired hd hT hθ hθ_ge hθ_eq hM
  have hθ_pos : 0 < 1 - θVal / (T : ℝ) := by linarith
  have hγ_nn : 0 ≤ gammaVal βVal (1 - θVal / (T : ℝ)) := by
    rw [gammaVal_def]; exact div_nonneg (sq_nonneg _) hθ_pos.le
  have hmul := mul_le_mul_of_nonneg_left hsum_ng
    (constC7_nonneg hα.le hθ hM.lipschitz_grad.nonneg hβ0 hβ1 hγ_nn hγ hM.G_nonneg)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hfac_nn : 0 ≤ 2 * θVal / ((d : ℝ) * ε * (T : ℝ)) := by have := hM.eps_pos; positivity
  rw [Real.sqrt_mul (Real.sqrt_nonneg _), sqrt_mul_sqrt_eq_rpow_fourth hfac_nn] at hmul
  linarith

/-! ### 2. Lemma `multitau` / `lemma5`: Root-Sum Gradient Bound -/

private theorem integrable_sqrt_of_integrable_nonneg {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Integrable g μ) (hg_nn : ∀ ω, 0 ≤ g ω) :
    Integrable (fun ω => Real.sqrt (g ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hg).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (Real.sqrt (g ω) - 1), Real.sq_sqrt (hg_nn ω)]

/-- Lemma `multitau` / `lemma5` (`sample.tex:635-642, 2010-2057`):
`(E[√(∑_{t=1}^T ‖∇f(x_t)‖^2)])^2 ≤`
`(C₈ + C₉ E[√(∑_{t=1}^T ‖∇f(x_t)‖^2)]) E[∑_{t=1}^T ‖∇f(x_t)‖_{η̂_t}^2]`. -/
theorem sq_expected_sqrt_sum_grad_sq_le (hd : 1 ≤ d) {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε αVal βVal θVal : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s T : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : 1 ≤ T) (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hα_eq : α = fun _ => αVal / Real.sqrt T)
    (hβ_eq : β = fun _ => βVal)
    (hθ_eq : θ = fun _ => 1 - θVal / (T : ℝ))
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples) :
    (∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T,
        ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2) ∂μ) ^ 2 ≤
      (constC8 T s d σ θVal ε αVal +
        constC9 θVal αVal * ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T,
          ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2) ∂μ) *
      ∫ ω, (∑ t ∈ Finset.Icc 1 T, weightedNormSq
        (etaHatSeq ℱ μ α θ ε (miniBatchGrad gSamples) t ω)
        (gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω))) ∂μ := by
  subst hα_eq hβ_eq hθ_eq
  let θLim : ℝ := 1 - θVal / (T : ℝ)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hM.s_pos
  have hθ_pos : 0 < θLim := by linarith
  have hθ_lt : θLim < 1 := by dsimp only [θLim]; linarith [div_pos hθ hT_pos]
  have h1θ_eq : 1 - θLim = θVal / (T : ℝ) := by dsimp only [θLim]; ring
  have hR := paramRestrictions_mb hT hα hβ0 hβ1 hθ hθ_pos hγ
  have hC : ThetaCutoff (fun _ => θLim) βVal θLim 0 :=
    thetaCutoff_const hR.betaMax_sq_lt_thetaLim
  have hA := hM.toAdamAssumptions
  set gBar := miniBatchGrad gSamples
  set grad : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω => gradient f (xSeq (fun _ => αVal / Real.sqrt T) (fun _ => βVal)
      (fun _ => θLim) ε x₁ gBar t ω)
  have hIcc_ne : (Finset.Icc 1 T).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  set U : Ω → ℝ := fun ω => Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖grad t ω‖ ^ 2)
  set W : Ω → ℝ := (Finset.Icc 1 T).sup' hIcc_ne
    (fun t ω => Real.sqrt (l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω)))
  have hl1_pos : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      0 < l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω) := fun t ht ω => by
    rw [l1Norm_def]
    exact Finset.sum_pos (fun k _ => abs_pos.mpr (ne_of_gt
      (vHatSeq_pos ℱ μ hR.theta_pos hR.theta_lt_one hA.eps_pos gBar
        (Finset.mem_Icc.mp ht).1 ω k))) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hW_pos : ∀ ω, 0 < W ω := fun ω => by
    have h1 := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
    dsimp only [W]; rw [Finset.sup'_apply]
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (hl1_pos 1 h1 ω))
      (Finset.le_sup' (fun t => Real.sqrt (l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω))) h1)
  have hW_ge : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      Real.sqrt (l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω)) ≤ W ω := fun t ht ω => by
    dsimp only [W]; rw [Finset.sup'_apply]
    exact Finset.le_sup' (fun s => Real.sqrt (l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar s ω))) ht
  have hgrad_sq_int : ∀ t ≥ 1, Integrable (fun ω => ‖grad t ω‖ ^ 2) μ := fun t ht =>
    norm_grad_xSeq_sq_integrable_of_miniBatch hM ht
  have hU_int : Integrable U μ := integrable_sqrt_of_integrable_nonneg
    (integrable_finsetSum (Finset.Icc 1 T) fun t ht => hgrad_sq_int t (Finset.mem_Icc.mp ht).1)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_meas : Measurable[m₀] W := Finset.measurable_sup' hIcc_ne fun t _ => by
    have hv : StronglyMeasurable[m₀] (vHatSeq ℱ μ (fun _ => θLim) ε gBar t) :=
      (stronglyMeasurable_vHatSeq ℱ μ hA.g_meas t).mono (ℱ.le (t - 1))
    refine Real.continuous_sqrt.measurable.comp ?_
    simp_rw [l1Norm_def]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ =>
      continuous_abs.comp_stronglyMeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hv)).measurable
  have hW_int : Integrable W μ := by
    refine (integrable_finsetSum (Finset.Icc 1 T) fun t ht =>
      integrable_sqrt_of_integrable_nonneg
        (integrable_l1Norm_vHatSeq hR hA (Finset.mem_Icc.mp ht).1)
        (fun ω => (hl1_pos t ht ω).le)).mono'
      hW_meas.stronglyMeasurable.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hW_pos ω)]; dsimp only [W]; rw [Finset.sup'_apply]
    exact Finset.sup'_le hIcc_ne _ fun t ht => Finset.single_le_sum
      (f := fun s => Real.sqrt (l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar s ω)))
      (fun _ _ => Real.sqrt_nonneg _) ht
  have hdom : ∀ ω, U ω ^ 2 / W ω ≤
      (Real.sqrt T / αVal) * ∑ t ∈ Finset.Icc 1 T,
        weightedNormSq (etaHatSeq ℱ μ (fun _ => αVal / Real.sqrt T)
          (fun _ => θLim) ε gBar t ω) (grad t ω) := fun ω => by
    rw [show U ω ^ 2 = ∑ t ∈ Finset.Icc 1 T, ‖grad t ω‖ ^ 2 from
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => le_trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (hl1_pos t ht ω))
        (hW_ge t ht ω)) ?_
    have ht1 := (Finset.mem_Icc.mp ht).1
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div, weightedNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs, etaHatSeq_apply]
    have hvh_pos := vHatSeq_pos ℱ μ hR.theta_pos hR.theta_lt_one hA.eps_pos gBar ht1 ω k
    have hvh_le : vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω k ≤
        l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω) := by
      rw [l1Norm_def]
      have hmem := Finset.single_le_sum
        (f := fun j : Fin d => |vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      rwa [abs_of_pos hvh_pos] at hmem
    have hmul := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hvh_pos) (Real.sqrt_le_sqrt hvh_le))
      (sq_nonneg (grad t ω k))
    have hα_ne := hα.ne'; have hsT_ne := (Real.sqrt_pos.mpr hT_pos).ne'
    calc (grad t ω k) ^ 2 / Real.sqrt (l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω))
        = (grad t ω k) ^ 2 *
            (1 / Real.sqrt (l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω))) := by ring
      _ ≤ (grad t ω k) ^ 2 *
            (1 / Real.sqrt (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω k)) := hmul
      _ = Real.sqrt T / αVal *
            ((αVal / Real.sqrt T / Real.sqrt (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω k)) *
              (grad t ω k) ^ 2) := by field_simp
  have hw_sum_int : Integrable (fun ω => ∑ t ∈ Finset.Icc 1 T,
      weightedNormSq (etaHatSeq ℱ μ (fun _ => αVal / Real.sqrt T) (fun _ => θLim) ε gBar t ω)
        (grad t ω)) μ :=
    integrable_finsetSum (Finset.Icc 1 T) fun t ht =>
      integrable_weightedNormSq_grad_etaHat hR hC hA (Finset.mem_Icc.mp ht).1
  have hUW_int : Integrable (fun ω => U ω ^ 2 / W ω) μ :=
    (hw_sum_int.const_mul (Real.sqrt T / αVal)).mono'
      ((hU_int.aemeasurable.pow_const 2).div hW_int.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hW_pos ω).le)]
        exact hdom ω)
  have hEUW_le : ∫ ω, U ω ^ 2 / W ω ∂μ ≤
      (Real.sqrt T / αVal) * ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        weightedNormSq (etaHatSeq ℱ μ (fun _ => αVal / Real.sqrt T) (fun _ => θLim) ε gBar t ω)
          (grad t ω)) ∂μ := by
    rw [← integral_const_mul]; exact integral_mono hUW_int (hw_sum_int.const_mul _) hdom
  set M₁ : Ω → ℝ := fun ω =>
    2 * (θVal / (T : ℝ)) * ∑ k ∈ Finset.Icc 1 (T - 1), ‖gBar k ω - grad k ω‖ ^ 2 +
      2 * (θVal / (T : ℝ)) * (σ ^ 2 / (s : ℝ)) + ε * (d : ℝ)
  set M₂ : Ω → ℝ := fun ω => 2 * (θVal / (T : ℝ)) * ∑ k ∈ Finset.Icc 1 T, ‖grad k ω‖ ^ 2
  have hM₁_nn : ∀ ω, 0 ≤ M₁ ω := fun ω => by
    have h1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc 1 (T - 1)) =>
      sq_nonneg ‖gBar k ω - grad k ω‖
    have h2 : 0 ≤ σ ^ 2 / (s : ℝ) := div_nonneg (sq_nonneg _) hs_pos.le
    have := hM.eps_pos; dsimp only [M₁]; positivity
  have hM₂_nn : ∀ ω, 0 ≤ M₂ ω := fun ω =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdiff_sq_int : ∀ k ∈ Finset.Icc 1 T, Integrable (fun ω => ‖gBar k ω - grad k ω‖ ^ 2) μ :=
    fun k hk => by
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hm1 : AEStronglyMeasurable (gBar k) μ :=
        ((stronglyMeasurable_miniBatchGrad hM.sample_meas hk1).mono (ℱ.le k)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (grad k) μ :=
        ((hM.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
          (stronglyMeasurable_xSeq (fun n hn =>
            stronglyMeasurable_miniBatchGrad hM.sample_meas hn) k)).mono
          (ℱ.le (k - 1))).aestronglyMeasurable
      refine (((hA.g_sq_integrable k hk1).add (hgrad_sq_int k hk1)).const_mul 2).mono'
        ((hm1.sub hm2).norm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
      have htri := norm_sub_le (gBar k ω) (grad k ω)
      nlinarith [sq_nonneg (‖gBar k ω‖ - ‖grad k ω‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hsub_int :
      Integrable (fun ω => ∑ k ∈ Finset.Icc 1 (T - 1), ‖gBar k ω - grad k ω‖ ^ 2) μ :=
    integrable_finsetSum (Finset.Icc 1 (T - 1)) fun k hk =>
      hdiff_sq_int k (Finset.Icc_subset_Icc_right (Nat.sub_le T 1) hk)
  have hM₁_int : Integrable M₁ μ :=
    ((hsub_int.const_mul _).add (integrable_const _)).add (integrable_const _)
  have hEM₁_le : ∫ ω, M₁ ω ∂μ ≤ 2 * σ ^ 2 * θVal / (s : ℝ) + ε * (d : ℝ) := by
    dsimp only [M₁]
    have hint1 : Integrable (fun ω => 2 * (θVal / (T : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (T - 1), ‖gBar k ω - grad k ω‖ ^ 2) μ := hsub_int.const_mul _
    have hint2 : Integrable (fun ω => 2 * (θVal / (T : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (T - 1), ‖gBar k ω - grad k ω‖ ^ 2 +
        2 * (θVal / (T : ℝ)) * (σ ^ 2 / (s : ℝ))) μ := hint1.add (integrable_const _)
    rw [integral_add hint2 (integrable_const _), integral_add hint1 (integrable_const _),
      integral_const_mul, integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
      integral_finsetSum (Finset.Icc 1 (T - 1)) fun k hk =>
        hdiff_sq_int k (Finset.Icc_subset_Icc_right (Nat.sub_le T 1) hk)]
    have hsum_var : ∑ k ∈ Finset.Icc 1 (T - 1), ∫ ω, ‖gBar k ω - grad k ω‖ ^ 2 ∂μ ≤
        ((T - 1 : ℕ) : ℝ) * (σ ^ 2 / (s : ℝ)) :=
      le_trans (Finset.sum_le_sum fun k hk =>
          expected_norm_miniBatchGrad_sub_grad_sq_le hM (Finset.mem_Icc.mp hk).1)
        (le_of_eq (by simp [Finset.sum_const, Nat.card_Icc]))
    have h1 := mul_le_mul_of_nonneg_left hsum_var (by positivity : 0 ≤ 2 * (θVal / (T : ℝ)))
    have hT_sub : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by rw [Nat.cast_sub hT, Nat.cast_one]; ring
    have hT_ne := hT_pos.ne'; have hs_ne := hs_pos.ne'
    have heq : 2 * (θVal / (T : ℝ)) * (((T - 1 : ℕ) : ℝ) * (σ ^ 2 / (s : ℝ))) +
          2 * (θVal / (T : ℝ)) * (σ ^ 2 / (s : ℝ)) + ε * (d : ℝ) =
        2 * σ ^ 2 * θVal / (s : ℝ) + ε * (d : ℝ) := by
      rw [show 2 * (θVal / (T : ℝ)) * (((T - 1 : ℕ) : ℝ) * (σ ^ 2 / (s : ℝ))) +
            2 * (θVal / (T : ℝ)) * (σ ^ 2 / (s : ℝ)) =
          2 * (θVal / (T : ℝ)) * ((((T - 1 : ℕ) : ℝ) + 1) * (σ ^ 2 / (s : ℝ))) by ring, hT_sub]
      field_simp
    linarith
  have hl1_bound_ae : ∀ t ∈ Finset.Icc 1 T,
      ∀ᵐ ω ∂μ, l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω) ≤ M₁ ω + M₂ ω := by
    intro t ht; obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have hce_sum : (∑ k : Fin d, μ[fun ω' => (gBar t ω' k) ^ 2 | ℱ (t - 1)]) =ᵐ[μ]
        μ[fun ω' => ‖gBar t ω'‖ ^ 2 | ℱ (t - 1)] := by
      have h1 := (condExp_finsetSum (s := Finset.univ)
        (fun k _ => integrable_g_coord_sq hA ht1 k) (ℱ (t - 1))).symm
      rwa [show (∑ k : Fin d, fun ω' => (gBar t ω' k) ^ 2) = fun ω' => ‖gBar t ω'‖ ^ 2 from
        funext fun ω' => by
          rw [Finset.sum_apply, EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]] at h1
    have hce_g_le : μ[fun ω' => ‖gBar t ω'‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ]
        fun ω => 2 * (σ ^ 2 / (s : ℝ)) + 2 * ‖grad t ω‖ ^ 2 := by
      have hrhs_int :
          Integrable (fun ω' => 2 * ‖gBar t ω' - grad t ω'‖ ^ 2 + 2 * ‖grad t ω'‖ ^ 2) μ :=
        ((hdiff_sq_int t ht).const_mul 2).add ((hgrad_sq_int t ht1).const_mul 2)
      have hmono := condExp_mono (m := ℱ (t - 1)) (hA.g_sq_integrable t ht1) hrhs_int
        (Filter.Eventually.of_forall fun ω' => by
          have htri : ‖gBar t ω'‖ ≤ ‖gBar t ω' - grad t ω'‖ + ‖grad t ω'‖ := by
            simpa [sub_add_cancel] using norm_add_le (gBar t ω' - grad t ω') (grad t ω')
          nlinarith [sq_nonneg (‖gBar t ω' - grad t ω'‖ - ‖grad t ω'‖),
            pow_le_pow_left₀ (norm_nonneg _) htri 2])
      have hadd := condExp_add ((hdiff_sq_int t ht).const_mul 2) ((hgrad_sq_int t ht1).const_mul 2)
        (ℱ (t - 1))
      have hs1 := condExp_smul (μ := μ) (2 : ℝ) (fun ω' => ‖gBar t ω' - grad t ω'‖ ^ 2)
        (ℱ (t - 1))
      have hs2 : μ[fun ω' => 2 * ‖grad t ω'‖ ^ 2 | ℱ (t - 1)] = fun ω' => 2 * ‖grad t ω'‖ ^ 2 :=
        condExp_of_stronglyMeasurable (ℱ.le (t - 1))
          (((hM.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
            (stronglyMeasurable_xSeq hA.g_meas t)).norm.pow 2).const_mul 2)
          ((hgrad_sq_int t ht1).const_mul 2)
      filter_upwards [hmono, hadd, hs1, condExp_norm_miniBatchGrad_sub_grad_sq_le hM ht1] with
        ω ha hb hc hd_var
      have hb' : μ[fun ω' => 2 * ‖gBar t ω' - grad t ω'‖ ^ 2 + 2 * ‖grad t ω'‖ ^ 2 |
          ℱ (t - 1)] ω = μ[fun ω' => 2 * ‖gBar t ω' - grad t ω'‖ ^ 2 | ℱ (t - 1)] ω +
            μ[fun ω' => 2 * ‖grad t ω'‖ ^ 2 | ℱ (t - 1)] ω := hb
      have hc' : μ[fun ω' => 2 * ‖gBar t ω' - grad t ω'‖ ^ 2 | ℱ (t - 1)] ω =
          2 * μ[fun ω' => ‖gBar t ω' - grad t ω'‖ ^ 2 | ℱ (t - 1)] ω := hc
      change μ[fun ω' => ‖gBar t ω'‖ ^ 2 | ℱ (t - 1)] ω ≤ _
      have h2 := ha.trans_eq (by rw [hb', hc', hs2])
      nlinarith [show μ[fun ω' => ‖gBar t ω' - grad t ω'‖ ^ 2 | ℱ (t - 1)] ω ≤
        σ ^ 2 / (s : ℝ) from hd_var]
    have hce_coords : ∀ᵐ ω ∂μ, ∀ k : Fin d,
        deltaSqSeq ℱ μ gBar t ω k = μ[fun ω' => (gBar t ω' k) ^ 2 | ℱ (t - 1)] ω :=
      ae_all_iff.mpr fun k => deltaSqSeq_ae_eq_condExp t k
    filter_upwards [hce_coords, hce_sum, hce_g_le] with ω hck hcs hcg
    have hdelta_sum : ∑ k : Fin d, deltaSqSeq ℱ μ gBar t ω k ≤
        2 * (σ ^ 2 / (s : ℝ)) + 2 * ‖grad t ω‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun k _ => hck k, ← Finset.sum_apply]; exact hcs ▸ hcg
    have hvprev_sum : ∑ k : Fin d, vSeq (fun _ => θLim) ε gBar (t - 1) ω k ≤
        ε * (d : ℝ) + (θVal / (T : ℝ)) * ∑ j ∈ Finset.Icc 1 (t - 1), ‖gBar j ω‖ ^ 2 := by
      have hcoord : ∀ k : Fin d, vSeq (fun _ => θLim) ε gBar (t - 1) ω k ≤
          ε + (θVal / (T : ℝ)) * ∑ j ∈ Finset.Icc 1 (t - 1), (gBar j ω k) ^ 2 := fun k => by
        rw [vSeq_def, adamV_eq_sum]
        have htp0 : thetaProd (fun _ => θLim) (t - 1) 0 * ε ≤ ε :=
          mul_le_of_le_one_left hM.eps_pos.le (prod_theta_le_one hR.theta_pos hR.theta_lt_one _ _)
        have hsum_j : ∑ j ∈ Finset.Icc 1 (t - 1),
              thetaProd (fun _ => θLim) (t - 1) j * (1 - θLim) * (gBar j ω k) ^ 2 ≤
            (θVal / (T : ℝ)) * ∑ j ∈ Finset.Icc 1 (t - 1), (gBar j ω k) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          rw [← h1θ_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sub_nonneg.mpr hθ_lt.le)
            (prod_theta_le_one hR.theta_pos hR.theta_lt_one (t - 1) j)) (sq_nonneg _)
        linarith
      calc _ ≤ ∑ k : Fin d, (ε + (θVal / (T : ℝ)) *
              ∑ j ∈ Finset.Icc 1 (t - 1), (gBar j ω k) ^ 2) :=
            Finset.sum_le_sum fun k _ => hcoord k
        _ = ε * (d : ℝ) + (θVal / (T : ℝ)) * ∑ j ∈ Finset.Icc 1 (t - 1), ‖gBar j ω‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
            rw [show (d : ℝ) * ε = ε * (d : ℝ) by ring]; congr 1; congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
    have hl1_eq : l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω) =
        θLim * ∑ k : Fin d, vSeq (fun _ => θLim) ε gBar (t - 1) ω k +
          (1 - θLim) * ∑ k : Fin d, deltaSqSeq ℱ μ gBar t ω k := by
      rw [l1Norm_def, Finset.sum_congr rfl fun k _ => by
        rw [abs_of_pos (vHatSeq_pos ℱ μ hR.theta_pos hR.theta_lt_one hA.eps_pos gBar ht1 ω k),
          vHatSeq_apply], Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_j_split : ∑ j ∈ Finset.Icc 1 (t - 1), ‖gBar j ω‖ ^ 2 ≤
        2 * ∑ j ∈ Finset.Icc 1 (T - 1), ‖gBar j ω - grad j ω‖ ^ 2 +
          2 * ∑ j ∈ Finset.Icc 1 (t - 1), ‖grad j ω‖ ^ 2 := by
      have h1 : ∑ j ∈ Finset.Icc 1 (t - 1), ‖gBar j ω‖ ^ 2 ≤
          2 * ∑ j ∈ Finset.Icc 1 (t - 1), ‖gBar j ω - grad j ω‖ ^ 2 +
            2 * ∑ j ∈ Finset.Icc 1 (t - 1), ‖grad j ω‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have htri : ‖gBar j ω‖ ≤ ‖gBar j ω - grad j ω‖ + ‖grad j ω‖ := by
          simpa [sub_add_cancel] using norm_add_le (gBar j ω - grad j ω) (grad j ω)
        nlinarith [sq_nonneg (‖gBar j ω - grad j ω‖ - ‖grad j ω‖),
          pow_le_pow_left₀ (norm_nonneg _) htri 2]
      linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => ‖gBar j ω - grad j ω‖ ^ 2)
        (Finset.Icc_subset_Icc_right (a := 1) (Nat.sub_le_sub_right htT 1))
        fun _ _ _ => sq_nonneg _]
    have hgrad_t_split : ∑ j ∈ Finset.Icc 1 (t - 1), ‖grad j ω‖ ^ 2 + ‖grad t ω‖ ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 T, ‖grad j ω‖ ^ 2 := by
      have hsucc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show ∑ j ∈ Finset.Icc 1 (t - 1), ‖grad j ω‖ ^ 2 + ‖grad t ω‖ ^ 2 =
          ∑ j ∈ Finset.Icc 1 t, ‖grad j ω‖ ^ 2 by
        rw [hsucc, Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]; ring]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right htT)
        (fun _ _ _ => sq_nonneg _)
    have hcomb1 : θLim * (ε * (d : ℝ) +
          (θVal / (T : ℝ)) * ∑ j ∈ Finset.Icc 1 (t - 1), ‖gBar j ω‖ ^ 2) ≤
        ε * (d : ℝ) + (θVal / (T : ℝ)) * ∑ j ∈ Finset.Icc 1 (t - 1), ‖gBar j ω‖ ^ 2 :=
      mul_le_of_le_one_left (add_nonneg (mul_nonneg hM.eps_pos.le (Nat.cast_nonneg _))
        (mul_nonneg (div_nonneg hθ.le hT_pos.le)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))) hθ_lt.le
    calc l1Norm (vHatSeq ℱ μ (fun _ => θLim) ε gBar t ω)
        ≤ (ε * (d : ℝ) + (θVal / (T : ℝ)) * ∑ j ∈ Finset.Icc 1 (t - 1), ‖gBar j ω‖ ^ 2) +
            (θVal / (T : ℝ)) * (2 * (σ ^ 2 / (s : ℝ)) + 2 * ‖grad t ω‖ ^ 2) := by
          rw [hl1_eq]
          refine add_le_add (le_trans (mul_le_mul_of_nonneg_left hvprev_sum hθ_pos.le) hcomb1) ?_
          rw [h1θ_eq]; exact mul_le_mul_of_nonneg_left hdelta_sum (div_pos hθ hT_pos).le
      _ ≤ (ε * (d : ℝ) + (θVal / (T : ℝ)) *
            (2 * ∑ j ∈ Finset.Icc 1 (T - 1), ‖gBar j ω - grad j ω‖ ^ 2 +
              2 * ∑ j ∈ Finset.Icc 1 (t - 1), ‖grad j ω‖ ^ 2)) +
            (θVal / (T : ℝ)) * (2 * (σ ^ 2 / (s : ℝ)) + 2 * ‖grad t ω‖ ^ 2) := by gcongr
      _ = 2 * (θVal / (T : ℝ)) * ∑ j ∈ Finset.Icc 1 (T - 1), ‖gBar j ω - grad j ω‖ ^ 2 +
            2 * (θVal / (T : ℝ)) * (σ ^ 2 / (s : ℝ)) + ε * (d : ℝ) +
            2 * (θVal / (T : ℝ)) *
              (∑ j ∈ Finset.Icc 1 (t - 1), ‖grad j ω‖ ^ 2 + ‖grad t ω‖ ^ 2) := by ring
      _ ≤ M₁ ω + M₂ ω := by dsimp only [M₁, M₂]; gcongr
  have hW_ae : ∀ᵐ ω ∂μ, W ω ≤ Real.sqrt (M₁ ω) + Real.sqrt (M₂ ω) := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.Icc 1 T))).mpr hl1_bound_ae] with
      ω hω
    dsimp only [W]; rw [Finset.sup'_apply]
    refine Finset.sup'_le hIcc_ne _ fun t ht => (Real.sqrt_le_sqrt (hω t ht)).trans ?_
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_sq,
      Real.sq_sqrt (hM₁_nn ω), Real.sq_sqrt (hM₂_nn ω)]
    linarith [mul_nonneg (Real.sqrt_nonneg (M₁ ω)) (Real.sqrt_nonneg (M₂ ω))]
  have hsM₁_int : Integrable (fun ω => Real.sqrt (M₁ ω)) μ :=
    integrable_sqrt_of_integrable_nonneg hM₁_int hM₁_nn
  have hEW_le : ∫ ω, W ω ∂μ ≤
      Real.sqrt (2 * σ ^ 2 * θVal / (s : ℝ) + ε * (d : ℝ)) +
        Real.sqrt (2 * θVal / (T : ℝ)) * ∫ ω, U ω ∂μ := by
    have hM₂_eq : (fun ω => Real.sqrt (M₂ ω)) = fun ω => Real.sqrt (2 * θVal / (T : ℝ)) * U ω := by
      funext ω; dsimp only [M₂, U]; rw [← mul_div_assoc, Real.sqrt_mul (by positivity)]
    have hmono := integral_mono_ae hW_int
      (hsM₁_int.add (by rw [hM₂_eq]; exact hU_int.const_mul _)) hW_ae
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hsM₁_int (by rw [hM₂_eq]; exact hU_int.const_mul _),
      hM₂_eq, integral_const_mul] at hmono
    linarith [le_trans (integral_sqrt_le_sqrt_integral hM₁_int hM₁_nn) (Real.sqrt_le_sqrt hEM₁_le)]
  have hcs := sq_integral_le_integral_div_mul_integral
    (fun _ => Real.sqrt_nonneg _) hW_pos hU_int hUW_int hW_int
  have hEW_nn : 0 ≤ ∫ ω, W ω ∂μ := integral_nonneg fun ω => (hW_pos ω).le
  have hw_nn : 0 ≤ ∫ ω, (∑ t ∈ Finset.Icc 1 T,
      weightedNormSq (etaHatSeq ℱ μ (fun _ => αVal / Real.sqrt T) (fun _ => θLim) ε gBar t ω)
        (grad t ω)) ∂μ :=
    integral_nonneg fun ω => Finset.sum_nonneg fun t ht => by
      rw [weightedNormSq_def]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (etaHatSeq_nonneg ℱ μ hR.alpha_pos (Finset.mem_Icc.mp ht).1 ω k) (sq_nonneg _)
  have hpref_eq1 :
      Real.sqrt (2 * σ ^ 2 * θVal / (s : ℝ) + ε * (d : ℝ)) * (Real.sqrt T / αVal) =
        constC8 T s d σ θVal ε αVal := by
    rw [constC8_def]; have hs_ne := hs_pos.ne'
    have hnum_nn : 0 ≤ 2 * σ ^ 2 * θVal + ε * (s : ℝ) * (d : ℝ) := by
      have := hM.eps_pos; positivity
    rw [show 2 * σ ^ 2 * θVal / (s : ℝ) + ε * (d : ℝ) =
      (2 * σ ^ 2 * θVal + ε * (s : ℝ) * (d : ℝ)) / (s : ℝ) by field_simp,
      Real.sqrt_div hnum_nn]; ring
  have hpref_eq2 : Real.sqrt (2 * θVal / (T : ℝ)) * (Real.sqrt T / αVal) = constC9 θVal αVal := by
    rw [constC9_def, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq hα.le]
    have hsT_ne := (Real.sqrt_pos.mpr hT_pos).ne'; field_simp
  refine le_trans hcs (le_trans (mul_le_mul hEUW_le hEW_le hEW_nn
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hα.le) hw_nn)) ?_)
  rw [← hpref_eq1, ← hpref_eq2]
  exact le_of_eq (by dsimp only [U, grad, θLim]; ring)

/-! ### 3. Theorem 2 (`minibatchtheorem`): Repaired Convergence & Scaling -/

private theorem exists_min_integral_le_div_sqrt {T : ℕ} (hT : 1 ≤ T)
    {μ : Measure[m₀] Ω} (u : ℕ → Ω → ℝ)
    (hu_nn : ∀ t ∈ Finset.Icc 1 T, ∀ ω, 0 ≤ u t ω)
    (hu_int : ∀ t ∈ Finset.Icc 1 T, Integrable (u t) μ)
    (hsum_int : Integrable (fun ω => Real.sqrt (∑ t ∈ Finset.Icc 1 T, u t ω ^ 2)) μ) :
    ∃ t ∈ Finset.Icc 1 T,
      ∫ ω, u t ω ∂μ ≤ (Real.sqrt T)⁻¹ *
        ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T, u t ω ^ 2) ∂μ := by
  let a : ℕ → ℝ := fun t => ∫ ω, u t ω ∂μ
  let S2 : ℝ := ∑ t ∈ Finset.Icc 1 T, a t ^ 2
  let S : ℝ := Real.sqrt S2
  let rhs : ℝ := ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T, u t ω ^ 2) ∂μ
  have hIcc_ne : (Finset.Icc 1 T).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have ha_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t := fun t ht => integral_nonneg (hu_nn t ht)
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs_nn : 0 ≤ rhs := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hS_le : S ≤ rhs := by
    by_cases hS0 : S = 0
    · linarith
    · have hS_pos : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS0)
      have hpoint : ∀ ω, ∑ t ∈ Finset.Icc 1 T, a t * u t ω ≤
          S * Real.sqrt (∑ t ∈ Finset.Icc 1 T, u t ω ^ 2) := fun ω => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T) a (fun t => u t ω)
        have hlhs_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, a t * u t ω :=
          Finset.sum_nonneg fun t ht => mul_nonneg (ha_nn t ht) (hu_nn t ht ω)
        have hsqrt := Real.sqrt_le_sqrt hcs
        rwa [Real.sqrt_sq hlhs_nn,
          Real.sqrt_mul hS2_nn (∑ t ∈ Finset.Icc 1 T, u t ω ^ 2)] at hsqrt
      have hint_l : Integrable (fun ω => ∑ t ∈ Finset.Icc 1 T, a t * u t ω) μ :=
        integrable_finsetSum (Finset.Icc 1 T) fun t ht => (hu_int t ht).const_mul (a t)
      have hmono := integral_mono hint_l (hsum_int.const_mul S) hpoint
      rw [integral_finsetSum (Finset.Icc 1 T) fun t ht => (hu_int t ht).const_mul (a t),
        integral_const_mul] at hmono
      have hsq : ∑ t ∈ Finset.Icc 1 T, ∫ ω, a t * u t ω ∂μ = S ^ 2 := by
        simp_rw [integral_const_mul]
        change ∑ t ∈ Finset.Icc 1 T, a t * a t = S ^ 2
        simp_rw [← sq]
        exact (Real.sq_sqrt hS2_nn).symm
      rw [hsq, sq] at hmono
      exact le_of_mul_le_mul_left hmono hS_pos
  obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 T) a hIcc_ne
  refine ⟨t₀, ht₀, ?_⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_sq : (T : ℝ) * a t₀ ^ 2 ≤ S2 := by
    calc (T : ℝ) * a t₀ ^ 2 = ∑ _t ∈ Finset.Icc 1 T, a t₀ ^ 2 := by
          simp [Finset.sum_const, Nat.card_Icc]
      _ ≤ ∑ t ∈ Finset.Icc 1 T, a t ^ 2 := Finset.sum_le_sum fun t ht =>
          pow_le_pow_left₀ (ha_nn t₀ ht₀) (hmin t ht) 2
  have hroot : Real.sqrt T * a t₀ ≤ S := by
    have h := Real.sqrt_le_sqrt hT_sq
    rwa [Real.sqrt_mul hT_pos.le, Real.sqrt_sq (ha_nn t₀ ht₀)] at h
  have h1 : Real.sqrt T * a t₀ ≤ rhs := le_trans hroot hS_le
  rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hT_pos)]
  linarith

/-- Repaired Theorem 2 (`minibatchtheorem`, `sample.tex:572-605, 2093-2174`):
under `α_t = αVal / √T`, `β_t = βVal < 1`, `θ_t = 1 - θVal / T ≥ 1/4`, `γ < 1`, and
`MiniBatchAssumptions`, there exists `t ∈ {1, ..., T}` with `E[‖∇f(x_t)‖] ≤ miniBatchBoundF`. -/
theorem minibatchtheorem_repaired (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T)
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε αVal βVal θVal : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hα_eq : α = fun _ => αVal / Real.sqrt T)
    (hβ_eq : β = fun _ => βVal)
    (hθ_eq : θ = fun _ => 1 - θVal / (T : ℝ))
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples) :
    let γ := gammaVal βVal (1 - θVal / (T : ℝ))
    let C₄ := constC4 f x₁ fStar
    let C₇ := constC7 αVal θVal L βVal γ G
    let C₈ := constC8 T s d σ θVal ε αVal
    let C₉ := constC9 θVal αVal
    let C₁₀ := constC10Repaired d s βVal C₄ C₇ θVal σ ε
    let C₁₁ := constC11Repaired T d βVal C₇ θVal ε
    ∃ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ∂μ ≤
        miniBatchBoundF T C₈ C₉ C₁₀ C₁₁ := by
  intro γ C₄ C₇ C₈ C₉ C₁₀ C₁₁
  have hθ_pos : 0 < 1 - θVal / (T : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hR : ParamRestrictions α β θ βVal (1 - θVal / (T : ℝ)) 1
      (fun _ => chiSeq α θ 1) := by
    rw [hα_eq, hβ_eq, hθ_eq]; exact paramRestrictions_mb hT hα hβ0 hβ1 hθ hθ_pos hγ
  have hC : ThetaCutoff θ βVal (1 - θVal / (T : ℝ)) 0 := by
    rw [hθ_eq]; exact thetaCutoff_const hR.betaMax_sq_lt_thetaLim
  have hA := hM.toAdamAssumptions
  have hdesc := descent_sum_bound hR hC hA T
  have hlem4 := sum_MVal_le_lemma4 hd hT hα hβ0 hβ1 hθ hθ_ge hγ hα_eq hβ_eq hθ_eq hM
  dsimp only at hlem4
  have hlem5 := sq_expected_sqrt_sum_grad_sq_le hd hT hα hβ0 hβ1 hθ hθ_ge hγ hα_eq hβ_eq hθ_eq hM
  set x : ℝ := ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T,
    ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2) ∂μ
  set W : ℝ := ∫ ω, (∑ t ∈ Finset.Icc 1 T,
    weightedNormSq (etaHatSeq ℱ μ α θ ε (miniBatchGrad gSamples) t ω)
      (gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω))) ∂μ
  have h1β : 0 < 1 - βVal := sub_pos.mpr hβ1
  have hW_le : W ≤ C₁₀ + C₁₁ * Real.sqrt x := by
    have hrearr : (1 - βVal) / 2 * W ≤ (C₄ + 4 * C₇ * (d : ℝ) * θVal +
          2 * C₇ * (d : ℝ) * (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4)) +
          2 * C₇ * (d : ℝ) * (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) ^ ((1 : ℝ) / 4) *
            Real.sqrt x := by
      have hC₄_eq : C₄ = f x₁ - fStar := constC4_def f x₁ fStar; linarith
    have hmul := mul_le_mul_of_nonneg_left hrearr (div_pos zero_lt_two h1β).le
    have h1β_ne := h1β.ne'
    rw [show 2 / (1 - βVal) * ((1 - βVal) / 2 * W) = W by field_simp,
      show 2 / (1 - βVal) * ((C₄ + 4 * C₇ * (d : ℝ) * θVal +
            2 * C₇ * (d : ℝ) * (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4)) +
          2 * C₇ * (d : ℝ) * (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) ^ ((1 : ℝ) / 4) *
            Real.sqrt x) = C₁₀ + C₁₁ * Real.sqrt x by
        dsimp only [C₁₀, C₁₁]; rw [constC10Repaired_def, constC11Repaired_def]; field_simp; ring]
      at hmul
    exact hmul
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; rw [gammaVal_def]; positivity
  have hC₄_nn : 0 ≤ C₄ := by dsimp only [C₄]; rw [constC4_def]; linarith [hM.lower_bound x₁]
  have hC₇_nn : 0 ≤ C₇ :=
    constC7_nonneg hα.le hθ hM.lipschitz_grad.nonneg hβ0 hβ1 hγ_nn hγ hM.G_nonneg
  have hx_le := quartic_sqrt_ineq_rpow (integral_nonneg fun _ => Real.sqrt_nonneg _)
    (constC8_nonneg T s d hα) constC9_nonneg
    (constC10Repaired_nonneg d s hβ1 hC₄_nn hC₇_nn hθ.le hM.eps_pos.le)
    (constC11Repaired_nonneg T d hβ1 hC₇_nn hθ.le hM.eps_pos.le)
    (le_trans hlem5 (mul_le_mul_of_nonneg_left hW_le
      (add_nonneg (constC8_nonneg T s d hα)
        (mul_nonneg constC9_nonneg (integral_nonneg fun _ => Real.sqrt_nonneg _)))))
  have hx_div : (Real.sqrt T)⁻¹ * x ≤ miniBatchBoundF T C₈ C₉ C₁₀ C₁₁ := by
    rw [miniBatchBoundF_def]
    exact mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  obtain ⟨t₀, ht₀, hmin⟩ := exists_min_integral_le_div_sqrt hT
    (fun t ω => ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖)
    (fun _ _ _ => norm_nonneg _)
    (fun t ht => integrable_norm_grad_xSeq hR hC hA (Finset.mem_Icc.mp ht).1)
    (integrable_sqrt_of_integrable_nonneg (integrable_finsetSum (Finset.Icc 1 T) fun t ht =>
      norm_grad_xSeq_sq_integrable_of_miniBatch hM (Finset.mem_Icc.mp ht).1)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact ⟨t₀, ht₀, le_trans hmin hx_div⟩

/-- `ε`-stationary form of `minibatchtheorem_repaired`: whenever `miniBatchBoundF ≤ εTarget`,
there exists an iterate `x_t` (`1 ≤ t ≤ T`) that is `εTarget`-stationary. -/
theorem minibatchtheorem_eps_stationary (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T)
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε αVal βVal θVal εTarget : ℝ}
    {α β θ : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hα_eq : α = fun _ => αVal / Real.sqrt T)
    (hβ_eq : β = fun _ => βVal)
    (hθ_eq : θ = fun _ => 1 - θVal / (T : ℝ))
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples)
    (hεT :
      let γ := gammaVal βVal (1 - θVal / (T : ℝ))
      let C₇ := constC7 αVal θVal L βVal γ G
      miniBatchBoundF T (constC8 T s d σ θVal ε αVal) (constC9 θVal αVal)
        (constC10Repaired d s βVal (constC4 f x₁ fStar) C₇ θVal σ ε)
        (constC11Repaired T d βVal C₇ θVal ε) ≤ εTarget) :
    ∃ t ∈ Finset.Icc 1 T,
      IsEpsStationary μ f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t) εTarget := by
  obtain ⟨t, ht, hbound⟩ :=
    minibatchtheorem_repaired hd hT hα hβ0 hβ1 hθ hθ_ge hγ hα_eq hβ_eq hθ_eq hM
  exact ⟨t, ht, (isEpsStationary_iff _ _ _ _).mpr (le_trans hbound hεT)⟩

end MiniBatchBounds

/-- Asymptotic scaling of the repaired Theorem 2 bound `miniBatchBoundF` when `ε = 1 / (s * d)`,
yielding a uniform prefactor `K > 0` independent of `T, s, d` (`sample.tex:584-591`). -/
theorem minibatchtheorem_asymptotic {αVal βVal θVal L G σ C₄ γ : ℝ}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hC₄ : 0 ≤ C₄) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ K > 0, ∀ {d s T : ℕ}, 1 ≤ d → 1 ≤ s → 1 ≤ T →
      let C₇ := constC7 αVal θVal L βVal γ G
      let ε := (1 : ℝ) / ((s : ℝ) * (d : ℝ))
      miniBatchBoundF T (constC8 T s d σ θVal ε αVal) (constC9 θVal αVal)
        (constC10Repaired d s βVal C₄ C₇ θVal σ ε) (constC11Repaired T d βVal C₇ θVal ε) ≤
        K * ((T : ℝ) ^ (-1 : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ 2 +
          (T : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) +
          (T : ℝ) ^ (-(1 : ℝ) / 3) * (s : ℝ) ^ (-(1 : ℝ) / 6) * (d : ℝ) ^ ((2 : ℝ) / 3) +
          (T : ℝ) ^ (-(1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
  let C₇ : ℝ := constC7 αVal θVal L βVal γ G
  let K₈ : ℝ := Real.sqrt (2 * σ ^ 2 * θVal + 1) / αVal
  let K₉ : ℝ := Real.sqrt (2 * θVal / αVal ^ 2)
  let K₁₀ : ℝ :=
    2 / (1 - βVal) * (C₄ + 4 * C₇ * θVal + 2 * C₇ * (1 + 2 * σ ^ 2) ^ ((1 : ℝ) / 4))
  let K₁₁ : ℝ := 4 * C₇ / (1 - βVal) * (2 * θVal) ^ ((1 : ℝ) / 4)
  let A₁ : ℝ := (4 * K₈ * K₁₀) ^ ((1 : ℝ) / 2)
  let A₂ : ℝ := (4 * K₈ * K₁₁) ^ ((2 : ℝ) / 3)
  let A₃ : ℝ := 4 * K₉ * K₁₀
  let A₄ : ℝ := (4 * K₉ * K₁₁) ^ 2
  let K : ℝ := max 1 (A₁ + A₂ + A₃ + A₄)
  have hC₇_nn : 0 ≤ C₇ := constC7_nonneg hα.le hθ hL hβ0 hβ1 hγ0 hγ1 hG
  have h1β : 0 < 1 - βVal := sub_pos.mpr hβ1
  have hK₈_nn : 0 ≤ K₈ := by dsimp only [K₈]; positivity
  have hK₉_nn : 0 ≤ K₉ := by dsimp only [K₉]; positivity
  have hK₁₀_nn : 0 ≤ K₁₀ := by
    dsimp only [K₁₀]
    have h1 : 0 ≤ (1 + 2 * σ ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    positivity
  have hK₁₁_nn : 0 ≤ K₁₁ := by
    dsimp only [K₁₁]
    have h1 : 0 ≤ (2 * θVal) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    positivity
  have hA₁_nn : 0 ≤ A₁ := Real.rpow_nonneg (by positivity) _
  have hA₂_nn : 0 ≤ A₂ := Real.rpow_nonneg (by positivity) _
  have hA₃_nn : 0 ≤ A₃ := by dsimp only [A₃]; positivity
  have hA₄_nn : 0 ≤ A₄ := sq_nonneg _
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {d s T} hd hs hT => ?_⟩
  intro C₇' ε
  change miniBatchBoundF T (constC8 T s d σ θVal ε αVal) (constC9 θVal αVal)
      (constC10Repaired d s βVal C₄ C₇ θVal σ ε) (constC11Repaired T d βVal C₇ θVal ε) ≤ _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_ne := hd_pos.ne'; have hs_ne := hs_pos.ne'; have hT_ne := hT_pos.ne'
  have hεsd : ε * (s : ℝ) * (d : ℝ) = 1 := by dsimp only [ε]; field_simp
  have hdεs : (d : ℝ) * ε * (s : ℝ) = 1 := by dsimp only [ε]; field_simp
  have hpow3 : ∀ {a b c p : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (a * b * c) ^ p = a ^ p * b ^ p * c ^ p := fun ha hb hc => by
    rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]
  have hC₈_eq : constC8 T s d σ θVal ε αVal =
      K₈ * (T : ℝ) ^ ((1 : ℝ) / 2) * (s : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [constC8_def, hεsd]; dsimp only [K₈]; simp_rw [Real.sqrt_eq_rpow]
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hs_pos.le]; ring
  have hC₉_eq : constC9 θVal αVal = K₉ := by rw [constC9_def]
  have hC₁₀_le : constC10Repaired d s βVal C₄ C₇ θVal σ ε ≤ K₁₀ * (d : ℝ) := by
    rw [constC10Repaired_def, hdεs, div_one]; dsimp only [K₁₀]
    have hC₄_le : C₄ ≤ C₄ * (d : ℝ) := le_mul_of_one_le_right hC₄ hd_ge1
    have hbr_eq :
        2 / (1 - βVal) * (C₄ * (d : ℝ) + 4 * C₇ * (d : ℝ) * θVal +
            2 * C₇ * (d : ℝ) * (1 + 2 * σ ^ 2) ^ ((1 : ℝ) / 4)) =
          2 / (1 - βVal) * (C₄ + 4 * C₇ * θVal + 2 * C₇ * (1 + 2 * σ ^ 2) ^ ((1 : ℝ) / 4)) *
            (d : ℝ) := by ring
    rw [← hbr_eq]; gcongr
  have hC₁₁_eq : constC11Repaired T d βVal C₇ θVal ε =
      K₁₁ * (d : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [constC11Repaired_def,
      show 2 * θVal / ((d : ℝ) * ε * (T : ℝ)) = 2 * θVal * ((s : ℝ) / (T : ℝ)) by
        dsimp only [ε]; field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hs_pos.le hT_pos.le,
      div_eq_mul_inv ((s : ℝ) ^ _), ← Real.rpow_neg hT_pos.le,
      show -((1 : ℝ) / 4) = -(1 : ℝ) / 4 by ring]
    dsimp only [K₁₁]; ring
  have hsT_eq : (Real.sqrt T)⁻¹ = (T : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT_pos.le, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]
  have hC₈_nn := constC8_nonneg T s d (σ := σ) (θVal := θVal) (ε := ε) hα
  have hC₁₀_nn := constC10Repaired_nonneg d s (σ := σ) (ε := ε) hβ1 hC₄ hC₇_nn hθ.le (by positivity)
  have ht1 : (Real.sqrt T)⁻¹ * (4 * constC8 T s d σ θVal ε αVal *
        constC10Repaired d s βVal C₄ C₇ θVal σ ε) ^ ((1 : ℝ) / 2) ≤
      A₁ * ((T : ℝ) ^ (-(1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hmul : 4 * constC8 T s d σ θVal ε αVal * constC10Repaired d s βVal C₄ C₇ θVal σ ε ≤
        (4 * K₈ * K₁₀) * ((T : ℝ) ^ ((1 : ℝ) / 2) * (s : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ)) := by
      rw [hC₈_eq]
      exact le_trans (mul_le_mul_of_nonneg_left hC₁₀_le (by positivity)) (le_of_eq (by ring))
    have hle := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by norm_num) hC₈_nn) hC₁₀_nn) hmul
        (by norm_num : (0 : ℝ) ≤ 1 / 2)) (inv_nonneg.mpr (Real.sqrt_nonneg (T : ℝ)))
    refine le_trans hle (le_of_eq ?_)
    rw [hsT_eq, Real.mul_rpow (by positivity) (by positivity),
      hpow3 (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg hs_pos.le _) hd_pos.le,
      ← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hs_pos.le]
    have hT_exp : (T : ℝ) ^ (-(1 : ℝ) / 2) * (T : ℝ) ^ (((1 : ℝ) / 2) * ((1 : ℝ) / 2)) =
        (T : ℝ) ^ (-(1 : ℝ) / 4) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hs_exp : (s : ℝ) ^ (-(1 : ℝ) / 2 * ((1 : ℝ) / 2)) = (s : ℝ) ^ (-(1 : ℝ) / 4) := by
      congr 1; norm_num
    calc _ = A₁ * (((T : ℝ) ^ (-(1 : ℝ) / 2) * (T : ℝ) ^ (((1 : ℝ) / 2) * ((1 : ℝ) / 2))) *
            (s : ℝ) ^ (-(1 : ℝ) / 2 * ((1 : ℝ) / 2)) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
          dsimp only [A₁]; ring
      _ = _ := by rw [hT_exp, hs_exp]
  have ht2 : (Real.sqrt T)⁻¹ * (4 * constC8 T s d σ θVal ε αVal *
        constC11Repaired T d βVal C₇ θVal ε) ^ ((2 : ℝ) / 3) ≤
      A₂ * ((T : ℝ) ^ (-(1 : ℝ) / 3) * (s : ℝ) ^ (-(1 : ℝ) / 6) * (d : ℝ) ^ ((2 : ℝ) / 3)) := by
    refine le_of_eq ?_
    rw [hC₈_eq, hC₁₁_eq, hsT_eq]
    have hTc : (T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ (-(1 : ℝ) / 4) = (T : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hT_pos]; norm_num
    have hsc : (s : ℝ) ^ (-(1 : ℝ) / 2) * (s : ℝ) ^ ((1 : ℝ) / 4) = (s : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [← Real.rpow_add hs_pos]; norm_num
    have hre : 4 * (K₈ * (T : ℝ) ^ ((1 : ℝ) / 2) * (s : ℝ) ^ (-(1 : ℝ) / 2)) *
          (K₁₁ * (d : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ (-(1 : ℝ) / 4)) =
        (4 * K₈ * K₁₁) * ((T : ℝ) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4) * (d : ℝ)) := by
      calc _ = (4 * K₈ * K₁₁) * (((T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ (-(1 : ℝ) / 4)) *
              ((s : ℝ) ^ (-(1 : ℝ) / 2) * (s : ℝ) ^ ((1 : ℝ) / 4)) * (d : ℝ)) := by ring
        _ = _ := by rw [hTc, hsc]
    rw [hre, Real.mul_rpow (by positivity) (by positivity),
      hpow3 (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg hs_pos.le _) hd_pos.le,
      ← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hs_pos.le]
    have hT_exp : (T : ℝ) ^ (-(1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 4 * ((2 : ℝ) / 3)) =
        (T : ℝ) ^ (-(1 : ℝ) / 3) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hs_exp : (s : ℝ) ^ (-(1 : ℝ) / 4 * ((2 : ℝ) / 3)) = (s : ℝ) ^ (-(1 : ℝ) / 6) := by
      congr 1; norm_num
    calc _ = A₂ * (((T : ℝ) ^ (-(1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 4 * ((2 : ℝ) / 3))) *
            (s : ℝ) ^ (-(1 : ℝ) / 4 * ((2 : ℝ) / 3)) * (d : ℝ) ^ ((2 : ℝ) / 3)) := by
          dsimp only [A₂]; ring
      _ = _ := by rw [hT_exp, hs_exp]
  have ht3 : (Real.sqrt T)⁻¹ * (4 * constC9 θVal αVal *
        constC10Repaired d s βVal C₄ C₇ θVal σ ε) ≤
      A₃ * ((T : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ)) := by
    rw [hC₉_eq, hsT_eq]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hC₁₀_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK₉_nn))
      (Real.rpow_nonneg hT_pos.le (-(1 : ℝ) / 2))
    dsimp only [A₃]; linarith
  have ht4 : (Real.sqrt T)⁻¹ * (4 * constC9 θVal αVal *
        constC11Repaired T d βVal C₇ θVal ε) ^ 2 ≤
      A₄ * ((T : ℝ) ^ (-1 : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ 2) := by
    refine le_of_eq ?_
    rw [hC₉_eq, hC₁₁_eq, hsT_eq]
    have hT_sq : ((T : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (T : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    have hs_sq : ((s : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (s : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    have hT_exp : (T : ℝ) ^ (-(1 : ℝ) / 2) * (T : ℝ) ^ (-(1 : ℝ) / 2) = (T : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hT_pos]; norm_num
    calc _ = A₄ * ((T : ℝ) ^ (-(1 : ℝ) / 2) * ((T : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 *
            ((s : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * (d : ℝ) ^ 2) := by dsimp only [A₄]; ring
      _ = A₄ * (((T : ℝ) ^ (-(1 : ℝ) / 2) * (T : ℝ) ^ (-(1 : ℝ) / 2)) *
            (s : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ 2) := by rw [hT_sq, hs_sq]
      _ = _ := by rw [hT_exp]
  have hK1 : A₁ ≤ K := le_trans (by linarith) (le_max_right 1 _)
  have hK2 : A₂ ≤ K := le_trans (by linarith) (le_max_right 1 _)
  have hK3 : A₃ ≤ K := le_trans (by linarith) (le_max_right 1 _)
  have hK4 : A₄ ≤ K := le_trans (by linarith) (le_max_right 1 _)
  rw [miniBatchBoundF_def, mul_add, mul_add, mul_add]
  calc _ ≤ A₁ * ((T : ℝ) ^ (-(1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 2)) +
          A₂ * ((T : ℝ) ^ (-(1 : ℝ) / 3) * (s : ℝ) ^ (-(1 : ℝ) / 6) * (d : ℝ) ^ ((2 : ℝ) / 3)) +
          A₃ * ((T : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ)) +
          A₄ * ((T : ℝ) ^ (-1 : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ 2) := by linarith
    _ ≤ K * _ + K * _ + K * _ + K * _ := by gcongr
    _ = _ := by ring

/-! ### 4. Proposition: Distributed Adam Equals Mini-Batch Adam (`sample.tex:699-701`) -/

section DistributedAdam

variable {d : ℕ} {Ω : Type*}

private theorem distributedAdamRun_zero {s : ℕ} (α β θ : ℕ → ℝ) (ε : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (wg : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    distributedAdamRun α β θ ε x₁ wg 0 ω = ⟨x₁, 0, WithLp.toLp 2 (fun _ => ε)⟩ := rfl

private theorem distributedAdamRun_succ {s : ℕ} (α β θ : ℕ → ℝ) (ε : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (wg : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (ω : Ω) :
    distributedAdamRun α β θ ε x₁ wg (n + 1) ω =
      distributedAdamRound (α (n + 1)) (β (n + 1)) (θ (n + 1))
        (distributedAdamRun α β θ ε x₁ wg n ω) (fun i => wg (n + 1) i ω) := rfl

private theorem distributedAdamRound_v (α_t β_t θ_t : ℝ) {s : ℕ}
    (st : ServerState d) (wg : Fin s → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (distributedAdamRound α_t β_t θ_t st wg).v k =
      θ_t * st.v k + (1 - θ_t) * (((s : ℝ)⁻¹ • ∑ i : Fin s, wg i) k) ^ 2 := rfl

private theorem distributedAdamRound_m (α_t β_t θ_t : ℝ) {s : ℕ}
    (st : ServerState d) (wg : Fin s → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (distributedAdamRound α_t β_t θ_t st wg).m k =
      β_t * st.m k + (1 - β_t) * (((s : ℝ)⁻¹ • ∑ i : Fin s, wg i) k) := rfl

private theorem distributedAdamRound_x (α_t β_t θ_t : ℝ) {s : ℕ}
    (st : ServerState d) (wg : Fin s → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (distributedAdamRound α_t β_t θ_t st wg).x k =
      st.x k - α_t * (distributedAdamRound α_t β_t θ_t st wg).m k /
        Real.sqrt ((distributedAdamRound α_t β_t θ_t st wg).v k) := rfl

/-- State correspondence between parameter-server Distributed Adam (`distributedAdamRun`,
Algorithm 3) and single-stream Mini-Batch Adam (`xSeq`, `mSeq`, `vSeq` on `miniBatchGrad`). -/
theorem distributedAdamRun_spec {s : ℕ} (α β θ : ℕ → ℝ) (ε : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d))
    (workerGrads : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    (distributedAdamRun α β θ ε x₁ workerGrads n ω).x =
        xSeq α β θ ε x₁ (miniBatchGrad workerGrads) (n + 1) ω ∧
      (distributedAdamRun α β θ ε x₁ workerGrads n ω).m =
        mSeq β (miniBatchGrad workerGrads) n ω ∧
      (distributedAdamRun α β θ ε x₁ workerGrads n ω).v =
        vSeq θ ε (miniBatchGrad workerGrads) n ω := by
  induction n with
  | zero =>
    rw [distributedAdamRun_zero]
    exact ⟨(xSeq_one α β θ ε x₁ _ ω).symm, by ext k; simp [mSeq_zero], by ext k; simp [vSeq_zero]⟩
  | succ m ih =>
    obtain ⟨ihX, ihM, ihV⟩ := ih
    have hv : (distributedAdamRun α β θ ε x₁ workerGrads (m + 1) ω).v =
        vSeq θ ε (miniBatchGrad workerGrads) (m + 1) ω := by
      ext k; rw [distributedAdamRun_succ, distributedAdamRound_v, vSeq_succ, ← ihV,
        ← miniBatchGrad_def]
    have hm : (distributedAdamRun α β θ ε x₁ workerGrads (m + 1) ω).m =
        mSeq β (miniBatchGrad workerGrads) (m + 1) ω := by
      ext k; rw [distributedAdamRun_succ, distributedAdamRound_m, mSeq_succ, ← ihM,
        ← miniBatchGrad_def]
    have hx : (distributedAdamRun α β θ ε x₁ workerGrads (m + 1) ω).x =
        xSeq α β θ ε x₁ (miniBatchGrad workerGrads) (m + 2) ω := by
      ext k; rw [distributedAdamRun_succ, distributedAdamRound_x, ← distributedAdamRun_succ, hm, hv,
        xSeq_def, adamX_succ_of_pos _ _ _ _ _ _ (Nat.succ_pos m) k, ← xSeq_def, ← ihX,
        ← vSeq_def, ← mSeq_def]
    exact ⟨hx, hm, hv⟩

/-- Proposition (`sample.tex:699-701`): Distributed Adam (Algorithm 3) produces the exact same
iterate trajectory as Mini-Batch Adam (Algorithm 2) for all `t ≥ 1`. -/
theorem distributedAdamX_eq_miniBatchAdam {s : ℕ} (α β θ : ℕ → ℝ) (ε : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d))
    (workerGrads : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    distributedAdamX α β θ ε x₁ workerGrads t ω =
      xSeq α β θ ε x₁ (miniBatchGrad workerGrads) t ω := by
  rcases Nat.exists_eq_add_of_le ht with ⟨n, rfl⟩
  rw [distributedAdamX_def, show 1 + n - 1 = n by omega, show 1 + n = n + 1 by omega]
  exact (distributedAdamRun_spec α β θ ε x₁ workerGrads n ω).1

/-- Convergence theorem for Distributed Adam (Algorithm 3) via `distributedAdamX_eq_miniBatchAdam`
and `minibatchtheorem_repaired`. -/
theorem distributedAdam_minibatchtheorem (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T)
    {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G σ ε αVal βVal θVal : ℝ} {α β θ : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ}
    {workerGrads : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hα_eq : α = fun _ => αVal / Real.sqrt T)
    (hβ_eq : β = fun _ => βVal)
    (hθ_eq : θ = fun _ => 1 - θVal / (T : ℝ))
    (hM : MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ workerGrads) :
    let γ := gammaVal βVal (1 - θVal / (T : ℝ))
    let C₄ := constC4 f x₁ fStar
    let C₇ := constC7 αVal θVal L βVal γ G
    let C₈ := constC8 T s d σ θVal ε αVal
    let C₉ := constC9 θVal αVal
    let C₁₀ := constC10Repaired d s βVal C₄ C₇ θVal σ ε
    let C₁₁ := constC11Repaired T d βVal C₇ θVal ε
    ∃ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradient f (distributedAdamX α β θ ε x₁ workerGrads t ω)‖ ∂μ ≤
        miniBatchBoundF T C₈ C₉ C₁₀ C₁₁ := by
  obtain ⟨t, ht, hbound⟩ :=
    minibatchtheorem_repaired hd hT hα hβ0 hβ1 hθ hθ_ge hγ hα_eq hβ_eq hθ_eq hM
  refine ⟨t, ht, ?_⟩
  rwa [show (fun ω => ‖gradient f (distributedAdamX α β θ ε x₁ workerGrads t ω)‖) =
      fun ω => ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad workerGrads) t ω)‖ from
    funext fun ω => by rw [distributedAdamX_eq_miniBatchAdam _ _ _ _ _ _ (Finset.mem_Icc.mp ht).1]]

end DistributedAdam

/-! ### 5. Genuine 2D Stochastic Non-Vacuity Witness -/

private def mbWitnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Optimization.gemanMcClure1D (x 0) + Optimization.gemanMcClure1D (x 1)

private theorem hasDerivAt_gemanMcClure1D_mb (u : ℝ) :
    HasDerivAt Optimization.gemanMcClure1D (2 * u / (1 + u ^ 2) ^ 2) u := by
  have hfn : Optimization.gemanMcClure1D = fun t : ℝ => t ^ 2 / (1 + t ^ 2) :=
    funext Optimization.gemanMcClure1D_def
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by simpa using hnum.const_add 1
  rw [hfn]
  exact (hnum.div hden (by positivity)).congr_deriv (by field_simp; ring)

private theorem gradient_gemanMcClure1D_mb (u : ℝ) :
    gradient Optimization.gemanMcClure1D u = 2 * u / (1 + u ^ 2) ^ 2 := by
  have h : HasGradientAt Optimization.gemanMcClure1D (2 * u / (1 + u ^ 2) ^ 2) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasDerivAt_gemanMcClure1D_mb u).hasFDerivAt using 1; ext; simp
  exact h.gradient

private theorem hasGradientAt_mbWitnessObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt mbWitnessObj
      (WithLp.toLp 2 (fun k : Fin 2 => 2 * x k / (1 + (x k) ^ 2) ^ 2)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hEq :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 (fun k : Fin 2 => 2 * x k / (1 + (x k) ^ 2) ^ 2)) =
        (2 * x 0 / (1 + (x 0) ^ 2) ^ 2) • p0 + (2 * x 1 / (1 + (x 1) ^ 2) ^ 2) • p1 := by
    ext v; simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [hEq]
  exact ((hasDerivAt_gemanMcClure1D_mb (x 0)).comp_hasFDerivAt x p0.hasFDerivAt).add
    ((hasDerivAt_gemanMcClure1D_mb (x 1)).comp_hasFDerivAt x p1.hasFDerivAt)

private theorem gradient_mbWitnessObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient mbWitnessObj x =
      WithLp.toLp 2 (fun k : Fin 2 => 2 * x k / (1 + (x k) ^ 2) ^ 2) :=
  (hasGradientAt_mbWitnessObj x).gradient

private theorem isLipschitzGrad_mbWitnessObj : Optimization.IsLipschitzGrad 2 mbWitnessObj := by
  rw [Optimization.isLipschitzGrad_iff]
  refine ⟨by norm_num, fun x => (hasGradientAt_mbWitnessObj x).differentiableAt, fun x y => ?_⟩
  have hk : ∀ k : Fin 2, (2 * x k / (1 + (x k) ^ 2) ^ 2 -
      2 * y k / (1 + (y k) ^ 2) ^ 2) ^ 2 ≤ 2 ^ 2 * (x k - y k) ^ 2 := fun k => by
    have h := Optimization.isLipschitzGrad_gemanMcClure1D.norm_gradient_sub_le (x k) (y k)
    rw [gradient_gemanMcClure1D_mb, gradient_gemanMcClure1D_mb, Real.norm_eq_abs,
      Real.norm_eq_abs] at h
    rw [← sq_abs (_ - _), ← sq_abs (x k - y k), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq : ‖gradient mbWitnessObj x - gradient mbWitnessObj y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [gradient_mbWitnessObj, gradient_mbWitnessObj, mul_pow, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hk 0, hk 1]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))] at hroot

private theorem norm_gradient_mbWitnessObj_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient mbWitnessObj x‖ ≤ 1 := by
  have hcoord : ∀ u : ℝ, |2 * u / (1 + u ^ 2) ^ 2| ≤ 2 / 3 := fun u => by
    have hpos : 0 < (1 + u ^ 2) ^ 2 := by positivity
    have hkey : 3 * |u| ≤ (1 + u ^ 2) ^ 2 := by
      have hsq : 0 ≤ (u ^ 2 - 1 / 2) ^ 2 + 3 * (|u| - 1 / 2) ^ 2 := by positivity
      nlinarith [sq_abs u]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos,
      div_le_iff₀ hpos]
    linarith
  have c : ∀ k : Fin 2, (2 * x k / (1 + (x k) ^ 2) ^ 2) ^ 2 ≤ (2 / 3) ^ 2 := fun k => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord (x k)) 2
  have hsq : ‖gradient mbWitnessObj x‖ ^ 2 ≤ 1 := by
    rw [gradient_mbWitnessObj, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [c 0, c 1]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hroot

private def mbNoiseVec (i : Fin 2) (ω : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if ω i then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • EuclideanSpace.single (0 : Fin 2) 1

private theorem norm_mbNoiseVec (i : Fin 2) (ω : Fin 2 → Bool) : ‖mbNoiseVec i ω‖ = 1 / 4 := by
  dsimp only [mbNoiseVec]
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  cases ω i <;> norm_num

private def mbWitnessRun (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → (Fin 2 → Bool) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (x₁, 0, WithLp.toLp 2 (fun _ => ε))
  | n + 1, ω =>
      let st := mbWitnessRun α β θ ε x₁ n ω
      let gBar : EuclideanSpace ℝ (Fin 2) :=
        if n = 0 then gradient mbWitnessObj x₁ + (2 : ℝ)⁻¹ • ∑ i : Fin 2, mbNoiseVec i ω
        else gradient mbWitnessObj st.1
      let v' := WithLp.toLp 2 fun k => θ (n + 1) * st.2.2 k + (1 - θ (n + 1)) * (gBar k) ^ 2
      let m' := WithLp.toLp 2 fun k => β (n + 1) * st.2.1 k + (1 - β (n + 1)) * gBar k
      let x' := WithLp.toLp 2 fun k => st.1 k - α (n + 1) * m' k / Real.sqrt (v' k)
      (x', m', v')

private def mbWitnessSamples (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _, _ => 0
  | 1, i, ω => gradient mbWitnessObj x₁ + mbNoiseVec i ω
  | n + 2, _, ω => gradient mbWitnessObj (mbWitnessRun α β θ ε x₁ (n + 1) ω).1

private theorem mbWitnessRun_spec (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2))
    (n : ℕ) (ω : Fin 2 → Bool) :
    vSeq θ ε (miniBatchGrad (mbWitnessSamples α β θ ε x₁)) n ω =
        (mbWitnessRun α β θ ε x₁ n ω).2.2 ∧
      mSeq β (miniBatchGrad (mbWitnessSamples α β θ ε x₁)) n ω =
        (mbWitnessRun α β θ ε x₁ n ω).2.1 ∧
      xSeq α β θ ε x₁ (miniBatchGrad (mbWitnessSamples α β θ ε x₁)) (n + 1) ω =
        (mbWitnessRun α β θ ε x₁ n ω).1 := by
  induction n with
  | zero =>
    exact ⟨by ext k; simp [vSeq_zero, mbWitnessRun],
      by ext k; simp [mSeq_zero, mbWitnessRun], xSeq_one α β θ ε x₁ _ ω⟩
  | succ m ih =>
    obtain ⟨ihV, ihM, ihX⟩ := ih
    have hgBar : miniBatchGrad (mbWitnessSamples α β θ ε x₁) (m + 1) ω =
        if m = 0 then gradient mbWitnessObj x₁ + (2 : ℝ)⁻¹ • ∑ i : Fin 2, mbNoiseVec i ω
        else gradient mbWitnessObj (mbWitnessRun α β θ ε x₁ m ω).1 := by
      cases m with
      | zero =>
        simp only [↓reduceIte, miniBatchGrad_def, mbWitnessSamples, Nat.cast_ofNat]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, miniBatchGrad_def,
          mbWitnessSamples, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat]; norm_num
    have hv : vSeq θ ε (miniBatchGrad (mbWitnessSamples α β θ ε x₁)) (m + 1) ω =
        (mbWitnessRun α β θ ε x₁ (m + 1) ω).2.2 := by ext k; rw [vSeq_succ, ihV, hgBar]; rfl
    have hm : mSeq β (miniBatchGrad (mbWitnessSamples α β θ ε x₁)) (m + 1) ω =
        (mbWitnessRun α β θ ε x₁ (m + 1) ω).2.1 := by ext k; rw [mSeq_succ, ihM, hgBar]; rfl
    have hx : xSeq α β θ ε x₁ (miniBatchGrad (mbWitnessSamples α β θ ε x₁)) (m + 2) ω =
        (mbWitnessRun α β θ ε x₁ (m + 1) ω).1 := by
      ext k; rw [xSeq_def, adamX_succ_of_pos _ _ _ _ _ _ (Nat.succ_pos m) k, ← xSeq_def, ihX,
        ← vSeq_def, ← mSeq_def, hm, hv]; rfl
    exact ⟨hv, hm, hx⟩

private def mbWitnessFiltr :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' _ _ _ := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' _ := by split_ifs <;> first | exact bot_le | exact le_rfl

private def mbWitnessMeas : Measure (Fin 2 → Bool) := Measure.uniformOfFinset Finset.univ

private theorem mbWitnessMeas_isProb : IsProbabilityMeasure mbWitnessMeas := ⟨by
  have hcard4 : (Finset.univ : Finset (Fin 2 → Bool)).card = 4 := by decide
  rw [mbWitnessMeas, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, hcard4]
  exact ENNReal.div_self (by norm_num) (by norm_num)⟩

private theorem indepFun_coord_uniform_fin2Bool :
    ProbabilityTheory.IndepFun (fun ω : Fin 2 → Bool => ω 0) (fun ω : Fin 2 → Bool => ω 1)
      mbWitnessMeas := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s₁ s₂ _ _; classical
  have hcard4 : (Finset.univ : Finset (Fin 2 → Bool)).card = 4 := by decide
  have hmeas_eq : ∀ S : Set (Fin 2 → Bool), mbWitnessMeas S =
      ((Finset.univ.filter fun ω : Fin 2 → Bool => ω ∈ S).card : ENNReal) / 4 :=
    fun S => by rw [mbWitnessMeas, Measure.uniformOfFinset_apply, hcard4]; rfl
  have hpair : (Finset.univ.filter fun ω : Fin 2 → Bool => ω 0 ∈ s₁ ∧ ω 1 ∈ s₂).card =
      (Finset.univ.filter (· ∈ s₁)).card * (Finset.univ.filter (· ∈ s₂)).card := by
    let e : { ω : Fin 2 → Bool // ω 0 ∈ s₁ ∧ ω 1 ∈ s₂ } ≃
        { a : Bool // a ∈ s₁ } × { b : Bool // b ∈ s₂ } :=
      ⟨fun ⟨ω, h⟩ => (⟨ω 0, h.1⟩, ⟨ω 1, h.2⟩),
        fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨![a, b], by simp [ha, hb]⟩,
        fun ⟨_, _⟩ => by ext i; fin_cases i <;> rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
    simpa [Fintype.card_subtype] using Fintype.card_congr e
  have h1 : ∀ (i : Fin 2) (s : Set Bool),
      (Finset.univ.filter fun ω : Fin 2 → Bool => ω i ∈ s).card =
        2 * (Finset.univ.filter (· ∈ s)).card := fun i s => by
    fin_cases i
    · let e : { ω : Fin 2 → Bool // ω 0 ∈ s } ≃ { a : Bool // a ∈ s } × Bool :=
        ⟨fun ⟨ω, h⟩ => (⟨ω 0, h⟩, ω 1), fun ⟨⟨a, ha⟩, b⟩ => ⟨![a, b], by simp [ha]⟩,
          fun ⟨_, _⟩ => by ext k; fin_cases k <;> rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
      simpa [Fintype.card_subtype, mul_comm] using Fintype.card_congr e
    · let e : { ω : Fin 2 → Bool // ω 1 ∈ s } ≃ Bool × { b : Bool // b ∈ s } :=
        ⟨fun ⟨ω, h⟩ => (ω 0, ⟨ω 1, h⟩), fun ⟨a, ⟨b, hb⟩⟩ => ⟨![a, b], by simp [hb]⟩,
          fun ⟨_, _⟩ => by ext k; fin_cases k <;> rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
      simpa [Fintype.card_subtype] using Fintype.card_congr e
  rw [show (fun ω : Fin 2 → Bool => ω 0) ⁻¹' s₁ ∩ (fun ω : Fin 2 → Bool => ω 1) ⁻¹' s₂ =
      { ω : Fin 2 → Bool | ω 0 ∈ s₁ ∧ ω 1 ∈ s₂ } from rfl, hmeas_eq, hmeas_eq, hmeas_eq]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hpair, h1 0 s₁, h1 1 s₂]; push_cast
  have h24 : (4 : ENNReal) * (4 : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc ((Finset.univ.filter (· ∈ s₁)).card : ENNReal) *
          ((Finset.univ.filter (· ∈ s₂)).card : ENNReal) * (4 : ENNReal)⁻¹
      = ((Finset.univ.filter (· ∈ s₁)).card : ENNReal) *
          ((Finset.univ.filter (· ∈ s₂)).card : ENNReal) * (4 : ENNReal)⁻¹ *
          ((4 : ENNReal) * (4 : ENNReal)⁻¹) := by rw [h24, mul_one]
    _ = (2 * ((Finset.univ.filter (· ∈ s₁)).card : ENNReal) * (4 : ENNReal)⁻¹) *
          (2 * ((Finset.univ.filter (· ∈ s₂)).card : ENNReal) * (4 : ENNReal)⁻¹) := by ring

private theorem condIndepFun_bot_of_indepFun {Ω' β' γ' : Type*} [mΩ' : MeasurableSpace Ω']
    [StandardBorelSpace Ω'] [MeasurableSpace β'] [MeasurableSpace γ']
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {f : Ω' → β'} {g : Ω' → γ'}
    (hf : Measurable f) (hg : Measurable g) (hfg : ProbabilityTheory.IndepFun f g μ) :
    ProbabilityTheory.CondIndepFun (⊥ : MeasurableSpace Ω') bot_le f g μ := by
  rw [ProbabilityTheory.condIndepFun_iff (⊥ : MeasurableSpace Ω') bot_le f g hf hg μ]
  rintro t1 t2 ⟨s1, hs1, rfl⟩ ⟨s2, hs2, rfl⟩
  have h1m : MeasurableSet (f ⁻¹' s1) := hf hs1
  have h2m : MeasurableSet (g ⁻¹' s2) := hg hs2
  rw [condExp_bot, condExp_bot, condExp_bot]
  change (fun _ => ∫ x, (f ⁻¹' s1 ∩ g ⁻¹' s2).indicator (1 : Ω' → ℝ) x ∂μ) =ᵐ[μ]
    fun _ => (∫ x, (f ⁻¹' s1).indicator (1 : Ω' → ℝ) x ∂μ) *
      ∫ x, (g ⁻¹' s2).indicator (1 : Ω' → ℝ) x ∂μ
  rw [integral_indicator_one (h1m.inter h2m), integral_indicator_one h1m,
    integral_indicator_one h2m]
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hfg
  rw [Measure.real_def, Measure.real_def, Measure.real_def, hfg s1 s2 hs1 hs2, ENNReal.toReal_mul]

private theorem condIndepFun_top_self {Ω' β' γ' : Type*} [mΩ' : MeasurableSpace Ω']
    [StandardBorelSpace Ω'] [MeasurableSpace β'] [MeasurableSpace γ']
    {μ : Measure Ω'} [IsFiniteMeasure μ] {f : Ω' → β'} {g : Ω' → γ'}
    (hf : Measurable f) (hg : Measurable g) :
    ProbabilityTheory.CondIndepFun mΩ' le_rfl f g μ := by
  rw [ProbabilityTheory.condIndepFun_iff mΩ' le_rfl f g hf hg μ]
  rintro t1 t2 ht1 ht2
  have h1m : MeasurableSet[mΩ'] t1 := hf.comap_le _ ht1
  have h2m : MeasurableSet[mΩ'] t2 := hg.comap_le _ ht2
  have hint_ind : ∀ S : Set Ω', MeasurableSet[mΩ'] S →
      μ[S.indicator (fun _ => (1 : ℝ)) | mΩ'] = S.indicator (fun _ => (1 : ℝ)) := fun S hS =>
    condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator hS)
      ((integrable_const (1 : ℝ)).indicator hS)
  rw [hint_ind (t1 ∩ t2) (h1m.inter h2m), hint_ind t1 h1m, hint_ind t2 h2m]
  refine Filter.EventuallyEq.of_eq ?_; funext ω
  by_cases h1 : ω ∈ t1 <;> by_cases h2 : ω ∈ t2 <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2]

private theorem mbWitness_assumptions (α β θ : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (x₁ : EuclideanSpace ℝ (Fin 2)) :
    MiniBatchAssumptions mbWitnessFiltr mbWitnessMeas mbWitnessObj 0 2 (5 / 4) (1 / 4) ε α β θ
      x₁ (mbWitnessSamples α β θ ε x₁) := by
  have : IsProbabilityMeasure mbWitnessMeas := mbWitnessMeas_isProb
  let mFin : MeasurableSpace (Fin 2 → Bool) := inferInstance
  let gSamples := mbWitnessSamples α β θ ε x₁
  have hFt_eq : ∀ t, 1 ≤ t → mbWitnessFiltr t = mFin := fun t ht => by
    change (if t = 0 then ⊥ else mFin) = mFin; simp [show t ≠ 0 by omega]
  have hx_eq : ∀ t ω, xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω =
      if t = 0 then x₁ else (mbWitnessRun α β θ ε x₁ (t - 1) ω).1 := fun t ω => by
    cases t with
    | zero => rfl
    | succ n => exact (mbWitnessRun_spec α β θ ε x₁ n ω).2.2
  have hmeas_all : ∀ t ≥ 1, ∀ i : Fin 2, StronglyMeasurable[mbWitnessFiltr t] (gSamples t i) :=
    fun t ht i => by
      rw [hFt_eq t ht]; exact Measurable.stronglyMeasurable (measurable_of_finite _)
  have hsq : ∀ t ≥ 1, ∀ i : Fin 2, Integrable (fun ω => ‖gSamples t i ω‖ ^ 2) mbWitnessMeas :=
    fun _ _ _ => Integrable.of_finite
  have hunb : ∀ t ≥ 1, ∀ i : Fin 2,
      mbWitnessMeas[gSamples t i | mbWitnessFiltr (t - 1)] =ᵐ[mbWitnessMeas]
        fun ω => gradient mbWitnessObj (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω) := by
    intro t ht i
    rcases eq_or_lt_of_le ht with rfl | ht2
    · have hF0 : mbWitnessFiltr (1 - 1) = ⊥ := rfl
      rw [hF0, condExp_bot]
      refine Filter.EventuallyEq.of_eq ?_; funext ω; rw [xSeq_one]
      have hg1 : gSamples 1 i = fun ω' => gradient mbWitnessObj x₁ + mbNoiseVec i ω' := rfl
      rw [hg1, integral_add (integrable_const _) Integrable.of_finite, integral_const,
        probReal_univ, one_smul]
      have hnoise_int : ∫ ω', mbNoiseVec i ω' ∂mbWitnessMeas = 0 := by
        have hcard4 : (Finset.univ : Finset (Fin 2 → Bool)).card = 4 := by decide
        rw [mbWitnessMeas, Measure.uniformOfFinset, integral_finsetSum_measure]
        · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, hcard4, ← Finset.smul_sum]
          have hfac : ∀ ω' : Fin 2 → Bool, mbNoiseVec i ω' =
              (if ω' i then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) •
                EuclideanSpace.single (0 : Fin 2) 1 := fun _ => rfl
          have hu : (Finset.univ : Finset (Fin 2 → Bool)) =
              {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
          have hs : (∑ ω' : Fin 2 → Bool, if ω' i then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) = 0 := by
            rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton]
            fin_cases i <;> norm_num
          simp_rw [hfac, ← Finset.sum_smul, hs, zero_smul, smul_zero]
        · intro a _; exact (integrable_dirac (by simp)).smul_measure
            (ENNReal.inv_ne_top.mpr (by norm_num [hcard4]))
      rw [hnoise_int, add_zero]
    · have hgs_eq : gSamples t i =
          fun ω => gradient mbWitnessObj (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω) := by
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
        funext ω; rw [hx_eq]; rfl
      rw [hFt_eq (t - 1) (by omega), hgs_eq]
      exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_rfl
        (Measurable.stronglyMeasurable (measurable_of_finite _)) Integrable.of_finite)
  have hsec : ∀ t ≥ 1, ∀ i : Fin 2,
      mbWitnessMeas[fun ω => ‖gSamples t i ω‖ ^ 2 | mbWitnessFiltr (t - 1)] ≤ᵐ[mbWitnessMeas]
        fun _ => (5 / 4 : ℝ) ^ 2 := fun t ht i => by
    have hbd : ∀ ω, ‖gSamples t i ω‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := fun ω =>
      pow_le_pow_left₀ (norm_nonneg _) (by
        rcases eq_or_lt_of_le ht with rfl | ht2
        · calc ‖gSamples 1 i ω‖ ≤ ‖gradient mbWitnessObj x₁‖ + ‖mbNoiseVec i ω‖ :=
                norm_add_le _ _
            _ ≤ 1 + 1 / 4 := add_le_add (norm_gradient_mbWitnessObj_le_one x₁)
                (norm_mbNoiseVec i ω).le
            _ = 5 / 4 := by norm_num
        · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
          exact le_trans (norm_gradient_mbWitnessObj_le_one _) (by norm_num)) 2
    have hmono := condExp_mono (m := mbWitnessFiltr (t - 1)) (hsq t ht i)
      (integrable_const ((5 / 4 : ℝ) ^ 2)) (Filter.Eventually.of_forall hbd)
    rwa [condExp_const (mbWitnessFiltr.le (t - 1)) ((5 / 4 : ℝ) ^ 2)] at hmono
  have hvar : ∀ t ≥ 1, ∀ i : Fin 2,
      mbWitnessMeas[fun ω => ‖gSamples t i ω -
          gradient mbWitnessObj (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2 |
        mbWitnessFiltr (t - 1)] ≤ᵐ[mbWitnessMeas] fun _ => (1 / 4 : ℝ) ^ 2 := fun t ht i => by
    have hbd : ∀ ω, ‖gSamples t i ω - gradient mbWitnessObj
        (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := fun ω => by
      rcases eq_or_lt_of_le ht with rfl | ht2
      · rw [xSeq_one]
        have heq : gSamples 1 i ω = gradient mbWitnessObj x₁ + mbNoiseVec i ω := rfl
        rw [heq, add_sub_cancel_left, norm_mbNoiseVec]
      · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
        rw [hx_eq]
        have heq : gSamples (k + 2) i ω =
            gradient mbWitnessObj (mbWitnessRun α β θ ε x₁ (k + 1) ω).1 := rfl
        rw [heq, ite_eq_right_iff.mpr (by omega), show k + 2 - 1 = k + 1 by omega, sub_self,
          norm_zero, zero_pow two_ne_zero]; positivity
    have hmono := condExp_mono (m := mbWitnessFiltr (t - 1))
      (Integrable.of_finite (μ := mbWitnessMeas)) (integrable_const ((1 / 4 : ℝ) ^ 2))
      (Filter.Eventually.of_forall hbd)
    rwa [condExp_const (mbWitnessFiltr.le (t - 1)) ((1 / 4 : ℝ) ^ 2)] at hmono
  have hIndep : ∀ t ≥ 1, ∀ i j : Fin 2, i ≠ j →
      ProbabilityTheory.CondIndepFun (mbWitnessFiltr (t - 1)) (mbWitnessFiltr.le (t - 1))
        (gSamples t i) (gSamples t j) mbWitnessMeas := by
    intro t ht i j hij
    rcases eq_or_lt_of_le ht with rfl | ht2
    · have hcoord_ind : ProbabilityTheory.IndepFun (fun ω : Fin 2 → Bool => ω i)
          (fun ω : Fin 2 → Bool => ω j) mbWitnessMeas := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact indepFun_coord_uniform_fin2Bool
        · exact indepFun_coord_uniform_fin2Bool.symm
        · exact absurd rfl hij
      let φ : Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) := fun _ b =>
        gradient mbWitnessObj x₁ + (if b then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) •
          EuclideanSpace.single (0 : Fin 2) 1
      have hgi_eq : gSamples 1 i = φ i ∘ (fun ω : Fin 2 → Bool => ω i) := rfl
      have hgj_eq : gSamples 1 j = φ j ∘ (fun ω : Fin 2 → Bool => ω j) := rfl
      have hind_g : ProbabilityTheory.IndepFun (gSamples 1 i) (gSamples 1 j) mbWitnessMeas := by
        rw [hgi_eq, hgj_eq]
        exact hcoord_ind.comp (measurable_of_finite _) (measurable_of_finite _)
      convert condIndepFun_bot_of_indepFun
        (measurable_of_finite _) (measurable_of_finite _) hind_g; rfl
    · simpa only [hFt_eq (t - 1) (by omega)] using condIndepFun_top_self (μ := mbWitnessMeas)
        (measurable_of_finite _) (measurable_of_finite _)
  have hlow : ∀ x, (0 : ℝ) ≤ mbWitnessObj x := fun x =>
    add_nonneg (Optimization.gemanMcClure1D_nonneg _) (Optimization.gemanMcClure1D_nonneg _)
  exact MiniBatchAssumptions.of_condIndepFun (by omega) hε (by norm_num) (by norm_num) hlow
    isLipschitzGrad_mbWitnessObj hmeas_all hsq hunb hsec hvar hIndep

/-- Joint non-vacuity witness for `MiniBatchAssumptions` (constructed via
`MiniBatchAssumptions.of_condIndepFun`), `ParamRestrictions`, `ThetaCutoff`, and the Theorem 2
schedule constraints on the smooth non-convex 2D Geman–McClure objective (`d = 2`, `s = 2`,
`β = 1/2`, `σ = 1/4 > 0`) over `Ω = Fin 2 → Bool` with uniform probability measure. -/
theorem miniBatch_condIndep_nonvacuity (T : ℕ) (hT : 1 ≤ T) :
    let Ω := Fin 2 → Bool
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
      Optimization.gemanMcClure1D (x 0) + Optimization.gemanMcClure1D (x 1)
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let αVal : ℝ := 1
    let βVal : ℝ := 1 / 2
    let θVal : ℝ := 1 / 2
    let α : ℕ → ℝ := fun _ => αVal / Real.sqrt T
    let β : ℕ → ℝ := fun _ => βVal
    let θ : ℕ → ℝ := fun _ => 1 - θVal / (T : ℝ)
    let ε : ℝ := 1 / 4
    let fStar : ℝ := 0
    let L : ℝ := 2
    let G : ℝ := 5 / 4
    let σ : ℝ := 1 / 4
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (gSamples : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples ∧
      ParamRestrictions α β θ βVal (1 - θVal / (T : ℝ)) 1 (fun _ => chiSeq α θ 1) ∧
      ThetaCutoff θ βVal (1 - θVal / (T : ℝ)) 0 ∧
      (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ) ∧
      gammaVal βVal (1 - θVal / (T : ℝ)) < 1 ∧
      (∀ i : Fin 2, ∫ ω, ‖gSamples 1 i ω - gradient f x₁‖ ^ 2 ∂μ = σ ^ 2) := by
  intro Ω f x₁ αVal βVal θVal α β θ ε fStar L G σ
  have hdiv : (1 / 2 : ℝ) / (T : ℝ) ≤ 1 / 2 :=
    div_le_self (by norm_num) (by exact_mod_cast hT)
  have hθ_ge : (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ) := by dsimp only [θVal]; linarith
  have hθ_pos : 0 < 1 - θVal / (T : ℝ) := by linarith
  have hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1 := by
    rw [gammaVal_def, div_lt_one hθ_pos]; dsimp only [βVal]; linarith
  have hR := paramRestrictions_mb hT (by norm_num : (0 : ℝ) < αVal)
    (by norm_num : (0 : ℝ) ≤ βVal) (by norm_num : βVal < 1) (by norm_num : 0 < θVal) hθ_pos hγ
  have hC : ThetaCutoff θ βVal (1 - θVal / (T : ℝ)) 0 :=
    thetaCutoff_const hR.betaMax_sq_lt_thetaLim
  have : IsProbabilityMeasure mbWitnessMeas := mbWitnessMeas_isProb
  refine ⟨mbWitnessFiltr, mbWitnessMeas, mbWitnessMeas_isProb, mbWitnessSamples α β θ ε x₁,
    mbWitness_assumptions α β θ ε (by norm_num) x₁, hR, hC, hθ_ge, hγ, fun i => ?_⟩
  rw [show (fun ω => ‖mbWitnessSamples α β θ ε x₁ 1 i ω - gradient f x₁‖ ^ 2) =
      fun _ => σ ^ 2 from funext fun ω => by
        have heq : mbWitnessSamples α β θ ε x₁ 1 i ω = gradient f x₁ + mbNoiseVec i ω := rfl
        rw [heq, add_sub_cancel_left, norm_mbNoiseVec],
    integral_const, probReal_univ, one_smul]

end

end

end Papers.arxiv_2101_05471
