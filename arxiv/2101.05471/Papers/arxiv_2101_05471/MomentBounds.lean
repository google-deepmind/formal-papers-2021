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

public import Papers.arxiv_2101_05471.DeterministicLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Moment, Jensen, and Descent Telescope Bounds for Practical Adam (`arXiv:2101.05471v2`)

This module establishes the foundational stochastic and conditional-expectation bounds used in
Section 2 and Appendices A–E of Chen, Shen, Zou, and Liu (`arXiv:2101.05471v2`) under standard
Lean axioms:

1. Jensen's inequalities for `log` (`X ≥ 1`) and `sqrt` (`X ≥ 0`), plus weighted Cauchy–Schwarz
   `E[U]^2 ≤ E[U^2 / W] E[W]`.
2. Descent telescope bound (`lemma1`, `sample.tex:308-313`).
3. Conditional second-moment bounds (`δ_{t,k}^2 ≤ G^2` a.e.), `E[‖g_t‖^2] ≤ G^2`, and
   `ℓ_1`-moment bounds `E[‖v_t‖_1], E[‖v̂_t‖_1] ≤ G^2 + ε d`.
4. Coordinatewise predictability, boundedness, and integrability bridges for `η̂_t`,
   `normalizedGradSeq`, and `g_t`.
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

noncomputable section

public section

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-! ### Private Finset, Measurability, and Product Helpers -/

private theorem Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem stronglyMeasurable_coord {m : MeasurableSpace Ω}
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : StronglyMeasurable[m] u) (k : Fin d) :
    StronglyMeasurable[m] (fun ω => u ω k) :=
  (EuclideanSpace.proj k).continuous.comp_stronglyMeasurable hu

private theorem thetaProd_pos {θ : ℕ → ℝ} (hθ0 : ∀ j ≥ 1, 0 < θ j) (t i : ℕ) :
    0 < thetaProd θ t i := by
  rw [thetaProd_def]
  exact Finset.prod_pos fun j hj => hθ0 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1)

/-! ### 1. Jensen Inequalities and Weighted Cauchy–Schwarz -/

/-- Jensen's inequality for `Real.log`: `E[log X] ≤ log E[X]` when `X ≥ 1` is integrable. -/
theorem integral_log_le_log_integral {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) (hX1 : ∀ ω, 1 ≤ X ω) :
    ∫ ω, Real.log (X ω) ∂μ ≤ Real.log (∫ ω, X ω ∂μ) := by
  set m := ∫ ω, X ω ∂μ
  have hm1 : 1 ≤ m := by
    simpa [integral_const, probReal_univ] using integral_mono (integrable_const (1 : ℝ)) hX hX1
  have hm_pos : 0 < m := by linarith
  have hlog_int : Integrable (fun ω => Real.log (X ω)) μ := by
    refine hX.mono' (Real.measurable_log.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable ?_
    filter_upwards with ω
    have hpos : 0 < X ω := lt_of_lt_of_le zero_lt_one (hX1 ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (hX1 ω))]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hpoint : ∀ ω, Real.log (X ω) - Real.log m ≤ X ω / m - 1 := fun ω => by
    have hpos : 0 < X ω := lt_of_lt_of_le zero_lt_one (hX1 ω)
    rw [← Real.log_div (ne_of_gt hpos) (ne_of_gt hm_pos)]
    exact Real.log_le_sub_one_of_pos (div_pos hpos hm_pos)
  have hint_l : Integrable (fun ω => Real.log (X ω) - Real.log m) μ :=
    hlog_int.sub (integrable_const _)
  have hint_r : Integrable (fun ω => X ω / m - 1) μ := (hX.div_const m).sub (integrable_const 1)
  have hle := integral_mono hint_l hint_r hpoint
  rw [integral_sub hlog_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_sub (hX.div_const m) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul, div_self (ne_of_gt hm_pos), sub_self] at hle
  linarith

/-- Weighted Cauchy–Schwarz inequality: `E[U]^2 ≤ E[U^2 / W] * E[W]` for `U ≥ 0`, `W > 0`. -/
theorem sq_integral_le_integral_div_mul_integral {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {U W : Ω → ℝ} (hU0 : ∀ ω, 0 ≤ U ω) (hW0 : ∀ ω, 0 < W ω)
    (hU : Integrable U μ) (hUW : Integrable (fun ω => U ω ^ 2 / W ω) μ) (hW : Integrable W μ) :
    (∫ ω, U ω ∂μ) ^ 2 ≤ (∫ ω, U ω ^ 2 / W ω ∂μ) * (∫ ω, W ω ∂μ) := by
  set a := ∫ ω, U ω ^ 2 / W ω ∂μ
  set b := ∫ ω, W ω ∂μ
  have ha0 : 0 ≤ a := integral_nonneg fun ω => div_nonneg (sq_nonneg _) (hW0 ω).le
  have hb0 : 0 ≤ b := integral_nonneg fun ω => (hW0 ω).le
  have hU_nn : 0 ≤ ∫ ω, U ω ∂μ := integral_nonneg hU0
  by_cases hb_eq : b = 0
  · have hW_zero : W =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω => (hW0 ω).le) hW).mp hb_eq
    have hcontra : ∀ᵐ ω ∂μ, False := by
      filter_upwards [hW_zero] with ω hω; exact (ne_of_gt (hW0 ω)) hω
    rw [Filter.Eventually, mem_ae_iff] at hcontra; simp at hcontra
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_eq)
    by_cases ha_eq : a = 0
    · have hUW_zero : (fun ω => U ω ^ 2 / W ω) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω => div_nonneg (sq_nonneg _) (hW0 ω).le) hUW).mp ha_eq
      have hU_zero : U =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hUW_zero] with ω hω
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hω).resolve_right (ne_of_gt (hW0 ω)))
      rw [integral_congr_ae hU_zero, integral_zero, zero_pow two_ne_zero]
      exact mul_nonneg ha0 hb0
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
      set c := Real.sqrt (a / b)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos ha_pos hb_pos)
      have hpoint : ∀ ω, U ω ≤ (2 * c)⁻¹ * (U ω ^ 2 / W ω) + (c / 2) * W ω := fun ω => by
        have hsq : 0 ≤ (U ω / Real.sqrt (W ω) - c * Real.sqrt (W ω)) ^ 2 := sq_nonneg _
        have hWne := ne_of_gt (hW0 ω)
        have hsW := ne_of_gt (Real.sqrt_pos.mpr (hW0 ω))
        have hcne := ne_of_gt hc_pos
        have hexp : (U ω / Real.sqrt (W ω) - c * Real.sqrt (W ω)) ^ 2 =
            U ω ^ 2 / W ω - 2 * c * U ω + c ^ 2 * W ω := by
          rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt (hW0 ω).le]; field_simp
        have h1 : U ω ≤ (U ω ^ 2 / W ω + c ^ 2 * W ω) / (2 * c) := by
          rw [le_div_iff₀ (by linarith : 0 < 2 * c)]; linarith
        calc U ω ≤ (U ω ^ 2 / W ω + c ^ 2 * W ω) / (2 * c) := h1
          _ = (2 * c)⁻¹ * (U ω ^ 2 / W ω) + (c / 2) * W ω := by field_simp
      have hint_r : Integrable (fun ω => (2 * c)⁻¹ * (U ω ^ 2 / W ω) + (c / 2) * W ω) μ :=
        (hUW.const_mul _).add (hW.const_mul _)
      have hle := integral_mono hU hint_r hpoint
      rw [integral_add (hUW.const_mul _) (hW.const_mul _), integral_const_mul,
        integral_const_mul] at hle
      have hrhs : (2 * c)⁻¹ * a + (c / 2) * b = Real.sqrt (a * b) := by
        have hc_sq : c ^ 2 = a / b := Real.sq_sqrt (div_pos ha_pos hb_pos).le
        have hsq_ab : c * Real.sqrt (a * b) = a := by
          rw [show c = Real.sqrt (a / b) from rfl, ← Real.sqrt_mul (div_pos ha_pos hb_pos).le,
            show a / b * (a * b) = a ^ 2 by have := ne_of_gt hb_pos; field_simp, Real.sqrt_sq ha0]
        have h1 : (2 * c)⁻¹ * a + (c / 2) * b = (a + c ^ 2 * b) / (2 * c) := by
          have hcne := ne_of_gt hc_pos; field_simp
        rw [h1, hc_sq, div_mul_cancel₀ _ (ne_of_gt hb_pos),
          show (a + a) / (2 * c) = a / c by ring, div_eq_iff (ne_of_gt hc_pos)]
        linarith
      rw [hrhs] at hle
      have hsq := pow_le_pow_left₀ hU_nn hle 2
      rwa [Real.sq_sqrt (mul_nonneg ha0 hb0)] at hsq

/-- Jensen's inequality for `Real.sqrt`: `E[√X] ≤ √(E[X])` for `X ≥ 0` integrable. -/
theorem integral_sqrt_le_sqrt_integral {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) (hX0 : ∀ ω, 0 ≤ X ω) :
    ∫ ω, Real.sqrt (X ω) ∂μ ≤ Real.sqrt (∫ ω, X ω ∂μ) := by
  have hsq_int : Integrable (fun ω => Real.sqrt (X ω)) μ := by
    refine ((integrable_const (1 : ℝ)).add hX).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (X ω) - 1), Real.sq_sqrt (hX0 ω)]
  have hcs := sq_integral_le_integral_div_mul_integral (U := fun ω => Real.sqrt (X ω))
    (W := fun _ => (1 : ℝ)) (fun ω => Real.sqrt_nonneg _) (fun _ => zero_lt_one)
    hsq_int (by simpa [Real.sq_sqrt (hX0 _)] using hX) (integrable_const (1 : ℝ))
  simp only [div_one, integral_const, probReal_univ, one_smul, mul_one] at hcs
  have heq : (fun ω => Real.sqrt (X ω) ^ 2) = X := funext fun ω => Real.sq_sqrt (hX0 ω)
  rw [heq] at hcs
  have hroot := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq (integral_nonneg fun ω => Real.sqrt_nonneg _)] at hroot

/-! ### 2. Normalized Gradient, Adaptive Step-Size, and Weighted Norm Helpers -/

section StochasticHelpers

variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε βMax θLim C₀ θ' : ℝ}
variable {α β θ a : ℕ → ℝ} {N : ℕ} {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Pointwise coordinate equality between stochastic and deterministic normalized gradients. -/
theorem normalizedGradSeq_eq_normalizedGrad (θ : ℕ → ℝ) (ε : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    normalizedGradSeq θ ε g t ω = normalizedGrad θ ε (fun s => g s ω) t := by
  ext k; rw [normalizedGradSeq_apply, normalizedGrad_apply, vSeq_def]

/-- Coordinatewise unit bound `|normalizedGradSeq_{t,k}| ≤ 1` for `t ≥ 1`. -/
theorem abs_normalizedGradSeq_le_one
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    |normalizedGradSeq θ ε g t ω k| ≤ 1 := by
  have hv := vSeq_pos hθ0 hθ1 hε g t ω k
  rw [normalizedGradSeq_apply, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (Real.sqrt_pos.mpr hv), div_le_one (Real.sqrt_pos.mpr hv),
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sub_pos.mpr (hθ1 t ht)).le, vSeq_def]
  exact Real.sqrt_le_sqrt (adamV_ge_one_sub_theta_mul_sq hθ0 hθ1 hε (fun s => g s ω) ht k)

/-- Integrability of each squared coordinate `(normalizedGradSeq_{t,k})^2`. -/
theorem integrable_normalizedGradSeq_coord_sq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    Integrable (fun ω => (normalizedGradSeq θ ε g t ω k) ^ 2) μ :=
  Integrable.of_bound
    (((stronglyMeasurable_coord (stronglyMeasurable_normalizedGradSeq hA.g_meas ht) k).mono
      (ℱ.le t)).pow 2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _)
        (abs_normalizedGradSeq_le_one hR.theta_pos hR.theta_lt_one hA.eps_pos ht ω k) 2)

/-- Sum of expected squared coordinates equals expected squared Euclidean norm of
`normalizedGradSeq`. -/
theorem sum_integral_normalizedGradSeq_sq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    ∑ k : Fin d, ∫ ω, (normalizedGradSeq θ ε g t ω k) ^ 2 ∂μ =
      ∫ ω, ‖normalizedGradSeq θ ε g t ω‖ ^ 2 ∂μ := by
  rw [← integral_finsetSum Finset.univ fun k _ => integrable_normalizedGradSeq_coord_sq hR hA ht k]
  congr 1; funext ω; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]

/-- Non-negativity of the predictable adaptive learning rate `η̂_{t,k}`. -/
theorem etaHatSeq_nonneg (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (hα : ∀ t ≥ 1, 0 < α t) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    0 ≤ etaHatSeq ℱ μ α θ ε g t ω k := by
  rw [etaHatSeq_apply]; exact div_nonneg (hα t ht).le (Real.sqrt_nonneg _)

/-- Deterministic upper bound on `η̂_{t,k}` via `v̂_{t,k} ≥ Θ_{(t,0)} ε`. -/
theorem etaHatSeq_le_const (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (hα : ∀ t ≥ 1, 0 < α t) (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    etaHatSeq ℱ μ α θ ε g t ω k ≤ α t / Real.sqrt (thetaProd θ t 0 * ε) := by
  rw [etaHatSeq_apply]
  exact div_le_div_of_nonneg_left (hα t ht).le
    (Real.sqrt_pos.mpr (mul_pos (thetaProd_pos hθ0 t 0) hε))
    (Real.sqrt_le_sqrt (vHatSeq_ge_thetaProd_mul_eps ℱ μ hθ0 hθ1 g ht ω k))

/-- Integrability of `η̂_{t,k} (∇_k f(x_t))^2`. -/
theorem integrable_etaHat_mul_grad_sq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    Integrable (fun ω =>
      etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2) μ := by
  set Gmax := ‖gradient f x₁‖ + L * ((t : ℝ) * (Real.sqrt d * (C₀ * chiSeq α θ 1 /
    Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ')))))
  set Emax := α t / Real.sqrt (thetaProd θ t 0 * ε)
  have hme := (stronglyMeasurable_coord
    (stronglyMeasurable_etaHatSeq ℱ μ (α := α) (θ := θ) (ε := ε) hA.g_meas t) k).mono
    (ℱ.le (t - 1))
  have hmg := (stronglyMeasurable_coord
    (hA.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_xSeq (α := α) (β := β) (θ := θ) (ε := ε) (x₁ := x₁) hA.g_meas t))
    k).mono (ℱ.le (t - 1))
  refine Integrable.of_bound (hme.mul (hmg.pow 2)).aestronglyMeasurable (Emax * Gmax ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      have hg_le : |gradient f (xSeq α β θ ε x₁ g t ω) k| ≤ Gmax := by
        rw [← Real.norm_eq_abs, xSeq_def]
        exact le_trans (PiLp.norm_apply_le _ k)
          (norm_gradient_adamX_le_const hR hC hA.eps_pos hA.lipschitz_grad x₁ (fun s => g s ω) ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k) (sq_nonneg _))]
      exact mul_le_mul (etaHatSeq_le_const ℱ μ hR.alpha_pos hR.theta_pos hR.theta_lt_one hA.eps_pos
        ht ω k) (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg_le 2)
        (sq_nonneg _) (div_nonneg (hR.alpha_pos t ht).le (Real.sqrt_nonneg _)))

/-- Sum over coordinates of `E[η̂_{t,k} (∇_k f(x_t))^2]` equals `E[‖∇f(x_t)‖_{η̂_t}^2]`. -/
theorem sum_integral_etaHat_mul_grad_sq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    ∑ k : Fin d, ∫ ω, etaHatSeq ℱ μ α θ ε g t ω k *
        (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 ∂μ =
      ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
        (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ := by
  rw [← integral_finsetSum Finset.univ fun k _ => integrable_etaHat_mul_grad_sq hR hC hA ht k]
  congr 1; funext ω; rw [weightedNormSq_def]

/-- Non-negativity of `E[‖∇f(x_t)‖_{η̂_t}^2]`. -/
theorem integral_weightedNormSq_nonneg
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) (hα : ∀ t ≥ 1, 0 < α t)
    {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
      (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ :=
  integral_nonneg fun ω => by
    rw [weightedNormSq_def]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hα ht ω k) (sq_nonneg _)

/-- For any bounded `ℱ_{t-1}`-measurable `Y`, `E[Y g_{t,k}] = E[Y ∇_k f(x_t)]`. -/
theorem expected_predictable_mul_g_coord [IsProbabilityMeasure μ]
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g)
    {t : ℕ} (ht : 1 ≤ t) (k : Fin d) {Y : Ω → ℝ}
    (hY_meas : StronglyMeasurable[ℱ (t - 1)] Y) {B : ℝ} (hY_bd : ∀ ω, |Y ω| ≤ B) :
    ∫ ω, Y ω * g t ω k ∂μ = ∫ ω, Y ω * gradient f (xSeq α β θ ε x₁ g t ω) k ∂μ := by
  have hg_int : Integrable (fun ω => g t ω k) μ := integrable_g_coord hA ht k
  have hYg_int : Integrable (fun ω => Y ω * g t ω k) μ := by
    refine (hg_int.norm.const_mul B).mono'
      ((hY_meas.mono (ℱ.le (t - 1))).mul
        ((stronglyMeasurable_coord (hA.g_meas t ht) k).mono (ℱ.le t))).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hY_bd ω) (abs_nonneg _)
  have hproj_comm := ContinuousLinearMap.comp_condExp_comm (m := ℱ (t - 1))
    (integrable_g hA ht) (EuclideanSpace.proj k)
  have hunb_k : μ[fun ω => g t ω k | ℱ (t - 1)] =ᵐ[μ]
      fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k := by
    filter_upwards [hproj_comm, hA.unbiased t ht] with ω h1 h2
    have h1' : μ[g t | ℱ (t - 1)] ω k = μ[fun ω' => g t ω' k | ℱ (t - 1)] ω := h1
    rw [← h1', h2]
  have hpull : μ[fun ω => Y ω * g t ω k | ℱ (t - 1)] =ᵐ[μ]
      fun ω => Y ω * μ[fun ω' => g t ω' k | ℱ (t - 1)] ω :=
    condExp_mul_of_stronglyMeasurable_left (f := Y) (g := fun ω => g t ω k) hY_meas hYg_int hg_int
  rw [← integral_condExp (ℱ.le (t - 1)), integral_congr_ae hpull]
  refine integral_congr_ae ?_
  filter_upwards [hunb_k] with ω hω; rw [hω]

/-! ### 3. Lemma `lemma1`: Descent Telescope Bound (`sample.tex:308-313`) -/

/-- Lemma `lemma1` (`sample.tex:308-313`):
`f* ≤ f(x₁) + ∑_{t=1}^T E[⟨∇f(x_t), Δ_t⟩ + L ‖Δ_t‖^2]`. -/
theorem descent_sum_bound [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) (T : ℕ) :
    fStar ≤ f x₁ + ∑ t ∈ Finset.Icc 1 T, MVal μ f L α β θ ε x₁ g t := by
  have hpoint : ∀ ω : Ω, fStar ≤ f x₁ + ∑ t ∈ Finset.Icc 1 T,
      (inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω) +
        L * ‖deltaSeq α β θ ε g t ω‖ ^ 2) := by
    intro ω
    have htele : f (xSeq α β θ ε x₁ g (T + 1) ω) - f x₁ ≤
        ∑ t ∈ Finset.Icc 1 T,
          (inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω) +
            L * ‖deltaSeq α β θ ε g t ω‖ ^ 2) := by
      induction T with
      | zero => simp
      | succ n ih =>
        rw [Icc_one_succ n, Finset.sum_insert (by simp)]
        have hq := hA.lipschitz_grad.apply_le_quadratic_upper
          (xSeq α β θ ε x₁ g (n + 1) ω) (xSeq α β θ ε x₁ g (n + 2) ω)
        rw [xSeq_succ_sub_eq_deltaSeq α β θ ε x₁ g (Nat.succ_pos n) ω] at hq
        have hL : 0 ≤ L := hA.lipschitz_grad.nonneg
        nlinarith [sq_nonneg ‖deltaSeq α β θ ε g (n + 1) ω‖]
    linarith [hA.lower_bound (xSeq α β θ ε x₁ g (T + 1) ω)]
  have hint_term : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω =>
      inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω) +
        L * ‖deltaSeq α β θ ε g t ω‖ ^ 2) μ := fun t ht =>
    (integrable_inner_grad_delta hR hC hA (Finset.mem_Icc.mp ht).1).add
      ((integrable_norm_deltaSeq_sq hR hC hA t).const_mul L)
  have hint_rhs : Integrable (fun ω => f x₁ + ∑ t ∈ Finset.Icc 1 T,
      (inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω) +
        L * ‖deltaSeq α β θ ε g t ω‖ ^ 2)) μ :=
    (integrable_const (f x₁)).add (integrable_finsetSum _ hint_term)
  have hle := integral_mono (integrable_const fStar) hint_rhs hpoint
  rw [integral_const, probReal_univ, one_smul, integral_add (integrable_const _)
    (integrable_finsetSum _ hint_term), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ hint_term] at hle
  simpa only [MVal_def] using hle

/-! ### 4. Conditional-Moment and Expected `ℓ_1`-Norm Bounds -/

/-- `δ_{t,k}^2 = E[g_{t,k}^2 | ℱ_{t-1}]` a.e. -/
theorem deltaSqSeq_ae_eq_condExp (t : ℕ) (k : Fin d) :
    (fun ω => deltaSqSeq ℱ μ g t ω k) =ᵐ[μ] μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] := by
  have hnn : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  filter_upwards [hnn] with ω hω
  change (0 : ℝ) ≤ μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] ω at hω
  rw [deltaSqSeq_apply, max_eq_right hω]

/-- Coordinatewise conditional second-moment bound `δ_{t,k}^2 ≤ G^2` a.e. (`sample.tex:1253`). -/
theorem deltaSqSeq_ae_le_G_sq
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    ∀ᵐ ω ∂μ, deltaSqSeq ℱ μ g t ω k ≤ G ^ 2 := by
  have hmono : μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] ≤ᵐ[μ]
      μ[fun ω' => ‖g t ω'‖ ^ 2 | ℱ (t - 1)] :=
    condExp_mono (integrable_g_coord_sq hA ht k) (hA.g_sq_integrable t ht)
      (Filter.Eventually.of_forall fun ω => by
        dsimp only; rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (g t ω) k) 2)
  filter_upwards [deltaSqSeq_ae_eq_condExp (ℱ := ℱ) (μ := μ) (g := g) t k,
    hmono, hA.second_moment_le t ht] with ω h1 h2 h3
  exact le_trans (h1.le.trans h2) h3

/-- Coordinatewise conditional RMS bound `δ_{t,k} ≤ G` a.e. (`sample.tex:1253`). -/
theorem deltaCoordSeq_ae_le_G
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    ∀ᵐ ω ∂μ, deltaCoordSeq ℱ μ g t ω k ≤ G := by
  filter_upwards [deltaSqSeq_ae_le_G_sq hA ht k] with ω hω
  rw [deltaCoordSeq_apply]
  have h := Real.sqrt_le_sqrt hω
  rwa [Real.sqrt_sq hA.G_nonneg] at h

/-- Pointwise a.e. bound `√(η̂_{t,k}) δ_{t,k} ≤ √(G χ_t)` (`sample.tex:1253-1260`). -/
theorem sqrt_etaHat_mul_deltaCoord_ae_le
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    ∀ᵐ ω ∂μ, Real.sqrt (etaHatSeq ℱ μ α θ ε g t ω k) * deltaCoordSeq ℱ μ g t ω k ≤
      Real.sqrt (G * chiSeq α θ t) := by
  filter_upwards [deltaCoordSeq_ae_le_G hA ht k] with ω hδG
  set δ := deltaCoordSeq ℱ μ g t ω k
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; rw [deltaCoordSeq_apply]; exact Real.sqrt_nonneg _
  have h1θ : 0 < 1 - θ t := sub_pos.mpr (hR.theta_lt_one t ht)
  have hδsq : δ ^ 2 = deltaSqSeq ℱ μ g t ω k := by
    dsimp only [δ]; rw [deltaCoordSeq_apply, deltaSqSeq_apply]; exact Real.sq_sqrt (le_max_left _ _)
  have hvh_ge : (1 - θ t) * δ ^ 2 ≤ vHatSeq ℱ μ θ ε g t ω k := by
    rw [vHatSeq_apply, hδsq]
    have hv_nn : 0 ≤ θ t * vSeq θ ε g (t - 1) ω k :=
      mul_nonneg (hR.theta_pos t ht).le
        (vSeq_pos hR.theta_pos hR.theta_lt_one hA.eps_pos g (t - 1) ω k).le
    linarith
  have hη_nn := etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k
  have hsq_le : etaHatSeq ℱ μ α θ ε g t ω k * δ ^ 2 ≤ G * chiSeq α θ t := by
    rcases eq_or_lt_of_le hδ0 with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg hA.G_nonneg (hR.chi_pos ht).le
    · rw [etaHatSeq_apply, chiSeq_def]
      have hroot_ge : Real.sqrt (1 - θ t) * δ ≤ Real.sqrt (vHatSeq ℱ μ θ ε g t ω k) := by
        rw [← Real.sqrt_sq hδ0, ← Real.sqrt_mul h1θ.le]; exact Real.sqrt_le_sqrt hvh_ge
      calc α t / Real.sqrt (vHatSeq ℱ μ θ ε g t ω k) * δ ^ 2
          ≤ α t / (Real.sqrt (1 - θ t) * δ) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (hR.alpha_pos t ht).le
                (mul_pos (Real.sqrt_pos.mpr h1θ) hpos) hroot_ge) (sq_nonneg _)
        _ = δ * (α t / Real.sqrt (1 - θ t)) := by
            have h1 := ne_of_gt hpos; have h2 := ne_of_gt (Real.sqrt_pos.mpr h1θ); field_simp
        _ ≤ G * (α t / Real.sqrt (1 - θ t)) :=
            mul_le_mul_of_nonneg_right hδG
              (div_nonneg (hR.alpha_pos t ht).le (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq hδ0, ← Real.sqrt_mul hη_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- Unconditional second-moment bound `E[‖g_t‖^2] ≤ G^2` for `t ≥ 1`. -/
theorem expected_norm_g_sq_le [IsProbabilityMeasure μ]
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ G ^ 2 := by
  rw [← integral_condExp (ℱ.le (t - 1))]
  calc ∫ ω, μ[fun ω' => ‖g t ω'‖ ^ 2 | ℱ (t - 1)] ω ∂μ
      ≤ ∫ _ω, G ^ 2 ∂μ :=
        integral_mono_ae integrable_condExp (integrable_const _) (hA.second_moment_le t ht)
    _ = G ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- Expected `ℓ_1` norm bound `E[‖v_t‖_1] ≤ G^2 + ε d` (`sample.tex:1724`). -/
theorem expected_l1Norm_vSeq_le [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) (t : ℕ) :
    ∫ ω, l1Norm (vSeq θ ε g t ω) ∂μ ≤ G ^ 2 + ε * d := by
  have hl1_eq : ∀ n ω, l1Norm (vSeq θ ε g n ω) = ∑ k : Fin d, vSeq θ ε g n ω k := fun n ω => by
    rw [l1Norm_def]
    exact Finset.sum_congr rfl fun k _ =>
      abs_of_pos (vSeq_pos hR.theta_pos hR.theta_lt_one hA.eps_pos g n ω k)
  induction t with
  | zero =>
    simp_rw [hl1_eq 0, vSeq_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg G]
  | succ n ih =>
    have hstep : (fun ω => l1Norm (vSeq θ ε g (n + 1) ω)) =
        fun ω => θ (n + 1) * l1Norm (vSeq θ ε g n ω) + (1 - θ (n + 1)) * ‖g (n + 1) ω‖ ^ 2 := by
      funext ω; rw [hl1_eq (n + 1) ω, hl1_eq n ω]
      simp_rw [vSeq_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [EuclideanSpace.norm_sq_eq]
      congr 2; exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
    have hint_l1 : Integrable (fun ω => l1Norm (vSeq θ ε g n ω)) μ := by
      simp_rw [hl1_eq n]
      exact integrable_finsetSum Finset.univ fun k _ => integrable_vSeq_coord hA n k
    rw [hstep, integral_add (hint_l1.const_mul _)
      ((hA.g_sq_integrable (n + 1) (Nat.succ_pos n)).const_mul _),
      integral_const_mul, integral_const_mul]
    have hθ0 := (hR.theta_pos (n + 1) (Nat.succ_pos n)).le
    have h1θ := (sub_pos.mpr (hR.theta_lt_one (n + 1) (Nat.succ_pos n))).le
    have hg_le := expected_norm_g_sq_le hA (Nat.succ_pos n)
    have hεd : 0 ≤ ε * d := mul_nonneg hA.eps_pos.le (Nat.cast_nonneg d)
    nlinarith

/-- Expected `ℓ_1` norm bound `E[‖v̂_t‖_1] ≤ G^2 + ε d` (`sample.tex:1727`). -/
theorem expected_l1Norm_vHatSeq_le [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, l1Norm (vHatSeq ℱ μ θ ε g t ω) ∂μ ≤ G ^ 2 + ε * d := by
  have hl1_eq : (fun ω => l1Norm (vHatSeq ℱ μ θ ε g t ω)) =
      fun ω => θ t * l1Norm (vSeq θ ε g (t - 1) ω) +
        (1 - θ t) * ∑ k : Fin d, deltaSqSeq ℱ μ g t ω k := by
    funext ω; rw [l1Norm_def, l1Norm_def]
    calc ∑ k : Fin d, |vHatSeq ℱ μ θ ε g t ω k|
        = ∑ k : Fin d, (θ t * vSeq θ ε g (t - 1) ω k + (1 - θ t) * deltaSqSeq ℱ μ g t ω k) :=
          Finset.sum_congr rfl fun k _ => by
            rw [abs_of_pos (vHatSeq_pos ℱ μ hR.theta_pos hR.theta_lt_one hA.eps_pos g ht ω k),
              vHatSeq_apply]
      _ = θ t * (∑ k : Fin d, |vSeq θ ε g (t - 1) ω k|) +
            (1 - θ t) * ∑ k : Fin d, deltaSqSeq ℱ μ g t ω k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2; exact Finset.sum_congr rfl fun k _ =>
            (abs_of_pos (vSeq_pos hR.theta_pos hR.theta_lt_one hA.eps_pos g (t - 1) ω k)).symm
  have hint_v : Integrable (fun ω => l1Norm (vSeq θ ε g (t - 1) ω)) μ := by
    rw [show (fun ω => l1Norm (vSeq θ ε g (t - 1) ω)) =
        fun ω => ∑ k : Fin d, vSeq θ ε g (t - 1) ω k by
      funext ω; rw [l1Norm_def]
      exact Finset.sum_congr rfl fun k _ =>
        abs_of_pos (vSeq_pos hR.theta_pos hR.theta_lt_one hA.eps_pos g (t - 1) ω k)]
    exact integrable_finsetSum Finset.univ fun k _ => integrable_vSeq_coord hA (t - 1) k
  have hint_δ : Integrable (fun ω => ∑ k : Fin d, deltaSqSeq ℱ μ g t ω k) μ :=
    integrable_finsetSum Finset.univ fun k _ => integrable_deltaSqSeq_coord ℱ μ g t k
  have hsum_δ : ∫ ω, (∑ k : Fin d, deltaSqSeq ℱ μ g t ω k) ∂μ = ∫ ω, ‖g t ω‖ ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun k _ => integrable_deltaSqSeq_coord ℱ μ g t k]
    have hcoord : ∀ k : Fin d, ∫ ω, deltaSqSeq ℱ μ g t ω k ∂μ = ∫ ω, (g t ω k) ^ 2 ∂μ := fun k => by
      rw [integral_congr_ae (deltaSqSeq_ae_eq_condExp (ℱ := ℱ) (μ := μ) (g := g) t k),
        integral_condExp (ℱ.le (t - 1))]
    simp_rw [hcoord, ← integral_finsetSum _ fun k _ => integrable_g_coord_sq hA ht k]
    congr 1; funext ω; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hl1_eq, integral_add (hint_v.const_mul _) (hint_δ.const_mul _),
    integral_const_mul, integral_const_mul, hsum_δ]
  have hθ0 := (hR.theta_pos t ht).le
  have h1θ := (sub_pos.mpr (hR.theta_lt_one t ht)).le
  have hv_le := expected_l1Norm_vSeq_le hR hA (t - 1)
  have hg_le := expected_norm_g_sq_le hA ht
  have hεd : 0 ≤ ε * d := mul_nonneg hA.eps_pos.le (Nat.cast_nonneg d)
  nlinarith

end StochasticHelpers

end

end

end Papers.arxiv_2101_05471
