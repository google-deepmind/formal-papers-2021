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

public import Papers.arxiv_2101_05471.MomentBounds

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Potential Recurrence Bounds (`lem1-004`) for Practical Adam (`arXiv:2101.05471v2`)

This module proves Lemma `lem1-004` (`sample.tex:1170-1390`, Equations `2-012` and `2-013`)
for Chen, Shen, Zou, and Liu (`arXiv:2101.05471v2`) under standard Lean axioms:

1. Coordinatewise Young-inequality bounds for Terms `(III)` and `(IV)` via monotone truncation on
   `{δ_{t,k}^2 ≥ 1 / (n + 1)}` and dominated convergence.
2. `MVal_recurrence_le`: recursive potential bound for `M_t` (`t ≥ 2`).
3. `MVal_one_le_sharp` and `MVal_one_le`: base-case potential bounds for `M_1`.
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

noncomputable section

public section

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}

section PotentialRecurrence

variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε βMax θLim C₀ θ' : ℝ}
variable {α β θ a : ℕ → ℝ} {N : ℕ} {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private theorem stronglyMeasurable_coord {m : MeasurableSpace Ω}
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : StronglyMeasurable[m] u) (k : Fin d) :
    StronglyMeasurable[m] (fun ω => u ω k) :=
  (EuclideanSpace.proj k).continuous.comp_stronglyMeasurable hu

private theorem young_step_bound {β_t p q : ℝ} (h1β : 0 < 1 - β_t) :
    p * q ≤ (1 - β_t) / 4 * p ^ 2 + (1 / (1 - β_t)) * q ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt (1 - β_t) / 2 * p - q / Real.sqrt (1 - β_t)) ^ 2 := sq_nonneg _
  have hs := ne_of_gt (Real.sqrt_pos.mpr h1β)
  have hsq' : (Real.sqrt (1 - β_t) / 2 * p - q / Real.sqrt (1 - β_t)) ^ 2 =
      (1 - β_t) / 4 * p ^ 2 - p * q + (1 / (1 - β_t)) * q ^ 2 := by
    rw [sub_sq, mul_pow, div_pow, div_pow, Real.sq_sqrt h1β.le]; field_simp; ring
  linarith

private theorem constC2'_nonneg (hR : ParamRestrictions α β θ βMax θLim C₀ a) :
    0 ≤ constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) := by
  rw [constC2'_def]
  have h1 : 0 ≤ (βMax / (1 - βMax)) /
      Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * θ 1) :=
    div_nonneg (div_nonneg hR.betaMax_nonneg (sub_pos.mpr hR.betaMax_lt_one).le)
      (Real.sqrt_nonneg _)
  linarith

/-- Shared pointwise factor bound for Terms `(III)` and `(IV)`:
`|(1 - θ_t) g_{t,k} / √v_{t,k} * C_fn| ≤ C₂' (1 - β_t) |normalizedGrad_{t,k}|`. -/
private theorem abs_step_ratio_mul_le (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) {cVal : ℝ}
    (hc : |cVal| ≤ constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) /
      Real.sqrt (1 - θ t)) :
    |(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |cVal| ≤
      constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) *
        |normalizedGradSeq θ ε g t ω k| := by
  have h1θ : 0 < 1 - θ t := sub_pos.mpr (hR.theta_lt_one t ht)
  have hv := vSeq_pos hR.theta_pos hR.theta_lt_one hε g t ω k
  have hratio : |(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| =
      Real.sqrt (1 - θ t) * |normalizedGradSeq θ ε g t ω k| := by
    simp only [normalizedGradSeq_apply, abs_div, abs_mul, abs_of_pos h1θ,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt h1θ.le]
  rw [hratio]
  calc Real.sqrt (1 - θ t) * |normalizedGradSeq θ ε g t ω k| * |cVal|
      ≤ Real.sqrt (1 - θ t) * |normalizedGradSeq θ ε g t ω k| *
          (constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) /
            Real.sqrt (1 - θ t)) :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    _ = constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) *
          |normalizedGradSeq θ ε g t ω k| := by
        have hne := ne_of_gt (Real.sqrt_pos.mpr h1θ); field_simp

private theorem q_sq_term_le (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hG : 0 ≤ G) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    let C₂' := constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1)
    let q := Real.sqrt (G * chiSeq α θ t) * C₂' * (1 - β t) * |normalizedGradSeq θ ε g t ω k|
    (1 / (1 - β t)) * q ^ 2 ≤
      C₂' ^ 2 * G * chiSeq α θ t * (normalizedGradSeq θ ε g t ω k) ^ 2 := by
  intro C₂' q
  have h1β : 0 < 1 - β t := by linarith [hR.beta_le t ht, hR.betaMax_lt_one]
  dsimp only [q]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hG (hR.chi_pos ht).le), sq_abs]
  have hne := ne_of_gt h1β
  have heq : 1 / (1 - β t) *
      (G * chiSeq α θ t * C₂' ^ 2 * (1 - β t) ^ 2 * (normalizedGradSeq θ ε g t ω k) ^ 2) =
      (1 - β t) * (C₂' ^ 2 * G * chiSeq α θ t * (normalizedGradSeq θ ε g t ω k) ^ 2) := by
    field_simp
  rw [heq]
  have hnn : 0 ≤ C₂' ^ 2 * G * chiSeq α θ t * (normalizedGradSeq θ ε g t ω k) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hG) (hR.chi_pos ht).le) (sq_nonneg _)
  nlinarith [hR.beta_nonneg t ht]

private theorem thetaProd_pos_local {θ : ℕ → ℝ} (hθ0 : ∀ j ≥ 1, 0 < θ j) (t i : ℕ) :
    0 < thetaProd θ t i := by
  rw [thetaProd_def]
  exact Finset.prod_pos fun j hj => hθ0 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1)

private def gradCoordBound (f : EuclideanSpace ℝ (Fin d) → ℝ) (L C₀ βMax θ' : ℝ)
    (α θ : ℕ → ℝ) (N : ℕ) (x₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ‖gradient f x₁‖ + L * ((t : ℝ) * (Real.sqrt d *
    (C₀ * chiSeq α θ 1 / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ')))))

private theorem gradCoordBound_nonneg
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hL : 0 ≤ L)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (θ' : ℝ) (N t : ℕ) :
    0 ≤ gradCoordBound f L C₀ βMax θ' α θ N x₁ t := by
  dsimp only [gradCoordBound]
  have hD : 0 ≤ Real.sqrt d *
      (C₀ * chiSeq α θ 1 / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ'))) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (mul_nonneg hR.C₀_pos.le (hR.chi_pos le_rfl).le) (Real.sqrt_nonneg _))
  exact add_nonneg (norm_nonneg _) (mul_nonneg hL (mul_nonneg (Nat.cast_nonneg _) hD))

private theorem abs_grad_xSeq_coord_le
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (hf : Optimization.IsLipschitzGrad L f) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    |gradient f (xSeq α β θ ε x₁ g t ω) k| ≤ gradCoordBound f L C₀ βMax θ' α θ N x₁ t := by
  rw [← Real.norm_eq_abs, xSeq_def]
  exact le_trans (PiLp.norm_apply_le _ k)
    (norm_gradient_adamX_le_const hR hC hε hf x₁ (fun s => g s ω) ht)

private theorem integral_grad_termIII_le [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g)
    {t : ℕ} (ht : 1 ≤ t) (k : Fin d) {A_fn : Ω → ℝ}
    (hA_meas : StronglyMeasurable[m₀] A_fn)
    (hA_bd : ∀ ω, |A_fn ω| ≤
      constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) / Real.sqrt (1 - θ t)) :
    let C₂' := constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1)
    Integrable (fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k *
      (etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
        ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn ω)) μ ∧
    ∫ ω, gradient f (xSeq α β θ ε x₁ g t ω) k *
      (etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
        ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn ω) ∂μ ≤
      (1 - β t) / 4 *
        ∫ ω, etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 ∂μ +
      C₂' ^ 2 * G * chiSeq α θ t * ∫ ω, (normalizedGradSeq θ ε g t ω k) ^ 2 ∂μ := by
  intro C₂'
  set Gmax := gradCoordBound f L C₀ βMax θ' α θ N x₁ t
  set Emax := α t / Real.sqrt (thetaProd θ t 0 * ε)
  have h1β : 0 < 1 - β t := by linarith [hR.beta_le t ht, hR.betaMax_lt_one]
  have hC₂'_nn : 0 ≤ C₂' := constC2'_nonneg hR
  have hGmax_nn : 0 ≤ Gmax := gradCoordBound_nonneg hR hA.lipschitz_grad.nonneg f x₁ θ' N t
  have hEmax_pos : 0 < Emax :=
    div_pos (hR.alpha_pos t ht)
      (Real.sqrt_pos.mpr (mul_pos (thetaProd_pos_local hR.theta_pos t 0) hA.eps_pos))
  have hgrad_bd : ∀ ω, |gradient f (xSeq α β θ ε x₁ g t ω) k| ≤ Gmax := fun ω =>
    abs_grad_xSeq_coord_le hR hC hA.eps_pos hA.lipschitz_grad x₁ g ht ω k
  set F : Ω → ℝ := fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k *
      (etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
        ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn ω)
  have hmg : StronglyMeasurable[ℱ (t - 1)] (fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k) :=
    stronglyMeasurable_coord
      (hA.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
        (stronglyMeasurable_xSeq hA.g_meas t)) k
  have hme : StronglyMeasurable[ℱ (t - 1)] (fun ω => etaHatSeq ℱ μ α θ ε g t ω k) :=
    stronglyMeasurable_coord
      (stronglyMeasurable_etaHatSeq ℱ μ (α := α) (θ := θ) (ε := ε) hA.g_meas t) k
  have hmgk : StronglyMeasurable[m₀] (fun ω => g t ω k) :=
    (stronglyMeasurable_coord (hA.g_meas t ht) k).mono (ℱ.le t)
  have hmv : StronglyMeasurable[m₀] (fun ω => vSeq θ ε g t ω k) :=
    (stronglyMeasurable_coord
      (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hA.g_meas t) k).mono (ℱ.le t)
  have hF_meas : StronglyMeasurable[m₀] F :=
    (hmg.mono (ℱ.le (t - 1))).mul ((((hme.mono (ℱ.le (t - 1))).mul hmgk).mul
      ((stronglyMeasurable_const.mul hmgk).div
        (Real.continuous_sqrt.comp_stronglyMeasurable hmv))).mul hA_meas)
  have hF_int : Integrable F μ := by
    refine ((integrable_g_coord hA ht k).norm.const_mul
      (Gmax * Emax * (C₂' * (1 - β t)))).mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k),
      Real.norm_eq_abs]
    have h1 : |gradient f (xSeq α β θ ε x₁ g t ω) k| * (etaHatSeq ℱ μ α θ ε g t ω k * |g t ω k|) ≤
        Gmax * (Emax * |g t ω k|) :=
      mul_le_mul (hgrad_bd ω)
        (mul_le_mul_of_nonneg_right
          (etaHatSeq_le_const ℱ μ hR.alpha_pos hR.theta_pos hR.theta_lt_one hA.eps_pos ht ω k)
          (abs_nonneg _))
        (mul_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k)
          (abs_nonneg _)) hGmax_nn
    have hng := abs_normalizedGradSeq_le_one (g := g) hR.theta_pos hR.theta_lt_one hA.eps_pos ht ω k
    have h2' := mul_le_mul_of_nonneg_left hng (mul_nonneg hC₂'_nn h1β.le)
    rw [mul_one] at h2'
    have h2 : |(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |A_fn ω| ≤ C₂' * (1 - β t) :=
      le_trans (abs_step_ratio_mul_le hR hA.eps_pos ht ω k (hA_bd ω)) h2'
    calc _ = (|gradient f (xSeq α β θ ε x₁ g t ω) k| *
              (etaHatSeq ℱ μ α θ ε g t ω k * |g t ω k|)) *
              (|(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |A_fn ω|) := by ring
      _ ≤ (Gmax * (Emax * |g t ω k|)) * (C₂' * (1 - β t)) :=
          mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg hGmax_nn (mul_nonneg hEmax_pos.le (abs_nonneg _)))
      _ = Gmax * Emax * (C₂' * (1 - β t)) * |g t ω k| := by ring
  refine ⟨hF_int, ?_⟩
  have hmδ : StronglyMeasurable[ℱ (t - 1)] (fun ω => deltaSqSeq ℱ μ g t ω k) :=
    stronglyMeasurable_coord (stronglyMeasurable_deltaSqSeq ℱ μ g t) k
  set E : Set Ω := {ω | 0 < deltaSqSeq ℱ μ g t ω k}
  have hE_meas' : MeasurableSet[ℱ (t - 1)] E := measurableSet_lt measurable_const hmδ.measurable
  have hE_meas : MeasurableSet E := ℱ.le (t - 1) _ hE_meas'
  have hEc_zero : ∀ᵐ ω ∂μ, ω ∈ Eᶜ → F ω = 0 := by
    have hEc_meas : MeasurableSet Eᶜ := hE_meas.compl
    have hset_eq : ∫ ω in Eᶜ, (g t ω k) ^ 2 ∂μ =
        ∫ ω in Eᶜ, μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] ω ∂μ :=
      (setIntegral_condExp (ℱ.le (t - 1)) (integrable_g_coord_sq hA ht k) hE_meas'.compl).symm
    have hset_le : ∫ ω in Eᶜ, (g t ω k) ^ 2 ∂μ ≤ 0 := by
      rw [hset_eq]
      have hle_zero : ∀ᵐ ω ∂(μ.restrict Eᶜ),
          μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] ω ≤ 0 := by
        have hae := ae_restrict_of_ae (s := Eᶜ)
          (deltaSqSeq_ae_eq_condExp (ℱ := ℱ) (μ := μ) (g := g) t k)
        filter_upwards [hae, ae_restrict_mem hEc_meas] with ω h1 h2
        rw [← h1]; simpa [E] using h2
      have hint_ce : IntegrableOn (μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)]) Eᶜ μ :=
        integrable_condExp.integrableOn
      calc ∫ ω in Eᶜ, μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] ω ∂μ
          ≤ ∫ _ω in Eᶜ, (0 : ℝ) ∂μ :=
            integral_mono_ae hint_ce (integrableOn_const (by simp)) hle_zero
        _ = 0 := integral_zero _ _
    have hset_eq0 : ∫ ω in Eᶜ, (g t ω k) ^ 2 ∂μ = 0 :=
      le_antisymm hset_le (setIntegral_nonneg hEc_meas fun _ _ => sq_nonneg _)
    have hg2_zero : ∀ᵐ ω ∂(μ.restrict Eᶜ), (g t ω k) ^ 2 = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_g_coord_sq hA ht k).integrableOn).mp hset_eq0
    rw [ae_restrict_iff' hEc_meas] at hg2_zero
    filter_upwards [hg2_zero] with ω hω hmem
    have hgk0 : g t ω k = 0 := sq_eq_zero_iff.mp (hω hmem)
    dsimp only [F]; rw [hgk0]; ring
  set RHS := (1 - β t) / 4 *
      ∫ ω, etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 ∂μ +
    C₂' ^ 2 * G * chiSeq α θ t * ∫ ω, (normalizedGradSeq θ ε g t ω k) ^ 2 ∂μ
  have hEn_bound : ∀ n : ℕ, ∫ ω, ({ω' | (1 : ℝ) / ((n : ℝ) + 1) ≤
      deltaSqSeq ℱ μ g t ω' k}).indicator (fun ω' => |F ω'|) ω ∂μ ≤ RHS := by
    intro n
    set En : Set Ω := {ω' | (1 : ℝ) / ((n : ℝ) + 1) ≤ deltaSqSeq ℱ μ g t ω' k}
    have hEn_meas' : MeasurableSet[ℱ (t - 1)] En := measurableSet_le measurable_const hmδ.measurable
    have hEn_meas : MeasurableSet En := ℱ.le (t - 1) _ hEn_meas'
    set Y : Ω → ℝ := En.indicator fun ω =>
      etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 /
        deltaSqSeq ℱ μ g t ω k
    have hY_meas : StronglyMeasurable[ℱ (t - 1)] Y :=
      ((hme.mul (hmg.pow 2)).div hmδ).indicator hEn_meas'
    have hY_bd : ∀ ω, |Y ω| ≤ Emax * Gmax ^ 2 * ((n : ℝ) + 1) := fun ω => by
      dsimp only [Y]
      by_cases hmem : ω ∈ En
      · rw [Set.indicator_of_mem hmem]
        have hδ_pos : 0 < deltaSqSeq ℱ μ g t ω k := lt_of_lt_of_le (by positivity) hmem
        rw [abs_of_nonneg (div_nonneg (mul_nonneg
          (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k) (sq_nonneg _))
          hδ_pos.le)]
        calc _ ≤ Emax * Gmax ^ 2 / ((1 : ℝ) / ((n : ℝ) + 1)) :=
              div_le_div₀ (mul_nonneg hEmax_pos.le (sq_nonneg _))
                (mul_le_mul (etaHatSeq_le_const ℱ μ hR.alpha_pos hR.theta_pos hR.theta_lt_one
                  hA.eps_pos ht ω k)
                  (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgrad_bd ω) 2)
                  (sq_nonneg _) hEmax_pos.le) (by positivity) hmem
          _ = Emax * Gmax ^ 2 * ((n : ℝ) + 1) := by field_simp
      · rw [Set.indicator_of_notMem hmem, abs_zero]; positivity
    have hYg2_int : Integrable (fun ω => Y ω * (g t ω k) ^ 2) μ := by
      refine ((integrable_g_coord_sq hA ht k).norm.const_mul
        (Emax * Gmax ^ 2 * ((n : ℝ) + 1))).mono'
        ((hY_meas.mono (ℱ.le (t - 1))).mul (hmgk.pow 2)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hY_bd ω) (abs_nonneg _)
    have hng2_int := integrable_normalizedGradSeq_coord_sq hR hA ht k
    have hpoint_ae : ∀ᵐ ω ∂μ, En.indicator (fun ω' => |F ω'|) ω ≤
        (1 - β t) / 4 * (Y ω * (g t ω k) ^ 2) +
          C₂' ^ 2 * G * chiSeq α θ t * (normalizedGradSeq θ ε g t ω k) ^ 2 := by
      filter_upwards [sqrt_etaHat_mul_deltaCoord_ae_le hR hA ht k] with ω hηδ
      by_cases hmem : ω ∈ En
      · rw [Set.indicator_of_mem hmem]
        have hδsq_pos : 0 < deltaSqSeq ℱ μ g t ω k := lt_of_lt_of_le (by positivity) hmem
        have hδ_pos : 0 < deltaCoordSeq ℱ μ g t ω k := by
          rw [deltaCoordSeq_apply]; exact Real.sqrt_pos.mpr hδsq_pos
        set p := Real.sqrt (etaHatSeq ℱ μ α θ ε g t ω k) *
          |gradient f (xSeq α β θ ε x₁ g t ω) k| * |g t ω k| / deltaCoordSeq ℱ μ g t ω k
        set q := Real.sqrt (G * chiSeq α θ t) * C₂' * (1 - β t) * |normalizedGradSeq θ ε g t ω k|
        have hF_le_pq : |F ω| ≤ p * q := by
          dsimp only [F]
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k)]
          have hfact : |gradient f (xSeq α β θ ε x₁ g t ω) k| *
              (etaHatSeq ℱ μ α θ ε g t ω k * |g t ω k| *
                |(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |A_fn ω|) =
              p * ((Real.sqrt (etaHatSeq ℱ μ α θ ε g t ω k) * deltaCoordSeq ℱ μ g t ω k) *
                (|(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |A_fn ω|)) := by
            dsimp only [p]
            have hδne := ne_of_gt hδ_pos
            have hsqη := Real.sq_sqrt
              (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k)
            conv_lhs => rw [← hsqη]
            field_simp
          rw [hfact]
          have hprod_le : (Real.sqrt (etaHatSeq ℱ μ α θ ε g t ω k) * deltaCoordSeq ℱ μ g t ω k) *
              (|(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |A_fn ω|) ≤ q := by
            dsimp only [q]
            calc _ ≤ Real.sqrt (G * chiSeq α θ t) *
                  (C₂' * (1 - β t) * |normalizedGradSeq θ ε g t ω k|) :=
                mul_le_mul hηδ (abs_step_ratio_mul_le hR hA.eps_pos ht ω k (hA_bd ω))
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_left hprod_le (by dsimp only [p]; positivity)
        have hp2 : p ^ 2 = Y ω * (g t ω k) ^ 2 := by
          dsimp only [p, Y]
          rw [Set.indicator_of_mem hmem, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k),
            sq_abs, sq_abs, deltaCoordSeq_apply, Real.sq_sqrt hδsq_pos.le]; ring
        have hyoung := young_step_bound (p := p) (q := q) h1β
        rw [hp2] at hyoung
        linarith [q_sq_term_le (ε := ε) (g := g) (θ' := θ') (N := N) hR hA.G_nonneg ht ω k]
      · rw [Set.indicator_of_notMem hmem,
          show Y ω = 0 from Set.indicator_of_notMem hmem _, zero_mul, mul_zero, zero_add]
        exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hA.G_nonneg) (hR.chi_pos ht).le)
          (sq_nonneg _)
    have hpull : μ[fun ω => Y ω * (g t ω k) ^ 2 | ℱ (t - 1)] =ᵐ[μ]
        fun ω => Y ω * μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] ω :=
      condExp_mul_of_stronglyMeasurable_left (f := Y) (g := fun ω => (g t ω k) ^ 2)
        hY_meas hYg2_int (integrable_g_coord_sq hA ht k)
    have hY_int_eq : ∫ ω, Y ω * (g t ω k) ^ 2 ∂μ =
        ∫ ω, En.indicator (fun ω' =>
          etaHatSeq ℱ μ α θ ε g t ω' k * (gradient f (xSeq α β θ ε x₁ g t ω') k) ^ 2) ω ∂μ := by
      rw [← integral_condExp (ℱ.le (t - 1)), integral_congr_ae hpull]
      refine integral_congr_ae ?_
      filter_upwards [deltaSqSeq_ae_eq_condExp (ℱ := ℱ) (μ := μ) (g := g) t k] with ω hω
      rw [← hω]; dsimp only [Y]
      by_cases hmem : ω ∈ En
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by positivity) hmem))
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
    have hηg_int := integrable_etaHat_mul_grad_sq hR hC hA ht k
    have hY_int_le : ∫ ω, Y ω * (g t ω k) ^ 2 ∂μ ≤
        ∫ ω, etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 ∂μ := by
      rw [hY_int_eq]
      refine integral_mono (hηg_int.indicator hEn_meas) hηg_int fun ω => ?_
      by_cases hmem : ω ∈ En
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        exact mul_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k)
          (sq_nonneg _)
    have hint_l : Integrable (En.indicator fun ω' => |F ω'|) μ := hF_int.norm.indicator hEn_meas
    have hint_r : Integrable (fun ω => (1 - β t) / 4 * (Y ω * (g t ω k) ^ 2) +
        C₂' ^ 2 * G * chiSeq α θ t * (normalizedGradSeq θ ε g t ω k) ^ 2) μ :=
      (hYg2_int.const_mul _).add (hng2_int.const_mul _)
    have hle := integral_mono_ae hint_l hint_r hpoint_ae
    rw [integral_add (hYg2_int.const_mul _) (hng2_int.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    dsimp only [RHS]; nlinarith
  have htend : Tendsto (fun n : ℕ => ∫ ω, ({ω' | (1 : ℝ) / ((n : ℝ) + 1) ≤
      deltaSqSeq ℱ μ g t ω' k}).indicator (fun ω' => |F ω'|) ω ∂μ)
      atTop (𝓝 (∫ ω, E.indicator (fun ω' => |F ω'|) ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |F ω|)
      (fun n => (hF_meas.norm.indicator
        (ℱ.le (t - 1) _ (measurableSet_le measurable_const hmδ.measurable))).aestronglyMeasurable)
      hF_int.norm
      (fun n => Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)]
        by_cases hmem : (1 : ℝ) / ((n : ℝ) + 1) ≤ deltaSqSeq ℱ μ g t ω k
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; exact abs_nonneg _)
      (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hpos : 0 < deltaSqSeq ℱ μ g t ω k
    · rw [Set.indicator_of_mem hpos]
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hpos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hge : ω ∈ {ω' | (1 : ℝ) / ((n : ℝ) + 1) ≤ deltaSqSeq ℱ μ g t ω' k} :=
        le_trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)) hN₀.le
      exact (Set.indicator_of_mem hge (fun ω' => |F ω'|)).symm
    · rw [Set.indicator_of_notMem hpos]
      refine tendsto_const_nhds.congr fun n => ?_
      have hnot : ω ∉ {ω' | (1 : ℝ) / ((n : ℝ) + 1) ≤ deltaSqSeq ℱ μ g t ω' k} := by
        change ¬ ((1 : ℝ) / ((n : ℝ) + 1) ≤ deltaSqSeq ℱ μ g t ω k)
        have hlt : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [not_lt.mp hpos]
      exact (Set.indicator_of_notMem hnot (fun ω' => |F ω'|)).symm
  have hE_le : ∫ ω, E.indicator (fun ω' => |F ω'|) ω ∂μ ≤ RHS :=
    le_of_tendsto htend (Filter.Eventually.of_forall hEn_bound)
  have hF_le_E : ∫ ω, F ω ∂μ ≤ ∫ ω, E.indicator (fun ω' => |F ω'|) ω ∂μ := by
    refine integral_mono_ae hF_int (hF_int.norm.indicator hE_meas) ?_
    filter_upwards [hEc_zero] with ω hω
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem]; exact le_abs_self _
    · rw [Set.indicator_of_notMem hmem, hω hmem]
  exact le_trans hF_le_E hE_le

private theorem integral_grad_termIV_le [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g)
    {t : ℕ} (ht : 1 ≤ t) (k : Fin d) {B_fn : Ω → ℝ}
    (hB_meas : StronglyMeasurable[m₀] B_fn)
    (hB_bd : ∀ ω, |B_fn ω| ≤
      constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) / Real.sqrt (1 - θ t)) :
    let C₂' := constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1)
    Integrable (fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k *
      (etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
        ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn ω)) μ ∧
    ∫ ω, gradient f (xSeq α β θ ε x₁ g t ω) k *
      (etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
        ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn ω) ∂μ ≤
      (1 - β t) / 4 *
        ∫ ω, etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 ∂μ +
      C₂' ^ 2 * G * chiSeq α θ t * ∫ ω, (normalizedGradSeq θ ε g t ω k) ^ 2 ∂μ := by
  intro C₂'
  set Gmax := gradCoordBound f L C₀ βMax θ' α θ N x₁ t
  set Emax := α t / Real.sqrt (thetaProd θ t 0 * ε)
  have h1β : 0 < 1 - β t := by linarith [hR.beta_le t ht, hR.betaMax_lt_one]
  have hC₂'_nn : 0 ≤ C₂' := constC2'_nonneg hR
  have hGmax_nn : 0 ≤ Gmax := gradCoordBound_nonneg hR hA.lipschitz_grad.nonneg f x₁ θ' N t
  have hEmax_pos : 0 < Emax :=
    div_pos (hR.alpha_pos t ht)
      (Real.sqrt_pos.mpr (mul_pos (thetaProd_pos_local hR.theta_pos t 0) hA.eps_pos))
  have hgrad_bd : ∀ ω, |gradient f (xSeq α β θ ε x₁ g t ω) k| ≤ Gmax := fun ω =>
    abs_grad_xSeq_coord_le hR hC hA.eps_pos hA.lipschitz_grad x₁ g ht ω k
  set F : Ω → ℝ := fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k *
      (etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
        ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn ω)
  have hmg : StronglyMeasurable[m₀] (fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k) :=
    (stronglyMeasurable_coord
      (hA.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
        (stronglyMeasurable_xSeq hA.g_meas t)) k).mono (ℱ.le (t - 1))
  have hme : StronglyMeasurable[m₀] (fun ω => etaHatSeq ℱ μ α θ ε g t ω k) :=
    (stronglyMeasurable_coord
      (stronglyMeasurable_etaHatSeq ℱ μ (α := α) (θ := θ) (ε := ε) hA.g_meas t) k).mono
      (ℱ.le (t - 1))
  have hmδ : StronglyMeasurable[m₀] (fun ω => deltaCoordSeq ℱ μ g t ω k) :=
    (stronglyMeasurable_coord (stronglyMeasurable_deltaCoordSeq ℱ μ g t) k).mono (ℱ.le (t - 1))
  have hmgk : StronglyMeasurable[m₀] (fun ω => g t ω k) :=
    (stronglyMeasurable_coord (hA.g_meas t ht) k).mono (ℱ.le t)
  have hmv : StronglyMeasurable[m₀] (fun ω => vSeq θ ε g t ω k) :=
    (stronglyMeasurable_coord
      (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hA.g_meas t) k).mono (ℱ.le t)
  have hF_meas : StronglyMeasurable[m₀] F :=
    hmg.mul (((hme.mul hmδ).mul ((stronglyMeasurable_const.mul hmgk).div
      (Real.continuous_sqrt.comp_stronglyMeasurable hmv))).mul hB_meas)
  have hF_int : Integrable F μ := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      (Gmax * Emax * G * (C₂' * (1 - β t))) ?_
    filter_upwards [deltaCoordSeq_ae_le_G hA ht k] with ω hδG
    have hδ0 : 0 ≤ deltaCoordSeq ℱ μ g t ω k := by
      rw [deltaCoordSeq_apply]; exact Real.sqrt_nonneg _
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k),
      abs_of_nonneg hδ0]
    have h1 : |gradient f (xSeq α β θ ε x₁ g t ω) k| *
        (etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k) ≤ Gmax * (Emax * G) :=
      mul_le_mul (hgrad_bd ω)
        (mul_le_mul
          (etaHatSeq_le_const ℱ μ hR.alpha_pos hR.theta_pos hR.theta_lt_one hA.eps_pos ht ω k)
          hδG hδ0 hEmax_pos.le)
        (mul_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k) hδ0)
        hGmax_nn
    have hng := abs_normalizedGradSeq_le_one (g := g) hR.theta_pos hR.theta_lt_one hA.eps_pos ht ω k
    have h2' := mul_le_mul_of_nonneg_left hng (mul_nonneg hC₂'_nn h1β.le)
    rw [mul_one] at h2'
    have h2 : |(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |B_fn ω| ≤ C₂' * (1 - β t) :=
      le_trans (abs_step_ratio_mul_le hR hA.eps_pos ht ω k (hB_bd ω)) h2'
    calc _ = (|gradient f (xSeq α β θ ε x₁ g t ω) k| *
              (etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k)) *
              (|(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |B_fn ω|) := by ring
      _ ≤ (Gmax * (Emax * G)) * (C₂' * (1 - β t)) :=
          mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg hGmax_nn (mul_nonneg hEmax_pos.le hA.G_nonneg))
      _ = Gmax * Emax * G * (C₂' * (1 - β t)) := by ring
  refine ⟨hF_int, ?_⟩
  have hηg_int := integrable_etaHat_mul_grad_sq hR hC hA ht k
  have hng2_int := integrable_normalizedGradSeq_coord_sq hR hA ht k
  have hpoint_ae : ∀ᵐ ω ∂μ, F ω ≤
      (1 - β t) / 4 * (etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2) +
        C₂' ^ 2 * G * chiSeq α θ t * (normalizedGradSeq θ ε g t ω k) ^ 2 := by
    filter_upwards [sqrt_etaHat_mul_deltaCoord_ae_le hR hA ht k] with ω hηδ
    have hδ0 : 0 ≤ deltaCoordSeq ℱ μ g t ω k := by
      rw [deltaCoordSeq_apply]; exact Real.sqrt_nonneg _
    set p := Real.sqrt (etaHatSeq ℱ μ α θ ε g t ω k) * |gradient f (xSeq α β θ ε x₁ g t ω) k|
    set q := Real.sqrt (G * chiSeq α θ t) * C₂' * (1 - β t) * |normalizedGradSeq θ ε g t ω k|
    have hF_le_pq : F ω ≤ p * q := by
      refine le_trans (le_abs_self _) ?_
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k),
        abs_of_nonneg hδ0]
      have hfact : |gradient f (xSeq α β θ ε x₁ g t ω) k| *
          (etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
            |(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |B_fn ω|) =
          p * ((Real.sqrt (etaHatSeq ℱ μ α θ ε g t ω k) * deltaCoordSeq ℱ μ g t ω k) *
            (|(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |B_fn ω|)) := by
        dsimp only [p]
        have hsqη := Real.mul_self_sqrt
          (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k)
        linear_combination (|gradient f (xSeq α β θ ε x₁ g t ω) k| * deltaCoordSeq ℱ μ g t ω k *
          |(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |B_fn ω|) * hsqη.symm
      rw [hfact]
      have hprod_le : (Real.sqrt (etaHatSeq ℱ μ α θ ε g t ω k) * deltaCoordSeq ℱ μ g t ω k) *
          (|(1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)| * |B_fn ω|) ≤ q := by
        dsimp only [q]
        calc _ ≤ Real.sqrt (G * chiSeq α θ t) *
              (C₂' * (1 - β t) * |normalizedGradSeq θ ε g t ω k|) :=
            mul_le_mul hηδ (abs_step_ratio_mul_le hR hA.eps_pos ht ω k (hB_bd ω))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    have hp2 : p ^ 2 =
        etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 := by
      dsimp only [p]
      rw [mul_pow,
        Real.sq_sqrt (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k),
        sq_abs]
    have hyoung := young_step_bound (p := p) (q := q) h1β
    rw [hp2] at hyoung
    linarith [q_sq_term_le (ε := ε) (g := g) (θ' := θ') (N := N) hR hA.G_nonneg ht ω k]
  have hint_r : Integrable (fun ω =>
      (1 - β t) / 4 * (etaHatSeq ℱ μ α θ ε g t ω k * (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2) +
        C₂' ^ 2 * G * chiSeq α θ t * (normalizedGradSeq θ ε g t ω k) ^ 2) μ :=
    (hηg_int.const_mul _).add (hng2_int.const_mul _)
  have hle := integral_mono_ae hF_int hint_r hpoint_ae
  rwa [integral_add (hηg_int.const_mul _) (hng2_int.const_mul _),
    integral_const_mul, integral_const_mul] at hle

private theorem integral_lem1_002_rhs_le [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g)
    {t : ℕ} (ht : 1 ≤ t) (A_fn B_fn : Fin d → Ω → ℝ)
    (hA_meas : ∀ k, StronglyMeasurable[m₀] (A_fn k))
    (hB_meas : ∀ k, StronglyMeasurable[m₀] (B_fn k))
    (hA_bd : ∀ k ω, |A_fn k ω| ≤
      constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) / Real.sqrt (1 - θ t))
    (hB_bd : ∀ k ω, |B_fn k ω| ≤
      constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) / Real.sqrt (1 - θ t)) :
    let C₁ := constC1 θ θ' N
    let γ := gammaVal βMax θ'
    let C₂ := constC2 βMax C₁ γ (θ 1)
    ∫ ω, (∑ k : Fin d, gradient f (xSeq α β θ ε x₁ g t ω) k *
      (-(1 - β t) * etaHatSeq ℱ μ α θ ε g t ω k * g t ω k +
        etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
          ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn k ω +
        etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
          ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn k ω)) ∂μ ≤
      C₂ * G * chiSeq α θ t * ∫ ω, ‖normalizedGradSeq θ ε g t ω‖ ^ 2 ∂μ -
        (1 - βMax) / 2 *
          ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
            (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ := by
  intro C₁ γ C₂
  set Gmax := gradCoordBound f L C₀ βMax θ' α θ N x₁ t
  set Emax := α t / Real.sqrt (thetaProd θ t 0 * ε)
  have hGmax_nn : 0 ≤ Gmax := gradCoordBound_nonneg hR hA.lipschitz_grad.nonneg f x₁ θ' N t
  have hcoord : ∀ k : Fin d,
      Integrable (fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k *
        (-(1 - β t) * etaHatSeq ℱ μ α θ ε g t ω k * g t ω k +
          etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
            ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn k ω +
          etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
            ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn k ω)) μ ∧
      ∫ ω, gradient f (xSeq α β θ ε x₁ g t ω) k *
        (-(1 - β t) * etaHatSeq ℱ μ α θ ε g t ω k * g t ω k +
          etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
            ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn k ω +
          etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
            ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn k ω) ∂μ ≤
        C₂ * G * chiSeq α θ t * ∫ ω, (normalizedGradSeq θ ε g t ω k) ^ 2 ∂μ -
          (1 - β t) / 2 *
            ∫ ω, etaHatSeq ℱ μ α θ ε g t ω k *
              (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 ∂μ := by
    intro k
    obtain ⟨hIII_int, hIII_le⟩ := integral_grad_termIII_le hR hC hA ht k (hA_meas k) (hA_bd k)
    obtain ⟨hIV_int, hIV_le⟩ := integral_grad_termIV_le hR hC hA ht k (hB_meas k) (hB_bd k)
    have hmg : StronglyMeasurable[ℱ (t - 1)] (fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k) :=
      stronglyMeasurable_coord
        (hA.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
          (stronglyMeasurable_xSeq hA.g_meas t)) k
    have hme : StronglyMeasurable[ℱ (t - 1)] (fun ω => etaHatSeq ℱ μ α θ ε g t ω k) :=
      stronglyMeasurable_coord
        (stronglyMeasurable_etaHatSeq ℱ μ (α := α) (θ := θ) (ε := ε) hA.g_meas t) k
    have hmgk : StronglyMeasurable[m₀] (fun ω => g t ω k) :=
      (stronglyMeasurable_coord (hA.g_meas t ht) k).mono (ℱ.le t)
    let Y : Ω → ℝ := fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k * etaHatSeq ℱ μ α θ ε g t ω k
    have hY_meas : StronglyMeasurable[ℱ (t - 1)] Y := hmg.mul hme
    have hY_bd : ∀ ω, |Y ω| ≤ Gmax * Emax := fun ω => by
      dsimp only [Y]; rw [abs_mul]
      have h1 : |gradient f (xSeq α β θ ε x₁ g t ω) k| ≤ Gmax :=
        abs_grad_xSeq_coord_le hR hC hA.eps_pos hA.lipschitz_grad x₁ g ht ω k
      have h2 : |etaHatSeq ℱ μ α θ ε g t ω k| ≤ Emax := by
        rw [abs_of_nonneg (etaHatSeq_nonneg (θ := θ) (ε := ε) (g := g) ℱ μ hR.alpha_pos ht ω k)]
        exact etaHatSeq_le_const ℱ μ hR.alpha_pos hR.theta_pos hR.theta_lt_one hA.eps_pos ht ω k
      exact mul_le_mul h1 h2 (abs_nonneg _) hGmax_nn
    have hT1_int : Integrable (fun ω => -(1 - β t) * (Y ω * g t ω k)) μ := by
      have hYg_int : Integrable (fun ω => Y ω * g t ω k) μ := by
        refine ((integrable_g_coord hA ht k).norm.const_mul (Gmax * Emax)).mono'
          ((hY_meas.mono (ℱ.le (t - 1))).mul hmgk).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hY_bd ω) (abs_nonneg _)
      exact hYg_int.const_mul _
    have hT1_eq : ∫ ω, -(1 - β t) * (Y ω * g t ω k) ∂μ =
        -(1 - β t) * ∫ ω, etaHatSeq ℱ μ α θ ε g t ω k *
          (gradient f (xSeq α β θ ε x₁ g t ω) k) ^ 2 ∂μ := by
      rw [integral_const_mul]; congr 1
      have h := expected_predictable_mul_g_coord hA ht k hY_meas hY_bd
      simpa only [Y, mul_assoc, mul_left_comm, sq] using h
    set T1 : Ω → ℝ := fun ω => -(1 - β t) * (Y ω * g t ω k)
    set T3 : Ω → ℝ := fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k *
      (etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
        ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn k ω)
    set T4 : Ω → ℝ := fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k *
      (etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
        ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn k ω)
    have hfn_eq : (fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k *
        (-(1 - β t) * etaHatSeq ℱ μ α θ ε g t ω k * g t ω k +
          etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
            ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn k ω +
          etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
            ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn k ω)) =
        fun ω => (T1 ω + T3 ω) + T4 ω := by
      funext ω; dsimp only [T1, T3, T4, Y]; ring
    rw [hfn_eq]
    have h13_int : Integrable (fun ω => T1 ω + T3 ω) μ := hT1_int.add hIII_int
    refine ⟨h13_int.add hIV_int, ?_⟩
    rw [integral_add h13_int hIV_int, integral_add hT1_int hIII_int]
    have hC2_eq : C₂ = 2 * (constC2' βMax C₁ γ (θ 1)) ^ 2 := constC2_def _ _ _ _
    dsimp only [T1, T3, T4] at hT1_eq hIII_le hIV_le ⊢
    rw [hT1_eq, hC2_eq]; linarith
  rw [integral_finsetSum Finset.univ fun k _ => (hcoord k).1]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hcoord k).2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_integral_normalizedGradSeq_sq hR hA ht, sum_integral_etaHat_mul_grad_sq hR hC hA ht] at hsum
  have hw_nn := integral_weightedNormSq_nonneg (f := f) (β := β) (θ := θ) (ε := ε) (x₁ := x₁)
    (g := g) ℱ μ hR.alpha_pos ht
  have hβ_le : (1 - βMax) / 2 ≤ (1 - β t) / 2 := by linarith [hR.beta_le t ht]
  nlinarith

/-- Lemma `lem1-004`, Eq. (`2-012`) (`sample.tex:1170-1368`): recursive bound for `M_t`
(`t ≥ 2`). -/
theorem MVal_recurrence_le [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 2 ≤ t) :
    let C₁ := constC1 θ θ' N
    let γ := gammaVal βMax θ'
    let C₂ := constC2 βMax C₁ γ (θ 1)
    MVal μ f L α β θ ε x₁ g t ≤
      (β t * α t / (Real.sqrt (θ t) * α (t - 1))) * MVal μ f L α β θ ε x₁ g (t - 1) +
        L * ∫ ω, ‖deltaSeq α β θ ε g t ω‖ ^ 2 ∂μ +
        C₂ * G * chiSeq α θ t * ∫ ω, ‖normalizedGradSeq θ ε g t ω‖ ^ 2 ∂μ -
        (1 - βMax) / 2 *
          ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω)
            (gradient f (xSeq α β θ ε x₁ g t ω)) ∂μ := by
  intro C₁ γ C₂
  have ht1 : 1 ≤ t := by omega
  have htm1 : 1 ≤ t - 1 := by omega
  set c := β t * α t / (Real.sqrt (θ t) * α (t - 1))
  have hc_nn : 0 ≤ c :=
    div_nonneg (mul_nonneg (hR.beta_nonneg t ht1) (hR.alpha_pos t ht1).le)
      (mul_nonneg (Real.sqrt_nonneg _) (hR.alpha_pos (t - 1) htm1).le)
  have hI_int : Integrable (fun ω =>
      inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g (t - 1) ω)) μ := by
    set D := Real.sqrt d * (C₀ * chiSeq α θ 1 / Real.sqrt (C₁ * (1 - γ)))
    have hD_nn : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (mul_nonneg hR.C₀_pos.le (hR.chi_pos le_rfl).le) (Real.sqrt_nonneg _))
    have hmg := hA.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
      ((stronglyMeasurable_xSeq (α := α) (β := β) (θ := θ) (ε := ε) (x₁ := x₁) hA.g_meas t).mono
        (ℱ.le (t - 1)))
    have hmd := (stronglyMeasurable_deltaSeq (α := α) (β := β) (θ := θ) (ε := ε)
      hA.g_meas (t - 1)).mono (ℱ.le (t - 1))
    refine Integrable.of_bound
      (continuous_inner.comp_stronglyMeasurable (hmg.prodMk hmd)).aestronglyMeasurable
      ((‖gradient f x₁‖ + L * ((t : ℝ) * D)) * D) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, xSeq_def, deltaSeq_def]
        exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul
          (norm_gradient_adamX_le_const hR hC hA.eps_pos hA.lipschitz_grad x₁ (fun s => g s ω) ht1)
          (norm_adamDelta_le_const hR hC hA.eps_pos (fun s => g s ω) (t - 1)) (norm_nonneg _)
          (add_nonneg (norm_nonneg _)
            (mul_nonneg hA.lipschitz_grad.nonneg (mul_nonneg (Nat.cast_nonneg t) hD_nn)))))
  have hI_le : ∫ ω, inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω))
      (deltaSeq α β θ ε g (t - 1) ω) ∂μ ≤ MVal μ f L α β θ ε x₁ g (t - 1) := by
    rw [MVal_def]
    refine integral_mono hI_int
      ((integrable_inner_grad_delta hR hC hA htm1).add
        ((integrable_norm_deltaSeq_sq hR hC hA (t - 1)).const_mul L)) fun ω => ?_
    have hsub : xSeq α β θ ε x₁ g t ω - xSeq α β θ ε x₁ g (t - 1) ω =
        deltaSeq α β θ ε g (t - 1) ω := by
      have h := xSeq_succ_sub_eq_deltaSeq α β θ ε x₁ g htm1 ω
      rwa [Nat.sub_add_cancel ht1] at h
    have hsplit : inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g (t - 1) ω) =
        inner ℝ (gradient f (xSeq α β θ ε x₁ g (t - 1) ω)) (deltaSeq α β θ ε g (t - 1) ω) +
          inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω) -
            gradient f (xSeq α β θ ε x₁ g (t - 1) ω)) (deltaSeq α β θ ε g (t - 1) ω) := by
      rw [← inner_add_left, add_sub_cancel]
    have hlip := hA.lipschitz_grad.norm_gradient_sub_le
      (xSeq α β θ ε x₁ g t ω) (xSeq α β θ ε x₁ g (t - 1) ω)
    rw [hsub] at hlip
    have hcs := real_inner_le_norm
      (gradient f (xSeq α β θ ε x₁ g t ω) - gradient f (xSeq α β θ ε x₁ g (t - 1) ω))
      (deltaSeq α β θ ε g (t - 1) ω)
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (deltaSeq α β θ ε g (t - 1) ω))]
  let A_fn : Fin d → Ω → ℝ := fun k ω =>
    lem1_002_A (β t) (mSeq β g (t - 1) ω k) (g t ω k) (vSeq θ ε g t ω k)
      (vSeq θ ε g (t - 1) ω k) (vHatSeq ℱ μ θ ε g t ω k) (θ t)
  let B_fn : Fin d → Ω → ℝ := fun k ω =>
    lem1_002_B (β t) (mSeq β g (t - 1) ω k) (g t ω k) (deltaCoordSeq ℱ μ g t ω k)
      (vSeq θ ε g t ω k) (vSeq θ ε g (t - 1) ω k) (vHatSeq ℱ μ θ ε g t ω k) (θ t)
  have hA_meas : ∀ k, StronglyMeasurable[m₀] (A_fn k) := fun k => by
    dsimp only [A_fn]; simp_rw [lem1_002_A_def]
    have hmm := (stronglyMeasurable_coord
      (stronglyMeasurable_mSeq (β := β) hA.g_meas (t - 1)) k).mono (ℱ.le (t - 1))
    have hmgk := (stronglyMeasurable_coord (hA.g_meas t ht1) k).mono (ℱ.le t)
    have hmv := (stronglyMeasurable_coord
      (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hA.g_meas t) k).mono (ℱ.le t)
    have hmvp := (stronglyMeasurable_coord
      (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hA.g_meas (t - 1)) k).mono (ℱ.le (t - 1))
    have hmvh := (stronglyMeasurable_coord
      (stronglyMeasurable_vHatSeq ℱ μ (θ := θ) (ε := ε) hA.g_meas t) k).mono (ℱ.le (t - 1))
    exact ((stronglyMeasurable_const.mul hmm).div
        ((Real.continuous_sqrt.comp_stronglyMeasurable hmv).add
          (Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_const.mul hmvp)))).add
      ((stronglyMeasurable_const.mul hmgk).div
        ((Real.continuous_sqrt.comp_stronglyMeasurable hmv).add
          (Real.continuous_sqrt.comp_stronglyMeasurable hmvh)))
  have hB_meas : ∀ k, StronglyMeasurable[m₀] (B_fn k) := fun k => by
    dsimp only [B_fn]; simp_rw [lem1_002_B_def]
    have hmm := (stronglyMeasurable_coord
      (stronglyMeasurable_mSeq (β := β) hA.g_meas (t - 1)) k).mono (ℱ.le (t - 1))
    have hmgk := (stronglyMeasurable_coord (hA.g_meas t ht1) k).mono (ℱ.le t)
    have hmv := (stronglyMeasurable_coord
      (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hA.g_meas t) k).mono (ℱ.le t)
    have hmvp := (stronglyMeasurable_coord
      (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hA.g_meas (t - 1)) k).mono (ℱ.le (t - 1))
    have hmvh := (stronglyMeasurable_coord
      (stronglyMeasurable_vHatSeq ℱ μ (θ := θ) (ε := ε) hA.g_meas t) k).mono (ℱ.le (t - 1))
    have hmδ := (stronglyMeasurable_coord
      (stronglyMeasurable_deltaCoordSeq ℱ μ g t) k).mono (ℱ.le (t - 1))
    exact (((stronglyMeasurable_const.mul hmm).div
        (Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_const.mul hmvp))).mul
      ((stronglyMeasurable_const.mul hmgk).div
        ((Real.continuous_sqrt.comp_stronglyMeasurable hmv).add
          (Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_const.mul hmvp))))).mul
      ((stronglyMeasurable_const.mul hmδ).div
        ((Real.continuous_sqrt.comp_stronglyMeasurable hmvh).add
          (Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_const.mul hmvp))))
      |>.sub ((stronglyMeasurable_const.mul hmδ).div
        ((Real.continuous_sqrt.comp_stronglyMeasurable hmv).add
          (Real.continuous_sqrt.comp_stronglyMeasurable hmvh)))
  have hA_bd : ∀ k ω, |A_fn k ω| ≤ constC2' βMax C₁ γ (θ 1) * (1 - β t) / Real.sqrt (1 - θ t) :=
    fun k ω => by
      have h := abs_lem1_002_A_le hR hC hA.eps_pos (fun s => g s ω) ht1 k
        (deltaCoordSeq ℱ μ g t ω k)
      have hδsq : (deltaCoordSeq ℱ μ g t ω k) ^ 2 = deltaSqSeq ℱ μ g t ω k := by
        rw [deltaCoordSeq_apply, deltaSqSeq_apply]; exact Real.sq_sqrt (le_max_left _ _)
      simpa only [A_fn, vSeq_def, mSeq_def, vHatSeq_apply, hδsq] using h
  have hB_bd : ∀ k ω, |B_fn k ω| ≤ constC2' βMax C₁ γ (θ 1) * (1 - β t) / Real.sqrt (1 - θ t) :=
    fun k ω => by
      have hδ0 : 0 ≤ deltaCoordSeq ℱ μ g t ω k := by
        rw [deltaCoordSeq_apply]; exact Real.sqrt_nonneg _
      have h := abs_lem1_002_B_le hR hC hA.eps_pos (fun s => g s ω) ht1 k hδ0
      have hδsq : (deltaCoordSeq ℱ μ g t ω k) ^ 2 = deltaSqSeq ℱ μ g t ω k := by
        rw [deltaCoordSeq_apply, deltaSqSeq_apply]; exact Real.sq_sqrt (le_max_left _ _)
      simpa only [B_fn, vSeq_def, mSeq_def, vHatSeq_apply, hδsq] using h
  have hII_le := integral_lem1_002_rhs_le hR hC hA ht1 A_fn B_fn hA_meas hB_meas hA_bd hB_bd
  have hII_eq : (fun ω => inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω))
      (deltaSeq α β θ ε g t ω - c • deltaSeq α β θ ε g (t - 1) ω)) =
      fun ω => ∑ k : Fin d, gradient f (xSeq α β θ ε x₁ g t ω) k *
        (-(1 - β t) * etaHatSeq ℱ μ α θ ε g t ω k * g t ω k +
          etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
            ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * A_fn k ω +
          etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
            ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) * B_fn k ω) := by
    funext ω; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hid := lem1_002_stoch_identity ℱ μ (β := β) hR.alpha_pos hR.theta_pos hR.theta_lt_one
      hA.eps_pos g ht ω k
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    dsimp only [c, A_fn, B_fn]; rw [hid]; ring
  rw [MVal_def, integral_add (integrable_inner_grad_delta hR hC hA ht1)
    ((integrable_norm_deltaSeq_sq hR hC hA t).const_mul L), integral_const_mul]
  have hsplit_int : ∫ ω, inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω) ∂μ =
      c * ∫ ω, inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g (t - 1) ω) ∂μ +
      ∫ ω, inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω))
        (deltaSeq α β θ ε g t ω - c • deltaSeq α β θ ε g (t - 1) ω) ∂μ := by
    have hII_int : Integrable (fun ω => inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω))
        (deltaSeq α β θ ε g t ω - c • deltaSeq α β θ ε g (t - 1) ω)) μ := by
      have heq : (fun ω => inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω))
          (deltaSeq α β θ ε g t ω - c • deltaSeq α β θ ε g (t - 1) ω)) =
          fun ω => inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω) -
            c * inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g (t - 1) ω) := by
        funext ω; rw [inner_sub_right, real_inner_smul_right]
      rw [heq]; exact (integrable_inner_grad_delta hR hC hA ht1).sub (hI_int.const_mul c)
    rw [← integral_const_mul, ← integral_add (hI_int.const_mul c) hII_int]
    congr 1; funext ω; rw [inner_sub_right, real_inner_smul_right]; ring
  rw [hsplit_int, hII_eq]
  nlinarith [mul_le_mul_of_nonneg_left hI_le hc_nn]

/-- Sharp step-1 bound of Lemma `lem1-004` (`sample.tex:1370-1389`, Eq. `2-033` + `L E[‖Δ₁‖^2]`),
retaining the negative gradient norm term `-(1 - βMax)/2 E[‖∇f(x₁)‖_{η̂₁}^2]`. -/
theorem MVal_one_le_sharp [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) :
    let C₁ := constC1 θ θ' N
    let γ := gammaVal βMax θ'
    let C₂ := constC2 βMax C₁ γ (θ 1)
    MVal μ f L α β θ ε x₁ g 1 ≤
      L * ∫ ω, ‖deltaSeq α β θ ε g 1 ω‖ ^ 2 ∂μ +
        C₂ * G * chiSeq α θ 1 * ∫ ω, ‖normalizedGradSeq θ ε g 1 ω‖ ^ 2 ∂μ -
        (1 - βMax) / 2 *
          ∫ ω, weightedNormSq (etaHatSeq ℱ μ α θ ε g 1 ω)
            (gradient f (xSeq α β θ ε x₁ g 1 ω)) ∂μ := by
  intro C₁ γ C₂
  let A_fn : Fin d → Ω → ℝ := fun k ω =>
    (1 - β 1) * g 1 ω k / (Real.sqrt (vSeq θ ε g 1 ω k) + Real.sqrt (vHatSeq ℱ μ θ ε g 1 ω k))
  let B_fn : Fin d → Ω → ℝ := fun k ω =>
    -((1 - β 1) * deltaCoordSeq ℱ μ g 1 ω k /
      (Real.sqrt (vSeq θ ε g 1 ω k) + Real.sqrt (vHatSeq ℱ μ θ ε g 1 ω k)))
  have hA_meas : ∀ k, StronglyMeasurable[m₀] (A_fn k) := fun k =>
    (stronglyMeasurable_const.mul
      ((stronglyMeasurable_coord (hA.g_meas 1 le_rfl) k).mono (ℱ.le 1))).div
      ((Real.continuous_sqrt.comp_stronglyMeasurable
        ((stronglyMeasurable_coord (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hA.g_meas 1) k).mono
          (ℱ.le 1))).add (Real.continuous_sqrt.comp_stronglyMeasurable
        ((stronglyMeasurable_coord
          (stronglyMeasurable_vHatSeq ℱ μ (θ := θ) (ε := ε) hA.g_meas 1) k).mono (ℱ.le 0))))
  have hB_meas : ∀ k, StronglyMeasurable[m₀] (B_fn k) := fun k =>
    ((stronglyMeasurable_const.mul
      ((stronglyMeasurable_coord (stronglyMeasurable_deltaCoordSeq ℱ μ g 1) k).mono (ℱ.le 0))).div
      ((Real.continuous_sqrt.comp_stronglyMeasurable
        ((stronglyMeasurable_coord (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hA.g_meas 1) k).mono
          (ℱ.le 1))).add (Real.continuous_sqrt.comp_stronglyMeasurable
        ((stronglyMeasurable_coord
          (stronglyMeasurable_vHatSeq ℱ μ (θ := θ) (ε := ε) hA.g_meas 1) k).mono (ℱ.le 0))))).neg
  have hA_bd : ∀ k ω, |A_fn k ω| ≤ constC2' βMax C₁ γ (θ 1) * (1 - β 1) / Real.sqrt (1 - θ 1) :=
    fun k ω => by
      have h := abs_lem1_002_A_le hR hC hA.eps_pos (fun s => g s ω) le_rfl k
        (deltaCoordSeq ℱ μ g 1 ω k)
      have hδsq : (deltaCoordSeq ℱ μ g 1 ω k) ^ 2 = deltaSqSeq ℱ μ g 1 ω k := by
        rw [deltaCoordSeq_apply, deltaSqSeq_apply]; exact Real.sq_sqrt (le_max_left _ _)
      have hEq : A_fn k ω = lem1_002_A (β 1) (adamM β (fun s => g s ω) 0 k) (g 1 ω k)
          (adamV θ ε (fun s => g s ω) 1 k) (adamV θ ε (fun s => g s ω) 0 k)
          (θ 1 * adamV θ ε (fun s => g s ω) 0 k + (1 - θ 1) * (deltaCoordSeq ℱ μ g 1 ω k) ^ 2)
          (θ 1) := by
        rw [lem1_002_A_def, adamM_zero, mul_zero, zero_div, zero_add]
        dsimp only [A_fn]; simp only [vSeq_def, vHatSeq_apply, Nat.sub_self, hδsq]
      simpa only [hEq] using h
  have hB_bd : ∀ k ω, |B_fn k ω| ≤ constC2' βMax C₁ γ (θ 1) * (1 - β 1) / Real.sqrt (1 - θ 1) :=
    fun k ω => by
      have hδ0 : 0 ≤ deltaCoordSeq ℱ μ g 1 ω k := by
        rw [deltaCoordSeq_apply]; exact Real.sqrt_nonneg _
      have h := abs_lem1_002_B_le hR hC hA.eps_pos (fun s => g s ω) le_rfl k hδ0
      have hδsq : (deltaCoordSeq ℱ μ g 1 ω k) ^ 2 = deltaSqSeq ℱ μ g 1 ω k := by
        rw [deltaCoordSeq_apply, deltaSqSeq_apply]; exact Real.sq_sqrt (le_max_left _ _)
      have hEq : B_fn k ω = lem1_002_B (β 1) (adamM β (fun s => g s ω) 0 k) (g 1 ω k)
          (deltaCoordSeq ℱ μ g 1 ω k) (adamV θ ε (fun s => g s ω) 1 k)
          (adamV θ ε (fun s => g s ω) 0 k)
          (θ 1 * adamV θ ε (fun s => g s ω) 0 k + (1 - θ 1) * (deltaCoordSeq ℱ μ g 1 ω k) ^ 2)
          (θ 1) := by
        rw [lem1_002_B_def, adamM_zero, mul_zero, zero_div, zero_mul, zero_mul, zero_sub]
        dsimp only [B_fn]; simp only [vSeq_def, vHatSeq_apply, Nat.sub_self, hδsq]
      simpa only [hEq] using h
  have hII_le := integral_lem1_002_rhs_le hR hC hA le_rfl A_fn B_fn hA_meas hB_meas hA_bd hB_bd
  have hinner_eq : (fun ω => inner ℝ (gradient f (xSeq α β θ ε x₁ g 1 ω))
      (deltaSeq α β θ ε g 1 ω)) =
      fun ω => ∑ k : Fin d, gradient f (xSeq α β θ ε x₁ g 1 ω) k *
        (-(1 - β 1) * etaHatSeq ℱ μ α θ ε g 1 ω k * g 1 ω k +
          etaHatSeq ℱ μ α θ ε g 1 ω k * g 1 ω k *
            ((1 - θ 1) * g 1 ω k / Real.sqrt (vSeq θ ε g 1 ω k)) * A_fn k ω +
          etaHatSeq ℱ μ α θ ε g 1 ω k * deltaCoordSeq ℱ μ g 1 ω k *
            ((1 - θ 1) * g 1 ω k / Real.sqrt (vSeq θ ε g 1 ω k)) * B_fn k ω) := by
    funext ω; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hid := lem1_002_stoch_identity_one ℱ μ (α := α) (β := β) hR.theta_pos hR.theta_lt_one
      hA.eps_pos g ω k
    simp only [RCLike.inner_apply, conj_trivial]; dsimp only [A_fn, B_fn]
    rw [hid]; ring
  rw [MVal_def, integral_add (integrable_inner_grad_delta hR hC hA le_rfl)
    ((integrable_norm_deltaSeq_sq hR hC hA 1).const_mul L), integral_const_mul, hinner_eq]
  linarith

/-- Lemma `lem1-004`, Eq. (`2-013`) (`sample.tex:1194-1197`): base-case bound for `M_1`. -/
theorem MVal_one_le [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) :
    let C₁ := constC1 θ θ' N
    let γ := gammaVal βMax θ'
    let C₂ := constC2 βMax C₁ γ (θ 1)
    MVal μ f L α β θ ε x₁ g 1 ≤
      L * ∫ ω, ‖deltaSeq α β θ ε g 1 ω‖ ^ 2 ∂μ +
        C₂ * G * chiSeq α θ 1 * ∫ ω, ‖normalizedGradSeq θ ε g 1 ω‖ ^ 2 ∂μ := by
  have hsharp := MVal_one_le_sharp hR hC hA
  have h1β : 0 ≤ (1 - βMax) / 2 := by linarith [hR.betaMax_lt_one]
  have hw_nn := integral_weightedNormSq_nonneg (f := f) (β := β) (θ := θ) (ε := ε) (x₁ := x₁)
    (g := g) ℱ μ hR.alpha_pos le_rfl
  nlinarith

end PotentialRecurrence

end

end

end Papers.arxiv_2101_05471
