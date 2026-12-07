module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2102_10105.FundamentalSolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Asymptotic Decay of the Fractional Fundamental Solution, Gradient, and Solutions

This module formalizes Section 6.1 of Abadias, Alvarez, and Díaz
(`arXiv:2102.10105v2`, `main.tex`, lines 1156–1231) on a
finite-dimensional real inner product space `E`, proved under standard Lean axioms.

## Main Results

* `Papers.«arxiv-2102.10105».exists_gamma_sub_div_gamma_le`: Erdelyi–Tricomi Gamma-ratio decay
  `Γ(n - γ) / Γ(n) ≤ C n^{-γ}` for `0 ≤ γ < 1` and `1 ≤ n`.
* `Papers.«arxiv-2102.10105».exists_integral_scaledWright_mul_rpow_le`: joint `(s, t)`-integrability
  and `(n h)^{-α γ}` decay of the subordination weight against `t^{-γ}`.
* `Papers.«arxiv-2102.10105».exists_eLpNorm_fundamentalSol_le` and
  `Papers.«arxiv-2102.10105».memLp_fundamentalSol`: **Lemma 6.1** `L^p(E)`
  decay and membership for `fundamentalSol h α n`.
* `Papers.«arxiv-2102.10105».fracHeatSol_decay_top`,
  `Papers.«arxiv-2102.10105».exists_eLpNorm_fracHeatSol_decay_gt`,
  `Papers.«arxiv-2102.10105».exists_eLpNorm_fracHeatSol_decay_eq`, and
  `Papers.«arxiv-2102.10105».exists_eLpNorm_fracHeatSol_decay_lt`: **Theorem 6.2**
  (items `(i)`–`(iv)`) `L^p`–`L^q` decay for `fracHeatSol h α f n`.
* `Papers.«arxiv-2102.10105».differentiableAt_fundamentalSol`,
  `Papers.«arxiv-2102.10105».fderiv_fundamentalSol_eq_integral`,
  `Papers.«arxiv-2102.10105».gradient_fundamentalSol_eq_integral`,
  `Papers.«arxiv-2102.10105».exists_eLpNorm_fderiv_fundamentalSol_le`, and
  `Papers.«arxiv-2102.10105».exists_eLpNorm_gradient_fundamentalSol_le`: **Lemma 6.3**
  differentiability, integral formulas, and `L^p(E)` gradient decay
  for `fundamentalSol h α n`.
-/

public section

namespace Papers.arxiv_2102_10105

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped RealInnerProductSpace Convolution ContDiff ENNReal NNReal

section GammaAndWrightBounds

/-- Upper bound `Γ(n - γ) / Γ(n) ≤ C * n ^ (-γ)` for `0 ≤ γ < 1` and `1 ≤ n`. -/
theorem exists_gamma_sub_div_gamma_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      Real.Gamma ((n : ℝ) - γ) / Real.Gamma (n : ℝ) ≤ C * (n : ℝ) ^ (-γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hG1γ : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
  have htend := (tendsto_cesaroNumberReal_div_rpow h1γ).eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨M, hM⟩ := eventually_atTop.mp htend
  set K : ℕ := max M 1
  set C₁ : ℝ := ∑ i ∈ Finset.Icc 1 K,
    (Real.Gamma ((i : ℝ) - γ) / Real.Gamma (i : ℝ)) * (i : ℝ) ^ γ
  refine ⟨max (2 * (2 : ℝ) ^ γ) C₁, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {n} hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  by_cases hnK : n ≤ K
  · have hmem : n ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hn, hnK⟩
    have hnn : ∀ i ∈ Finset.Icc 1 K,
        0 ≤ (Real.Gamma ((i : ℝ) - γ) / Real.Gamma (i : ℝ)) * (i : ℝ) ^ γ := fun i hi => by
      have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hi).1
      have hi_pos : (0 : ℝ) < i := by linarith
      exact mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos hi_pos).le) (Real.rpow_nonneg hi_pos.le γ)
    have hsum_le : (Real.Gamma ((n : ℝ) - γ) / Real.Gamma (n : ℝ)) * (n : ℝ) ^ γ ≤ C₁ :=
      Finset.single_le_sum hnn hmem
    have hrpow_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
    calc Real.Gamma ((n : ℝ) - γ) / Real.Gamma (n : ℝ)
        = (Real.Gamma ((n : ℝ) - γ) / Real.Gamma (n : ℝ) * (n : ℝ) ^ γ) * (n : ℝ) ^ (-γ) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C₁ * (n : ℝ) ^ (-γ) :=
          mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hn_pos.le _)
      _ ≤ max (2 * (2 : ℝ) ^ γ) C₁ * (n : ℝ) ^ (-γ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
  · push Not at hnK
    have hm1 : M ≤ n - 1 := by omega
    have hn2 : 2 ≤ n := by omega
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1)
    have hces := hM (n - 1) hm1
    rw [show (1 - γ) - 1 = -γ by ring] at hces
    have hdiv_pos : 0 < ((n - 1 : ℕ) : ℝ) ^ (-γ) / Real.Gamma (1 - γ) :=
      div_pos (Real.rpow_pos_of_pos hm_pos _) hG1γ
    have hces_le : Real.Gamma (1 - γ) * cesaroNumberReal (1 - γ) (n - 1) ≤
        2 * ((n - 1 : ℕ) : ℝ) ^ (-γ) := by
      have hmul := (div_le_iff₀ hdiv_pos).mp hces
      calc Real.Gamma (1 - γ) * cesaroNumberReal (1 - γ) (n - 1)
          ≤ Real.Gamma (1 - γ) * (2 * (((n - 1 : ℕ) : ℝ) ^ (-γ) / Real.Gamma (1 - γ))) :=
            mul_le_mul_of_nonneg_left hmul hG1γ.le
        _ = 2 * ((n - 1 : ℕ) : ℝ) ^ (-γ) := by field_simp
    have hgam_eq : Real.Gamma ((n : ℝ) - γ) / Real.Gamma (n : ℝ) =
        Real.Gamma (1 - γ) * cesaroNumberReal (1 - γ) (n - 1) := by
      rw [cesaroNumberReal_eq_gamma_div h1γ (n - 1)]
      have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
      have hsub_eq : ((n - 1 : ℕ) : ℝ) + (1 - γ) = (n : ℝ) - γ := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      rw [hn_eq, hsub_eq]
      field_simp [hG1γ.ne']
    have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hrpow_le : ((n - 1 : ℕ) : ℝ) ^ (-γ) ≤ (2 : ℝ) ^ γ * (n : ℝ) ^ (-γ) := by
      calc ((n - 1 : ℕ) : ℝ) ^ (-γ)
          ≤ ((n : ℝ) / 2) ^ (-γ) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hn_pos two_pos) hhalf (neg_nonpos.mpr hγ0)
        _ = (2 : ℝ) ^ γ * (n : ℝ) ^ (-γ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by positivity),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    calc Real.Gamma ((n : ℝ) - γ) / Real.Gamma (n : ℝ)
        = Real.Gamma (1 - γ) * cesaroNumberReal (1 - γ) (n - 1) := hgam_eq
      _ ≤ 2 * ((n - 1 : ℕ) : ℝ) ^ (-γ) := hces_le
      _ ≤ 2 * ((2 : ℝ) ^ γ * (n : ℝ) ^ (-γ)) := mul_le_mul_of_nonneg_left hrpow_le zero_le_two
      _ = (2 * (2 : ℝ) ^ γ) * (n : ℝ) ^ (-γ) := by ring
      _ ≤ max (2 * (2 : ℝ) ^ γ) C₁ * (n : ℝ) ^ (-γ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)

/-- Joint `(s, t)`-integrability and `(n * h)^(-α * γ)` upper bound for the weighted
subordination integral of `Real.scaledWright α (1 - α)` against `t^(-γ)`. -/
theorem exists_integral_scaledWright_mul_rpow_le {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ {n : ℕ}, 1 ≤ n →
      Integrable (fun p : ℝ × ℝ => Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
          Real.scaledWright α (1 - α) p.1 p.2 * p.2 ^ (-γ))
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) ∧
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t * t ^ (-γ) ≤
        C * ((n : ℝ) * h) ^ (-α * γ) := by
  have hαγ0 : 0 ≤ α * γ := mul_nonneg hα0.le hγ0
  have hαγ1 : α * γ < 1 := by nlinarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_gamma_sub_div_gamma_le hαγ0 hαγ1
  set K : ℝ := Real.Gamma (1 - γ) / Real.Gamma (1 - α * γ)
  have hK_pos : 0 < K :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨K * C₀, mul_pos hK_pos hC₀_pos, fun {h} hh {n} hn => ?_⟩
  set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2 * p.2 ^ (-γ)
  let Φ₀ : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
      (if 0 < p.1 then Real.scaledWright α (1 - α) p.1 p.2 else 0) * p.2 ^ (-γ)
  have hΦ₀_meas : Measurable Φ₀ :=
    (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
      (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α))).mul
      (measurable_snd.pow_const (-γ))
  have hae_s : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
      (ae_restrict_mem measurableSet_Ioi)
  have hΦ_meas : AEStronglyMeasurable Φ (μ₀.prod μ₀) := by
    refine hΦ₀_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hae_s] with p hp
    simp [Φ, Φ₀, hp]
  have hinner_eq : ∀ s : ℝ, 0 < s →
      Integrable (fun t : ℝ => Φ (s, t)) μ₀ ∧
      (∫ t : ℝ, Φ (s, t) ∂μ₀) =
        K * (Real.exp (-s / h) * s ^ (n - 1) * s ^ (-(α * γ))) := fun s hs0 => by
    have hsw_int : IntegrableOn (fun t : ℝ => t ^ (-γ) * Real.scaledWright α (1 - α) s t)
        (Set.Ioi (0 : ℝ)) volume :=
      Real.integrableOn_rpow_mul_scaledWright_one_sub hα0 hα1 hs0 (γ := -γ) (by linarith)
    have heq : (fun t : ℝ => Φ (s, t)) = fun t =>
        (Real.exp (-s / h) * s ^ (n - 1)) * (t ^ (-γ) * Real.scaledWright α (1 - α) s t) := by
      ext t; dsimp only [Φ]; ring
    refine ⟨heq ▸ hsw_int.const_mul _, ?_⟩
    rw [heq, integral_const_mul,
      Real.integral_rpow_mul_scaledWright_one_sub hα0 hα1 hs0 (γ := -γ) (by linarith)]
    have h1 : -γ + 1 = 1 - γ := by ring
    have h2 : α * (-γ) + 1 = 1 - α * γ := by ring
    have h3 : α * (-γ) = -(α * γ) := by ring
    rw [h1, h2, h3]
    dsimp only [K]
    ring
  have ha_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hr_pos : 0 < h⁻¹ := inv_pos.mpr hh
  have hq_lt : -(n : ℝ) < -(α * γ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs_int : IntegrableOn (fun s : ℝ => K * (Real.exp (-s / h) * s ^ (n - 1) * s ^ (-(α * γ))))
      (Set.Ioi (0 : ℝ)) volume := by
    have hgm := (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha_pos hr_pos
      (-(α * γ))).mpr hq_lt
    rw [integrable_gammaMeasure_nat_inv_iff hn hh (fun s : ℝ => s ^ (-(α * γ)))] at hgm
    exact IntegrableOn.congr_fun (hgm.const_mul K) (fun s _ => by ring) measurableSet_Ioi
  have hprod_int : Integrable Φ (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hΦ_meas]
    refine ⟨?_, hs_int.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hinner_eq s hs).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have hnn : ∀ᵐ t : ℝ ∂μ₀, ‖Φ (s, t)‖ = Φ (s, t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg hs0.le _)) (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le)
            hs0 ht0.le)) (Real.rpow_nonneg ht0.le _))
      rw [integral_congr_ae hnn, (hinner_eq s hs0).2]
  refine ⟨hprod_int, ?_⟩
  have houter : (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), Φ (s, t)) =
      K * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) * s ^ (-(α * γ)) := by
    have hcongr : (fun s : ℝ => ∫ t in Set.Ioi (0 : ℝ), Φ (s, t)) =ᵐ[μ₀]
        fun s : ℝ => K * (Real.exp (-s / h) * s ^ (n - 1) * s ^ (-(α * γ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hinner_eq s hs).2
    rw [integral_congr_ae hcongr, integral_const_mul]
  have hmom := TauCeti.Probability.integral_rpow_gammaMeasure ha_pos hr_pos hq_lt
  rw [integral_gammaMeasure_nat_inv hn hh, smul_eq_mul] at hmom
  simp_rw [smul_eq_mul] at hmom
  have hsub : (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) * s ^ (-(α * γ)) =
      h ^ (-(α * γ)) * (Real.Gamma ((n : ℝ) - α * γ) / Real.Gamma (n : ℝ)) := by
    rw [hmom, neg_neg, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, sub_eq_add_neg, mul_div_assoc]
  have hgam := hC₀ hn
  rw [houter, show (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      (K * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) * s ^ (-(α * γ))) =
      K * ((h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) * s ^ (-(α * γ))) by ring,
    hsub]
  calc K * (h ^ (-(α * γ)) * (Real.Gamma ((n : ℝ) - α * γ) / Real.Gamma (n : ℝ)))
      ≤ K * (h ^ (-(α * γ)) * (C₀ * (n : ℝ) ^ (-(α * γ)))) := by gcongr
    _ = K * C₀ * ((n : ℝ) ^ (-α * γ) * h ^ (-α * γ)) := by
        rw [show -(α * γ) = -α * γ by ring]; ring
    _ = K * C₀ * ((n : ℝ) * h) ^ (-α * γ) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg n) hh.le]

private lemma prod_restrict_Ioi_eq :
    (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))) =
      volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private lemma ae_pos_prod_Ioi :
    ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioi (0 : ℝ)))), 0 < q.1 ∧ 0 < q.2 :=
  let μ₀ := volume.restrict (Set.Ioi (0 : ℝ))
  ((Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
    (ae_restrict_mem measurableSet_Ioi)).and
    ((Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ₀)).ae
      (ae_restrict_mem measurableSet_Ioi))

end GammaAndWrightBounds

section DecayEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_ne_zero_of_finrank_ne_zero (hN : Module.finrank ℝ E ≠ 0) :
    ∀ᵐ x : E ∂volume, x ≠ 0 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hN)
  rw [ae_iff, show {x : E | ¬ x ≠ 0} = {(0 : E)} by ext x; simp]
  exact measure_singleton (0 : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gamma_fundamentalSol_bounds {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1) ∨ (Module.finrank ℝ E = 2 ∧ p ≠ ⊤) ∨
      (2 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) :
    0 ≤ (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) ∧
      (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) < 1 := by
  set N : ℕ := Module.finrank ℝ E
  have hsub_nn : 0 ≤ 1 - 1 / p.toReal := by
    by_cases hpt : p = ⊤
    · simp [hpt]
    · have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
      have hp_pos : 0 < p.toReal := by linarith
      have hdiv_le : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_real hp_pos.le
      linarith
  refine ⟨mul_nonneg (by positivity) hsub_nn, ?_⟩
  rcases hp_dim with hN1 | ⟨hN2, hpt⟩ | ⟨hN2, hpt, hp_lt⟩
  · have hNr : (N : ℝ) ≤ 1 := by exact_mod_cast hN1
    have hsub_le : 1 - 1 / p.toReal ≤ 1 := by
      have : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
      linarith
    calc (N : ℝ) / 2 * (1 - 1 / p.toReal) ≤ (1 / 2) * 1 :=
          mul_le_mul (by linarith) hsub_le hsub_nn (by norm_num)
      _ < 1 := by norm_num
  · have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
    have hp_pos : 0 < p.toReal := by linarith
    have hdiv_pos : 0 < 1 / p.toReal := div_pos zero_lt_one hp_pos
    rw [show (N : ℝ) = 2 by exact_mod_cast hN2]
    linarith
  · have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
    have hp_pos : 0 < p.toReal := by linarith
    have hN_gt : (2 : ℝ) < N := by exact_mod_cast hN2
    have hNm2 : 0 < (N : ℝ) - 2 := by linarith
    have hN_pos : (0 : ℝ) < N := by linarith
    have hinv : ((N : ℝ) - 2) / (N : ℝ) < 1 / p.toReal := by
      rw [div_lt_div_iff₀ hN_pos hp_pos, one_mul]
      linarith [(lt_div_iff₀ hNm2).mp hp_lt]
    have hsub_lt : 1 - 1 / p.toReal < 2 / (N : ℝ) := by
      have hid : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp
      linarith
    calc (N : ℝ) / 2 * (1 - 1 / p.toReal) < (N : ℝ) / 2 * (2 / (N : ℝ)) :=
          mul_lt_mul_of_pos_left hsub_lt (by positivity)
      _ = 1 := by field_simp

/-- **Lemma 6.1** (`main.tex:1162–1166`): `L^p(E)` decay estimate for the
fractional discrete-in-time fundamental solution `fundamentalSol h α n`. -/
theorem exists_eLpNorm_fundamentalSol_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1) ∨ (Module.finrank ℝ E = 2 ∧ p ≠ ⊤) ∨
      (2 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h < (2 : ℝ) ^ ((1 - α)⁻¹) → ∀ {n : ℕ}, 1 ≤ n →
      eLpNorm (fundamentalSol h α n : E → ℝ) p volume ≤
        ENNReal.ofReal (C * ((n : ℝ) * h) ^
          (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal))) := by
  set N : ℕ := Module.finrank ℝ E
  set γ : ℝ := (N : ℝ) / 2 * (1 - 1 / p.toReal)
  obtain ⟨hγ0, hγ1⟩ := gamma_fundamentalSol_bounds hp1 hp_dim
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_scaledWright_mul_rpow_le hα0 hα1 hγ0 hγ1
  set C : ℝ := max 1 ((4 * Real.pi) ^ (-γ) * C₀)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {h} hh hh2 {n} hn => ?_⟩
  have hexp_eq : -α * (N : ℝ) / 2 * (1 - 1 / p.toReal) = -α * γ := by
    dsimp only [γ]; ring
  rw [hexp_eq]
  by_cases hN0 : N = 0
  · have hdim : Module.finrank ℝ E = 0 := hN0
    have hγ_zero : γ = 0 := by simp [γ, hN0]
    have hfun : (fundamentalSol h α n : E → ℝ) = TauCeti.heatKernel 1 := by
      ext x
      rw [fundamentalSol_of_finrank_eq_zero hh hα0 hα1 hh2 n hdim x]
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
      have hx0 : x = 0 := hsub.elim x 0
      simp [TauCeti.heatKernel_apply, hdim, hx0]
    have hhk := TauCeti.eLpNorm_heatKernel_le (E := E) zero_lt_one hp1
    rw [hdim, Nat.cast_zero, neg_zero, zero_div, zero_mul, Real.rpow_zero, ENNReal.ofReal_one]
      at hhk
    rw [hfun, hγ_zero, mul_zero, Real.rpow_zero, mul_one]
    exact hhk.trans (ENNReal.one_le_ofReal.mpr (le_max_left _ _))
  · obtain ⟨hw_int, hw_le⟩ := hC₀ hh hn
    have hae_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := ae_ne_zero_of_finrank_ne_zero hN0
    set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    set ν : Measure (ℝ × ℝ) := μ₀.prod μ₀
    let k : ℝ × ℝ → ℝ := fun q =>
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        (Real.exp (-q.1 / h) * q.1 ^ (n - 1) * Real.scaledWright α (1 - α) q.1 q.2)
    have hpre_pos : 0 ≤ (h ^ n * Real.Gamma (n : ℝ))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (pow_nonneg hh.le n)
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).le)
    have hk_nn : ∀ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → 0 ≤ k q := fun q hq1 hq2 => by
      dsimp only [k]
      exact mul_nonneg hpre_pos (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq1.le _))
        (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hq1 hq2.le))
    have hae_ν : ∀ᵐ q : ℝ × ℝ ∂ν, 0 < q.1 ∧ 0 < q.2 :=
      ((Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
        (ae_restrict_mem measurableSet_Ioi)).and
        ((Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ₀)).ae
          (ae_restrict_mem measurableSet_Ioi))
    by_cases hpt : p = ⊤
    · subst p
      have hγ_top : γ = (N : ℝ) / 2 := by simp [γ]
      have hpt_bound : ∀ᵐ x : E ∂volume, ‖fundamentalSol h α n x‖ ≤
          (4 * Real.pi) ^ (-γ) * (C₀ * ((n : ℝ) * h) ^ (-α * γ)) := by
        filter_upwards [hae_ne] with x hx
        have hpos := fundamentalSol_pos hh hα0 hα1 hh2 hn hx
        rw [Real.norm_of_nonneg hpos.le,
          fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm hh hα0 hα1 hh2 hn hx]
        have hint_L := integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx
        have hL_eq : (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
              TauCeti.heatKernel t x) =
            ∫ q : ℝ × ℝ, Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
              Real.scaledWright α (1 - α) q.1 q.2 * TauCeti.heatKernel q.2 x ∂ν :=
          (integral_prod _ hint_L).symm
        have hR_eq : (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t * t ^ (-γ)) =
            ∫ q : ℝ × ℝ, Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
              Real.scaledWright α (1 - α) q.1 q.2 * q.2 ^ (-γ) ∂ν :=
          (integral_prod _ hw_int).symm
        have hmono : (∫ q : ℝ × ℝ, Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
              Real.scaledWright α (1 - α) q.1 q.2 * TauCeti.heatKernel q.2 x ∂ν) ≤
            ∫ q : ℝ × ℝ, (4 * Real.pi) ^ (-γ) * (Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
              Real.scaledWright α (1 - α) q.1 q.2 * q.2 ^ (-γ)) ∂ν := by
          refine integral_mono_ae hint_L (hw_int.const_mul _) ?_
          filter_upwards [hae_ν] with q ⟨hq1, hq2⟩
          have hhk := TauCeti.heatKernel_le hq2 x
          have hγ_dim : -(Module.finrank ℝ E : ℝ) / 2 = -γ := by
            dsimp only [N] at hγ_top
            rw [hγ_top, neg_div]
          rw [hγ_dim, show 4 * Real.pi * q.2 = (4 * Real.pi) * q.2 by ring,
            Real.mul_rpow (by positivity) hq2.le] at hhk
          have hnn : 0 ≤ Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
              Real.scaledWright α (1 - α) q.1 q.2 :=
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq1.le _))
              (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hq1 hq2.le)
          exact (mul_le_mul_of_nonneg_left hhk hnn).trans_eq (by ring)
        rw [integral_const_mul] at hmono
        rw [hL_eq]
        calc (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
              ∫ q : ℝ × ℝ, Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
                Real.scaledWright α (1 - α) q.1 q.2 * TauCeti.heatKernel q.2 x ∂ν
            ≤ (h ^ n * Real.Gamma (n : ℝ))⁻¹ * ((4 * Real.pi) ^ (-γ) *
                ∫ q : ℝ × ℝ, Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
                  Real.scaledWright α (1 - α) q.1 q.2 * q.2 ^ (-γ) ∂ν) :=
              mul_le_mul_of_nonneg_left hmono hpre_pos
          _ = (4 * Real.pi) ^ (-γ) * ((h ^ n * Real.Gamma (n : ℝ))⁻¹ *
                ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
                  Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
                    t ^ (-γ)) := by rw [← hR_eq]; ring
          _ ≤ (4 * Real.pi) ^ (-γ) * (C₀ * ((n : ℝ) * h) ^ (-α * γ)) :=
              mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg (by positivity) _)
      rw [eLpNorm_exponent_top (measurable_fundamentalSol hh α n).aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound hpt_bound).trans (ENNReal.ofReal_le_ofReal ?_)
      have hrpow_nn : 0 ≤ ((n : ℝ) * h) ^ (-α * γ) := Real.rpow_nonneg (by positivity) _
      calc (4 * Real.pi) ^ (-γ) * (C₀ * ((n : ℝ) * h) ^ (-α * γ))
          = ((4 * Real.pi) ^ (-γ) * C₀) * ((n : ℝ) * h) ^ (-α * γ) := by ring
        _ ≤ C * ((n : ℝ) * h) ^ (-α * γ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nn
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
      have hr1 : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
      have hr_pos : 0 < p.toReal := by linarith
      let f : E → ℝ × ℝ → ℝ≥0∞ := fun x q => ENNReal.ofReal (k q * TauCeti.heatKernel q.2 x)
      have hf_meas : AEMeasurable (Function.uncurry f) ((volume : Measure E).prod ν) := by
        let k₀ : ℝ × ℝ → ℝ := fun q =>
          (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
            (Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
              (if 0 < q.1 then Real.scaledWright α (1 - α) q.1 q.2 else 0))
        have hk₀_meas : Measurable k₀ :=
          measurable_const.mul (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
            (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α)))
        have hhk_meas : Measurable (fun z : E × ℝ × ℝ => TauCeti.heatKernel z.2.2 z.1) := by
          simp_rw [TauCeti.heatKernel_apply]
          exact ((measurable_const.mul measurable_snd.snd).pow_const _).mul
            (Real.measurable_exp.comp
              (((measurable_fst.norm.pow_const 2).neg).div
                (measurable_const.mul measurable_snd.snd)))
        have hg_meas : Measurable (fun z : E × ℝ × ℝ => ENNReal.ofReal (k₀ z.2 *
            TauCeti.heatKernel z.2.2 z.1)) :=
          ((hk₀_meas.comp measurable_snd).mul hhk_meas).ennreal_ofReal
        refine hg_meas.aemeasurable.congr ?_
        have hae_z : ∀ᵐ z : E × ℝ × ℝ ∂((volume : Measure E).prod ν), 0 < z.2.1 :=
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := ν)).ae
            ((Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
              (ae_restrict_mem measurableSet_Ioi))
        filter_upwards [hae_z] with z hz
        simp only [Function.uncurry, f, k, k₀, hz, ↓reduceIte]
      have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure E)) (ν := ν)
        (f := f) hf_meas hr1
      have hLHS_eq : (fun x : E => ‖fundamentalSol h α n x‖ₑ ^ p.toReal) =ᵐ[volume]
          fun x : E => (∫⁻ q : ℝ × ℝ, f x q ∂ν) ^ p.toReal := by
        filter_upwards [hae_ne] with x hx
        have hpos := fundamentalSol_pos hh hα0 hα1 hh2 hn hx
        have hint_L := integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx
        have hint_k : Integrable (fun q : ℝ × ℝ => k q * TauCeti.heatKernel q.2 x) ν := by
          simpa only [k, mul_assoc] using hint_L.const_mul (h ^ n * Real.Gamma (n : ℝ))⁻¹
        have hnn_k : ∀ᵐ q : ℝ × ℝ ∂ν, 0 ≤ k q * TauCeti.heatKernel q.2 x := by
          filter_upwards [hae_ν] with q ⟨hq1, hq2⟩
          exact mul_nonneg (hk_nn q hq1 hq2) (TauCeti.heatKernel_pos hq2 x).le
        have hfs_eq : fundamentalSol h α n x = ∫ q : ℝ × ℝ, k q * TauCeti.heatKernel q.2 x ∂ν := by
          rw [fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm hh hα0 hα1 hh2 hn hx,
            ← integral_prod _ hint_L, ← integral_const_mul]
          congr 1; ext q; dsimp only [k]; ring
        rw [Real.eNorm_eq_ofReal hpos.le, hfs_eq, ofReal_integral_eq_lintegral_ofReal hint_k hnn_k]
      have hRHS_le : ∀ᵐ q : ℝ × ℝ ∂ν,
          (∫⁻ x : E, f x q ^ p.toReal ∂volume) ^ (1 / p.toReal) ≤
            ENNReal.ofReal ((4 * Real.pi) ^ (-γ) * (k q * q.2 ^ (-γ))) := by
        filter_upwards [hae_ν] with q ⟨hq1, hq2⟩
        have hkq := hk_nn q hq1 hq2
        have hpt_eq : (fun x : E => f x q ^ p.toReal) =
            fun x : E => ‖k q * TauCeti.heatKernel q.2 x‖ₑ ^ p.toReal := by
          ext x
          have hnn : 0 ≤ k q * TauCeti.heatKernel q.2 x :=
            mul_nonneg hkq (TauCeti.heatKernel_pos hq2 x).le
          simp only [f, ← Real.eNorm_eq_ofReal hnn]
        have heLp_eq : (∫⁻ x : E, ‖k q * TauCeti.heatKernel q.2 x‖ₑ ^ p.toReal ∂volume) ^
            (1 / p.toReal) =
            ENNReal.ofReal (k q) * eLpNorm (TauCeti.heatKernel q.2 : E → ℝ) p volume := by
          have hm : AEStronglyMeasurable (fun x : E => k q * TauCeti.heatKernel q.2 x) volume :=
            ((TauCeti.contDiff_heatKernel (k := ⊤) q.2).continuous.const_mul _).aestronglyMeasurable
          rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm,
            ← smul_eq_mul, ← Real.eNorm_eq_ofReal hkq]
          change eLpNorm (k q • (TauCeti.heatKernel q.2 : E → ℝ)) p volume = _
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hkq, smul_eq_mul]
        rw [funext (fun x => congrFun hpt_eq x), heLp_eq]
        calc ENNReal.ofReal (k q) * eLpNorm (TauCeti.heatKernel q.2 : E → ℝ) p volume
            ≤ ENNReal.ofReal (k q) *
                ENNReal.ofReal ((4 * Real.pi * q.2) ^ (-(N : ℝ) / 2 * (1 - 1 / p.toReal))) := by
              gcongr; exact TauCeti.eLpNorm_heatKernel_le hq2 hp1
          _ = ENNReal.ofReal ((4 * Real.pi) ^ (-γ) * (k q * q.2 ^ (-γ))) := by
              rw [← ENNReal.ofReal_mul hkq]
              congr 1
              rw [show -(N : ℝ) / 2 * (1 - 1 / p.toReal) = -γ by dsimp only [γ]; ring,
                show 4 * Real.pi * q.2 = (4 * Real.pi) * q.2 by ring,
                Real.mul_rpow (by positivity) hq2.le]
              ring
      have hint_R : Integrable (fun q : ℝ × ℝ => (4 * Real.pi) ^ (-γ) * (k q * q.2 ^ (-γ))) ν := by
        simpa only [k, mul_assoc] using (hw_int.const_mul (h ^ n * Real.Gamma (n : ℝ))⁻¹).const_mul
          ((4 * Real.pi) ^ (-γ))
      have hnn_R : ∀ᵐ q : ℝ × ℝ ∂ν, 0 ≤ (4 * Real.pi) ^ (-γ) * (k q * q.2 ^ (-γ)) := by
        filter_upwards [hae_ν] with q ⟨hq1, hq2⟩
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg (hk_nn q hq1 hq2) (Real.rpow_nonneg hq2.le _))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (measurable_fundamentalSol hh α n).aestronglyMeasurable, lintegral_congr_ae hLHS_eq]
      calc (∫⁻ x : E, (∫⁻ q : ℝ × ℝ, f x q ∂ν) ^ p.toReal ∂volume) ^ (1 / p.toReal)
          ≤ ∫⁻ q : ℝ × ℝ, (∫⁻ x : E, f x q ^ p.toReal ∂volume) ^ (1 / p.toReal) ∂ν := hmink
        _ ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal ((4 * Real.pi) ^ (-γ) * (k q * q.2 ^ (-γ))) ∂ν :=
            lintegral_mono_ae hRHS_le
        _ = ENNReal.ofReal (∫ q : ℝ × ℝ, (4 * Real.pi) ^ (-γ) * (k q * q.2 ^ (-γ)) ∂ν) :=
            (ofReal_integral_eq_lintegral_ofReal hint_R hnn_R).symm
        _ ≤ ENNReal.ofReal (C * ((n : ℝ) * h) ^ (-α * γ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hprod_eq : (∫ q : ℝ × ℝ, (4 * Real.pi) ^ (-γ) * (k q * q.2 ^ (-γ)) ∂ν) =
                (4 * Real.pi) ^ (-γ) * ((h ^ n * Real.Gamma (n : ℝ))⁻¹ *
                  ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
                    Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
                      t ^ (-γ)) := by
              rw [integral_const_mul, ← integral_prod _ hw_int]
              have hpull : (∫ q : ℝ × ℝ, k q * q.2 ^ (-γ) ∂ν) =
                  (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
                    ∫ q : ℝ × ℝ, Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
                      Real.scaledWright α (1 - α) q.1 q.2 * q.2 ^ (-γ) ∂ν := by
                rw [← integral_const_mul]; congr 1; ext q; dsimp only [k]; ring
              rw [hpull]
            rw [hprod_eq]
            have hrpow_nn : 0 ≤ ((n : ℝ) * h) ^ (-α * γ) := Real.rpow_nonneg (by positivity) _
            calc (4 * Real.pi) ^ (-γ) * ((h ^ n * Real.Gamma (n : ℝ))⁻¹ *
                    ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
                      Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
                        t ^ (-γ))
                ≤ (4 * Real.pi) ^ (-γ) * (C₀ * ((n : ℝ) * h) ^ (-α * γ)) :=
                  mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg (by positivity) _)
              _ = ((4 * Real.pi) ^ (-γ) * C₀) * ((n : ℝ) * h) ^ (-α * γ) := by ring
              _ ≤ C * ((n : ℝ) * h) ^ (-α * γ) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nn

/-- `L^p(E)` membership of `fundamentalSol h α n` under the hypotheses of Lemma 6.1. -/
theorem memLp_fundamentalSol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1) ∨ (Module.finrank ℝ E = 2 ∧ p ≠ ⊤) ∨
      (2 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)))
    {h : ℝ} (hh : 0 < h) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) :
    MemLp (fundamentalSol h α n : E → ℝ) p volume := by
  obtain ⟨_, _, hC⟩ := exists_eLpNorm_fundamentalSol_le (E := E) hα0 hα1 hp1 hp_dim
  exact memLp_iff.mpr ((hC hh hh2 hn).trans_lt ENNReal.ofReal_lt_top)

/-- **Theorem 6.2(i)** (`main.tex:1189–1191`): `L^∞(E)` contraction
`‖u(n h)‖_∞ ≤ ‖f‖_∞` when `q = ∞`. -/
theorem fracHeatSol_decay_top {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {f : E → ℝ} (hf : MemLp f ⊤ volume) (n : ℕ) :
    eLpNorm (fracHeatSol h α f n) ⊤ volume ≤ eLpNorm f ⊤ volume := by
  cases n with
  | zero => simp
  | succ m =>
    rw [fracHeatSol_succ]
    have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
      rw [← ENNReal.ofReal_one, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
    exact (MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (measurable_fundamentalSol hh α (m + 1)).aestronglyMeasurable
      hf.aestronglyMeasurable le_top).trans
      ((by
        gcongr
        exact (eLpNorm_one_fundamentalSol hh hα0 hα1 hh2 (Nat.succ_pos m)).le :
          _ ≤ 1 * 1 * eLpNorm f ⊤ volume).trans_eq (by simp))

private lemma exists_eLpNorm_fracHeatSol_decay_of_r {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {q p : ℝ≥0∞} (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (hr_dim : (Module.finrank ℝ E ≤ 1) ∨
      (Module.finrank ℝ E = 2 ∧ (1 + p⁻¹ - q⁻¹)⁻¹ ≠ ⊤) ∨
      (2 < Module.finrank ℝ E ∧ (1 + p⁻¹ - q⁻¹)⁻¹ ≠ ⊤ ∧
        ((1 + p⁻¹ - q⁻¹)⁻¹).toReal <
          (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h < (2 : ℝ) ^ ((1 - α)⁻¹) → ∀ {n : ℕ}, 1 ≤ n →
      ∀ {f : E → ℝ}, MemLp f q volume →
        eLpNorm (fracHeatSol h α f n) p volume ≤
          ENNReal.ofReal (C * ((n : ℝ) * h) ^
            (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 / q.toReal - 1 / p.toReal))) *
            eLpNorm f q volume := by
  set r : ℝ≥0∞ := (1 + p⁻¹ - q⁻¹)⁻¹
  have hq_inv_le : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq1
  have hp_inv_le : p⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.mpr hqp
  have hsub_le_one : 1 + p⁻¹ - q⁻¹ ≤ 1 :=
    tsub_le_iff_right.mpr (by gcongr)
  have hr1 : 1 ≤ r := by
    rw [← ENNReal.inv_le_inv, inv_inv, inv_one]
    exact hsub_le_one
  have hrq : r⁻¹ + q⁻¹ = 1 + p⁻¹ := by
    rw [inv_inv]
    exact tsub_add_cancel_of_le (le_add_right hq_inv_le)
  have hexp : 1 - 1 / r.toReal = 1 / q.toReal - 1 / p.toReal := by
    by_cases hrt : r = ⊤
    · have hinv0 : 1 + p⁻¹ - q⁻¹ = 0 := by
        simpa [r] using congrArg Inv.inv hrt
      have hle : 1 + p⁻¹ ≤ q⁻¹ := tsub_eq_zero_iff_le.mp hinv0
      have hq_inv1 : q⁻¹ = 1 := le_antisymm hq_inv_le (le_trans le_self_add hle)
      have hq_eq1 : q = 1 := by simpa using congrArg Inv.inv hq_inv1
      have hp_inv0 : p⁻¹ = 0 := by
        rw [hq_inv1] at hle
        have hle' : 1 + p⁻¹ ≤ 1 + 0 := by simpa using hle
        exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hle') bot_le
      have hp_top : p = ⊤ := by simpa using congrArg Inv.inv hp_inv0
      simp [hrt, hq_eq1, hp_top]
    · have hadd_ne : 1 + p⁻¹ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
          ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr (hq1.trans hqp))⟩
      have hsub_toReal : (1 + p⁻¹ - q⁻¹).toReal = 1 + 1 / p.toReal - 1 / q.toReal := by
        rw [ENNReal.toReal_sub_of_le (le_add_right hq_inv_le) hadd_ne,
          ENNReal.toReal_add ENNReal.one_ne_top
            (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr (hq1.trans hqp))),
          ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
      have hr_inv : 1 / r.toReal = (1 + p⁻¹ - q⁻¹).toReal := by
        dsimp only [r]
        rw [one_div, ENNReal.toReal_inv, inv_inv]
      rw [hr_inv, hsub_toReal]
      ring
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_fundamentalSol_le (E := E) hα0 hα1 hr1 hr_dim
  refine ⟨C, hC_pos, fun {h} hh hh2 {n} hn {f} hf => ?_⟩
  rw [fracHeatSol_of_one_le h α f hn]
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
  have hy := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (ContinuousLinearMap.lsmul ℝ ℝ) hr1 hq1 hrq
    (measurable_fundamentalSol hh α n).aestronglyMeasurable hf.aestronglyMeasurable
  calc eLpNorm (fundamentalSol h α n ⋆ f) p volume
      ≤ 1 * eLpNorm (fundamentalSol h α n : E → ℝ) r volume * eLpNorm f q volume :=
        hy.trans (by gcongr)
    _ = eLpNorm (fundamentalSol h α n : E → ℝ) r volume * eLpNorm f q volume := by rw [one_mul]
    _ ≤ ENNReal.ofReal (C * ((n : ℝ) * h) ^
          (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / r.toReal))) * eLpNorm f q volume := by
        gcongr; exact hC hh hh2 hn
    _ = ENNReal.ofReal (C * ((n : ℝ) * h) ^
          (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 / q.toReal - 1 / p.toReal))) *
          eLpNorm f q volume := by rw [hexp]

private lemma inv_r_toReal_eq_of_ne_top {q p : ℝ≥0∞} (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (hpt : p ≠ ⊤) :
    (1 + p⁻¹ - q⁻¹)⁻¹ ≠ ⊤ ∧
      1 / ((1 + p⁻¹ - q⁻¹)⁻¹).toReal = 1 + 1 / p.toReal - 1 / q.toReal := by
  have hp_inv_pos : 0 < p⁻¹ := ENNReal.inv_pos.mpr hpt
  have hq_inv_le : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq1
  have hsub_pos : 0 < 1 + p⁻¹ - q⁻¹ :=
    tsub_pos_of_lt
      (lt_of_le_of_lt hq_inv_le (ENNReal.lt_add_right ENNReal.one_ne_top hp_inv_pos.ne'))
  have hrt : (1 + p⁻¹ - q⁻¹)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hsub_pos.ne'
  have hadd_ne : 1 + p⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr (hq1.trans hqp))⟩
  have hsub_toReal : (1 + p⁻¹ - q⁻¹).toReal = 1 + 1 / p.toReal - 1 / q.toReal := by
    rw [ENNReal.toReal_sub_of_le (le_add_right hq_inv_le) hadd_ne,
      ENNReal.toReal_add ENNReal.one_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr (hq1.trans hqp))),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
  refine ⟨hrt, ?_⟩
  rw [one_div, ← ENNReal.toReal_inv, inv_inv, hsub_toReal]

/-- **Theorem 6.2(ii)** (`main.tex:1195–1197`): `L^q`–`L^p` decay for
`1 ≤ q < ∞`, `N > 2q`, and `q ≤ p < N q / (N - 2 q)`. -/
theorem exists_eLpNorm_fracHeatSol_decay_gt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {q p : ℝ≥0∞} (hq1 : 1 ≤ q) (hqt : q ≠ ⊤)
    (hN : 2 * q.toReal < (Module.finrank ℝ E : ℝ)) (hqp : q ≤ p) (hpt : p ≠ ⊤)
    (hp_lt : p.toReal < (Module.finrank ℝ E : ℝ) * q.toReal /
      ((Module.finrank ℝ E : ℝ) - 2 * q.toReal)) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h < (2 : ℝ) ^ ((1 - α)⁻¹) → ∀ {n : ℕ}, 1 ≤ n →
      ∀ {f : E → ℝ}, MemLp f q volume →
        eLpNorm (fracHeatSol h α f n) p volume ≤
          ENNReal.ofReal (C * ((n : ℝ) * h) ^
            (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 / q.toReal - 1 / p.toReal))) *
            eLpNorm f q volume := by
  set N : ℕ := Module.finrank ℝ E
  have hq_real : 1 ≤ q.toReal := by exact_mod_cast ENNReal.toReal_mono hqt hq1
  have hq_pos : 0 < q.toReal := by linarith
  have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt (hq1.trans hqp)
  have hp_pos : 0 < p.toReal := by linarith
  have hN2 : 2 < N := by
    have : (2 : ℝ) < N := by linarith
    exact_mod_cast this
  obtain ⟨hrt, hinv_r⟩ := inv_r_toReal_eq_of_ne_top hq1 hqp hpt
  have hr1 : 1 ≤ (1 + p⁻¹ - q⁻¹)⁻¹ := by
    rw [← ENNReal.inv_le_inv, inv_inv, inv_one]
    exact tsub_le_iff_right.mpr (by gcongr)
  have hr_pos : 0 < ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by
    have : (1 : ℝ) ≤ ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by exact_mod_cast ENNReal.toReal_mono hrt hr1
    linarith
  have hNm2q : 0 < (N : ℝ) - 2 * q.toReal := by linarith
  have hNm2 : 0 < (N : ℝ) - 2 := by
    have : (2 : ℝ) < N := by exact_mod_cast hN2
    linarith
  have hN_pos : (0 : ℝ) < N := by linarith
  have hinv_p : ((N : ℝ) - 2 * q.toReal) / ((N : ℝ) * q.toReal) < 1 / p.toReal := by
    rw [div_lt_div_iff₀ (mul_pos hN_pos hq_pos) hp_pos, one_mul]
    linarith [(lt_div_iff₀ hNm2q).mp hp_lt]
  have hid1 : ((N : ℝ) - 2 * q.toReal) / ((N : ℝ) * q.toReal) =
      1 / q.toReal - 2 / (N : ℝ) := by field_simp
  have hid2 : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp
  have hinv_lt : ((N : ℝ) - 2) / (N : ℝ) < 1 / ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by
    rw [hinv_r, hid2]
    linarith
  have hr_lt : ((1 + p⁻¹ - q⁻¹)⁻¹).toReal < (N : ℝ) / ((N : ℝ) - 2) := by
    rw [lt_div_iff₀ hNm2]
    have hmul := (div_lt_div_iff₀ hN_pos hr_pos).mp hinv_lt
    linarith
  exact exists_eLpNorm_fracHeatSol_decay_of_r hα0 hα1 hq1 hqp
    (Or.inr (Or.inr ⟨hN2, hrt, hr_lt⟩))

/-- **Theorem 6.2(iii)** (`main.tex:1201`): `L^q`–`L^p` decay for
`1 ≤ q < ∞`, `N = 2q`, and `q ≤ p < ∞`. -/
theorem exists_eLpNorm_fracHeatSol_decay_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {q p : ℝ≥0∞} (hq1 : 1 ≤ q) (hqt : q ≠ ⊤)
    (hN : (Module.finrank ℝ E : ℝ) = 2 * q.toReal) (hqp : q ≤ p) (hpt : p ≠ ⊤) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h < (2 : ℝ) ^ ((1 - α)⁻¹) → ∀ {n : ℕ}, 1 ≤ n →
      ∀ {f : E → ℝ}, MemLp f q volume →
        eLpNorm (fracHeatSol h α f n) p volume ≤
          ENNReal.ofReal (C * ((n : ℝ) * h) ^
            (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 / q.toReal - 1 / p.toReal))) *
            eLpNorm f q volume := by
  set N : ℕ := Module.finrank ℝ E
  have hq_real : 1 ≤ q.toReal := by exact_mod_cast ENNReal.toReal_mono hqt hq1
  have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt (hq1.trans hqp)
  have hp_pos : 0 < p.toReal := by linarith
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨hrt, hinv_r⟩ := inv_r_toReal_eq_of_ne_top hq1 hqp hpt
  rcases eq_or_lt_of_le hN_ge2 with hN2 | hN2
  · exact exists_eLpNorm_fracHeatSol_decay_of_r hα0 hα1 hq1 hqp
      (Or.inr (Or.inl ⟨hN2.symm, hrt⟩))
  · have hr1 : 1 ≤ (1 + p⁻¹ - q⁻¹)⁻¹ := by
      rw [← ENNReal.inv_le_inv, inv_inv, inv_one]
      exact tsub_le_iff_right.mpr (by gcongr)
    have hr_pos : 0 < ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by
      have : (1 : ℝ) ≤ ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by exact_mod_cast ENNReal.toReal_mono hrt hr1
      linarith
    have hN_gt : (2 : ℝ) < N := by exact_mod_cast hN2
    have hNm2 : 0 < (N : ℝ) - 2 := by linarith
    have hN_pos : (0 : ℝ) < N := by linarith
    have hq_pos : 0 < q.toReal := by linarith
    have hq_inv : 1 / q.toReal = 2 / (N : ℝ) := by
      rw [hN]; field_simp
    have hinv_lt : ((N : ℝ) - 2) / (N : ℝ) < 1 / ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by
      have hid : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp
      rw [hinv_r, hq_inv, hid]
      linarith [div_pos zero_lt_one hp_pos]
    have hr_lt : ((1 + p⁻¹ - q⁻¹)⁻¹).toReal < (N : ℝ) / ((N : ℝ) - 2) := by
      rw [lt_div_iff₀ hNm2]
      have hmul := (div_lt_div_iff₀ hN_pos hr_pos).mp hinv_lt
      linarith
    exact exists_eLpNorm_fracHeatSol_decay_of_r hα0 hα1 hq1 hqp
      (Or.inr (Or.inr ⟨hN2, hrt, hr_lt⟩))

/-- **Theorem 6.2(iv)** (`main.tex:1205`): `L^q`–`L^p` decay for
`1 ≤ q < ∞`, `N < 2q`, and `q ≤ p ≤ ∞`. -/
theorem exists_eLpNorm_fracHeatSol_decay_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {q p : ℝ≥0∞} (hq1 : 1 ≤ q) (hqt : q ≠ ⊤)
    (hN : (Module.finrank ℝ E : ℝ) < 2 * q.toReal) (hqp : q ≤ p) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h < (2 : ℝ) ^ ((1 - α)⁻¹) → ∀ {n : ℕ}, 1 ≤ n →
      ∀ {f : E → ℝ}, MemLp f q volume →
        eLpNorm (fracHeatSol h α f n) p volume ≤
          ENNReal.ofReal (C * ((n : ℝ) * h) ^
            (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 / q.toReal - 1 / p.toReal))) *
            eLpNorm f q volume := by
  set N : ℕ := Module.finrank ℝ E
  by_cases hN1 : N ≤ 1
  · exact exists_eLpNorm_fracHeatSol_decay_of_r hα0 hα1 hq1 hqp (Or.inl hN1)
  · have hN2 : 2 ≤ N := by omega
    have hq_real : 1 ≤ q.toReal := by exact_mod_cast ENNReal.toReal_mono hqt hq1
    have hq_gt1 : 1 < q.toReal := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have hq_lt1 : q⁻¹ < 1 := by
      rw [← inv_one, ENNReal.inv_lt_inv]
      simpa [ENNReal.ofReal_toReal hqt] using ENNReal.one_lt_ofReal.mpr hq_gt1
    have hsub_pos : 0 < 1 + p⁻¹ - q⁻¹ :=
      tsub_pos_of_lt (lt_of_lt_of_le hq_lt1 le_self_add)
    have hrt : (1 + p⁻¹ - q⁻¹)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hsub_pos.ne'
    rcases eq_or_lt_of_le hN2 with hN_eq2 | hN_gt2
    · exact exists_eLpNorm_fracHeatSol_decay_of_r hα0 hα1 hq1 hqp
        (Or.inr (Or.inl ⟨hN_eq2.symm, hrt⟩))
    · have hr1 : 1 ≤ (1 + p⁻¹ - q⁻¹)⁻¹ := by
        rw [← ENNReal.inv_le_inv, inv_inv, inv_one]
        exact tsub_le_iff_right.mpr (by gcongr)
      have hr_pos : 0 < ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by
        have : (1 : ℝ) ≤ ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by exact_mod_cast ENNReal.toReal_mono hrt hr1
        linarith
      have hadd_ne : 1 + p⁻¹ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
          ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr (hq1.trans hqp))⟩
      have hq_inv_le : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq1
      have hinv_r : 1 / ((1 + p⁻¹ - q⁻¹)⁻¹).toReal = 1 + 1 / p.toReal - 1 / q.toReal := by
        rw [one_div, ← ENNReal.toReal_inv, inv_inv,
          ENNReal.toReal_sub_of_le (le_add_right hq_inv_le) hadd_ne,
          ENNReal.toReal_add ENNReal.one_ne_top
            (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr (hq1.trans hqp))),
          ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
      have hN_pos : (0 : ℝ) < N := by
        have : (2 : ℝ) < N := by exact_mod_cast hN_gt2
        linarith
      have hNm2 : 0 < (N : ℝ) - 2 := by
        have : (2 : ℝ) < N := by exact_mod_cast hN_gt2
        linarith
      have hq_pos : 0 < q.toReal := by linarith
      have hq_inv_lt : 1 / q.toReal < 2 / (N : ℝ) := by
        rw [div_lt_div_iff₀ hq_pos hN_pos, one_mul]
        linarith
      have hp_inv_nn : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
      have hid : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp
      have hinv_lt : ((N : ℝ) - 2) / (N : ℝ) < 1 / ((1 + p⁻¹ - q⁻¹)⁻¹).toReal := by
        rw [hinv_r, hid]; linarith
      have hr_lt : ((1 + p⁻¹ - q⁻¹)⁻¹).toReal < (N : ℝ) / ((N : ℝ) - 2) := by
        rw [lt_div_iff₀ hNm2]
        have hmul := (div_lt_div_iff₀ hN_pos hr_pos).mp hinv_lt
        linarith
      exact exists_eLpNorm_fracHeatSol_decay_of_r hα0 hα1 hq1 hqp
        (Or.inr (Or.inr ⟨hN_gt2, hrt, hr_lt⟩))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_heatKernel_eq {t : ℝ} (ht : t ≠ 0) (x : E) :
    fderiv ℝ (TauCeti.heatKernel t : E → ℝ) x =
      (-(2 * t)⁻¹ * TauCeti.heatKernel t x) • innerSL ℝ x := by
  have h1 : HasFDerivAt (fun y : E => -‖y‖ ^ 2 / (4 * t))
      ((-(4 * t)⁻¹ * 2) • innerSL ℝ x) x := by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.const_mul
      (4 * t)⁻¹).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · exact Filter.Eventually.of_forall fun y => by simp only [Pi.neg_apply]; ring
    · ext v
      simp [smul_eq_mul]
      ring
  have h2 : HasFDerivAt (TauCeti.heatKernel t : E → ℝ)
      (((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (4 * t)) * (-(4 * t)⁻¹ * 2)) • innerSL ℝ x) x := by
    have hd := (h1.exp).const_mul ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    simp_rw [← TauCeti.heatKernel_apply] at hd
    refine hd.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  rw [h2.fderiv, ← TauCeti.heatKernel_apply]
  congr 1
  field_simp
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_and_integrable_fderiv_fundamentalSol {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n)
    {x₀ : E} (hx₀ : x₀ ≠ 0) :
    HasFDerivAt (fundamentalSol h α n : E → ℝ)
        ((h ^ n * Real.Gamma (n : ℝ))⁻¹ •
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
            (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) •
              fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) x₀) x₀ ∧
      IntegrableOn (fun p : ℝ × ℝ =>
        (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) •
          fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) x₀) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  set N : ℕ := Module.finrank ℝ E
  set r : ℝ := ‖x₀‖ / 2
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hx₀)
  set U : Set E := Metric.ball x₀ r
  have hU_nhds : U ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hr_pos
  have hU_ne : ∀ z ∈ U, z ≠ 0 := fun z hz => by
    have hdist : ‖z - x₀‖ < r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    have htri := norm_sub_norm_le x₀ z
    rw [norm_sub_rev] at htri
    have hz_ge : r < ‖z‖ := by dsimp only [r] at hdist ⊢; linarith
    exact norm_pos_iff.mp (hr_pos.trans hz_ge)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E)
    1 (α := (N : ℝ) + 1) (by positivity)
  set M : ℝ := C₁ * (16 * Real.pi) ^ (-(N : ℝ) / 2) / r ^ (N + 1)
  have hM_bound : ∀ t : ℝ, 0 < t → ∀ z ∈ U,
      ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z‖ ≤ M := fun t ht z hz => by
    have hdist : ‖z - x₀‖ < r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    have htri := norm_sub_norm_le x₀ z
    rw [norm_sub_rev] at htri
    have hz_ge : r ≤ ‖z‖ := by dsimp only [r] at hdist ⊢; linarith
    have h1 := hC₁ t ht z
    rw [norm_iteratedFDeriv_one (𝕜 := ℝ),
      show ((N : ℝ) + 1 - ((1 : ℕ) : ℝ)) / 2 = (N : ℝ) / 2 by push_cast; ring,
      show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at h1
    have h2 : t ^ ((N : ℝ) / 2) * TauCeti.heatKernel (4 * t) z ≤
        (16 * Real.pi) ^ (-(N : ℝ) / 2) := by
      refine (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (by positivity) z)
        (by positivity)).trans_eq ?_
      rw [show 4 * Real.pi * (4 * t) = (16 * Real.pi) * t by ring,
        Real.mul_rpow (by positivity) ht.le,
        show t ^ ((N : ℝ) / 2) * ((16 * Real.pi) ^ (-(N : ℝ) / 2) * t ^ (-(N : ℝ) / 2)) =
          (16 * Real.pi) ^ (-(N : ℝ) / 2) * (t ^ ((N : ℝ) / 2) * t ^ (-(N : ℝ) / 2)) by ring,
        ← Real.rpow_add ht, show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
    have hpow_le : r ^ (N + 1) ≤ ‖z‖ ^ (N + 1) := pow_le_pow_left₀ hr_pos.le hz_ge _
    rw [le_div_iff₀ (pow_pos hr_pos (N + 1))]
    calc ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z‖ * r ^ (N + 1)
        ≤ ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z‖ * ‖z‖ ^ (N + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
      _ ≤ C₁ * (t ^ ((N : ℝ) / 2) * TauCeti.heatKernel (4 * t) z) := by linarith
      _ ≤ C₁ * (16 * Real.pi) ^ (-(N : ℝ) / 2) := mul_le_mul_of_nonneg_left h2 hC₁_pos.le
  set ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
  have hν_eq : ν = volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := prod_restrict_Ioi_eq
  have hae_ν : ∀ᵐ p : ℝ × ℝ ∂ν, 0 < p.1 ∧ 0 < p.2 := ae_pos_prod_Ioi
  obtain ⟨_, _, hW⟩ := exists_integral_scaledWright_mul_rpow_le hα0 hα1 le_rfl zero_lt_one
  obtain ⟨hw_int, _⟩ := hW hh hn
  have hw_int' : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) ν := by
    simpa using hw_int
  let w : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2
  let F : E → ℝ × ℝ → ℝ := fun z p => w p * TauCeti.heatKernel p.2 z
  let F' : E → ℝ × ℝ → E →L[ℝ] ℝ := fun z p =>
    w p • fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) z
  have hF_meas : ∀ z : E, AEStronglyMeasurable (F z) ν := fun z => by
    let Φ₀ : ℝ × ℝ → ℝ := fun p =>
      Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
        (if 0 < p.1 then Real.scaledWright α (1 - α) p.1 p.2 else 0) * TauCeti.heatKernel p.2 z
    have hΦ₀_meas : Measurable Φ₀ :=
      (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
        (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α))).mul
        ((measurable_heatKernel_fst z).comp measurable_snd)
    refine hΦ₀_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hae_ν] with p ⟨hp1, _⟩
    simp [F, w, Φ₀, hp1]
  have hF'_meas : AEStronglyMeasurable (F' x₀) ν := by
    let ψ₀ : ℝ × ℝ → ℝ := fun p =>
      Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
        (if 0 < p.1 then Real.scaledWright α (1 - α) p.1 p.2 else 0) *
        (-(2 * p.2)⁻¹ * TauCeti.heatKernel p.2 x₀)
    have hψ₀_meas : Measurable ψ₀ :=
      (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
        (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α))).mul
        (((measurable_snd.const_mul 2).inv.neg).mul
          ((measurable_heatKernel_fst x₀).comp measurable_snd))
    have hcont : Continuous fun c : ℝ => c • innerSL ℝ x₀ :=
      continuous_id.smul continuous_const
    refine (hcont.comp_aestronglyMeasurable hψ₀_meas.aestronglyMeasurable).congr ?_
    filter_upwards [hae_ν] with p ⟨hp1, hp2⟩
    simp only [F', w, ψ₀, hp1, ↓reduceIte, fderiv_heatKernel_eq hp2.ne' x₀, smul_smul]
  have h_bound : ∀ᵐ p ∂ν, ∀ z ∈ U, ‖F' z p‖ ≤ M * w p := by
    filter_upwards [hae_ν] with p ⟨hp1, hp2⟩ z hz
    have hw_nn : 0 ≤ w p := mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hp1.le _))
      (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hp1 hp2.le)
    rw [show F' z p = w p • fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) z from rfl, norm_smul,
      Real.norm_of_nonneg hw_nn]
    exact (mul_le_mul_of_nonneg_left (hM_bound p.2 hp2 z hz) hw_nn).trans_eq (mul_comm _ _)
  have h_diff : ∀ᵐ p ∂ν, ∀ z ∈ U, HasFDerivAt (F · p) (F' z p) z :=
    Filter.Eventually.of_forall fun p z _ => by
      have hd := ((TauCeti.contDiff_heatKernel (k := (1 : ℕ)) p.2).differentiable one_ne_zero z
        ).hasFDerivAt.const_mul (w p)
      exact hd.congr_fderiv (by ext v; simp [F', smul_eq_mul])
  have hF_int : Integrable (F x₀) ν := integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx₀
  have hderiv_int := hasFDerivAt_integral_of_dominated_of_fderiv_le hU_nhds
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hw_int'.const_mul M) h_diff
  have hF'_int : Integrable (F' x₀) ν := by
    refine (hw_int'.const_mul M).mono' hF'_meas ?_
    filter_upwards [h_bound] with p hp
    exact hp x₀ (Metric.mem_ball_self hr_pos)
  have hev : (fundamentalSol h α n : E → ℝ) =ᶠ[𝓝 x₀]
      fun z => (h ^ n * Real.Gamma (n : ℝ))⁻¹ * ∫ p : ℝ × ℝ, F z p ∂ν := by
    refine Filter.eventually_of_mem hU_nhds fun z hz => ?_
    have hz_ne := hU_ne z hz
    rw [fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm hh hα0 hα1 hh2 hn hz_ne,
      ← integral_prod _ (integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hz_ne)]
  have hhasF : HasFDerivAt (fundamentalSol h α n : E → ℝ)
      ((h ^ n * Real.Gamma (n : ℝ))⁻¹ • ∫ p : ℝ × ℝ, F' x₀ p ∂ν) x₀ :=
    (hderiv_int.const_mul (h ^ n * Real.Gamma (n : ℝ))⁻¹).congr_of_eventuallyEq hev
  rw [IntegrableOn, ← hν_eq]
  exact ⟨hhasF, hF'_int⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Lemma 6.3** (`main.tex:1220–1224`), differentiability away from
the origin (`x ≠ 0`). -/
theorem differentiableAt_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fundamentalSol h α n : E → ℝ) x :=
  (hasFDerivAt_and_integrable_fderiv_fundamentalSol hh hα0 hα1 hh2 hn hx).1.differentiableAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Lemma 6.3**, integral representation of the Fréchet
derivative `fderiv ℝ (fundamentalSol h α n) x` for `x ≠ 0`. -/
theorem fderiv_fundamentalSol_eq_integral {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fundamentalSol h α n : E → ℝ) x =
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ •
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) •
            fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) x :=
  (hasFDerivAt_and_integrable_fderiv_fundamentalSol hh hα0 hα1 hh2 hn hx).1.fderiv

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Lemma 6.3**, integral representation of the gradient
`gradient (fundamentalSol h α n) x` for `x ≠ 0`. -/
theorem gradient_fundamentalSol_eq_integral {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) {x : E} (hx : x ≠ 0) :
    gradient (fundamentalSol h α n : E → ℝ) x =
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ •
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) •
            gradient (TauCeti.heatKernel p.2 : E → ℝ) x := by
  obtain ⟨hfd, hint⟩ := hasFDerivAt_and_integrable_fderiv_fundamentalSol hh hα0 hα1 hh2 hn hx
  have hgrad : ∀ {g : E → ℝ}, gradient g x = (toDual ℝ E).symm (fderiv ℝ g x) := fun {g} => by
    rw [← toDual_gradient (𝕜 := ℝ) (F := E), (toDual ℝ E).symm_apply_apply]
  rw [hgrad, hfd.fderiv, map_smul]
  congr 1
  have hcomm : (toDual ℝ E).symm (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) •
        fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) x) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        (toDual ℝ E).symm ((Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
          Real.scaledWright α (1 - α) p.1 p.2) •
            fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) x) :=
    ((toDual ℝ E).symm.toContinuousLinearMap.integral_comp_comm hint).symm
  rw [hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [map_smul, ← hgrad]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gamma_fderiv_fundamentalSol_bounds {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) :
    0 ≤ (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) + 1 / 2 ∧
      (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) + 1 / 2 < 1 := by
  set N : ℕ := Module.finrank ℝ E
  have hpt : p ≠ ⊤ := by rcases hp_dim with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
  have hp_pos : 0 < p.toReal := by linarith
  have hdiv_le : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_real hp_pos.le
  have hsub_nn : 0 ≤ 1 - 1 / p.toReal := by linarith
  refine ⟨by positivity, ?_⟩
  rcases hp_dim with ⟨hN1, _⟩ | ⟨hN1, _, hp_lt⟩
  · have hNr : (N : ℝ) ≤ 1 := by exact_mod_cast hN1
    have hdiv_pos : 0 < 1 / p.toReal := div_pos zero_lt_one hp_pos
    have hsub_lt : 1 - 1 / p.toReal < 1 := by linarith
    have hprod : (N : ℝ) / 2 * (1 - 1 / p.toReal) < 1 / 2 := by
      calc (N : ℝ) / 2 * (1 - 1 / p.toReal) ≤ (1 / 2) * (1 - 1 / p.toReal) :=
            mul_le_mul_of_nonneg_right (by linarith) hsub_nn
        _ < (1 / 2) * 1 := by linarith
        _ = 1 / 2 := mul_one _
    linarith
  · have hN_gt : (1 : ℝ) < N := by exact_mod_cast hN1
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    have hN_pos : (0 : ℝ) < N := by linarith
    have hinv : ((N : ℝ) - 1) / (N : ℝ) < 1 / p.toReal := by
      rw [div_lt_div_iff₀ hN_pos hp_pos, one_mul]
      linarith [(lt_div_iff₀ hNm1).mp hp_lt]
    have hid : ((N : ℝ) - 1) / (N : ℝ) = 1 - 1 / (N : ℝ) := by field_simp
    have hsub_lt : 1 - 1 / p.toReal < 1 / (N : ℝ) := by linarith
    have hprod : (N : ℝ) / 2 * (1 - 1 / p.toReal) < 1 / 2 := by
      calc (N : ℝ) / 2 * (1 - 1 / p.toReal) < (N : ℝ) / 2 * (1 / (N : ℝ)) :=
            mul_lt_mul_of_pos_left hsub_lt (by positivity)
        _ = 1 / 2 := by field_simp
    linarith

private lemma aestronglyMeasurable_fderiv_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n)
    (hN0 : Module.finrank ℝ E ≠ 0) :
    AEStronglyMeasurable (fun x : E => fderiv ℝ (fundamentalSol h α n : E → ℝ) x) volume := by
  set ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
  have hν_eq : ν = volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := prod_restrict_Ioi_eq
  have hae_ν : ∀ᵐ p : ℝ × ℝ ∂ν, 0 < p.1 ∧ 0 < p.2 := ae_pos_prod_Ioi
  let c : ℝ × ℝ → E → ℝ := fun p x =>
    (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      (Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
        (if 0 < p.1 then Real.scaledWright α (1 - α) p.1 p.2 else 0)) *
      (-(2 * p.2)⁻¹ * TauCeti.heatKernel p.2 x)
  have hc_meas : Measurable (Function.uncurry c) := by
    have hk₀ : Measurable (fun p : (ℝ × ℝ) × E => (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        (Real.exp (-p.1.1 / h) * p.1.1 ^ (n - 1) *
          (if 0 < p.1.1 then Real.scaledWright α (1 - α) p.1.1 p.1.2 else 0))) :=
      measurable_const.mul (((Real.measurable_exp.comp (measurable_fst.fst.neg.div_const h)).mul
        (measurable_fst.fst.pow_const (n - 1))).mul
        ((measurable_ite_scaledWright hα1 (1 - α)).comp measurable_fst))
    have hhk : Measurable (fun p : (ℝ × ℝ) × E =>
        -(2 * p.1.2)⁻¹ * TauCeti.heatKernel p.1.2 p.2) := by
      simp_rw [TauCeti.heatKernel_apply]
      exact ((measurable_fst.snd.const_mul 2).inv.neg).mul
        (((measurable_const.mul measurable_fst.snd).pow_const _).mul
          (Real.measurable_exp.comp
            (((measurable_snd.norm.pow_const 2).neg).div
              (measurable_const.mul measurable_fst.snd))))
    exact hk₀.mul hhk
  have hint_meas : AEStronglyMeasurable (fun x : E => ∫ p : ℝ × ℝ, c p x ∂ν) volume :=
    hc_meas.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hfull : AEStronglyMeasurable
      (fun x : E => (∫ p : ℝ × ℝ, c p x ∂ν) • innerSL ℝ x) volume :=
    hint_meas.smul (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.aestronglyMeasurable
  refine hfull.congr ?_
  filter_upwards [ae_ne_zero_of_finrank_ne_zero hN0] with x hx
  rw [fderiv_fundamentalSol_eq_integral hh hα0 hα1 hh2 hn hx, ← hν_eq]
  have hint := (hasFDerivAt_and_integrable_fderiv_fundamentalSol hh hα0 hα1 hh2 hn hx).2
  rw [IntegrableOn, ← hν_eq] at hint
  have heq : (fun p : ℝ × ℝ =>
      (Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) •
        fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) x) =ᵐ[ν]
      fun p : ℝ × ℝ => ((h ^ n * Real.Gamma (n : ℝ)) * c p x) • innerSL ℝ x := by
    filter_upwards [hae_ν] with p ⟨hp1, hp2⟩
    rw [fderiv_heatKernel_eq hp2.ne' x, smul_smul]
    congr 1
    have hpre : (h ^ n * Real.Gamma (n : ℝ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n hh.ne')
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).ne'
    dsimp only [c]
    simp only [hp1, ↓reduceIte]
    field_simp [hpre]
  have hhint_c : Integrable (fun p : ℝ × ℝ => c p x) ν := by
    have hnorm : Integrable (fun p : ℝ × ℝ => ((h ^ n * Real.Gamma (n : ℝ))⁻¹) *
        ‖(Real.exp (-p.1 / h) * p.1 ^ (n - 1) * Real.scaledWright α (1 - α) p.1 p.2) •
          fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) x‖ / ‖x‖) ν :=
      ((hint.norm.const_mul _).div_const ‖x‖)
    have hmeas_c : AEStronglyMeasurable (fun p : ℝ × ℝ => c p x) ν :=
      (hc_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    refine hnorm.mono' hmeas_c ?_
    filter_upwards [hae_ν] with p ⟨hp1, hp2⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hinner_norm : ‖innerSL ℝ x‖ = ‖x‖ := innerSL_apply_norm ℝ x
    rw [fderiv_heatKernel_eq hp2.ne' x, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hinner_norm, abs_mul, Real.norm_eq_abs]
    simp only [hp1, ↓reduceIte]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos (pow_pos hh n)
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)))))]
    have : ‖x‖ ≠ 0 := hx_pos.ne'
    field_simp [this]
    exact le_of_eq (by ring)
  rw [integral_congr_ae heq, integral_smul_const, integral_const_mul, smul_smul]
  have hpre : (h ^ n * Real.Gamma (n : ℝ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n hh.ne')
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).ne'
  field_simp [hpre]

/-- **Lemma 6.3** (`main.tex:1220–1224`): `L^p(E)` decay estimate for
`fderiv ℝ (fundamentalSol h α n)`. -/
theorem exists_eLpNorm_fderiv_fundamentalSol_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h < (2 : ℝ) ^ ((1 - α)⁻¹) → ∀ {n : ℕ}, 1 ≤ n →
      eLpNorm (fun x : E => fderiv ℝ (fundamentalSol h α n : E → ℝ) x) p volume ≤
        ENNReal.ofReal (C * ((n : ℝ) * h) ^
          (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) - α / 2)) := by
  set N : ℕ := Module.finrank ℝ E
  set γ : ℝ := (N : ℝ) / 2 * (1 - 1 / p.toReal) + 1 / 2
  obtain ⟨hγ0, hγ1⟩ := gamma_fderiv_fundamentalSol_bounds hp1 hp_dim
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_scaledWright_mul_rpow_le hα0 hα1 hγ0 hγ1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_fderiv_heatKernel_le (E := E) hp1
  refine ⟨C₁ * C₀, mul_pos hC₁_pos hC₀_pos, fun {h} hh hh2 {n} hn => ?_⟩
  have hexp_eq : -α * (N : ℝ) / 2 * (1 - 1 / p.toReal) - α / 2 = -α * γ := by
    dsimp only [γ]; ring
  rw [hexp_eq]
  by_cases hN0 : N = 0
  · have hfd : (fun x : E => fderiv ℝ (fundamentalSol h α n : E → ℝ) x) = 0 := by
      ext x v
      have hconst : (fundamentalSol h α n : E → ℝ) = fun _ => 1 :=
        funext (fundamentalSol_of_finrank_eq_zero hh hα0 hα1 hh2 n hN0)
      simp [hconst]
    rw [hfd, eLpNorm_zero]
    exact bot_le
  · have hpt : p ≠ ⊤ := by rcases hp_dim with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hr1 : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
    obtain ⟨hw_int, hw_le⟩ := hC₀ hh hn
    set ν : Measure (ℝ × ℝ) :=
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
    have hν_eq : ν = volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := prod_restrict_Ioi_eq
    have hae_ν : ∀ᵐ q : ℝ × ℝ ∂ν, 0 < q.1 ∧ 0 < q.2 := ae_pos_prod_Ioi
    let k : ℝ × ℝ → ℝ := fun q =>
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        (Real.exp (-q.1 / h) * q.1 ^ (n - 1) * Real.scaledWright α (1 - α) q.1 q.2)
    have hpre_pos : 0 ≤ (h ^ n * Real.Gamma (n : ℝ))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (pow_ne_zero n hh.ne' |> fun _ => pow_nonneg hh.le n)
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).le)
    have hk_nn : ∀ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → 0 ≤ k q := fun q hq1 hq2 => by
      dsimp only [k]
      exact mul_nonneg hpre_pos (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq1.le _))
        (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hq1 hq2.le))
    let g : E → ℝ × ℝ → ℝ≥0∞ := fun x q =>
      ENNReal.ofReal (|k q| * ‖fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) x‖)
    have hg_meas : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod ν) := by
      let k₀ : ℝ × ℝ → ℝ := fun q =>
        (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
          (Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
            (if 0 < q.1 then Real.scaledWright α (1 - α) q.1 q.2 else 0))
      have hk₀_meas : Measurable k₀ :=
        measurable_const.mul (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
          (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α)))
      have hhk_meas : Measurable (fun z : E × ℝ × ℝ => TauCeti.heatKernel z.2.2 z.1) := by
        simp_rw [TauCeti.heatKernel_apply]
        exact ((measurable_const.mul measurable_snd.snd).pow_const _).mul
          (Real.measurable_exp.comp
            (((measurable_fst.norm.pow_const 2).neg).div
              (measurable_const.mul measurable_snd.snd)))
      have hfd_meas : Measurable (fun z : E × ℝ × ℝ =>
          ‖(-(2 * z.2.2)⁻¹ * TauCeti.heatKernel z.2.2 z.1) • innerSL ℝ z.1‖) :=
        ((((measurable_snd.snd.const_mul 2).inv.neg).mul hhk_meas).smul
          ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.measurable.comp measurable_fst)).norm
      have hm : Measurable (fun z : E × ℝ × ℝ => ENNReal.ofReal (|k₀ z.2| *
          ‖(-(2 * z.2.2)⁻¹ * TauCeti.heatKernel z.2.2 z.1) • innerSL ℝ z.1‖)) :=
        ((continuous_abs.measurable.comp (hk₀_meas.comp measurable_snd)).mul
          hfd_meas).ennreal_ofReal
      refine hm.aemeasurable.congr ?_
      have hae_z : ∀ᵐ z : E × ℝ × ℝ ∂((volume : Measure E).prod ν), 0 < z.2.1 ∧ 0 < z.2.2 :=
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := ν)).ae hae_ν
      filter_upwards [hae_z] with z ⟨hz1, hz2⟩
      simp only [Function.uncurry, g, k, k₀, hz1, ↓reduceIte, fderiv_heatKernel_eq hz2.ne']
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure E)) (ν := ν)
      (f := g) hg_meas hr1
    have hLHS_le : ∀ᵐ x : E ∂volume,
        ‖fderiv ℝ (fundamentalSol h α n : E → ℝ) x‖ₑ ^ p.toReal ≤
          (∫⁻ q : ℝ × ℝ, g x q ∂ν) ^ p.toReal := by
      filter_upwards [ae_ne_zero_of_finrank_ne_zero hN0] with x hx
      refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
      rw [fderiv_fundamentalSol_eq_integral hh hα0 hα1 hh2 hn hx, ← hν_eq,
        ← integral_smul]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [hae_ν] with q ⟨_, _⟩
      rw [smul_smul]
      change ‖k q • fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) x‖ₑ ≤ g x q
      rw [← ofReal_norm, norm_smul, Real.norm_eq_abs]
    have hRHS_le : ∀ᵐ q : ℝ × ℝ ∂ν,
        (∫⁻ x : E, g x q ^ p.toReal ∂volume) ^ (1 / p.toReal) ≤
          ENNReal.ofReal (C₁ * (k q * q.2 ^ (-γ))) := by
      filter_upwards [hae_ν] with q ⟨hq1, hq2⟩
      have hkq := hk_nn q hq1 hq2
      have hpt_eq : (fun x : E => g x q ^ p.toReal) =
          fun x : E => ‖k q • fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) x‖ₑ ^ p.toReal := by
        ext x
        rw [← ofReal_norm, norm_smul, Real.norm_eq_abs]
      have hm : AEStronglyMeasurable
          (fun x : E => k q • fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) x) volume :=
        (continuous_const_smul (k q)).comp_aestronglyMeasurable
          ((TauCeti.contDiff_heatKernel (k := (1 : ℕ)) q.2).continuous_fderiv
            one_ne_zero).aestronglyMeasurable
      have heLp_eq : (∫⁻ x : E,
            ‖k q • fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) x‖ₑ ^ p.toReal ∂volume) ^
            (1 / p.toReal) =
          ENNReal.ofReal (k q) *
            eLpNorm (fun x : E => fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) x) p volume := by
        rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm]
        change eLpNorm (k q • fun x : E => fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) x)
          p volume = _
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hkq]
      rw [funext (fun x => congrFun hpt_eq x), heLp_eq]
      calc ENNReal.ofReal (k q) *
            eLpNorm (fun x : E => fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) x) p volume
          ≤ ENNReal.ofReal (k q) *
              ENNReal.ofReal (C₁ * q.2 ^ (-(N : ℝ) / 2 * (1 - 1 / p.toReal) - 1 / 2)) := by
            gcongr; exact hC₁ hq2
        _ = ENNReal.ofReal (C₁ * (k q * q.2 ^ (-γ))) := by
            rw [← ENNReal.ofReal_mul hkq]
            congr 1
            rw [show -(N : ℝ) / 2 * (1 - 1 / p.toReal) - 1 / 2 = -γ by dsimp only [γ]; ring]
            ring
    have hint_R : Integrable (fun q : ℝ × ℝ => C₁ * (k q * q.2 ^ (-γ))) ν := by
      simpa only [k, mul_assoc] using (hw_int.const_mul (h ^ n * Real.Gamma (n : ℝ))⁻¹).const_mul C₁
    have hnn_R : ∀ᵐ q : ℝ × ℝ ∂ν, 0 ≤ C₁ * (k q * q.2 ^ (-γ)) := by
      filter_upwards [hae_ν] with q ⟨hq1, hq2⟩
      exact mul_nonneg hC₁_pos.le (mul_nonneg (hk_nn q hq1 hq2) (Real.rpow_nonneg hq2.le _))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (aestronglyMeasurable_fderiv_fundamentalSol hh hα0 hα1 hh2 hn hN0)]
    calc (∫⁻ x : E, ‖fderiv ℝ (fundamentalSol h α n : E → ℝ) x‖ₑ ^ p.toReal ∂volume) ^
          (1 / p.toReal)
        ≤ (∫⁻ x : E, (∫⁻ q : ℝ × ℝ, g x q ∂ν) ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono_ae hLHS_le) (by positivity)
      _ ≤ ∫⁻ q : ℝ × ℝ, (∫⁻ x : E, g x q ^ p.toReal ∂volume) ^ (1 / p.toReal) ∂ν := hmink
      _ ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (C₁ * (k q * q.2 ^ (-γ))) ∂ν :=
          lintegral_mono_ae hRHS_le
      _ = ENNReal.ofReal (∫ q : ℝ × ℝ, C₁ * (k q * q.2 ^ (-γ)) ∂ν) :=
          (ofReal_integral_eq_lintegral_ofReal hint_R hnn_R).symm
      _ ≤ ENNReal.ofReal (C₁ * C₀ * ((n : ℝ) * h) ^ (-α * γ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hprod_eq : (∫ q : ℝ × ℝ, C₁ * (k q * q.2 ^ (-γ)) ∂ν) =
              C₁ * ((h ^ n * Real.Gamma (n : ℝ))⁻¹ *
                ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
                  Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
                    t ^ (-γ)) := by
            rw [integral_const_mul, ← integral_prod _ hw_int]
            have hpull : (∫ q : ℝ × ℝ, k q * q.2 ^ (-γ) ∂ν) =
                (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
                  ∫ q : ℝ × ℝ, Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
                    Real.scaledWright α (1 - α) q.1 q.2 * q.2 ^ (-γ) ∂ν := by
              rw [← integral_const_mul]; congr 1; ext q; dsimp only [k]; ring
            rw [hpull]
          rw [hprod_eq, mul_assoc]
          exact mul_le_mul_of_nonneg_left hw_le hC₁_pos.le

/-- **Lemma 6.3** (`main.tex:1220–1224`): `L^p(E)` decay estimate for
`gradient (fundamentalSol h α n)`. -/
theorem exists_eLpNorm_gradient_fundamentalSol_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h < (2 : ℝ) ^ ((1 - α)⁻¹) → ∀ {n : ℕ}, 1 ≤ n →
      eLpNorm (fun x : E => gradient (fundamentalSol h α n : E → ℝ) x) p volume ≤
        ENNReal.ofReal (C * ((n : ℝ) * h) ^
          (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) - α / 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_fderiv_fundamentalSol_le (E := E) hα0 hα1 hp1 hp_dim
  refine ⟨C, hC_pos, fun {h} hh hh2 {n} hn => ?_⟩
  have hnorm_eq : ∀ x : E, ‖gradient (fundamentalSol h α n : E → ℝ) x‖ =
      ‖fderiv ℝ (fundamentalSol h α n : E → ℝ) x‖ := fun x => by
    rw [← (toDual ℝ E).norm_map, toDual_gradient]
  have hae : AEStronglyMeasurable (fun x : E => gradient (fundamentalSol h α n : E → ℝ) x)
      volume := by
    have heq : (fun x : E => gradient (fundamentalSol h α n : E → ℝ) x) =
        fun x => (toDual ℝ E).symm (fderiv ℝ (fundamentalSol h α n : E → ℝ) x) := by
      ext x; rw [← toDual_gradient (𝕜 := ℝ) (F := E), (toDual ℝ E).symm_apply_apply]
    rw [heq]
    by_cases hN0 : Module.finrank ℝ E = 0
    · have hfd : (fun x : E => fderiv ℝ (fundamentalSol h α n : E → ℝ) x) = 0 := by
        ext x v
        have hconst : (fundamentalSol h α n : E → ℝ) = fun _ => 1 :=
          funext (fundamentalSol_of_finrank_eq_zero hh hα0 hα1 hh2 n hN0)
        simp [hconst]
      simp only [congrFun hfd, Pi.zero_apply, map_zero]
      exact aestronglyMeasurable_const
    · exact (toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_fderiv_fundamentalSol hh hα0 hα1 hh2 hn hN0)
  have hle : eLpNorm (fun x : E => gradient (fundamentalSol h α n : E → ℝ) x) p volume ≤
      eLpNorm (fun x : E => fderiv ℝ (fundamentalSol h α n : E → ℝ) x) p volume :=
    eLpNorm_mono_ae hae (Filter.Eventually.of_forall fun x => (hnorm_eq x).le)
  exact hle.trans (hC hh hh2 hn)

end DecayEstimates

end Papers.arxiv_2102_10105

end
