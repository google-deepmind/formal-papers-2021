module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.MovingPlanes
public import Papers.arxiv_2107_03902.HarmonicKernel1D
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Newton Shell Integral Identity for the Anisotropic Neumann Green's Function

This module establishes the radial Newton shell integral identity (`radial_integral_eq_1d`) for the
anisotropic Neumann Green's function $K_b(x,y)$ on $\mathbb{R}^n_+$, reducing radial solutions of
$u(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b h(\|y\|)\,dy$ to a 1D radial integral equation, for
Yating Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem measurable_indicator_Ici_of_continuousOn {h : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) : Measurable ((Ici (0 : ℝ)).indicator h) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : (Ici (0 : ℝ)).indicator h ⁻¹' U =
      ((Ici (0 : ℝ)) ∩ h ⁻¹' U) ∪ ((Ici (0 : ℝ))ᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
    ext x
    by_cases hx : 0 ≤ x
    · have hmem : x ∈ Ici (0 : ℝ) := hx
      simp [hmem, not_lt.mpr hx]
    · have hnot : x ∉ Ici (0 : ℝ) := hx
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [hnot, lt_of_not_ge hx, h0]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp
      (continuousOn_iff_continuous_domRestrict.mp hh |>.isOpen_preimage U hU)
    have heq : Ici (0 : ℝ) ∩ h ⁻¹' U = Ici (0 : ℝ) ∩ V := by
      ext x
      constructor
      · rintro ⟨hx, hxu⟩
        have hmem : (⟨x, hx⟩ : Ici (0 : ℝ)) ∈ (Subtype.val ⁻¹' V) := by rw [hVU]; exact hxu
        exact ⟨hx, hmem⟩
      · rintro ⟨hx, hxv⟩
        have hmem : (⟨x, hx⟩ : Ici (0 : ℝ)) ∈ (Subtype.val ⁻¹' V) := hxv
        rw [hVU] at hmem
        exact ⟨hx, hmem⟩
    rw [heq]
    exact measurableSet_Ici.inter hV.measurableSet
  · by_cases h0 : (0 : ℝ) ∈ U
    · simp [h0]
    · simp [h0]

private theorem lintegral_fun_norm_euclidean {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x : EuclideanSpace ℝ (Fin k), f ‖x‖ =
      ENNReal.ofReal (2 * Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2)) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (k - 1)) * f s := by
  have : NeZero k := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, by omega⟩) h
    simp at this
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hstep1 : ∫⁻ x : EuclideanSpace ℝ (Fin k), f ‖x‖ =
      ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin k))}ᶜ : Set (EuclideanSpace ℝ (Fin k))),
        f ‖x.1‖ ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun x ↦ f ‖x‖,
      restrict_compl_singleton]
  have hstep2 :
      ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin k))}ᶜ : Set (EuclideanSpace ℝ (Fin k))),
        f ‖x.1‖ ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).comap (↑)) =
      ∫⁻ p, f (p.2 : ℝ) ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1))) := by
    have hmp :=
      (volume : Measure (EuclideanSpace ℝ (Fin k))).measurePreserving_homeomorphUnitSphereProd
    have hemb : MeasurableEmbedding (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin k))) :=
      Homeomorph.measurableEmbedding _
    have h := hmp.lintegral_comp_emb hemb (fun p ↦ f (p.2 : ℝ))
    simpa [Function.comp_def, homeomorphUnitSphereProd_apply_snd_coe] using h
  have hstep3 :
      ∫⁻ p, f (p.2 : ℝ) ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1))) =
      (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere univ *
        ∫⁻ s : Ioi (0 : ℝ), f (s : ℝ)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1)) := by
    have hm : Measurable fun p : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 × Ioi (0 : ℝ) ↦
        f (p.2 : ℝ) := (hf.comp measurable_subtype_coe).comp measurable_snd
    have hf_sub : Measurable (fun s : Ioi (0 : ℝ) ↦ f (s : ℝ)) := hf.comp measurable_subtype_coe
    rw [lintegral_prod_symm' _ hm]
    simp only [lintegral_const]
    rw [lintegral_mul_const _ hf_sub, mul_comm]
  have hstep4 :
      ∫⁻ s : Ioi (0 : ℝ), f (s : ℝ) ∂(Measure.volumeIoiPow (k - 1)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (k - 1)) * f s := by
    unfold Measure.volumeIoiPow
    have hdens : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ (k - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
    have hf_sub : Measurable (fun s : Ioi (0 : ℝ) ↦ f (s : ℝ)) := hf.comp measurable_subtype_coe
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens hf_sub]
    simp only [Pi.mul_apply]
    rw [lintegral_subtype_comap measurableSet_Ioi fun s : ℝ ↦ ENNReal.ofReal (s ^ (k - 1)) * f s]
  have hconst : (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere univ =
      ENNReal.ofReal (2 * Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2)) := by
    rw [Measure.toSphere_apply_univ, hdim, EuclideanSpace.volume_ball, Fintype.card_fin]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    congr 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hΓ : Real.Gamma ((k : ℝ) / 2 + 1) = ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) :=
      Real.Gamma_add_one (by positivity)
    have hΓ_pos : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpi : (Real.sqrt Real.pi) ^ k = Real.pi ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1; ring
    rw [hΓ, hpi]
    field_simp [hk_pos.ne', hΓ_pos.ne']
  rw [hstep1, hstep2, hstep3, hconst, hdim, hstep4]

private theorem lintegral_firstQuadrant_polar {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ yₙ in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F yₙ s =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal r * F (r * Real.cos θ) (r * Real.sin θ) := by
  let G : ℝ × ℝ → ℝ≥0∞ := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry F)
  have hG_meas : Measurable G := hF.indicator (measurableSet_Ioi.prod measurableSet_Ioi)
  have hlhs : ∫⁻ p : ℝ × ℝ, G p = ∫⁻ yₙ in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F yₙ s := by
    rw [Measure.volume_eq_prod, lintegral_prod G hG_meas.aemeasurable,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun yₙ ↦ ?_
    by_cases hy : 0 < yₙ
    · rw [Set.indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : 0 < s <;> simp [G, hy, hs]
    · rw [Set.indicator_of_notMem hy]
      have h0 : ∀ s : ℝ, G (yₙ, s) = 0 := fun s ↦ by simp [G, hy]
      simp [h0]
  rw [← hlhs, ← lintegral_comp_polarCoord_symm G]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simp only [smul_eq_mul]
  have hm_polar : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * G (polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hG_meas.comp continuous_polarCoord_symm.measurable)
  rw [lintegral_prod _ hm_polar.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)
  · have hθ_big : θ ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hcos : 0 < r * Real.cos θ :=
      mul_pos hr_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    have hsin : 0 < r * Real.sin θ :=
      mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
    have hmem : polarCoord.symm (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hcos, hsin⟩
    rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ_big]
    dsimp only [G]
    rw [Set.indicator_of_mem hmem]
    rfl
  · rw [Set.indicator_of_notMem hθ]
    by_cases hθ_big : θ ∈ Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hθ_big]
      have hnot : polarCoord.symm (r, θ) ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
        intro hmem
        have hcos : 0 < Real.cos θ := pos_of_mul_pos_right hmem.1 hr_pos.le
        have hsin : 0 < Real.sin θ := pos_of_mul_pos_right hmem.2 hr_pos.le
        have h1 : 0 < θ := by
          by_contra hle; push Not at hle
          linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hθ_big.1.le]
        have h2 : θ < Real.pi / 2 := by
          by_contra hge; push Not at hge
          have hle_pi : θ ≤ Real.pi + Real.pi / 2 := by linarith [hθ_big.2, Real.pi_pos]
          linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge hle_pi]
        exact hθ ⟨h1, h2⟩
      dsimp only [G]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · simp [Set.indicator_of_notMem hθ_big]

private theorem lintegral_t_inner (hn : 3 ≤ n) {b z : ℝ} (hb : 0 < b)
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    ∫⁻ t in Ioo |z| 1,
      ENNReal.ofReal ((t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t) =
    ENNReal.ofReal (2⁻¹ * (1 - z ^ 2) ^ (((n : ℝ) + b - 3) / 2) *
      ProbabilityTheory.beta (b / 2) (((n : ℝ) - 1) / 2)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hz_abs : |z| < 1 := abs_lt.mpr hz
  have h1z : 0 < 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  let w : ℝ → ℝ := fun t ↦ (t ^ 2 - z ^ 2) / (1 - z ^ 2)
  have himg : w '' Ioo |z| 1 = Ioo 0 1 := by
    ext u; simp only [mem_image, mem_Ioo, w]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have htz : z ^ 2 < t ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
      have ht1' : t ^ 2 < 1 := by nlinarith [abs_nonneg z]
      exact ⟨div_pos (by linarith) h1z, (div_lt_one h1z).mpr (by linarith)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt (z ^ 2 + (1 - z ^ 2) * u), ⟨?_, ?_⟩, ?_⟩
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg z) (by nlinarith)
      · rw [Real.sqrt_lt' one_pos]; nlinarith
      · rw [Real.sq_sqrt (by positivity)]; field_simp [h1z.ne']; ring
  have hderiv : ∀ t ∈ Ioo |z| 1,
      HasDerivWithinAt w (2 * t / (1 - z ^ 2)) (Ioo |z| 1) t := by
    intro t _
    have h1 := ((hasDerivAt_pow 2 t).sub_const (z ^ 2)).div_const (1 - z ^ 2)
    simpa [w] using h1.hasDerivWithinAt
  have hinj : InjOn w (Ioo |z| 1) := by
    intro t₁ h₁ t₂ h₂ heq
    simp only [w] at heq
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by have := (div_left_inj₀ h1z.ne').mp heq; linarith
    have ht1 : 0 ≤ t₁ := (abs_nonneg z).trans h₁.1.le
    have ht2 : 0 ≤ t₂ := (abs_nonneg z).trans h₂.1.le
    nlinarith
  let g : ℝ → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (u ^ (b / 2 - 1) * (1 - u) ^ (((n : ℝ) - 1) / 2 - 1))
  have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj g
  rw [himg] at hch
  have hbeta_lint : ∫⁻ u in Ioo (0 : ℝ) 1, g u =
      ENNReal.ofReal (ProbabilityTheory.beta (b / 2) (((n : ℝ) - 1) / 2)) := by
    have h1 : 0 < b / 2 := by linarith
    have h2 : 0 < ((n : ℝ) - 1) / 2 := by linarith
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ (b / 2 - 1) * (1 - u) ^ (((n : ℝ) - 1) / 2 - 1))
        (Ioo 0 1) volume :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h1, h2⟩
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun u : ℝ ↦ u ^ (b / 2 - 1) * (1 - u) ^ (((n : ℝ) - 1) / 2 - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow h1 h2]
  have hcoeff_pos : 0 < 2⁻¹ * (1 - z ^ 2) ^ (((n : ℝ) + b - 3) / 2) := by positivity
  rw [ENNReal.ofReal_mul hcoeff_pos.le, ← hbeta_lint, hch,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := lt_of_le_of_lt (abs_nonneg z) ht.1
  have htz : 0 < t ^ 2 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z, ht.1]
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.2, ht0]
  have hderiv_pos : 0 < 2 * t / (1 - z ^ 2) := by positivity
  have h1w : 1 - w t = (1 - t ^ 2) / (1 - z ^ 2) := by
    simp only [w]; field_simp [h1z.ne']; ring
  have hexp_n : ((n : ℝ) - 1) / 2 - 1 = ((n : ℝ) - 3) / 2 := by ring
  dsimp only [g]
  rw [abs_of_pos hderiv_pos, ← ENNReal.ofReal_mul hderiv_pos.le,
    ← ENNReal.ofReal_mul hcoeff_pos.le]
  congr 1
  rw [h1w, hexp_n, Real.div_rpow htz.le h1z.le, Real.div_rpow h1t.le h1z.le]
  have hpow_z :
      (1 - z ^ 2) ^ (((n : ℝ) + b - 3) / 2) *
        ((1 - z ^ 2)⁻¹ * ((1 - z ^ 2) ^ (b / 2 - 1))⁻¹ *
          ((1 - z ^ 2) ^ (((n : ℝ) - 3) / 2))⁻¹) = 1 := by
    rw [← Real.rpow_neg_one (1 - z ^ 2), ← Real.rpow_neg h1z.le, ← Real.rpow_neg h1z.le,
      ← Real.rpow_add h1z, ← Real.rpow_add h1z, ← Real.rpow_add h1z]
    have hexp : ((n : ℝ) + b - 3) / 2 + (-1 + -(b / 2 - 1) + -(((n : ℝ) - 3) / 2)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hgoal_eq :
      2⁻¹ * (1 - z ^ 2) ^ (((n : ℝ) + b - 3) / 2) *
        (2 * t / (1 - z ^ 2) *
          ((t ^ 2 - z ^ 2) ^ (b / 2 - 1) / (1 - z ^ 2) ^ (b / 2 - 1) *
            ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) / (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)))) =
      ((1 - z ^ 2) ^ (((n : ℝ) + b - 3) / 2) *
        ((1 - z ^ 2)⁻¹ * ((1 - z ^ 2) ^ (b / 2 - 1))⁻¹ *
          ((1 - z ^ 2) ^ (((n : ℝ) - 3) / 2))⁻¹)) *
        ((t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t) := by
    simp only [div_eq_mul_inv]; ring
  rw [hgoal_eq, hpow_z, one_mul]

private theorem lintegral_z_outer (hn : 3 ≤ n) {b ρ r : ℝ} (hb : 0 < b)
    (hρ : 0 < ρ) (hr : 0 < r) (hne : r ≠ ρ) :
    ∫⁻ z in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
        (1 - z ^ 2) ^ (((n : ℝ) + b - 3) / 2)) =
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) + b - 2) * (max ρ r) ^ (2 - (n : ℝ) - b) *
      ProbabilityTheory.beta (((n : ℝ) + b - 1) / 2) (((n : ℝ) + b - 1) / 2)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  let ψ : ℝ → ℝ := fun σ ↦ 1 - 2 * σ
  have himg : ψ '' Ioo 0 1 = Ioo (-1 : ℝ) 1 := by
    ext z; simp only [mem_image, mem_Ioo, ψ]
    constructor
    · rintro ⟨σ, ⟨h0, h1⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨h0, h1⟩; exact ⟨(1 - z) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (-2) (Ioo 0 1) σ := by
    intro σ _
    have h1 := (hasDerivAt_const σ (1 : ℝ)).fun_sub ((hasDerivAt_id σ).const_mul 2)
    simpa [ψ] using h1.hasDerivWithinAt
  have hinj : InjOn ψ (Ioo 0 1) := fun σ₁ _ σ₂ _ h ↦ by simp only [ψ] at h; linarith
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  set M := max ρ r
  set m := min ρ r
  have hM : 0 < M := lt_max_of_lt_left hρ
  have hm0 : 0 ≤ m := le_min hρ.le hr.le
  have hmM : m ≤ M := min_le_max
  have hMm_eq : ∀ σ, ρ ^ 2 + r ^ 2 - 2 * ρ * r * (1 - 2 * σ) =
      (M - m) ^ 2 * (1 - σ) + (M + m) ^ 2 * σ := fun σ ↦ by
    simp only [M, m]
    rcases le_total ρ r with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; ring
    · rw [max_eq_left hle, min_eq_right hle]; ring
  have hdiff_pos : 0 < (M - m) ^ 2 := by
    have : M - m ≠ 0 := by
      simp only [M, m]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_left hlt.le, min_eq_right hlt.le]; linarith
      · rw [max_eq_right hgt.le, min_eq_left hgt.le]; linarith
    exact sq_pos_of_ne_zero this
  have hcongr : ∀ σ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal |(-2 : ℝ)| *
        ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * ψ σ) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (1 - (ψ σ) ^ 2) ^ (((n : ℝ) + b - 3) / 2)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) + b - 2)) *
        ENNReal.ofReal (((M - m) ^ 2 * (1 - σ) + (M + m) ^ 2 * σ) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (σ * (1 - σ)) ^ (((n : ℝ) + b - 1) / 2 - 1)) := by
    intro σ hσ
    have hσ0 : 0 < σ := hσ.1
    have hσ1 : 0 < 1 - σ := sub_pos.mpr hσ.2
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1ψ : 1 - (ψ σ) ^ 2 = 4 * (σ * (1 - σ)) := by simp only [ψ]; ring
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have h2pow : |(-2 : ℝ)| * (4 : ℝ) ^ (((n : ℝ) + b - 3) / 2) = (2 : ℝ) ^ ((n : ℝ) + b - 2) := by
      rw [abs_neg, abs_of_pos two_pos, h4, ← Real.rpow_mul two_pos.le]
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos]
      congr 1; ring
    have hexp : ((n : ℝ) + b - 1) / 2 - 1 = ((n : ℝ) + b - 3) / 2 := by ring
    simp only [ψ]
    rw [hMm_eq σ, h1ψ, Real.mul_rpow (by norm_num) (by positivity), hexp]
    linear_combination ((M - m) ^ 2 * (1 - σ) + (M + m) ^ 2 * σ) ^ (-(((n : ℝ) + b - 2) / 2)) *
      (σ * (1 - σ)) ^ (((n : ℝ) + b - 3) / 2) * h2pow
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hint : IntegrableOn
      (fun σ : ℝ ↦ ((M - m) ^ 2 * (1 - σ) + (M + m) ^ 2 * σ) ^ (-(((n : ℝ) + b - 2) / 2)) *
        (σ * (1 - σ)) ^ (((n : ℝ) + b - 1) / 2 - 1)) (Ioo 0 1) volume := by
    have hbeta : IntegrableOn (fun σ : ℝ ↦
        σ ^ (((n : ℝ) + b - 1) / 2 - 1) * (1 - σ) ^ (((n : ℝ) + b - 1) / 2 - 1))
        (Ioo 0 1) volume :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
    refine (hbeta.const_mul (((M - m) ^ 2) ^ (-(((n : ℝ) + b - 2) / 2)))).mono'
      (ContinuousOn.aestronglyMeasurable (fun σ hσ ↦ by
        have hbase : 0 < (M - m) ^ 2 * (1 - σ) + (M + m) ^ 2 * σ := by
          have := hσ.1; have := sub_pos.mpr hσ.2; positivity
        exact ((((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).add
            (continuousAt_const.mul continuousAt_id)).rpow_const (Or.inl hbase.ne')).mul
          ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
            (Or.inl (mul_pos hσ.1 (sub_pos.mpr hσ.2)).ne'))).continuousWithinAt)
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have hσ0 : 0 < σ := hσ.1
    have hσ1 : 0 < 1 - σ := sub_pos.mpr hσ.2
    have hge : (M - m) ^ 2 ≤ (M - m) ^ 2 * (1 - σ) + (M + m) ^ 2 * σ := by
      nlinarith [mul_nonneg hM.le hm0]
    have hbase : 0 < (M - m) ^ 2 * (1 - σ) + (M + m) ^ 2 * σ := lt_of_lt_of_le hdiff_pos hge
    have hnn := mul_nonneg (Real.rpow_nonneg hbase.le (-(((n : ℝ) + b - 2) / 2)))
      (Real.rpow_nonneg (mul_nonneg hσ0.le hσ1.le) (((n : ℝ) + b - 1) / 2 - 1))
    rw [Real.norm_of_nonneg hnn, Real.mul_rpow hσ0.le hσ1.le]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (Real.rpow_nonneg hσ0.le _) (Real.rpow_nonneg hσ1.le _))
    rw [Real.rpow_neg hbase.le, Real.rpow_neg hdiff_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hdiff_pos _)
      (Real.rpow_le_rpow hdiff_pos.le hge (by linarith))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun σ : ℝ ↦ ((M - m) ^ 2 * (1 - σ) + (M + m) ^ 2 * σ) ^ (-(((n : ℝ) + b - 2) / 2)) *
        (σ * (1 - σ)) ^ (((n : ℝ) + b - 1) / 2 - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have hσ0 : 0 < σ := hσ.1
    have hσ1 : 0 < 1 - σ := sub_pos.mpr hσ.2
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_poisson_rpow_unitInterval (d := (n : ℝ) + b) (by linarith) hM hm0 hmM,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp : -(((n : ℝ) + b) - 2) = 2 - (n : ℝ) - b := by ring
  rw [hexp]; ring

private theorem lintegral_theta_tau_kernel (hn : 3 ≤ n) {b ρ r : ℝ} (hb : 0 < b)
    (hρ : 0 < ρ) (hr : 0 < r) (hne : r ≠ ρ) :
    ENNReal.ofReal (greenConstD n b *
        (2 * Real.pi ^ (((n - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n - 1 : ℕ) : ℝ) / 2))) *
      ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ∫⁻ τ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal
          ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ)) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (τ * (1 - τ)) ^ (b / 2 - 1) * (Real.sin θ) ^ (n - 2) * (Real.cos θ) ^ b) =
    ENNReal.ofReal (((n : ℝ) + b - 2)⁻¹ * (max ρ r) ^ (2 - (n : ℝ) - b)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  -- Step 1: Change variable t = cos θ ∈ (0, 1)
  have hcos_img : Real.cos '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo 0 1 := by
    ext t; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨h0, hpi2⟩, rfl⟩
      refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi2⟩, ?_⟩
      simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
          ⟨h0.le, by linarith [Real.pi_pos]⟩ h0
    · rintro ⟨h0, h1⟩
      exact ⟨Real.arccos t, ⟨Real.arccos_pos.mpr h1, Real.arccos_lt_pi_div_two.mpr h0⟩,
        Real.cos_arccos (by linarith) h1.le⟩
  have hcos_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt Real.cos (-Real.sin θ) (Ioo 0 (Real.pi / 2)) θ :=
    fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt
  have hcos_inj : InjOn Real.cos (Ioo (0 : ℝ) (Real.pi / 2)) := fun θ₁ h₁ θ₂ h₂ heq ↦
    Real.injOn_cos ⟨h₁.1.le, by linarith [h₁.2, Real.pi_pos]⟩
      ⟨h₂.1.le, by linarith [h₂.2, Real.pi_pos]⟩ heq
  let F_t : ℝ → ℝ≥0∞ := fun t ↦
    ∫⁻ τ in Ioo (0 : ℝ) 1,
      ENNReal.ofReal
        ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * t * (1 - 2 * τ)) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (τ * (1 - τ)) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t ^ b)
  have hstep_cos :
      (∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ∫⁻ τ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal
          ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ)) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (τ * (1 - τ)) ^ (b / 2 - 1) * (Real.sin θ) ^ (n - 2) * (Real.cos θ) ^ b)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, F_t t := by
    conv_rhs => rw [← hcos_img]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hcos_deriv hcos_inj]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    rw [abs_neg, abs_of_pos hsin]
    dsimp only [F_t]
    symm
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (s := Ioo (0 : ℝ) 1) measurableSet_Ioo fun τ _ ↦ ?_
    rw [← ENNReal.ofReal_mul hsin.le]
    congr 1
    have h1cos : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hsin_pow : Real.sin θ * (1 - (Real.cos θ) ^ 2) ^ (((n : ℝ) - 3) / 2) =
        (Real.sin θ) ^ (n - 2) := by
      rw [h1cos, ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le]
      nth_rw 1 [← Real.rpow_one (Real.sin θ)]
      rw [← Real.rpow_add hsin, ← Real.rpow_natCast (Real.sin θ) (n - 2)]
      congr 1
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
    linear_combination
      (ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ)) ^ (-(((n : ℝ) + b - 2) / 2)) *
        (τ * (1 - τ)) ^ (b / 2 - 1) * (Real.cos θ) ^ b * hsin_pow
  -- Step 2: For each t ∈ (0, 1), substitute z = t * (1 - 2τ) ∈ (-t, t)
  have hstep_z : ∀ t ∈ Ioo (0 : ℝ) 1,
      F_t t = ENNReal.ofReal ((2 : ℝ) ^ (1 - b)) *
        ∫⁻ z in Ioo (-t) t,
          ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    let φ : ℝ → ℝ := fun τ ↦ t * (1 - 2 * τ)
    have himg : φ '' Ioo 0 1 = Ioo (-t) t := by
      ext z; simp only [mem_image, mem_Ioo, φ]
      constructor
      · rintro ⟨τ, ⟨h0, h1⟩, rfl⟩; constructor <;> nlinarith
      · rintro ⟨h1, h2⟩
        refine ⟨(t - z) / (2 * t), ⟨div_pos (by linarith) (by positivity),
          (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
        field_simp [ht0.ne']; ring
    have hderiv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (-2 * t) (Ioo 0 1) τ := by
      intro τ _
      have h1 : HasDerivAt (fun x : ℝ ↦ t * (1 - 2 * x)) (t * (0 - 2 * 1)) τ :=
        ((hasDerivAt_const τ (1 : ℝ)).fun_sub ((hasDerivAt_id' τ).const_mul 2)).const_mul t
      have hval : t * (0 - 2 * 1) = -2 * t := by ring
      rw [hval] at h1
      exact h1.hasDerivWithinAt
    have hinj : InjOn φ (Ioo 0 1) := fun τ₁ _ τ₂ _ h ↦ by
      simp only [φ] at h
      linarith [mul_left_cancel₀ ht0.ne' h]
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    dsimp only [F_t]
    refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hτ.1
    have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
    have h2t_pos : 0 < 2 * t := by positivity
    have habs : |-2 * t| = 2 * t := by
      rw [show -2 * t = -(2 * t) by ring, abs_neg, abs_of_pos h2t_pos]
    rw [habs, ← ENNReal.ofReal_mul h2t_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have htz : t ^ 2 - (φ τ) ^ 2 = (4 * t ^ 2) * (τ * (1 - τ)) := by simp only [φ]; ring
    have hpow_tz : (t ^ 2 - (φ τ) ^ 2) ^ (b / 2 - 1) =
        (4 * t ^ 2) ^ (b / 2 - 1) * (τ * (1 - τ)) ^ (b / 2 - 1) := by
      rw [htz, Real.mul_rpow (by positivity) (by positivity)]
    have h4t_pow : (2 : ℝ) ^ (1 - b) * (2 * t) * ((4 * t ^ 2) ^ (b / 2 - 1) * t) = t ^ b := by
      have h4t : 4 * t ^ 2 = (2 * t) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h4t, ← Real.rpow_mul h2t_pos.le, Real.mul_rpow two_pos.le ht0.le]
      have h2c : (2 : ℝ) ^ (1 - b) * 2 * (2 : ℝ) ^ (2 * (b / 2 - 1)) = 1 := by
        nth_rw 2 [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        have : 1 - b + 1 + 2 * (b / 2 - 1) = 0 := by ring
        rw [this, Real.rpow_zero]
      have htc : t * t ^ (2 * (b / 2 - 1)) * t = t ^ b := by
        nth_rw 1 [← Real.rpow_one t]
        nth_rw 3 [← Real.rpow_one t]
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
        congr 1; ring
      calc (2 : ℝ) ^ (1 - b) * (2 * t) *
            ((2 : ℝ) ^ (2 * (b / 2 - 1)) * t ^ (2 * (b / 2 - 1)) * t)
          = ((2 : ℝ) ^ (1 - b) * 2 * (2 : ℝ) ^ (2 * (b / 2 - 1))) *
            (t * t ^ (2 * (b / 2 - 1)) * t) := by ring
        _ = t ^ b := by rw [h2c, htc, one_mul]
    rw [hpow_tz]
    simp only [φ]
    have harg : ρ ^ 2 + r ^ 2 - 2 * ρ * r * (t * (1 - 2 * τ)) =
        ρ ^ 2 + r ^ 2 - 2 * ρ * r * t * (1 - 2 * τ) := by ring
    rw [harg]
    linear_combination
      (ρ ^ 2 + r ^ 2 - 2 * ρ * r * t * (1 - 2 * τ)) ^ (-(((n : ℝ) + b - 2) / 2)) *
        (τ * (1 - τ)) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * h4t_pow.symm
  -- Step 3: Tonelli swap between t ∈ (0, 1) and z ∈ (-t, t)
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if |p.2| < p.1 then
      ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * p.2) ^ (-(((n : ℝ) + b - 2) / 2)) *
        (p.1 ^ 2 - p.2 ^ 2) ^ (b / 2 - 1) * (1 - p.1 ^ 2) ^ (((n : ℝ) - 3) / 2) * p.1)
    else 0
  have hH_meas : Measurable H := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (continuous_abs.comp continuous_snd).measurable measurable_fst
    · refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable fun p : ℝ × ℝ ↦
          (ρ ^ 2 + r ^ 2 - 2 * ρ * r * p.2) ^ (-(((n : ℝ) + b - 2) / 2)) := by fun_prop
      have h2 : Measurable fun p : ℝ × ℝ ↦ (p.1 ^ 2 - p.2 ^ 2) ^ (b / 2 - 1) := by fun_prop
      have h3 : Measurable fun p : ℝ × ℝ ↦ (1 - p.1 ^ 2) ^ (((n : ℝ) - 3) / 2) := by fun_prop
      exact ((h1.mul h2).mul h3).mul measurable_fst
  have htonelli :
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (-t) t,
        ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t)) =
      ∫⁻ z in Ioo (-1 : ℝ) 1, ∫⁻ t in Ioo |z| 1,
        ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t) := by
    have hlhs :
        (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (-t) t,
          ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t)) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (-1 : ℝ) 1, H (t, z) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun z ↦ ?_
      by_cases hzt : |z| < t
      · have hz1 : z ∈ Ioo (-t) t := abs_lt.mp hzt
        have hz2 : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz1.1, ht.2], by linarith [hz1.2, ht.2]⟩
        simp [Set.indicator_of_mem hz1, Set.indicator_of_mem hz2, H, hzt]
      · have hz1 : z ∉ Ioo (-t) t := fun h ↦ hzt (abs_lt.mpr h)
        by_cases hz2 : z ∈ Ioo (-1 : ℝ) 1
        · simp [Set.indicator_of_notMem hz1, Set.indicator_of_mem hz2, H, hzt]
        · simp [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2]
    have hrhs :
        (∫⁻ z in Ioo (-1 : ℝ) 1, ∫⁻ t in Ioo |z| 1,
          ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t)) =
        ∫⁻ z in Ioo (-1 : ℝ) 1, ∫⁻ t in Ioo (0 : ℝ) 1, H (t, z) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases hzt : |z| < t
      · by_cases ht1 : t < 1
        · have ht_a : t ∈ Ioo |z| 1 := ⟨hzt, ht1⟩
          have ht_b : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (abs_nonneg z) hzt, ht1⟩
          simp [Set.indicator_of_mem ht_a, Set.indicator_of_mem ht_b, H, hzt]
        · have ht_a : t ∉ Ioo |z| 1 := fun h ↦ ht1 h.2
          have ht_b : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.2
          simp [Set.indicator_of_notMem ht_a, Set.indicator_of_notMem ht_b]
      · have ht_a : t ∉ Ioo |z| 1 := fun h ↦ hzt h.1
        by_cases ht_b : t ∈ Ioo (0 : ℝ) 1
        · simp [Set.indicator_of_mem ht_b, H, hzt, ht_a]
        · simp [Set.indicator_of_notMem ht_a, Set.indicator_of_notMem ht_b]
    rw [hlhs, hrhs, lintegral_lintegral_swap hH_meas.aemeasurable]
  -- Step 4: Evaluate inner t-integral and outer z-integral
  have heval_inner :
      (∫⁻ z in Ioo (-1 : ℝ) 1, ∫⁻ t in Ioo |z| 1,
        ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t)) =
      ENNReal.ofReal (2⁻¹ * ProbabilityTheory.beta (b / 2) (((n : ℝ) - 1) / 2)) *
        ∫⁻ z in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (1 - z ^ 2) ^ (((n : ℝ) + b - 3) / 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    have hdist_pos : 0 < ρ ^ 2 + r ^ 2 - 2 * ρ * r * z := by
      have hsq : 0 < (ρ - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
      have hpr : 0 < ρ * r := mul_pos hρ hr
      nlinarith [hz.2]
    have hpull :
        (∫⁻ t in Ioo |z| 1,
          ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (t ^ 2 - z ^ 2) ^ (b / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t)) =
        ENNReal.ofReal ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * z) ^ (-(((n : ℝ) + b - 2) / 2))) *
          ∫⁻ t in Ioo |z| 1,
            ENNReal.ofReal ((t ^ 2 - z ^ 2) ^ (b / 2 - 1) *
              (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * t) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hdist_pos.le _)]
      congr 1; ring
    have hB : 0 < ProbabilityTheory.beta (b / 2) (((n : ℝ) - 1) / 2) :=
      ProbabilityTheory.beta_pos (by linarith) (by linarith)
    rw [hpull, lintegral_t_inner hn hb hz, ← ENNReal.ofReal_mul (Real.rpow_nonneg hdist_pos.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- Step 5: Assemble and cancel constants via Legendre duplication
  rw [hstep_cos, setLIntegral_congr_fun measurableSet_Ioo hstep_z,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htonelli, heval_inner,
    lintegral_z_outer hn hb hρ hr hne]
  have hB1 : 0 < ProbabilityTheory.beta (b / 2) (((n : ℝ) - 1) / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have hB2 : 0 < ProbabilityTheory.beta (((n : ℝ) + b - 1) / 2) (((n : ℝ) + b - 1) / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have hD_pos : 0 < greenConstD n b := greenConstD_pos hn hb
  have hΓ_n1 : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_b : 0 < Real.Gamma (b / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_nb1 : 0 < Real.Gamma (((n : ℝ) + b - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_nb2 : 0 < Real.Gamma ((n : ℝ) + b - 2) := Real.Gamma_pos_of_pos (by linarith)
  have hM_pos : 0 < max ρ r := lt_max_of_lt_left hρ
  rw [hcast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [greenConstD_def, ProbabilityTheory.beta, ProbabilityTheory.beta]
  have hsum1 : b / 2 + ((n : ℝ) - 1) / 2 = ((n : ℝ) + b - 1) / 2 := by ring
  have hsum2 : ((n : ℝ) + b - 1) / 2 + ((n : ℝ) + b - 1) / 2 = ((n : ℝ) + b - 2) + 1 := by ring
  rw [hsum1, hsum2, Real.Gamma_add_one (by linarith : (n : ℝ) + b - 2 ≠ 0)]
  have hdup := Real.Gamma_mul_Gamma_add_half (((n : ℝ) + b - 2) / 2)
  have hdup' : Real.Gamma (((n : ℝ) + b - 2) / 2) * Real.Gamma (((n : ℝ) + b - 1) / 2) =
      Real.Gamma ((n : ℝ) + b - 2) * (2 : ℝ) ^ (3 - (n : ℝ) - b) * Real.sqrt Real.pi := by
    have h1 : ((n : ℝ) + b - 2) / 2 + 1 / 2 = ((n : ℝ) + b - 1) / 2 := by ring
    have h2 : 2 * (((n : ℝ) + b - 2) / 2) = (n : ℝ) + b - 2 := by ring
    have h3 : 1 - ((n : ℝ) + b - 2) = 3 - (n : ℝ) - b := by ring
    rwa [h1, h2, h3] at hdup
  have hpi : Real.pi ^ (-((n : ℝ) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2) *
      Real.sqrt Real.pi = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    have : -((n : ℝ) / 2) + ((n : ℝ) - 1) / 2 + 1 / 2 = 0 := by ring
    rw [this, Real.rpow_zero]
  have htwo : (2 : ℝ) ^ (b - 2) * (2 : ℝ) ^ (1 - b) * (2 : ℝ) ^ ((n : ℝ) + b - 2) *
      (2 : ℝ) ^ (3 - (n : ℝ) - b) = 1 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have : b - 2 + (1 - b) + ((n : ℝ) + b - 2) + (3 - (n : ℝ) - b) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hnb2 : (n : ℝ) + b - 2 ≠ 0 := by linarith
  have hneg_n : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
  rw [hneg_n]
  field_simp [hΓ_b.ne', hΓ_n1.ne', hΓ_nb1.ne', hΓ_nb2.ne', hnb2]
  calc (2 : ℝ) ^ (b - 2) * Real.pi ^ (-((n : ℝ) / 2)) * Real.Gamma (((n : ℝ) + b - 2) / 2) *
        Real.pi ^ (((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (1 - b) *
        Real.Gamma (((n : ℝ) + b - 1) / 2) * (2 : ℝ) ^ ((n : ℝ) + b - 2)
      = (2 : ℝ) ^ (b - 2) * (2 : ℝ) ^ (1 - b) * (2 : ℝ) ^ ((n : ℝ) + b - 2) *
        (Real.pi ^ (-((n : ℝ) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2)) *
        (Real.Gamma (((n : ℝ) + b - 2) / 2) * Real.Gamma (((n : ℝ) + b - 1) / 2)) := by ring
    _ = (2 : ℝ) ^ (b - 2) * (2 : ℝ) ^ (1 - b) * (2 : ℝ) ^ ((n : ℝ) + b - 2) *
        (Real.pi ^ (-((n : ℝ) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2)) *
        (Real.Gamma ((n : ℝ) + b - 2) * (2 : ℝ) ^ (3 - (n : ℝ) - b) * Real.sqrt Real.pi) := by
          rw [hdup']
    _ = ((2 : ℝ) ^ (b - 2) * (2 : ℝ) ^ (1 - b) * (2 : ℝ) ^ ((n : ℝ) + b - 2) *
          (2 : ℝ) ^ (3 - (n : ℝ) - b)) *
        (Real.pi ^ (-((n : ℝ) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi) *
        Real.Gamma ((n : ℝ) + b - 2) := by ring
    _ = Real.Gamma ((n : ℝ) + b - 2) := by rw [htwo, hpi, one_mul, one_mul]

private theorem norm_joinLast_sq [NeZero n] (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    ‖joinLast n y' yₙ‖ ^ 2 = ‖y'‖ ^ 2 + yₙ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx n))]
  have hlast : ‖joinLast n y' yₙ (lastIdx n)‖ ^ 2 = yₙ ^ 2 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [hlast, add_comm]
  congr 1
  refine Finset.sum_bij (fun (i : Fin n) hi ↦
      ⟨i.val, by
        have hne : i ≠ lastIdx n := (Finset.mem_erase.mp hi).1
        have h1 := i.isLt
        have h2 : i.val ≠ n - 1 := fun h ↦ hne (by ext; rw [val_lastIdx]; exact h)
        omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ by ext; exact congrArg (Fin.val : Fin (n - 1) → ℕ) h)
    (fun j _ ↦ ⟨⟨j.val, by have := NeZero.pos n; have := j.isLt; omega⟩,
      Finset.mem_erase.mpr ⟨fun heq ↦ by
        have h := congrArg Fin.val heq; rw [val_lastIdx] at h; dsimp only at h
        have := j.isLt; omega, Finset.mem_univ _⟩, rfl⟩)
    fun i hi ↦ ?_
  have hne : i ≠ lastIdx n := (Finset.mem_erase.mp hi).1
  have hlt : i.val < n - 1 := by
    have h1 := i.isLt
    have h2 : i.val ≠ n - 1 := fun h ↦ hne (by ext; rw [val_lastIdx]; exact h)
    omega
  simp [joinLast_of_lt n y' yₙ hlt]

theorem norm_joinLast_zero [NeZero n] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖joinLast n 0 ρ‖ = ρ := by
  have hsq : ‖joinLast n 0 ρ‖ ^ 2 = ρ ^ 2 := by rw [norm_joinLast_sq]; simp
  nlinarith [norm_nonneg (joinLast n 0 ρ)]

private theorem norm_joinLast_zero_sub_sq [NeZero n] (ρ : ℝ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    ‖joinLast n 0 ρ - joinLast n y' yₙ‖ ^ 2 = ‖y'‖ ^ 2 + (ρ - yₙ) ^ 2 := by
  have hsub : joinLast n 0 ρ - joinLast n y' yₙ = joinLast n (-y') (ρ - yₙ) := by
    ext i
    by_cases hi : i.val < n - 1
    · simp [joinLast_of_lt n _ _ hi]
    · have hlast : i = lastIdx n := by
        ext; have := i.isLt; have := NeZero.pos n; rw [val_lastIdx]; omega
      subst hlast; simp
  rw [hsub, norm_joinLast_sq, norm_neg]

private theorem vertReflect_joinLast_eq [NeZero n]
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    vertReflect (joinLast n y' yₙ) = joinLast n y' (-yₙ) := by
  ext i
  by_cases hi : i.val < n - 1
  · have hne : i ≠ lastIdx n := fun h ↦ by
      have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; omega
    simp [vertReflect_apply, hne, joinLast_of_lt n _ _ hi]
  · have hlast : i = lastIdx n := by
      ext; have := i.isLt; have := NeZero.pos n; rw [val_lastIdx]; omega
    subst hlast; simp

private theorem measurableSet_upperHalfSpace [NeZero n] :
    MeasurableSet (upperHalfSpace n) := by
  rw [upperHalfSpace_def]
  exact (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx n)).continuous).measurableSet

/-- **Newton Shell Integral Identity** for the anisotropic Neumann Green's function $K_b(x,y)$:
if $u(y) = \phi(\|y\|)$ solves $u(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b h(\|y\|)\,dy$,
then for all $\rho > 0$,
$$\phi(\rho) = \frac{1}{n + b - 2}
  \int_0^\infty (\max(\rho, r))^{2 - n - b} r^{n + b - 1} h(r)\,dr.$$ -/
theorem radial_integral_eq_1d [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {φ h : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hh_cont : ContinuousOn h (Set.Ici 0)) (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hu_eq : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h ‖y‖)
        (upperHalfSpace n) volume ∧
      φ ‖x‖ = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h ‖y‖) :
    ∀ ρ > 0,
      IntegrableOn (fun r ↦ (max ρ r) ^ (2 - (n : ℝ) - b) * r ^ ((n : ℝ) + b - 1) * h r)
        (Set.Ioi 0) volume ∧
      φ ρ = ((n : ℝ) + b - 2)⁻¹ *
        ∫ r in Set.Ioi (0 : ℝ),
          (max ρ r) ^ (2 - (n : ℝ) - b) * r ^ ((n : ℝ) + b - 1) * h r := by
  have _ := hφ_cont
  intro ρ hρ
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  let x₀ : EuclideanSpace ℝ (Fin n) := joinLast n 0 ρ
  have hx₀ : x₀ ∈ upperHalfSpace n := by rw [mem_upperHalfSpace_iff]; simp [x₀, hρ]
  have hx₀_norm : ‖x₀‖ = ρ := norm_joinLast_zero hρ.le
  obtain ⟨hint_u, heq_u⟩ := hu_eq x₀ hx₀
  rw [hx₀_norm] at heq_u
  let h' : ℝ → ℝ := (Ici (0 : ℝ)).indicator h
  have hh'_meas : Measurable h' := measurable_indicator_Ici_of_continuousOn hh_cont
  have hh'_eq : ∀ r ≥ 0, h' r = h r := fun r hr ↦ Set.indicator_of_mem hr h
  have hU_meas : MeasurableSet (upperHalfSpace n) := measurableSet_upperHalfSpace
  have hF_nn : 0 ≤ᵐ[volume.restrict (upperHalfSpace n)]
      fun y ↦ greenKernelK b x₀ y * y (lastIdx n) ^ b * h ‖y‖ := by
    filter_upwards [ae_restrict_mem hU_meas] with y hy
    have hyₙ : 0 < y (lastIdx n) := mem_upperHalfSpace_iff.mp hy
    exact mul_nonneg
      (mul_nonneg (greenKernelK_nonneg hn hb x₀ y) (Real.rpow_nonneg hyₙ.le _))
      (hh_nonneg ‖y‖ (norm_nonneg y))
  have hφ_ofReal : ENNReal.ofReal (φ ρ) =
      ∫⁻ y in upperHalfSpace n,
        ENNReal.ofReal (greenKernelK b x₀ y * y (lastIdx n) ^ b * h ‖y‖) := by
    rw [heq_u, ofReal_integral_eq_lintegral_ofReal hint_u hF_nn]
  -- Step 1: Split upperHalfSpace n ≃ ℝ^{n-1} × (0, ∞) via joinLastMeasurableEquiv
  have hpreimg : joinLastMeasurableEquiv n ⁻¹' upperHalfSpace n =
      (univ : Set (EuclideanSpace ℝ (Fin (n - 1)))) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨y', yₙ⟩; simp [mem_upperHalfSpace_iff]
  have hsplit :
      (∫⁻ y in upperHalfSpace n,
        ENNReal.ofReal (greenKernelK b x₀ y * y (lastIdx n) ^ b * h ‖y‖)) =
      ∫⁻ yₙ in Ioi (0 : ℝ), ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ENNReal.ofReal (greenKernelK b x₀ (joinLast n y' yₙ) * yₙ ^ b *
          h' (Real.sqrt (‖y'‖ ^ 2 + yₙ ^ 2))) := by
    have hmp := (measurePreserving_joinLastMeasurableEquiv n).restrict_preimage_emb
      (joinLastMeasurableEquiv n).measurableEmbedding (upperHalfSpace n)
    rw [← hmp.lintegral_comp_emb (joinLastMeasurableEquiv n).measurableEmbedding,
      hpreimg, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hmeas_prod : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        ENNReal.ofReal (greenKernelK b x₀ (joinLast n p.1 p.2) * p.2 ^ b *
          h' (Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hK_meas : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
          greenKernelK b x₀ (joinLast n p.1 p.2) := by
        have hjoin : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
            joinLast n p.1 p.2 := by
          have h := (joinLastMeasurableEquiv n).measurable
          have heq : (joinLastMeasurableEquiv n :
              EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin n)) =
              fun p ↦ joinLast n p.1 p.2 := funext fun p ↦ joinLastMeasurableEquiv_apply n p
          rwa [heq] at h
        have hvert : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
            vertReflect (joinLast n p.1 p.2) := by
          have hneg : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ (p.1, -p.2) :=
            measurable_fst.prodMk measurable_snd.neg
          have hcomp : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
              joinLast n p.1 (-p.2) := hjoin.comp hneg
          simpa only [vertReflect_joinLast_eq] using hcomp
        have hF : Measurable fun q : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) × ℝ ↦
            (‖x₀ - joinLast n q.1.1 q.1.2‖ ^ 2 * (1 - q.2) +
              ‖x₀ - vertReflect (joinLast n q.1.1 q.1.2)‖ ^ 2 * q.2) ^
                (-(((n : ℝ) + b - 2) / 2)) * (q.2 * (1 - q.2)) ^ (b / 2 - 1) := by
          have h1 : Measurable fun q : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) × ℝ ↦
              ‖x₀ - joinLast n q.1.1 q.1.2‖ ^ 2 * (1 - q.2) +
                ‖x₀ - vertReflect (joinLast n q.1.1 q.1.2)‖ ^ 2 * q.2 :=
            ((((measurable_const.sub (hjoin.comp measurable_fst)).norm.pow_const 2).mul
                (measurable_const.sub measurable_snd)).add
              (((measurable_const.sub (hvert.comp measurable_fst)).norm.pow_const 2).mul
                measurable_snd))
          exact (h1.pow_const _).mul
            ((measurable_snd.mul (measurable_const.sub measurable_snd)).pow_const _)
        have hsm := (hF.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Ioo (0 : ℝ) 1))).const_mul (greenConstD n b)
        simpa only [greenKernelK_def] using hsm.measurable
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ p.2 ^ b := by fun_prop
      have h3 : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
          h' (Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)) :=
        hh'_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))
      exact (hK_meas.mul h2).mul h3
    have hcongr_prod :
        (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
          ENNReal.ofReal (greenKernelK b x₀ (joinLastMeasurableEquiv n p) *
            (joinLastMeasurableEquiv n p) (lastIdx n) ^ b *
            h ‖joinLastMeasurableEquiv n p‖)) =
        (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
          ENNReal.ofReal (greenKernelK b x₀ (joinLast n p.1 p.2) * p.2 ^ b *
            h' (Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)))) := by
      funext ⟨y', yₙ⟩
      have hnorm : ‖joinLast n y' yₙ‖ = Real.sqrt (‖y'‖ ^ 2 + yₙ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_joinLast_sq]
      simp [hnorm, hh'_eq _ (Real.sqrt_nonneg _)]
    rw [hcongr_prod, lintegral_prod_symm _ hmeas_prod.aemeasurable]
  -- Step 2: Express K_b(x₀, (y', yₙ)) in terms of s = ‖y'‖ and integrate radially in ℝ^{n-1}
  let Krad : ℝ → ℝ → ℝ≥0∞ := fun yₙ s ↦
    ENNReal.ofReal (greenConstD n b) *
      ∫⁻ τ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((s ^ 2 + yₙ ^ 2 + ρ ^ 2 - 2 * ρ * yₙ * (1 - 2 * τ)) ^
          (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1))
  have hKrad_eq : ∀ yₙ > 0, ∀ y' : EuclideanSpace ℝ (Fin (n - 1)), y' ≠ 0 →
      ENNReal.ofReal (greenKernelK b x₀ (joinLast n y' yₙ)) = Krad yₙ ‖y'‖ := by
    intro yₙ hyₙ y' hy'
    have hdist_pos : 0 < ‖y'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy')
    rw [greenKernelK_def, ENNReal.ofReal_mul (greenConstD_pos hn hb).le]
    dsimp only [Krad]; congr 1
    have hcongr_τ : ∀ τ ∈ Ioo (0 : ℝ) 1,
        (‖x₀ - joinLast n y' yₙ‖ ^ 2 * (1 - τ) +
          ‖x₀ - vertReflect (joinLast n y' yₙ)‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (τ * (1 - τ)) ^ (b / 2 - 1) =
        (‖y'‖ ^ 2 + yₙ ^ 2 + ρ ^ 2 - 2 * ρ * yₙ * (1 - 2 * τ)) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (τ * (1 - τ)) ^ (b / 2 - 1) := by
      intro τ _
      rw [vertReflect_joinLast_eq, norm_joinLast_zero_sub_sq, norm_joinLast_zero_sub_sq]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_τ]
    have hlin_ge : ∀ τ ∈ Ioo (0 : ℝ) 1,
        ‖y'‖ ^ 2 ≤ ‖y'‖ ^ 2 + yₙ ^ 2 + ρ ^ 2 - 2 * ρ * yₙ * (1 - 2 * τ) := by
      intro τ hτ
      have h1 : 1 - 2 * τ ≤ 1 := by linarith [hτ.1]
      nlinarith [sq_nonneg (ρ - yₙ), mul_pos hρ hyₙ]
    have hint_τ : IntegrableOn
        (fun τ : ℝ ↦ (‖y'‖ ^ 2 + yₙ ^ 2 + ρ ^ 2 - 2 * ρ * yₙ * (1 - 2 * τ)) ^
          (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)) (Ioo 0 1) volume := by
      have hbeta : IntegrableOn (fun τ : ℝ ↦ τ ^ (b / 2 - 1) * (1 - τ) ^ (b / 2 - 1))
          (Ioo 0 1) volume :=
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
      refine (hbeta.const_mul ((‖y'‖ ^ 2) ^ (-(((n : ℝ) + b - 2) / 2)))).mono'
        (ContinuousOn.aestronglyMeasurable (fun τ hτ ↦ by
          have hpos : 0 < ‖y'‖ ^ 2 + yₙ ^ 2 + ρ ^ 2 - 2 * ρ * yₙ * (1 - 2 * τ) :=
            lt_of_lt_of_le hdist_pos (hlin_ge τ hτ)
          exact (((continuousAt_const.sub
              (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul
                continuousAt_id)))).rpow_const (Or.inl hpos.ne')).mul
            ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
              (Or.inl (mul_pos hτ.1 (sub_pos.mpr hτ.2)).ne'))).continuousWithinAt)
          measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hpos : 0 < ‖y'‖ ^ 2 + yₙ ^ 2 + ρ ^ 2 - 2 * ρ * yₙ * (1 - 2 * τ) :=
        lt_of_lt_of_le hdist_pos (hlin_ge τ hτ)
      have hnn : 0 ≤ (‖y'‖ ^ 2 + yₙ ^ 2 + ρ ^ 2 - 2 * ρ * yₙ * (1 - 2 * τ)) ^
            (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1) :=
        mul_nonneg (Real.rpow_nonneg hpos.le _)
          (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _)
      rw [Real.norm_of_nonneg hnn, Real.mul_rpow hτ.1.le (sub_nonneg.mpr hτ.2.le)]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (Real.rpow_nonneg hτ.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
      rw [Real.rpow_neg hpos.le, Real.rpow_neg hdist_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hdist_pos _)
        (Real.rpow_le_rpow hdist_pos.le (hlin_ge τ hτ) (by linarith))
    refine ofReal_integral_eq_lintegral_ofReal hint_τ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hdist_pos (hlin_ge τ hτ)).le _)
      (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _)
  have hKrad_meas : Measurable (Function.uncurry Krad) := by
    refine measurable_const.mul ?_
    have hinner_m : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal ((q.1.2 ^ 2 + q.1.1 ^ 2 + ρ ^ 2 - 2 * ρ * q.1.1 * (1 - 2 * q.2)) ^
          (-(((n : ℝ) + b - 2) / 2)) * (q.2 * (1 - q.2)) ^ (b / 2 - 1)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable fun q : (ℝ × ℝ) × ℝ ↦
          (q.1.2 ^ 2 + q.1.1 ^ 2 + ρ ^ 2 - 2 * ρ * q.1.1 * (1 - 2 * q.2)) ^
            (-(((n : ℝ) + b - 2) / 2)) := by fun_prop
      have h2 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (q.2 * (1 - q.2)) ^ (b / 2 - 1) := by fun_prop
      exact h1.mul h2
    exact hinner_m.lintegral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))
  let ω := 2 * Real.pi ^ (((n - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n - 1 : ℕ) : ℝ) / 2)
  have hω_pos : 0 < ω := by
    have : 0 < Real.Gamma (((n - 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by
      have : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
      linarith)
    positivity
  have hradial :
      (∫⁻ yₙ in Ioi (0 : ℝ), ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ENNReal.ofReal (greenKernelK b x₀ (joinLast n y' yₙ) * yₙ ^ b *
          h' (Real.sqrt (‖y'‖ ^ 2 + yₙ ^ 2)))) =
      ENNReal.ofReal ω *
        ∫⁻ yₙ in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (n - 2)) *
            (Krad yₙ s * ENNReal.ofReal (yₙ ^ b * h' (Real.sqrt (s ^ 2 + yₙ ^ 2)))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun yₙ hyₙ ↦ ?_
    have hae_ne : ∀ᵐ y' : EuclideanSpace ℝ (Fin (n - 1)) ∂volume, y' ≠ 0 := by
      have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
      rw [ae_iff]; simp
    have hcongr_y' :
        (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
          ENNReal.ofReal (greenKernelK b x₀ (joinLast n y' yₙ) * yₙ ^ b *
            h' (Real.sqrt (‖y'‖ ^ 2 + yₙ ^ 2)))) =ᵐ[volume]
        (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
          Krad yₙ ‖y'‖ * ENNReal.ofReal (yₙ ^ b * h' (Real.sqrt (‖y'‖ ^ 2 + yₙ ^ 2)))) := by
      filter_upwards [hae_ne] with y' hy'
      rw [mul_assoc, ENNReal.ofReal_mul (greenKernelK_nonneg hn hb x₀ _),
        hKrad_eq yₙ hyₙ y' hy']
    rw [lintegral_congr_ae hcongr_y']
    have hf_meas : Measurable fun s : ℝ ↦
        Krad yₙ s * ENNReal.ofReal (yₙ ^ b * h' (Real.sqrt (s ^ 2 + yₙ ^ 2))) := by
      refine (hKrad_meas.comp (measurable_const.prodMk measurable_id)).mul ?_
      refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
      exact hh'_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))
    have hrad := lintegral_fun_norm_euclidean (k := n - 1) (by omega) hf_meas
    have hsub2 : n - 1 - 1 = n - 2 := by omega
    simpa only [hsub2, ω] using hrad
  -- Step 3: Apply 2D polar coordinates (yₙ, s) = (r cos θ, r sin θ) and evaluate (θ, τ)-integral
  have hF2_meas : Measurable (Function.uncurry fun yₙ s : ℝ ↦
      ENNReal.ofReal (s ^ (n - 2)) *
        (Krad yₙ s * ENNReal.ofReal (yₙ ^ b * h' (Real.sqrt (s ^ 2 + yₙ ^ 2))))) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (n - 2)) :=
      ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)
    have h3 : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 ^ b * h' (Real.sqrt (p.2 ^ 2 + p.1 ^ 2))) :=
      ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).mul
        (hh'_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))))
    exact h1.mul (hKrad_meas.mul h3)
  have hpolar := lintegral_firstQuadrant_polar hF2_meas
  have hfinal_lint :
      ENNReal.ofReal (φ ρ) =
        ENNReal.ofReal (((n : ℝ) + b - 2)⁻¹) *
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal ((max ρ r) ^ (2 - (n : ℝ) - b) * r ^ ((n : ℝ) + b - 1) * h r) := by
    rw [hφ_ofReal, hsplit, hradial, hpolar, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae_ne : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ≠ ρ := by
      rw [ae_iff]; exact measure_mono_null (fun r hr ↦ by simpa using hr) (measure_singleton ρ)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with r hr hne
    have hr0 : 0 < r := hr
    have hpull_r :
        ENNReal.ofReal ω *
          ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal r *
              (ENNReal.ofReal ((r * Real.sin θ) ^ (n - 2)) *
                (Krad (r * Real.cos θ) (r * Real.sin θ) *
                  ENNReal.ofReal ((r * Real.cos θ) ^ b *
                    h' (Real.sqrt ((r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2))))) =
        ENNReal.ofReal (r ^ ((n : ℝ) + b - 1) * h r) *
          (ENNReal.ofReal (greenConstD n b * ω) *
            ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ∫⁻ τ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal
                ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ)) ^
                  (-(((n : ℝ) + b - 2) / 2)) *
                  (τ * (1 - τ)) ^ (b / 2 - 1) * (Real.sin θ) ^ (n - 2) * (Real.cos θ) ^ b)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hsin : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hcos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsq : (r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
      have hsqrt : Real.sqrt ((r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2) = r := by
        rw [hsq, Real.sqrt_sq hr0.le]
      dsimp only [Krad]
      rw [hsqrt, hh'_eq r hr0.le]
      have hlhs_pull :
          ENNReal.ofReal ω *
            (ENNReal.ofReal r *
              (ENNReal.ofReal ((r * Real.sin θ) ^ (n - 2)) *
                (ENNReal.ofReal (greenConstD n b) *
                  (∫⁻ τ in Ioo (0 : ℝ) 1,
                    ENNReal.ofReal
                      (((r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 + ρ ^ 2 -
                          2 * ρ * (r * Real.cos θ) * (1 - 2 * τ)) ^
                        (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1))) *
                  ENNReal.ofReal ((r * Real.cos θ) ^ b * h r)))) =
          ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ω * ENNReal.ofReal r *
              ENNReal.ofReal ((r * Real.sin θ) ^ (n - 2)) *
              ENNReal.ofReal (greenConstD n b) *
              ENNReal.ofReal ((r * Real.cos θ) ^ b * h r) *
              ENNReal.ofReal
                (((r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 + ρ ^ 2 -
                    2 * ρ * (r * Real.cos θ) * (1 - 2 * τ)) ^
                  (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring
      have hrhs_pull :
          ENNReal.ofReal (r ^ ((n : ℝ) + b - 1) * h r) *
            (ENNReal.ofReal (greenConstD n b * ω) *
              ∫⁻ τ in Ioo (0 : ℝ) 1,
                ENNReal.ofReal
                  ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ)) ^
                    (-(((n : ℝ) + b - 2) / 2)) *
                    (τ * (1 - τ)) ^ (b / 2 - 1) * (Real.sin θ) ^ (n - 2) * (Real.cos θ) ^ b)) =
          ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r ^ ((n : ℝ) + b - 1) * h r) *
              ENNReal.ofReal (greenConstD n b * ω) *
              ENNReal.ofReal
                ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ)) ^
                  (-(((n : ℝ) + b - 2) / 2)) *
                  (τ * (1 - τ)) ^ (b / 2 - 1) * (Real.sin θ) ^ (n - 2) * (Real.cos θ) ^ b) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring
      rw [hlhs_pull, hrhs_pull]
      refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      have hD_pos := greenConstD_pos hn hb
      have hhr : 0 ≤ h r := hh_nonneg r hr0.le
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hsq, mul_pow, Real.mul_rpow hr0.le hcos.le]
      have hr_comb : r * r ^ (n - 2) * r ^ b = r ^ ((n : ℝ) + b - 1) := by
        nth_rw 1 [← Real.rpow_one r]
        rw [← Real.rpow_natCast r (n - 2), ← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 1
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
      have harg : r ^ 2 + ρ ^ 2 - 2 * ρ * (r * Real.cos θ) * (1 - 2 * τ) =
          ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ) := by ring
      rw [harg]
      calc ω * r * (r ^ (n - 2) * Real.sin θ ^ (n - 2)) * greenConstD n b *
            (r ^ b * Real.cos θ ^ b * h r) *
            ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ)) ^
              (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1))
          = (r * r ^ (n - 2) * r ^ b) * h r * (greenConstD n b * ω) *
            ((ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ * (1 - 2 * τ)) ^
              (-(((n : ℝ) + b - 2) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1) *
              Real.sin θ ^ (n - 2) * Real.cos θ ^ b) := by ring
        _ = _ := by rw [hr_comb]
    have hM_pos : 0 < max ρ r := lt_max_of_lt_left hρ
    have hnb2_p : 0 < ((n : ℝ) + b - 2)⁻¹ := inv_pos.mpr (by linarith)
    rw [hpull_r, lintegral_theta_tau_kernel hn hb hρ hr0 hne,
      ← ENNReal.ofReal_mul (by have := hh_nonneg r hr0.le; positivity),
      ← ENNReal.ofReal_mul hnb2_p.le]
    congr 1; ring
  -- Step 4: Extract IntegrableOn and Bochner integral equality from hfinal_lint
  have hnb2_pos : 0 < ((n : ℝ) + b - 2)⁻¹ := inv_pos.mpr (by linarith)
  have hlint_lt_top :
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal ((max ρ r) ^ (2 - (n : ℝ) - b) * r ^ ((n : ℝ) + b - 1) * h r)) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hnb2_pos).ne'] at hfinal_lint
    exact ENNReal.ofReal_ne_top hfinal_lint
  have h1d_cont : ContinuousOn
      (fun r : ℝ ↦ (max ρ r) ^ (2 - (n : ℝ) - b) * r ^ ((n : ℝ) + b - 1) * h r) (Ioi 0) := by
    intro r hr
    have hM : 0 < max ρ r := lt_max_of_lt_left hρ
    have hc1 : ContinuousAt (fun t : ℝ ↦ (max ρ t) ^ (2 - (n : ℝ) - b) * t ^ ((n : ℝ) + b - 1)) r :=
      ContinuousAt.mul
        ((continuousAt_const.max continuousAt_id).rpow_const (Or.inl hM.ne'))
        (continuousAt_id.rpow_const (Or.inl hr.out.ne'))
    exact hc1.continuousWithinAt.mul ((hh_cont r (le_of_lt hr)).mono Ioi_subset_Ici_self)
  have h1d_nn : ∀ r ∈ Ioi (0 : ℝ),
      0 ≤ (max ρ r) ^ (2 - (n : ℝ) - b) * r ^ ((n : ℝ) + b - 1) * h r := fun r hr ↦ by
    have hM : 0 < max ρ r := lt_max_of_lt_left hρ
    have hhr : 0 ≤ h r := hh_nonneg r hr.out.le
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hr.out.le _)) hhr
  have h1d_int : IntegrableOn
      (fun r : ℝ ↦ (max ρ r) ^ (2 - (n : ℝ) - b) * r ^ ((n : ℝ) + b - 1) * h r)
      (Ioi 0) volume := by
    refine ⟨h1d_cont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi h1d_nn)]
    exact hlint_lt_top
  refine ⟨h1d_int, ?_⟩
  have hφ_nn : 0 ≤ φ ρ := by
    rw [heq_u]
    exact setIntegral_nonneg hU_meas fun y hy ↦
      mul_nonneg (mul_nonneg (greenKernelK_nonneg hn hb x₀ y)
        (Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy).le _))
        (hh_nonneg ‖y‖ (norm_nonneg y))
  have hint_nn : 0 ≤ ∫ r in Ioi (0 : ℝ),
      (max ρ r) ^ (2 - (n : ℝ) - b) * r ^ ((n : ℝ) + b - 1) * h r :=
    setIntegral_nonneg measurableSet_Ioi h1d_nn
  rw [← ofReal_integral_eq_lintegral_ofReal h1d_int
      (ae_restrict_of_forall_mem measurableSet_Ioi h1d_nn),
    ← ENNReal.ofReal_mul hnb2_pos.le] at hfinal_lint
  exact (ENNReal.ofReal_eq_ofReal_iff hφ_nn (mul_nonneg hnb2_pos.le hint_nn)).mp hfinal_lint

end Papers.arxiv_2107_03902
