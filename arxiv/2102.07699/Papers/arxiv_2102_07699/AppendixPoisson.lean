module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07699.BrownianExitBridge
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Sector Poisson Integration and Planar Brownian Exit Densities

This module establishes the disk–sector conformal pullback, sector Poisson integral
representation, kernel integrability, and planar Brownian exit densities on sectors and the upper
half-plane from Michelen and Sahasrabudhe (`arXiv:2102.07699`, *Discrete Analysis* 2022:13),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_07699.lem_poisson_integration_sector` — sector Poisson integral
  representation for harmonic functions on $S(0, \delta)$ with logarithmic growth at $0$ and
  $\infty$.
* `Papers.arxiv_2102_07699.sectorKernels_nonneg_and_integrable` — non-negativity and
  integrability on $(0, \infty)$ of `poissonSectorKernel` and `poissonSectorUpperKernel`.
* `Papers.arxiv_2102_07699.cor_poisson_sector` — planar Brownian exit expectation and ray exit
  densities on $S(0, \delta)$ for $\delta \in (0, \pi]$.
* `Papers.arxiv_2102_07699.fact_UHP` — planar Brownian exit expectation and interval exit
  density on the upper half-plane $\mathbb{H}$.

## Source correspondence

Formalizes Fact 26, Corollary 27, and Lemma 28 (Appendix A) of Michelen and Sahasrabudhe,
*Anti-concentration of random variables from zero-free regions*, `arXiv:2102.07699`
(*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Real Topology

namespace Papers.arxiv_2102_07699

/-! ### Disk–Sector Conformal Pullback, Sector Poisson Integration, and Exit Densities -/

private def cayley (w : ℂ) : ℂ := (w - Complex.I) / (w + Complex.I)
private def diskToSector (δ : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) * ((1 + ζ) / (1 - ζ)) ^ ((δ / Real.pi : ℝ) : ℂ)
private def sectorToUHP (δ : ℝ) (z : ℂ) : ℂ :=
  Complex.I * (Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * z) ^ ((Real.pi / δ : ℝ) : ℂ)
private def sectorToDisk (δ : ℝ) (z : ℂ) : ℂ := cayley (sectorToUHP δ z)

private lemma cayley_props {w : ℂ} (hw : 0 ≤ w.im) :
    w + Complex.I ≠ 0 ∧ (1 + cayley w) / (1 - cayley w) = -Complex.I * w ∧
      (0 < w.im → cayley w ∈ Metric.ball 0 1) := by
  have hne : w + Complex.I ≠ 0 :=
    fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
  refine ⟨hne, ?_, fun hpos ↦ ?_⟩
  · dsimp only [cayley]
    rw [show 1 - (w - Complex.I) / (w + Complex.I) = 2 * Complex.I / (w + Complex.I) by
        field_simp [hne]; ring,
      show 1 + (w - Complex.I) / (w + Complex.I) = 2 * w / (w + Complex.I) by
        field_simp [hne]; ring,
      div_div_div_cancel_right₀ hne, mul_div_mul_left w Complex.I two_ne_zero, div_I]; ring
  · rw [Metric.mem_ball, dist_zero_right, cayley, norm_div, div_lt_one (norm_pos_iff.mpr hne),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im]; nlinarith

private lemma cayley_ofReal_eq_circleMap (x : ℝ) :
    cayley (x : ℂ) = circleMap 0 1 (Real.pi + 2 * Real.arctan x) ∧
      cayley (x : ℂ) ∈ Metric.sphere 0 1 ∧
      (x ≠ 0 → cayley (x : ℂ) ≠ 1 ∧ cayley (x : ℂ) ≠ -1) := by
  set θ := Real.arctan x; have hcos : 0 < Real.cos θ := Real.cos_arctan_pos x
  have htan : Real.sin θ = x * Real.cos θ :=
    (div_eq_iff hcos.ne').mp (Real.tan_eq_sin_div_cos θ ▸ Real.tan_arctan x)
  have hden : (x : ℂ) + Complex.I ≠ 0 := (cayley_props (by simp)).1
  have hcm : cayley (x : ℂ) = circleMap 0 1 (Real.pi + 2 * θ) := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, cayley, div_eq_iff hden]
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sub_zero, zero_sub, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, add_zero,
      zero_add, mul_one, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rw [Real.cos_two_mul, Real.sin_two_mul]; linear_combination -2 * Real.cos θ * htan
    · rw [Real.cos_two_mul', Real.sin_two_mul]
      linear_combination Real.sin_sq_add_cos_sq θ - 2 * Real.sin θ * htan
  refine ⟨hcm, by rw [hcm, Metric.mem_sphere, dist_zero_right, norm_circleMap_zero, abs_one],
    fun hx0 ↦ ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩⟩
  · have := congrArg Complex.im ((div_eq_one_iff_eq hden).mp h1); simp at this; norm_num at this
  · have := congrArg Complex.re ((div_eq_iff hden).mp hm1); simp at this; exact hx0 (by linarith)

private lemma poissonKernel_cayley_ofReal {w : ℂ} (hw : 0 < w.im) (x : ℝ) :
    poissonKernel 0 (cayley w) (cayley (x : ℂ)) = w.im * (1 + x ^ 2) / ‖w - (x : ℂ)‖ ^ 2 := by
  have hw_den : w + Complex.I ≠ 0 := (cayley_props hw.le).1
  have hx_den : (x : ℂ) + Complex.I ≠ 0 := (cayley_props (by simp)).1
  have hwx_ne : w - (x : ℂ) ≠ 0 :=
    fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
  have hp1 : 0 < ‖w + Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_den)
  have h1_sub : 1 - ‖cayley w‖ ^ 2 = 4 * w.im / ‖w + Complex.I‖ ^ 2 := by
    rw [cayley, norm_div, div_pow, one_sub_div hp1.ne']; congr 1
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im]; ring
  have hdiff_sq : ‖cayley (x : ℂ) - cayley w‖ ^ 2 =
      4 * ‖w - (x : ℂ)‖ ^ 2 / ((1 + x ^ 2) * ‖w + Complex.I‖ ^ 2) := by
    rw [show cayley (x : ℂ) - cayley w =
        2 * Complex.I * ((x : ℂ) - w) / (((x : ℂ) + Complex.I) * (w + Complex.I)) by
        dsimp [cayley]; field_simp [hx_den, hw_den]; ring,
      norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_sub_rev, div_pow, mul_pow, mul_pow,
      show ‖(x : ℂ) + Complex.I‖ ^ 2 = 1 + x ^ 2 by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring]; norm_num
  rw [poissonKernel_def, sub_zero, sub_zero,
    (by simpa [Metric.mem_sphere, dist_zero_right] using (cayley_ofReal_eq_circleMap x).2.1 :
      ‖cayley (x : ℂ)‖ = 1), one_pow, h1_sub, hdiff_sq]
  field_simp [hp1.ne', (by positivity : 0 < 1 + x ^ 2).ne',
    (sq_pos_of_pos (norm_pos_iff.mpr hwx_ne)).ne']

private lemma diskToSector_props {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi)
    {ζ : ℂ} (hζ_le : ‖ζ‖ ≤ 1) (hζ1 : ζ ≠ 1) (hζm1 : ζ ≠ -1) :
    AnalyticAt ℂ (diskToSector δ) ζ ∧ diskToSector δ ζ ∈ sector 0 δ ∧
      ‖diskToSector δ ζ‖ = (‖1 + ζ‖ / ‖1 - ζ‖) ^ (δ / Real.pi) ∧
      sectorToDisk δ (diskToSector δ ζ) = ζ ∧
      (‖ζ‖ < 1 → diskToSector δ ζ ∈ interior (sector 0 δ)) := by
  have h1m : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have h1p : 1 + ζ ≠ 0 := fun h0 ↦ hζm1 (eq_neg_of_add_eq_zero_right h0)
  set q : ℂ := (1 + ζ) / (1 - ζ)
  have hq_re_im : q.re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 ∧ q.im = 2 * ζ.im / ‖1 - ζ‖ ^ 2 := by
    have hd : 0 < ‖1 - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1m)
    rw [show q = (1 + ζ) * starRingEnd ℂ (1 - ζ) / ((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) by
        dsimp [q]; rw [div_eq_div_iff h1m (Complex.ofReal_ne_zero.mpr hd.ne'),
          ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring, div_eq_mul_inv]
    have hnorm_ζ : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    constructor <;> simp only [map_sub, map_one, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, zero_add, zero_sub, neg_neg, ← Complex.ofReal_inv,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    · linear_combination -hnorm_ζ * (‖1 - ζ‖ ^ 2)⁻¹
    · ring
  have hslit : q ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; rcases lt_or_eq_of_le hζ_le with hlt | heq
    · exact Or.inl (hq_re_im.1 ▸ div_pos (by nlinarith [norm_nonneg ζ])
        (sq_pos_of_pos (norm_pos_iff.mpr h1m)))
    · refine Or.inr (hq_re_im.2 ▸ div_ne_zero (mul_ne_zero two_ne_zero fun him0 ↦ ?_)
        (sq_pos_of_pos (norm_pos_iff.mpr h1m)).ne')
      have hre_sq : ζ.re ^ 2 = 1 := by
        have h := Complex.normSq_eq_norm_sq ζ; rw [heq, one_pow, Complex.normSq_apply, him0] at h
        linarith
      rcases sq_eq_one_iff.mp hre_sq with h1 | hm1 <;>
        [exact hζ1 (Complex.ext h1 him0); exact hζm1 (Complex.ext hm1 (by simpa using him0))]
  have harg_q : |Complex.arg q| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr
      (hq_re_im.1 ▸ div_nonneg (by nlinarith [norm_nonneg ζ]) (sq_nonneg _))
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr (div_ne_zero h1p h1m)
  set θ_d : ℝ := δ / 2 + (δ / Real.pi) * Complex.arg q
  have hd_eq : diskToSector δ ζ =
      ((‖q‖ ^ (δ / Real.pi) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ)) := by
    dsimp [diskToSector]
    change Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) * q ^ ((δ / Real.pi : ℝ) : ℂ) = _
    nth_rw 1 [(Complex.norm_mul_exp_arg_mul_I q).symm]
    rw [polar_cpow_eq hq_pos (Complex.neg_pi_lt_arg q) (Complex.arg_le_pi q), ← mul_assoc,
      mul_comm (Complex.exp _) ((‖q‖ ^ (δ / Real.pi) : ℝ) : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; simp only [θ_d]; push_cast; ring
  have hδπ_pos : 0 < δ / Real.pi := div_pos hδ0 Real.pi_pos
  have heq_half : (δ / Real.pi) * (Real.pi / 2) = δ / 2 := by field_simp [Real.pi_ne_zero]
  obtain ⟨h1, h2⟩ := abs_le.mp harg_q
  have := mul_le_mul_of_nonneg_left h1 hδπ_pos.le; have := mul_le_mul_of_nonneg_left h2 hδπ_pos.le
  obtain ⟨hnorm_d, harg_d⟩ := norm_and_arg_polar (θ := θ_d)
    (Real.rpow_pos_of_pos hq_pos (δ / Real.pi))
    (by simp [θ_d]; linarith [Real.pi_pos]) (by simp [θ_d]; linarith)
  rw [← hd_eq] at hnorm_d harg_d
  have hsuhp_d : sectorToUHP δ (diskToSector δ ζ) = Complex.I * q := by
    dsimp [sectorToUHP, diskToSector]
    rw [← mul_assoc, ← Complex.exp_add, show -Complex.I * ((δ / 2 : ℝ) : ℂ) +
        Complex.I * ((δ / 2 : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
    change Complex.I * (q ^ ((δ / Real.pi : ℝ) : ℂ)) ^ ((Real.pi / δ : ℝ) : ℂ) = _
    nth_rw 1 [(Complex.norm_mul_exp_arg_mul_I q).symm]
    rw [polar_cpow_eq hq_pos (Complex.neg_pi_lt_arg q) (Complex.arg_le_pi q),
      polar_cpow_eq (Real.rpow_pos_of_pos hq_pos (δ / Real.pi))
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      ← Real.rpow_mul hq_pos.le,
      show (δ / Real.pi) * (Real.pi / δ) = 1 by field_simp [hδ0.ne', Real.pi_ne_zero],
      Real.rpow_one, show (Real.pi / δ * (δ / Real.pi * Complex.arg q) : ℝ) = Complex.arg q by
        field_simp [hδ0.ne', Real.pi_ne_zero],
      Complex.norm_mul_exp_arg_mul_I q]
  have hinv_disk : sectorToDisk δ (diskToSector δ ζ) = ζ := by
    dsimp [sectorToDisk, cayley]; rw [hsuhp_d]; dsimp [q]
    field_simp [Complex.I_ne_zero, h1m]; ring
  refine ⟨analyticAt_const.mul (((analyticAt_const.add analyticAt_id).div
      (analyticAt_const.sub analyticAt_id) h1m).cpow analyticAt_const hslit),
    mem_sector_iff.mpr ⟨norm_pos_iff.mp (by rw [hnorm_d]; positivity),
      by simp [θ_d] at harg_d; linarith, by simp [θ_d] at harg_d; linarith⟩,
    by rw [hnorm_d, norm_div], hinv_disk, fun hlt ↦ ?_⟩
  obtain ⟨h1', h2'⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl
    (hq_re_im.1 ▸ div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_pos (norm_pos_iff.mpr h1m)))))
  have := mul_lt_mul_of_pos_left h1' hδπ_pos; have := mul_lt_mul_of_pos_left h2' hδπ_pos
  rw [interior_sector_zero_eq hδπ]
  exact ⟨norm_pos_iff.mp (by rw [hnorm_d]; positivity),
    by rw [harg_d]; simp [θ_d]; linarith, by rw [harg_d]; simp [θ_d]; linarith⟩

private lemma sectorToDisk_props {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi)
    {z : ℂ} (hz : z ∈ sector 0 δ) :
    let g : ℝ := Real.pi / δ
    AnalyticAt ℂ (sectorToDisk δ) z ∧
      sectorToUHP δ z = ((‖z‖ ^ g : ℝ) : ℂ) * Complex.exp (((g * Complex.arg z : ℝ) : ℂ) *
        Complex.I) ∧
      0 ≤ (sectorToUHP δ z).im ∧ diskToSector δ (sectorToDisk δ z) = z ∧
      (z ∈ interior (sector 0 δ) →
        sectorToUHP δ z = z ^ (g : ℂ) ∧ 0 < (sectorToUHP δ z).im ∧
          sectorToDisk δ z ∈ Metric.ball 0 1) ∧
      (z ∉ interior (sector 0 δ) →
        sectorToDisk δ z ∈ Metric.sphere 0 1 ∧ sectorToDisk δ z ≠ 1 ∧ sectorToDisk δ z ≠ -1) := by
  intro g; obtain ⟨hz_ne, ha0, haδ⟩ := mem_sector_iff.mp hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne; have hg_pos : 0 < g := div_pos Real.pi_pos hδ0
  set θ := Complex.arg z - δ / 2
  have hrot : Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * z =
      (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [show -Complex.I * ((δ / 2 : ℝ) : ℂ) = Complex.I * ((-δ / 2 : ℝ) : ℂ) by push_cast; ring,
      rot_norm_mul_exp_arg, show Complex.arg z + -δ / 2 = θ by ring]
  have hslit_rot := rot_neg_half_slit hz_ne hδ0 hδπ ha0 haδ
  have hI_eq : (Complex.I : ℂ) = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hsuhp_eq : sectorToUHP δ z =
      ((‖z‖ ^ g : ℝ) : ℂ) * Complex.exp (((g * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    dsimp [sectorToUHP]
    change Complex.I * (Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * z) ^ (g : ℂ) = _
    rw [hrot, polar_cpow_eq hz_pos (by simp [θ]; linarith [Real.pi_pos]) (by simp [θ]; linarith)]
    nth_rw 1 [hI_eq]
    rw [← mul_assoc, mul_comm (Complex.exp _) ((‖z‖ ^ g : ℝ) : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; simp only [g, θ]; push_cast; field_simp [hδ0.ne']; ring
  have him_suhp : (sectorToUHP δ z).im = ‖z‖ ^ g * Real.sin (g * Complex.arg z) := by
    rw [hsuhp_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  have him_nn : 0 ≤ (sectorToUHP δ z).im := him_suhp ▸ mul_nonneg (Real.rpow_nonneg hz_pos.le _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hg_pos.le ha0)
      ((mul_le_mul_of_nonneg_left haδ hg_pos.le).trans_eq (div_mul_cancel₀ Real.pi hδ0.ne')))
  have hsuhp_ana : AnalyticAt ℂ (sectorToUHP δ) z :=
    analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cpow analyticAt_const hslit_rot)
  have hcay_p := cayley_props him_nn
  have hinv_z : diskToSector δ (sectorToDisk δ z) = z := by
    dsimp only [diskToSector, sectorToDisk]; rw [hcay_p.2.1]
    have hg_arg_nn : 0 ≤ g * Complex.arg z := mul_nonneg hg_pos.le ha0
    have hg_arg_le : g * Complex.arg z ≤ Real.pi :=
      (mul_le_mul_of_nonneg_left haδ hg_pos.le).trans_eq (div_mul_cancel₀ Real.pi hδ0.ne')
    rw [show -Complex.I * sectorToUHP δ z = ((‖z‖ ^ g : ℝ) : ℂ) *
        Complex.exp (((g * Complex.arg z - Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
        rw [hsuhp_eq]
        nth_rw 1 [show (-Complex.I : ℂ) = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) by
          rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, ← hI_eq, inv_I]]
        rw [← mul_assoc, mul_comm (Complex.exp _) ((‖z‖ ^ g : ℝ) : ℂ), mul_assoc,
          ← Complex.exp_add]; congr 2; push_cast; ring,
      polar_cpow_eq (Real.rpow_pos_of_pos hz_pos g) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]), ← Real.rpow_mul hz_pos.le,
      show g * (δ / Real.pi) = 1 by dsimp [g]; field_simp [hδ0.ne', Real.pi_ne_zero],
      Real.rpow_one, ← mul_assoc, mul_comm (Complex.exp _) (‖z‖ : ℂ), mul_assoc,
      ← Complex.exp_add,
      show Complex.I * ((δ / 2 : ℝ) : ℂ) +
        (((δ / Real.pi * (g * Complex.arg z - Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
        (Complex.arg z : ℂ) * Complex.I by
        dsimp [g]; push_cast; field_simp [hδ0.ne', Real.pi_ne_zero]; ring]
    exact Complex.norm_mul_exp_arg_mul_I z
  refine ⟨(hsuhp_ana.sub analyticAt_const).div (hsuhp_ana.add analyticAt_const) hcay_p.1,
    hsuhp_eq, him_nn, hinv_z, fun hz_int ↦ ?_, fun hz_not ↦ ?_⟩
  · obtain ⟨_, ha_pos, ha_lt⟩ := (interior_sector_zero_eq hδπ).subset hz_int
    have him_pos : 0 < (sectorToUHP δ z).im := him_suhp ▸ mul_pos (Real.rpow_pos_of_pos hz_pos g)
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hg_pos ha_pos)
        ((mul_lt_mul_of_pos_left ha_lt hg_pos).trans_eq (div_mul_cancel₀ Real.pi hδ0.ne')))
    refine ⟨?_, him_pos, hcay_p.2.2 him_pos⟩
    rw [hsuhp_eq]; conv_rhs => rw [(Complex.norm_mul_exp_arg_mul_I z).symm]
    exact (polar_cpow_eq hz_pos (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)).symm
  · rw [interior_sector_zero_eq hδπ] at hz_not
    have hor : Complex.arg z = 0 ∨ Complex.arg z = δ := by
      by_contra hne; push Not at hne
      exact hz_not ⟨hz_ne, lt_of_le_of_ne ha0 hne.1.symm, lt_of_le_of_ne haδ hne.2⟩
    rcases hor with h0 | hδ
    · dsimp [sectorToDisk]
      rw [hsuhp_eq, h0, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      obtain ⟨_, hs, hne⟩ := cayley_ofReal_eq_circleMap (‖z‖ ^ g)
      exact ⟨hs, hne (Real.rpow_pos_of_pos hz_pos g).ne'⟩
    · dsimp [sectorToDisk]
      rw [hsuhp_eq, hδ, div_mul_cancel₀ Real.pi hδ0.ne', Complex.exp_pi_mul_I,
        show ((‖z‖ ^ g : ℝ) : ℂ) * -1 = ((-(‖z‖ ^ g) : ℝ) : ℂ) by push_cast; ring]
      obtain ⟨_, hs, hne⟩ := cayley_ofReal_eq_circleMap (-(‖z‖ ^ g))
      exact ⟨hs, hne (neg_ne_zero.mpr (Real.rpow_pos_of_pos hz_pos g).ne')⟩

private lemma circleIntegral_sectorKernel_eq {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi)
    {z : ℂ} (hz : z ∈ interior (sector 0 δ)) (Φ : ℂ → ℝ) :
    let ζ₀ : ℂ := sectorToDisk δ z
    let K : ℝ → ℝ := fun φ ↦ (2 * Real.pi)⁻¹ * poissonKernel 0 ζ₀ (circleMap 0 1 φ) *
      Φ (diskToSector δ (circleMap 0 1 φ))
    (IntegrableOn K (Set.Ioo Real.pi (2 * Real.pi)) volume ↔
      IntegrableOn (fun t : ℝ ↦ poissonSectorKernel z δ t * Φ (t : ℂ)) (Set.Ioi 0) volume) ∧
    (∫ φ in Set.Ioo Real.pi (2 * Real.pi), K φ =
      ∫ t in Set.Ioi (0 : ℝ), poissonSectorKernel z δ t * Φ (t : ℂ)) ∧
    (IntegrableOn K (Set.Ioo 0 Real.pi) volume ↔
      IntegrableOn (fun t : ℝ ↦ poissonSectorUpperKernel z δ t *
        Φ (Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ))) (Set.Ioi 0) volume) ∧
    (∫ φ in Set.Ioo 0 Real.pi, K φ =
      ∫ t in Set.Ioi (0 : ℝ), poissonSectorUpperKernel z δ t *
        Φ (Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ))) := by
  intro ζ₀ K; set g : ℝ := Real.pi / δ; have hg_pos : 0 < g := div_pos Real.pi_pos hδ0
  obtain ⟨hsuhp_eq, him_pos, _⟩ := (sectorToDisk_props hδ0 hδπ (interior_subset hz)).2.2.2.2.1 hz
  set w : ℂ := z ^ (g : ℂ)
  have hζ₀_eq : ζ₀ = cayley w := by dsimp only [ζ₀, sectorToDisk, w]; rw [hsuhp_eq]
  have him_w : 0 < w.im := hsuhp_eq ▸ him_pos
  let ψ : ℝ → ℝ := fun t ↦ 2 * Real.arctan (t ^ g)
  let ψ' : ℝ → ℝ := fun t ↦ 2 * (g * t ^ (g - 1)) / (1 + (t ^ g) ^ 2)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' t) (Set.Ioi 0) t := fun t ht ↦
    (((Real.hasDerivAt_arctan (t ^ g)).scomp t
      (Real.hasDerivAt_rpow_const (p := g) (Or.inl ht.ne'))).const_mul 2).congr_deriv
      (by simp only [ψ', smul_eq_mul]; ring) |>.hasDerivWithinAt
  have hmono : MonotoneOn ψ (Set.Ioi 0) := fun a ha b _ hab ↦ mul_le_mul_of_nonneg_left
    (Real.arctan_strictMono.monotone (Real.rpow_le_rpow ha.le hab hg_pos.le)) zero_le_two
  let φ₁ : ℝ → ℝ := fun t ↦ Real.pi + ψ t; let φ₂ : ℝ → ℝ := fun t ↦ Real.pi - ψ t
  have himg₁ : φ₁ '' Set.Ioi 0 = Set.Ioo Real.pi (2 * Real.pi) := by
    ext φ; refine ⟨fun ⟨t, ht, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rw [← h]; dsimp [φ₁, ψ]
      exact ⟨by linarith [Real.arctan_pos.mpr (Real.rpow_pos_of_pos ht g)],
        by linarith [Real.arctan_lt_pi_div_two (t ^ g)]⟩
    · have htp : 0 < Real.tan ((φ - Real.pi) / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
      exact ⟨(Real.tan ((φ - Real.pi) / 2)) ^ g⁻¹, Real.rpow_pos_of_pos htp _, by
        dsimp [φ₁, ψ]; rw [← Real.rpow_mul htp.le, inv_mul_cancel₀ hg_pos.ne', Real.rpow_one,
          Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)]; ring⟩
  have himg₂ : φ₂ '' Set.Ioi 0 = Set.Ioo 0 Real.pi := by
    ext φ; refine ⟨fun ⟨t, ht, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rw [← h]; dsimp [φ₂, ψ]
      exact ⟨by linarith [Real.arctan_lt_pi_div_two (t ^ g)],
        by linarith [Real.arctan_pos.mpr (Real.rpow_pos_of_pos ht g)]⟩
    · have htp : 0 < Real.tan ((Real.pi - φ) / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
      exact ⟨(Real.tan ((Real.pi - φ) / 2)) ^ g⁻¹, Real.rpow_pos_of_pos htp _, by
        dsimp [φ₂, ψ]; rw [← Real.rpow_mul htp.le, inv_mul_cancel₀ hg_pos.ne', Real.rpow_one,
          Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)]; ring⟩
  have hpt₁ : ∀ t ∈ Set.Ioi (0 : ℝ), ψ' t • K (φ₁ t) = poissonSectorKernel z δ t * Φ (t : ℂ) :=
    fun t ht ↦ by
      have hp_t := sectorToDisk_props hδ0 hδπ (mem_sector_iff.mpr
        ⟨Complex.ofReal_ne_zero.mpr ht.ne', by rw [Complex.arg_ofReal_of_nonneg ht.le],
          by rw [Complex.arg_ofReal_of_nonneg ht.le]; exact hδ0.le⟩)
      have hcm_eq : circleMap 0 1 (φ₁ t) = cayley ((t ^ g : ℝ) : ℂ) :=
        (cayley_ofReal_eq_circleMap (t ^ g)).1.symm
      have hd_t : diskToSector δ (circleMap 0 1 (φ₁ t)) = (t : ℂ) := by
        rw [hcm_eq, show ((t ^ g : ℝ) : ℂ) = sectorToUHP δ (t : ℂ) by
          rw [hp_t.2.1, Complex.norm_real, Real.norm_of_nonneg ht.le,
            Complex.arg_ofReal_of_nonneg ht.le, mul_zero, Complex.ofReal_zero, zero_mul,
            Complex.exp_zero, mul_one]]
        exact hp_t.2.2.2.1
      dsimp [K, smul_eq_mul, ψ']
      rw [hd_t, hcm_eq, hζ₀_eq, poissonKernel_cayley_ofReal him_w (t ^ g),
        poissonSectorKernel_def]
      dsimp [w, g]; rw [← Complex.ofReal_cpow ht.le (Real.pi / δ)]
      field_simp [Real.pi_ne_zero, (by positivity : 0 < 1 + (t ^ (Real.pi / δ)) ^ 2).ne']
  have hpt₂ : ∀ t ∈ Set.Ioi (0 : ℝ), (-(-ψ' t)) • K (φ₂ t) = poissonSectorUpperKernel z δ t *
      Φ (Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ)) := fun t ht ↦ by
    set tu : ℂ := Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ)
    have htu_p := norm_and_arg_polar ht (by linarith [Real.pi_pos]) hδπ
    rw [mul_comm (t : ℂ)] at htu_p
    have hp_tu := sectorToDisk_props hδ0 hδπ (mem_sector_iff.mpr
      ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ht.ne'),
        by rw [htu_p.2]; exact hδ0.le, by rw [htu_p.2]⟩)
    have hcm_eq : circleMap 0 1 (φ₂ t) = cayley ((-(t ^ g) : ℝ) : ℂ) := by
      have hc := (cayley_ofReal_eq_circleMap (-(t ^ g))).1; rw [Real.arctan_neg] at hc
      simpa [φ₂, ψ, sub_eq_add_neg] using hc.symm
    have hd_tu : diskToSector δ (circleMap 0 1 (φ₂ t)) = tu := by
      rw [hcm_eq, show ((-(t ^ g) : ℝ) : ℂ) = sectorToUHP δ tu by
        rw [hp_tu.2.1, htu_p.1, htu_p.2, div_mul_cancel₀ Real.pi hδ0.ne', Complex.exp_pi_mul_I]
        push_cast; ring]; exact hp_tu.2.2.2.1
    dsimp [K, smul_eq_mul, ψ']
    rw [neg_neg, hd_tu, hcm_eq, hζ₀_eq, poissonKernel_cayley_ofReal him_w (-(t ^ g)),
      poissonSectorUpperKernel_def]
    dsimp [w, g]; rw [show 1 + (-(t ^ (Real.pi / δ))) ^ 2 = 1 + (t ^ (Real.pi / δ)) ^ 2 by ring,
      Complex.ofReal_neg, sub_neg_eq_add, Complex.ofReal_cpow ht.le (Real.pi / δ)]
    field_simp [Real.pi_ne_zero, (by positivity : (0 : ℝ) < 1 + (t ^ (Real.pi / δ)) ^ 2).ne']
  have hd₁ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ₁ (ψ' t) (Set.Ioi 0) t :=
    fun t ht ↦ (hderiv t ht).const_add Real.pi
  have hd₂ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ₂ (-ψ' t) (Set.Ioi 0) t :=
    fun t ht ↦ (hderiv t ht).const_sub Real.pi
  have hm₁ : MonotoneOn φ₁ (Set.Ioi 0) := fun a ha b hb hab ↦ add_le_add_right (hmono ha hb hab) _
  have ha₂ : AntitoneOn φ₂ (Set.Ioi 0) := fun a ha b hb hab ↦ sub_le_sub_left (hmono ha hb hab) _
  exact ⟨by rw [← himg₁, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi hd₁ hm₁ K]; exact integrableOn_congr_fun hpt₁ measurableSet_Ioi,
    by rw [← himg₁, integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hd₁ hm₁ K]; exact setIntegral_congr_fun measurableSet_Ioi hpt₁,
    by rw [← himg₂, integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
      measurableSet_Ioi hd₂ ha₂ K]; exact integrableOn_congr_fun hpt₂ measurableSet_Ioi,
    by rw [← himg₂, integral_image_eq_integral_deriv_smul_of_antitoneOn
      measurableSet_Ioi hd₂ ha₂ K]; exact setIntegral_congr_fun measurableSet_Ioi hpt₂⟩

private lemma circleMap_ne_one_neg_one {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    circleMap 0 1 φ ≠ 1 ∧ circleMap 0 1 φ ≠ -1 := by
  have him_ne : (circleMap 0 1 φ).im ≠ 0 := by
    rw [circleMap_zero_im, one_mul]; rcases hφ with h1 | h2
    · exact (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2).ne'
    · rw [← sub_add_cancel φ Real.pi, Real.sin_add_pi]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.1])
        (by linarith [h2.2])).ne'
  exact ⟨fun h1 ↦ him_ne (by simp [h1]), fun hm1 ↦ him_ne (by simp [hm1])⟩

private lemma ae_Ioc_two_pi_mem_Ioo_union :
    ∀ᵐ φ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      φ ∈ Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [compl_mem_ae_iff.mpr (((Set.finite_singleton Real.pi).insert
    (2 * Real.pi)).measure_zero volume)] with φ hnot ⟨h0, h2π⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
  push Not at hnot
  rcases lt_trichotomy φ Real.pi with hlt | rfl | hgt
  · exact Or.inl ⟨h0, hlt⟩
  · exact absurd rfl hnot.2
  · exact Or.inr ⟨hgt, lt_of_le_of_ne h2π hnot.1⟩

private lemma setIntegral_Ioc_two_pi_split {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    ∫ φ in Set.Ioc 0 (2 * Real.pi), f φ =
      (∫ φ in Set.Ioo Real.pi (2 * Real.pi), f φ) + ∫ φ in Set.Ioo 0 Real.pi, f φ := by
  have hpi : Real.pi ∈ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (Set.uIcc_subset_uIcc_left hpi))
    (hf.mono_set (Set.uIcc_subset_uIcc_right hpi))).symm
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi),
    MeasureTheory.integral_Ioc_eq_integral_Ioo (x := 0) (y := Real.pi),
    MeasureTheory.integral_Ioc_eq_integral_Ioo (x := Real.pi) (y := 2 * Real.pi)] at hadj
  rw [hadj, add_comm]

private lemma hasLogGrowth_abs_bound_of_compact {u : ℂ → ℝ} {α β : ℝ}
    (hu_cont : ContinuousOn u (sector α β)) (hgrowth : HasLogGrowthOnSector u α β)
    (hcp : ∀ M₀ : ℝ, 1 < M₀ → IsCompact (sector α β ∩ {z : ℂ | M₀⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ M₀})) :
    ∃ B₁ C_log : ℝ, 0 ≤ B₁ ∧ 0 < C_log ∧
      ∀ w ∈ sector α β, |u w| ≤ B₁ + C_log * |Real.log ‖w‖| := by
  obtain ⟨⟨C₁, R₀, hC₁, hR₀, hhi⟩, ⟨C₂, r₀, hC₂, hr₀, hr₀1, hlo⟩⟩ :=
    (hasLogGrowthOnSector_def u α β).mp hgrowth
  set M₀ := max R₀ r₀⁻¹; have hM₀_gt1 : 1 < M₀ := hR₀.trans_le (le_max_left _ _)
  have hM₀_pos : 0 < M₀ := by linarith
  obtain ⟨B₀, hB₀⟩ := ((hcp M₀ hM₀_gt1).image_of_continuousOn
    (hu_cont.mono Set.inter_subset_left)).isBounded.exists_norm_le
  refine ⟨max 0 B₀, max C₁ C₂, le_max_left _ _, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro w hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (mem_sector_iff.mp hw).1
  by_cases hge : M₀ ≤ ‖w‖
  · have hln : 0 ≤ Real.log ‖w‖ := Real.log_nonneg (hM₀_gt1.le.trans hge)
    refine (hhi w hw ((le_max_left _ _).trans hge)).trans ?_; rw [abs_of_nonneg hln]
    linarith [le_max_left (0 : ℝ) B₀, mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hln]
  · by_cases hle : ‖w‖ ≤ M₀⁻¹
    · have hw_r₀ : ‖w‖ ≤ r₀ :=
        hle.trans (by rw [inv_le_comm₀ hM₀_pos hr₀]; exact le_max_right _ _)
      have h1 := hlo w hw hw_r₀; rw [Real.log_inv] at h1
      have hln : Real.log ‖w‖ ≤ 0 := Real.log_nonpos hw_pos.le (hw_r₀.trans hr₀1.le)
      refine h1.trans ?_; rw [abs_of_nonpos hln]
      linarith [le_max_left (0 : ℝ) B₀,
        mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (neg_nonneg.mpr hln)]
    · push Not at hge hle
      have hb := hB₀ (u w) ⟨w, ⟨hw, hle.le, hge.le⟩, rfl⟩; rw [Real.norm_eq_abs] at hb
      linarith [le_max_right (0 : ℝ) B₀,
        mul_nonneg (hC₁.le.trans (le_max_left C₁ C₂)) (abs_nonneg (Real.log ‖w‖))]

private lemma hasLogGrowth_abs_bound {u : ℂ → ℝ} {δ : ℝ} (hδπ : δ ≤ Real.pi)
    (hu_cont : ContinuousOn u (sector 0 δ)) (hgrowth : HasLogGrowthOnSector u 0 δ) :
    ∃ B₁ C_log : ℝ, 0 ≤ B₁ ∧ 0 < C_log ∧
      ∀ w ∈ sector 0 δ, |u w| ≤ B₁ + C_log * |Real.log ‖w‖| :=
  hasLogGrowth_abs_bound_of_compact hu_cont hgrowth fun _ hM₀ ↦
    isCompact_sector_annulus (zero_lt_one.trans hM₀) (neg_lt_zero.mpr Real.pi_pos) hδπ

private lemma diskHarmonicExt {G : ℂ → ℝ} {M : ℝ}
    (hG_sph : ContinuousOn G (Metric.sphere 0 1)) (hG_bdd : ∀ ζ, |G ζ| ≤ M) :
    let H : ℂ → ℝ := fun ζ ↦ if ‖ζ‖ < 1 then TauCeti.planarPoissonIntegral G 0 1 ζ else G ζ
    HarmonicOnNhd H (Metric.ball 0 1) ∧ (∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, |H ζ| ≤ M) ∧
      (∀ ζ₁ ∈ Metric.sphere (0 : ℂ) 1, ContinuousWithinAt H (Metric.closedBall 0 1) ζ₁) ∧
      (∀ ζ₀ ∈ Metric.ball (0 : ℂ) 1, H ζ₀ = Real.circleAverage (poissonKernel 0 ζ₀ • G) 0 1) := by
  have hG_sph' : ContinuousOn G (Metric.sphere 0 |(1 : ℝ)|) := by simpa [abs_one] using hG_sph
  have hG_ci : CircleIntegrable G 0 1 := (circleIntegrable_def G 0 1).mpr
    ((hG_sph'.comp_continuous (continuous_circleMap 0 1) fun _ ↦ by simp).intervalIntegrable _ _)
  let PG := TauCeti.planarPoissonIntegral G 0 1
  let H : ℂ → ℝ := fun ζ ↦ if ‖ζ‖ < 1 then PG ζ else G ζ
  have hPG_harm : HarmonicOnNhd PG (Metric.ball 0 1) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hG_ci).mono fun ζ hζ ↦ by
      rw [Set.mem_compl_iff, Metric.mem_sphere, abs_one]; exact (Metric.mem_ball.mp hζ).ne
  refine ⟨fun ζ hζ ↦ (harmonicAt_congr_nhds ?_).mpr (hPG_harm ζ hζ),
    fun ζ _ ↦ ?_, fun ζ₁ hζ₁ ↦ ?_, fun ζ₀ hζ₀ ↦ ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hζ] with ξ hξ
    exact ite_eq_left (by simpa [Metric.mem_ball, dist_zero_right] using hξ)
  · dsimp only [H]; split_ifs with hlt
    · have hb : ζ ∈ Metric.ball 0 |(1 : ℝ)| := by simpa [abs_one] using hlt
      have hle := TauCeti.planarPoissonIntegral_mono hG_ci (circleIntegrable_const M 0 1) hb
        fun y _ ↦ (abs_le.mp (hG_bdd y)).2
      have hge := TauCeti.planarPoissonIntegral_mono (circleIntegrable_const (-M) 0 1) hG_ci hb
        fun y _ ↦ (abs_le.mp (hG_bdd y)).1
      rw [TauCeti.planarPoissonIntegral_const hb M] at hle
      rw [TauCeti.planarPoissonIntegral_const hb (-M)] at hge; exact abs_le.mpr ⟨hge, hle⟩
    · exact hG_bdd ζ
  · have hH_z₁ : H ζ₁ = G ζ₁ := ite_eq_right fun hb ↦
      hb.not_ge (by simpa [Metric.mem_sphere, dist_zero_right] using hζ₁ : ‖ζ₁‖ = 1).ge
    rw [ContinuousWithinAt, show (if ‖ζ₁‖ < 1 then PG ζ₁ else G ζ₁) = G ζ₁ from hH_z₁,
      ← Metric.ball_union_sphere, nhdsWithin_union]
    refine Filter.tendsto_sup.mpr ⟨?_, ((hG_sph.continuousWithinAt hζ₁).tendsto.congr' ?_)⟩
    · have ht := TauCeti.tendsto_planarPoissonIntegral hG_sph' (by rwa [abs_one])
      rw [abs_one] at ht
      exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with ζ hζ; exact
        (ite_eq_left (by simpa [Metric.mem_ball, dist_zero_right] using hζ)).symm)
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact (ite_eq_right fun hb ↦ hb.not_ge
        (by simpa [Metric.mem_sphere, dist_zero_right] using hζ : ‖ζ‖ = 1).ge).symm
  · dsimp only [H]; rw [ite_eq_left (by simpa [Metric.mem_ball, dist_zero_right] using hζ₀)]
    exact TauCeti.planarPoissonIntegral_def G 0 1 ζ₀

/-- Lemma 28 (Appendix A): sector Poisson integral
representation. A function $u$ harmonic on a neighborhood of $S(0, \delta)$
($\delta \in (0, \pi]$) with logarithmic growth at $0$ and $\infty$ is integrable against both
boundary sector Poisson kernels and equals their boundary integral at every interior point
$z \in S(0, \delta)$. -/
theorem lem_poisson_integration_sector {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi)
    {z : ℂ} (hz : z ∈ sector 0 δ) (harg0 : 0 < Complex.arg z) (hargδ : Complex.arg z < δ)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u (sector 0 δ)) (hgrowth : HasLogGrowthOnSector u 0 δ) :
    IntegrableOn (fun t : ℝ ↦ poissonSectorKernel z δ t * u (t : ℂ)) (Set.Ioi 0) volume ∧
      IntegrableOn (fun t : ℝ ↦ poissonSectorUpperKernel z δ t *
        u (Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ))) (Set.Ioi 0) volume ∧
      u z = ∫ t in Set.Ioi (0 : ℝ), (poissonSectorKernel z δ t * u (t : ℂ) +
        poissonSectorUpperKernel z δ t * u (Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ))) := by
  have hz_int : z ∈ interior (sector 0 δ) := by
    rw [interior_sector_zero_eq hδπ]; exact ⟨(mem_sector_iff.mp hz).1, harg0, hargδ⟩
  have hzp := sectorToDisk_props hδ0 hδπ hz; set ζ₀ := sectorToDisk δ z
  have hζ₀_lt : ‖ζ₀‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using (hzp.2.2.2.2.1 hz_int).2.2
  obtain ⟨B₁, C_log, _, hClog_pos, hu_bound⟩ :=
    hasLogGrowth_abs_bound hδπ hu.continuousOn hgrowth
  have hchord : ∀ {r : ℝ} {ζ₁ : ℂ}, 1 / 2 ≤ r → r ≤ 1 → ‖ζ₁‖ = 1 → ζ₁ ≠ 1 →
      (1 / 2) * ‖ζ₁ - 1‖ ≤ ‖(r : ℂ) * ζ₁ - 1‖ ∧
        |Real.log ‖(r : ℂ) * ζ₁ - 1‖| ≤ Real.log 2 + |Real.log ‖ζ₁ - 1‖| := by
    intro r ζ₁ hr_lo _ hζ₁_n hζ₁_ne
    have hhi_n : ‖(r : ℂ) * ζ₁ - 1‖ ≤ 2 := (norm_sub_le _ _).trans <| by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr_lo]),
        hζ₁_n, mul_one, norm_one]; linarith
    have hlo_n : (1 / 2) * ‖ζ₁ - 1‖ ≤ ‖(r : ℂ) * ζ₁ - 1‖ := le_of_sq_le_sq (by
      have hre_le : ζ₁.re ≤ 1 := (Complex.re_le_norm ζ₁).trans hζ₁_n.le
      have hnsq : ζ₁.re ^ 2 + ζ₁.im ^ 2 = 1 := by
        have h := Complex.normSq_eq_norm_sq ζ₁
        rw [hζ₁_n, one_pow, Complex.normSq_apply] at h; linarith only [h]
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.one_re, Complex.sub_im, Complex.mul_im, add_zero, Complex.one_im]
      nlinarith only [sq_nonneg (r - 1), hr_lo, hre_le, hnsq]) (norm_nonneg _)
    have hζ_pos : 0 < ‖ζ₁ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ₁_ne)
    have hrζ_pos : 0 < ‖(r : ℂ) * ζ₁ - 1‖ := (mul_pos (by norm_num) hζ_pos).trans_le hlo_n
    have hlog_lo : -Real.log 2 + Real.log ‖ζ₁ - 1‖ ≤ Real.log ‖(r : ℂ) * ζ₁ - 1‖ := by
      have h := Real.log_le_log (mul_pos (by norm_num) hζ_pos) hlo_n
      rwa [Real.log_mul (by norm_num) hζ_pos.ne', show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
        Real.log_inv] at h
    exact ⟨hlo_n, abs_le.mpr ⟨by linarith only [neg_abs_le (Real.log ‖ζ₁ - 1‖), hlog_lo],
      by linarith only [Real.log_le_log hrζ_pos hhi_n, abs_nonneg (Real.log ‖ζ₁ - 1‖)]⟩⟩
  let r_min : ℝ := max (1 / 2) ((1 + ‖ζ₀‖) / 2)
  have hr_min_lt1 : r_min < 1 := max_lt (by norm_num) (by linarith only [hζ₀_lt])
  obtain ⟨N₀, _⟩ := exists_nat_gt ((1 - r_min)⁻¹)
  let rn : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + ((N₀ : ℝ) + 4))⁻¹
  have hrn_bounds : ∀ n, r_min ≤ rn n ∧ rn n < 1 ∧ ‖ζ₀‖ < rn n := fun n ↦ by
    have hden_pos : 0 < (n : ℝ) + ((N₀ : ℝ) + 4) := by positivity
    have hinv_le : ((n : ℝ) + ((N₀ : ℝ) + 4))⁻¹ ≤ 1 - r_min :=
      (inv_le_comm₀ hden_pos (by linarith only [hr_min_lt1])).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨by dsimp [rn]; linarith only [hinv_le],
      by dsimp [rn]; linarith only [inv_pos.mpr hden_pos], ?_⟩
    exact (by linarith only [hζ₀_lt] : ‖ζ₀‖ < (1 + ‖ζ₀‖) / 2).trans_le
      ((le_max_right _ _).trans (by dsimp [rn]; linarith only [hinv_le]))
  let v : ℂ → ℝ := fun ζ ↦ u (diskToSector δ ζ)
  have hv_harm : HarmonicOnNhd v (Metric.ball 0 1) := fun ζ hζ ↦ by
    have hζ_le : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hdp := diskToSector_props hδ0 hδπ hζ_le.le
      (fun h1 ↦ by simp [h1] at hζ_le) (fun hm1 ↦ by simp [hm1] at hζ_le)
    exact harmonicAt_comp_analyticAt (hu _ hdp.2.1) hdp.1
  let Kn : ℕ → ℝ → ℝ := fun n φ ↦ (2 * Real.pi)⁻¹ *
    poissonKernel 0 ((rn n : ℂ)⁻¹ * ζ₀) (circleMap 0 1 φ) *
    u (diskToSector δ ((rn n : ℂ) * circleMap 0 1 φ))
  let K : ℝ → ℝ := fun φ ↦
    (2 * Real.pi)⁻¹ * poissonKernel 0 ζ₀ (circleMap 0 1 φ) * u (diskToSector δ (circleMap 0 1 φ))
  have hint_rn : ∀ n, ∫ φ in Set.Ioc 0 (2 * Real.pi), Kn n φ = u z := fun n ↦ by
    obtain ⟨_, hr_lt1, hζ₀_rn⟩ := hrn_bounds n
    have hcavg :=
      (hv_harm.mono (Metric.closedBall_subset_ball hr_lt1)).circleAverage_poissonKernel_smul
        (by simpa [Metric.mem_ball, dist_zero_right] using hζ₀_rn)
    rw [show v ζ₀ = u z from congrArg u hzp.2.2.2.1, Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← MeasureTheory.integral_const_mul] at hcavg
    rw [← hcavg]; refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
    have hq : ((rn n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((norm_nonneg ζ₀).trans_lt hζ₀_rn).ne'
    have h := TauCeti.poissonKernel_inv_mul_sub (c := 0) (a := ζ₀)
      (z := (rn n : ℂ) * circleMap 0 1 φ) hq
    rw [sub_zero, sub_zero, inv_mul_cancel_left₀ hq] at h
    dsimp [Kn, v, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [show circleMap 0 (rn n) φ = (rn n : ℂ) * circleMap 0 1 φ by
      rw [circleMap_zero, circleMap_zero, Complex.ofReal_one, one_mul], ← h, mul_assoc]
  let d₀ : ℝ := (1 - ‖ζ₀‖) / (1 + ‖ζ₀‖); let P_max : ℝ := (2 * Real.pi)⁻¹ * (1 / d₀ ^ 2)
  have hd₀_pos : 0 < d₀ := div_pos (by linarith only [hζ₀_lt]) (by linarith only [norm_nonneg ζ₀])
  have hP_bound : ∀ n φ,
      0 ≤ (2 * Real.pi)⁻¹ * poissonKernel 0 ((rn n : ℂ)⁻¹ * ζ₀) (circleMap 0 1 φ) ∧
      (2 * Real.pi)⁻¹ * poissonKernel 0 ((rn n : ℂ)⁻¹ * ζ₀) (circleMap 0 1 φ) ≤ P_max :=
    fun n φ ↦ by
      have hr_ge : (1 + ‖ζ₀‖) / 2 ≤ rn n := (le_max_right _ _).trans (hrn_bounds n).1
      have hr_pos : 0 < rn n :=
        (by linarith only [norm_nonneg ζ₀] : 0 < (1 + ‖ζ₀‖) / 2).trans_le hr_ge
      have h1ζ_ne : (1 + ‖ζ₀‖ : ℝ) ≠ 0 :=
        (by linarith only [norm_nonneg ζ₀] : (0 : ℝ) < 1 + ‖ζ₀‖).ne'
      have hw_n : ‖(rn n : ℂ)⁻¹ * ζ₀‖ ≤ 2 * ‖ζ₀‖ / (1 + ‖ζ₀‖) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, inv_mul_eq_div]
        exact (div_le_div_of_nonneg_left (norm_nonneg ζ₀) (by linarith only [norm_nonneg ζ₀])
          hr_ge).trans_eq (by field_simp [h1ζ_ne])
      have hw_le1 : ‖(rn n : ℂ)⁻¹ * ζ₀‖ ≤ 1 :=
        hw_n.trans ((div_le_one (by linarith only [norm_nonneg ζ₀])).mpr
          (by linarith only [hζ₀_lt]))
      have hdist_ge : d₀ ≤ dist ((rn n : ℂ)⁻¹ * ζ₀) (circleMap 0 1 φ) := by
        have htri := norm_sub_norm_le (circleMap 0 1 φ) ((rn n : ℂ)⁻¹ * ζ₀)
        rw [norm_circleMap_zero, abs_one] at htri; rw [dist_comm, dist_eq_norm]
        have hd₀_eq : d₀ = 1 - 2 * ‖ζ₀‖ / (1 + ‖ζ₀‖) := by dsimp [d₀]; field_simp [h1ζ_ne]; ring
        linarith only [htri, hw_n, hd₀_eq]
      have hpk_le := TauCeti.poissonKernel_le_of_le_dist (c := 0) (R := 1) hd₀_pos
        (by simpa [Metric.mem_closedBall, dist_zero_right, abs_one] using hw_le1)
        (by simp) hdist_ge
      exact ⟨mul_nonneg (by positivity) (TauCeti.poissonKernel_nonneg
          (by rw [sub_zero, sub_zero, norm_circleMap_zero, abs_one]; exact hw_le1)),
        mul_le_mul_of_nonneg_left (hpk_le.trans (div_le_div_of_nonneg_right
          (by nlinarith only [sq_nonneg ‖(rn n : ℂ)⁻¹ * ζ₀ - 0‖]) (sq_nonneg d₀)))
          (by positivity)⟩
  let maj : ℝ → ℝ := fun φ ↦ P_max * (B₁ + C_log * ((δ / Real.pi) *
    (2 * Real.log 2 + |Real.log ‖circleMap 0 1 φ - 1‖| + |Real.log ‖circleMap 0 1 φ - (-1)‖|)))
  have hmaj_int : IntegrableOn maj (Set.Ioc 0 (2 * Real.pi)) volume := by
    have h1 := ((circleIntegrable_def (fun ζ ↦ Real.log ‖ζ - 1‖) 0 1).mp
      (circleIntegrable_log_norm_sub_const 1)).norm
    have h2 := ((circleIntegrable_def (fun ζ ↦ Real.log ‖ζ - (-1)‖) 0 1).mp
      (circleIntegrable_log_norm_sub_const 1)).norm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at h1 h2
    simp only [Real.norm_eq_abs] at h1 h2
    exact ((integrableOn_const (C := B₁) (hs := measure_Ioc_lt_top.ne)).add
      ((((integrableOn_const (C := 2 * Real.log 2) (hs := measure_Ioc_lt_top.ne)).add h1).add h2)
        |>.const_mul (δ / Real.pi) |>.const_mul C_log)).const_mul P_max
  have hKn_meas : ∀ n, AEStronglyMeasurable (Kn n) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    fun n ↦ by
      obtain ⟨_, hr_lt1, hζ₀_rn⟩ := hrn_bounds n
      have hr_pos : 0 < rn n := (norm_nonneg ζ₀).trans_lt hζ₀_rn
      have hw_lt1 : ‖(rn n : ℂ)⁻¹ * ζ₀‖ < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, inv_mul_eq_div]
        exact (div_lt_one hr_pos).mpr hζ₀_rn
      exact ((continuous_const.mul ((TauCeti.continuousOn_poissonKernel (s := Metric.sphere 0 1)
        (by rw [Metric.mem_sphere, dist_zero_right]; exact hw_lt1.ne)).comp_continuous
          (continuous_circleMap 0 1) fun _ ↦ by simp)).mul
        (hv_harm.continuousOn.comp_continuous (continuous_const.mul (continuous_circleMap 0 1))
          fun _ ↦ by simp [Metric.mem_ball, dist_zero_right, norm_circleMap_zero,
            abs_of_pos hr_pos, hr_lt1])).aestronglyMeasurable
  have hKn_bound : ∀ n, ∀ᵐ φ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), ‖Kn n φ‖ ≤ maj φ :=
    fun n ↦ by
      filter_upwards [ae_Ioc_two_pi_mem_Ioo_union] with φ hφ
      obtain ⟨hr_ge_min, hr_lt1, _⟩ := hrn_bounds n
      have hr_half : 1 / 2 ≤ rn n := (le_max_left _ _).trans hr_ge_min
      have hr_pos : 0 < rn n := by linarith only [hr_half]
      set ζ₁ := circleMap 0 1 φ; have hζ₁_n : ‖ζ₁‖ = 1 := by simp [ζ₁, norm_circleMap_zero]
      obtain ⟨hne1, hnem1⟩ := circleMap_ne_one_neg_one hφ
      have hrζ_lt1 : ‖(rn n : ℂ) * ζ₁‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hζ₁_n, mul_one]
        exact hr_lt1
      have hdp := diskToSector_props hδ0 hδπ hrζ_lt1.le
        (fun h ↦ by simp [h] at hrζ_lt1) (fun h ↦ by simp [h] at hrζ_lt1)
      have hneg_ne1 : -ζ₁ ≠ 1 := fun h ↦ hnem1 (neg_eq_iff_eq_neg.mp h)
      have hc1 := hchord hr_half hr_lt1.le hζ₁_n hne1
      have hc2 := hchord hr_half hr_lt1.le (ζ₁ := -ζ₁) (by rw [norm_neg, hζ₁_n]) hneg_ne1
      have h1p_eq : ‖1 + (rn n : ℂ) * ζ₁‖ = ‖(rn n : ℂ) * (-ζ₁) - 1‖ := by
        rw [← norm_neg]; congr 1; ring
      have h1m_eq : ‖1 - (rn n : ℂ) * ζ₁‖ = ‖(rn n : ℂ) * ζ₁ - 1‖ := norm_sub_rev _ _
      have hlog_w : |Real.log ‖diskToSector δ ((rn n : ℂ) * ζ₁)‖| ≤
          (δ / Real.pi) * (2 * Real.log 2 + |Real.log ‖ζ₁ - 1‖| + |Real.log ‖ζ₁ - (-1)‖|) := by
        have hp_pos : 0 < ‖1 + (rn n : ℂ) * ζ₁‖ := by
          rw [h1p_eq]; linarith only [hc2.1, norm_pos_iff.mpr (sub_ne_zero.mpr hneg_ne1)]
        have hm_pos : 0 < ‖1 - (rn n : ℂ) * ζ₁‖ := by
          rw [h1m_eq]; linarith only [hc1.1, norm_pos_iff.mpr (sub_ne_zero.mpr hne1)]
        rw [hdp.2.2.1, Real.log_rpow (div_pos hp_pos hm_pos), Real.log_div hp_pos.ne' hm_pos.ne',
          abs_mul, abs_of_pos (div_pos hδ0 Real.pi_pos)]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (div_pos hδ0 Real.pi_pos).le
        rw [h1p_eq, h1m_eq, show ‖ζ₁ - (-1)‖ = ‖-ζ₁ - 1‖ by rw [← norm_neg]; congr 1; ring]
        linarith only [hc1.2, hc2.2]
      obtain ⟨hpk_nn, hpk_le⟩ := hP_bound n φ; rw [Real.norm_eq_abs]; dsimp [Kn, maj]
      rw [abs_mul, abs_of_nonneg hpk_nn]
      exact mul_le_mul hpk_le ((hu_bound _ hdp.2.1).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hlog_w hClog_pos.le) B₁)) (abs_nonneg _) (hpk_nn.trans hpk_le)
  have hKn_tend : ∀ᵐ φ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      Tendsto (fun n ↦ Kn n φ) atTop (𝓝 (K φ)) := by
    filter_upwards [ae_Ioc_two_pi_mem_Ioo_union] with φ hφ
    set ζ₁ := circleMap 0 1 φ; have hζ₁_n : ‖ζ₁‖ = 1 := by simp [ζ₁, norm_circleMap_zero]
    obtain ⟨hne1, hnem1⟩ := circleMap_ne_one_neg_one hφ
    have hdp := diskToSector_props hδ0 hδπ hζ₁_n.le hne1 hnem1
    have hpk_cont : ContinuousAt (fun w ↦ poissonKernel 0 w ζ₁) ζ₀ := by
      rw [show (fun w ↦ poissonKernel 0 w ζ₁) = fun w ↦ (1 - ‖w‖ ^ 2) / ‖ζ₁ - w‖ ^ 2 by
        ext w; simp [poissonKernel_def, hζ₁_n]]
      exact (continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).div
        ((continuousAt_const.sub continuousAt_id).norm.pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
          rw [h] at hζ₁_n; linarith only [hζ₁_n, hζ₀_lt])))
    have hrc : Tendsto (fun n ↦ (rn n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp <| by
        simpa [rn, sub_zero] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ ((N₀ : ℝ) + 4) tendsto_natCast_atTop_atTop))
    have hmul₁ : Tendsto (fun n ↦ (rn n : ℂ) * ζ₁) atTop (𝓝 ζ₁) := by
      simpa using hrc.mul (tendsto_const_nhds (x := ζ₁))
    have hu_tend : Tendsto (fun n ↦ u (diskToSector δ ((rn n : ℂ) * ζ₁))) atTop
        (𝓝 (u (diskToSector δ ζ₁))) :=
      (hu.continuousOn.continuousWithinAt hdp.2.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hdp.1.continuousAt.tendsto.comp hmul₁, Filter.Eventually.of_forall fun n ↦ by
          obtain ⟨_, hr_lt1, hζ₀_rn⟩ := hrn_bounds n
          have hrζ_lt1 : ‖(rn n : ℂ) * ζ₁‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
              ((norm_nonneg ζ₀).trans_lt hζ₀_rn).le, hζ₁_n, mul_one]; exact hr_lt1
          exact (diskToSector_props hδ0 hδπ hrζ_lt1.le
            (fun h ↦ by simp [h] at hrζ_lt1) (fun h ↦ by simp [h] at hrζ_lt1)).2.1⟩)
    have hmul₀ : Tendsto (fun n ↦ (rn n : ℂ)⁻¹ * ζ₀) atTop (𝓝 ζ₀) := by
      simpa using (hrc.inv₀ one_ne_zero).mul (tendsto_const_nhds (x := ζ₀))
    exact ((hpk_cont.tendsto.comp hmul₀).const_mul (2 * Real.pi)⁻¹).mul hu_tend
  have hK_int : IntegrableOn K (Set.Ioc 0 (2 * Real.pi)) volume :=
    hmaj_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hKn_meas hKn_tend) <| by
      filter_upwards [ae_all_iff.mpr hKn_bound, hKn_tend] with φ hle htend
      exact le_of_tendsto htend.norm (Filter.Eventually.of_forall hle)
  have hlim := tendsto_integral_of_dominated_convergence maj hKn_meas hmaj_int hKn_bound hKn_tend
  simp_rw [hint_rn] at hlim
  have hcov := circleIntegral_sectorKernel_eq hδ0 hδπ hz_int u
  have hint_lo := hcov.1.mp (hK_int.mono_set (Set.Ioo_subset_Ioc_self.trans
    (Set.Ioc_subset_Ioc_left Real.pi_pos.le)))
  have hint_up := hcov.2.2.1.mp (hK_int.mono_set (Set.Ioo_subset_Ioc_self.trans
    (Set.Ioc_subset_Ioc_right (by linarith only [Real.pi_pos]))))
  refine ⟨hint_lo, hint_up, ?_⟩
  rw [(tendsto_nhds_unique hlim tendsto_const_nhds).symm, setIntegral_Ioc_two_pi_split
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hK_int),
    hcov.2.1, hcov.2.2.2, ← MeasureTheory.integral_add hint_lo hint_up]

private lemma probReal_eq_of_bounded_continuous_expectation
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hXm : Measurable X)
    {μ : Measure ℝ} {s : Set ℝ} (hs : MeasurableSet s) {k₁ k₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : Measurable γ₁) (hγ₂ : Measurable γ₂) (hk₁_int : IntegrableOn k₁ s μ)
    (hk₂_int : IntegrableOn k₂ s μ) (hk₁_nn : ∀ t ∈ s, 0 ≤ k₁ t) (hk₂_nn : ∀ t ∈ s, 0 ≤ k₂ t)
    (hexp : ∀ {f : E → ℝ}, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
      ∫ ω, f (X ω) ∂P = ∫ t in s, (k₁ t * f (γ₁ t) + k₂ t * f (γ₂ t)) ∂μ)
    {K : Set E} (hKc : IsClosed K) (hKne : K.Nonempty) :
    P.real {ω | X ω ∈ K} = ∫ t in s, (k₁ t * K.indicator (fun _ ↦ (1 : ℝ)) (γ₁ t) +
      k₂ t * K.indicator (fun _ ↦ (1 : ℝ)) (γ₂ t)) ∂μ := by
  let fn : ℕ → E → ℝ := fun n x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x K)
  have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦ continuous_const.max
    (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt (s := K))))
  have hfn_b : ∀ n x, 0 ≤ fn n x ∧ fn n x ≤ 1 := fun n x ↦
    ⟨le_max_left _ _, max_le zero_le_one <| sub_le_self _ (mul_nonneg (by positivity)
      (Metric.infDist_nonneg))⟩
  have hfn_t : ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) x)) :=
    fun x ↦ by
      by_cases hx : x ∈ K
      · simp [fn, Metric.infDist_zero_of_mem hx, hx]
      · rw [Set.indicator_of_notMem hx]
        have hd_pos : 0 < Metric.infDist x K := (hKc.notMem_iff_infDist_pos hKne).mp hx
        obtain ⟨N, hN⟩ := exists_nat_gt ((Metric.infDist x K)⁻¹)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have := ((inv_lt_iff_one_lt_mul₀ hd_pos).mp (by
          linarith [(Nat.cast_le (α := ℝ)).mpr hn] : (Metric.infDist x K)⁻¹ < (n : ℝ) + 1)).le
        exact (max_eq_left (by linarith)).symm
  have hlhs : Tendsto (fun n ↦ ∫ ω, fn n (X ω) ∂P) atTop (𝓝 (P.real {ω | X ω ∈ K})) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((hfn_cont n).measurable.comp hXm).aestronglyMeasurable)
      (integrable_const (μ := P) 1)
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        change |fn n (X ω)| ≤ 1; rw [abs_of_nonneg (hfn_b n _).1]; exact (hfn_b n _).2)
      (Filter.Eventually.of_forall fun ω ↦ hfn_t (X ω))
    rwa [show (∫ ω, K.indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂P) = P.real {ω | X ω ∈ K} by
      rw [integral_congr_ae (g := (X ⁻¹' K).indicator fun _ ↦ (1 : ℝ))
          (Filter.Eventually.of_forall fun ω ↦ by by_cases h : X ω ∈ K <;> simp [h]),
        integral_indicator_const (μ := P) (1 : ℝ) (hKc.measurableSet.preimage hXm),
        smul_eq_mul, mul_one]; rfl] at hlim
  have hrhs := tendsto_integral_of_dominated_convergence (fun t ↦ k₁ t + k₂ t)
    (fun n ↦ (hk₁_int.aestronglyMeasurable.mul
        ((hfn_cont n).measurable.comp hγ₁).aestronglyMeasurable).add
      (hk₂_int.aestronglyMeasurable.mul ((hfn_cont n).measurable.comp hγ₂).aestronglyMeasurable))
    (hk₁_int.add hk₂_int)
    (fun n ↦ (ae_restrict_iff' hs).mpr <| Filter.Eventually.of_forall fun t ht ↦ by
      obtain ⟨b1_nn, b1_le⟩ := hfn_b n (γ₁ t); obtain ⟨b2_nn, b2_le⟩ := hfn_b n (γ₂ t)
      change |k₁ t * fn n (γ₁ t) + k₂ t * fn n (γ₂ t)| ≤ k₁ t + k₂ t
      rw [abs_of_nonneg (add_nonneg (mul_nonneg (hk₁_nn t ht) b1_nn)
        (mul_nonneg (hk₂_nn t ht) b2_nn))]
      exact add_le_add (mul_le_of_le_one_right (hk₁_nn t ht) b1_le)
        (mul_le_of_le_one_right (hk₂_nn t ht) b2_le))
    (Filter.Eventually.of_forall fun t ↦
      ((hfn_t (γ₁ t)).const_mul (k₁ t)).add ((hfn_t (γ₂ t)).const_mul (k₂ t)))
  simp_rw [fun n ↦ hexp (hfn_cont n) ⟨1, fun x ↦ by
    rw [abs_of_nonneg (hfn_b n x).1]; exact (hfn_b n x).2⟩] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Non-negativity and `Ioi 0`-integrability of the lower and upper sector Poisson kernels for
interior points `z ∈ interior (sector 0 δ)` (`0 < δ ≤ π`). -/
lemma sectorKernels_nonneg_and_integrable {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi)
    {z : ℂ} (hz : z ∈ interior (sector 0 δ)) :
    (∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ poissonSectorKernel z δ t ∧ 0 ≤ poissonSectorUpperKernel z δ t) ∧
      IntegrableOn (poissonSectorKernel z δ) (Set.Ioi 0) volume ∧
      IntegrableOn (poissonSectorUpperKernel z δ) (Set.Ioi 0) volume := by
  obtain ⟨hsuhp_eq, him_pos, _⟩ := (sectorToDisk_props hδ0 hδπ (interior_subset hz)).2.2.2.2.1 hz
  have him_zg : 0 < (z ^ ((Real.pi / δ : ℝ) : ℂ)).im := hsuhp_eq ▸ him_pos
  have hg_pos : 0 < Real.pi / δ := div_pos Real.pi_pos hδ0
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ poissonSectorKernel z δ t ∧ 0 ≤ poissonSectorUpperKernel z δ t := fun t ht ↦ by
    have hnum : 0 ≤ (Real.pi / δ) * t ^ (Real.pi / δ - 1) * (z ^ ((Real.pi / δ : ℝ) : ℂ)).im :=
      mul_nonneg (mul_nonneg hg_pos.le (Real.rpow_nonneg ht.le _)) him_zg.le
    exact ⟨by rw [poissonSectorKernel_def]; exact div_nonneg hnum (by positivity),
      by rw [poissonSectorUpperKernel_def]; exact div_nonneg hnum (by positivity)⟩
  obtain ⟨_, ha0, haδ⟩ := (interior_sector_zero_eq hδπ).subset hz
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := lem_poisson_integration_sector hδ0 hδπ (interior_subset hz) ha0 haδ
    (fun _ _ ↦ harmonicAt_const 1) <| (hasLogGrowthOnSector_def _ 0 δ).mpr
    ⟨⟨(Real.log 2)⁻¹, 2, inv_pos.mpr hlog2_pos, one_lt_two, fun w _ hw ↦ by
        rw [abs_of_pos one_pos, ← inv_mul_cancel₀ hlog2_pos.ne']
        exact mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hw)
          (inv_nonneg.mpr hlog2_pos.le)⟩,
      ⟨(Real.log 2)⁻¹, 1 / 2, inv_pos.mpr hlog2_pos, by norm_num, by norm_num, fun w hw_s hw ↦ by
        rw [abs_of_pos one_pos, ← inv_mul_cancel₀ hlog2_pos.ne']
        refine mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two ?_)
          (inv_nonneg.mpr hlog2_pos.le)
        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
        exact (inv_le_inv₀ (by norm_num) (norm_pos_iff.mpr (mem_sector_iff.mp hw_s).1)).mpr hw⟩⟩
  exact ⟨hnn, by simpa [mul_one] using h1.1, by simpa [mul_one] using h1.2.1⟩

private lemma sector_closure_diff_zero_subset {δ : ℝ} (hδπ : δ ≤ Real.pi) :
    closure (interior (sector 0 δ)) \ {0} ⊆ sector 0 δ := fun w₀ ⟨hw_cl, hw_ne⟩ ↦ by
  have hw_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw_ne
  set R : ℝ := max 2 (2 * max ‖w₀‖ ‖w₀‖⁻¹); have hR0 : 0 < R := two_pos.trans_le (le_max_left _ _)
  have hrb1 : 2 * ‖w₀‖⁻¹ ≤ R :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two).trans (le_max_right _ _)
  have hrb2 : 2 * ‖w₀‖ ≤ R :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two).trans (le_max_right _ _)
  have hw_O : w₀ ∈ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R} :=
    ⟨(inv_lt_comm₀ hR0 hw_pos).mpr (by linarith [inv_pos.mpr hw_pos]), by linarith⟩
  have hw_cl_tr : w₀ ∈ closure (truncSector R δ) := mem_closure_iff.mpr fun V hVo hwV ↦ by
    obtain ⟨ξ, hξVO, hξU⟩ := mem_closure_iff.mp hw_cl (V ∩ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
      (hVo.inter ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))) ⟨hwV, hw_O⟩
    exact ⟨ξ, hξVO.1, mem_truncSector_iff.mpr ⟨interior_subset hξU, hξVO.2.1.le, hξVO.2.2.le⟩⟩
  exact (mem_truncSector_iff.mp
    ((isCompact_truncSector hR0 hδπ).isClosed.closure_eq ▸ hw_cl_tr)).1

private lemma cor_poisson_sector_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W' : Fin 2 → ℝ≥0 → Ω → ℝ} (hW'_ind : IsIndepBrownian W' P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) {z : ℂ} (hz : z ∈ interior (sector 0 δ))
    {V : ℕ → Set ℂ} (hV_open : ∀ k, IsOpen (V k)) (hV_bdd : ∀ k, IsBounded (V k))
    (hV_cl : ∀ k, closure (V k) ⊆ interior (sector 0 δ)) (hV_mono : Monotone V)
    (hV_union : (⋃ k, V k) = interior (sector 0 δ))
    (hae_A : ∀ᵐ ω ∂P, firstExitTime (planarDisplacedBM z W') (interior (sector 0 δ)) ω < ⊤ ∧
      exitPt z W' (interior (sector 0 δ)) ω ∈ sector 0 δ \ interior (sector 0 δ))
    {f : ℂ → ℝ} (hf : Continuous f) {M : ℝ} (hM0 : 0 ≤ M) (hfM : ∀ w, |f w| ≤ M)
    (ψ : ℂ → ℝ) (hψ_cont : Continuous ψ) (hψ_b : ∀ ζ, 0 ≤ ψ ζ ∧ ψ ζ ≤ 1)
    (hψ_zero : ∀ c ∈ ({(1 : ℂ), -1} : Set ℂ),
      ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ ζ, ψ ζ ≤ C_c * dist ζ c) :
    ∫ ω, ψ (sectorToDisk δ (exitPt z W' (interior (sector 0 δ)) ω)) *
        f (exitPt z W' (interior (sector 0 δ)) ω) ∂P =
      ∫ s in Set.Ioi (0 : ℝ),
        (poissonSectorKernel z δ s * (ψ (sectorToDisk δ (s : ℂ)) * f (s : ℂ)) +
          poissonSectorUpperKernel z δ s *
            (ψ (sectorToDisk δ (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ))) *
              f (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ)))) := by
  let U := interior (sector 0 δ); let A := sector 0 δ \ U
  let G : ℂ → ℝ := fun ζ ↦ if ζ = 1 ∨ ζ = -1 then 0 else ψ ζ * f (diskToSector δ ζ)
  have hG_lim : ∀ c ∈ ({(1 : ℂ), -1} : Set ℂ), ContinuousAt G c := fun c hc ↦ by
    have hGc : G c = 0 := by rcases hc with rfl | rfl <;> simp [G]
    obtain ⟨C_c, hCc_nn, hψ_c⟩ := hψ_zero c hc
    rw [ContinuousAt, hGc]
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := fun ζ ↦ C_c * dist ζ c * M)
      (fun _ ↦ dist_nonneg) (fun ζ ↦ ?_) ?_)
    · rw [dist_zero_right, Real.norm_eq_abs]; dsimp [G]; split_ifs
      · rw [abs_zero]; positivity
      · rw [abs_mul, abs_of_nonneg (hψ_b ζ).1]
        exact mul_le_mul (hψ_c ζ) (hfM _) (abs_nonneg _) (mul_nonneg hCc_nn dist_nonneg)
    · have hlim_d : Tendsto (fun ζ : ℂ ↦ C_c * dist ζ c * M) (𝓝 c)
          (𝓝 (C_c * dist c c * M)) :=
        ((continuous_const.mul (continuous_id.dist continuous_const)).mul
          continuous_const).continuousAt
      simpa [dist_self] using hlim_d
  have hG_sph : ContinuousOn G (Metric.sphere 0 1) := fun ζ₁ hζ₁ ↦ by
    have hζ₁_n : ‖ζ₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₁
    by_cases h1 : ζ₁ = 1 ∨ ζ₁ = -1
    · exact (hG_lim ζ₁ (by simpa using h1)).continuousWithinAt
    · push Not at h1; have hdp := diskToSector_props hδ0 hδπ hζ₁_n.le h1.1 h1.2
      refine (((hψ_cont.continuousAt.mul
        (hf.continuousAt.comp hdp.1.continuousAt)).congr_of_eventuallyEq ?_)).continuousWithinAt
      filter_upwards [isOpen_compl_singleton.mem_nhds h1.1,
        isOpen_compl_singleton.mem_nhds h1.2] with ζ hζ1 hζm1
      change (if ζ = 1 ∨ ζ = -1 then 0 else ψ ζ * f (diskToSector δ ζ)) =
        ψ ζ * f (diskToSector δ ζ)
      rw [ite_eq_right]; push Not; exact ⟨hζ1, hζm1⟩
  have hG_bdd : ∀ ζ, |G ζ| ≤ M := fun ζ ↦ by
    dsimp [G]; split_ifs
    · rw [abs_zero]; exact hM0
    · rw [abs_mul, abs_of_nonneg (hψ_b ζ).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hψ_b ζ).2).trans (hfM _)
  obtain ⟨hH_harm, hH_bdd, hH_cw, hH_avg⟩ := diskHarmonicExt hG_sph hG_bdd
  let H : ℂ → ℝ := fun ζ ↦ if ‖ζ‖ < 1 then TauCeti.planarPoissonIntegral G 0 1 ζ else G ζ
  let Uf : ℂ → ℝ :=
    fun w ↦ if w ≠ 0 ∧ 0 ≤ Complex.arg w ∧ Complex.arg w ≤ δ then H (sectorToDisk δ w) else 0
  have hUf_eq : ∀ w ∈ sector 0 δ, Uf w = H (sectorToDisk δ w) :=
    fun w hw ↦ ite_eq_left (mem_sector_iff.mp hw)
  have hmap_cb : ∀ ξ ∈ sector 0 δ, sectorToDisk δ ξ ∈ Metric.closedBall 0 1 := fun ξ hξ ↦ by
    by_cases hξU : ξ ∈ U
    · exact Metric.ball_subset_closedBall (((sectorToDisk_props hδ0 hδπ hξ).2.2.2.2.1 hξU).2.2)
    · exact Metric.sphere_subset_closedBall (((sectorToDisk_props hδ0 hδπ hξ).2.2.2.2.2 hξU).1)
  have hUA_eq : U ∪ A = sector 0 δ := Set.union_sdiff_cancel interior_subset
  have hUf_A : ∀ w ∈ A, Uf w = ψ (sectorToDisk δ w) * f w ∧
      ContinuousWithinAt Uf (U ∪ A) w := fun w ⟨hw_s, hw_nU⟩ ↦ by
    have hwp := sectorToDisk_props hδ0 hδπ hw_s
    obtain ⟨hsph, hne1, hnem1⟩ := hwp.2.2.2.2.2 hw_nU
    have hnorm1 : ‖sectorToDisk δ w‖ = 1 :=
      by simpa [Metric.mem_sphere, dist_zero_right] using hsph
    refine ⟨?_, ((hH_cw _ hsph).comp hwp.1.continuousAt.continuousWithinAt
        fun ξ hξ ↦ hmap_cb ξ (hUA_eq ▸ hξ)).congr
        (fun ξ hξ ↦ hUf_eq ξ (hUA_eq ▸ hξ)) (hUf_eq w hw_s)⟩
    rw [hUf_eq w hw_s]; dsimp [H, G]
    rw [ite_eq_right (not_lt.mpr hnorm1.ge),
      ite_eq_right (by push Not; exact ⟨hne1, hnem1⟩), hwp.2.2.2.1]
  have hexh := integral_stopped_planarDisplacedBM_of_exhaustion hW'_ind hV_open hV_bdd hV_cl
    hV_mono hV_union hz hae_A
    (fun w hw ↦ by
      have hwp := sectorToDisk_props hδ0 hδπ (interior_subset hw)
      refine (harmonicAt_congr_nhds ?_).mpr
        (harmonicAt_comp_analyticAt (hH_harm _ (hwp.2.2.2.2.1 hw).2.2) hwp.1)
      filter_upwards [isOpen_interior.mem_nhds hw] with ξ hξ
      exact hUf_eq ξ (interior_subset hξ))
    (fun w hw ↦ (hUf_A w hw).2)
    (fun w hw ↦ by rw [hUf_eq w (hUA_eq ▸ hw)]; exact hH_bdd _ (hmap_cb _ (hUA_eq ▸ hw)))
  rw [← integral_congr_ae (by filter_upwards [hae_A] with ω ⟨_, hwA⟩; exact (hUf_A _ hwA).1),
    hexh]
  set ζ₀ := sectorToDisk δ z
  have hζ₀_b : ζ₀ ∈ Metric.ball 0 1 :=
    ((sectorToDisk_props hδ0 hδπ (interior_subset hz)).2.2.2.2.1 hz).2.2
  have hHz_eq : H (sectorToDisk δ z) = Real.circleAverage (poissonKernel 0 ζ₀ • G) 0 1 :=
    hH_avg ζ₀ hζ₀_b
  rw [hUf_eq z (interior_subset hz), hHz_eq, Real.circleAverage_def, smul_eq_mul]
  let KG : ℝ → ℝ :=
    fun φ ↦ (2 * Real.pi)⁻¹ * poissonKernel 0 ζ₀ (circleMap 0 1 φ) * G (circleMap 0 1 φ)
  have hKG_iv : IntervalIntegrable KG volume 0 (2 * Real.pi) :=
    (((continuous_const.mul ((TauCeti.continuousOn_poissonKernel (s := Metric.sphere 0 1)
      (fun hs ↦ (Metric.mem_ball.mp hζ₀_b).ne (Metric.mem_sphere.mp hs))).comp_continuous
        (continuous_circleMap 0 1) fun _ ↦ by simp)).mul
      (hG_sph.comp_continuous (continuous_circleMap 0 1)
        fun _ ↦ by simp)).intervalIntegrable _ _)
  rw [show (2 * Real.pi)⁻¹ * (∫ φ in 0..2 * Real.pi, (poissonKernel 0 ζ₀ • G) (circleMap 0 1 φ)) =
      ∫ φ in 0..2 * Real.pi, KG φ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        dsimp [KG, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, setIntegral_Ioc_two_pi_split hKG_iv]
  let Φ : ℂ → ℝ := fun w ↦ ψ (sectorToDisk δ w) * f w
  let Kf : ℝ → ℝ := fun φ ↦
    (2 * Real.pi)⁻¹ * poissonKernel 0 ζ₀ (circleMap 0 1 φ) *
      Φ (diskToSector δ (circleMap 0 1 φ))
  have hKG_eq : ∀ {s : Set ℝ}, s ⊆ Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) →
      EqOn KG Kf s := fun hsub φ hφ ↦ by
    obtain ⟨h1, hm1⟩ := circleMap_ne_one_neg_one (hsub hφ)
    have hsph : ‖circleMap 0 1 φ‖ ≤ 1 := by simp [norm_circleMap_zero]
    have hdp := diskToSector_props hδ0 hδπ hsph h1 hm1
    dsimp [KG, Kf, Φ, G]; simp [h1, hm1, hdp.2.2.2.1]
  have hcov := circleIntegral_sectorKernel_eq hδ0 hδπ hz Φ
  have hKG_int : IntegrableOn KG (Set.Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hKG_iv
  have hint_lo := hcov.1.mp ((hKG_int.mono_set (Set.Ioo_subset_Ioc_self.trans
    (Set.Ioc_subset_Ioc_left Real.pi_pos.le))).congr_fun
      (hKG_eq Set.subset_union_right) measurableSet_Ioo)
  have hint_up := hcov.2.2.1.mp ((hKG_int.mono_set (Set.Ioo_subset_Ioc_self.trans
    (Set.Ioc_subset_Ioc_right (by linarith only [Real.pi_pos])))).congr_fun
      (hKG_eq Set.subset_union_left) measurableSet_Ioo)
  rw [setIntegral_congr_fun measurableSet_Ioo (hKG_eq Set.subset_union_right),
    setIntegral_congr_fun measurableSet_Ioo (hKG_eq Set.subset_union_left),
    hcov.2.1, hcov.2.2.2, ← MeasureTheory.integral_add hint_lo hint_up]

private lemma cor_poisson_sector_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W' : Fin 2 → ℝ≥0 → Ω → ℝ} (hW'_ind : IsIndepBrownian W' P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) {z : ℂ} (hz : z ∈ interior (sector 0 δ))
    (hB'_meas : ∀ {U : Set ℂ}, IsOpen U → Measurable (exitPt z W' U))
    (hae_A : ∀ᵐ ω ∂P, firstExitTime (planarDisplacedBM z W') (interior (sector 0 δ)) ω < ⊤ ∧
      exitPt z W' (interior (sector 0 δ)) ω ∈ sector 0 δ \ interior (sector 0 δ))
    {f : ℂ → ℝ} (hf : Continuous f) (hfb : ∃ M : ℝ, ∀ w : ℂ, |f w| ≤ M) :
    ∫ ω : Ω, f (exitPt z W' (interior (sector 0 δ)) ω) ∂P = ∫ s in Set.Ioi (0 : ℝ),
      (poissonSectorKernel z δ s * f (s : ℂ) +
        poissonSectorUpperKernel z δ s * f (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ))) := by
  have := hW'_ind.toIsIndepPreBrownian.isProbabilityMeasure
  set U := interior (sector 0 δ); set A := sector 0 δ \ U
  obtain ⟨hker_nn, hker1_int, hker2_int⟩ := sectorKernels_nonneg_and_integrable hδ0 hδπ hz
  let r : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  let V : ℕ → Set ℂ := fun k ↦ {w ∈ U | ‖sectorToDisk δ w‖ < r k}
  have hr_lt1 : ∀ k, r k < 1 := fun k ↦ by
    dsimp [r]; linarith [show (0 : ℝ) < ((k : ℝ) + 2)⁻¹ by positivity]
  have hV_sub : ∀ k, V k ⊆ diskToSector δ '' Metric.closedBall 0 (r k) := fun k w hw ↦
    ⟨sectorToDisk δ w, mem_closedBall_zero_iff.mpr hw.2.le,
      (sectorToDisk_props hδ0 hδπ (interior_subset hw.1)).2.2.2.1⟩
  have him_cp : ∀ k, IsCompact (diskToSector δ '' Metric.closedBall 0 (r k)) := fun k ↦
    (isCompact_closedBall 0 (r k)).image_of_continuousOn fun ζ hζ ↦
      have hlt : ‖ζ‖ < 1 := (mem_closedBall_zero_iff.mp hζ).trans_lt (hr_lt1 k)
      (diskToSector_props hδ0 hδπ hlt.le (fun h ↦ by simp [h] at hlt)
        (fun h ↦ by simp [h] at hlt)).1.continuousAt.continuousWithinAt
  have hV_open : ∀ k, IsOpen (V k) := fun k ↦ isOpen_iff_mem_nhds.mpr fun w hw ↦
    Filter.inter_mem (isOpen_interior.mem_nhds hw.1)
      (((sectorToDisk_props hδ0 hδπ (interior_subset hw.1)).1.continuousAt.norm).preimage_mem_nhds
        (Iio_mem_nhds hw.2))
  have hV_cl : ∀ k, closure (V k) ⊆ U := fun k ↦
    ((him_cp k).isClosed.closure_subset_iff.mpr (hV_sub k)).trans fun _ ⟨ζ, hζ, heq⟩ ↦ by
      have hlt : ‖ζ‖ < 1 := (mem_closedBall_zero_iff.mp hζ).trans_lt (hr_lt1 k)
      exact heq ▸ (diskToSector_props hδ0 hδπ hlt.le
        (fun h ↦ by simp [h] at hlt) (fun h ↦ by simp [h] at hlt)).2.2.2.2 hlt
  have hV_mono : Monotone V := fun i j hij _ hw ↦ ⟨hw.1, hw.2.trans_le <| by
    have hij_r : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by
      linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]
    dsimp [r]; linarith [inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 2) hij_r]⟩
  have hV_union : (⋃ k, V k) = U := by
    ext w; rw [Set.mem_iUnion]; refine ⟨fun ⟨n, hw⟩ ↦ hw.1, fun hw ↦ ?_⟩
    have hlt1 : ‖sectorToDisk δ w‖ < 1 := mem_ball_zero_iff.mp
      ((sectorToDisk_props hδ0 hδπ (interior_subset hw)).2.2.2.2.1 hw).2.2
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - ‖sectorToDisk δ w‖)⁻¹)
    exact ⟨n, hw, by
      have h1 : ((n : ℝ) + 2)⁻¹ < 1 - ‖sectorToDisk δ w‖ :=
        (inv_lt_comm₀ (sub_pos.mpr hlt1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mp
          (by linarith [hn])
      change ‖sectorToDisk δ w‖ < 1 - ((n : ℝ) + 2)⁻¹; linarith⟩
  have hstd_meas : Measurable (sectorToDisk δ) := by
    change Measurable fun w ↦ cayley (Complex.I *
      (Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * w) ^ ((Real.pi / δ : ℝ) : ℂ))
    dsimp [cayley]
    refine Measurable.div (Measurable.sub ?_ measurable_const)
      (Measurable.add ?_ measurable_const) <;>
    exact measurable_const.mul ((measurable_const.mul measurable_id).pow measurable_const)
  obtain ⟨M₀, hfM₀⟩ := hfb; set M : ℝ := max 0 M₀
  have hM0 : 0 ≤ M := le_max_left 0 M₀
  have hfM : ∀ w, |f w| ≤ M := fun w ↦ (hfM₀ w).trans (le_max_right _ _)
  let ψ : ℕ → ℂ → ℝ := fun n ζ ↦
    min 1 (((n : ℝ) + 1) * dist ζ 1) * min 1 (((n : ℝ) + 1) * dist ζ (-1))
  have hψ_cont : ∀ n, Continuous (ψ n) := fun n ↦ by dsimp [ψ]; fun_prop
  have hψ_b : ∀ n ζ, 0 ≤ ψ n ζ ∧ ψ n ζ ≤ 1 := fun n ζ ↦
    ⟨mul_nonneg (le_min zero_le_one (by positivity)) (le_min zero_le_one (by positivity)),
      (mul_le_of_le_one_right (le_min zero_le_one (by positivity)) (min_le_left _ _)).trans
        (min_le_left _ _)⟩
  have hψ_zero : ∀ n : ℕ, ∀ c ∈ ({(1 : ℂ), -1} : Set ℂ),
      ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ ζ, ψ n ζ ≤ C_c * dist ζ c := fun n c hc ↦ by
    refine ⟨(n : ℝ) + 1, by positivity, fun ζ ↦ ?_⟩
    rcases hc with rfl | rfl
    · exact (mul_le_of_le_one_right (le_min zero_le_one (by positivity))
        (min_le_left _ _)).trans (min_le_right _ _)
    · exact (mul_le_of_le_one_left (le_min zero_le_one (by positivity))
        (min_le_left _ _)).trans (min_le_right _ _)
  have hψ_tend : ∀ {ζ : ℂ}, ζ ≠ 1 → ζ ≠ -1 → Tendsto (fun n ↦ ψ n ζ) atTop (𝓝 1) :=
    fun {ζ} h1 hm1 ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (max (dist ζ 1)⁻¹ (dist ζ (-1))⁻¹)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hn_gt : max (dist ζ 1)⁻¹ (dist ζ (-1))⁻¹ < (n : ℝ) + 1 := by
        linarith [(Nat.cast_le (α := ℝ)).mpr hn]
      have hd1 : 1 ≤ ((n : ℝ) + 1) * dist ζ 1 :=
        (inv_le_iff_one_le_mul₀ (dist_pos.mpr h1)).mp ((le_max_left _ _).trans_lt hn_gt).le
      have hd2 : 1 ≤ ((n : ℝ) + 1) * dist ζ (-1) :=
        (inv_le_iff_one_le_mul₀ (dist_pos.mpr hm1)).mp ((le_max_right _ _).trans_lt hn_gt).le
      dsimp [ψ]; rw [min_eq_left hd1, min_eq_left hd2, mul_one]
  have hstep : ∀ n : ℕ, ∫ ω, ψ n (sectorToDisk δ (exitPt z W' U ω)) *
      f (exitPt z W' U ω) ∂P = ∫ s in Set.Ioi (0 : ℝ),
        (poissonSectorKernel z δ s * (ψ n (sectorToDisk δ (s : ℂ)) * f (s : ℂ)) +
          poissonSectorUpperKernel z δ s * (ψ n (sectorToDisk δ
            (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ))) *
            f (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ)))) := fun n ↦
    cor_poisson_sector_step hW'_ind hδ0 hδπ hz hV_open
      (fun k ↦ (him_cp k).isBounded.subset (hV_sub k)) hV_cl hV_mono hV_union hae_A hf hM0 hfM
      (ψ n) (hψ_cont n) (hψ_b n) (hψ_zero n)
  have hray_tend : ∀ {w : ℂ}, w ∈ A →
      Tendsto (fun n ↦ ψ n (sectorToDisk δ w) * f w) atTop (𝓝 (f w)) := fun {w} hwA ↦ by
    obtain ⟨_, hne1, hnem1⟩ := (sectorToDisk_props hδ0 hδπ hwA.1).2.2.2.2.2 hwA.2
    simpa [one_mul] using (hψ_tend hne1 hnem1).mul tendsto_const_nhds
  have hae_lhs_tend : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ψ n (sectorToDisk δ (exitPt z W' U ω)) * f (exitPt z W' U ω))
        atTop (𝓝 (f (exitPt z W' U ω))) := by
    filter_upwards [hae_A] with ω ⟨_, hwA⟩; exact hray_tend hwA
  have hlhs := tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((((hψ_cont n).measurable.comp hstd_meas).mul hf.measurable).comp
      (hB'_meas isOpen_interior)).aestronglyMeasurable) (integrable_const M)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      change |ψ n (sectorToDisk δ (exitPt z W' U ω)) * f (exitPt z W' U ω)| ≤ M
      rw [abs_mul, abs_of_nonneg (hψ_b n _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hψ_b n _).2).trans (hfM _))
    hae_lhs_tend
  have hmemA_lo : ∀ s ∈ Set.Ioi (0 : ℝ), (s : ℂ) ∈ A := fun s hs ↦
    ⟨mem_sector_iff.mpr ⟨Complex.ofReal_ne_zero.mpr hs.ne',
      by rw [Complex.arg_ofReal_of_nonneg hs.le],
      by rw [Complex.arg_ofReal_of_nonneg hs.le]; exact hδ0.le⟩,
      fun h ↦ by
        have := ((interior_sector_zero_eq hδπ).subset h).2.1
        rw [Complex.arg_ofReal_of_nonneg hs.le] at this; exact this.false⟩
  have hmemA_up : ∀ s ∈ Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ) ∈ A :=
    fun s hs ↦ by
      have htu_p := norm_and_arg_polar hs (by linarith [Real.pi_pos]) hδπ
      rw [mul_comm (s : ℂ)] at htu_p
      refine ⟨mem_sector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _)
        (Complex.ofReal_ne_zero.mpr hs.ne'), by rw [htu_p.2]; exact hδ0.le, by rw [htu_p.2]⟩,
        fun h ↦ ?_⟩
      have := ((interior_sector_zero_eq hδπ).subset h).2.2
      rw [htu_p.2] at this; exact this.false
  have hrhs := tendsto_integral_of_dominated_convergence
    (fun s ↦ M * (poissonSectorKernel z δ s + poissonSectorUpperKernel z δ s))
    (fun n ↦ (hker1_int.aestronglyMeasurable.mul
      ((((hψ_cont n).measurable.comp hstd_meas).mul hf.measurable).comp
        Complex.continuous_ofReal.measurable).aestronglyMeasurable).add
      (hker2_int.aestronglyMeasurable.mul
        ((((hψ_cont n).measurable.comp hstd_meas).mul hf.measurable).comp
          (continuous_const.mul Complex.continuous_ofReal).measurable).aestronglyMeasurable))
    ((hker1_int.add hker2_int).const_mul M)
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioi).mpr <| Filter.Eventually.of_forall fun s hs ↦ by
      obtain ⟨hk1, hk2⟩ := hker_nn s hs
      have h1 : |poissonSectorKernel z δ s * (ψ n (sectorToDisk δ (s : ℂ)) * f (s : ℂ))| ≤
          M * poissonSectorKernel z δ s := by
        rw [abs_mul, abs_of_nonneg hk1, abs_mul, abs_of_nonneg (hψ_b n _).1, mul_comm]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
          (hψ_b n _).2).trans (hfM _)) hk1
      have h2 : |poissonSectorUpperKernel z δ s *
          (ψ n (sectorToDisk δ (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ))) *
            f (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ)))| ≤
          M * poissonSectorUpperKernel z δ s := by
        rw [abs_mul, abs_of_nonneg hk2, abs_mul, abs_of_nonneg (hψ_b n _).1, mul_comm]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
          (hψ_b n _).2).trans (hfM _)) hk2
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr <| Filter.Eventually.of_forall fun s hs ↦
      ((hray_tend (hmemA_lo s hs)).const_mul _).add ((hray_tend (hmemA_up s hs)).const_mul _))
  exact tendsto_nhds_unique (hlhs.congr hstep) hrhs

/-- Corollary 27 (Appendix A): Brownian exit density on a sector
$S(0, \delta)$ ($\delta \in (0, \pi]$). For planar Brownian motion started at
$z \in \mathrm{int}(S(0, \delta))$, bounded continuous functions on $\mathbb{C}$ integrate at
first exit against `poissonSectorKernel` and `poissonSectorUpperKernel`, and the exit
probabilities along intervals $[a, b] \subset (0, \infty)$ on the lower and upper rays are given
by their respective integrals. -/
theorem cor_poisson_sector {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) {z : ℂ} (hz : z ∈ interior (sector 0 δ)) :
    let B := planarDisplacedBM z W; let T := firstExitTime B (interior (sector 0 δ))
    (∀ {f : ℂ → ℝ}, Continuous f → (∃ M : ℝ, ∀ w : ℂ, |f w| ≤ M) →
      ∫ ω : Ω, f (B ((T ω).untopD 0) ω) ∂P = ∫ s in Set.Ioi (0 : ℝ),
        (poissonSectorKernel z δ s * f (s : ℂ) +
          poissonSectorUpperKernel z δ s * f (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ)))) ∧
    (∀ {a b : ℝ}, 0 < a → a ≤ b →
      P.real {ω : Ω | B ((T ω).untopD 0) ω ∈ (fun s : ℝ ↦ (s : ℂ)) '' Set.Icc a b} =
        ∫ s in Set.Icc a b, poissonSectorKernel z δ s) ∧
    (∀ {a b : ℝ}, 0 < a → a ≤ b →
      P.real {ω : Ω | B ((T ω).untopD 0) ω ∈
          (fun s : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ)) '' Set.Icc a b} =
        ∫ s in Set.Icc a b, poissonSectorUpperKernel z δ s) := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure; dsimp only
  set U := interior (sector 0 δ); set A := sector 0 δ \ U
  obtain ⟨W', hW'_ind, hB'_cont, hB'_zero, hB'_meas, _, hB'_ae⟩ :=
    exists_clean_planarDisplacedBM hW z
  have hae_A : ∀ᵐ ω ∂P, firstExitTime (planarDisplacedBM z W') U ω < ⊤ ∧ exitPt z W' U ω ∈ A := by
    filter_upwards [ae_exit_sector_zero hW'_ind hδ0 hδπ hz] with ω ⟨hfin, hne0⟩
    have hfr := mem_frontier_of_firstExitTime_lt_top isOpen_interior (hB'_cont ω)
      (by rw [hB'_zero ω]; exact hz) hfin
    exact ⟨hfin, sector_closure_diff_zero_subset hδπ ⟨hfr.1, hne0⟩,
      by simpa [U, interior_interior] using hfr.2⟩
  obtain ⟨hker_nn, hker1_int, hker2_int⟩ := sectorKernels_nonneg_and_integrable hδ0 hδπ hz
  have hexp_B' : ∀ {f : ℂ → ℝ}, Continuous f → (∃ M : ℝ, ∀ w : ℂ, |f w| ≤ M) →
      ∫ ω : Ω, f (exitPt z W' U ω) ∂P = ∫ s in Set.Ioi (0 : ℝ),
        (poissonSectorKernel z δ s * f (s : ℂ) +
          poissonSectorUpperKernel z δ s * f (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ))) :=
    fun hf hfb ↦
      cor_poisson_sector_expectation hW'_ind hδ0 hδπ hz hB'_meas hae_A hf hfb
  have hdisj_rays : ∀ {s t : ℝ}, 0 < s → 0 < t →
      Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ) ≠ (t : ℂ) := fun {s t} hs ht heq ↦ by
    have harg1 := (norm_and_arg_polar hs (by linarith [Real.pi_pos]) hδπ).2
    rw [mul_comm (s : ℂ), heq, Complex.arg_ofReal_of_nonneg ht.le] at harg1; linarith
  have hprob_ray : ∀ {a b : ℝ} {c : ℂ}, 0 < a → a ≤ b →
      P.real {ω : Ω | exitPt z W U ω ∈ (fun s : ℝ ↦ c * (s : ℂ)) '' Set.Icc a b} =
        ∫ s in Set.Ioi (0 : ℝ), (poissonSectorKernel z δ s *
            ((fun t : ℝ ↦ c * (t : ℂ)) '' Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (s : ℂ) +
          poissonSectorUpperKernel z δ s *
            ((fun t : ℝ ↦ c * (t : ℂ)) '' Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))
              (Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ))) := fun {a b c} ha hab ↦ by
    rw [exitPt_probReal_eq (hB'_ae U)]
    exact probReal_eq_of_bounded_continuous_expectation (X := exitPt z W' U)
      (γ₁ := fun s : ℝ ↦ (s : ℂ)) (γ₂ := fun s : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ))
      (hB'_meas isOpen_interior) measurableSet_Ioi Complex.continuous_ofReal.measurable
      (by fun_prop : Measurable fun s : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ))
      hker1_int hker2_int (fun s hs ↦ (hker_nn s hs).1) (fun s hs ↦ (hker_nn s hs).2) hexp_B'
      (isCompact_Icc.image (continuous_const.mul Complex.continuous_ofReal)).isClosed
      ⟨_, a, ⟨le_rfl, hab⟩, rfl⟩
  refine ⟨fun {f} hf hfb ↦ ?_, fun {a b} ha hab ↦ ?_, fun {a b} ha hab ↦ ?_⟩
  · rw [integral_congr_ae (by filter_upwards [hB'_ae U] with ω ⟨_, hp⟩; exact congrArg f hp)]
    exact hexp_B' hf hfb
  · have hpr := hprob_ray (c := 1) ha hab; simp only [one_mul] at hpr; rw [hpr]
    rw [show (∫ s in Set.Ioi (0 : ℝ), _) =
          ∫ s in Set.Ioi (0 : ℝ), (Set.Icc a b).indicator (poissonSectorKernel z δ) s from
        setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          have hnot : Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ) ∉
              (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc a b := by
            rintro ⟨t, ht, heq⟩; exact hdisj_rays hs (ha.trans_le ht.1) heq.symm
          have hm : (s : ℂ) ∈ (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc a b ↔ s ∈ Set.Icc a b :=
            ⟨by rintro ⟨t, ht, heq⟩; rwa [← Complex.ofReal_injective heq], fun h ↦ ⟨s, h, rfl⟩⟩
          rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
          by_cases h : s ∈ Set.Icc a b <;> simp [h, hm.mpr, mt hm.mp],
      MeasureTheory.setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr fun s (hs : s ∈ Set.Icc a b) ↦ ha.trans_le hs.1]
  · rw [hprob_ray (c := Complex.exp (Complex.I * (δ : ℂ))) ha hab,
      show (∫ s in Set.Ioi (0 : ℝ), _) =
          ∫ s in Set.Ioi (0 : ℝ), (Set.Icc a b).indicator (poissonSectorUpperKernel z δ) s from
        setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          have hnot : (s : ℂ) ∉
              (fun t : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ)) '' Set.Icc a b := by
            rintro ⟨t, ht, heq⟩; exact hdisj_rays (ha.trans_le ht.1) hs heq
          have hm : Complex.exp (Complex.I * (δ : ℂ)) * (s : ℂ) ∈
              (fun t : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ)) '' Set.Icc a b ↔
              s ∈ Set.Icc a b :=
            ⟨by rintro ⟨t, ht, heq⟩
                rwa [← Complex.ofReal_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)],
              fun h ↦ ⟨s, h, rfl⟩⟩
          rw [Set.indicator_of_notMem hnot, mul_zero, zero_add]
          by_cases h : s ∈ Set.Icc a b <;> simp [h, hm.mpr, mt hm.mp],
      MeasureTheory.setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr fun s (hs : s ∈ Set.Icc a b) ↦ ha.trans_le hs.1]

/-- Fact 26 (Appendix A): Brownian exit density on the upper half-plane
$\mathbb{H}$. For planar Brownian motion started at $z \in \mathbb{H}$, bounded continuous
functions of $\mathrm{Re}(B_T)$ integrate against `poissonUHPKernel z`, and
$\mathbb{P}(\mathrm{Re}(B_T) \in [a, b]) = \int_a^b P_{\mathbb{H}, z}(s)\,ds$ for all $a \leq b$.
-/
theorem fact_UHP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    let B := planarDisplacedBM z W; let T := firstExitTime B upperHalfPlaneSet
    (∀ {f : ℝ → ℝ}, Continuous f → (∃ M : ℝ, ∀ s : ℝ, |f s| ≤ M) →
      ∫ ω : Ω, f (B ((T ω).untopD 0) ω).re ∂P = ∫ s : ℝ, poissonUHPKernel z s * f s) ∧
    (∀ {a b : ℝ}, a ≤ b → P.real {ω : Ω | (B ((T ω).untopD 0) ω).re ∈ Set.Icc a b} =
      ∫ s in Set.Icc a b, poissonUHPKernel z s) := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure; dsimp only
  have huhp_eq : upperHalfPlaneSet = interior (sector 0 Real.pi) := by
    ext w; simp only [mem_upperHalfPlaneSet_iff, interior_sector_zero_eq le_rfl,
      im_pos_iff_arg_in_zero_pi, Set.mem_ofPred_eq]
  have hz_sec : z ∈ interior (sector 0 Real.pi) := huhp_eq ▸ hz
  have him_z : 0 < z.im := mem_upperHalfPlaneSet_iff.mp hz
  have hk_nn : ∀ s : ℝ, 0 ≤ poissonUHPKernel z s :=
    fun s ↦ by rw [poissonUHPKernel_def]; exact div_nonneg him_z.le (by positivity)
  have hk_lo : ∀ s ∈ Set.Ioi (0 : ℝ), poissonSectorKernel z Real.pi s = poissonUHPKernel z s :=
    fun s _ ↦ by
      rw [poissonSectorKernel_def, poissonUHPKernel_def, div_self Real.pi_ne_zero]; simp
  have hk_up :
      ∀ s ∈ Set.Ioi (0 : ℝ), poissonSectorUpperKernel z Real.pi s = poissonUHPKernel z (-s) :=
    fun s _ ↦ by
      rw [poissonSectorUpperKernel_def, poissonUHPKernel_def, div_self Real.pi_ne_zero]
      simp [sub_neg_eq_add]
  have hneg_img : (fun s : ℝ ↦ -s) '' Set.Ioi 0 = Set.Iio 0 := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨by rintro ⟨t, ht, rfl⟩; linarith, fun hs ↦ ⟨-s, by linarith, neg_neg s⟩⟩
  have hneg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ -x) (-1) (Set.Ioi 0) s :=
    fun s _ ↦ (hasDerivAt_id s).neg.hasDerivWithinAt
  have hneg_anti : AntitoneOn (fun x : ℝ ↦ -x) (Set.Ioi 0) := fun _ _ _ _ h ↦ neg_le_neg h
  obtain ⟨hsec_cor, _⟩ := cor_poisson_sector hW Real.pi_pos le_rfl hz_sec
  have hexp_uhp : ∀ {f : ℝ → ℝ}, Continuous f → (∃ M : ℝ, ∀ s : ℝ, |f s| ≤ M) →
      ∫ ω : Ω, f (exitPt z W upperHalfPlaneSet ω).re ∂P =
        ∫ s : ℝ, poissonUHPKernel z s * f s := by
    intro f hf ⟨M, hfM⟩; simp only [exitPt_def]
    rw [huhp_eq, hsec_cor (f := fun w ↦ f w.re) (hf.comp Complex.continuous_re)
      ⟨M, fun w ↦ hfM w.re⟩]
    obtain ⟨_, hk1_int, hk2_int⟩ := sectorKernels_nonneg_and_integrable Real.pi_pos le_rfl hz_sec
    have hdom : ∀ {g : ℝ → ℝ} {k : ℝ → ℝ}, IntegrableOn k (Set.Ioi 0) volume →
        EqOn k (fun s ↦ poissonUHPKernel z (g s)) (Set.Ioi 0) → Continuous g →
        (∀ s, |f (g s)| ≤ M) →
        IntegrableOn (fun s ↦ poissonUHPKernel z (g s) * f (g s)) (Set.Ioi 0) volume :=
      fun {g k} hk heq hg hfb ↦ ((hk.congr_fun heq measurableSet_Ioi).const_mul (max 0 M)).mono'
        ((hk.congr_fun heq measurableSet_Ioi).aestronglyMeasurable.mul
          (hf.comp hg).measurable.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).mpr <| Filter.Eventually.of_forall fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn (g s)), mul_comm]
          exact mul_le_mul_of_nonneg_right ((hfb s).trans (le_max_right 0 M)) (hk_nn (g s)))
    have hf1_int := hdom hk1_int hk_lo continuous_id hfM
    have hf2_int_pos := hdom hk2_int hk_up continuous_neg (fun s ↦ hfM (-s))
    rw [show (∫ s in Set.Ioi (0 : ℝ), _) =
        ∫ s in Set.Ioi (0 : ℝ), (poissonUHPKernel z s * f s + poissonUHPKernel z (-s) * f (-s))
      from setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [hk_lo s hs, hk_up s hs, Complex.ofReal_re,
          show (Complex.exp (Complex.I * (Real.pi : ℂ)) * (s : ℂ)).re = -s by
            rw [mul_comm Complex.I, Complex.exp_pi_mul_I]; simp],
      MeasureTheory.integral_add hf1_int hf2_int_pos]
    have hf2_int_neg : IntegrableOn (fun s ↦ poissonUHPKernel z s * f s) (Set.Iio 0) volume := by
      rw [← hneg_img,
        MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
          measurableSet_Ioi hneg_deriv hneg_anti]
      simpa using hf2_int_pos
    rw [show (∫ s in Set.Ioi (0 : ℝ), poissonUHPKernel z (-s) * f (-s)) =
          ∫ s in Set.Iio (0 : ℝ), poissonUHPKernel z s * f s by
        rw [← hneg_img, MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitoneOn
          measurableSet_Ioi hneg_deriv hneg_anti]; simp,
      add_comm, ← MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun s hs1 hs2 ↦ lt_asymm hs1 hs2)
        measurableSet_Ioi hf2_int_neg hf1_int,
      MeasureTheory.setIntegral_congr_set (Filter.eventuallyEqSet_univ.mpr <| mem_ae_iff.mpr <| by
        rw [show (Set.Iio (0 : ℝ) ∪ Set.Ioi 0)ᶜ = ({0} : Set ℝ) by ext s; simp [le_antisymm_iff]]
        exact MeasureTheory.measure_singleton 0), MeasureTheory.setIntegral_univ]
  refine ⟨hexp_uhp, fun {a b} hab ↦ ?_⟩
  obtain ⟨W', _, _, _, hB'_meas, _, hB'_ae⟩ := exists_clean_planarDisplacedBM hW z
  let X' : Ω → ℝ := fun ω ↦ (exitPt z W' upperHalfPlaneSet ω).re
  have hk_int : Integrable (poissonUHPKernel z) volume := by
    obtain ⟨_, hk1_int, hk2_int⟩ := sectorKernels_nonneg_and_integrable Real.pi_pos le_rfl hz_sec
    have hpos : IntegrableOn (poissonUHPKernel z) (Set.Ioi 0) volume :=
      hk1_int.congr_fun hk_lo measurableSet_Ioi
    have hneg : IntegrableOn (poissonUHPKernel z) (Set.Iio 0) volume := by
      rw [← hneg_img, MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
        measurableSet_Ioi hneg_deriv hneg_anti]
      simpa using hk2_int.congr_fun hk_up measurableSet_Ioi
    exact integrableOn_univ.mp <| (hneg.union hpos).congr_set_ae
      (Filter.eventuallyEqSet_univ.mpr <| mem_ae_iff.mpr <| by
        rw [show (Set.Iio (0 : ℝ) ∪ Set.Ioi 0)ᶜ = ({0} : Set ℝ) by ext s; simp [le_antisymm_iff]]
        exact MeasureTheory.measure_singleton 0).symm
  have hmeq : P.real {ω : Ω | (exitPt z W upperHalfPlaneSet ω).re ∈ Set.Icc a b} =
      P.real {ω : Ω | X' ω ∈ Set.Icc a b} :=
    exitPt_probReal_eq (A := Complex.re ⁻¹' Set.Icc a b) (hB'_ae upperHalfPlaneSet)
  simp only [exitPt_def] at hmeq; rw [hmeq]
  rw [probReal_eq_of_bounded_continuous_expectation (X := X') (K := Set.Icc a b)
      (Complex.continuous_re.measurable.comp (hB'_meas (huhp_eq ▸ isOpen_interior)))
      MeasurableSet.univ measurable_id measurable_id hk_int.integrableOn integrableOn_zero
      (fun s _ ↦ hk_nn s) (fun _ _ ↦ le_rfl)
      (fun {f} hf hfb ↦ by
        have hcon : ∫ ω, f (X' ω) ∂P = ∫ ω, f (exitPt z W upperHalfPlaneSet ω).re ∂P :=
          integral_congr_ae <| by
            filter_upwards [hB'_ae upperHalfPlaneSet] with ω ⟨_, hp⟩; dsimp [X']; rw [hp]
        rw [hcon, hexp_uhp hf hfb, MeasureTheory.setIntegral_univ]; simp)
      isClosed_Icc (Set.nonempty_Icc.mpr hab)]
  simp only [zero_mul, add_zero, MeasureTheory.setIntegral_univ, id_eq]
  rw [show (fun s : ℝ ↦ poissonUHPKernel z s * (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) s) =
        (Set.Icc a b).indicator (poissonUHPKernel z) by
      ext s; by_cases hs : s ∈ Set.Icc a b <;> simp [hs],
    MeasureTheory.integral_indicator measurableSet_Icc]

end Papers.arxiv_2102_07699

end

end
