module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Sharp lower bounds for moments
   of $\zeta'(\rho)$", arXiv:2106.03057, https://arxiv.org/abs/2106.03057. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.MilinovichNgPillar
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stationary-Phase Integral and Lemma 3.8 Counterexamples

This module formalizes the stationary-phase Mellin integral evaluation (Lemma 3.8, `lem_stph`)
and two counterexamples (`not_lem_stph_pos_phase` and `not_lem_stph_small_kappa`, under standard
Lean axioms only) documenting the phase-sign and abscissa discrepancies in the source statement from
Peng Gao's paper *Sharp lower bounds for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`,
`BoundsDerZetafcn.tex`, Subsection 3.7).

## Main declarations

* `lem_stph`: stationary-phase integral evaluation for `χ(1 - s) r^{-s}` on `1 / 2 ≤ κ₀ ≤ κ ≤ 2`.
* `not_lem_stph_pos_phase`: counterexample (under standard Lean axioms) showing `exp (+2π i r)`
  fails at `κ = 1`.
* `not_lem_stph_small_kappa`: counterexample (under standard Lean axioms) showing `κ₀ < 1 / 2` fails
  at `1 / 4`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open PaperLib
open RiemannZeta.DerivativeMoments
/-! ## Section 1: Stationary-Phase Lemma -/

/-- Stationary-phase Mellin integral evaluation for `1 / 2 ≤ κ₀ ≤ κ ≤ 2` (Lemma 3.8). -/
theorem lem_stph {κ₀ : ℝ} (hκ₀ : 1 / 2 ≤ κ₀) :
    ∃ C > 0, ∀ {r κ T : ℝ},
      0 < r → κ₀ ≤ κ → κ ≤ 2 → 2 ≤ T →
        ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (∫ t in (1 : ℝ)..T,
              zetaChi (1 - ((κ : ℂ) + (t : ℂ) * Complex.I)) *
                (r : ℂ) ^ (-((κ : ℂ) + (t : ℂ) * Complex.I)) * Complex.I) -
          (if r ≤ T / (2 * Real.pi) then
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))
          else 0)‖ ≤
          C * r ^ (-κ) * (T ^ (κ - 1 / 2) +
            T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) :=
  milinovich_ng_stationary_phase_integral hκ₀

/-! ## Section 2: Counterexamples for Lemma 3.8 under Standard Lean Axioms -/

private noncomputable def chiOneSub (w : ℂ) : ℂ := zetaChi (1 - w)
private lemma chiOneSub_eq (w : ℂ) : chiOneSub w = (2 : ℂ) *
    Complex.exp ((Real.log (2 * Real.pi) : ℂ) * (-w)) * Complex.Gamma w *
      Complex.cos ((Real.pi : ℂ) * w / 2) := by
  dsimp only [chiOneSub]; rw [zetaChi_one_sub, Complex.cpow_def_of_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  congr 3; rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_log (by positivity)]
private lemma chiOneSub_diffOn : DifferentiableOn ℂ chiOneSub {w : ℂ | 0 < w.re} := fun w hw ↦ by
  rw [show chiOneSub = _ from funext chiOneSub_eq]
  have hg := Complex.differentiableAt_Gamma w fun m hm ↦ by
    have := congrArg Complex.re hm; simp at this; linarith [show 0 < w.re from hw]
  exact ((((differentiableAt_const _).mul (by fun_prop)).mul hg).mul
    (by fun_prop)).differentiableWithinAt
private lemma norm_exp_neg_I_mul_real (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private lemma intervalIntegral_swap_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℝ → E}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simpa only [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hcd]
    using MeasureTheory.integral_integral_swap hint
private lemma intervalIntegral_contOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hcd : c ≤ d) {f : ℝ → ℝ → E}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, f x y) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  refine (MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
    (fun x hx ↦ ((hf.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      fun _ hy ↦ ⟨hx, hy⟩).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable)
    (fun x hx ↦ (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦
      hM (x, y) ⟨hx, Set.Ioc_subset_Icc_self hy⟩) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ hf.comp (Continuous.continuousOn
      (continuous_id.prodMk continuous_const)) fun x hx ↦ ⟨hx, Set.Ioc_subset_Icc_self hy⟩)).congr
    fun _ _ ↦ intervalIntegral.integral_of_le hcd
private lemma ibp_mul_cexp_const {a b : ℝ} (hab : a ≤ b) {c : ℂ} (hc : c ≠ 0) {H H' : ℝ → ℂ}
    (hH : ∀ t ∈ Set.Icc a b, HasDerivAt H (H' t) t) (hH'c : ContinuousOn H' (Set.Icc a b)) :
    (∫ t in a..b, H t * Complex.exp (c * (t : ℂ))) =
      c⁻¹ * (H b * Complex.exp (c * (b : ℂ)) - H a * Complex.exp (c * (a : ℂ))) -
        c⁻¹ * ∫ t in a..b, H' t * Complex.exp (c * (t : ℂ)) := by
  have h0 : (∫ t in a..b, H t * Complex.exp (c * (t : ℂ))) =
      c⁻¹ * ∫ t in a..b, H t * (c * Complex.exp (c * (t : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by field_simp [hc]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hH t (Set.uIcc_of_le hab ▸ ht)) (fun t _ ↦
      ((hasDerivAt_id' t).ofReal_comp.const_mul c).cexp.congr_deriv (by simp [mul_comm]))
    (hH'c.intervalIntegrable_of_Icc hab)
    ((by fun_prop : Continuous fun t : ℝ ↦
      c * Complex.exp (c * (t : ℂ))).continuousOn.intervalIntegrable_of_Icc hab)
  rw [h0, hibp, mul_sub]
private def bumpPhi01 (v : ℝ) : ℝ := v ^ 2 * (1 - v) ^ 2
private def bumpPhi01' (v : ℝ) : ℝ := 2 * v * (1 - v) * (1 - 2 * v)
private lemma bumpPhi01_cont : Continuous bumpPhi01 := by unfold bumpPhi01; fun_prop
private lemma bumpPhi01'_cont : Continuous bumpPhi01' := by unfold bumpPhi01'; fun_prop
private lemma bumpPhi01_hasDerivAt (v : ℝ) : HasDerivAt bumpPhi01 (bumpPhi01' v) v := by
  rw [show bumpPhi01 = fun x : ℝ ↦ x ^ 2 - 2 * x ^ 3 + x ^ 4 from funext fun x ↦ by
    dsimp only [bumpPhi01]; ring]
  exact (((hasDerivAt_pow 2 v).sub ((hasDerivAt_pow 3 v).const_mul 2)).add
    (hasDerivAt_pow 4 v)).congr_deriv (by dsimp only [bumpPhi01']; ring)
private lemma bumpPhi01_bounds {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bumpPhi01 v ∧ bumpPhi01 v ≤ 1 ∧ |bumpPhi01' v| ≤ 2 := by
  obtain ⟨h0, h1⟩ := hv; refine ⟨by dsimp only [bumpPhi01]; positivity, ?_, ?_⟩
  · dsimp only [bumpPhi01]; exact (mul_le_mul (pow_le_one₀ h0 h1)
      (pow_le_one₀ (by linarith) (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul 1)
  · have hv1 : |v| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
    have h1v : |1 - v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h12v : |1 - 2 * v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp only [bumpPhi01']; rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul (mul_le_mul (mul_le_of_le_one_right zero_le_two hv1) h1v (abs_nonneg _)
      (by positivity)) h12v (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
private lemma integral_bumpPhi01_zero_one : ∫ v in (0 : ℝ)..1, bumpPhi01 v = 1 / 30 := by
  have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5) (bumpPhi01 v) v := fun v _ ↦
    ((((hasDerivAt_pow 3 v).div_const 3).sub ((hasDerivAt_pow 4 v).div_const 2)).add
      ((hasDerivAt_pow 5 v).div_const 5)).congr_deriv (by dsimp only [bumpPhi01]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (bumpPhi01_cont.intervalIntegrable _ _)]
  norm_num
private lemma exists_chiOneSub_strip_bound {B : ℝ} (hB : 1 / 8 ≤ B) :
    ∃ Cχ > 0, ∀ w : ℂ, 1 / 8 ≤ w.re → w.re ≤ B →
      ‖chiOneSub w‖ ≤ Cχ * (1 + |w.im|) ^ (w.re - 1 / 2) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ :=
    RiemannZeta.exists_stirling_bounds_on_strip (B := B + 1) (by linarith)
  refine ⟨18 * c₂, by positivity, fun w hw_lo _ ↦ ?_⟩
  have hw_ne : w ≠ 0 := by rintro rfl; simp at hw_lo; linarith
  have h1im : 0 < 1 + |w.im| := by positivity
  have hgam_bd : ‖Complex.Gamma w‖ ≤
      9 * c₂ * (1 + |w.im|) ^ (w.re - 1 / 2) * Real.exp (-Real.pi * |w.im| / 2) := by
    have hgam_st := (hst (w + 1) (by simp; linarith) (by simp; linarith)).2
    have hnw : 1 + |w.im| ≤ 9 * ‖w‖ := by
      linarith [hw_lo.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w)),
        Complex.abs_im_le_norm w]
    rw [show Complex.Gamma w = Complex.Gamma (w + 1) / w from by
        rw [Complex.Gamma_add_one w hw_ne, mul_div_cancel_left₀ _ hw_ne],
      norm_div, div_le_iff₀ (norm_pos_iff.mpr hw_ne)]
    simp only [Complex.add_im, Complex.one_im, add_zero] at hgam_st
    have hrp : (1 + |w.im|) ^ ((w + 1).re - 1 / 2) =
        (1 + |w.im|) * (1 + |w.im|) ^ (w.re - 1 / 2) := by
      rw [show (w + 1).re - 1 / 2 = 1 + (w.re - 1 / 2) by simp; ring, Real.rpow_add h1im,
        Real.rpow_one]
    have := Real.exp_pos (-Real.pi * |w.im| / 2); have := Real.rpow_nonneg h1im.le (w.re - 1 / 2)
    refine hgam_st.trans (by rw [hrp]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hnw (by positivity)) hc₂.le) (by positivity)).trans_eq (by ring))
  have h2pi_bd : ‖(2 : ℂ) * (2 * Real.pi : ℂ) ^ (-w)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_ofNat, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    nlinarith [Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi) (by linarith : -w.re ≤ 0)]
  have hcos_bd : ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ ≤ Real.exp (Real.pi * |w.im| / 2) := by
    rw [Complex.cos, norm_div, Complex.norm_ofNat, div_le_iff₀ zero_lt_two]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.norm_exp, show (((Real.pi : ℂ) * w / 2) * Complex.I).re =
        -(Real.pi * w.im / 2) by simp [Complex.mul_im, Complex.div_ofNat_im],
      show (-((Real.pi : ℂ) * w / 2) * Complex.I).re = Real.pi * w.im / 2 by
        simp [Complex.mul_im, Complex.div_ofNat_im] ]
    linarith [Real.exp_le_exp.mpr (by nlinarith [neg_le_abs w.im, Real.pi_pos] :
      -(Real.pi * w.im / 2) ≤ Real.pi * |w.im| / 2), Real.exp_le_exp.mpr
      (by nlinarith [le_abs_self w.im, Real.pi_pos] : Real.pi * w.im / 2 ≤ Real.pi * |w.im| / 2)]
  dsimp only [chiOneSub]; rw [zetaChi_one_sub, norm_mul, norm_mul]
  calc _ ≤ 2 * (9 * c₂ * (1 + |w.im|) ^ (w.re - 1 / 2) * Real.exp (-Real.pi * |w.im| / 2)) *
          Real.exp (Real.pi * |w.im| / 2) := by gcongr
    _ = 18 * c₂ * (1 + |w.im|) ^ (w.re - 1 / 2) := by
        rw [mul_assoc _ _ (Real.exp _), mul_assoc _ (Real.exp _), ← Real.exp_add,
          show -Real.pi * |w.im| / 2 + Real.pi * |w.im| / 2 = 0 by ring, Real.exp_zero]; ring
private lemma norm_oscillatory_r_integral_le {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    ‖∫ u in (1 : ℝ)..2, ((bumpPhi01 (u - 1) * u⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((t * Real.log u + 2 * Real.pi * R * u : ℝ) : ℂ))‖ ≤
      3 / (2 * Real.pi * R) := by
  let φ := fun u : ℝ ↦ bumpPhi01 (u - 1); let φ' := fun u : ℝ ↦ bumpPhi01' (u - 1)
  let d₁' : ℝ := 2 * Real.pi * R; let d₁ : ℝ → ℝ := fun u ↦ t + d₁' * u
  let E : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * ((t * Real.log u + d₁' * u : ℝ) : ℂ))
  let g₁ : ℝ → ℝ := fun u ↦ φ u / d₁ u
  let g₁' : ℝ → ℝ := fun u ↦ (φ' u * d₁ u - φ u * d₁') / d₁ u ^ 2
  have hd_pos : ∀ u ∈ Set.Icc (1 : ℝ) 2, 0 < d₁ u := fun u hu ↦ by
    have := hu.1; dsimp only [d₁, d₁']; positivity
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hE_c : ContinuousOn (fun u ↦ (-Complex.I * (((t / u + d₁' : ℝ) : ℂ))) * E u)
      (Set.Icc 1 2) := (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_const.div (s := Set.Icc (1 : ℝ) 2) continuousOn_id fun u hu ↦
      (zero_lt_one.trans_le hu.1).ne').add continuousOn_const))).mul (ContinuousOn.cexp
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul (Real.continuousOn_log.mono fun u (hu : u ∈ Set.Icc (1 : ℝ) 2) ↦
            (zero_lt_one.trans_le hu.1).ne')).add (continuousOn_const.mul continuousOn_id)))))
  have hg1'_c : ContinuousOn g₁' (Set.Icc 1 2) :=
    (((bumpPhi01'_cont.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (Continuous.continuousOn (by dsimp only [d₁]; fun_prop))).sub ((bumpPhi01_cont.comp
      (continuous_id.sub continuous_const)).continuousOn.mul continuousOn_const)).div
      ((Continuous.continuousOn (by dsimp only [d₁]; fun_prop)).pow 2)
      fun u hu ↦ pow_ne_zero 2 (hd_pos u hu).ne'
  have hs1 : (∫ u in (1 : ℝ)..2, ((φ u * u⁻¹ : ℝ) : ℂ) * E u) =
      -Complex.I * ∫ u in (1 : ℝ)..2, (g₁' u : ℂ) * E u := by
    have hcongr : (∫ u in (1 : ℝ)..2, ((φ u * u⁻¹ : ℝ) : ℂ) * E u) = ∫ u in (1 : ℝ)..2,
        (Complex.I * (g₁ u : ℂ)) * ((-Complex.I * (((t / u + d₁' : ℝ) : ℂ))) * E u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le h12] at hu; have hu0 : u ≠ 0 := by linarith [hu.1]
        rw [show (Complex.I * (g₁ u : ℂ)) * (-Complex.I * (((t / u + d₁' : ℝ) : ℂ)) * E u) =
            -(Complex.I * Complex.I) * (((g₁ u * (t / u + d₁') : ℝ) : ℂ)) * E u by push_cast; ring,
          Complex.I_mul_I, neg_neg, one_mul]
        congr 2; have hdu : t / u + d₁' = d₁ u / u := by dsimp only [d₁]; field_simp [hu0]
        rw [hdu]; dsimp only [g₁]; field_simp [(hd_pos u hu).ne', hu0]
    have hint_I : (∫ u in (1 : ℝ)..2, (Complex.I * (g₁' u : ℂ)) * E u) =
        Complex.I * ∫ u in (1 : ℝ)..2, (g₁' u : ℂ) * E u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hg1_d : ∀ u ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun x : ℝ ↦ Complex.I * (g₁ x : ℂ)) (Complex.I * (g₁' u : ℂ)) u := fun u hu ↦
      (((((bumpPhi01_hasDerivAt (u - 1)).scomp u ((hasDerivAt_id' u).sub_const 1)).congr_deriv
        (by simp [φ'])).fun_div
        (((hasDerivAt_id' u).const_mul d₁').const_add t |>.congr_deriv (by ring))
        (hd_pos u (Set.uIcc_of_le h12 ▸ hu)).ne').ofReal_comp).const_mul Complex.I
    have hE_d : ∀ u ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt E ((-Complex.I * (((t / u + d₁' : ℝ) : ℂ))) * E u) u := fun u hu ↦
      (((((Real.hasDerivAt_log (by linarith [(Set.uIcc_of_le h12 ▸ hu).1] : u ≠ 0)
        ).const_mul t).fun_add ((hasDerivAt_id' u).const_mul d₁')).ofReal_comp).const_mul
        (-Complex.I)).cexp.congr_deriv
        (by dsimp only [E, d₁']; rw [div_eq_mul_inv]; push_cast; ring)
    rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg1_d hE_d
      (((Complex.continuous_ofReal.comp_continuousOn hg1'_c).const_mul Complex.I
        ).intervalIntegrable_of_Icc h12) (hE_c.intervalIntegrable_of_Icc h12)]
    change Complex.I * (g₁ 2 : ℂ) * E 2 - Complex.I * (g₁ 1 : ℂ) * E 1 - _ = _
    simp only [show g₁ 1 = 0 by norm_num [g₁, φ, bumpPhi01],
      show g₁ 2 = 0 by norm_num [g₁, φ, bumpPhi01], Complex.ofReal_zero, mul_zero, zero_mul,
      sub_self, zero_sub, hint_I]; ring
  change ‖∫ u in (1 : ℝ)..2, ((φ u * u⁻¹ : ℝ) : ℂ) * E u‖ ≤ _
  rw [hs1, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 / d₁') fun u hu ↦ ?_).trans
    (by dsimp only [d₁']; norm_num)
  have huIcc : u ∈ Set.Icc (1 : ℝ) 2 := Set.Ioc_subset_Icc_self (Set.uIoc_of_le h12 ▸ hu)
  rw [norm_mul, norm_exp_neg_I_mul_real, mul_one, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h0, h1, h2⟩ :=
    bumpPhi01_bounds (v := u - 1) ⟨by linarith [huIcc.1], by linarith [huIcc.2]⟩
  have hdu := hd_pos u huIcc; have hd'_nn : 0 ≤ d₁' := by dsimp only [d₁']; positivity
  have hd_lo : d₁' ≤ d₁ u := by
    dsimp only [d₁, d₁']; linarith [le_mul_of_one_le_right hd'_nn huIcc.1]
  have hnum : |φ' u * d₁ u - φ u * d₁'| ≤ 3 * d₁ u := by
    have : |φ' u| * d₁ u ≤ 2 * d₁ u := mul_le_mul_of_nonneg_right h2 hdu.le
    have : |φ u| * d₁' ≤ 1 * d₁ u := mul_le_mul ((abs_of_nonneg h0).symm ▸ h1)
      (by dsimp only [d₁, d₁']; linarith) hd'_nn zero_le_one
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hdu, abs_of_nonneg hd'_nn]; linarith
  dsimp only [g₁']; rw [abs_div, abs_pow, abs_of_pos hdu]
  exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [hdu.ne'])).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hd_lo)

/-- **Source Discrepancy 1 (standard Lean axioms)**: the `+2π i r` phase sign in
`BoundsDerZetafcn.tex` Lemma 3.8 fails already at `κ₀ = 1, κ = 1`, even with arbitrary `C > 0`
and `T₀ ≥ 2`. -/
theorem not_lem_stph_pos_phase :
    ¬ (∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {r T : ℝ}, 0 < r → T₀ ≤ T →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ t in (1 : ℝ)..T, zetaChi (1 - (1 + (t : ℂ) * Complex.I)) *
            (r : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) * Complex.I) -
        (if r ≤ T / (2 * Real.pi) then
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) else 0)‖ ≤
        C * r ^ (-1 : ℝ) * (T ^ ((1 : ℝ) - 1 / 2) +
          T ^ ((1 : ℝ) + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T))) := by
  rintro ⟨C, hC, T₀, hT₀, hbound⟩
  obtain ⟨Cχ, hCχ, hstrip⟩ := exists_chiOneSub_strip_bound (B := 1) (by norm_num)
  let C_R := C * (Real.sqrt (8 * Real.pi) + (8 * Real.pi) ^ (3 / 2 : ℝ) / (4 * Real.pi))
  let K₁ := 6 * Cχ * Real.sqrt (1 + 8 * Real.pi) / Real.pi; let K₂ := 30 * (C_R + K₁ + 1)
  let R := max (max (1 : ℝ) (T₀ / (8 * Real.pi))) (K₂ ^ 2 + 1)
  have hR1 : (1 : ℝ) ≤ R := (le_max_left (1 : ℝ) _).trans (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  let T := 8 * Real.pi * R
  have hT_ge : T₀ ≤ T := ((div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).mp
    ((le_max_right (1 : ℝ) _).trans (le_max_left _ _))).trans_eq (by dsimp only [T]; ring)
  have hT1 : 1 ≤ T := by dsimp only [T]; nlinarith [Real.pi_gt_three]
  have hR2R : R ≤ 2 * R := by linarith
  let W : ℝ → ℂ := fun r ↦
    (bumpPhi01 (r / R - 1) : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))
  let diff : ℝ → ℂ := fun r ↦ (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (∫ t in (1 : ℝ)..T, zetaChi (1 - (1 + (t : ℂ) * Complex.I)) *
      (r : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) * Complex.I) -
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))
  have hLHS_int_le : ‖∫ r in R..(2 * R), W r * diff r‖ ≤ C_R * Real.sqrt R := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_R * Real.sqrt R / R)
      fun r hr ↦ ?_).trans_eq (by
        rw [show 2 * R - R = R by ring, abs_of_pos hR_pos]; field_simp [hR_pos.ne'])
    have hrIcc : r ∈ Set.Icc R (2 * R) := Set.Ioc_subset_Icc_self (Set.uIoc_of_le hR2R ▸ hr)
    have hr_le : r ≤ T / (2 * Real.pi) :=
      (le_div_iff₀ (by positivity)).mpr (by dsimp only [T]; nlinarith [hrIcc.2, Real.pi_pos])
    have hbd := hbound (r := r) (by linarith [hrIcc.1]) hT_ge
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_le h] at hbd
    obtain ⟨h0, h1, _⟩ := bumpPhi01_bounds ⟨sub_nonneg.mpr ((one_le_div hR_pos).mpr hrIcc.1),
      by linarith [(div_le_iff₀ hR_pos).mpr hrIcc.2]⟩
    have hWn : ‖W r‖ ≤ 1 := by
      dsimp only [W]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
        show -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
          -Complex.I * ((2 * Real.pi * r : ℝ) : ℂ) by push_cast; ring,
        norm_exp_neg_I_mul_real, mul_one]; exact h1
    have hden : 4 * Real.pi * R ≤ |T - 2 * Real.pi * r| + Real.sqrt T :=
      ((by dsimp only [T]; nlinarith [hrIcc.2, Real.pi_pos] :
        4 * Real.pi * R ≤ T - 2 * Real.pi * r).trans (le_abs_self _)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have hT_half : T ^ ((1 : ℝ) - 1 / 2) = Real.sqrt (8 * Real.pi) * Real.sqrt R := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity)]
    have h32 : T ^ ((1 : ℝ) + 1 / 2) = (8 * Real.pi) ^ (3 / 2 : ℝ) * (R * Real.sqrt R) := by
      rw [show (1 : ℝ) + 1 / 2 = (3 / 2 : ℝ) by norm_num, Real.mul_rpow (by positivity) hR_pos.le,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hfrac : T ^ ((1 : ℝ) + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) ≤
        (8 * Real.pi) ^ (3 / 2 : ℝ) / (4 * Real.pi) * Real.sqrt R :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
        (by rw [h32]; field_simp [hR_pos.ne'])
    rw [norm_mul]; refine (mul_le_mul hWn (hbd.trans ?_) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((Real.rpow_neg_one r).symm ▸
      inv_anti₀ hR_pos hrIcc.1) hC.le) (add_le_add hT_half.le hfrac) (by positivity)
      (by positivity)).trans_eq (by dsimp only [C_R]; rw [inv_eq_one_div]; ring)
  have hmain_term : (∫ r in R..(2 * R),
      W r * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))) = ((R / 30 : ℝ) : ℂ) := by
    have hcongr : (∫ r in R..(2 * R),
        W r * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))) =
        ∫ r in R..(2 * R), (bumpPhi01 (r / R - 1) : ℂ) :=
      intervalIntegral.integral_congr fun r _ ↦ by
      dsimp only [W]; rw [mul_assoc, ← Complex.exp_add,
        show -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
    rw [hcongr, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_div (fun u ↦ bumpPhi01 (u - 1)) hR_pos.ne',
      show R / R = 1 by field_simp [hR_pos.ne'], show 2 * R / R = 2 by field_simp [hR_pos.ne'],
      intervalIntegral.integral_comp_sub_right bumpPhi01 1, sub_self,
      show (2 : ℝ) - 1 = 1 by norm_num, integral_bumpPhi01_zero_one, smul_eq_mul]
    congr 1; ring
  let F : ℝ → ℝ → ℂ := fun r t ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    chiOneSub (1 + (t : ℂ) * Complex.I) * (r : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) * W r
  have hchi_c : Continuous (fun t : ℝ ↦ chiOneSub (1 + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (chiOneSub_diffOn.continuousOn.continuousAt
      (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_re) (by simp))).comp
      (by fun_prop : Continuous fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) * Complex.I).continuousAt
  have hW_c : Continuous W := (Complex.continuous_ofReal.comp
    (bumpPhi01_cont.comp ((continuous_id.div_const R).sub continuous_const))).mul (by fun_prop)
  have hF_c : ContinuousOn (Function.uncurry F) (Set.Icc R (2 * R) ×ˢ Set.Icc 1 T) :=
    ((continuousOn_const.mul (hchi_c.comp continuous_snd).continuousOn).mul
      ((ContinuousOn.cexp ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp continuous_fst.continuousOn fun p hp ↦ (lt_of_lt_of_le hR_pos
          (Set.mem_Icc.mp (Set.mem_prod.mp hp).1).1).ne')).mul (Continuous.neg (continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
        )).congr fun p hp ↦ by
        have hp1 : 0 < p.1 := lt_of_lt_of_le hR_pos (Set.mem_Icc.mp (Set.mem_prod.mp hp).1).1
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp1.ne'),
          ← Complex.ofReal_log hp1.le]; rfl)).mul (hW_c.comp continuous_fst).continuousOn
  have hmellin_eq : (∫ r in R..(2 * R), W r * diff r) =
      (∫ r in R..(2 * R), ∫ t in (1 : ℝ)..T, F r t) -
        (∫ r in R..(2 * R), W r * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))) := by
    refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans (intervalIntegral.integral_sub
      ((intervalIntegral_contOn hT1 hF_c).intervalIntegrable_of_Icc hR2R)
      ((hW_c.mul (Continuous.cexp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn.intervalIntegrable_of_Icc
        hR2R))
    dsimp only [diff]; rw [mul_sub, mul_left_comm (W r), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [F, chiOneSub]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  have hmellin_bd : ‖∫ r in R..(2 * R), ∫ t in (1 : ℝ)..T, F r t‖ ≤ K₁ * Real.sqrt R := by
    rw [intervalIntegral_swap_cont hR2R hT1 hF_c]
    have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T, ‖∫ r in R..(2 * R), F r t‖ ≤
        (1 / (2 * Real.pi)) * (Cχ * Real.sqrt (1 + 8 * Real.pi) * Real.sqrt R) *
          (3 / (2 * Real.pi * R)) := fun t ht ↦ by
      have hpull : (∫ r in R..(2 * R), F r t) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          chiOneSub (1 + (t : ℂ) * Complex.I) * ∫ r in R..(2 * R),
            (r : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) * W r := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [F]; ring
      have hsub_u : (∫ r in R..(2 * R), (r : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) * W r) =
          ((R : ℂ) * (R : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) * ∫ u in (1 : ℝ)..2,
            ((bumpPhi01 (u - 1) * u⁻¹ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((t * Real.log u + 2 * Real.pi * R * u : ℝ) : ℂ)) := by
        have hcomp := (intervalIntegral.integral_comp_mul_left (fun r : ℝ ↦
          (r : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) * W r) hR_pos.ne' (a := 1) (b := 2)).symm
        rw [mul_one, mul_comm R 2, real_smul, Complex.ofReal_inv] at hcomp
        have hcomp' : (∫ r in R..(2 * R), (r : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) * W r) =
            (R : ℂ) * ∫ x in (1 : ℝ)..2,
              ((R * x : ℝ) : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) * W (R * x) := by
          rw [← hcomp, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'),
            one_mul]
        rw [hcomp', mul_assoc]; congr 1; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hu_pos : 0 < u := by linarith [(Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ hu).1]
        have hcpow : ((R * u : ℝ) : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
            (R : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) *
              ((u : ℂ)⁻¹ * Complex.exp (-Complex.I * ((t * Real.log u : ℝ) : ℂ))) := by
          rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hR_pos.le hu_pos.le,
            show -(1 + (t : ℂ) * Complex.I) = -1 + (-(t : ℂ) * Complex.I) by ring,
            Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu_pos.ne'), Complex.cpow_neg_one]
          congr 2; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
            ← Complex.ofReal_log hu_pos.le]; congr 1; push_cast; ring
        have hexp_mul : Complex.exp (-Complex.I * ((t * Real.log u : ℝ) : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((R * u : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * ((t * Real.log u + 2 * Real.pi * R * u : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        dsimp only [W]; rw [mul_div_cancel_left₀ _ hR_pos.ne', hcpow, ← hexp_mul]; push_cast; ring
      have hR_pref : ‖(R : ℂ) * (R : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Complex.norm_cpow_eq_rpow_re_of_pos hR_pos,
          show (-(1 + (t : ℂ) * Complex.I)).re = -1 by simp, Real.rpow_neg_one,
          mul_inv_cancel₀ hR_pos.ne']
      have hchi_le : ‖chiOneSub (1 + (t : ℂ) * Complex.I)‖ ≤
          Cχ * Real.sqrt (1 + 8 * Real.pi) * Real.sqrt R := by
        have hs0 := hstrip (1 + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp)
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.one_im, Complex.mul_im, zero_add] at hs0
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)] at hs0
        have h1t : 1 + t ≤ (1 + 8 * Real.pi) * R := by dsimp only [T] at ht; nlinarith [ht.2]
        exact hs0.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1t) hCχ.le).trans_eq
          (by rw [Real.sqrt_mul (by positivity)]; ring))
      rw [hpull, hsub_u, norm_mul, norm_mul, norm_mul, hR_pref, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hchi_le (by positivity))
        (norm_oscillatory_r_integral_le (by linarith [ht.1]) hR_pos) (norm_nonneg _) (by positivity)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hpt t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT1 ▸ ht))).trans ?_
    exact (mul_le_mul_of_nonneg_left (by
      rw [abs_of_nonneg (by linarith)]; dsimp only [T]; linarith :
      |T - 1| ≤ 8 * Real.pi * R) (by positivity)).trans_eq
      (by dsimp only [K₁]; field_simp [Real.pi_ne_zero, hR_pos.ne']; ring)
  have htri : R / 30 ≤ C_R * Real.sqrt R + K₁ * Real.sqrt R := by
    have h1 : ((R / 30 : ℝ) : ℂ) =
        (∫ r in R..(2 * R), ∫ t in (1 : ℝ)..T, F r t) - (∫ r in R..(2 * R), W r * diff r) := by
      rw [hmellin_eq, hmain_term]; ring
    rw [show R / 30 = ‖((R / 30 : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)], h1]
    exact (norm_sub_le _ _).trans ((add_le_add hmellin_bd hLHS_int_le).trans_eq (add_comm _ _))
  have hlt_R : K₂ * Real.sqrt R < R := by
    nth_rw 2 [← Real.mul_self_sqrt hR_pos.le]
    exact mul_lt_mul_of_pos_right (Real.lt_sqrt_of_sq_lt
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))) (Real.sqrt_pos.mpr hR_pos)
  nlinarith [Real.sqrt_nonneg R]

private lemma norm_fourier_bump_le {g g' g'' : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ v, HasDerivAt g (g' v) v) (hg' : ∀ v, HasDerivAt g' (g'' v) v)
    (hg'' : Continuous g'') (hb : g 0 = 0 ∧ g 1 = 0 ∧ g' 0 = 0 ∧ g' 1 = 0)
    (hpt : ∀ v ∈ Set.Icc (0 : ℝ) 1, |g v| + |g'' v| ≤ B) (ξ : ℝ) :
    ‖∫ v in (0 : ℝ)..1, (g v : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (v : ℂ))‖ ≤
      4 * B / (1 + |ξ|) ^ 2 := by
  have hint_norm : ∀ (f : ℝ → ℝ) (Cf : ℝ), (∀ v ∈ Set.Icc (0 : ℝ) 1, |f v| ≤ Cf) →
      ‖∫ v in (0 : ℝ)..1, (f v : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (v : ℂ))‖ ≤ Cf :=
    fun f Cf hf ↦ (intervalIntegral.norm_integral_le_of_norm_le_const (C := Cf) fun v hv ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show -Complex.I * (ξ : ℂ) * (v : ℂ) =
          -Complex.I * ((ξ * v : ℝ) : ℂ) by push_cast; ring, norm_exp_neg_I_mul_real, mul_one]
      exact hf v (Set.Ioc_subset_Icc_self
        (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hv))).trans_eq (by norm_num)
  by_cases hξ : |ξ| ≤ 1
  · calc _ ≤ B := hint_norm g B fun v hv ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hpt v hv)
      _ = 4 * B / 4 := by ring
      _ ≤ 4 * B / (1 + |ξ|) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [abs_nonneg ξ])
  · push Not at hξ; have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hξ; linarith
    let c : ℂ := -Complex.I * (ξ : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ_ne)
    have h12 := ibp_mul_cexp_const zero_le_one hc_ne (H := fun v ↦ (g v : ℂ))
      (H' := fun v ↦ (g' v : ℂ)) (fun v _ ↦ (hg v).ofReal_comp) (Complex.continuous_ofReal.comp
        (continuous_iff_continuousAt.mpr fun v ↦ (hg' v).continuousAt)).continuousOn
    have h23 := ibp_mul_cexp_const zero_le_one hc_ne (H := fun v ↦ (g' v : ℂ))
      (H' := fun v ↦ (g'' v : ℂ)) (fun v _ ↦ (hg' v).ofReal_comp)
      (Complex.continuous_ofReal.comp hg'').continuousOn
    rw [hb.1, hb.2.1] at h12; rw [hb.2.2.1, hb.2.2.2] at h23
    simp only [Complex.ofReal_zero, zero_mul, sub_self, mul_zero, zero_sub] at h12 h23
    have hc_norm : ‖c‖ = |ξ| := by dsimp only [c]; simp [Complex.norm_real]
    have hg''_int : ‖∫ v in (0 : ℝ)..1, (g'' v : ℂ) * Complex.exp (c * (v : ℂ))‖ ≤ B :=
      hint_norm g'' B fun v hv ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hpt v hv)
    change ‖∫ v in (0 : ℝ)..1, (g v : ℂ) * Complex.exp (c * (v : ℂ))‖ ≤ _
    rw [h12, h23, norm_neg, norm_mul, norm_neg, norm_mul, norm_inv, hc_norm]
    calc |ξ|⁻¹ * (|ξ|⁻¹ * ‖∫ v in (0 : ℝ)..1, (g'' v : ℂ) * Complex.exp (c * (v : ℂ))‖)
        ≤ |ξ|⁻¹ * (|ξ|⁻¹ * B) := by gcongr
      _ = B / ξ ^ 2 := by rw [← mul_assoc, ← sq, inv_pow, sq_abs, mul_comm, div_eq_mul_inv]
      _ ≤ 4 * B / (1 + |ξ|) ^ 2 := (div_le_div_iff₀ (sq_pos_of_ne_zero hξ_ne) (by positivity)).mpr
          ((mul_le_mul_of_nonneg_left (by nlinarith [sq_abs ξ] :
            (1 + |ξ|) ^ 2 ≤ 4 * ξ ^ 2) hB).trans_eq (by ring))

private noncomputable def phiHat (m : ℕ) (ξ : ℝ) : ℂ := (-Complex.I) ^ m *
  ∫ v in (0 : ℝ)..1, ((v ^ m * bumpPhi01 v : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (v : ℂ))

private lemma phiHat_hasDerivAt (m : ℕ) (ξ : ℝ) : HasDerivAt (phiHat m) (phiHat (m + 1) ξ) ξ := by
  let g : ℝ → ℝ := fun v ↦ v ^ m * bumpPhi01 v
  have hg_c : Continuous g := (continuous_pow m).mul bumpPhi01_cont
  have hI_d := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (a := (0 : ℝ)) (b := 1)
    (F := fun x v ↦ (g v : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (v : ℂ)))
    (F' := fun x v ↦ (-Complex.I * ((v * g v : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (x : ℂ) * (v : ℂ))) (x₀ := ξ) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun _ ↦
      ((Complex.continuous_ofReal.comp hg_c).mul (by fun_prop)).aestronglyMeasurable)
    (((Complex.continuous_ofReal.comp hg_c).mul (by fun_prop)).intervalIntegrable 0 1)
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul hg_c))).mul
      (by fun_prop)).aestronglyMeasurable (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun v hv x _ ↦ by
      have hvIcc : v ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hv)
      have hb := bumpPhi01_bounds hvIcc
      have hv1 : |v| ≤ 1 := abs_le.mpr ⟨by linarith [hvIcc.1], hvIcc.2⟩
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, show -Complex.I * (x : ℂ) * (v : ℂ) = -Complex.I * ((x * v : ℝ) : ℂ)
          by push_cast; ring, norm_exp_neg_I_mul_real, mul_one, abs_mul, abs_mul, abs_pow]
      exact (mul_le_mul hv1 ((mul_le_mul (pow_le_one₀ (abs_nonneg v) hv1)
        ((abs_of_nonneg hb.1).symm ▸ hb.2.1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (by positivity) zero_le_one).trans_eq (one_mul 1))
    (intervalIntegrable_const (μ := volume)) (Eventually.of_forall fun v _ x _ ↦
      ((((hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I)).mul_const (v : ℂ)).cexp.const_mul
        (g v : ℂ)).congr_deriv (by push_cast; ring))).2
  refine (hI_d.const_mul ((-Complex.I) ^ m)).congr_deriv ?_
  rw [phiHat, pow_succ, mul_assoc]; congr 1; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun v _ ↦ by dsimp only [g]; push_cast; ring

private lemma exists_phiHat_bounds :
    ∃ Mφ > 0, ∀ ξ : ℝ, ‖phiHat 0 ξ‖ ≤ Mφ / (1 + |ξ|) ^ 2 ∧
      ‖phiHat 1 ξ‖ ≤ Mφ / (1 + |ξ|) ^ 2 ∧ ‖phiHat 2 ξ‖ ≤ Mφ / (1 + |ξ|) ^ 2 := by
  refine ⟨360, by norm_num, fun ξ ↦ ?_⟩
  have hm : ∀ m : ℕ, m ≤ 2 → ‖phiHat m ξ‖ ≤ 360 / (1 + |ξ|) ^ 2 := fun m hm2 ↦ by
    let g : ℝ → ℝ := fun v ↦ v ^ (m + 2) - 2 * v ^ (m + 3) + v ^ (m + 4)
    let g' : ℝ → ℝ := fun v ↦ ((m + 2 : ℕ) : ℝ) * v ^ (m + 1) -
      2 * ((m + 3 : ℕ) : ℝ) * v ^ (m + 2) + ((m + 4 : ℕ) : ℝ) * v ^ (m + 3)
    let g'' : ℝ → ℝ := fun v ↦ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * v ^ m -
      2 * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * v ^ (m + 1) +
      ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * v ^ (m + 2)
    have hdg : ∀ v, HasDerivAt g (g' v) v := fun v ↦
      (((hasDerivAt_pow (m + 2) v).sub ((hasDerivAt_pow (m + 3) v).const_mul 2)).add
        (hasDerivAt_pow (m + 4) v)).congr_deriv (by
          dsimp only [g']; rw [show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
            show m + 4 - 1 = m + 3 by omega]; ring)
    have hdg' : ∀ v, HasDerivAt g' (g'' v) v := fun v ↦
      ((((hasDerivAt_pow (m + 1) v).const_mul ((m + 2 : ℕ) : ℝ)).sub
        ((hasDerivAt_pow (m + 2) v).const_mul (2 * ((m + 3 : ℕ) : ℝ)))).add
        ((hasDerivAt_pow (m + 3) v).const_mul ((m + 4 : ℕ) : ℝ))).congr_deriv (by
          dsimp only [g'']; rw [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
            show m + 3 - 1 = m + 2 by omega]; ring)
    have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 1, |g v| + |g'' v| ≤ 90 := fun v hv ↦ by
      have hp1 : ∀ k : ℕ, |v ^ k| ≤ 1 := fun k ↦
        (abs_pow v k).symm ▸ pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩)
      have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
      have hbd : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → |c * v ^ k| ≤ c := fun c k hc ↦ by
        rw [abs_mul, abs_of_nonneg hc]; exact mul_le_of_le_one_right hc (hp1 k)
      have hgv : |g v| ≤ 4 := by
        dsimp only [g]; linarith [abs_add_le (v ^ (m + 2) - 2 * v ^ (m + 3)) (v ^ (m + 4)),
          (abs_sub (v ^ (m + 2)) (2 * v ^ (m + 3))).trans_eq
            (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]),
          hp1 (m + 2), hp1 (m + 3), hp1 (m + 4)]
      have hg''v : |g'' v| ≤ 82 := by
        have := (hbd _ m (by positivity)).trans (by push_cast; nlinarith :
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ 12)
        have := (hbd _ (m + 1) (by positivity)).trans (by push_cast; nlinarith :
          2 * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ 40)
        have := (hbd _ (m + 2) (by positivity)).trans (by push_cast; nlinarith :
          ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) ≤ 30)
        dsimp only [g'']; linarith [abs_add_le (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * v ^ m -
          2 * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * v ^ (m + 1))
          (((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * v ^ (m + 2)),
          abs_sub (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * v ^ m)
          (2 * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * v ^ (m + 1))]
      linarith
    have hbd := norm_fourier_bump_le (B := 90) (by norm_num) hdg hdg'
      (by dsimp only [g'']; fun_prop) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [g, g'] <;> ring) hpt ξ
    rw [phiHat, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    simpa only [show ∀ v, v ^ m * bumpPhi01 v = g v from fun v ↦ by dsimp only [bumpPhi01, g]; ring]
      using hbd.trans_eq (by ring)
  exact ⟨hm 0 (by omega), hm 1 (by omega), hm 2 (by omega)⟩

private lemma exists_chiOneSub_quarter_deriv_bounds :
    ∃ Mf > 0, ∀ t : ℝ, ‖chiOneSub (1 / 4 + (t : ℂ) * Complex.I)‖ ≤ Mf ∧
      ‖deriv chiOneSub (1 / 4 + (t : ℂ) * Complex.I)‖ ≤ Mf ∧
      ‖deriv (deriv chiOneSub) (1 / 4 + (t : ℂ) * Complex.I)‖ ≤ Mf := by
  obtain ⟨Cχ, hCχ, hstrip⟩ := exists_chiOneSub_strip_bound (B := 3 / 8) (by norm_num)
  refine ⟨128 * Cχ, by positivity, fun t ↦ ?_⟩
  let c : ℂ := 1 / 4 + (t : ℂ) * Complex.I
  have hball : Metric.closedBall c (1 / 8 : ℝ) ⊆ {w : ℂ | 1 / 8 ≤ w.re ∧ w.re ≤ 3 / 8} := by
    intro w hw; rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have hre := abs_le.mp
      (by simpa [c, Complex.sub_re] using (Complex.abs_re_le_norm (w - c)).trans hw)
    exact ⟨by linarith, by linarith⟩
  have hdiff : DiffContOnCl ℂ chiOneSub (Metric.ball c (1 / 8 : ℝ)) :=
    ⟨chiOneSub_diffOn.mono fun w hw ↦ by
        change 0 < w.re; linarith [(hball (Metric.ball_subset_closedBall hw)).1],
      chiOneSub_diffOn.continuousOn.mono fun w hw ↦ by
        change 0 < w.re; linarith [(hball (Metric.closure_ball_subset_closedBall hw)).1]⟩
  have hsp : ∀ w ∈ Metric.sphere c (1 / 8 : ℝ), ‖chiOneSub w‖ ≤ Cχ := fun w hw ↦ by
    obtain ⟨hm1, hm2⟩ := hball (Metric.sphere_subset_closedBall hw)
    exact (hstrip w hm1 hm2).trans (mul_le_of_le_one_right hCχ.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w.im]) (by linarith)))
  have h0 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (by norm_num) hdiff hsp
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 (by norm_num) hdiff hsp
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num) hdiff hsp
  rw [iteratedDeriv_zero] at h0; rw [iteratedDeriv_one] at h1
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
  norm_num at h0 h1 h2
  exact ⟨h0.trans (by linarith), h1.trans (by linarith), h2.trans (by linarith)⟩

private lemma norm_ibp2_fourier_le {R T M₀ : ℝ} (hR : 0 < R) (hRT : R ≤ T) (hT : 1 ≤ T)
    (hM₀ : 0 ≤ M₀) {G G' G'' : ℝ → ℂ} (hGd : ∀ t, HasDerivAt G (G' t) t)
    (hG'd : ∀ t, HasDerivAt G' (G'' t) t) (hG'c : Continuous G') (hG''c : Continuous G'')
    (hGbd : ∀ t, 1 ≤ t → ‖G t‖ ≤ M₀ / t ^ 2 ∧ ‖G' t‖ ≤ 2 * M₀ / t ^ 2 ∧
      ‖G'' t‖ ≤ 4 * M₀ / t ^ 2) :
    ‖(∫ t in (1 : ℝ)..T, G t * Complex.exp ((Complex.I * (R : ℂ)) * (t : ℂ))) +
        (Complex.I * (R : ℂ))⁻¹ * (G 1 * Complex.exp ((Complex.I * (R : ℂ)) * (1 : ℂ)))‖ ≤
      9 * M₀ / R ^ 2 := by
  let cR : ℂ := Complex.I * (R : ℂ); let ER : ℝ → ℂ := fun t ↦ Complex.exp (cR * (t : ℂ))
  have hcR_ne : cR ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
  have hcR_n : ‖cR‖ = R := by
    dsimp only [cR]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  have hER_n : ∀ t : ℝ, ‖ER t‖ = 1 := fun t ↦ by
    dsimp only [ER, cR]; rw [show Complex.I * (R : ℂ) * (t : ℂ) = ((R * t : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hibp1 := ibp_mul_cexp_const hT hcR_ne (fun t _ ↦ hGd t) hG'c.continuousOn
  have hibp2 := ibp_mul_cexp_const hT hcR_ne (fun t _ ↦ hG'd t) hG''c.continuousOn
  change _ = _ at hibp1 hibp2
  have heq : (∫ t in (1 : ℝ)..T, G t * ER t) + cR⁻¹ * (G 1 * ER 1) = cR⁻¹ * (G T * ER T) -
      cR⁻¹ * (cR⁻¹ * (G' T * ER T - G' 1 * ER 1)) +
      cR⁻¹ * (cR⁻¹ * ∫ t in (1 : ℝ)..T, G'' t * ER t) := by rw [hibp1, hibp2]; ring
  have hGT : ‖cR⁻¹ * (G T * ER T)‖ ≤ M₀ / R ^ 2 := by
    rw [norm_mul, norm_inv, hcR_n, norm_mul, hER_n, mul_one]
    exact (mul_le_mul_of_nonneg_left ((hGbd T hT).1.trans (div_le_div_of_nonneg_left hM₀
      (by positivity) (hRT.trans (by rw [sq]; exact le_mul_of_one_le_right (by linarith) hT))))
      (by positivity)).trans_eq (by ring)
  have hG'T : ‖cR⁻¹ * (cR⁻¹ * (G' T * ER T - G' 1 * ER 1))‖ ≤ 4 * M₀ / R ^ 2 := by
    have := (norm_sub_le (G' T * ER T) (G' 1 * ER 1)).trans_eq
      (by rw [norm_mul, hER_n, mul_one, norm_mul, hER_n, mul_one])
    have hdiff : ‖G' T * ER T - G' 1 * ER 1‖ ≤ 4 * M₀ := by
      linarith [(hGbd T hT).2.1.trans (div_le_self (by positivity) (by nlinarith)),
        show ‖G' 1‖ ≤ 2 * M₀ by simpa using (hGbd 1 le_rfl).2.1]
    rw [norm_mul, norm_mul, norm_inv, hcR_n]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff (by positivity))
      (by positivity)).trans_eq (by ring)
  have hG''Int : ‖cR⁻¹ * (cR⁻¹ * ∫ t in (1 : ℝ)..T, G'' t * ER t)‖ ≤ 4 * M₀ / R ^ 2 := by
    have hint : ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ = 1 - T⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -x⁻¹)
        (f' := fun x : ℝ ↦ (x ^ 2)⁻¹) (fun t ht ↦ ((hasDerivAt_inv
          (by linarith [(Set.uIcc_of_le hT ▸ ht).1] : t ≠ 0)).neg).congr_deriv (by rw [neg_neg]))
        ((ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦
          pow_ne_zero 2 (by linarith [(Set.mem_Icc.mp ht).1])).intervalIntegrable_of_Icc hT)]; ring
    have hIn : ‖∫ t in (1 : ℝ)..T, G'' t * ER t‖ ≤ 4 * M₀ := calc
      _ ≤ ∫ t in (1 : ℝ)..T, ‖G'' t * ER t‖ := intervalIntegral.norm_integral_le_integral_norm hT
      _ ≤ ∫ t in (1 : ℝ)..T, 4 * M₀ * (t ^ 2)⁻¹ := intervalIntegral.integral_mono_on hT
          (((hG''c.mul (by dsimp only [ER]; fun_prop)).norm).intervalIntegrable 1 T)
          ((continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦
            pow_ne_zero 2 (by linarith [(Set.mem_Icc.mp ht).1]))).intervalIntegrable_of_Icc hT)
          fun t ht ↦ by rw [norm_mul, hER_n, mul_one, ← div_eq_mul_inv]; exact (hGbd t ht.1).2.2
      _ = 4 * M₀ * (1 - T⁻¹) := by rw [intervalIntegral.integral_const_mul, hint]
      _ ≤ 4 * M₀ :=
          mul_le_of_le_one_right (by positivity) (sub_le_self 1 (inv_nonneg.mpr (by linarith)))
    rw [norm_mul, norm_mul, norm_inv, hcR_n]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIn (by positivity))
      (by positivity)).trans_eq (by ring)
  change ‖(∫ t in (1 : ℝ)..T, G t * ER t) + cR⁻¹ * (G 1 * ER 1)‖ ≤ _
  rw [heq]; exact (((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hGT hG'T) hG''Int)).trans_eq (by ring)

/-- **Source Discrepancy 2 (standard Lean axioms)**: `0 < κ₀ < 1 / 2` fails in
`BoundsDerZetafcn.tex` Lemma 3.8 already at `κ₀ = 1 / 4, κ = 1 / 4`, for every phase multiplier
`σ : ℝ` (including both `σ = 1` and `σ = -1`). -/
theorem not_lem_stph_small_kappa (σ : ℝ) :
    ¬ (∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {r T : ℝ}, 0 < r → T₀ ≤ T →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ t in (1 : ℝ)..T,
            zetaChi (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) *
              (r : ℂ) ^ (-((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) * Complex.I) -
        (if r ≤ T / (2 * Real.pi) then
          Complex.exp (2 * (σ : ℂ) * (Real.pi : ℂ) * Complex.I * (r : ℂ))
        else 0)‖ ≤
        C * r ^ (-(1 / 4 : ℝ)) * (T ^ ((1 / 4 : ℝ) - 1 / 2) +
          T ^ ((1 / 4 : ℝ) + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T))) := by
  rintro ⟨C, hC, T₀, hT₀, hbound⟩
  obtain ⟨Mf, hMf, hf_bd⟩ := exists_chiOneSub_quarter_deriv_bounds
  obtain ⟨Mφ, hMφ, hφ_bd⟩ := exists_phiHat_bounds
  have hAn := chiOneSub_diffOn.analyticOnNhd (isOpen_lt continuous_const continuous_re)
  have hlin : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℂ) + (x : ℂ) * Complex.I) Complex.I t :=
    fun t ↦ by
      simpa using (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).const_add (1 / 4 : ℂ)
  have hd0 : ∀ t : ℝ, AnalyticAt ℂ chiOneSub (1 / 4 + (t : ℂ) * Complex.I) :=
    fun t ↦ hAn _ (by simp)
  let f : ℝ → ℂ := fun t ↦ chiOneSub (1 / 4 + (t : ℂ) * Complex.I)
  let f' : ℝ → ℂ := fun t ↦ Complex.I * deriv chiOneSub (1 / 4 + (t : ℂ) * Complex.I)
  let f'' : ℝ → ℂ := fun t ↦ -(deriv (deriv chiOneSub) (1 / 4 + (t : ℂ) * Complex.I))
  have hf_d : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    simpa [f, f', smul_eq_mul, Function.comp_def] using
      (hd0 t).differentiableAt.hasDerivAt.scomp t (hlin t)
  have hf'_d : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t ↦
    (((by simpa [iteratedDeriv_one] using (hd0 t).iterated_deriv 1 :
      AnalyticAt ℂ (deriv chiOneSub) _).differentiableAt.hasDerivAt.scomp t (hlin t)).const_mul
      Complex.I).congr_deriv
      (by simp only [f'', smul_eq_mul]; rw [← mul_assoc, ← sq, Complex.I_sq]; ring)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf_d t).continuousAt
  have hf'_cont : Continuous f' := continuous_iff_continuousAt.mpr fun t ↦ (hf'_d t).continuousAt
  have hf''_cont : Continuous f'' := (continuous_iff_continuousAt.mpr fun t ↦
    ((by simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hd0 t).iterated_deriv 2 :
      AnalyticAt ℂ (deriv (deriv chiOneSub)) _).continuousAt.comp
      (f := fun x : ℝ ↦ (1 / 4 : ℂ) + (x : ℂ) * Complex.I) (by fun_prop))).neg
  have hchi_ne : chiOneSub ((1 / 4 : ℂ) + Complex.I) ≠ 0 := by
    rw [chiOneSub_eq]; refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.exp_ne_zero _)) (Complex.Gamma_ne_zero_of_re_pos (by simp))) fun h0 ↦ ?_
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
    have := congrArg Complex.im hk; simp [Complex.mul_im, Complex.div_ofNat_im] at this
  let c₀ : ℝ := ‖chiOneSub ((1 / 4 : ℂ) + Complex.I)‖ / (2 * Real.pi * 30)
  have hc₀_pos : 0 < c₀ := div_pos (norm_pos_iff.mpr hchi_ne) (by positivity)
  let C_tot : ℝ := (1 / (2 * Real.pi)) * (9 * Mf * Mφ) + 32 * (Real.exp (1 / 4) + 3 * C)
  let R : ℝ := max (max 4 (|Real.log T₀| + 1)) (C_tot / c₀ + 1)
  have hR4 : 4 ≤ R := (le_max_left 4 _).trans (le_max_left _ _); have hR_pos : 0 < R := by linarith
  let T : ℝ := Real.exp (2 * R)
  have hT_ge : T₀ ≤ T := (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.mpr
    (by linarith [le_abs_self (Real.log T₀), abs_nonneg (Real.log T₀),
      (le_max_right 4 (|Real.log T₀| + 1)).trans (le_max_left _ (C_tot / c₀ + 1))]))
  have hT_ge_R : R ≤ T :=
    (by linarith [Real.add_one_le_exp R] : R ≤ Real.exp R).trans (Real.exp_le_exp.mpr (by linarith))
  have hT1 : 1 ≤ T := by linarith
  let rf : ℝ → ℝ := fun v ↦ Real.exp (v - R)
  let W : ℝ → ℂ := fun v ↦
    (bumpPhi01 v : ℂ) * (Real.exp ((v - R) / 4) : ℂ) * Complex.exp (Complex.I * (v : ℂ))
  let diff : ℝ → ℂ := fun v ↦ (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (∫ t in (1 : ℝ)..T, chiOneSub (1 / 4 + (t : ℂ) * Complex.I) *
      (rf v : ℂ) ^ (-((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) * Complex.I) -
    Complex.exp (2 * (σ : ℂ) * (Real.pi : ℂ) * Complex.I * (rf v : ℂ))
  have hW_bd : ∀ v ∈ Set.Icc (0 : ℝ) 1, ‖W v‖ ≤ Real.exp ((v - R) / 4) := fun v hv ↦ by
    have hb := bumpPhi01_bounds hv; dsimp only [W]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm Complex.I (v : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hb.2.1
  have hLHS_err_le : ‖∫ v in (0 : ℝ)..1, W v * diff v‖ ≤ 3 * C * Real.exp (-R / 2) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * C * Real.exp (-R / 2))
      fun v hv ↦ ?_).trans_eq (by norm_num)
    have hvIcc : v ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hv)
    have h4pie : 4 * Real.pi * Real.exp 1 ≤ T := by
      have hpow : (2 : ℝ) ^ (8 : ℕ) ≤ Real.exp 8 := by
        rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
      have : Real.exp 8 ≤ T := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.pi_lt_four, Real.exp_one_lt_d9, Real.exp_pos 1]
    have hrf1 : rf v ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hvIcc.2])
    have hr_le_T : rf v ≤ T / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity), mul_comm]; nlinarith [Real.pi_pos, hrf1, h4pie]
    have hbd := hbound (r := rf v) (Real.exp_pos _) hT_ge
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_le_T h] at hbd
    have hbd' : ‖diff v‖ ≤ C * (rf v) ^ (-(1 / 4 : ℝ)) * (T ^ ((1 / 4 : ℝ) - 1 / 2) +
        T ^ ((1 / 4 : ℝ) + 1 / 2) / (|T - 2 * Real.pi * rf v| + Real.sqrt T)) := hbd
    have hrpow : Real.exp ((v - R) / 4) * (rf v) ^ (-(1 / 4 : ℝ)) = 1 := by
      dsimp only [rf]; rw [← Real.exp_mul, ← Real.exp_add,
        show (v - R) / 4 + (v - R) * -(1 / 4 : ℝ) = 0 by ring, Real.exp_zero]
    have hden : T / 2 ≤ |T - 2 * Real.pi * rf v| + Real.sqrt T := by
      have : 2 * Real.pi * rf v ≤ 2 * Real.pi * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hrf1 (by positivity)
      exact ((by linarith : T / 2 ≤ T - 2 * Real.pi * rf v).trans (le_abs_self _)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have hT_pow1 : T ^ ((1 / 4 : ℝ) - 1 / 2) = Real.exp (-R / 2) := by
      dsimp only [T]; rw [show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4 : ℝ) by norm_num, ← Real.exp_mul]
      congr 1; ring
    have hT_pow2 : T ^ ((1 / 4 : ℝ) + 1 / 2) / (|T - 2 * Real.pi * rf v| + Real.sqrt T) ≤
        2 * Real.exp (-R / 2) := by
      refine (div_le_div_of_nonneg_left (Real.rpow_nonneg (Real.exp_pos _).le _)
        (by positivity) hden).trans_eq ?_
      rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
        show T ^ (3 / 4 : ℝ) / (T / 2) = 2 * (T ^ (3 / 4 : ℝ) / T) by ring,
        ← Real.rpow_sub_one (Real.exp_pos _).ne', show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num,
        ← Real.exp_mul]; congr 2; ring
    rw [norm_mul]
    calc ‖W v‖ * ‖diff v‖
        ≤ Real.exp ((v - R) / 4) * (C * (rf v) ^ (-(1 / 4 : ℝ)) *
            (T ^ ((1 / 4 : ℝ) - 1 / 2) + T ^ ((1 / 4 : ℝ) + 1 / 2) /
              (|T - 2 * Real.pi * rf v| + Real.sqrt T))) :=
          mul_le_mul (hW_bd v hvIcc) hbd' (norm_nonneg _) (Real.exp_pos _).le
      _ = C * (Real.exp ((v - R) / 4) * (rf v) ^ (-(1 / 4 : ℝ))) *
            (T ^ ((1 / 4 : ℝ) - 1 / 2) + T ^ ((1 / 4 : ℝ) + 1 / 2) /
              (|T - 2 * Real.pi * rf v| + Real.sqrt T)) := by ring
      _ ≤ C * 1 * (Real.exp (-R / 2) + 2 * Real.exp (-R / 2)) := by rw [hrpow, hT_pow1]; gcongr
      _ = 3 * C * Real.exp (-R / 2) := by ring
  have hput_le : ‖∫ v in (0 : ℝ)..1,
      W v * Complex.exp (2 * (σ : ℂ) * (Real.pi : ℂ) * Complex.I * (rf v : ℂ))‖ ≤
      Real.exp (1 / 4) * Real.exp (-R / 4) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Real.exp (1 / 4) * Real.exp (-R / 4)) fun v hv ↦ ?_).trans_eq (by norm_num)
    have hvIcc : v ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hv)
    rw [norm_mul, show 2 * (σ : ℂ) * (Real.pi : ℂ) * Complex.I * (rf v : ℂ) =
        ((2 * σ * Real.pi * rf v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (hW_bd v hvIcc).trans ?_; rw [show (v - R) / 4 = v / 4 + -R / 4 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hvIcc.2]))
      (Real.exp_pos _).le
  let cR : ℂ := Complex.I * (R : ℂ); let ER : ℝ → ℂ := fun t ↦ Complex.exp (cR * (t : ℂ))
  let F : ℝ → ℝ → ℂ := fun v t ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) * f t * (bumpPhi01 v : ℂ) *
    Complex.exp (-Complex.I * ((t - 1 : ℝ) : ℂ) * (v : ℂ)) * ER t
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.Icc 1 T) :=
    Continuous.continuousOn ((((continuous_const.mul (hf_cont.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (bumpPhi01_cont.comp continuous_fst))).mul
      (by fun_prop)).mul (by dsimp only [ER]; fun_prop))
  have hW_cont : Continuous W := ((Complex.continuous_ofReal.comp bumpPhi01_cont).mul
    (Complex.continuous_ofReal.comp (by fun_prop))).mul (by fun_prop)
  have hmellin_split : (∫ v in (0 : ℝ)..1, W v * diff v) =
      (∫ v in (0 : ℝ)..1, ∫ t in (1 : ℝ)..T, F v t) - (∫ v in (0 : ℝ)..1,
        W v * Complex.exp (2 * (σ : ℂ) * (Real.pi : ℂ) * Complex.I * (rf v : ℂ))) := by
    refine (intervalIntegral.integral_congr fun v _ ↦ ?_).trans (intervalIntegral.integral_sub
      ((intervalIntegral_contOn hT1 hF_cont).intervalIntegrable_of_Icc zero_le_one)
      ((hW_cont.mul (Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by dsimp only [rf]; fun_prop))))).continuousOn.intervalIntegrable_of_Icc zero_le_one))
    dsimp only [diff]; rw [mul_sub, mul_left_comm (W v), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hrcpow : (rf v : ℂ) ^ (-((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) =
        ((Real.exp (-(v - R) / 4) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * ((v - R : ℝ) : ℂ)) := by
      dsimp only [rf]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp,
        show ((v - R : ℝ) : ℂ) * -((1 / 4 : ℂ) + (t : ℂ) * Complex.I) =
          (((-(v - R) / 4 : ℝ) : ℂ) + -Complex.I * (t : ℂ) * ((v - R : ℝ) : ℂ)) by
        push_cast; ring, Complex.exp_add, Complex.ofReal_exp]
    have hre_c : (Real.exp ((v - R) / 4) : ℂ) * (Real.exp (-(v - R) / 4) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show (v - R) / 4 + -(v - R) / 4 = 0 by ring,
        Real.exp_zero, Complex.ofReal_one]
    have hexp_c : Complex.exp (Complex.I * (v : ℂ)) *
        Complex.exp (-Complex.I * (t : ℂ) * ((v - R : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((t - 1 : ℝ) : ℂ) * (v : ℂ)) * ER t := by
      dsimp only [ER, cR]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [W]; rw [hrcpow]
    calc _ = ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I) * f t * (bumpPhi01 v : ℂ) *
            ((Real.exp ((v - R) / 4) : ℂ) * (Real.exp (-(v - R) / 4) : ℂ)) *
            (Complex.exp (Complex.I * (v : ℂ)) *
              Complex.exp (-Complex.I * (t : ℂ) * ((v - R : ℝ) : ℂ))) := by dsimp only [f]; ring
      _ = F v t := by
          rw [hre_c, mul_one, hexp_c]; dsimp only [F]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  let lead : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * (cR⁻¹ *
    (chiOneSub ((1 / 4 : ℂ) + Complex.I) * ((1 / 30 : ℝ) : ℂ) * Complex.exp (Complex.I * (R : ℂ))))
  have hcR_norm : ‖cR‖ = R := by
    dsimp only [cR]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le]
  have hibp_bd : ‖(∫ v in (0 : ℝ)..1, ∫ t in (1 : ℝ)..T, F v t) + lead‖ ≤
      (1 / (2 * Real.pi)) * (9 * Mf * Mφ) / R ^ 2 := by
    let G : ℝ → ℂ := fun t ↦ f t * phiHat 0 (t - 1)
    let G' : ℝ → ℂ := fun t ↦ f' t * phiHat 0 (t - 1) + f t * phiHat 1 (t - 1)
    let G'' : ℝ → ℂ := fun t ↦
      f'' t * phiHat 0 (t - 1) + 2 * f' t * phiHat 1 (t - 1) + f t * phiHat 2 (t - 1)
    have hp_d : ∀ (m : ℕ) (t : ℝ),
        HasDerivAt (fun x : ℝ ↦ phiHat m (x - 1)) (phiHat (m + 1) (t - 1)) t := fun m t ↦ by
      simpa [Function.comp_def] using
        (phiHat_hasDerivAt m (t - 1)).scomp t ((hasDerivAt_id' t).sub_const 1)
    have hG_d : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦ (hf_d t).mul (hp_d 0 t)
    have hG'_d : ∀ t : ℝ, HasDerivAt G' (G'' t) t := fun t ↦
      (((hf'_d t).mul (hp_d 0 t)).add ((hf_d t).mul (hp_d 1 t))).congr_deriv
        (by dsimp only [G'']; ring)
    have hphi_cont : ∀ m : ℕ, Continuous (phiHat m) :=
      fun m ↦ continuous_iff_continuousAt.mpr fun ξ ↦ (phiHat_hasDerivAt m ξ).continuousAt
    have hG'_c : Continuous G' := continuous_iff_continuousAt.mpr fun t ↦ (hG'_d t).continuousAt
    have hG''_c : Continuous G'' :=
      ((hf''_cont.mul ((hphi_cont 0).comp (continuous_id.sub continuous_const))).add
        ((hf'_cont.const_mul 2).mul ((hphi_cont 1).comp (continuous_id.sub continuous_const)))).add
        (hf_cont.mul ((hphi_cont 2).comp (continuous_id.sub continuous_const)))
    have hmellin_swap : (∫ v in (0 : ℝ)..1, ∫ t in (1 : ℝ)..T, F v t) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (1 : ℝ)..T, G t * ER t := by
      rw [intervalIntegral_swap_cont zero_le_one hT1 hF_cont, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hpull : (∫ v in (0 : ℝ)..1, F v t) = (((1 / (2 * Real.pi) : ℝ) : ℂ) * f t * ER t) *
          phiHat 0 (t - 1) := by
        rw [phiHat, pow_zero, one_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ ↦ by
          simp only [F, ER, pow_zero, one_mul]; ring
      rw [hpull]; dsimp only [G]; ring
    have hlead_eq : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (cR⁻¹ * (G 1 * ER 1)) = lead := by
      have hp0 : phiHat 0 0 = ((1 / 30 : ℝ) : ℂ) := by
        rw [phiHat]; simp [intervalIntegral.integral_ofReal, integral_bumpPhi01_zero_one]
      dsimp only [lead, G, f, ER, cR]; rw [sub_self, hp0, Complex.ofReal_one, one_mul, mul_one]
    have hGbd : ∀ t, 1 ≤ t → ‖G t‖ ≤ Mf * Mφ / t ^ 2 ∧ ‖G' t‖ ≤ 2 * (Mf * Mφ) / t ^ 2 ∧
        ‖G'' t‖ ≤ 4 * (Mf * Mφ) / t ^ 2 := fun t ht ↦ by
      have hp := hφ_bd (t - 1)
      rw [show 1 + |t - 1| = t by rw [abs_of_nonneg (by linarith)]; ring] at hp
      have hm : ∀ (a : ℂ) (m : ℕ), ‖a‖ ≤ Mf → ‖phiHat m (t - 1)‖ ≤ Mφ / t ^ 2 →
          ‖a * phiHat m (t - 1)‖ ≤ Mf * Mφ / t ^ 2 := fun a m ha hm ↦
        (norm_mul _ _).trans_le ((mul_le_mul ha hm (norm_nonneg _) hMf.le).trans_eq (by ring))
      have hf1 : ‖f' t‖ ≤ Mf := by
        dsimp only [f']; rw [norm_mul, Complex.norm_I, one_mul]; exact (hf_bd t).2.1
      have hf2 : ‖f'' t‖ ≤ Mf := by dsimp only [f'']; rw [norm_neg]; exact (hf_bd t).2.2
      have hm4 : ‖2 * f' t * phiHat 1 (t - 1)‖ ≤ 2 * (Mf * Mφ / t ^ 2) := by
        rw [mul_assoc, norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (hm _ 1 hf1 hp.2.1) zero_le_two
      refine ⟨hm (f t) 0 (hf_bd t).1 hp.1, (norm_add_le _ _).trans
        ((add_le_add (hm _ 0 hf1 hp.1) (hm _ 1 (hf_bd t).1 hp.2.1)).trans_eq (by ring)),
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          ((add_le_add (add_le_add (hm _ 0 hf2 hp.1) hm4) (hm _ 2 (hf_bd t).1 hp.2.2)).trans_eq
            (by ring))⟩
    have hcore := norm_ibp2_fourier_le hR_pos hT_ge_R hT1 (mul_nonneg hMf.le hMφ.le) hG_d hG'_d
      hG'_c hG''_c hGbd
    rw [← hlead_eq, hmellin_swap, ← mul_add, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hcore (by positivity)).trans_eq (by ring)
  have hexp_R4 : Real.exp (-R / 4) ≤ 32 / R ^ 2 := by
    have hsum3 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ R / 4) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum3
    rw [show -R / 4 = -(R / 4) by ring, Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hR_pos)]
    calc (Real.exp (R / 4))⁻¹ * R ^ 2 = 32 * ((Real.exp (R / 4))⁻¹ * (R ^ 2 / 32)) := by ring
      _ ≤ 32 * ((Real.exp (R / 4))⁻¹ * Real.exp (R / 4)) := by gcongr; nlinarith
      _ = 32 := by rw [inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hmain_norm : ‖lead‖ = c₀ / R := by
    dsimp only [lead, c₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_inv,
      hcR_norm, norm_mul, mul_comm Complex.I (R : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; ring
  have hlead_eq : -lead = (∫ v in (0 : ℝ)..1, W v * diff v) + (∫ v in (0 : ℝ)..1, W v *
      Complex.exp (2 * (σ : ℂ) * (Real.pi : ℂ) * Complex.I * (rf v : ℂ))) -
      ((∫ v in (0 : ℝ)..1, ∫ t in (1 : ℝ)..T, F v t) + lead) := by rw [hmellin_split]; ring
  have herr_R4 : ‖∫ v in (0 : ℝ)..1, W v * diff v‖ ≤ 3 * C * Real.exp (-R / 4) := hLHS_err_le.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have hmain_tri : c₀ / R ≤ C_tot / R ^ 2 := calc
    c₀ / R = ‖-lead‖ := by rw [norm_neg, hmain_norm]
    _ ≤ ‖∫ v in (0 : ℝ)..1, W v * diff v‖ + ‖∫ v in (0 : ℝ)..1, W v *
            Complex.exp (2 * (σ : ℂ) * (Real.pi : ℂ) * Complex.I * (rf v : ℂ))‖ +
          ‖(∫ v in (0 : ℝ)..1, ∫ t in (1 : ℝ)..T, F v t) + lead‖ := by
        rw [hlead_eq]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (Real.exp (1 / 4) + 3 * C) * Real.exp (-R / 4) +
          (1 / (2 * Real.pi)) * (9 * Mf * Mφ) / R ^ 2 := by
        linarith [add_le_add (add_le_add herr_R4 hput_le) hibp_bd]
    _ ≤ (Real.exp (1 / 4) + 3 * C) * (32 / R ^ 2) +
          (1 / (2 * Real.pi)) * (9 * Mf * Mφ) / R ^ 2 := by gcongr
    _ = C_tot / R ^ 2 := by dsimp only [C_tot]; ring
  rw [div_le_div_iff₀ hR_pos (sq_pos_of_pos hR_pos)] at hmain_tri
  have h1 : c₀ * R ≤ C_tot := le_of_mul_le_mul_right (by linarith) hR_pos
  have h2 : C_tot < c₀ * R :=
    (div_lt_iff₀' hc₀_pos).mp (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  linarith


end Papers.arxiv_2106_03057
