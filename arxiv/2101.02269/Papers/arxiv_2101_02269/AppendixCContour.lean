module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uyen Le, Dmitry E. Pelinovsky, "Green's
   function for the fractional KdV equation on the periodic domain via Mittag-Leffler's
   function", arXiv:2101.02269 (v2), https://arxiv.org/abs/2101.02269, DOI:
   https://doi.org/10.1515/fca-2021-0063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02269.AppendixCBase

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix C Contour: Strip-Shift Residue Identity and Complex Kernels

Formalizes the complex contour-deformation machinery for Appendix C (`GreenFunction.tex` Eq. C.5)
of Uyen Le and Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
periodic domain via Mittag-Leffler's function* (`arXiv:2101.02269v2`), under standard Lean axioms:

- `integral_univ_even`: reduction of $\int_{-\infty}^\infty f(t)\,\mathrm{d}t$ to
  $2 \int_0^\infty f(t)\,\mathrm{d}t$ for even integrable functions;
- `contour_strip_shift_identity`: Cauchy rectangle contour shift across the double pole
  $z = \pi\mathrm{i}$ for $F(z) = \frac{4\mathrm{e}^z}{(1 + \mathrm{e}^z)^2} g(z)
  \mathrm{e}^{\mathrm{i} b z}$ on the strip $0 \le \mathrm{Im}\, z \le 2\pi$;
- `complex_sech_kernel`, `complex_sech_kernel_shift`, and `complex_exp_phase_shift`: boundary
  parameterizations along $\mathrm{Im}\, z = 0$ and $\mathrm{Im}\, z = 2\pi$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

/-- Reduction of the full-line integral of an even integrable function to twice the half-line
integral over $(0, \infty)$. -/
lemma integral_univ_even {f : ℝ → ℝ} (hf : Integrable f volume)
    (heven : ∀ t : ℝ, f (-t) = f t) :
    (∫ t : ℝ, f t) = 2 * ∫ t in Set.Ioi (0 : ℝ), f t := by
  have hneg : (∫ t in Set.Iic (0 : ℝ), f t) = ∫ t in Set.Ioi (0 : ℝ), f (-t) := by
    have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t ↦ f (-t)) (Set.Ioi (0 : ℝ))
    have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by ext t; simp
    simp only [neg_neg] at h1
    rwa [hpre, setIntegral_congr_set Iio_ae_eq_Iic] at h1
  have hsplit : (∫ t : ℝ, f t) = (∫ t in Set.Iic (0 : ℝ), f t) + (∫ t in Set.Ioi (0 : ℝ), f t) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
        hf.integrableOn]
  rw [hsplit, hneg, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ heven t]
  ring

private lemma one_add_exp_ne_zero_of_strip {z : ℂ} (hz_im : z.im ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hz_ne : z ≠ (Real.pi : ℂ) * Complex.I) :
    1 + Complex.exp z ≠ 0 := by
  intro h
  have hexp : Complex.exp z = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : Real.exp z.re = 1 := by
    have hn := congrArg norm hexp
    simpa [Complex.norm_exp] using hn
  have hre : z.re = 0 := Real.exp_injective (hnorm.trans Real.exp_zero.symm)
  have hcos_eq : Real.cos z.im = -1 := by
    have hre_exp := congrArg Complex.re hexp
    rw [Complex.exp_re, hre, Real.exp_zero, one_mul] at hre_exp
    simpa using hre_exp
  have hsin_sq : Real.sin (z.im / 2) ^ 2 = 1 := by
    have h2 := Real.cos_two_mul' (z.im / 2)
    rw [show 2 * (z.im / 2) = z.im by ring] at h2
    linarith [Real.cos_sq_add_sin_sq (z.im / 2)]
  have hhalf_mem : z.im / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [hz_im.1], by linarith [hz_im.2]⟩
  have hsin_one : Real.sin (z.im / 2) = 1 := by
    have hnn := Real.sin_nonneg_of_mem_Icc hhalf_mem
    nlinarith [sq_nonneg (Real.sin (z.im / 2) - 1)]
  have him : z.im = Real.pi := by
    rcases le_total (z.im / 2) (Real.pi / 2) with hle | hge
    · by_contra hne
      have hlt : z.im / 2 < Real.pi / 2 := lt_of_le_of_ne hle fun h1 ↦ hne (by linarith)
      have hslt := Real.strictMonoOn_sin ⟨by linarith [hhalf_mem.1, Real.pi_pos], hle⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
      rw [Real.sin_pi_div_two] at hslt; linarith
    · by_contra hne
      have hsub_lt : Real.pi - z.im / 2 < Real.pi / 2 :=
        lt_of_le_of_ne (by linarith) fun h1 ↦ hne (by linarith)
      have hslt := Real.strictMonoOn_sin
        ⟨by linarith [hhalf_mem.2, Real.pi_pos], hsub_lt.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hsub_lt
      rw [Real.sin_pi_sub, Real.sin_pi_div_two] at hslt; linarith
  exact hz_ne (Complex.ext (by simp [hre]) (by simp [him]))

private lemma integral_boundary_rect_sub_sq_inv {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    (∫ x : ℝ in a..b, (((x : ℂ) + (c : ℂ) * Complex.I - p) ^ 2)⁻¹) -
      (∫ x : ℝ in a..b, (((x : ℂ) + (d : ℂ) * Complex.I - p) ^ 2)⁻¹) +
      Complex.I * (∫ y : ℝ in c..d, (((b : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) -
      Complex.I * (∫ y : ℝ in c..d, (((a : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) = 0 := by
  have hhor : ∀ y : ℝ, y ≠ p.im →
      (∫ x : ℝ in a..b, (((x : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) =
        -(((b : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) -
          -(((a : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I - p ≠ 0 := fun x h ↦ by
      have him : y - p.im = 0 := by simpa using congrArg Complex.im h
      exact hy (sub_eq_zero.mp him)
    have hcont : Continuous (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun x h ↦ hne x (sq_eq_zero_iff.mp h)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -(((t : ℂ) + (y : ℂ) * Complex.I - p)⁻¹))
      (fun x _ ↦ ?_) (hcont.intervalIntegrable a b)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I - p) 1 x := by
      simpa using
        ((Complex.ofRealCLM.hasDerivAt).add_const ((y : ℂ) * Complex.I)).sub_const p
    refine (hd1.inv (hne x)).neg.congr_deriv ?_
    rw [neg_div, neg_neg, one_div, sq]
  have hver : ∀ x : ℝ, x ≠ p.re →
      (∫ y : ℝ in c..d, (((x : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) =
        Complex.I * (((x : ℂ) + (d : ℂ) * Complex.I - p)⁻¹) -
          Complex.I * (((x : ℂ) + (c : ℂ) * Complex.I - p)⁻¹) := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I - p ≠ 0 := fun y h ↦ by
      have hre : x - p.re = 0 := by simpa using congrArg Complex.re h
      exact hx (sub_eq_zero.mp hre)
    have hcont : Continuous (fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun y h ↦ hne y (sq_eq_zero_iff.mp h)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Complex.I * (((x : ℂ) + (t : ℂ) * Complex.I - p)⁻¹))
      (fun y _ ↦ ?_) (hcont.intervalIntegrable c d)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I - p) Complex.I y := by
      simpa using
        (((Complex.ofRealCLM.hasDerivAt).mul_const Complex.I).const_add (x : ℂ)).sub_const p
    refine ((hd1.inv (hne y)).const_mul Complex.I).congr_deriv ?_
    field_simp [hne y]; rw [Complex.I_sq]; ring
  rw [hhor c hc.ne, hhor d hd.ne', hver b hb.ne', hver a ha.ne]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    (((b : ℂ) + (d : ℂ) * Complex.I - p)⁻¹ - ((b : ℂ) + (c : ℂ) * Complex.I - p)⁻¹ -
      ((a : ℂ) + (d : ℂ) * Complex.I - p)⁻¹ + ((a : ℂ) + (c : ℂ) * Complex.I - p)⁻¹) * hI2

private lemma strip_kernel_norm_le {x y : ℝ} (hx : 1 ≤ |x|) :
    ‖4 * Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) /
      (1 + Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2‖ ≤ 16 * Real.exp (-|x|) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hnorm_exp : ‖Complex.exp z‖ = Real.exp x := by rw [Complex.norm_exp]; simp [z]
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, hnorm_exp]
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · have hx1 : 1 ≤ x := by rwa [abs_of_nonneg hx_nn] at hx
    have hden_ge : Real.exp x / 2 ≤ ‖1 + Complex.exp z‖ := by
      have htri : ‖Complex.exp z‖ - ‖(1 : ℂ)‖ ≤ ‖1 + Complex.exp z‖ := by
        simpa [add_comm] using norm_sub_norm_le (Complex.exp z) (-1)
      rw [hnorm_exp, norm_one] at htri
      linarith [Real.add_one_le_exp x]
    have hden_sq : (Real.exp x / 2) ^ 2 ≤ ‖1 + Complex.exp z‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_ge 2
    rw [abs_of_nonneg hx_nn]
    calc 4 * Real.exp x / ‖1 + Complex.exp z‖ ^ 2
        ≤ 4 * Real.exp x / (Real.exp x / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
      _ = 16 * Real.exp (-x) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos x).ne']; ring
  · have hx1 : x ≤ -1 := by have := hx; rw [abs_of_neg hx_neg] at this; linarith
    have hden_ge : 1 / 2 ≤ ‖1 + Complex.exp z‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖Complex.exp z‖ ≤ ‖1 + Complex.exp z‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (-Complex.exp z)
      rw [hnorm_exp, norm_one] at htri
      have hexp_half : Real.exp x ≤ 1 / 2 := by
        have he2 : (2 : ℝ) ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
        rw [Real.exp_neg] at he2
        rw [← inv_inv (Real.exp x)]
        exact (inv_anti₀ two_pos he2).trans_eq (by norm_num)
      linarith
    have hden_sq : (1 / 2 : ℝ) ^ 2 ≤ ‖1 + Complex.exp z‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_ge 2
    rw [abs_of_neg hx_neg, neg_neg]
    calc 4 * Real.exp x / ‖1 + Complex.exp z‖ ^ 2
        ≤ 4 * Real.exp x / (1 / 2 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
      _ = 16 * Real.exp x := by ring

/-- **Strip-shift contour identity across $z = \pi\mathrm{i}$**: for any entire function $g$
satisfying $\|g(z)\| \le \mathrm{e}^{|a|\,|\mathrm{Re}\, z|}$ with $|a| < 1$ and $b > 0$,
shifting the integral of $F(z) = \frac{4\mathrm{e}^z}{(1 + \mathrm{e}^z)^2} g(z)
\mathrm{e}^{\mathrm{i} b z}$ from $\mathbb{R}$ to $\mathbb{R} + 2\pi\mathrm{i}$ picks up the
double-pole residue $8\pi \mathrm{e}^{-\pi b}[b\, g(\pi\mathrm{i}) - \mathrm{i}\,
g'(\pi\mathrm{i})]$.
-/
lemma contour_strip_shift_identity {a b : ℝ} (ha : |a| < 1) (hb : 0 < b)
    {g : ℂ → ℂ} (hg_diff : Differentiable ℂ g)
    (hg_bd : ∀ z : ℂ, ‖g z‖ ≤ Real.exp (|a| * |z.re|)) :
    let F : ℂ → ℂ := fun z ↦
      (4 * Complex.exp z / (1 + Complex.exp z) ^ 2) * g z * Complex.exp (Complex.I * (b : ℂ) * z)
    Integrable (fun t : ℝ ↦ F (t : ℂ)) volume ∧
    Integrable (fun t : ℝ ↦ F ((t : ℂ) + 2 * Real.pi * Complex.I)) volume ∧
    (∫ t : ℝ, F (t : ℂ)) - (∫ t : ℝ, F ((t : ℂ) + 2 * Real.pi * Complex.I)) =
      ((8 * Real.pi : ℝ) : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ) *
        ((b : ℂ) * g ((Real.pi : ℂ) * Complex.I) -
          Complex.I * deriv g ((Real.pi : ℂ) * Complex.I)) := by
  dsimp only
  set F : ℂ → ℂ := fun z ↦
    (4 * Complex.exp z / (1 + Complex.exp z) ^ 2) * g z * Complex.exp (Complex.I * (b : ℂ) * z)
  set p : ℂ := (Real.pi : ℂ) * Complex.I
  have hF_diff : ∀ z : ℂ, z.im ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → z ≠ p →
    DifferentiableAt ℂ F z := by
    intro z hz_im hz_ne
    have hden := one_add_exp_ne_zero_of_strip hz_im hz_ne
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 4 * Complex.exp w / (1 + Complex.exp w) ^ 2) z :=
      (Complex.differentiableAt_exp.const_mul 4).div
        ((differentiableAt_const 1 |>.add Complex.differentiableAt_exp).pow 2)
        (pow_ne_zero 2 hden)
    have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.I * (b : ℂ) * w)) z :=
      Complex.differentiableAt_exp.comp z (differentiableAt_id.const_mul (Complex.I * (b : ℂ)))
    exact (h1.mul (hg_diff z)).mul h3
  have hF_strip_bd : ∀ x y : ℝ, 1 ≤ |x| → y ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 16 * Real.exp ((|a| - 1) * |x|) := by
    intro x y hx hy
    set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz_re : z.re = x := by simp [z]
    have hphase_re : (Complex.I * (b : ℂ) * z).re = -b * y := by
      simp [z, Complex.mul_re, Complex.I_re, Complex.I_im]
    have hphase_le : ‖Complex.exp (Complex.I * (b : ℂ) * z)‖ ≤ 1 := by
      rw [Complex.norm_exp, hphase_re]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
    have hg_le : ‖g z‖ ≤ Real.exp (|a| * |x|) := by simpa [hz_re] using hg_bd z
    dsimp only [F]
    rw [norm_mul, norm_mul]
    calc ‖4 * Complex.exp z / (1 + Complex.exp z) ^ 2‖ * ‖g z‖ *
          ‖Complex.exp (Complex.I * (b : ℂ) * z)‖
        ≤ (16 * Real.exp (-|x|)) * Real.exp (|a| * |x|) * 1 := by
          refine mul_le_mul (mul_le_mul (strip_kernel_norm_le hx) hg_le (norm_nonneg _)
            (by positivity)) hphase_le (norm_nonneg _) (by positivity)
      _ = 16 * Real.exp ((|a| - 1) * |x|) := by
          rw [mul_one, mul_assoc, ← Real.exp_add, show -|x| + |a| * |x| = (|a| - 1) * |x| by ring]
  have hδ_neg : |a| - 1 < 0 := sub_neg.mpr ha
  have hdom_int : Integrable (fun t : ℝ ↦ 16 * Real.exp ((|a| - 1) * |t|)) volume := by
    have hpos : IntegrableOn (fun t : ℝ ↦ 16 * Real.exp ((|a| - 1) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi hδ_neg 0).const_mul 16
    have hneg : IntegrableOn (fun t : ℝ ↦ 16 * Real.exp ((|a| - 1) * (-t))) (Set.Iic 0) := by
      have h1 := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi (0 : ℝ))
        (f := fun t : ℝ ↦ 16 * Real.exp ((|a| - 1) * t))
      have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by ext t; simp
      rw [hpre, integrableOn_congr_set_ae Iio_ae_eq_Iic] at h1
      exact h1.mpr hpos
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · exact hneg.congr_fun (fun t ht ↦ by simp [abs_of_nonpos (mem_Iic.mp ht)]) measurableSet_Iic
    · exact hpos.congr_fun (fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hline_int : ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), y ≠ Real.pi →
      Integrable (fun t : ℝ ↦ F ((t : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro y hy hy_ne
    have hparam : Continuous (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    have hcont : Continuous (fun t : ℝ ↦ F ((t : ℂ) + (y : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hF_diff _ (by simp [hy]) fun h ↦
        hy_ne (by simpa [p] using congrArg Complex.im h)).continuousAt.comp
        hparam.continuousAt
    obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.image
      (continuous_norm.comp hcont)).bddAbove
    set C := max 0 C0
    set K := max 1 (C * Real.exp 1 / 16)
    refine (hdom_int.const_mul K).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    by_cases ht1 : 1 ≤ |t|
    · exact (hF_strip_bd t y ht1 hy).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · push Not at ht1
      have h0 : ‖F ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C :=
        (hC0 (Set.mem_image_of_mem _ (abs_le.mp ht1.le))).trans (le_max_right 0 C0)
      have hexp_ge : 16 * Real.exp (-1) ≤ 16 * Real.exp ((|a| - 1) * |t|) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        nlinarith [abs_nonneg t, abs_nonneg a]
      have hK_le : C ≤ K * (16 * Real.exp (-1)) := by
        calc C = (C * Real.exp 1 / 16) * (16 * Real.exp (-1)) := by
              rw [show (C * Real.exp 1 / 16) * (16 * Real.exp (-1)) =
                C * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add, add_neg_cancel,
                Real.exp_zero, mul_one]
          _ ≤ K * (16 * Real.exp (-1)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact h0.trans (hK_le.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity)))
  have hint0 : Integrable (fun t : ℝ ↦ F (t : ℂ)) volume := by
    simpa using hline_int 0 ⟨le_rfl, Real.two_pi_pos.le⟩ (by linarith [Real.pi_pos])
  have hint2pi : Integrable (fun t : ℝ ↦ F ((t : ℂ) + 2 * Real.pi * Complex.I)) volume := by
    simpa [mul_assoc] using hline_int (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩
      (by linarith [Real.pi_pos])
  set q : ℂ → ℂ := dslope Complex.exp 0
  have hq_diff : Differentiable ℂ q :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_exp.differentiableOn)
  have hq_zero : q 0 = 1 := by simp [q, dslope_same]
  have hq_ne : ∀ z : ℂ, z.im ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → q (z - p) ≠ 0 := by
    intro z hz_im
    by_cases hzp : z = p
    · subst hzp; simp [hq_zero]
    · intro hq0
      have hsub := sub_smul_dslope Complex.exp 0 (z - p)
      rw [sub_zero, smul_eq_mul] at hsub
      change (z - p) * q (z - p) = Complex.exp (z - p) - Complex.exp 0 at hsub
      rw [hq0, mul_zero, Complex.exp_zero, Complex.exp_sub] at hsub
      have hexp_p : Complex.exp p = -1 := Complex.exp_pi_mul_I
      rw [hexp_p, div_neg, div_one] at hsub
      exact one_add_exp_ne_zero_of_strip hz_im hzp (by linear_combination hsub)
  have hq_neg : ∀ w : ℂ, q (-w) = Complex.exp (-w) * q w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [hq_zero]
    · dsimp only [q]
      rw [dslope_of_ne _ (neg_ne_zero.mpr hw), dslope_of_ne _ hw, slope_def_field,
        slope_def_field, sub_zero, sub_zero, Complex.exp_zero, Complex.exp_neg]
      field_simp [hw, Complex.exp_ne_zero w]; ring
  set ψ : ℂ → ℂ := fun w ↦ -4 * Complex.exp w / q w ^ 2
  have hψ_even : ∀ w : ℂ, ψ (-w) = ψ w := by
    intro w; dsimp only [ψ]; rw [hq_neg, mul_pow, Complex.exp_neg]
    by_cases h0 : q w = 0
    · simp [h0]
    · field_simp [pow_ne_zero 2 h0, Complex.exp_ne_zero w]
  have hψ_diff : DifferentiableAt ℂ ψ 0 :=
    (Complex.differentiableAt_exp.const_mul (-4 : ℂ)).div ((hq_diff 0).pow 2)
      (pow_ne_zero 2 (by simp [hq_zero]))
  have hψ_deriv_zero : deriv ψ 0 = 0 := by
    have hcomp : deriv (ψ ∘ fun w : ℂ ↦ -w) 0 = deriv ψ 0 := by
      rw [show (ψ ∘ fun w : ℂ ↦ -w) = ψ from funext hψ_even]
    have h0 : HasDerivAt ψ (deriv ψ 0) (-0) := by simpa using hψ_diff.hasDerivAt
    have hchain : HasDerivAt (ψ ∘ fun w : ℂ ↦ -w) (deriv ψ 0 * (-1)) 0 :=
      h0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    rw [mul_neg_one] at hchain
    rw [hchain.deriv] at hcomp
    have h2 : (2 : ℂ) * deriv ψ 0 = 0 := by linear_combination -hcomp
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hexp_ibp : Complex.exp (Complex.I * (b : ℂ) * p) = ((Real.exp (-Real.pi * b) : ℝ) : ℂ) := by
    have harg : Complex.I * (b : ℂ) * p = ((-Real.pi * b : ℝ) : ℂ) := by
      dsimp only [p]; push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (b : ℂ) * (Real.pi : ℂ) * hI2
    rw [harg, Complex.ofReal_exp]
  set Φ : ℂ → ℂ := fun w ↦ g (p + w) * Complex.exp (Complex.I * (b : ℂ) * (p + w))
  have hΦ_deriv : HasDerivAt Φ
      ((deriv g p + Complex.I * (b : ℂ) * g p) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ)) 0 := by
    have hpw : HasDerivAt (fun w : ℂ ↦ p + w) 1 (0 : ℂ) := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add p
    have hg0 : HasDerivAt (fun w : ℂ ↦ g (p + w)) (deriv g p) (0 : ℂ) := by
      have hg_p : HasDerivAt g (deriv g p) (p + 0) := by simpa using (hg_diff p).hasDerivAt
      convert hg_p.comp (0 : ℂ) hpw using 1
      · rfl
      · rw [mul_one]
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (b : ℂ) * (p + w)) (Complex.I * (b : ℂ))
        (0 : ℂ) := by
      simpa using hpw.const_mul (Complex.I * (b : ℂ))
    have hexp0 : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * (b : ℂ) * (p + w)))
        (Complex.I * (b : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ)) (0 : ℂ) := by
      simpa [hexp_ibp, add_zero, mul_comm] using hlin.cexp
    refine (hg0.mul hexp0).congr_deriv ?_
    rw [add_zero, hexp_ibp]; ring
  set H : ℂ → ℂ := fun w ↦ ψ w * Φ w
  have hH_zero_deriv : deriv H 0 =
      -4 * ((deriv g p + Complex.I * (b : ℂ) * g p) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ)) := by
    have hd : HasDerivAt H
        (deriv ψ 0 * Φ 0 + ψ 0 *
          ((deriv g p + Complex.I * (b : ℂ) * g p) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ))) 0 :=
      hψ_diff.hasDerivAt.mul hΦ_deriv
    rw [hd.deriv, hψ_deriv_zero, zero_mul, zero_add]
    have hψ0 : ψ 0 = -4 := by simp [ψ, hq_zero]
    rw [hψ0]
  set H₁ : ℂ → ℂ := dslope H 0
  set H₂ : ℂ → ℂ := dslope H₁ 0
  set U : Set ℂ := {w : ℂ | q w ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage hq_diff.continuous
  have hU_nhds : U ∈ 𝓝 (0 : ℂ) := hU_open.mem_nhds (by simp [U, hq_zero])
  have hH_on_U : DifferentiableOn ℂ H U := fun w hw ↦ by
    have hψ_at : DifferentiableAt ℂ ψ w :=
      (Complex.differentiableAt_exp.const_mul (-4 : ℂ)).div ((hq_diff w).pow 2) (pow_ne_zero 2 hw)
    have hΦ_at : DifferentiableAt ℂ Φ w :=
      (hg_diff (p + w)).comp w (differentiableAt_id.const_add p) |>.mul
        (Complex.differentiableAt_exp.comp w
          ((differentiableAt_id.const_add p).const_mul (Complex.I * (b : ℂ))))
    exact (hψ_at.mul hΦ_at).differentiableWithinAt
  have hH₂_on_U : DifferentiableOn ℂ H₂ U :=
    (Complex.differentiableOn_dslope hU_nhds).mpr
      ((Complex.differentiableOn_dslope hU_nhds).mpr hH_on_U)
  have hF_laurent : ∀ z : ℂ, z.im ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → z ≠ p →
      F z = H₂ (z - p) + H 0 * (((z - p) ^ 2)⁻¹) + deriv H 0 * ((z - p)⁻¹) := by
    intro z hz_im hz_ne
    set w : ℂ := z - p
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hz_ne
    have hqw : q w ≠ 0 := hq_ne z hz_im
    have h1 : w * H₁ w = H w - H 0 := by
      have hs := sub_smul_dslope H 0 w
      rwa [sub_zero, smul_eq_mul] at hs
    have h2 : w * H₂ w = H₁ w - deriv H 0 := by
      have hs := sub_smul_dslope H₁ 0 w
      have hH1_0 : H₁ 0 = deriv H 0 := by simp [H₁, dslope_same]
      rwa [sub_zero, smul_eq_mul, hH1_0] at hs
    have hH_expand : H w = H 0 + deriv H 0 * w + H₂ w * w ^ 2 := by
      linear_combination -h1 - w * h2
    have hF_eq_H : F z = H w / w ^ 2 := by
      have hexp_p : Complex.exp p = -1 := Complex.exp_pi_mul_I
      have hpw_z : p + w = z := by dsimp only [w]; ring
      have hq_rel : w * q w = -(1 + Complex.exp z) := by
        have hq0 := sub_smul_dslope Complex.exp 0 w
        rw [sub_zero, smul_eq_mul, Complex.exp_zero] at hq0
        change w * q w = Complex.exp (z - p) - 1 at hq0
        rw [Complex.exp_sub, hexp_p, div_neg, div_one] at hq0
        linear_combination hq0
      have hexp_w : Complex.exp w = -Complex.exp z := by
        dsimp only [w]; rw [Complex.exp_sub, hexp_p, div_neg, div_one]
      dsimp only [F, H, ψ, Φ]
      rw [hpw_z, hexp_w]
      have hden_sq : (w * q w) ^ 2 = (1 + Complex.exp z) ^ 2 := by rw [hq_rel]; ring
      calc (4 * Complex.exp z / (1 + Complex.exp z) ^ 2) * g z *
            Complex.exp (Complex.I * (b : ℂ) * z)
          = (4 * Complex.exp z / (w * q w) ^ 2) * g z *
              Complex.exp (Complex.I * (b : ℂ) * z) := by rw [hden_sq]
        _ = (-4 * -Complex.exp z / q w ^ 2) *
              (g z * Complex.exp (Complex.I * (b : ℂ) * z)) / w ^ 2 := by
            field_simp [hw_ne, hqw]
    rw [hF_eq_H, hH_expand]; field_simp [hw_ne]; ring
  have hrect_eq : ∀ R : ℝ, 1 ≤ R →
      (∫ t : ℝ in (-R)..R, F (t : ℂ)) -
        (∫ t : ℝ in (-R)..R, F ((t : ℂ) + 2 * Real.pi * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F ((-R : ℂ) + (y : ℂ) * Complex.I)) =
      ((8 * Real.pi : ℝ) : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ) *
        ((b : ℂ) * g p - Complex.I * deriv g p) := by
    intro R hR
    have hp_re1 : -R < p.re := by simp [p]; linarith
    have hp_re2 : p.re < R := by simp [p]; linarith
    have hp_im1 : (0 : ℝ) < p.im := by simp [p, Real.pi_pos]
    have hp_im2 : p.im < 2 * Real.pi := by simp [p]; linarith [Real.pi_pos]
    have hH2_rect :
        (∫ t : ℝ in (-R)..R, H₂ ((t : ℂ) - p)) -
          (∫ t : ℝ in (-R)..R, H₂ ((t : ℂ) + (2 * Real.pi : ℝ) * Complex.I - p)) +
          Complex.I *
            (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), H₂ ((R : ℂ) + (y : ℂ) * Complex.I - p)) -
          Complex.I *
            (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), H₂ ((-R : ℂ) + (y : ℂ) * Complex.I - p)) =
        0 := by
      have hdiff_rect : DifferentiableOn ℂ (fun z : ℂ ↦ H₂ (z - p))
          (Set.uIcc (-R : ℂ).re ((R : ℂ) + (2 * Real.pi : ℝ) * Complex.I).re ×ℂ
            Set.uIcc (-R : ℂ).im ((R : ℂ) + (2 * Real.pi : ℝ) * Complex.I).im) := by
        refine hH₂_on_U.comp (differentiable_id.sub_const p).differentiableOn fun z hz ↦ ?_
        apply hq_ne z
        have h1 : (-R : ℂ).im = 0 := by simp
        have h2 : ((R : ℂ) + (2 * Real.pi : ℝ) * Complex.I).im = 2 * Real.pi := by simp
        have him := hz.2
        rwa [h1, h2, Set.uIcc_of_le Real.two_pi_pos.le] at him
      simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun z : ℂ ↦ H₂ (z - p)) (-R) ((R : ℂ) + (2 * Real.pi : ℝ) * Complex.I) hdiff_rect
    have hinv1 := Complex.integral_boundary_rect_inv_sub hp_re1 hp_re2 hp_im1 hp_im2
    have hinv2 := integral_boundary_rect_sub_sq_inv hp_re1 hp_re2 hp_im1 hp_im2
    have hhor : ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), y ≠ Real.pi →
        (∫ t : ℝ in (-R)..R, F ((t : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-R)..R, H₂ ((t : ℂ) + (y : ℂ) * Complex.I - p)) +
          H 0 * (∫ t : ℝ in (-R)..R, (((t : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) +
          deriv H 0 * (∫ t : ℝ in (-R)..R, ((t : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) := by
      intro y hy hy_ne
      have hne_all : ∀ t : ℝ, (t : ℂ) + (y : ℂ) * Complex.I ≠ p := fun t h ↦ by
        have him : y = Real.pi := by simpa [p] using congrArg Complex.im h
        exact hy_ne him
      have hsub : Continuous (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I - p) := by fun_prop
      have hcont_H2 : Continuous (fun t : ℝ ↦ H₂ ((t : ℂ) + (y : ℂ) * Complex.I - p)) :=
        hH₂_on_U.continuousOn.comp_continuous hsub fun t ↦
          hq_ne ((t : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy)
      have hcont_2 : Continuous (fun t : ℝ ↦ (((t : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun t h ↦ hne_all t (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
      have hcont_1 : Continuous (fun t : ℝ ↦ ((t : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun t h ↦ hne_all t (sub_eq_zero.mp h)
      calc (∫ t : ℝ in (-R)..R, F ((t : ℂ) + (y : ℂ) * Complex.I))
          = ∫ t : ℝ in (-R)..R, (H₂ ((t : ℂ) + (y : ℂ) * Complex.I - p) +
              H 0 * (((t : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹ +
              deriv H 0 * ((t : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) :=
            intervalIntegral.integral_congr fun t _ ↦
              hF_laurent ((t : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy) (hne_all t)
        _ = (∫ t : ℝ in (-R)..R, H₂ ((t : ℂ) + (y : ℂ) * Complex.I - p)) +
              H 0 * (∫ t : ℝ in (-R)..R, (((t : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) +
              deriv H 0 * (∫ t : ℝ in (-R)..R, ((t : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) := by
            rw [intervalIntegral.integral_add
                ((hcont_H2.intervalIntegrable _ _).add
                  ((hcont_2.const_mul _).intervalIntegrable _ _))
                ((hcont_1.const_mul _).intervalIntegrable _ _),
              intervalIntegral.integral_add (hcont_H2.intervalIntegrable _ _)
                ((hcont_2.const_mul _).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hver : ∀ x : ℝ, x ≠ 0 →
        (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), H₂ ((x : ℂ) + (y : ℂ) * Complex.I - p)) +
          H 0 *
            (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), (((x : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) +
          deriv H 0 *
            (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), ((x : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) := by
      intro x hx_ne
      have hne_all : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ p := fun y h ↦ by
        have hre : x = 0 := by simpa [p] using congrArg Complex.re h
        exact hx_ne hre
      have hsub : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I - p) := by fun_prop
      have hcont_H2 : ContinuousOn (fun y : ℝ ↦ H₂ ((x : ℂ) + (y : ℂ) * Complex.I - p))
          (Set.Icc 0 (2 * Real.pi)) :=
        hH₂_on_U.continuousOn.comp hsub.continuousOn fun y hy ↦
          hq_ne ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy)
      have hcont_2 : Continuous (fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun y h ↦ hne_all y (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
      have hcont_1 : Continuous (fun y : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun y h ↦ hne_all y (sub_eq_zero.mp h)
      have hint_H2 : IntervalIntegrable (fun y : ℝ ↦ H₂ ((x : ℂ) + (y : ℂ) * Complex.I - p))
          volume 0 (2 * Real.pi) :=
        hcont_H2.intervalIntegrable_of_Icc Real.two_pi_pos.le
      calc (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) + (y : ℂ) * Complex.I))
          = ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
              (H₂ ((x : ℂ) + (y : ℂ) * Complex.I - p) +
                H 0 * (((x : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹ +
                deriv H 0 * ((x : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) :=
            intervalIntegral.integral_congr fun y hy ↦
              hF_laurent ((x : ℂ) + (y : ℂ) * Complex.I)
                (by simpa [Set.uIcc_of_le Real.two_pi_pos.le] using hy) (hne_all y)
        _ = (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), H₂ ((x : ℂ) + (y : ℂ) * Complex.I - p)) +
              H 0 *
                (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
                  (((x : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) +
              deriv H 0 *
                (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), ((x : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) := by
            rw [intervalIntegral.integral_add
                (hint_H2.add ((hcont_2.const_mul _).intervalIntegrable _ _))
                ((hcont_1.const_mul _).intervalIntegrable _ _),
              intervalIntegral.integral_add hint_H2 ((hcont_2.const_mul _).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hbot_congr := hhor 0 ⟨le_rfl, Real.two_pi_pos.le⟩ (by linarith [Real.pi_pos])
    have htop_congr := hhor (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩ (by linarith [Real.pi_pos])
    have hright_congr := hver R (by linarith)
    have hleft_congr := hver (-R) (by linarith)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hbot_congr
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at htop_congr
    rw [Complex.ofReal_neg] at hinv1 hinv2 hleft_congr
    rw [hbot_congr, htop_congr, hright_congr, hleft_congr]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at hinv1 hinv2
    have hcomb :
        ((∫ t : ℝ in (-R)..R, H₂ ((t : ℂ) - p)) +
          H 0 * (∫ t : ℝ in (-R)..R, (((t : ℂ) - p) ^ 2)⁻¹) +
              deriv H 0 * (∫ t : ℝ in (-R)..R, ((t : ℂ) - p)⁻¹)) -
            ((∫ t : ℝ in (-R)..R, H₂ ((t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I - p)) +
              H 0 *
                (∫ t : ℝ in (-R)..R, (((t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I - p) ^ 2)⁻¹) +
              deriv H 0 *
                (∫ t : ℝ in (-R)..R, ((t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I - p)⁻¹)) +
          Complex.I *
            ((∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), H₂ ((R : ℂ) + (y : ℂ) * Complex.I - p)) +
              H 0 *
                (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
                  (((R : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) +
              deriv H 0 *
                (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), ((R : ℂ) + (y : ℂ) * Complex.I - p)⁻¹)) -
          Complex.I *
            ((∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), H₂ (-(R : ℂ) + (y : ℂ) * Complex.I - p)) +
              H 0 *
                (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
                  ((-(R : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) +
              deriv H 0 *
                (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), (-(R : ℂ) + (y : ℂ) * Complex.I - p)⁻¹)) =
        deriv H 0 * (2 * (Real.pi : ℂ) * Complex.I) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hH2_rect
      linear_combination hH2_rect + H 0 * hinv2 + deriv H 0 * hinv1
    rw [hcomb, hH_zero_deriv,
      show ((8 * Real.pi : ℝ) : ℂ) = 8 * (Real.pi : ℂ) by push_cast; ring]
    calc -4 * ((deriv g p + Complex.I * (b : ℂ) * g p) *
            ((Real.exp (-Real.pi * b) : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
        = -8 * (Real.pi : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ) * (b : ℂ) * g p *
            Complex.I ^ 2 -
          8 * (Real.pi : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ) * Complex.I * deriv g p := by
          ring
      _ = 8 * (Real.pi : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ) *
            ((b : ℂ) * g p - Complex.I * deriv g p) := by
          rw [Complex.I_sq]; ring
  have hbot_lim :
      Tendsto (fun R : ℝ ↦ ∫ t : ℝ in (-R)..R, F (t : ℂ)) atTop (𝓝 (∫ t : ℝ, F (t : ℂ))) :=
    intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id
  have htop_lim :
      Tendsto (fun R : ℝ ↦ ∫ t : ℝ in (-R)..R, F ((t : ℂ) + 2 * Real.pi * Complex.I))
        atTop (𝓝 (∫ t : ℝ, F ((t : ℂ) + 2 * Real.pi * Complex.I))) :=
    intervalIntegral_tendsto_integral hint2pi tendsto_neg_atTop_atBot tendsto_id
  have hside_lim : ∀ c : ℝ, |c| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
        F (((c * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro c hc
    have hbd_lim : Tendsto (fun R : ℝ ↦ 16 * Real.exp ((|a| - 1) * R) * |2 * Real.pi - 0|)
        atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp ((|a| - 1) * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hδ_neg tendsto_id)
      simpa using (hexp0.const_mul 16).mul_const |2 * Real.pi - 0|
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hy_mem : y ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hy
      exact Set.Ioc_subset_Icc_self hy
    have hcR : |c * R| = R := by rw [abs_mul, hc, one_mul, abs_of_pos (by linarith)]
    simpa [hcR] using hF_strip_bd (c * R) y (by linarith) hy_mem
  have hright_lim :
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
        F ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hside_lim 1 (by norm_num)
  have hleft_lim :
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
        F ((-R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hside_lim (-1) (by norm_num)
  have hlim_lhs :
      Tendsto (fun R : ℝ ↦
        (∫ t : ℝ in (-R)..R, F (t : ℂ)) -
          (∫ t : ℝ in (-R)..R, F ((t : ℂ) + 2 * Real.pi * Complex.I)) +
          Complex.I *
            (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F ((R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I *
            (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F ((-R : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 ((∫ t : ℝ, F (t : ℂ)) -
          (∫ t : ℝ, F ((t : ℂ) + 2 * Real.pi * Complex.I)))) := by
    simpa using ((hbot_lim.sub htop_lim).add (hright_lim.const_mul Complex.I)).sub
      (hleft_lim.const_mul Complex.I)
  have hlim_rhs :
      Tendsto (fun R : ℝ ↦
        (∫ t : ℝ in (-R)..R, F (t : ℂ)) -
          (∫ t : ℝ in (-R)..R, F ((t : ℂ) + 2 * Real.pi * Complex.I)) +
          Complex.I *
            (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F ((R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I *
            (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F ((-R : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (((8 * Real.pi : ℝ) : ℂ) * ((Real.exp (-Real.pi * b) : ℝ) : ℂ) *
          ((b : ℂ) * g p - Complex.I * deriv g p))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact (hrect_eq R hR).symm)
  exact ⟨hint0, hint2pi, tendsto_nhds_unique hlim_lhs hlim_rhs⟩

/-- Real-axis restriction of the complex sech-squared kernel $\frac{4\mathrm{e}^t}{(1 +
\mathrm{e}^t)^2} = \mathrm{sech}^2(t / 2)$. -/
lemma complex_sech_kernel (t : ℝ) :
    4 * Complex.exp (t : ℂ) / (1 + Complex.exp (t : ℂ)) ^ 2 =
      ((Real.sech (t / 2) ^ 2 : ℝ) : ℂ) := by
  rw [sech_half_sq_eq_four_mul_exp_div]
  push_cast [Complex.ofReal_exp]
  rfl

/-- Shifted-line ($2\pi\mathrm{i}$) periodicity of the complex sech-squared kernel. -/
lemma complex_sech_kernel_shift (t : ℝ) :
    4 * Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I) /
      (1 + Complex.exp ((t : ℂ) + 2 * Real.pi * Complex.I)) ^ 2 =
      ((Real.sech (t / 2) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  exact complex_sech_kernel t

/-- Shifted-line decomposition of $\mathrm{e}^{\mathrm{i} b (t + 2\pi\mathrm{i})}$ into
$\mathrm{e}^{-2\pi b}(\cos(bt) + \mathrm{i}\sin(bt))$. -/
lemma complex_exp_phase_shift (b t : ℝ) :
    Complex.exp (Complex.I * (b : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I)) =
      ((Real.exp (-2 * Real.pi * b) : ℝ) : ℂ) *
        ((Real.cos (b * t) : ℂ) + (Real.sin (b * t) : ℂ) * Complex.I) := by
  have harg : Complex.I * (b : ℂ) * ((t : ℂ) + 2 * Real.pi * Complex.I) =
      ((-2 * Real.pi * b : ℝ) : ℂ) + ((b * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 2 * (Real.pi : ℂ) * (b : ℂ) * hI2
  rw [harg, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

end Papers.arxiv_2101_02269
