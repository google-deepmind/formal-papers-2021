module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.HigherMuContinuation

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Vanishing of Continued Branch-Point Contributions as $\lambda \to 0^+$

This module proves in Lean with standard axioms that the analytically continued branch-point
contributions `branchContMinus μ a lam` and `branchContPlus μ a lam` converge locally uniformly
to $0$ on the sector $\Sigma_{\pi / 2}$ as $\lambda \to 0^+$, for all $\mu < 1$ and all
non-integer $\mu > 0$ (`main.tex` Section 4, lines 467–481).

## Main declarations

* `Papers.arxiv_2111_09623.tendstoLocallyUniformlyOn_branchContMinus_zero_right`,
  `Papers.arxiv_2111_09623.tendstoLocallyUniformlyOn_branchContPlus_zero_right`.
* `Papers.arxiv_2111_09623.tendsto_branchContMinus_zero_right`,
  `Papers.arxiv_2111_09623.tendsto_branchContPlus_zero_right`.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 4 (lines 467–481).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

private lemma norm_sin_le_cosh_mul_norm (w : ℂ) : ‖Complex.sin w‖ ≤ Real.cosh ‖w‖ * ‖w‖ := by
  have hs := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le
    (f := Complex.sin) (C := Real.cosh ‖w‖)
    (fun z _ ↦ Complex.differentiableAt_sin)
    (fun z hz ↦ by
      rw [Complex.deriv_sin]
      have him : |z.im| ≤ ‖w‖ :=
        (Complex.abs_im_le_norm z).trans
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      exact (norm_cos_le_cosh_im z).trans (Real.cosh_le_cosh.mpr
        (by rwa [abs_of_nonneg (norm_nonneg w)])))
    (Metric.mem_closedBall_self (norm_nonneg w))
    (by simpa [Metric.mem_closedBall, dist_zero_right] using le_rfl)
  simpa using hs

private lemma norm_sinh_ge_re_of_nonneg {z : ℂ} (hz : 0 ≤ z.re) : z.re ≤ ‖Complex.sinh z‖ :=
  (Real.self_le_sinh_iff.mpr hz).trans
    ((le_abs_self (Real.sinh z.re)).trans (abs_sinh_re_le_norm_sinh z))

private lemma tendstoLocallyUniformlyOn_branchIntegral_zero_right (d : ℕ) {μ : ℝ} (hμ : μ < 1) :
    TendstoLocallyUniformlyOn
      (fun (lam : ℝ) (z : ℂ) ↦ z ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∫ t in Ioo (0 : ℝ) 1,
          Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)) *
            (Complex.sin ((lam : ℂ) * z * (t : ℂ)) /
              Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))) /
            (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      (fun _ ↦ (0 : ℂ)) (𝓝[>] (0 : ℝ)) (Complex.openSector (Real.pi / 2)) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε a ha
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  let r : ℝ := a.re / 2
  have hr : 0 < r := half_pos ha_re
  let R : ℝ := ‖a‖ + r
  have hR : 0 < R := by positivity
  refine ⟨Metric.ball a r ∩ Complex.openSector (Real.pi / 2),
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds a hr)) self_mem_nhdsWithin, ?_⟩
  let I₀ : ℝ := ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (-μ)
  have hI₀_int : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ)) (Ioo 0 1) := by
    have hint_sub : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-μ)) (Ioo 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-μ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa using h1.symm.comp_sub_left 1
    refine (hint_sub.const_mul (max 1 (2 ^ (-μ)))).mono' ?_ ?_
    · exact ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun t ht ↦ by
        dsimp only [Pi.sub_apply]; exact Or.inl (by nlinarith [ht.1, ht.2])).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hsub : 0 < 1 - t := sub_pos.mpr ht.2
      have hadd : 0 < 1 + t := by linarith [ht.1]
      have hsq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq.le _),
        show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.mul_rpow hadd.le hsub.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsub.le _)
      rcases le_or_gt 0 (-μ) with hneg | hneg
      · exact (Real.rpow_le_rpow hadd.le (by linarith [ht.2]) hneg).trans (le_max_right _ _)
      · exact ((Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hneg.le).trans_eq
          (Real.rpow_zero _)).trans (le_max_left _ _)
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  let P_pow : ℝ := max (r ^ (1 - 2 * μ)) (R ^ (1 - 2 * μ))
  have hP_pow : 0 ≤ P_pow := by positivity
  let C : ℝ := P_pow * (Real.cosh R * R / (Real.pi * r)) * I₀
  have hC0 : 0 ≤ C := by positivity
  let η : ℝ := min 1 (ε / (2 * (C + 1)))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hη] with lam hlam_mem z hz
  obtain ⟨hz_ball, hz_sec⟩ := hz
  have hlam0 : 0 < lam := hlam_mem.1
  have hlam1 : lam ≤ 1 := hlam_mem.2.le.trans (min_le_left _ _)
  have hz_re : r ≤ z.re := by
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have := (abs_lt.mp ((Complex.abs_re_le_norm (z - a)).trans_lt hz_ball)).1
    dsimp [r] at this ⊢; linarith [Complex.sub_re z a]
  have hz_norm : ‖z‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    calc ‖z‖ = ‖(z - a) + a‖ := by ring_nf
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ r + ‖a‖ := by linarith
      _ = R := by ring
  have hpow_bd : ‖z ^ ((1 - 2 * μ : ℝ) : ℂ)‖ ≤ P_pow := by
    rw [Complex.norm_cpow_real]
    have hz_ge : r ≤ ‖z‖ := hz_re.trans (Complex.re_le_norm z)
    rcases le_or_gt 0 (1 - 2 * μ) with h12 | h12
    · exact (Real.rpow_le_rpow (norm_nonneg z) hz_norm h12).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr hz_ge h12.le).trans (le_max_left _ _)
  have hint_fn : IntegrableOn (fun t : ℝ ↦
        Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)) *
          (Complex.sin ((lam : ℂ) * z * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))) /
          (((1 - t ^ 2) ^ μ : ℝ) : ℂ)) (Ioo 0 1) := by
    have h0 := integrableOn_branchIntegralMinus_integrand lam hμ hz_sec
    have hc : ContinuousOn (fun t : ℝ ↦ Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)))
        (Ioo 0 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ))).continuousOn
    refine h0.norm.mono' ?_ ?_
    · refine ((hc.aestronglyMeasurable measurableSet_Ioo).mul h0.aestronglyMeasurable).congr
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)
    · have hz0 : 0 ≤ z.re := (hr.trans_le hz_re).le
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hexp : ‖Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hrew : (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)).re =
            -((d : ℝ) * Real.pi * z.re * t) := by simp [Complex.mul_re]
        have ht0 : 0 ≤ t := ht.1.le
        have hnn : 0 ≤ (d : ℝ) * Real.pi * z.re * t := by positivity
        rw [hrew]; linarith
      rw [show Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)) *
            (Complex.sin ((lam : ℂ) * z * (t : ℂ)) /
              Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))) /
            (((1 - t ^ 2) ^ μ : ℝ) : ℂ) =
          Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)) *
            ((Complex.sin ((lam : ℂ) * z * (t : ℂ)) /
              Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))) /
              (((1 - t ^ 2) ^ μ : ℝ) : ℂ)) by ring, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hexp
  have hint_norm : ‖∫ t in Ioo (0 : ℝ) 1,
        Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)) *
          (Complex.sin ((lam : ℂ) * z * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))) /
          (((1 - t ^ 2) ^ μ : ℝ) : ℂ)‖ ≤
      lam * (Real.cosh R * R / (Real.pi * r)) * I₀ := by
    have hz0 : 0 ≤ z.re := (hr.trans_le hz_re).le
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)) *
          (Complex.sin ((lam : ℂ) * z * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))) /
          (((1 - t ^ 2) ^ μ : ℝ) : ℂ)‖ ≤
        (lam * (Real.cosh R * R / (Real.pi * r))) * (1 - t ^ 2) ^ (-μ) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hsq : 0 < 1 - t ^ 2 := by nlinarith
      have hexp : ‖Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hrew : (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)).re =
            -((d : ℝ) * Real.pi * z.re * t) := by simp [Complex.mul_re]
        have hnn : 0 ≤ (d : ℝ) * Real.pi * z.re * t := by positivity
        rw [hrew]; linarith
      have harg_norm : ‖(lam : ℂ) * z * (t : ℂ)‖ ≤ R := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hlam0.le, Real.norm_of_nonneg ht0.le]
        calc lam * ‖z‖ * t ≤ 1 * R * 1 := by gcongr
          _ = R := by ring
      have hsin_bd : ‖Complex.sin ((lam : ℂ) * z * (t : ℂ))‖ ≤
          Real.cosh R * (lam * R * t) := by
        have h1 := norm_sin_le_cosh_mul_norm ((lam : ℂ) * z * (t : ℂ))
        have h2 : Real.cosh ‖(lam : ℂ) * z * (t : ℂ)‖ ≤ Real.cosh R :=
          Real.cosh_le_cosh.mpr
            (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR.le]; exact harg_norm)
        have h3 : ‖(lam : ℂ) * z * (t : ℂ)‖ ≤ lam * R * t := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hlam0.le, Real.norm_of_nonneg ht0.le]
          gcongr
        exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (Real.cosh_pos _).le)
      have hsinh_lb : Real.pi * r * t ≤ ‖Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))‖ := by
        have hre : ((Real.pi : ℂ) * z * (t : ℂ)).re = Real.pi * z.re * t := by simp [Complex.mul_re]
        have hnonneg : 0 ≤ ((Real.pi : ℂ) * z * (t : ℂ)).re := by rw [hre]; positivity
        calc Real.pi * r * t ≤ Real.pi * z.re * t := by gcongr
          _ = ((Real.pi : ℂ) * z * (t : ℂ)).re := hre.symm
          _ ≤ ‖Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))‖ := norm_sinh_ge_re_of_nonneg hnonneg
      have hquot : ‖Complex.sin ((lam : ℂ) * z * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))‖ ≤
          lam * (Real.cosh R * R / (Real.pi * r)) := by
        rw [norm_div]
        calc ‖Complex.sin ((lam : ℂ) * z * (t : ℂ))‖ /
              ‖Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))‖
            ≤ (Real.cosh R * (lam * R * t)) / (Real.pi * r * t) :=
              div_le_div₀ (by positivity) hsin_bd (by positivity) hsinh_lb
          _ = lam * (Real.cosh R * R / (Real.pi * r)) := by
              have ht_ne : t ≠ 0 := ht0.ne'
              field_simp [Real.pi_ne_zero, hr.ne', ht_ne]
      rw [norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hsq μ).le, div_eq_mul_inv,
        ← Real.rpow_neg hsq.le]
      calc ‖Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ))‖ *
            ‖Complex.sin ((lam : ℂ) * z * (t : ℂ)) /
              Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ))‖ * (1 - t ^ 2) ^ (-μ)
          ≤ 1 * (lam * (Real.cosh R * R / (Real.pi * r))) * (1 - t ^ 2) ^ (-μ) := by
            gcongr
        _ = (lam * (Real.cosh R * R / (Real.pi * r))) * (1 - t ^ 2) ^ (-μ) := by ring
    calc ‖∫ t in Ioo (0 : ℝ) 1, _‖
        ≤ ∫ t in Ioo (0 : ℝ) 1, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, (lam * (Real.cosh R * R / (Real.pi * r))) * (1 - t ^ 2) ^ (-μ) :=
          setIntegral_mono_on hint_fn.norm (hI₀_int.const_mul _) measurableSet_Ioo hpt
      _ = lam * (Real.cosh R * R / (Real.pi * r)) * I₀ := by
          rw [integral_const_mul]
  rw [dist_zero_left, norm_mul]
  have hlt : C * lam < ε := by
    have hlam_lt : lam < ε / (2 * (C + 1)) := hlam_mem.2.trans_le (min_le_right _ _)
    calc C * lam ≤ (C + 1) * lam := by nlinarith [hlam0]
      _ < (C + 1) * (ε / (2 * (C + 1))) := by gcongr
      _ = ε / 2 := by field_simp [(by linarith : C + 1 ≠ 0)]
      _ < ε := half_lt_self hε
  calc ‖z ^ ((1 - 2 * μ : ℝ) : ℂ)‖ * ‖∫ t in Ioo (0 : ℝ) 1, _‖
      ≤ P_pow * (lam * (Real.cosh R * R / (Real.pi * r)) * I₀) :=
        mul_le_mul hpow_bd hint_norm (norm_nonneg _) hP_pow
    _ = C * lam := by dsimp [C]; ring
    _ < ε := hlt

private lemma tendstoLocallyUniformlyOn_cont_zero_right (F : ℝ → ℝ → ℂ → ℂ)
    (hbase : ∀ {μ : ℝ}, μ < 1 →
      TendstoLocallyUniformlyOn (fun (lam : ℝ) (z : ℂ) ↦ F μ lam z) (fun _ ↦ 0) (𝓝[>] 0)
        (Complex.openSector (Real.pi / 2)))
    (hana : ∀ {μ : ℝ}, (μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1) → ∀ lam : ℝ,
      AnalyticOnNhd ℂ (fun z ↦ F μ lam z) (Complex.openSector (Real.pi / 2)))
    (hstep : ∀ {μ : ℝ}, 0 ≤ μ → ∀ z : ℂ, ∀ lam : ℝ,
      F (μ + 1) lam z = -(1 / (2 * (μ : ℂ) * z)) * deriv (fun w ↦ F μ lam w) z) :
    ∀ (n : ℕ) {μ : ℝ}, ⌊max μ 0⌋₊ = n → (μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1) →
      TendstoLocallyUniformlyOn (fun (lam : ℝ) (z : ℂ) ↦ F μ lam z) (fun _ ↦ 0) (𝓝[>] 0)
        (Complex.openSector (Real.pi / 2)) := by
  intro n
  induction n with
  | zero =>
    intro μ hn _
    exact hbase (lt_of_le_of_lt (le_max_left _ _) (Nat.floor_eq_zero.mp hn))
  | succ m ih =>
    intro μ hn hμ_cond
    have hge1 : 1 ≤ μ := by
      by_contra hlt
      push Not at hlt
      have : ⌊max μ 0⌋₊ = 0 := Nat.floor_eq_zero.mpr (max_lt hlt zero_lt_one)
      omega
    have hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1 := hμ_cond.resolve_left (not_lt.mpr hge1)
    have hμ0_pos : 0 < μ - 1 := lt_of_le_of_ne (by linarith) fun h ↦
      hμ_ni 0 (by simp; linarith)
    have hfl0 : ⌊max (μ - 1) 0⌋₊ = m := by
      rw [max_eq_left hμ0_pos.le]
      rw [max_eq_left (by linarith)] at hn
      rw [Nat.floor_sub_one, hn, Nat.add_sub_cancel]
    have hcond0 : (μ - 1) < 1 ∨ ∀ k : ℕ, (μ - 1) ≠ (k : ℝ) + 1 :=
      Or.inr fun k hk ↦ hμ_ni (k + 1) (by push_cast; linarith)
    have hloc0 := ih hfl0 hcond0
    have hdiff0 : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        DifferentiableOn ℂ (fun z ↦ F (μ - 1) lam z) (Complex.openSector (Real.pi / 2)) :=
      Eventually.of_forall fun lam ↦ (hana hcond0 lam).differentiableOn
    have hderiv0 := hloc0.deriv hdiff0 (Complex.isOpen_openSector (Real.pi / 2))
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hderiv0 ⊢
    intro ε hε a ha
    have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
    let r : ℝ := a.re / 2
    have hr : 0 < r := half_pos ha_re
    let M : ℝ := 1 / (2 * (μ - 1) * r)
    have hM : 0 < M := by positivity
    obtain ⟨t, ht, ht_bd⟩ := hderiv0 (ε / M) (div_pos hε hM) a ha
    refine ⟨t ∩ Metric.ball a r, inter_mem ht (nhdsWithin_le_nhds (Metric.ball_mem_nhds a hr)), ?_⟩
    filter_upwards [ht_bd] with lam hlam z hz
    obtain ⟨hzt, hzball⟩ := hz
    have hF_eq : F μ lam z = -(1 / (2 * ((μ - 1 : ℝ) : ℂ) * z)) *
        deriv (fun w ↦ F (μ - 1) lam w) z := by
      have h1 := hstep hμ0_pos.le z lam
      rwa [sub_add_cancel] at h1
    have hz_re : r ≤ z.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hzball
      have := (abs_lt.mp ((Complex.abs_re_le_norm (z - a)).trans_lt hzball)).1
      dsimp [r] at this ⊢; linarith [Complex.sub_re z a]
    have hz_norm : r ≤ ‖z‖ := hz_re.trans (Complex.re_le_norm z)
    have hpref : ‖-(1 / (2 * ((μ - 1 : ℝ) : ℂ) * z))‖ ≤ M := by
      rw [norm_neg, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hμ0_pos.le]
      dsimp only [M]
      rw [one_div]
      exact inv_anti₀ (by positivity) (by gcongr)
    have hd_lt : ‖deriv (fun w ↦ F (μ - 1) lam w) z‖ < ε / M := by
      simpa [deriv_const'] using hlam z hzt
    rw [dist_zero_left, hF_eq, norm_mul]
    calc ‖-(1 / (2 * ((μ - 1 : ℝ) : ℂ) * z))‖ * ‖deriv (fun w ↦ F (μ - 1) lam w) z‖
        ≤ M * ‖deriv (fun w ↦ F (μ - 1) lam w) z‖ :=
          mul_le_mul_of_nonneg_right hpref (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hd_lt hM
      _ = ε := mul_div_cancel₀ _ hM.ne'

/-- Locally uniform vanishing on $\Sigma_{\pi / 2}$ of `branchContMinus μ a lam` as
$\lambda \to 0^+$ for all $\mu < 1$ or $\mu \notin \mathbb{N}_{\ge 1}$. -/
theorem tendstoLocallyUniformlyOn_branchContMinus_zero_right {μ : ℝ}
    (hμ : μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1) :
    TendstoLocallyUniformlyOn (fun lam a ↦ branchContMinus μ a lam)
      (fun _ ↦ 0) (𝓝[>] 0) (Complex.openSector (Real.pi / 2)) := by
  refine tendstoLocallyUniformlyOn_cont_zero_right (fun μ₀ lam a ↦ branchContMinus μ₀ a lam)
    (fun {μ₀} hlt ↦ ?_) (fun h lam ↦ analyticOnNhd_branchContMinus h lam)
    (fun h0 z lam ↦ branchContMinus_add_one h0 z lam) ⌊max μ 0⌋₊ rfl hμ
  have h0 := tendstoLocallyUniformlyOn_branchIntegral_zero_right 0 hlt
  refine h0.congr fun lam z _ ↦ ?_
  rw [branchContMinus_of_lt_one hlt, branchIntegralMinus_def]
  simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]

/-- Locally uniform vanishing on $\Sigma_{\pi / 2}$ of `branchContPlus μ a lam` as
$\lambda \to 0^+$ for all $\mu < 1$ or $\mu \notin \mathbb{N}_{\ge 1}$. -/
theorem tendstoLocallyUniformlyOn_branchContPlus_zero_right {μ : ℝ}
    (hμ : μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1) :
    TendstoLocallyUniformlyOn (fun lam a ↦ branchContPlus μ a lam)
      (fun _ ↦ 0) (𝓝[>] 0) (Complex.openSector (Real.pi / 2)) := by
  refine tendstoLocallyUniformlyOn_cont_zero_right (fun μ₀ lam a ↦ branchContPlus μ₀ a lam)
    (fun {μ₀} hlt ↦ ?_) (fun h lam ↦ analyticOnNhd_branchContPlus h lam)
    (fun h0 z lam ↦ branchContPlus_add_one h0 z lam) ⌊max μ 0⌋₊ rfl hμ
  have h1 := tendstoLocallyUniformlyOn_branchIntegral_zero_right 1 hlt
  refine h1.congr fun lam z _ ↦ ?_
  rw [branchContPlus_of_lt_one hlt, branchIntegralPlus_def]
  simp only [Nat.cast_one, neg_mul, one_mul]

/-- Pointwise vanishing $\lim_{\lambda \to 0^+} H_{\mu,\mathrm{cont}}^-(a; \lambda) = 0$ on
$\Sigma_{\pi / 2}$ for all $\mu < 1$ or $\mu \notin \mathbb{N}_{\ge 1}$. -/
theorem tendsto_branchContMinus_zero_right {μ : ℝ}
    (hμ : μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun lam : ℝ ↦ branchContMinus μ a lam) (𝓝[>] 0) (𝓝 0) :=
  (tendstoLocallyUniformlyOn_branchContMinus_zero_right hμ).tendsto_at ha

/-- Pointwise vanishing $\lim_{\lambda \to 0^+} H_{\mu,\mathrm{cont}}^+(a; \lambda) = 0$ on
$\Sigma_{\pi / 2}$ for all $\mu < 1$ or $\mu \notin \mathbb{N}_{\ge 1}$. -/
theorem tendsto_branchContPlus_zero_right {μ : ℝ}
    (hμ : μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun lam : ℝ ↦ branchContPlus μ a lam) (𝓝[>] 0) (𝓝 0) :=
  (tendstoLocallyUniformlyOn_branchContPlus_zero_right hμ).tendsto_at ha

end Papers.arxiv_2111_09623

end
