module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.ThirdOrderGlobal
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Convergence of the Shifted ODE Method (Section 3.5)

Formalizes Section 3.5 (`.tex` lines 723–765) of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* `lpNorm_shiftedX_sub_uldX_le_yErr`: position recovery `L_2` inequality
  `‖\widetilde{x}_n - x_{t_n}‖_{L_2} ≤ (√2 / (γ - 2 * lam)) * ‖y_n‖_{L_2}` (`L747–752`).
* Dimension- and step-size-uniformity bounds showing that `constC6Rep`, `constC8YRep`, and
  `constC11FullRep` on `(0, h_max]` and all `d : ℕ` are bounded above by their strictly positive
  values at `(d = 1, h = h_max)`.
* `mainConstC1`, `mainConstC2`, `mainConstC3`: explicit `(d, h)`-independent convergence constants
  for `0 < h ≤ h_max`.
* **Main convergence estimates (`thm:the_estimates`)**:
  - explicit-constant forms `lpNorm_shiftedX_sub_uldX_low_le`,
    `lpNorm_shiftedX_sub_uldX_med_le`, `lpNorm_shiftedX_sub_uldX_high_le`;
  - existential `(d, h)`-uniform forms `exists_main_low_estimate` (`eq:low_estimate`),
    `exists_main_med_estimate` (`eq:med_estimate`), and `exists_main_high_estimate`
    (`eq:high_estimate`).
* **Remark (`L742–745`, `W_2` convergence to `e^{-f}`)**:
  `wassersteinEDist_shiftedX_posGibbs_le` and real-valued `W_2` error bounds in all three
  regularity regimes (`table:ode_convergence`) using `TauCeti.wassersteinEDist`.
* **Condition-number asymptotic (`L758–762`)**:
  `mainConstC1_zero_eq_constLeadC1Rep` and `exists_mainConstC1_sub_constLeadC1Rep_le` establishing
  `c_1(h_max) = constLeadC1Rep γ u m M lam + O(h_max)` as `h_max → 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section UniformConstantBounds

lemma natCast_inv_le_one (d : ℕ) : (d : ℝ)⁻¹ ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hd)

lemma natCast_rpow_neg_half_le_one (d : ℕ) : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    exact zero_le_one
  · calc (d : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one
            (by exact_mod_cast Nat.pos_of_ne_zero hd) (by norm_num)
      _ = 1 := Real.one_rpow _

lemma constC_le_constC_one (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    constC d p ≤ constC 1 p := by
  rcases hp with rfl | rfl | rfl
  · simp [constC_two]
  · rw [constC_four, constC_four]
    have h1 := natCast_inv_le_one d
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [Nat.cast_one]
    norm_num
    linarith
  · rw [constC_eight, constC_eight]
    have h1 := natCast_inv_le_one d
    have h0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [← inv_pow]
      exact (pow_le_pow_left₀ h0 h1 2).trans_eq (one_pow 2)
    have h3 : ((d : ℝ) ^ 3)⁻¹ ≤ 1 := by
      rw [← inv_pow]
      exact (pow_le_pow_left₀ h0 h1 3).trans_eq (one_pow 3)
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [Nat.cast_one]
    norm_num
    linarith

lemma constCB_le_constCB_one (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    constCB d p ≤ constCB 1 p := by
  rw [constCB_def, constCB_def]
  exact mul_le_mul_of_nonneg_left (constC_le_constC_one d hp) (by positivity)

lemma constCK_le_constCK_one (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    constCK d p ≤ constCK 1 p := by
  rw [constCK_def, constCK_def]
  exact mul_le_mul_of_nonneg_left (constC_le_constC_one d hp) (by positivity)

private lemma exp_step_quad_mono {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    Real.exp (γ * h + (1 / 2) * u * M * h ^ 2) ≤
      Real.exp (γ * h_max + (1 / 2) * u * M * h_max ^ 2) := by
  have hsq : h ^ 2 ≤ h_max ^ 2 := pow_le_pow_left₀ hh0 hh 2
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hh hγ,
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / 2) * u * M by positivity)]

lemma constC1_mono_h {γ u M lam h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hlam : 2 * lam < γ) (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC1 γ u M lam h ≤ constC1 γ u M lam h_max := by
  rw [constC1_def, constC1_def]
  have hη : 0 ≤ etaVal γ lam := by rw [etaVal_def]; linarith
  have hsub : 0 < etaVal γ lam - lam := by rw [etaVal_def]; linarith
  have hexp := exp_step_quad_mono hγ hu hM hh0 hh
  have hlin : γ + u * M * h ≤ γ + u * M * h_max := by
    nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hu hM)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hlin
    (by positivity) (by positivity)

lemma constC1Rep_mono_h {γ u M lam h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hlam : 2 * lam < γ) (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC1Rep γ u M lam h ≤ constC1Rep γ u M lam h_max := by
  rw [constC1Rep_def, constC1Rep_def]
  have hc1 := constC1_mono_h hγ hu hM hlam hh0 hh
  have hsub : 0 < etaVal γ lam - lam := by rw [etaVal_def]; linarith
  have hexp := exp_step_quad_mono hγ hu hM hh0 hh
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hprod : (γ + u * M * h) * h ≤ (γ + u * M * h_max) * h_max :=
    mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hu hM)]) hh hh0
      (by positivity)
  have hprod2 : (1 / 2) * (γ + u * M * h) * h * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2) ≤
      (1 / 2) * (γ + u * M * h_max) * h_max *
        Real.exp (γ * h_max + (1 / 2) * u * M * h_max ^ 2) := by
    calc (1 / 2) * (γ + u * M * h) * h * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2)
        = ((1 / 2) * ((γ + u * M * h) * h)) * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2) := by ring
      _ ≤ ((1 / 2) * ((γ + u * M * h_max) * h_max)) *
            Real.exp (γ * h_max + (1 / 2) * u * M * h_max ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num)) hexp
            (Real.exp_pos _).le (by positivity)
      _ = (1 / 2) * (γ + u * M * h_max) * h_max *
            Real.exp (γ * h_max + (1 / 2) * u * M * h_max ^ 2) := by ring
  exact add_le_add hc1 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

lemma constC2_le_one_hmax (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC2 d p γ u M h ≤ constC2 1 p γ u M h_max := by
  rw [constC2_def, constC2_def]
  have hcb := constCB_le_constCB_one d hp
  have hck := constCK_le_constCK_one d hp
  have hck0 := constCK_nonneg d p
  have hcb0 := constCB_nonneg d p
  have hσ0 := sigmaVal_nonneg γ u
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hsq : h ^ 2 ≤ h_max ^ 2 := pow_le_pow_left₀ hh0 hh 2
  have ht1 : constCK d p * h ≤ constCK 1 p * h_max :=
    mul_le_mul hck hh hh0 (constCK_nonneg 1 p)
  have ht2 : constCK d p * h ^ 2 ≤ constCK 1 p * h_max ^ 2 :=
    mul_le_mul hck hsq (sq_nonneg h) (constCK_nonneg 1 p)
  have hmid : (2 / 3) * constCB d p + (1 / 2) * γ * constCK d p * h +
        (1 / 6) * u * M * constCK d p * h ^ 2 ≤
      (2 / 3) * constCB 1 p + (1 / 2) * γ * constCK 1 p * h_max +
        (1 / 6) * u * M * constCK 1 p * h_max ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ (1 / 2) * γ by positivity)
    have a2 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ (1 / 6) * u * M by positivity)
    linarith
  have hexp := exp_step_quad_mono hγ hu hM hh0 hh
  exact mul_le_mul (mul_le_mul_of_nonneg_left hmid hσ0) hexp (Real.exp_pos _).le
    (mul_nonneg hσ0 (by have := constCB_nonneg 1 p; have := constCK_nonneg 1 p; positivity))

lemma constC3_le_one_hmax (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC3 d p γ u M h ≤ constC3 1 p γ u M h_max := by
  rw [constC3_def, constC3_def]
  exact add_le_add (constC2_le_one_hmax d hp hγ hu hM hh0 hh)
    (mul_le_mul_of_nonneg_left (constCK_le_constCK_one d hp) (sigmaVal_nonneg γ u))

lemma constC4Rep_le_one_hmax (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC4Rep d p γ u M h ≤ constC4Rep 1 p γ u M h_max := by
  rw [constC4Rep_def, constC4Rep_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hc3 := constC3_le_one_hmax d hp hγ hu hM hh0 hh
  have hlin : (γ + (1 / 2) * u * M * h) * h ≤ (γ + (1 / 2) * u * M * h_max) * h_max :=
    mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hu hM)]) hh hh0
      (by positivity)
  have hprod : constC3 d p γ u M h * (γ + (1 / 2) * u * M * h) * h ≤
      constC3 1 p γ u M h_max * (γ + (1 / 2) * u * M * h_max) * h_max := by
    calc constC3 d p γ u M h * (γ + (1 / 2) * u * M * h) * h
        = constC3 d p γ u M h * ((γ + (1 / 2) * u * M * h) * h) := by ring
      _ ≤ constC3 1 p γ u M h_max * ((γ + (1 / 2) * u * M * h_max) * h_max) :=
          mul_le_mul hc3 hlin (by positivity) (constC3_nonneg 1 p hγ hu hM hh_max0)
      _ = constC3 1 p γ u M h_max * (γ + (1 / 2) * u * M * h_max) * h_max := by ring
  exact add_le_add (mul_le_mul_of_nonneg_left (constCB_le_constCB_one d hp) (sigmaVal_nonneg γ u))
    hprod

lemma constC5_le_one_hmax (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC5 d p γ u M h ≤ constC5 1 p γ u M h_max := by
  rw [constC5_def, constC5_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hc3 := constC3_le_one_hmax d hp hγ hu hM hh0 hh
  have hexp : Real.exp (γ * h) ≤ Real.exp (γ * h_max) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hγ)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc3 (mul_nonneg hu hM)) hexp
    (Real.exp_pos _).le (mul_nonneg (mul_nonneg hu hM) (constC3_nonneg 1 p hγ hu hM hh_max0))

lemma constC6Rep_le_one_hmax (d : ℕ) {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC6Rep d γ u M h ≤ constC6Rep 1 γ u M h_max := by
  rw [constC6Rep_def, constC6Rep_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hc2 := constC2_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have hc3 := constC3_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have hck := constCK_le_constCK_one d (Or.inl rfl)
  have hc2_0 := constC2_nonneg d 2 hγ hu hM hh0
  have hc3_0 := constC3_nonneg d 2 hγ hu hM hh0
  have hc3_1 := constC3_nonneg 1 2 hγ hu hM hh_max0
  have hck_0 := constCK_nonneg d 2
  have hσ_0 := sigmaVal_nonneg γ u
  have hprod_c3h : constC3 d 2 γ u M h * h ≤ constC3 1 2 γ u M h_max * h_max :=
    mul_le_mul hc3 hh hh0 hc3_1
  have hin : γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
        γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h ≤
      γ ^ 2 * constC2 1 2 γ u M h_max + u * M * constC3 1 2 γ u M h_max +
        γ ^ 2 * sigmaVal γ u * constCK 1 2 +
        (1 / 4) * γ * u * M * constC3 1 2 γ u M h_max * h_max := by
    have t1 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg γ)
    have t2 := mul_le_mul_of_nonneg_left hc3 (mul_nonneg hu hM)
    have t3 := mul_le_mul_of_nonneg_left hck (mul_nonneg (sq_nonneg γ) hσ_0)
    have t4 := mul_le_mul_of_nonneg_left hprod_c3h (show 0 ≤ (1 / 4) * γ * u * M by positivity)
    linarith
  have htail : (1 / 6) * γ * (γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
        γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h) * h ≤
      (1 / 6) * γ * (γ ^ 2 * constC2 1 2 γ u M h_max + u * M * constC3 1 2 γ u M h_max +
        γ ^ 2 * sigmaVal γ u * constCK 1 2 +
        (1 / 4) * γ * u * M * constC3 1 2 γ u M h_max * h_max) * h_max :=
    mul_le_mul (mul_le_mul_of_nonneg_left hin (by positivity)) hh hh0
      (mul_nonneg (by positivity)
        (by have := constC2_nonneg 1 2 hγ hu hM hh_max0; have := constCK_nonneg 1 2; positivity))
  exact add_le_add (mul_le_mul_of_nonneg_left hc3 (mul_nonneg hu hM)) htail

lemma constCAbsV_le_one (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) (u : ℝ) :
    constCAbsV d p u ≤ constCAbsV 1 p u := by
  rw [constCAbsV_def, constCAbsV_def]
  exact mul_le_mul_of_nonneg_right (constC_le_constC_one d hp) (Real.sqrt_nonneg u)

lemma constCX_le_one (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) (u : ℝ) :
    constCX d p u ≤ constCX 1 p u :=
  constCAbsV_le_one d hp u

lemma constCAbsWVRep_le_one_hmax (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constCAbsWVRep d p γ u M h ≤ constCAbsWVRep 1 p γ u M h_max := by
  rw [constCAbsWVRep_def, constCAbsWVRep_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  exact add_le_add (constCAbsV_le_one d hp u)
    (mul_le_mul (constC4Rep_le_one_hmax d hp hγ hu hM hh0 hh) (Real.sqrt_le_sqrt hh)
      (Real.sqrt_nonneg h) (constC4Rep_nonneg 1 p hγ hu hM hh_max0))

lemma constCWX_le_one_hmax (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constCWX d p γ u M h ≤ constCWX 1 p γ u M h_max := by
  rw [constCWX_def, constCWX_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  exact add_le_add (constCX_le_one d hp u)
    (mul_le_mul (constC3_le_one_hmax d hp hγ hu hM hh0 hh) (Real.sqrt_le_sqrt hh)
      (Real.sqrt_nonneg h) (constC3_nonneg 1 p hγ hu hM hh_max0))

lemma constCV_le_one_hmax (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4)
    {γ u h h_max : ℝ} (M : ℝ) (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hh : h ≤ h_max) :
    constCV d p γ u M h ≤ constCV 1 p γ u M h_max := by
  have hp8 : p = 2 ∨ p = 4 ∨ p = 8 := hp.elim Or.inl (fun h4 ↦ Or.inr (Or.inl h4))
  have hc := constC_le_constC_one d hp8
  have habs := constCAbsV_le_one d hp8 u
  have habs1 : 0 ≤ constCAbsV 1 p u := by rw [constCAbsV_def]; have := constC_nonneg 1 p; positivity
  rcases hp with rfl | rfl
  · simp only [constCV_def, ↓reduceIte]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (sigmaVal_nonneg γ u))
      (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left habs hγ) _)
        (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg h) (by positivity))
  · have h42 : (4 : ℕ) ≠ 2 := by decide
    simp only [constCV_def, h42, ↓reduceIte]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (sigmaVal_nonneg γ u))
      (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left habs hγ) _)
        (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg h) (by positivity))

lemma constCWVRep_le_one_hmax (d : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 4)
    {γ u M h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constCWVRep d p γ u M h ≤ constCWVRep 1 p γ u M h_max := by
  rw [constCWVRep_def, constCWVRep_def]
  have hp8 : p = 2 ∨ p = 4 ∨ p = 8 := hp.elim Or.inl (fun h4 ↦ Or.inr (Or.inl h4))
  exact add_le_add (constCV_le_one_hmax d hp M hγ hu hh)
    (constC4Rep_le_one_hmax d hp8 hγ hu hM hh0 hh)

lemma constC7Rep_le_one_hmax (d : ℕ) {γ u M M₂ h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC7Rep d γ u M M₂ h ≤ constC7Rep 1 γ u M M₂ h_max := by
  rw [constC7Rep_def, constC7Rep_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hc3_4 := constC3_le_one_hmax d (Or.inr (Or.inl rfl)) hγ hu hM hh0 hh
  have hc3_2 := constC3_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have hc4_4 := constC4Rep_le_one_hmax d (Or.inr (Or.inl rfl)) hγ hu hM hh0 hh
  have hc4_2 := constC4Rep_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have habswv := constCAbsWVRep_le_one_hmax d (Or.inr (Or.inl rfl)) hγ hu hM hh0 hh
  have hcx := constCX_le_one d (Or.inr (Or.inl rfl)) u
  have hcwx := constCWX_le_one_hmax d (Or.inr (Or.inl rfl)) hγ hu hM hh0 hh
  have hck4 := constCK_le_constCK_one d (Or.inr (Or.inl rfl))
  have hck2 := constCK_le_constCK_one d (Or.inl rfl)
  have hd_le := natCast_rpow_neg_half_le_one d
  have hd1 : (1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
  have ht1 : constC3 d 4 γ u M h * constCAbsWVRep d 4 γ u M h ≤
      constC3 1 4 γ u M h_max * constCAbsWVRep 1 4 γ u M h_max :=
    mul_le_mul hc3_4 habswv (constCAbsWVRep_nonneg d 4 hγ hu hM hh0)
      (constC3_nonneg 1 4 hγ hu hM hh_max0)
  have ht2 : constC4Rep d 4 γ u M h * constCX d 4 u ≤
      constC4Rep 1 4 γ u M h_max * constCX 1 4 u :=
    mul_le_mul hc4_4 hcx (constCX_nonneg d 4) (constC4Rep_nonneg 1 4 hγ hu hM hh_max0)
  have ht3 : constCWX d 4 γ u M h * constCK d 4 ≤
      constCWX 1 4 γ u M h_max * constCK 1 4 :=
    mul_le_mul hcwx hck4 (constCK_nonneg d 4) (constCWX_nonneg 1 4 hγ hu hM hh_max0)
  have hM2_blk : M₂ * ((1 / 6) * constC3 d 4 γ u M h * constCAbsWVRep d 4 γ u M h +
        (4 / 35) * constC4Rep d 4 γ u M h * constCX d 4 u +
        (1 / 6) * sigmaVal γ u * constCWX d 4 γ u M h * constCK d 4) ≤
      M₂ * ((1 / 6) * constC3 1 4 γ u M h_max * constCAbsWVRep 1 4 γ u M h_max +
        (4 / 35) * constC4Rep 1 4 γ u M h_max * constCX 1 4 u +
        (1 / 6) * sigmaVal γ u * constCWX 1 4 γ u M h_max * constCK 1 4) := by
    apply mul_le_mul_of_nonneg_left _ hM₂
    have a1 : (1 / 6) * constC3 d 4 γ u M h * constCAbsWVRep d 4 γ u M h ≤
        (1 / 6) * constC3 1 4 γ u M h_max * constCAbsWVRep 1 4 γ u M h_max := by linarith
    have a2 : (4 / 35) * constC4Rep d 4 γ u M h * constCX d 4 u ≤
        (4 / 35) * constC4Rep 1 4 γ u M h_max * constCX 1 4 u := by linarith
    have a3 : (1 / 6) * sigmaVal γ u * constCWX d 4 γ u M h * constCK d 4 ≤
        (1 / 6) * sigmaVal γ u * constCWX 1 4 γ u M h_max * constCK 1 4 := by
      calc (1 / 6) * sigmaVal γ u * constCWX d 4 γ u M h * constCK d 4
          = ((1 / 6) * sigmaVal γ u) * (constCWX d 4 γ u M h * constCK d 4) := by ring
        _ ≤ ((1 / 6) * sigmaVal γ u) * (constCWX 1 4 γ u M h_max * constCK 1 4) :=
            mul_le_mul_of_nonneg_left ht3 (mul_nonneg (by norm_num) (sigmaVal_nonneg γ u))
        _ = (1 / 6) * sigmaVal γ u * constCWX 1 4 γ u M h_max * constCK 1 4 := by ring
    exact add_le_add (add_le_add a1 a2) a3
  have ht4 : constC3 d 2 γ u M h * h ≤ constC3 1 2 γ u M h_max * h_max :=
    mul_le_mul hc3_2 hh hh0 (constC3_nonneg 1 2 hγ hu hM hh_max0)
  have hM_in : (8 / 105) * γ * constC4Rep d 2 γ u M h +
        (1 / 6) * γ * sigmaVal γ u * constCK d 2 +
        (1 / 24) * u * M * constC3 d 2 γ u M h * h ≤
      (8 / 105) * γ * constC4Rep 1 2 γ u M h_max +
        (1 / 6) * γ * sigmaVal γ u * constCK 1 2 +
        (1 / 24) * u * M * constC3 1 2 γ u M h_max * h_max := by
    have b1 := mul_le_mul_of_nonneg_left hc4_2 (show 0 ≤ (8 / 105) * γ by positivity)
    have b2 := mul_le_mul_of_nonneg_left hck2
      (mul_nonneg (by positivity) (sigmaVal_nonneg γ u))
    have b3 := mul_le_mul_of_nonneg_left ht4 (show 0 ≤ (1 / 24) * u * M by positivity)
    linarith
  have hM_in_nn : 0 ≤ (8 / 105) * γ * constC4Rep d 2 γ u M h +
      (1 / 6) * γ * sigmaVal γ u * constCK d 2 +
      (1 / 24) * u * M * constC3 d 2 γ u M h * h := by
    have := constC4Rep_nonneg d 2 hγ hu hM hh0
    have := constCK_nonneg d 2
    have := constC3_nonneg d 2 hγ hu hM hh0
    have := sigmaVal_nonneg γ u
    positivity
  have hM_blk : M * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((8 / 105) * γ * constC4Rep d 2 γ u M h +
        (1 / 6) * γ * sigmaVal γ u * constCK d 2 +
        (1 / 24) * u * M * constC3 d 2 γ u M h * h) ≤
      M * ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((8 / 105) * γ * constC4Rep 1 2 γ u M h_max +
        (1 / 6) * γ * sigmaVal γ u * constCK 1 2 +
        (1 / 24) * u * M * constC3 1 2 γ u M h_max * h_max) := by
    rw [Nat.cast_one, hd1]
    exact mul_le_mul (by nlinarith) hM_in hM_in_nn (by positivity)
  exact add_le_add hM2_blk hM_blk

lemma constC8YRep_le_one_hmax (d : ℕ) {γ u M M₂ h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC8YRep d γ u M M₂ h ≤ constC8YRep 1 γ u M M₂ h_max := by
  rw [constC8YRep_def, constC8YRep_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hc7 := constC7Rep_le_one_hmax d hγ hu hM hM₂ hh0 hh
  have hc2 := constC2_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have hc3 := constC3_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have hck := constCK_le_constCK_one d (Or.inl rfl)
  have hd_le := natCast_rpow_neg_half_le_one d
  have hd1 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
  have ht4 : constC3 d 2 γ u M h * h ≤ constC3 1 2 γ u M h_max * h_max :=
    mul_le_mul hc3 hh hh0 (constC3_nonneg 1 2 hγ hu hM hh_max0)
  have hin : γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
        γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h ≤
      γ ^ 2 * constC2 1 2 γ u M h_max + u * M * constC3 1 2 γ u M h_max +
        γ ^ 2 * sigmaVal γ u * constCK 1 2 +
        (1 / 4) * γ * u * M * constC3 1 2 γ u M h_max * h_max := by
    have t1 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg γ)
    have t2 := mul_le_mul_of_nonneg_left hc3 (mul_nonneg hu hM)
    have t3 := mul_le_mul_of_nonneg_left hck (mul_nonneg (sq_nonneg γ) (sigmaVal_nonneg γ u))
    have t4 := mul_le_mul_of_nonneg_left ht4 (show 0 ≤ (1 / 4) * γ * u * M by positivity)
    linarith
  have hin_nn : 0 ≤ γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
      γ ^ 2 * sigmaVal γ u * constCK d 2 +
      (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h := by
    have := constC2_nonneg d 2 hγ hu hM hh0
    have := constC3_nonneg d 2 hγ hu hM hh0
    have := constCK_nonneg d 2
    have := sigmaVal_nonneg γ u
    positivity
  rw [hd1]
  exact add_le_add (mul_le_mul_of_nonneg_left hc7 (by positivity))
    (mul_le_mul (by nlinarith) hin hin_nn (by positivity))

lemma constC8Third_le_one_hmax (d : ℕ) {γ u M M₃ h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hM₃ : 0 ≤ M₃) (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC8Third d γ u M M₃ h ≤ constC8Third 1 γ u M M₃ h_max := by
  rw [constC8Third_def, constC8Third_def, constC8_1_def, constC8_1_def,
    constC8_2_def, constC8_2_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hc8_1 : (1 / 6) * M₃ * constCX d 4 u * constCAbsV d 8 u ^ 2 ≤
      (1 / 6) * M₃ * constCX 1 4 u * constCAbsV 1 8 u ^ 2 := by
    have hcx := constCX_le_one d (Or.inr (Or.inl rfl)) u
    have hv := pow_le_pow_left₀ (constCAbsV_nonneg d 8 (u := u))
      (constCAbsV_le_one d (Or.inr (Or.inr rfl)) u) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcx (by positivity)) hv
      (sq_nonneg _) (mul_nonneg (by positivity) (constCX_nonneg 1 4))
  have hcwx := constCWX_le_one_hmax d (Or.inr (Or.inl rfl)) hγ hu hM hh0 hh
  have habswv := constCAbsWVRep_le_one_hmax d (Or.inr (Or.inr rfl)) hγ hu hM hh0 hh
  have hck8 := constCK_le_constCK_one d (Or.inr (Or.inr rfl))
  have hsum : constCAbsWVRep d 8 γ u M h + sigmaVal γ u * constCK d 8 * √h ≤
      constCAbsWVRep 1 8 γ u M h_max + sigmaVal γ u * constCK 1 8 * √h_max :=
    add_le_add habswv (mul_le_mul
      (mul_le_mul_of_nonneg_left hck8 (sigmaVal_nonneg γ u))
      (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg h)
      (mul_nonneg (sigmaVal_nonneg γ u) (constCK_nonneg 1 8)))
  have hsum_nn : 0 ≤ constCAbsWVRep d 8 γ u M h + sigmaVal γ u * constCK d 8 * √h :=
    add_nonneg (constCAbsWVRep_nonneg d 8 hγ hu hM hh0)
      (mul_nonneg (mul_nonneg (sigmaVal_nonneg γ u) (constCK_nonneg d 8)) (Real.sqrt_nonneg h))
  have hc8_2 : (1 / 6) * M₃ * constCWX d 4 γ u M h *
        (constCAbsWVRep d 8 γ u M h + sigmaVal γ u * constCK d 8 * √h) ^ 2 ≤
      (1 / 6) * M₃ * constCWX 1 4 γ u M h_max *
        (constCAbsWVRep 1 8 γ u M h_max + sigmaVal γ u * constCK 1 8 * √h_max) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcwx (by positivity))
      (pow_le_pow_left₀ hsum_nn hsum 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (constCWX_nonneg 1 4 hγ hu hM hh_max0))
  exact add_le_add hc8_1 hc8_2

lemma constC9Rep_le_one_hmax (d : ℕ) {γ u M M₂ h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC9Rep d γ u M M₂ h ≤ constC9Rep 1 γ u M M₂ h_max := by
  rw [constC9Rep_def, constC9Rep_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hcwv := constCWVRep_le_one_hmax d (Or.inr rfl) hγ hu hM hh0 hh
  have hcv := constCV_le_one_hmax d (Or.inr rfl) M hγ hu hh
  have hck := constCK_le_constCK_one d (Or.inr (Or.inl rfl))
  have hc5_2 := constC5_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have hc5_4 := constC5_le_one_hmax d (Or.inr (Or.inl rfl)) hγ hu hM hh0 hh
  have habsv := constCAbsV_le_one d (Or.inr (Or.inl rfl)) u
  have hd_le := natCast_rpow_neg_half_le_one d
  have hd1 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
  have hσ := sigmaVal_nonneg γ u
  have h1 : constCWVRep d 4 γ u M h ^ 2 ≤ constCWVRep 1 4 γ u M h_max ^ 2 :=
    pow_le_pow_left₀ (constCWVRep_nonneg d 4 hγ hu hM hh0) hcwv 2
  have h2 : constCWVRep d 4 γ u M h * (sigmaVal γ u * constCK d 4) ≤
      constCWVRep 1 4 γ u M h_max * (sigmaVal γ u * constCK 1 4) :=
    mul_le_mul hcwv (mul_le_mul_of_nonneg_left hck hσ)
      (mul_nonneg hσ (constCK_nonneg d 4)) (constCWVRep_nonneg 1 4 hγ hu hM hh_max0)
  have h3 : (sigmaVal γ u * constCK d 4) ^ 2 ≤ (sigmaVal γ u * constCK 1 4) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hσ (constCK_nonneg d 4)) (mul_le_mul_of_nonneg_left hck hσ) 2
  have h4 : constCV d 4 γ u M h ^ 2 ≤ constCV 1 4 γ u M h_max ^ 2 :=
    pow_le_pow_left₀ (constCV_nonneg d 4 hγ hu hM hh0) hcv 2
  have hblk1 : M₂ * ((2 / 9) * constCWVRep d 4 γ u M h ^ 2 +
        (2 / 3) * constCWVRep d 4 γ u M h * (sigmaVal γ u * constCK d 4) +
        (1 / 2) * (sigmaVal γ u * constCK d 4) ^ 2 +
        (2 / 9) * constCV d 4 γ u M h ^ 2) ≤
      M₂ * ((2 / 9) * constCWVRep 1 4 γ u M h_max ^ 2 +
        (2 / 3) * constCWVRep 1 4 γ u M h_max * (sigmaVal γ u * constCK 1 4) +
        (1 / 2) * (sigmaVal γ u * constCK 1 4) ^ 2 +
        (2 / 9) * constCV 1 4 γ u M h_max ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hM₂
  have hblk2 : (1 / 3) * M * constC5 d 2 γ u M h * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h ≤
      (1 / 3) * M * constC5 1 2 γ u M h_max * ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * √h_max := by
    rw [hd1]
    have hd_nn : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hc5_2 (by positivity))
        (by linarith) hd_nn (mul_nonneg (by positivity) (constC5_nonneg 1 2 hγ hu hM hh_max0)))
      (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg h)
      (by have := constC5_nonneg 1 2 hγ hu hM hh_max0; positivity)
  have hblk3 : (1 / 3) * M₂ * constC5 d 4 γ u M h * constCAbsV d 4 u * h ^ ((3 : ℝ) / 2) ≤
      (1 / 3) * M₂ * constC5 1 4 γ u M h_max * constCAbsV 1 4 u * h_max ^ ((3 : ℝ) / 2) :=
    mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hc5_4 (by positivity)) habsv
        (constCAbsV_nonneg d 4 (u := u))
        (mul_nonneg (by positivity) (constC5_nonneg 1 4 hγ hu hM hh_max0)))
      (Real.rpow_le_rpow hh0 hh (by norm_num)) (Real.rpow_nonneg hh0 _)
      (mul_nonneg (mul_nonneg (by positivity) (constC5_nonneg 1 4 hγ hu hM hh_max0))
        (constCAbsV_nonneg 1 4 (u := u)))
  exact add_le_add (add_le_add hblk1 hblk2) hblk3

lemma constC10Rep_le_one_hmax (d : ℕ) {γ u M M₂ M₃ h h_max : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC10Rep d γ u M M₂ M₃ h ≤ constC10Rep 1 γ u M M₂ M₃ h_max := by
  rw [constC10Rep_def, constC10Rep_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hc8 := constC8Third_le_one_hmax d hγ hu hM hM₃ hh0 hh
  have hc9 := constC9Rep_le_one_hmax d hγ hu hM hM₂ hh0 hh
  have hc3 := constC3_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have hc5 := constC5_le_one_hmax d (Or.inl rfl) hγ hu hM hh0 hh
  have hd_half := natCast_rpow_neg_half_le_one d
  have hd_inv := natCast_inv_le_one d
  have hd_half_nn : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hd_inv_nn : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  have hd1_half : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
  have hd1_inv : (((1 : ℕ) : ℝ))⁻¹ = 1 := by norm_num
  rw [hd1_half, hd1_inv]
  have hc9_d : constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      constC9Rep 1 γ u M M₂ h_max * 1 :=
    mul_le_mul hc9 hd_half hd_half_nn (constC9Rep_nonneg 1 hγ hu hM hM₂ hh_max0)
  have ht1 : (1 / 2) * u * constC8Third d γ u M M₃ h ≤
      (1 / 2) * u * constC8Third 1 γ u M M₃ h_max :=
    mul_le_mul_of_nonneg_left hc8 (by positivity)
  have ht2 : (2 / 3) * u * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (2 / 3) * u * constC9Rep 1 γ u M M₂ h_max * 1 := by
    calc (2 / 3) * u * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ))
        = ((2 / 3) * u) * (constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ ((2 / 3) * u) * (constC9Rep 1 γ u M M₂ h_max * 1) :=
          mul_le_mul_of_nonneg_left hc9_d (by positivity)
      _ = (2 / 3) * u * constC9Rep 1 γ u M M₂ h_max * 1 := by ring
  have ht3 : (1 / 24) * γ ^ 2 * u * M * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h ≤
      (1 / 24) * γ ^ 2 * u * M * constC3 1 2 γ u M h_max * 1 * √h_max :=
    mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hc3 (by positivity)) hd_inv hd_inv_nn
        (mul_nonneg (by positivity) (constC3_nonneg 1 2 hγ hu hM hh_max0)))
      (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg h)
      (by have := constC3_nonneg 1 2 hγ hu hM hh_max0; positivity)
  have ht4_in : (1 / 20) * constC8Third d γ u M M₃ h +
        (1 / 12) * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (1 / 20) * constC8Third 1 γ u M M₃ h_max +
        (1 / 12) * constC9Rep 1 γ u M M₂ h_max * 1 := by
    linarith [mul_le_mul_of_nonneg_left hc8 (by norm_num : (0 : ℝ) ≤ 1 / 20),
      mul_le_mul_of_nonneg_left hc9_d (by norm_num : (0 : ℝ) ≤ 1 / 12)]
  have ht4_nn : 0 ≤ (1 / 20) * constC8Third d γ u M M₃ h +
      (1 / 12) * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have := constC8Third_nonneg d hγ hu hM hM₃ hh0
    have := constC9Rep_nonneg d hγ hu hM hM₂ hh0
    positivity
  have ht4 : u * γ * ((1 / 20) * constC8Third d γ u M M₃ h +
        (1 / 12) * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h ≤
      u * γ * ((1 / 20) * constC8Third 1 γ u M M₃ h_max +
        (1 / 12) * constC9Rep 1 γ u M M₂ h_max * 1) * h_max :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht4_in (by positivity)) hh hh0
      (mul_nonneg (by positivity) (ht4_nn.trans ht4_in))
  have ht5 : (1 / 60) * γ ^ 3 * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2) ≤
      (1 / 60) * γ ^ 3 * constC5 1 2 γ u M h_max * 1 * h_max ^ ((3 : ℝ) / 2) :=
    mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hc5 (by positivity)) hd_inv hd_inv_nn
        (mul_nonneg (by positivity) (constC5_nonneg 1 2 hγ hu hM hh_max0)))
      (Real.rpow_le_rpow hh0 hh (by norm_num)) (Real.rpow_nonneg hh0 _)
      (by have := constC5_nonneg 1 2 hγ hu hM hh_max0; positivity)
  linarith

lemma constC11FullRep_le_one_hmax (d : ℕ) {γ u m M M₂ M₃ lam h h_max : ℝ}
    (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hlam : 2 * lam < γ) (hα : 0 < alphaValRep γ u m M lam)
    (hh0 : 0 ≤ h) (hh : h ≤ h_max) :
    constC11FullRep d γ u m M M₂ M₃ lam h ≤ constC11FullRep 1 γ u m M M₂ M₃ lam h_max := by
  rw [constC11FullRep_def, constC11FullRep_def]
  have hh_max0 : 0 ≤ h_max := hh0.trans hh
  have hc10 := pow_le_pow_left₀ (constC10Rep_nonneg d hγ hu hM hM₂ hM₃ hh0)
    (constC10Rep_le_one_hmax d hγ hu hM hM₂ hM₃ hh0 hh) 2
  have hc8 := pow_le_pow_left₀ (constC8YRep_nonneg d hγ hu hM hM₂ hh0)
    (constC8YRep_le_one_hmax d hγ hu hM hM₂ hh0 hh) 2
  have hc1 := pow_le_pow_left₀ (constC1Rep_nonneg hγ hu hM hlam hh0)
    (constC1Rep_mono_h hγ hu hM hlam hh0 hh) 2
  have hd_inv := natCast_inv_le_one d
  have hd_inv_nn : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  have hd1_inv : (((1 : ℕ) : ℝ))⁻¹ = 1 := by norm_num
  rw [hd1_inv]
  have ht1 : (2 / alphaValRep γ u m M lam) * constC10Rep d γ u M M₂ M₃ h ^ 2 ≤
      (2 / alphaValRep γ u m M lam) * constC10Rep 1 γ u M M₂ M₃ h_max ^ 2 :=
    mul_le_mul_of_nonneg_left hc10 (by positivity)
  have ht2 : constC8YRep d γ u M M₂ h ^ 2 * (d : ℝ)⁻¹ ≤
      constC8YRep 1 γ u M M₂ h_max ^ 2 * 1 :=
    mul_le_mul hc8 hd_inv hd_inv_nn (sq_nonneg _)
  have hexp : Real.exp (2 * alphaValRep γ u m M lam * h) ≤
      Real.exp (2 * alphaValRep γ u m M lam * h_max) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (by positivity))
  have ht3a : (2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h) ≤
      (2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h_max) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have ht3b : constC1Rep γ u M lam h ^ 2 * constC8YRep d γ u M M₂ h ^ 2 ≤
      constC1Rep γ u M lam h_max ^ 2 * constC8YRep 1 γ u M M₂ h_max ^ 2 :=
    mul_le_mul hc1 hc8 (sq_nonneg _) (sq_nonneg _)
  have ht3c : h * (d : ℝ)⁻¹ ≤ h_max * 1 :=
    mul_le_mul hh hd_inv hd_inv_nn hh_max0
  have ht3 : (2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h) *
        constC1Rep γ u M lam h ^ 2 * constC8YRep d γ u M M₂ h ^ 2 * h * (d : ℝ)⁻¹ ≤
      (2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h_max) *
        constC1Rep γ u M lam h_max ^ 2 * constC8YRep 1 γ u M M₂ h_max ^ 2 * h_max * 1 := by
    calc (2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h) *
            constC1Rep γ u M lam h ^ 2 * constC8YRep d γ u M M₂ h ^ 2 * h * (d : ℝ)⁻¹
        = (((2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h)) *
            (constC1Rep γ u M lam h ^ 2 * constC8YRep d γ u M M₂ h ^ 2)) * (h * (d : ℝ)⁻¹) := by
          ring
      _ ≤ (((2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h_max)) *
            (constC1Rep γ u M lam h_max ^ 2 * constC8YRep 1 γ u M M₂ h_max ^ 2)) *
            (h_max * 1) :=
          mul_le_mul (mul_le_mul ht3a ht3b (by positivity) (by positivity))
            ht3c (mul_nonneg hh0 hd_inv_nn) (by positivity)
      _ = (2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h_max) *
            constC1Rep γ u M lam h_max ^ 2 * constC8YRep 1 γ u M M₂ h_max ^ 2 * h_max * 1 := by
          ring
  linarith

lemma constC6Rep_one_pos {γ u M h_max : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M)
    (hh_max : 0 < h_max) :
    0 < constC6Rep 1 γ u M h_max := by
  rw [constC6Rep_def]
  have hc2 := constC2_nonneg 1 2 hγ.le hu.le hM hh_max.le
  have hc3 := constC3_nonneg 1 2 hγ.le hu.le hM hh_max.le
  have hσ : 0 < sigmaVal γ u := by rw [sigmaVal_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hck : 0 < constCK 1 2 := by rw [constCK_def, constC_two]; positivity
  have hin : 0 < γ ^ 2 * constC2 1 2 γ u M h_max + u * M * constC3 1 2 γ u M h_max +
      γ ^ 2 * sigmaVal γ u * constCK 1 2 +
      (1 / 4) * γ * u * M * constC3 1 2 γ u M h_max * h_max := by
    have hmid : 0 < γ ^ 2 * sigmaVal γ u * constCK 1 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg γ) hc2, mul_nonneg (mul_nonneg hu.le hM) hc3,
      mul_nonneg (show 0 ≤ (1 / 4) * γ * u * M by positivity) (mul_nonneg hc3 hh_max.le)]
  have hterm : 0 < (1 / 6) * γ * (γ ^ 2 * constC2 1 2 γ u M h_max +
      u * M * constC3 1 2 γ u M h_max + γ ^ 2 * sigmaVal γ u * constCK 1 2 +
      (1 / 4) * γ * u * M * constC3 1 2 γ u M h_max * h_max) * h_max := by positivity
  have hlead : 0 ≤ u * M * constC3 1 2 γ u M h_max := by positivity
  linarith

lemma constC8YRep_one_pos {γ u M M₂ h_max : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hh_max : 0 < h_max) :
    0 < constC8YRep 1 γ u M M₂ h_max := by
  rw [constC8YRep_def]
  have hc7 := constC7Rep_nonneg 1 hγ.le hu.le hM hM₂ hh_max.le
  have hc2 := constC2_nonneg 1 2 hγ.le hu.le hM hh_max.le
  have hc3 := constC3_nonneg 1 2 hγ.le hu.le hM hh_max.le
  have hσ : 0 < sigmaVal γ u := by rw [sigmaVal_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hck : 0 < constCK 1 2 := by rw [constCK_def, constC_two]; positivity
  have hd1 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
  rw [hd1]
  have hterm : 0 < (1 / 6) * γ * (γ ^ 2 * sigmaVal γ u * constCK 1 2) := by positivity
  nlinarith [mul_nonneg (show 0 ≤ 2 * u by positivity) hc7,
    mul_nonneg (sq_nonneg γ) hc2,
    mul_nonneg (mul_nonneg hu.le hM) hc3,
    mul_nonneg (show 0 ≤ (1 / 4) * γ * u * M by positivity) (mul_nonneg hc3 hh_max.le)]

lemma constC11FullRep_one_pos {γ u m M M₂ M₃ lam h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂)
    (hα : 0 < alphaValRep γ u m M lam) (hh_max : 0 < h_max) :
    0 < constC11FullRep 1 γ u m M M₂ M₃ lam h_max := by
  rw [constC11FullRep_def]
  have hc8_pos := constC8YRep_one_pos hγ hu hM hM₂ hh_max
  have hd1 : (((1 : ℕ) : ℝ))⁻¹ = 1 := by norm_num
  rw [hd1, mul_one, mul_one]
  have h1 : 0 ≤ (2 / alphaValRep γ u m M lam) * constC10Rep 1 γ u M M₂ M₃ h_max ^ 2 := by
    positivity
  have h2 : 0 < constC8YRep 1 γ u M M₂ h_max ^ 2 := sq_pos_of_pos hc8_pos
  have h3 : 0 ≤ (2 / alphaValRep γ u m M lam) *
      Real.exp (2 * alphaValRep γ u m M lam * h_max) *
      constC1Rep γ u M lam h_max ^ 2 * constC8YRep 1 γ u M M₂ h_max ^ 2 * h_max := by
    positivity
  linarith

/-- Explicit `(d, h)`-independent constant `c_1(h_max)` for the main first-order convergence
estimate (`thm:the_estimates`, `eq:low_estimate`). -/
noncomputable def mainConstC1 (γ u m M lam h_max : ℝ) : ℝ :=
  (√2 / (γ - 2 * lam)) * (1 / alphaValRep γ u m M lam + h_max) * constC6Rep 1 γ u M h_max

/-- Explicit `(d, h)`-independent constant `c_2(h_max)` for the main second-order convergence
estimate (`thm:the_estimates`, `eq:med_estimate`). -/
noncomputable def mainConstC2 (γ u m M M₂ lam h_max : ℝ) : ℝ :=
  (√2 / (γ - 2 * lam)) * (1 / alphaValRep γ u m M lam + h_max) * constC8YRep 1 γ u M M₂ h_max

/-- Explicit `(d, h)`-independent constant `c_3(h_max)` for the main third-order convergence
estimate (`thm:the_estimates`, `eq:high_estimate`). -/
noncomputable def mainConstC3 (γ u m M M₂ M₃ lam h_max : ℝ) : ℝ :=
  (√2 / (γ - 2 * lam)) *
    √((1 / alphaValRep γ u m M lam + h_max) * constC11FullRep 1 γ u m M M₂ M₃ lam h_max)

lemma mainConstC1_def (γ u m M lam h_max : ℝ) :
    mainConstC1 γ u m M lam h_max =
      (√2 / (γ - 2 * lam)) * (1 / alphaValRep γ u m M lam + h_max) *
        constC6Rep 1 γ u M h_max := rfl

lemma mainConstC2_def (γ u m M M₂ lam h_max : ℝ) :
    mainConstC2 γ u m M M₂ lam h_max =
      (√2 / (γ - 2 * lam)) * (1 / alphaValRep γ u m M lam + h_max) *
        constC8YRep 1 γ u M M₂ h_max := rfl

lemma mainConstC3_def (γ u m M M₂ M₃ lam h_max : ℝ) :
    mainConstC3 γ u m M M₂ M₃ lam h_max =
      (√2 / (γ - 2 * lam)) *
        √((1 / alphaValRep γ u m M lam + h_max) *
          constC11FullRep 1 γ u m M M₂ M₃ lam h_max) := rfl

lemma mainConstC1_pos {γ u m M lam h_max : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M)
    (hlam : 2 * lam < γ) (hα : 0 < alphaValRep γ u m M lam) (hh_max : 0 < h_max) :
    0 < mainConstC1 γ u m M lam h_max := by
  unfold mainConstC1
  have h2lam : 0 < γ - 2 * lam := by linarith
  have hc6 := constC6Rep_one_pos hγ hu hM hh_max
  positivity

lemma mainConstC2_pos {γ u m M M₂ lam h_max : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hlam : 2 * lam < γ) (hα : 0 < alphaValRep γ u m M lam)
    (hh_max : 0 < h_max) :
    0 < mainConstC2 γ u m M M₂ lam h_max := by
  unfold mainConstC2
  have h2lam : 0 < γ - 2 * lam := by linarith
  have hc8 := constC8YRep_one_pos hγ hu hM hM₂ hh_max
  positivity

lemma mainConstC3_pos {γ u m M M₂ M₃ lam h_max : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hlam : 2 * lam < γ) (hα : 0 < alphaValRep γ u m M lam)
    (hh_max : 0 < h_max) :
    0 < mainConstC3 γ u m M M₂ M₃ lam h_max := by
  unfold mainConstC3
  have h2lam : 0 < γ - 2 * lam := by linarith
  have hc11 := constC11FullRep_one_pos (M₃ := M₃) hγ hu hM hM₂ hα hh_max
  positivity

end UniformConstantBounds

section MainConvergenceTheorems

/-- **Position Recovery `L_2` Bound (`L747–752`)**:
For `2 * lam < γ`, `(γ - 2 * lam)^2 ‖\widetilde{x}_n - x_{t_n}‖_{L_2}^2 ≤ 2 ‖y_n‖_{L_2}^2`, i.e.,
`‖\widetilde{x}_n - x_{t_n}‖_{L_2} ≤ (√2 / (γ - 2 * lam)) * ‖y_n‖_{L_2}`. -/
theorem lpNorm_shiftedX_sub_uldX_le_yErr {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf1 : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {lam : ℝ} (hlam : 2 * lam < γ)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    lpNorm P 2 (fun ω ↦
        shiftedX hf1 γ u t (fun τ ↦ W τ ω) (zTilde₀ ω) n -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) ≤
      (√2 / (γ - 2 * lam)) *
        lpNorm P 2 (fun ω ↦
          yErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) := by
  have hP := hW.isProbabilityMeasure
  let c := √2 / (γ - 2 * lam)
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr zero_lt_two) (by linarith)
  let X_diff : Ω → Euc d := fun ω ↦
    shiftedX hf1 γ u t (fun τ ↦ W τ ω) (zTilde₀ ω) n -
      uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)
  let Y : Ω → Euc2 d := fun ω ↦ yErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n
  have hY_mem : MemLp Y (ENNReal.ofReal 2) P :=
    memLp_yErr hW hf1 γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem n
  have hYi : Integrable (fun ω ↦ ‖(c • Y) ω‖ ^ (2 : ℝ)) P := by
    simpa [ENNReal.toReal_ofReal zero_le_two] using
      (hY_mem.const_smul c).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hXm : AEStronglyMeasurable X_diff P := by
    have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      ((stronglyMeasurable_shiftedApprox hW hf1 γ u ht hzTilde₀ n).mono (ℱ.le _)))
    have h2 : StronglyMeasurable (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
        (stronglyMeasurable_uldFlow_nonneg hW hf1 γ u hz₀ (ht.nonneg n))
    exact (h1.sub h2).aestronglyMeasurable
  have hpt : ∀ ω, ‖X_diff ω‖ ≤ ‖(c • Y) ω‖ := fun ω ↦ by
    change ‖X_diff ω‖ ≤ ‖c • Y ω‖
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    let q := shiftedApprox hf1 γ u t (fun τ ↦ W τ ω) (zTilde₀ ω) n -
      uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)
    have hfst := norm_fst_le_coordTransform hlam q
    have hdenom : etaVal γ lam - lam = γ - 2 * lam := by rw [etaVal_def]; ring
    rw [hdenom] at hfst
    simpa [X_diff, Y, q, shiftedX_def, uldX_def, yErr_def] using hfst
  have hle := lpNorm_le_of_norm_le_ae (by norm_num : (0 : ℝ) < 2) (ae_of_all P hpt) hYi hXm
  change lpNorm P 2 X_diff ≤ lpNorm P 2 (fun ω ↦ c • Y ω) at hle
  rwa [lpNorm_smul P (by norm_num : (0 : ℝ) < 2) c Y, abs_of_nonneg hc_pos.le] at hle

private lemma sqrt_prefactor_eq {γ lam : ℝ} :
    (√2 / (γ - 2 * lam)) * √(lam ^ 2 + (γ - lam) ^ 2) =
      √(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam) := by
  rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

private lemma lpNorm_shiftedX_sub_uldX_of_yErr_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u lam h : ℝ}
    (hu : 0 < u) (hlam : 2 * lam < γ) (hh : 0 < h)
    {f : Euc d → ℝ} (hf1 : HasC1ULDBounds m M f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ)
    {E T T_max : ℝ}
    (hy : lpNorm P 2 (fun ω ↦
        yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) ≤
      √(lam ^ 2 + (γ - lam) ^ 2) * E * lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) + T)
    (hT : (√2 / (γ - 2 * lam)) * T ≤ T_max) :
    lpNorm P 2 (fun ω ↦
        shiftedX hf1 γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (constGrid h n)) ≤
      (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) * E *
        lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) + T_max := by
  have hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  have hrec := lpNorm_shiftedX_sub_uldX_le_yErr hW hf1 γ u (isTimeGrid_constGrid hh) hlam
    hz₀ hzTilde₀ hz₀_mem hzTilde₀_mem n
  have h2lam : 0 < √2 / (γ - 2 * lam) := div_pos (Real.sqrt_pos.mpr zero_lt_two) (by linarith)
  calc lpNorm P 2 _
      ≤ (√2 / (γ - 2 * lam)) *
          (√(lam ^ 2 + (γ - lam) ^ 2) * E *
            lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) + T) :=
        hrec.trans (mul_le_mul_of_nonneg_left hy h2lam.le)
    _ = ((√2 / (γ - 2 * lam)) * √(lam ^ 2 + (γ - lam) ^ 2)) * E *
          lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
        (√2 / (γ - 2 * lam)) * T := by ring
    _ ≤ (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) * E *
          lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) + T_max := by
        rw [sqrt_prefactor_eq]; linarith

/-- **Main first-order convergence estimate (`thm:the_estimates`, explicit constant form,
`eq:low_estimate`, `L727`)**:
Under `HasULDBounds m M f`, stationary initialization `z₀ ~ uldGibbs u f` (or any `L_2`
initialization with `\widetilde{v}_0 = v_0`), `0 < h ≤ h_max`, and `0 < alphaValRep γ u m M lam`,
`‖\widetilde{x}_n - x_{t_n}‖_{L_2}` satisfies `eq:low_estimate` with explicit `(d, h)`-independent
constant `mainConstC1 γ u m M lam h_max`. -/
theorem lpNorm_shiftedX_sub_uldX_low_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u lam h h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hh_le : h ≤ h_max) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    lpNorm P 2 (fun ω ↦
        shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (constGrid h n)) ≤
      (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
        Real.exp (-(n : ℝ) * alphaValRep γ u m M lam * h) *
        lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
      mainConstC1 γ u m M lam h_max * √(d : ℝ) * h ^ ((3 : ℝ) / 2) := by
  let hf1 := hf.toHasC1ULDBounds
  let α := alphaValRep γ u m M lam
  have hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  have hy := lpNorm_yErr_constGrid_low_order_le hW hf hγ.le hu.le hlam0 hlam hh hα
    hz₀ hzTilde₀ hz₀_mem hzTilde₀_mem hvel n
  have h2lam : 0 < √2 / (γ - 2 * lam) := div_pos (Real.sqrt_pos.mpr zero_lt_two) (by linarith)
  have hc6 := constC6Rep_le_one_hmax d hγ.le hu.le hf.hM hh.le hh_le
  have hfac : (1 / α + h) * constC6Rep d γ u M h ≤
      (1 / α + h_max) * constC6Rep 1 γ u M h_max :=
    mul_le_mul (by linarith) hc6 (constC6Rep_nonneg d hγ.le hu.le hf.hM hh.le)
      (by linarith [div_pos one_pos hα, hh.le.trans hh_le])
  refine lpNorm_shiftedX_sub_uldX_of_yErr_le hW hu hlam hh hf1 hz₀ hzTilde₀ hz₀_law
    hzTilde₀_mem n hy ?_
  calc (√2 / (γ - 2 * lam)) * ((1 / α + h) * constC6Rep d γ u M h *
          √(d : ℝ) * h ^ ((3 : ℝ) / 2))
      = ((√2 / (γ - 2 * lam)) * ((1 / α + h) * constC6Rep d γ u M h)) *
          (√(d : ℝ) * h ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ ((√2 / (γ - 2 * lam)) * ((1 / α + h_max) * constC6Rep 1 γ u M h_max)) *
          (√(d : ℝ) * h ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac h2lam.le)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hh.le _))
    _ = mainConstC1 γ u m M lam h_max * √(d : ℝ) * h ^ ((3 : ℝ) / 2) := by
        dsimp [mainConstC1, α]; ring

/-- **Main second-order convergence estimate (`thm:the_estimates`, explicit constant form,
`eq:med_estimate`, `L735`)**:
Under `HasULDBounds m M f`, `HasLipschitzHessian M₂ f`, stationary `z₀ ~ uldGibbs u f`,
`\widetilde{v}_0 = v_0`, and `0 < h ≤ h_max`, `‖\widetilde{x}_n - x_{t_n}‖_{L_2}` satisfies
`eq:med_estimate` with explicit `(d, h)`-independent constant `mainConstC2 γ u m M M₂ lam h_max`. -/
theorem lpNorm_shiftedX_sub_uldX_med_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ γ u lam h h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hh_le : h ≤ h_max) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    lpNorm P 2 (fun ω ↦
        shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (constGrid h n)) ≤
      (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
        Real.exp (-(n : ℝ) * alphaValRep γ u m M lam * h) *
        lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
      mainConstC2 γ u m M M₂ lam h_max * (d : ℝ) * h ^ ((5 : ℝ) / 2) := by
  let hf1 := hf.toHasC1ULDBounds
  let α := alphaValRep γ u m M lam
  have hy := lpNorm_yErr_constGrid_med_order_le hW hγ hu hlam0 hlam hh hα hf hf2
    hz₀ hzTilde₀ hz₀_law hzTilde₀_mem hvel n
  have h2lam : 0 < √2 / (γ - 2 * lam) := div_pos (Real.sqrt_pos.mpr zero_lt_two) (by linarith)
  have hc8 := constC8YRep_le_one_hmax d hγ.le hu.le hf.hM hf2.hM₂ hh.le hh_le
  have hfac : (1 / α + h) * constC8YRep d γ u M M₂ h ≤
      (1 / α + h_max) * constC8YRep 1 γ u M M₂ h_max :=
    mul_le_mul (by linarith) hc8 (constC8YRep_nonneg d hγ.le hu.le hf.hM hf2.hM₂ hh.le)
      (by linarith [div_pos one_pos hα, hh.le.trans hh_le])
  refine lpNorm_shiftedX_sub_uldX_of_yErr_le hW hu hlam hh hf1 hz₀ hzTilde₀ hz₀_law
    hzTilde₀_mem n hy ?_
  calc (√2 / (γ - 2 * lam)) * ((1 / α + h) * constC8YRep d γ u M M₂ h *
          (d : ℝ) * h ^ ((5 : ℝ) / 2))
      = ((√2 / (γ - 2 * lam)) * ((1 / α + h) * constC8YRep d γ u M M₂ h)) *
          ((d : ℝ) * h ^ ((5 : ℝ) / 2)) := by ring
    _ ≤ ((√2 / (γ - 2 * lam)) * ((1 / α + h_max) * constC8YRep 1 γ u M M₂ h_max)) *
          ((d : ℝ) * h ^ ((5 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac h2lam.le)
          (mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg hh.le _))
    _ = mainConstC2 γ u m M M₂ lam h_max * (d : ℝ) * h ^ ((5 : ℝ) / 2) := by
        dsimp [mainConstC2, α]; ring

/-- **Main third-order convergence estimate (`thm:the_estimates`, explicit constant form,
`eq:high_estimate`, `L739`)**:
Under `HasULDBounds m M f`, `HasLipschitzHessian M₂ f`, `HasLipschitzThirdDeriv M₃ f`,
stationary `z₀ ~ uldGibbs u f`, `\widetilde{v}_0 = v_0`, and `0 < h ≤ h_max`,
`‖\widetilde{x}_n - x_{t_n}‖_{L_2}` satisfies `eq:high_estimate` with explicit `(d, h)`-independent
constant `mainConstC3 γ u m M M₂ M₃ lam h_max`. -/
theorem lpNorm_shiftedX_sub_uldX_high_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ M₃ γ u lam h h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hh_le : h ≤ h_max) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    (hf3 : HasLipschitzThirdDeriv M₃ f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    lpNorm P 2 (fun ω ↦
        shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (constGrid h n)) ≤
      (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
        Real.exp (-(1 / 2) * (n : ℝ) * alphaValRep γ u m M lam * h) *
        lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
      mainConstC3 γ u m M M₂ M₃ lam h_max * (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3 := by
  let hf1 := hf.toHasC1ULDBounds
  let α := alphaValRep γ u m M lam
  have hy := lpNorm_yErr_constGrid_high_order_le hW hγ hu hlam0 hlam hh hα hf hf2 hf3
    hz₀ hzTilde₀ hz₀_law hzTilde₀_mem hvel n
  have h2lam : 0 < √2 / (γ - 2 * lam) := div_pos (Real.sqrt_pos.mpr zero_lt_two) (by linarith)
  have hc11 := constC11FullRep_le_one_hmax d hγ.le hu.le hf.hM hf2.hM₂ hf3.hM₃ hlam hα hh.le hh_le
  have hfac : √((1 / α + h) * constC11FullRep d γ u m M M₂ M₃ lam h) ≤
      √((1 / α + h_max) * constC11FullRep 1 γ u m M M₂ M₃ lam h_max) :=
    Real.sqrt_le_sqrt (mul_le_mul (by linarith) hc11 (constC11FullRep_nonneg d hα hh.le)
      (by linarith [div_pos one_pos hα, hh.le.trans hh_le]))
  refine lpNorm_shiftedX_sub_uldX_of_yErr_le hW hu hlam hh hf1 hz₀ hzTilde₀ hz₀_law
    hzTilde₀_mem n hy ?_
  calc (√2 / (γ - 2 * lam)) *
          (√((1 / α + h) * constC11FullRep d γ u m M M₂ M₃ lam h) *
            (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3)
      = ((√2 / (γ - 2 * lam)) * √((1 / α + h) * constC11FullRep d γ u m M M₂ M₃ lam h)) *
          ((d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3) := by ring
    _ ≤ ((√2 / (γ - 2 * lam)) *
          √((1 / α + h_max) * constC11FullRep 1 γ u m M M₂ M₃ lam h_max)) *
          ((d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac h2lam.le)
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (pow_nonneg hh.le 3))
    _ = mainConstC3 γ u m M M₂ M₃ lam h_max * (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3 := by
        dsimp [mainConstC3, α]; ring

/-- **Main first-order convergence estimate (`thm:the_estimates`, `eq:low_estimate`, `L724–732`)**:
Existence of `c_1 > 0` independent of `h` and `d` such that for all `d : ℕ`, `0 < h ≤ h_max`,
and `n ≥ 0`, `eq:low_estimate` holds with repaired contraction rate `alphaValRep`. -/
theorem exists_main_low_estimate {m M γ u lam h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh_max : 0 < h_max) (hα : 0 < alphaValRep γ u m M lam) :
    ∃ c₁ > 0, ∀ (d : ℕ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω},
      IsFilteredBrownianVec ℱ W P → ∀ {f : Euc d → ℝ} (hf : HasULDBounds m M f)
      {z₀ zTilde₀ : Ω → Euc2 d}, StronglyMeasurable[ℱ 0] z₀ →
      StronglyMeasurable[ℱ 0] zTilde₀ →
      HasLaw z₀ (uldGibbs u f) P →
      MemLp zTilde₀ (ENNReal.ofReal 2) P →
      (∀ ω, zTilde₀ ω 1 = z₀ ω 1) → ∀ {h : ℝ}, 0 < h → h ≤ h_max → ∀ (n : ℕ),
      lpNorm P 2 (fun ω ↦
          shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (constGrid h n)) ≤
        (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
          Real.exp (-(n : ℝ) * alphaValRep γ u m M lam * h) *
          lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
        c₁ * √(d : ℝ) * h ^ ((3 : ℝ) / 2) := by
  refine ⟨mainConstC1 γ u m M lam h_max, mainConstC1_pos hγ hu hM hlam hα hh_max, ?_⟩
  intro d Ω mΩ ℱ W P hW f hf z₀ zTilde₀ hz₀ hzTilde₀ hz₀_law hzTilde₀_mem hvel h hh hh_le n
  exact lpNorm_shiftedX_sub_uldX_low_le hW hγ hu hlam0 hlam hh hh_le hα hf hz₀ hzTilde₀
    hz₀_law hzTilde₀_mem hvel n

/-- **Main second-order convergence estimate (`thm:the_estimates`, `eq:med_estimate`, `L733–736`)**:
Existence of `c_2 > 0` independent of `h` and `d` such that under `HasLipschitzHessian M₂ f`,
for all `d : ℕ`, `0 < h ≤ h_max`, and `n ≥ 0`, `eq:med_estimate` holds. -/
theorem exists_main_med_estimate {m M M₂ γ u lam h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂)
    (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh_max : 0 < h_max) (hα : 0 < alphaValRep γ u m M lam) :
    ∃ c₂ > 0, ∀ (d : ℕ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω},
      IsFilteredBrownianVec ℱ W P → ∀ {f : Euc d → ℝ}
      (hf : HasULDBounds m M f), HasLipschitzHessian M₂ f →
      ∀ {z₀ zTilde₀ : Ω → Euc2 d}, StronglyMeasurable[ℱ 0] z₀ →
      StronglyMeasurable[ℱ 0] zTilde₀ →
      HasLaw z₀ (uldGibbs u f) P →
      MemLp zTilde₀ (ENNReal.ofReal 2) P →
      (∀ ω, zTilde₀ ω 1 = z₀ ω 1) → ∀ {h : ℝ}, 0 < h → h ≤ h_max → ∀ (n : ℕ),
      lpNorm P 2 (fun ω ↦
          shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (constGrid h n)) ≤
        (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
          Real.exp (-(n : ℝ) * alphaValRep γ u m M lam * h) *
          lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
        c₂ * (d : ℝ) * h ^ ((5 : ℝ) / 2) := by
  refine ⟨mainConstC2 γ u m M M₂ lam h_max, mainConstC2_pos hγ hu hM hM₂ hlam hα hh_max, ?_⟩
  intro d Ω mΩ ℱ W P hW f hf hf2 z₀ zTilde₀ hz₀ hzTilde₀ hz₀_law hzTilde₀_mem hvel h hh hh_le n
  exact lpNorm_shiftedX_sub_uldX_med_le hW hγ hu hlam0 hlam hh hh_le hα hf hf2 hz₀ hzTilde₀
    hz₀_law hzTilde₀_mem hvel n

/-- **Main third-order convergence estimate (`thm:the_estimates`, `eq:high_estimate`, `L737–741`)**:
Existence of `c_3 > 0` independent of `h` and `d` such that under `HasLipschitzHessian M₂ f` and
`HasLipschitzThirdDeriv M₃ f`, for all `d : ℕ`, `0 < h ≤ h_max`, and `n ≥ 0`, `eq:high_estimate`
holds. -/
theorem exists_main_high_estimate (M₃ : ℝ) {m M M₂ γ u lam h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂)
    (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh_max : 0 < h_max) (hα : 0 < alphaValRep γ u m M lam) :
    ∃ c₃ > 0, ∀ (d : ℕ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω},
      IsFilteredBrownianVec ℱ W P → ∀ {f : Euc d → ℝ}
      (hf : HasULDBounds m M f), HasLipschitzHessian M₂ f →
      HasLipschitzThirdDeriv M₃ f →
      ∀ {z₀ zTilde₀ : Ω → Euc2 d}, StronglyMeasurable[ℱ 0] z₀ →
      StronglyMeasurable[ℱ 0] zTilde₀ →
      HasLaw z₀ (uldGibbs u f) P →
      MemLp zTilde₀ (ENNReal.ofReal 2) P →
      (∀ ω, zTilde₀ ω 1 = z₀ ω 1) → ∀ {h : ℝ}, 0 < h → h ≤ h_max → ∀ (n : ℕ),
      lpNorm P 2 (fun ω ↦
          shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (constGrid h n)) ≤
        (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
          Real.exp (-(1 / 2) * (n : ℝ) * alphaValRep γ u m M lam * h) *
          lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
        c₃ * (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3 := by
  refine ⟨mainConstC3 γ u m M M₂ M₃ lam h_max, mainConstC3_pos hγ hu hM hM₂ hlam hα hh_max, ?_⟩
  intro d Ω mΩ ℱ W P hW f hf hf2 hf3 z₀ zTilde₀ hz₀ hzTilde₀ hz₀_law hzTilde₀_mem hvel h hh hh_le n
  exact lpNorm_shiftedX_sub_uldX_high_le hW hγ hu hlam0 hlam hh hh_le hα hf hf2 hf3 hz₀ hzTilde₀
    hz₀_law hzTilde₀_mem hvel n

end MainConvergenceTheorems

section WassersteinConvergence

/-- General synchronous coupling `W_2 ≤ L_2` inequality on `Euc d`. -/
lemma wassersteinEDist_map_le_lpNorm_sub {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X_tilde X : Ω → Euc d} {ν : Measure (Euc d)}
    (hXt : StronglyMeasurable X_tilde) (hX : StronglyMeasurable X)
    (hX_law : HasLaw X ν P) (hmem : MemLp (fun ω ↦ X_tilde ω - X ω) (ENNReal.ofReal 2) P) :
    TauCeti.wassersteinEDist 2 (P.map X_tilde) ν ≤
      ENNReal.ofReal (lpNorm P 2 (fun ω ↦ X_tilde ω - X ω)) := by
  have hcoup : TauCeti.IsCoupling (P.map fun ω ↦ (X_tilde ω, X ω)) (P.map X_tilde) ν :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hXt.aemeasurable hX.aemeasurable rfl
      hX_law.map_eq
  have h1 := TauCeti.wassersteinEDist_le hcoup 2
  have h2 : eLpNorm (fun z : Euc d × Euc d ↦ edist z.1 z.2) 2
        (P.map fun ω ↦ (X_tilde ω, X ω)) =
      eLpNorm (fun ω ↦ edist (X_tilde ω) (X ω)) 2 P :=
    eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (hXt.measurable.prodMk hX.measurable).aemeasurable
  have hed_aesm : AEStronglyMeasurable (fun ω ↦ edist (X_tilde ω) (X ω)) P :=
    (measurable_edist.comp (hXt.measurable.prodMk hX.measurable)).aestronglyMeasurable
  have h3 : eLpNorm (fun ω ↦ edist (X_tilde ω) (X ω)) 2 P =
      eLpNorm (fun ω ↦ X_tilde ω - X ω) (ENNReal.ofReal 2) P := by
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hed_aesm,
      eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal zero_le_two]
    unfold eLpNorm'
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [eNorm_eq_self]
    dsimp only
    rw [eDist_eq_eNorm_sub]
  have h4 : eLpNorm (fun ω ↦ X_tilde ω - X ω) (ENNReal.ofReal 2) P =
      ENNReal.ofReal (lpNorm P 2 (fun ω ↦ X_tilde ω - X ω)) := by
    rw [lpNorm_eq_eLpNorm_toReal zero_lt_two hmem, ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  exact h1.trans_eq (h2.trans (h3.trans h4))

/-- **Remark (`L742–745`, coupling inequality
`W_2(\widetilde{ν}_n, e^{-f}) ≤ ‖\widetilde{x}_n - x_{t_n}‖_{L_2}`)**:
Under stationary ULD initialization `z₀ ~ uldGibbs u f`, the `2`-Wasserstein distance between the
law of `\widetilde{x}_n` and the target Gibbs measure `posGibbs f` (`∝ e^{-f}`) is bounded by the
`L_2` distance `‖\widetilde{x}_n - x_{t_n}‖_{L_2}`. -/
theorem wassersteinEDist_shiftedX_posGibbs_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf1 : HasC1ULDBounds m M f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    TauCeti.wassersteinEDist 2
      (P.map fun ω ↦ shiftedX hf1 γ u t (fun τ ↦ W τ ω) (zTilde₀ ω) n)
      (posGibbs f) ≤
      ENNReal.ofReal (lpNorm P 2 (fun ω ↦
        shiftedX hf1 γ u t (fun τ ↦ W τ ω) (zTilde₀ ω) n -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n))) := by
  have hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  have hXt_sm : StronglyMeasurable
      (fun ω ↦ shiftedX hf1 γ u t (fun τ ↦ W τ ω) (zTilde₀ ω) n) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      ((stronglyMeasurable_shiftedApprox hW hf1 γ u ht hzTilde₀ n).mono (ℱ.le _))
  have hX_sm : StronglyMeasurable (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uldFlow_nonneg hW hf1 γ u hz₀ (ht.nonneg n))
  have hX_law : HasLaw (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) (posGibbs f) P :=
    hasLaw_uldX_posGibbs_filtered hγ hu hf1 hW hz₀ hz₀_law (ht.nonneg n)
  have hXt_mem : MemLp (fun ω ↦ shiftedX hf1 γ u t (fun τ ↦ W τ ω) (zTilde₀ ω) n)
      (ENNReal.ofReal 2) P :=
    (memLp_shiftedApprox hW hf1 γ u ht hzTilde₀ one_le_two hzTilde₀_mem n).norm.mono'
      hXt_sm.aestronglyMeasurable (ae_of_all P fun _ ↦ norm_fst_le_vec2 _)
  have hX_mem : MemLp (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n))
      (ENNReal.ofReal 2) P :=
    memLp_uldX_of_memLp_init hW hf1 γ u hz₀ one_le_two (ht.nonneg n) ⟨ht.nonneg n, le_rfl⟩
      hz₀_mem
  exact wassersteinEDist_map_le_lpNorm_sub hXt_sm hX_sm hX_law (hXt_mem.sub hX_mem)

private lemma wassersteinEDist_toReal_of_lpNorm_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u h : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hh : 0 < h)
    {f : Euc d → ℝ} (hf1 : HasC1ULDBounds m M f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) {B : ℝ}
    (hlp : lpNorm P 2 (fun ω ↦
        shiftedX hf1 γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (constGrid h n)) ≤ B) :
    TauCeti.wassersteinEDist 2
      (P.map fun ω ↦ shiftedX hf1 γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n)
      (posGibbs f) ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 2
        (P.map fun ω ↦ shiftedX hf1 γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n)
        (posGibbs f)).toReal ≤ B := by
  have hw := wassersteinEDist_shiftedX_posGibbs_le hW hγ hu hf1 (isTimeGrid_constGrid hh)
    hz₀ hzTilde₀ hz₀_law hzTilde₀_mem n
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw, ?_⟩
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq
    (ENNReal.toReal_ofReal (lpNorm_nonneg _ _ _))).trans hlp

/-- Finiteness and real-valued `W_2` convergence bound in the first-order (`C^2` Lipschitz-gradient)
regime (`table:ode_convergence` & `Remark` at `L742–745`). -/
theorem wassersteinEDist_toReal_shiftedX_low_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u lam h h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hh_le : h ≤ h_max) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    TauCeti.wassersteinEDist 2
      (P.map fun ω ↦
        shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n)
      (posGibbs f) ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 2
        (P.map fun ω ↦
          shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n)
        (posGibbs f)).toReal ≤
        (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
          Real.exp (-(n : ℝ) * alphaValRep γ u m M lam * h) *
          lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
        mainConstC1 γ u m M lam h_max * √(d : ℝ) * h ^ ((3 : ℝ) / 2) :=
  wassersteinEDist_toReal_of_lpNorm_le hW hγ hu hh hf.toHasC1ULDBounds
    hz₀ hzTilde₀ hz₀_law hzTilde₀_mem n
    (lpNorm_shiftedX_sub_uldX_low_le hW hγ hu hlam0 hlam hh hh_le hα hf
      hz₀ hzTilde₀ hz₀_law hzTilde₀_mem hvel n)

/-- Finiteness and real-valued `W_2` convergence bound in the second-order (Lipschitz-Hessian)
regime (`table:ode_convergence` & `Remark` at `L742–745`). -/
theorem wassersteinEDist_toReal_shiftedX_med_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ γ u lam h h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hh_le : h ≤ h_max) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    TauCeti.wassersteinEDist 2
      (P.map fun ω ↦
        shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n)
      (posGibbs f) ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 2
        (P.map fun ω ↦
          shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n)
        (posGibbs f)).toReal ≤
        (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
          Real.exp (-(n : ℝ) * alphaValRep γ u m M lam * h) *
          lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
        mainConstC2 γ u m M M₂ lam h_max * (d : ℝ) * h ^ ((5 : ℝ) / 2) :=
  wassersteinEDist_toReal_of_lpNorm_le hW hγ hu hh hf.toHasC1ULDBounds
    hz₀ hzTilde₀ hz₀_law hzTilde₀_mem n
    (lpNorm_shiftedX_sub_uldX_med_le hW hγ hu hlam0 hlam hh hh_le hα hf hf2
      hz₀ hzTilde₀ hz₀_law hzTilde₀_mem hvel n)

/-- Finiteness and real-valued `W_2` convergence bound in the third-order (Lipschitz-third-deriv)
regime (`table:ode_convergence` & `Remark` at `L742–745`). -/
theorem wassersteinEDist_toReal_shiftedX_high_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ M₃ γ u lam h h_max : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hh_le : h ≤ h_max) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    (hf3 : HasLipschitzThirdDeriv M₃ f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    TauCeti.wassersteinEDist 2
      (P.map fun ω ↦
        shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n)
      (posGibbs f) ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 2
        (P.map fun ω ↦
          shiftedX hf.toHasC1ULDBounds γ u (constGrid h) (fun τ ↦ W τ ω) (zTilde₀ ω) n)
        (posGibbs f)).toReal ≤
        (√(2 * lam ^ 2 + 2 * (γ - lam) ^ 2) / (γ - 2 * lam)) *
          Real.exp (-(1 / 2) * (n : ℝ) * alphaValRep γ u m M lam * h) *
          lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
        mainConstC3 γ u m M M₂ M₃ lam h_max * (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3 :=
  wassersteinEDist_toReal_of_lpNorm_le hW hγ hu hh hf.toHasC1ULDBounds
    hz₀ hzTilde₀ hz₀_law hzTilde₀_mem n
    (lpNorm_shiftedX_sub_uldX_high_le hW hγ hu hlam0 hlam hh hh_le hα hf hf2 hf3
      hz₀ hzTilde₀ hz₀_law hzTilde₀_mem hvel n)

end WassersteinConvergence

section ConditionNumberAsymptotic

/-- Leading term at `h_max = 0` (`L758–760`):
`mainConstC1 γ u m M lam 0 = constLeadC1Rep γ u m M lam`. -/
theorem mainConstC1_zero_eq_constLeadC1Rep {γ u m M lam : ℝ} (hlam : 2 * lam < γ)
    (hmin : min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) ≠ 0) :
    mainConstC1 γ u m M lam 0 = constLeadC1Rep γ u m M lam := by
  unfold mainConstC1
  rw [add_zero]
  exact constLeadC1Rep_eq 1 hlam hmin

/-- Smoothness and `O(h_max)` asymptotic (`L758–760`):
`mainConstC1 γ u m M lam` is `C^∞` in `h_max` and satisfies an explicit linear `O(h_max)` bound
`|mainConstC1 γ u m M lam h_max - constLeadC1Rep γ u m M lam| ≤ K * h_max` for all
`h_max ∈ [0, 1]`. -/
theorem exists_mainConstC1_sub_constLeadC1Rep_le (γ u m M lam : ℝ) (hlam : 2 * lam < γ)
    (hmin : min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) ≠ 0) :
    ∃ K ≥ 0, ∀ h_max ∈ Icc (0 : ℝ) 1,
      |mainConstC1 γ u m M lam h_max - constLeadC1Rep γ u m M lam| ≤ K * h_max := by
  let g : ℝ → ℝ := mainConstC1 γ u m M lam
  have hdiff : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1 (fun x ↦ mainConstC1 γ u m M lam x)
    simp only [mainConstC1_def, constC6Rep_def, constC3_def, constC2_def]
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hdiff.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun h_max hh ↦ ?_⟩
  have h0 : g 0 = constLeadC1Rep γ u m M lam := mainConstC1_zero_eq_constLeadC1Rep hlam hmin
  rw [← h0, ← Real.norm_eq_abs]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hdiff.differentiable one_ne_zero).differentiableAt)
    (fun x hx ↦ (hC x hx).trans (le_max_left C 0)) ⟨le_rfl, zero_le_one⟩ hh
  simpa [Real.norm_eq_abs, abs_of_nonneg hh.1] using hmvt

end ConditionNumberAsymptotic

end Papers.arxiv_2101_03446
