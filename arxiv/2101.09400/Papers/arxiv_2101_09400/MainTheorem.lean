module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Arango, "Oscillation time and damping
   coefficients in a nonlinear pendulum", arXiv:2101.09400, https://arxiv.org/abs/2101.09400.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2101_09400.OscillationTimeRegularity

/-!
# Main Theorem: Non-Monotonicity and Interior Positive Minimum of Oscillation Time (`thm:main`)

This module completes the formalization of Section 3 (`thm:main`, `main.tex` lines 310–346) and
Section 4 concrete pendulum models of Jaime Arango, *Oscillation time and damping coefficients in
a nonlinear pendulum* (`arXiv:2101.09400v2`):

* `exists_positive_min_oscillationTime`: main theorem (`thm:main`), establishing that for every
  softening restoring force `HasSofteningRestoringForce f a` and fixed sufficiently small initial
  amplitude `0 < x₀ ≤ δ`, the oscillation time `α ↦ τ(x₀, α)` diverges to `+∞` as `α → 1⁻` and
  attains a positive interior minimum on `(0, 1)`.
* `exists_positive_min_oscillationTime_mathPendulum`: specialization to the mathematical pendulum
  `mathPendulumRestoringForce` (`f(x) = sin x / x - 1`, `a = 1 / 6`, Section 4).
* `exists_positive_min_oscillationTime_duffing`: specialization to the softening Duffing
  oscillator `duffingRestoringForce a` (`f(x) = -a x ^ 2`, `a > 0`, Section 4).
-/

namespace Papers.arxiv_2101_09400

public section

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology NNReal

/-- Joint continuity of `(y, t) ↦ variationalV f y 0 t` on `[-δ_stab, δ_stab] × [0, T]`. -/
private lemma variationalV_conservative_joint_continuousOn {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {δ_stab ε₀ T : ℝ} (hε₀ : 0 < ε₀) (hT : 0 ≤ T)
    (hstab : ∀ x₀ : ℝ, |x₀| ≤ δ_stab → ∀ α : ℝ, 0 ≤ α →
      pendulumX f x₀ α 0 = x₀ ∧ pendulumV f x₀ α 0 = 0 ∧
      (∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
        (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t) ∧
      ∀ t ≥ 0, |pendulumX f x₀ α t| < ε₀ ∧ |pendulumV f x₀ α t| < ε₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ variationalV f p.1 0 p.2)
      (Icc (-δ_stab) δ_stab ×ˢ Icc 0 T) := by
  obtain ⟨C_lip, _, hlip⟩ := pendulum_joint_lipschitz hf hε₀ hT
  let G : ℝ → ℝ := variationalCoeff f
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := by
    have hmul : ContDiff ℝ ⊤ (fun u : ℝ ↦ u * f u) := contDiff_id.mul hf.1
    have hd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (fun u ↦ u * f u)) :=
      (contDiff_infty_iff_deriv.mp (hmul.of_le le_top)).2
    have hG_eq : G = fun u ↦ -deriv (fun z : ℝ ↦ z * f z) u := by
      ext u; dsimp [G]
      have h := (hasDerivAt_mul_self_neg_variationalCoeff
        (((hf.1.differentiable (by simp)).differentiableAt (x := u)))).deriv
      linarith
    rw [hG_eq]; exact hd1.neg
  obtain ⟨M_G, hM_G⟩ := isCompact_Icc (a := -ε₀) (b := ε₀).exists_bound_of_continuousOn
    (continuous_abs.comp hG_smooth.continuous).continuousOn
  obtain ⟨M_dG, hM_dG⟩ := isCompact_Icc (a := -ε₀) (b := ε₀).exists_bound_of_continuousOn
    (continuous_abs.comp (hG_smooth.continuous_deriv (by simp))).continuousOn
  let B_G : ℝ := max M_G 0
  let L_G : ℝ := max M_dG 0
  have hB_G : 0 ≤ B_G := le_max_right _ _
  have hL_G : 0 ≤ L_G := le_max_right _ _
  have h_G_lip : LipschitzOnWith ⟨L_G, hL_G⟩ G (Icc (-ε₀) ε₀) := by
    refine (convex_Icc (-ε₀) ε₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ (hG_smooth.differentiable (by simp)).differentiableAt) (fun u hu ↦ ?_)
    have hb := hM_dG u hu; dsimp only [Function.comp_apply] at hb
    rw [Real.norm_eq_abs, abs_abs] at hb; exact hb.trans (le_max_left _ _)
  let K_v : ℝ := 1 + B_G
  have hK_v_pos : 0 < K_v := by positivity
  have hX_unif : ∀ y : ℝ, |y| ≤ δ_stab → ∀ s ∈ Icc 0 T,
      |variationalX f y 0 s| ≤ 2 * ε₀ * (Real.exp (K_v * T) - 1) / K_v := by
    intro y hy s hs
    obtain ⟨_, _, hsol_y, hbound_y⟩ := hstab y hy 0 le_rfl
    obtain ⟨hX0, hV0, hsol_XV⟩ := exists_forward_variational_sol hf.1 y 0 hsol_y
    let z : ℝ → ℝ × ℝ := fun u ↦ (variationalX f y 0 u, variationalV f y 0 u)
    let z' : ℝ → ℝ × ℝ := fun u ↦ variationalRHS f 0 (pendulumX f y 0 u) (pendulumV f y 0 u) (z u)
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := z') (K := K_v)
      (δ := 0) (ε := 2 * ε₀) (a := 0) (b := T)
      (fun u hu ↦ (hsol_XV u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hsol_XV u hu.1).hasDerivWithinAt)
      (by simp only [z, hX0, hV0, Prod.norm_def, norm_zero, max_self, le_refl])
      (fun u hu ↦ ?_) s hs
    · dsimp [gronwallBound] at hgron
      split_ifs at hgron with hKv0
      · exact absurd hKv0 hK_v_pos.ne'
      · rw [zero_mul, zero_add, sub_zero] at hgron
        have hexp : Real.exp (K_v * s) - 1 ≤ Real.exp (K_v * T) - 1 := by
          linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_v_pos.le)]
        calc |variationalX f y 0 s|
          _ ≤ ‖z s‖ := by
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
              exact le_max_left _ _
          _ ≤ 2 * ε₀ / K_v * (Real.exp (K_v * s) - 1) := hgron
          _ = 2 * ε₀ * (Real.exp (K_v * s) - 1) / K_v := by ring
          _ ≤ 2 * ε₀ * (Real.exp (K_v * T) - 1) / K_v := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (by positivity)) hK_v_pos.le
    dsimp only [z', z]; rw [variationalRHS_def]
    simp only [Prod.norm_def, Real.norm_eq_abs]
    have hx_mem : pendulumX f y 0 u ∈ Icc (-ε₀) ε₀ := abs_le.mp (hbound_y u hu.1).1.le
    have hGb : |G (pendulumX f y 0 u)| ≤ B_G := by
      have hb := hM_G _ hx_mem; dsimp only [Function.comp_apply] at hb
      rw [Real.norm_eq_abs, abs_abs] at hb
      exact hb.trans (le_max_left _ _)
    have hv_b : |pendulumV f y 0 u| ≤ ε₀ := (hbound_y u hu.1).2.le
    have h1_le : |variationalX f y 0 u| ≤ max |variationalX f y 0 u| |variationalV f y 0 u| :=
      le_max_left _ _
    have h2_le : |variationalV f y 0 u| ≤ max |variationalX f y 0 u| |variationalV f y 0 u| :=
      le_max_right _ _
    refine max_le ?_ ?_
    · dsimp [K_v]; nlinarith [abs_nonneg (variationalX f y 0 u), abs_nonneg (variationalV f y 0 u)]
    · have htri := abs_sub (-2 * pendulumV f y 0 u)
        ((1 - G (pendulumX f y 0 u)) * variationalX f y 0 u)
      have hc1 : |1 - G (pendulumX f y 0 u)| ≤ 1 + B_G := by
        have := abs_sub (1 : ℝ) (G (pendulumX f y 0 u)); rw [abs_one] at this; linarith
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      have hp1 : |1 - G (pendulumX f y 0 u)| * |variationalX f y 0 u| ≤
          (1 + B_G) * max |variationalX f y 0 u| |variationalV f y 0 u| :=
        mul_le_mul hc1 h1_le (abs_nonneg _) (by positivity)
      have hrew : -2 * 0 * variationalV f y 0 u - variationalX f y 0 u - 2 * pendulumV f y 0 u +
          variationalCoeff f (pendulumX f y 0 u) * variationalX f y 0 u =
          -2 * pendulumV f y 0 u - (1 - G (pendulumX f y 0 u)) * variationalX f y 0 u := by
        dsimp [G]; ring
      rw [hrew]
      dsimp [K_v]; linarith
  let M_X : ℝ := 2 * ε₀ * (Real.exp (K_v * T) - 1) / K_v
  have hM_X : 0 ≤ M_X := by
    have : 1 ≤ Real.exp (K_v * T) := Real.one_le_exp (by positivity)
    dsimp [M_X]; positivity
  let ε_src : ℝ := 2 * C_lip + L_G * C_lip * M_X
  let C_var : ℝ := ε_src * (Real.exp (K_v * T) - 1) / K_v
  have hC_var : 0 ≤ C_var := by
    have : 1 ≤ Real.exp (K_v * T) := Real.one_le_exp (by positivity)
    dsimp [C_var, ε_src]; positivity
  intro p₀ hp₀
  rcases p₀ with ⟨y₀, t₀⟩
  rcases hp₀ with ⟨hy₀, ht₀⟩
  obtain ⟨_, _, hsol_y₀, hbound_y₀⟩ := hstab y₀ (abs_le.mpr hy₀) 0 le_rfl
  obtain ⟨hX0_0, hV0_0, hsol_XV0⟩ := exists_forward_variational_sol hf.1 y₀ 0 hsol_y₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r_t, hr_t, ht_ball⟩ := Metric.tendsto_nhds_nhds.mp
    (((hsol_XV0 t₀ ht₀.1).continuousAt.snd).tendsto) (ε / 2) (half_pos hε)
  let r : ℝ := min r_t (ε / (2 * (C_var + 1)))
  have hr : 0 < r := lt_min hr_t (by positivity)
  refine ⟨r, hr, fun p hp_mem hp_dist ↦ ?_⟩
  rcases p with ⟨y, t⟩
  rcases hp_mem with ⟨hy, ht⟩
  have hdist_y : |y - y₀| < r :=
    lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hp_dist)
  have hdist_t : |t - t₀| < r :=
    lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hp_dist)
  obtain ⟨_, _, hsol_y, hbound_y⟩ := hstab y (abs_le.mpr hy) 0 le_rfl
  obtain ⟨hX0_1, hV0_1, hsol_XV1⟩ := exists_forward_variational_sol hf.1 y 0 hsol_y
  let d : ℝ → ℝ × ℝ := fun u ↦
    (variationalX f y 0 u - variationalX f y₀ 0 u, variationalV f y 0 u - variationalV f y₀ 0 u)
  let d' : ℝ → ℝ × ℝ := fun u ↦
    ((d u).2, -2 * (pendulumV f y 0 u - pendulumV f y₀ 0 u) - (d u).1 +
      G (pendulumX f y 0 u) * (d u).1 +
      (G (pendulumX f y 0 u) - G (pendulumX f y₀ 0 u)) * variationalX f y₀ 0 u)
  have hsol_XV1_x : ∀ u ≥ 0, HasDerivAt (variationalX f y 0)
      (variationalRHS f 0 (pendulumX f y 0 u) (pendulumV f y 0 u)
        (variationalX f y 0 u, variationalV f y 0 u)).1 u := fun u hu ↦ (hsol_XV1 u hu).fst
  have hsol_XV1_v : ∀ u ≥ 0, HasDerivAt (variationalV f y 0)
      (variationalRHS f 0 (pendulumX f y 0 u) (pendulumV f y 0 u)
        (variationalX f y 0 u, variationalV f y 0 u)).2 u := fun u hu ↦ (hsol_XV1 u hu).snd
  have hsol_XV0_x : ∀ u ≥ 0, HasDerivAt (variationalX f y₀ 0)
      (variationalRHS f 0 (pendulumX f y₀ 0 u) (pendulumV f y₀ 0 u)
        (variationalX f y₀ 0 u, variationalV f y₀ 0 u)).1 u := fun u hu ↦ (hsol_XV0 u hu).fst
  have hsol_XV0_v : ∀ u ≥ 0, HasDerivAt (variationalV f y₀ 0)
      (variationalRHS f 0 (pendulumX f y₀ 0 u) (pendulumV f y₀ 0 u)
        (variationalX f y₀ 0 u, variationalV f y₀ 0 u)).2 u := fun u hu ↦ (hsol_XV0 u hu).snd
  have hderiv_d : ∀ u ≥ 0, HasDerivAt d (d' u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun τ ↦ variationalX f y 0 τ - variationalX f y₀ 0 τ) ((d u).2) u :=
      ((hsol_XV1_x u hu).sub (hsol_XV0_x u hu)).congr_deriv
        (by rw [variationalRHS_def, variationalRHS_def])
    have hd2 : HasDerivAt (fun τ ↦ variationalV f y 0 τ - variationalV f y₀ 0 τ) (d' u).2 u :=
      ((hsol_XV1_v u hu).sub (hsol_XV0_v u hu)).congr_deriv
        (by rw [variationalRHS_def, variationalRHS_def]; dsimp only [d, d', G]; ring)
    exact hd1.prodMk hd2
  have hgron_d : ‖d t‖ ≤ gronwallBound 0 K_v (ε_src * |y - y₀|) (t - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f := d) (f' := d') (K := K_v)
      (δ := 0) (ε := ε_src * |y - y₀|) (a := 0) (b := T)
      (fun u hu ↦ ((hderiv_d u hu.1).continuousAt).continuousWithinAt)
      (fun u hu ↦ (hderiv_d u hu.1).hasDerivWithinAt)
      (by
        simp only [d, hX0_1, hX0_0, hV0_1, hV0_0, sub_self, Prod.norm_def, norm_zero, max_self,
          le_refl])
      (fun u hu ↦ ?_) t ht
    dsimp [d']
    simp only [Prod.norm_def, Real.norm_eq_abs]
    have hx1_mem : pendulumX f y 0 u ∈ Icc (-ε₀) ε₀ := abs_le.mp (hbound_y u hu.1).1.le
    have hx0_mem : pendulumX f y₀ 0 u ∈ Icc (-ε₀) ε₀ := abs_le.mp (hbound_y₀ u hu.1).1.le
    have hGb : |G (pendulumX f y 0 u)| ≤ B_G := by
      have hb := hM_G _ hx1_mem; dsimp only [Function.comp_apply] at hb
      rw [Real.norm_eq_abs, abs_abs] at hb
      exact hb.trans (le_max_left _ _)
    have hGlip : |G (pendulumX f y 0 u) - G (pendulumX f y₀ 0 u)| ≤ L_G * (C_lip * |y - y₀|) := by
      have h1 := h_G_lip.dist_le_mul (pendulumX f y 0 u) hx1_mem (pendulumX f y₀ 0 u) hx0_mem
      have h2 := (hlip y₀ y 0 0 le_rfl zero_le_one le_rfl zero_le_one
        (hstab y₀ (abs_le.mpr hy₀) 0 le_rfl)
        (hstab y (abs_le.mpr hy) 0 le_rfl) u (Ico_subset_Icc_self hu)).1
      rw [sub_self, abs_zero, add_zero] at h2
      rw [Real.dist_eq, Real.dist_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_G)
    have hvlip : |pendulumV f y 0 u - pendulumV f y₀ 0 u| ≤ C_lip * |y - y₀| := by
      have h2 := (hlip y₀ y 0 0 le_rfl zero_le_one le_rfl zero_le_one
        (hstab y₀ (abs_le.mpr hy₀) 0 le_rfl)
        (hstab y (abs_le.mpr hy) 0 le_rfl) u (Ico_subset_Icc_self hu)).2
      rwa [sub_self, abs_zero, add_zero] at h2
    have hX0_b : |variationalX f y₀ 0 u| ≤ M_X :=
      hX_unif y₀ (abs_le.mpr hy₀) u (Ico_subset_Icc_self hu)
    have h1_le : |(d u).1| ≤ max |(d u).1| |(d u).2| := le_max_left _ _
    have h2_le : |(d u).2| ≤ max |(d u).1| |(d u).2| := le_max_right _ _
    have hmax_nn : 0 ≤ max |(d u).1| |(d u).2| := le_trans (abs_nonneg _) h1_le
    have hε_src_nn : 0 ≤ ε_src := by dsimp [ε_src]; positivity
    refine max_le ?_ ?_
    · dsimp [K_v]
      nlinarith [abs_nonneg (y - y₀), h2_le, hmax_nn, hB_G, hε_src_nn]
    · have htri1 := abs_add_le (-2 * (pendulumV f y 0 u - pendulumV f y₀ 0 u) - (d u).1 +
        G (pendulumX f y 0 u) * (d u).1)
        ((G (pendulumX f y 0 u) - G (pendulumX f y₀ 0 u)) * variationalX f y₀ 0 u)
      have htri2 := abs_add_le (-2 * (pendulumV f y 0 u - pendulumV f y₀ 0 u) - (d u).1)
        (G (pendulumX f y 0 u) * (d u).1)
      have htri3 := abs_sub (-2 * (pendulumV f y 0 u - pendulumV f y₀ 0 u)) ((d u).1)
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri3
      rw [abs_mul] at htri2 htri1
      have hp_G : |G (pendulumX f y 0 u)| * |(d u).1| ≤
          B_G * max |(d u).1| |(d u).2| := mul_le_mul hGb h1_le (abs_nonneg _) hB_G
      have hp_src : |G (pendulumX f y 0 u) - G (pendulumX f y₀ 0 u)| * |variationalX f y₀ 0 u| ≤
          L_G * (C_lip * |y - y₀|) * M_X :=
        mul_le_mul hGlip hX0_b (abs_nonneg _) (by positivity)
      dsimp [K_v, ε_src]
      linarith
  have hd_t : |variationalV f y 0 t - variationalV f y₀ 0 t| ≤ C_var * |y - y₀| := by
    dsimp [gronwallBound] at hgron_d
    split_ifs at hgron_d with hKv0
    · exact absurd hKv0 hK_v_pos.ne'
    · rw [zero_mul, zero_add, sub_zero] at hgron_d
      have hexp : Real.exp (K_v * t) - 1 ≤ Real.exp (K_v * T) - 1 := by
        linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_v_pos.le)]
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hgron_d
      have h1 : ε_src * |y - y₀| / K_v * (Real.exp (K_v * t) - 1) ≤ C_var * |y - y₀| := by
        have : ε_src * |y - y₀| / K_v * (Real.exp (K_v * t) - 1) =
            (ε_src * (Real.exp (K_v * t) - 1) / K_v) * |y - y₀| := by ring
        rw [this]; dsimp [C_var]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hK_v_pos.le)
          (abs_nonneg _)
      exact (le_max_right _ _).trans (hgron_d.trans h1)
  have ht_close := ht_ball (by rw [Real.dist_eq]; exact hdist_t.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at ht_close
  have hC_b : C_var * |y - y₀| < ε / 2 := by
    have hr2 : r ≤ ε / (2 * (C_var + 1)) := min_le_right _ _
    have hmul : r * (2 * (C_var + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hr2
    nlinarith [abs_nonneg (y - y₀)]
  rw [Real.dist_eq]
  have heq : variationalV f y 0 t - variationalV f y₀ 0 t₀ =
      (variationalV f y 0 t - variationalV f y₀ 0 t) +
        (variationalV f y₀ 0 t - variationalV f y₀ 0 t₀) := by ring
  rw [heq]
  linarith [abs_add_le (variationalV f y 0 t - variationalV f y₀ 0 t)
    (variationalV f y₀ 0 t - variationalV f y₀ 0 t₀)]

/-- Uniform-in-amplitude `O(α ^ 2)` Taylor remainder for `pendulumV` at `α = 0` on
`[-δ_stab, δ_stab]`. -/
private lemma pendulumV_uniform_alpha_taylor {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {δ_stab ε₀ T : ℝ} (hε₀ : 0 < ε₀) (hT : 0 ≤ T)
    (hstab : ∀ x₀ : ℝ, |x₀| ≤ δ_stab → ∀ α : ℝ, 0 ≤ α →
      pendulumX f x₀ α 0 = x₀ ∧ pendulumV f x₀ α 0 = 0 ∧
      (∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
        (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t) ∧
      ∀ t ≥ 0, |pendulumX f x₀ α t| < ε₀ ∧ |pendulumV f x₀ α t| < ε₀) :
    ∃ C₂ ≥ 0, ∀ y : ℝ, |y| ≤ δ_stab → ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 →
      ∀ t ∈ Icc 0 T,
        |pendulumV f y α t - pendulumV f y 0 t - α * variationalV f y 0 t| ≤ C₂ * α ^ 2 := by
  let g_xf : ℝ → ℝ := fun u ↦ u * f u
  have h_xf_cinf : ContDiff ℝ ⊤ g_xf := contDiff_id.mul hf.1
  have h_xf_d1 : Differentiable ℝ g_xf := h_xf_cinf.differentiable (by simp)
  have h_d1_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv g_xf) :=
    (contDiff_infty_iff_deriv.mp (h_xf_cinf.of_le le_top)).2
  have h_xf_d2 : Differentiable ℝ (deriv g_xf) := h_d1_cinf.differentiable (by simp)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc (a := -ε₀) (b := ε₀).exists_bound_of_continuousOn
    (continuous_abs.comp (h_xf_cinf.continuous_deriv le_top)).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc (a := -ε₀) (b := ε₀).exists_bound_of_continuousOn
    (continuous_abs.comp (h_d1_cinf.continuous_deriv (by simp))).continuousOn
  let L₁ : ℝ := max M₁ 0
  let L₂ : ℝ := max M₂ 0
  let K_u : ℝ := 1 + 0 + L₁ + 1
  have hK_u_pos : 0 < K_u := by dsimp [K_u]; positivity
  let C₁_u : ℝ := (2 * ε₀) * (Real.exp (K_u * T) - 1) / K_u
  have hC₁_u_nn : 0 ≤ C₁_u := by
    have : 1 ≤ Real.exp (K_u * T) := Real.one_le_exp (by positivity)
    dsimp [C₁_u]; positivity
  let B₂_u : ℝ := 2 * C₁_u + L₂ * C₁_u ^ 2
  have hB₂_u_nn : 0 ≤ B₂_u := by dsimp [B₂_u]; positivity
  let C₂_u : ℝ := B₂_u * (Real.exp (K_u * T) - 1) / K_u
  have hC₂_u : 0 ≤ C₂_u := by
    have : 1 ≤ Real.exp (K_u * T) := Real.one_le_exp (by positivity)
    dsimp [C₂_u, B₂_u, C₁_u]; positivity
  refine ⟨C₂_u, hC₂_u, fun y hy α hα0 _ t ht ↦ ?_⟩
  obtain ⟨hx0_0, hv0_0, hsol_0, hbound_0⟩ := hstab y hy 0 le_rfl
  obtain ⟨hx0_α, hv0_α, hsol_α, hbound_α⟩ := hstab y hy α hα0
  obtain ⟨hX0, hV0, hsol_XV⟩ := exists_forward_variational_sol hf.1 y 0 hsol_0
  have h_xf_lip : LipschitzOnWith ⟨L₁, le_max_right _ _⟩ g_xf (Icc (-ε₀) ε₀) := by
    refine (convex_Icc (-ε₀) ε₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ h_xf_d1.differentiableAt) (fun u hu ↦ ?_)
    have hb := hM₁ u hu; dsimp only [Function.comp_apply] at hb
    rw [Real.norm_eq_abs, abs_abs] at hb; exact hb.trans (le_max_left _ _)
  have h_dxf_lip : LipschitzOnWith ⟨L₂, le_max_right _ _⟩ (deriv g_xf) (Icc (-ε₀) ε₀) := by
    refine (convex_Icc (-ε₀) ε₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ h_xf_d2.differentiableAt) (fun u hu ↦ ?_)
    have hb := hM₂ u hu; dsimp only [Function.comp_apply] at hb
    rw [Real.norm_eq_abs, abs_abs] at hb; exact hb.trans (le_max_left _ _)
  have hsol_0' : ∀ s ≥ 0, HasDerivAt (fun τ ↦ (pendulumX f y 0 τ, pendulumV f y 0 τ))
      (pendulumV f y 0 s, -2 * 0 * pendulumV f y 0 s -
        pendulumX f y 0 s * (1 + f (pendulumX f y 0 s))) s := hsol_0
  have hsol_α' : ∀ s ≥ 0, HasDerivAt (fun τ ↦ (pendulumX f y α τ, pendulumV f y α τ))
      (pendulumV f y α s, -2 * α * pendulumV f y α s -
        pendulumX f y α s * (1 + f (pendulumX f y α s))) s := hsol_α
  have hsol_XV' : ∀ s ≥ 0, HasDerivAt (fun τ ↦ (variationalX f y 0 τ, variationalV f y 0 τ))
      (variationalV f y 0 s, -2 * 0 * variationalV f y 0 s +
        (-1 + variationalCoeff f (pendulumX f y 0 s)) * variationalX f y 0 s -
        2 * pendulumV f y 0 s) s :=
    fun s hs0 ↦ (hsol_XV s hs0).congr_deriv (by rw [variationalRHS_def]; ext <;> simp; ring)
  let e : ℝ → ℝ × ℝ := fun s ↦ (pendulumX f y α s - pendulumX f y 0 s,
    pendulumV f y α s - pendulumV f y 0 s)
  let e' : ℝ → ℝ × ℝ := fun s ↦ ((e s).2, -(e s).1 - 2 * α * pendulumV f y α s -
    (g_xf (pendulumX f y α s) - g_xf (pendulumX f y 0 s)))
  have hderiv_e : ∀ s ≥ 0, HasDerivAt e (e' s) s := by
    intro s hs0
    have hα_x : HasDerivAt (pendulumX f y α) (pendulumV f y α s) s := (hsol_α' s hs0).fst
    have h0_x : HasDerivAt (pendulumX f y 0) (pendulumV f y 0 s) s := (hsol_0' s hs0).fst
    have hα_v : HasDerivAt (pendulumV f y α)
        (-2 * α * pendulumV f y α s - pendulumX f y α s * (1 + f (pendulumX f y α s))) s :=
      (hsol_α' s hs0).snd
    have h0_v : HasDerivAt (pendulumV f y 0)
        (-2 * 0 * pendulumV f y 0 s - pendulumX f y 0 s * (1 + f (pendulumX f y 0 s))) s :=
      (hsol_0' s hs0).snd
    have hd1 : HasDerivAt (fun τ ↦ pendulumX f y α τ - pendulumX f y 0 τ) ((e s).2) s :=
      (hα_x.sub h0_x).congr_deriv (by dsimp [e])
    have hd2 : HasDerivAt (fun τ ↦ pendulumV f y α τ - pendulumV f y 0 τ) (e' s).2 s :=
      (hα_v.sub h0_v).congr_deriv (by dsimp [e, e', g_xf]; ring)
    exact hd1.prodMk hd2
  have he_b : ∀ s ∈ Icc 0 T, ‖e s‖ ≤ C₁_u * α := by
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (f' := e') (K := K_u)
      (δ := 0) (ε := 2 * ε₀ * α) (a := 0) (b := T)
      (fun s hs ↦ ((hsol_α s hs.1).sub (hsol_0 s hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv_e s hs.1).hasDerivWithinAt)
      (by simp [e, hx0_α, hx0_0, hv0_α, hv0_0])
      (fun s hs ↦ ?_)
    · intro s hs
      have h1 := hgr s hs; dsimp [gronwallBound] at h1
      split_ifs at h1 with hK0
      · exact absurd hK0 hK_u_pos.ne'
      · rw [zero_mul, zero_add, sub_zero] at h1
        have hexp : Real.exp (K_u * s) - 1 ≤ Real.exp (K_u * T) - 1 := by
          linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_u_pos.le)]
        dsimp [C₁_u]
        calc ‖e s‖ ≤ 2 * ε₀ * α / K_u * (Real.exp (K_u * s) - 1) := h1
          _ = (2 * ε₀ * (Real.exp (K_u * s) - 1) / K_u) * α := by ring
          _ ≤ (2 * ε₀ * (Real.exp (K_u * T) - 1) / K_u) * α :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (by positivity)) hK_u_pos.le) hα0
    dsimp [e']; simp only [Prod.norm_def, Real.norm_eq_abs]
    have hlip1 := h_xf_lip.dist_le_mul (pendulumX f y α s) (abs_le.mp (hbound_α s hs.1).1.le)
      (pendulumX f y 0 s) (abs_le.mp (hbound_0 s hs.1).1.le)
    rw [Real.dist_eq, Real.dist_eq] at hlip1
    change |g_xf (pendulumX f y α s) - g_xf (pendulumX f y 0 s)| ≤ L₁ * |(e s).1| at hlip1
    have h1_le : |(e s).1| ≤ max |(e s).1| |(e s).2| := le_max_left _ _
    have h2_le : |(e s).2| ≤ max |(e s).1| |(e s).2| := le_max_right _ _
    have hL1_nn : 0 ≤ L₁ := le_max_right _ _
    have hmax_nn : 0 ≤ max |(e s).1| |(e s).2| := le_trans (abs_nonneg _) h1_le
    refine max_le ?_ ?_
    · dsimp [K_u]; nlinarith [abs_nonneg (e s).1, abs_nonneg (e s).2]
    · have ht1 := abs_sub (-(e s).1 - 2 * α * pendulumV f y α s)
        (g_xf (pendulumX f y α s) - g_xf (pendulumX f y 0 s))
      have ht2 := abs_sub (-(e s).1) (2 * α * pendulumV f y α s)
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hα0] at ht2
      have hv2 : 2 * α * |pendulumV f y α s| ≤ 2 * ε₀ * α := by
        calc 2 * α * |pendulumV f y α s| ≤ 2 * α * ε₀ :=
              mul_le_mul_of_nonneg_left (hbound_α s hs.1).2.le (by positivity)
          _ = 2 * ε₀ * α := by ring
      have hg2 : L₁ * |(e s).1| ≤ L₁ * max |(e s).1| |(e s).2| :=
        mul_le_mul_of_nonneg_left h1_le hL1_nn
      dsimp [K_u]; linarith
  let r_rem : ℝ → ℝ × ℝ := fun s ↦
    (pendulumX f y α s - pendulumX f y 0 s - α * variationalX f y 0 s,
     pendulumV f y α s - pendulumV f y 0 s - α * variationalV f y 0 s)
  let r_rem' : ℝ → ℝ × ℝ := fun s ↦
    ((r_rem s).2,
     (-1 + variationalCoeff f (pendulumX f y 0 s)) * (r_rem s).1 -
       2 * α * (pendulumV f y α s - pendulumV f y 0 s) -
       (g_xf (pendulumX f y α s) - g_xf (pendulumX f y 0 s) +
         variationalCoeff f (pendulumX f y 0 s) * (pendulumX f y α s - pendulumX f y 0 s)))
  have hderiv_r : ∀ s ≥ 0, HasDerivAt r_rem (r_rem' s) s := by
    intro s hs0
    have hα_x : HasDerivAt (pendulumX f y α) (pendulumV f y α s) s := (hsol_α' s hs0).fst
    have h0_x : HasDerivAt (pendulumX f y 0) (pendulumV f y 0 s) s := (hsol_0' s hs0).fst
    have hXV_x : HasDerivAt (variationalX f y 0) (variationalV f y 0 s) s := (hsol_XV' s hs0).fst
    have hα_v : HasDerivAt (pendulumV f y α)
        (-2 * α * pendulumV f y α s - pendulumX f y α s * (1 + f (pendulumX f y α s))) s :=
      (hsol_α' s hs0).snd
    have h0_v : HasDerivAt (pendulumV f y 0)
        (-2 * 0 * pendulumV f y 0 s - pendulumX f y 0 s * (1 + f (pendulumX f y 0 s))) s :=
      (hsol_0' s hs0).snd
    have hXV_v : HasDerivAt (variationalV f y 0)
        (-2 * 0 * variationalV f y 0 s +
          (-1 + variationalCoeff f (pendulumX f y 0 s)) * variationalX f y 0 s -
          2 * pendulumV f y 0 s) s :=
      (hsol_XV' s hs0).snd
    have hd1 : HasDerivAt
        (fun τ ↦ pendulumX f y α τ - pendulumX f y 0 τ - α * variationalX f y 0 τ)
        ((r_rem s).2) s :=
      ((hα_x.sub h0_x).sub (hXV_x.const_mul α)).congr_deriv (by dsimp [r_rem])
    have hd2 : HasDerivAt
        (fun τ ↦ pendulumV f y α τ - pendulumV f y 0 τ - α * variationalV f y 0 τ)
        (r_rem' s).2 s :=
      ((hα_v.sub h0_v).sub (hXV_v.const_mul α)).congr_deriv (by dsimp [r_rem, r_rem', g_xf]; ring)
    exact hd1.prodMk hd2
  have hr_b := norm_le_gronwallBound_of_norm_deriv_right_le (f := r_rem) (f' := r_rem') (K := K_u)
    (δ := 0) (ε := B₂_u * α ^ 2) (a := 0) (b := T)
    (fun s hs ↦ (hderiv_r s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv_r s hs.1).hasDerivWithinAt)
    (by simp [r_rem, hx0_α, hx0_0, hv0_α, hv0_0, hX0, hV0])
    (fun s hs ↦ ?_) t ht
  · dsimp [gronwallBound] at hr_b
    split_ifs at hr_b with hK0
    · exact absurd hK0 hK_u_pos.ne'
    · rw [zero_mul, zero_add, sub_zero] at hr_b
      have hexp : Real.exp (K_u * t) - 1 ≤ Real.exp (K_u * T) - 1 := by
        linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_u_pos.le)]
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hr_b
      dsimp [C₂_u]
      calc |pendulumV f y α t - pendulumV f y 0 t - α * variationalV f y 0 t|
        _ ≤ ‖r_rem t‖ := le_max_right _ _
        _ ≤ B₂_u * α ^ 2 / K_u * (Real.exp (K_u * t) - 1) := hr_b
        _ = (B₂_u * (Real.exp (K_u * t) - 1) / K_u) * α ^ 2 := by ring
        _ ≤ (B₂_u * (Real.exp (K_u * T) - 1) / K_u) * α ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp hB₂_u_nn)
              hK_u_pos.le) (sq_nonneg _)
  dsimp [r_rem']; simp only [Prod.norm_def, Real.norm_eq_abs]
  have hes := he_b s (Ico_subset_Icc_self hs)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hes
  have hdv_b : |pendulumV f y α s - pendulumV f y 0 s| ≤ C₁_u * α := (le_max_right _ _).trans hes
  let u₀ := pendulumX f y 0 s
  let u₁ := pendulumX f y α s
  let φ : ℝ → ℝ := fun τ ↦ u₀ + τ * (u₁ - u₀)
  have hftc : g_xf u₁ - g_xf u₀ = ∫ τ in (0 : ℝ)..1, deriv g_xf (φ τ) * (u₁ - u₀) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ g_xf (φ τ))
      (fun τ _ ↦ (h_xf_d1.differentiableAt.hasDerivAt).comp τ
        (by simpa [φ] using ((hasDerivAt_id τ).mul_const (u₁ - u₀)).const_add u₀))
      (((h_xf_cinf.continuous_deriv le_top).comp (by fun_prop)).mul continuous_const
        |>.intervalIntegrable 0 1)
    simpa [φ] using h.symm
  have hconst_int : -variationalCoeff f u₀ * (u₁ - u₀) =
      ∫ _τ in (0 : ℝ)..1, deriv g_xf u₀ * (u₁ - u₀) := by
    have hdeq : deriv g_xf u₀ = -variationalCoeff f u₀ :=
      (hasDerivAt_mul_self_neg_variationalCoeff
        ((hf.1.differentiable (by simp)).differentiableAt)).deriv
    rw [hdeq, intervalIntegral.integral_const, smul_eq_mul]; ring
  have htay_g : |g_xf u₁ - g_xf u₀ + variationalCoeff f u₀ * (u₁ - u₀)| ≤ L₂ * (C₁_u * α) ^ 2 := by
    have heq : g_xf u₁ - g_xf u₀ + variationalCoeff f u₀ * (u₁ - u₀) =
        ∫ τ in (0 : ℝ)..1, (deriv g_xf (φ τ) - deriv g_xf u₀) * (u₁ - u₀) := by
      have : g_xf u₁ - g_xf u₀ + variationalCoeff f u₀ * (u₁ - u₀) =
          (g_xf u₁ - g_xf u₀) - (-variationalCoeff f u₀ * (u₁ - u₀)) := by ring
      rw [this, hftc, hconst_int, ← intervalIntegral.integral_sub]
      · apply integral_congr; intro τ _; ring
      · exact (((h_xf_cinf.continuous_deriv le_top).comp (by fun_prop)).mul continuous_const
          |>.intervalIntegrable 0 1)
      · exact continuous_const.intervalIntegrable 0 1
    rw [heq]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun τ ↦ (deriv g_xf (φ τ) - deriv g_xf u₀) * (u₁ - u₀))
      (C := L₂ * (C₁_u * α) ^ 2) fun τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at hτ
        have hφ_mem : φ τ ∈ Icc (-ε₀) ε₀ := by
          rw [mem_Icc]
          have hu₀ := abs_le.mp (hbound_0 s hs.1).1.le
          have hu₁ := abs_le.mp (hbound_α s hs.1).1.le
          have hφ_eq : φ τ = (1 - τ) * u₀ + τ * u₁ := by dsimp [φ]; ring
          rw [hφ_eq]; constructor <;> nlinarith [hτ.1, hτ.2]
        have hlip2 := h_dxf_lip.dist_le_mul (φ τ) hφ_mem u₀ (abs_le.mp (hbound_0 s hs.1).1.le)
        rw [Real.dist_eq, Real.dist_eq] at hlip2
        have hφ_sub : |φ τ - u₀| ≤ |u₁ - u₀| := by
          have : φ τ - u₀ = τ * (u₁ - u₀) := by dsimp [φ]; ring
          rw [this, abs_mul, abs_of_nonneg hτ.1.le]; nlinarith [abs_nonneg (u₁ - u₀), hτ.2]
        have hdu_b : |u₁ - u₀| ≤ C₁_u * α := (le_max_left _ _).trans hes
        rw [Real.norm_eq_abs, abs_mul]
        calc |deriv g_xf (φ τ) - deriv g_xf u₀| * |u₁ - u₀|
          _ ≤ (L₂ * |u₁ - u₀|) * |u₁ - u₀| :=
              mul_le_mul_of_nonneg_right
                (hlip2.trans (mul_le_mul_of_nonneg_left hφ_sub (le_max_right _ _))) (abs_nonneg _)
          _ = L₂ * |u₁ - u₀| ^ 2 := by ring
          _ ≤ L₂ * (C₁_u * α) ^ 2 := by gcongr
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hb
  have h1_le : |(r_rem s).1| ≤ max |(r_rem s).1| |(r_rem s).2| := le_max_left _ _
  have h2_le : |(r_rem s).2| ≤ max |(r_rem s).1| |(r_rem s).2| := le_max_right _ _
  have hL1_nn : 0 ≤ L₁ := le_max_right _ _
  have hL2_nn : 0 ≤ L₂ := le_max_right _ _
  have hC1_nn : 0 ≤ C₁_u := by
    have : 1 ≤ Real.exp (K_u * T) := Real.one_le_exp (by positivity)
    dsimp [C₁_u]; positivity
  refine max_le ?_ ?_
  · dsimp [K_u, B₂_u]; nlinarith [abs_nonneg (r_rem s).1, abs_nonneg (r_rem s).2, sq_nonneg α]
  · have ht1 := abs_sub ((-1 + variationalCoeff f (pendulumX f y 0 s)) * (r_rem s).1 -
      2 * α * (pendulumV f y α s - pendulumV f y 0 s))
      (g_xf (pendulumX f y α s) - g_xf (pendulumX f y 0 s) +
        variationalCoeff f (pendulumX f y 0 s) * (pendulumX f y α s - pendulumX f y 0 s))
    have ht2 := abs_sub ((-1 + variationalCoeff f (pendulumX f y 0 s)) * (r_rem s).1)
      (2 * α * (pendulumV f y α s - pendulumV f y 0 s))
    have h2a : |2 * α * (pendulumV f y α s - pendulumV f y 0 s)| =
        2 * α * |pendulumV f y α s - pendulumV f y 0 s| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hα0]
    rw [abs_mul (-1 + _) _, h2a] at ht2
    have hvc_le : |variationalCoeff f (pendulumX f y 0 s)| ≤ L₁ := by
      have hdeq : deriv g_xf (pendulumX f y 0 s) = -variationalCoeff f (pendulumX f y 0 s) :=
        (hasDerivAt_mul_self_neg_variationalCoeff
          ((hf.1.differentiable (by simp)).differentiableAt)).deriv
      have hb := hM₁ _ (abs_le.mp (hbound_0 s hs.1).1.le)
      dsimp only [Function.comp_apply] at hb
      rw [Real.norm_eq_abs, abs_abs, hdeq, abs_neg] at hb
      exact hb.trans (le_max_left _ _)
    have hc1 : |-1 + variationalCoeff f (pendulumX f y 0 s)| ≤ 1 + L₁ := by
      have := abs_add_le (-1 : ℝ) (variationalCoeff f (pendulumX f y 0 s))
      rw [abs_neg, abs_one] at this; linarith
    have hp1 : |-1 + variationalCoeff f (pendulumX f y 0 s)| * |(r_rem s).1| ≤
        (1 + L₁) * max |(r_rem s).1| |(r_rem s).2| :=
      mul_le_mul hc1 h1_le (abs_nonneg _) (by positivity)
    have hlin_v : 2 * α * |pendulumV f y α s - pendulumV f y 0 s| ≤ 2 * C₁_u * α ^ 2 := by
      calc 2 * α * |pendulumV f y α s - pendulumV f y 0 s|
        _ ≤ 2 * α * (C₁_u * α) := mul_le_mul_of_nonneg_left hdv_b (by positivity)
        _ = 2 * C₁_u * α ^ 2 := by ring
    have hsq_eq : L₂ * (C₁_u * α) ^ 2 = L₂ * C₁_u ^ 2 * α ^ 2 := by ring
    rw [hsq_eq] at htay_g
    have hmax_nn : 0 ≤ max |(r_rem s).1| |(r_rem s).2| := le_trans (abs_nonneg _) h1_le
    dsimp [K_u, B₂_u]; linarith

/-- For sufficiently small `0 < x₀ ≤ δ`, there exists a small positive damping `α₁ ∈ (0, 1)`
such that `oscillationTime f x₀ α₁ < oscillationTime f x₀ 0`. -/
private lemma exists_small_damping_oscillationTime_lt {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      ∃ α₁ ∈ Ioo (0 : ℝ) 1, oscillationTime f x₀ α₁ < oscillationTime f x₀ 0 := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_unif, hδ_unif, hunif⟩ := exists_uniform_halfOscillationTime_and_lower_bound hf
  obtain ⟨δ_dyn, hδ_dyn, hdyn_unif⟩ := oscillationTime_uniform_eq_add hf
  obtain ⟨δ_cτ, hδ_cτ, hcont_τ⟩ := continuousOn_halfOscillationTime hf
  obtain ⟨δ_ca, hδ_ca, hcont_amp⟩ := continuousOn_halfOscillationAmp hf
  obtain ⟨δ_mono, hδ_mono, hmono⟩ := halfOscillationTime_conservative_strictMono hf
  obtain ⟨δ_HL, hδ_HL, hHL_pos⟩ := variationalV_halfOscillationTime_pos hf
  obtain ⟨δ_cons, hδ_cons, hcons⟩ := oscillationTime_conservative_eq hf
  let δ : ℝ := min (min (min δ_stab δ_unif) (min δ_dyn δ_cτ))
    (min (min δ_ca δ_mono) (min δ_HL δ_cons))
  have hδ : 0 < δ :=
    lt_min (lt_min (lt_min hδ_stab hδ_unif) (lt_min hδ_dyn hδ_cτ))
      (lt_min (lt_min hδ_ca hδ_mono) (lt_min hδ_HL hδ_cons))
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  have hx₀_stab : x₀ ≤ δ_stab :=
    hx₀_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx₀_unif : x₀ ≤ δ_unif :=
    hx₀_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx₀_dyn : x₀ ≤ δ_dyn :=
    hx₀_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hx₀_cτ : x₀ ≤ δ_cτ :=
    hx₀_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hx₀_ca : x₀ ≤ δ_ca :=
    hx₀_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx₀_mono : x₀ ≤ δ_mono :=
    hx₀_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx₀_HL : x₀ ≤ δ_HL :=
    hx₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hx₀_cons : x₀ ≤ δ_cons :=
    hx₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub_y : Icc (x₀ / 2) x₀ ⊆ Ioc 0 δ_cτ := fun y hy ↦
    ⟨by linarith [hy.1], hy.2.trans hx₀_cτ⟩
  have hc_τ0 : ContinuousOn (fun y ↦ halfOscillationTime f y 0) (Icc (x₀ / 2) x₀) :=
    hcont_τ.comp (continuousOn_id.prodMk continuousOn_const)
      (fun y hy ↦ ⟨hsub_y hy, ⟨le_rfl, zero_lt_one⟩⟩)
  obtain ⟨y_max0, _, hy_max0⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x₀, right_mem_Icc.mpr (by linarith)⟩ hc_τ0
  let T_max : ℝ := max (halfOscillationTime f y_max0 0) 0 + 2
  have hT_max : 0 ≤ T_max := by dsimp [T_max]; positivity
  have hcont_var := variationalV_conservative_joint_continuousOn hf hε₀ hT_max hstab
  obtain ⟨C₂_u, _, htay_u⟩ := pendulumV_uniform_alpha_taylor hf hε₀ hT_max hstab
  obtain ⟨C_lip, hC_lip_nn, hlip⟩ := pendulum_joint_lipschitz hf hε₀ hT_max
  have hsub_vbox : Icc (x₀ / 2) x₀ ×ˢ Icc 0 T_max ⊆ Icc (-δ_stab) δ_stab ×ˢ Icc 0 T_max :=
    fun p hp ↦ ⟨⟨by linarith [hp.1.1], hp.1.2.trans hx₀_stab⟩, hp.2⟩
  have hpair_cont : ContinuousOn (fun y : ℝ ↦ (y, halfOscillationTime f y 0)) (Icc (x₀ / 2) x₀) :=
    continuousOn_id.prodMk hc_τ0
  have hc_Vfn : ContinuousOn (fun y ↦ variationalV f y 0 (halfOscillationTime f y 0))
      (Icc (x₀ / 2) x₀) := by
    have hmaps : MapsTo (fun y : ℝ ↦ (y, halfOscillationTime f y 0))
        (Icc (x₀ / 2) x₀) (Icc (x₀ / 2) x₀ ×ˢ Icc 0 T_max) := by
      intro y hy
      have hle_max : halfOscillationTime f y 0 ≤ halfOscillationTime f y_max0 0 := hy_max0 hy
      have hnn : 0 ≤ halfOscillationTime f y 0 :=
        (hunif y (by linarith only [hy.1, hx₀_pos]) (hy.2.trans hx₀_unif)
          0 le_rfl zero_lt_one).1.1.le
      exact ⟨hy, ⟨hnn, by
        dsimp [T_max]
        linarith only [hle_max, le_max_left (halfOscillationTime f y_max0 0) 0]⟩⟩
    simpa only [Function.comp_def] using (hcont_var.mono hsub_vbox).comp hpair_cont hmaps
  let D_fn : ℝ → ℝ := fun y ↦
    -pendulumX f y 0 (halfOscillationTime f y 0) *
      (1 + f (pendulumX f y 0 (halfOscillationTime f y 0)))
  have hamp_c : ContinuousOn (fun y ↦ halfOscillationAmp f y 0) (Icc (x₀ / 2) x₀) := by
    have hpair_a : ContinuousOn (fun y : ℝ ↦ (y, (0 : ℝ))) (Icc (x₀ / 2) x₀) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps_a : MapsTo (fun y : ℝ ↦ (y, (0 : ℝ)))
        (Icc (x₀ / 2) x₀) (Ioc 0 δ_ca ×ˢ Ico 0 1) :=
      fun y hy ↦ ⟨⟨by linarith only [hy.1, hx₀_pos], hy.2.trans hx₀_ca⟩, ⟨le_rfl, zero_lt_one⟩⟩
    simpa only [Function.comp_def] using hcont_amp.comp hpair_a hmaps_a
  have hD_cont : ContinuousOn D_fn (Icc (x₀ / 2) x₀) := by
    have hD_eq : D_fn = fun y ↦
        halfOscillationAmp f y 0 * (1 + f (-halfOscillationAmp f y 0)) := by
      ext y; simp only [D_fn, halfOscillationAmp_def, neg_neg]
    rw [hD_eq]
    exact hamp_c.mul (continuousOn_const.add (hf.1.continuous.comp_continuousOn hamp_c.neg))
  obtain ⟨y_minV, hy_minV_mem, hy_minV⟩ :=
    isCompact_Icc.exists_isMinOn ⟨x₀, right_mem_Icc.mpr (by linarith only [hx₀_pos])⟩ hc_Vfn
  obtain ⟨y_minD, hy_minD_mem, hy_minD⟩ :=
    isCompact_Icc.exists_isMinOn ⟨x₀, right_mem_Icc.mpr (by linarith only [hx₀_pos])⟩ hD_cont
  let m_V : ℝ := variationalV f y_minV 0 (halfOscillationTime f y_minV 0)
  let m_D : ℝ := D_fn y_minD
  have hm_V : 0 < m_V :=
    hHL_pos y_minV (by linarith only [hy_minV_mem.1, hx₀_pos]) (hy_minV_mem.2.trans hx₀_HL)
  have hm_D : 0 < m_D := by
    obtain ⟨his_d, hx_neg, _, _, _, _, _⟩ :=
      hunif y_minD (by linarith only [hy_minD_mem.1, hx₀_pos])
        (hy_minD_mem.2.trans hx₀_unif) 0 le_rfl zero_lt_one
    obtain ⟨_, _, _, hbound_d⟩ := hstab y_minD
      (by
        rw [abs_of_pos (by linarith only [hy_minD_mem.1, hx₀_pos])]
        exact hy_minD_mem.2.trans hx₀_stab)
      0 le_rfl
    dsimp [m_D, D_fn]
    exact mul_pos (neg_pos.mpr hx_neg) (hloc _ (hbound_d _ his_d.1.le).1.le).2.2.1
  let g : ℝ → ℝ := fun u ↦ u * (1 + f u)
  have hg_cont : Continuous g := continuous_id.mul (continuous_const.add hf.1.continuous)
  have hcont_x0 : ContinuousOn (fun p : ℝ × ℝ ↦ pendulumX f p.1 0 p.2)
      (Icc (x₀ / 2) x₀ ×ˢ Icc 0 T_max) := by
    rw [Metric.continuousOn_iff]
    intro p₀ hp₀ ε hε
    obtain ⟨_, _, hsol_p₀, hbound_p₀⟩ := hstab p₀.1
      (by rw [abs_of_pos (by linarith only [hp₀.1.1, hx₀_pos])]; exact hp₀.1.2.trans hx₀_stab)
      0 le_rfl
    let r := min (ε / (2 * (C_lip + 1))) (ε / (2 * (ε₀ + 1)))
    refine ⟨r, lt_min (by positivity) (by positivity), fun p hp hdist ↦ ?_⟩
    have hdy : |p.1 - p₀.1| < r :=
      lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
    have hdt : |p.2 - p₀.2| < r :=
      lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
    have h1 := (hlip p₀.1 p.1 0 0 le_rfl zero_le_one le_rfl zero_le_one
      (hstab p₀.1
        (by rw [abs_of_pos (by linarith only [hp₀.1.1, hx₀_pos])]; exact hp₀.1.2.trans hx₀_stab)
        0 le_rfl)
      (hstab p.1
        (by rw [abs_of_pos (by linarith only [hp.1.1, hx₀_pos])]; exact hp.1.2.trans hx₀_stab)
        0 le_rfl)
      p.2 hp.2).1
    rw [sub_self, abs_zero, add_zero] at h1
    have h2 : |pendulumX f p₀.1 0 p.2 - pendulumX f p₀.1 0 p₀.2| ≤ ε₀ * |p.2 - p₀.2| := by
      have hx_deriv0 : ∀ w ≥ 0, HasDerivAt (pendulumX f p₀.1 0) (pendulumV f p₀.1 0 w) w :=
        fun w hw ↦ (hsol_p₀ w hw).fst
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := pendulumX f p₀.1 0) (f' := pendulumV f p₀.1 0)
        (fun w (hw : 0 ≤ w) ↦ (hx_deriv0 w hw).hasDerivWithinAt)
        (fun w (hw : 0 ≤ w) ↦ by rw [Real.norm_eq_abs]; exact (hbound_p₀ w hw).2.le)
        (convex_Ici 0) hp₀.2.1 hp.2.1
      simpa only [Real.norm_eq_abs] using hmv
    have hb1 : C_lip * |p.1 - p₀.1| < ε / 2 := by
      have hr1 : r ≤ ε / (2 * (C_lip + 1)) := min_le_left _ _
      have hmul : r * (2 * (C_lip + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hr1
      nlinarith only [hmul, hdy, hC_lip_nn, abs_nonneg (p.1 - p₀.1)]
    have hb2 : ε₀ * |p.2 - p₀.2| < ε / 2 := by
      have hr2 : r ≤ ε / (2 * (ε₀ + 1)) := min_le_right _ _
      have hmul : r * (2 * (ε₀ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hr2
      nlinarith only [hmul, hdt, hε₀, abs_nonneg (p.2 - p₀.2)]
    rw [Real.dist_eq]
    have heq : pendulumX f p.1 0 p.2 - pendulumX f p₀.1 0 p₀.2 =
        (pendulumX f p.1 0 p.2 - pendulumX f p₀.1 0 p.2) +
          (pendulumX f p₀.1 0 p.2 - pendulumX f p₀.1 0 p₀.2) := by ring
    rw [heq]
    have htri := abs_add_le (pendulumX f p.1 0 p.2 - pendulumX f p₀.1 0 p.2)
      (pendulumX f p₀.1 0 p.2 - pendulumX f p₀.1 0 p₀.2)
    linarith only [htri, h1, h2, hb1, hb2]
  have huc_V : UniformContinuousOn (fun p : ℝ × ℝ ↦ variationalV f p.1 0 p.2)
      (Icc (x₀ / 2) x₀ ×ˢ Icc 0 T_max) :=
    isCompact_Icc.prod isCompact_Icc |>.uniformContinuousOn_of_continuous (hcont_var.mono hsub_vbox)
  have huc_D : UniformContinuousOn (fun p : ℝ × ℝ ↦ -g (pendulumX f p.1 0 p.2))
      (Icc (x₀ / 2) x₀ ×ˢ Icc 0 T_max) :=
    isCompact_Icc.prod isCompact_Icc |>.uniformContinuousOn_of_continuous
      ((hg_cont.comp_continuousOn hcont_x0).neg)
  have hsub_box : Icc (x₀ / 2) x₀ ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ Ioc 0 δ_cτ ×ˢ Ico 0 1 :=
    fun p hp ↦ ⟨⟨by linarith only [hp.1.1, hx₀_pos], hp.1.2.trans hx₀_cτ⟩,
      ⟨hp.2.1, by linarith only [hp.2.2]⟩⟩
  have huc_τ : UniformContinuousOn (fun p : ℝ × ℝ ↦ halfOscillationTime f p.1 p.2)
      (Icc (x₀ / 2) x₀ ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    isCompact_Icc.prod isCompact_Icc |>.uniformContinuousOn_of_continuous (hcont_τ.mono hsub_box)
  obtain ⟨η_V, hη_V, hη_V_spec⟩ := Metric.uniformContinuousOn_iff.mp huc_V (m_V / 4) (by positivity)
  obtain ⟨η_D, hη_D, hη_D_spec⟩ := Metric.uniformContinuousOn_iff.mp huc_D (m_D / 2) (by positivity)
  let η_t : ℝ := min 1 (min η_V η_D)
  have hη_t : 0 < η_t := lt_min zero_lt_one (lt_min hη_V hη_D)
  obtain ⟨α_a, hα_a, hα_a_spec⟩ := Metric.uniformContinuousOn_iff.mp huc_τ η_t hη_t
  have hamp_at0 : Tendsto (fun α : ℝ ↦ halfOscillationAmp f x₀ α)
      (nhdsWithin 0 (Ioi 0)) (nhds x₀) := by
    have h0_eq : halfOscillationAmp f x₀ 0 = x₀ := (hcons x₀ hx₀_pos hx₀_cons).1
    have hmem0 : (x₀, (0 : ℝ)) ∈ Ioc 0 δ_ca ×ˢ Ico 0 1 :=
      ⟨⟨hx₀_pos, hx₀_ca⟩, ⟨le_rfl, zero_lt_one⟩⟩
    have hc := hcont_amp (x₀, 0) hmem0
    have hct := hc.tendsto
    dsimp only at hct
    rw [h0_eq] at hct
    have hmap : Tendsto (fun α : ℝ ↦ (x₀, α)) (nhdsWithin 0 (Ioi 0))
        (nhdsWithin (x₀, 0) (Ioc 0 δ_ca ×ˢ Ico 0 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
      exact ⟨⟨hx₀_pos, hx₀_ca⟩, ⟨hα.1.le, hα.2⟩⟩
    exact hct.comp hmap
  have hev_amp : ∀ᶠ α in nhdsWithin 0 (Ioi 0), x₀ / 2 < halfOscillationAmp f x₀ α :=
    hamp_at0 (Ioi_mem_nhds (by linarith only [hx₀_pos]))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_amp
  obtain ⟨α_b, hα_b, hα_b_spec⟩ := hev_amp
  let α₁ : ℝ := min (min (min (α_a / 2) (α_b / 2)) (1 / 2)) (m_V / (4 * (C₂_u + 1)))
  have hα₁_pos : 0 < α₁ :=
    lt_min (lt_min (lt_min (half_pos hα_a) (half_pos hα_b)) (by norm_num)) (by positivity)
  have hα₁_lt1 : α₁ < 1 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hα₁_half : α₁ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hamp_α₁_ge : x₀ / 2 ≤ halfOscillationAmp f x₀ α₁ := by
    have hdist : dist α₁ 0 < α_b := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα₁_pos]
      exact ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt
        (half_lt_self hα_b)
    exact (hα_b_spec hdist hα₁_pos).le
  have hamp_α₁_lt : halfOscillationAmp f x₀ α₁ < x₀ :=
    (hunif x₀ hx₀_pos hx₀_unif α₁ hα₁_pos.le hα₁_lt1).2.2.2.2.1 hα₁_pos
  have hτ_dec_unif : ∀ y ∈ Icc (x₀ / 2) x₀,
      halfOscillationTime f y α₁ < halfOscillationTime f y 0 := by
    intro y hy
    obtain ⟨his_0, _, _, _, _, _, _⟩ :=
      hunif y (by linarith only [hy.1, hx₀_pos]) (hy.2.trans hx₀_unif) 0 le_rfl zero_lt_one
    obtain ⟨his_1, _, _, _, _, _, _⟩ :=
      hunif y (by linarith only [hy.1, hx₀_pos]) (hy.2.trans hx₀_unif) α₁ hα₁_pos.le hα₁_lt1
    have hy_stab : |y| ≤ δ_stab := by
      rw [abs_of_pos (by linarith only [hy.1, hx₀_pos])]; exact hy.2.trans hx₀_stab
    obtain ⟨_, _, hsol_y0, _⟩ := hstab y hy_stab 0 le_rfl
    set τ₀ := halfOscillationTime f y 0
    set τ₁ := halfOscillationTime f y α₁
    have hτ₀_mem : τ₀ ∈ Icc 0 T_max := by
      have hle_max : τ₀ ≤ halfOscillationTime f y_max0 0 := hy_max0 hy
      exact ⟨his_0.1.le, by
        dsimp [T_max]
        linarith only [hle_max, le_max_left (halfOscillationTime f y_max0 0) 0]⟩
    have hτ_diff_lt : |τ₁ - τ₀| < η_t := by
      have hp0 : (y, (0 : ℝ)) ∈ Icc (x₀ / 2) x₀ ×ˢ Icc (0 : ℝ) (1 / 2) :=
        ⟨hy, ⟨le_rfl, by norm_num⟩⟩
      have hp1 : (y, α₁) ∈ Icc (x₀ / 2) x₀ ×ˢ Icc (0 : ℝ) (1 / 2) :=
        ⟨hy, ⟨hα₁_pos.le, hα₁_half⟩⟩
      have hdist : dist (y, α₁) (y, 0) < α_a := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
          abs_of_pos hα₁_pos, max_eq_right hα₁_pos.le]
        exact ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt
          (half_lt_self hα_a)
      simpa only [Real.dist_eq] using hα_a_spec (y, α₁) hp1 (y, 0) hp0 hdist
    have hτ₁_mem : τ₁ ∈ Icc 0 T_max := by
      have hlt1 : |τ₁ - τ₀| < 1 := hτ_diff_lt.trans_le (min_le_left _ _)
      have hdiff1 := (abs_lt.mp hlt1).2
      have hle_max : τ₀ ≤ halfOscillationTime f y_max0 0 := hy_max0 hy
      exact ⟨his_1.1.le, by
        dsimp [T_max]
        linarith only [hle_max, le_max_left (halfOscillationTime f y_max0 0) 0, hdiff1]⟩
    have hv_deriv0 : ∀ s ≥ 0, HasDerivAt (pendulumV f y 0)
        (-2 * 0 * pendulumV f y 0 s - pendulumX f y 0 s * (1 + f (pendulumX f y 0 s))) s :=
      fun s hs0 ↦ (hsol_y0 s hs0).snd
    have hv_deriv : ∀ s ≥ 0, HasDerivAt (pendulumV f y 0) (-g (pendulumX f y 0 s)) s :=
      fun s hs0 ↦ (hv_deriv0 s hs0).congr_deriv (by dsimp [g]; ring)
    have hex_ξ : ∃ ξ ∈ Icc (min τ₀ τ₁) (max τ₀ τ₁),
        pendulumV f y 0 τ₁ - pendulumV f y 0 τ₀ = (-g (pendulumX f y 0 ξ)) * (τ₁ - τ₀) := by
      rcases lt_trichotomy τ₀ τ₁ with hlt | heq | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (pendulumV f y 0)
          (fun s ↦ -g (pendulumX f y 0 s)) hlt
          (fun s hs ↦ (hv_deriv s (his_0.1.le.trans hs.1)).continuousAt.continuousWithinAt)
          (fun s hs ↦ hv_deriv s (his_0.1.le.trans hs.1.le))
        exact ⟨ξ, Ioo_subset_Icc_self hξ_oo, (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm⟩
      · exact ⟨τ₀, ⟨min_le_left _ _, le_max_left _ _⟩, by rw [heq]; simp⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]
        obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (pendulumV f y 0)
          (fun s ↦ -g (pendulumX f y 0 s)) hgt
          (fun s hs ↦ (hv_deriv s (his_1.1.le.trans hs.1)).continuousAt.continuousWithinAt)
          (fun s hs ↦ hv_deriv s (his_1.1.le.trans hs.1.le))
        refine ⟨ξ, Ioo_subset_Icc_self hξ_oo, ?_⟩
        have h1 := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hξ_eq.symm
        linarith only [h1]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hex_ξ
    have hξ_T : ξ ∈ Icc 0 T_max :=
      ⟨(le_min hτ₀_mem.1 hτ₁_mem.1).trans hξ_mem.1, hξ_mem.2.trans (max_le hτ₀_mem.2 hτ₁_mem.2)⟩
    have hξ_dist : |ξ - τ₀| < η_D := by
      have habs_le : |ξ - τ₀| ≤ |τ₁ - τ₀| := by
        rcases le_total τ₀ τ₁ with hle | hle
        · have h1 := hξ_mem.1; have h2 := hξ_mem.2
          rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
          rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith only [h2]
        · have h1 := hξ_mem.1; have h2 := hξ_mem.2
          rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
          rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith only [h1]
      exact habs_le.trans_lt (hτ_diff_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hD_ξ_ge : m_D / 2 ≤ -g (pendulumX f y 0 ξ) := by
      have hdist : dist (y, ξ) (y, τ₀) < η_D := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_right (abs_nonneg _)]
        exact hξ_dist
      have hc := hη_D_spec (y, ξ) ⟨hy, hξ_T⟩ (y, τ₀) ⟨hy, hτ₀_mem⟩ hdist
      rw [Real.dist_eq] at hc
      have hD_y : m_D ≤ -g (pendulumX f y 0 τ₀) := by
        have h1 := hy_minD hy
        dsimp [m_D, D_fn, g] at h1 ⊢
        linarith only [h1]
      have hlt := (abs_lt.mp hc).1
      linarith only [hD_y, hlt]
    have hV_τ₁_ge : (3 / 4 : ℝ) * m_V ≤ variationalV f y 0 τ₁ := by
      have hdist : dist (y, τ₁) (y, τ₀) < η_V := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_right (abs_nonneg _)]
        exact hτ_diff_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hc := hη_V_spec (y, τ₁) ⟨hy, hτ₁_mem⟩ (y, τ₀) ⟨hy, hτ₀_mem⟩ hdist
      rw [Real.dist_eq] at hc
      have hV_y : m_V ≤ variationalV f y 0 τ₀ := hy_minV hy
      have hlt := (abs_lt.mp hc).1
      linarith only [hV_y, hlt]
    have htay := htay_u y hy_stab α₁ hα₁_pos.le hα₁_half τ₁ hτ₁_mem
    have hC₂_b : C₂_u * α₁ ≤ m_V / 4 := by
      have hb : α₁ ≤ m_V / (4 * (C₂_u + 1)) := min_le_right _ _
      have hmul : α₁ * (4 * (C₂_u + 1)) ≤ m_V := (le_div_iff₀ (by positivity)).mp hb
      nlinarith only [hmul, hα₁_pos]
    have hrem_lo : -(m_V / 4 * α₁) ≤ pendulumV f y α₁ τ₁ - pendulumV f y 0 τ₁ -
        α₁ * variationalV f y 0 τ₁ := by
      have hlo := (abs_le.mp htay).1
      have hsq : C₂_u * α₁ ^ 2 ≤ m_V / 4 * α₁ := by
        calc C₂_u * α₁ ^ 2 = (C₂_u * α₁) * α₁ := by ring
          _ ≤ (m_V / 4) * α₁ := mul_le_mul_of_nonneg_right hC₂_b hα₁_pos.le
      linarith only [hlo, hsq]
    have hv_zero : pendulumV f y α₁ τ₁ - pendulumV f y 0 τ₀ = 0 := by
      rw [his_1.2.1, his_0.2.1, sub_self]
    have hsum_eq : (pendulumV f y α₁ τ₁ - pendulumV f y 0 τ₁ - α₁ * variationalV f y 0 τ₁) +
        α₁ * variationalV f y 0 τ₁ + (-g (pendulumX f y 0 ξ)) * (τ₁ - τ₀) = 0 := by
      linarith only [hξ_eq, hv_zero]
    have hpos_v : 0 < (m_V / 2) * α₁ := by positivity
    have hprod_neg : (-g (pendulumX f y 0 ξ)) * (τ₁ - τ₀) < 0 := by
      nlinarith only [hsum_eq, hrem_lo, hV_τ₁_ge, hα₁_pos, hm_V]
    by_contra hge; push Not at hge
    have hnonneg : 0 ≤ (-g (pendulumX f y 0 ξ)) * (τ₁ - τ₀) :=
      mul_nonneg (by linarith only [hm_D, hD_ξ_ge]) (sub_nonneg.mpr hge)
    linarith only [hprod_neg, hnonneg]
  refine ⟨α₁, ⟨hα₁_pos, hα₁_lt1⟩, ?_⟩
  have h1 := hτ_dec_unif x₀ ⟨by linarith only [hx₀_pos], le_rfl⟩
  have h2 := hτ_dec_unif (halfOscillationAmp f x₀ α₁) ⟨hamp_α₁_ge, hamp_α₁_lt.le⟩
  have h3 : halfOscillationTime f (halfOscillationAmp f x₀ α₁) 0 <
      halfOscillationTime f x₀ 0 :=
    hmono ⟨by linarith only [hx₀_pos, hamp_α₁_ge], hamp_α₁_lt.le.trans hx₀_mono⟩
      ⟨hx₀_pos, hx₀_mono⟩ hamp_α₁_lt
  have hcons_x₀ := (hcons x₀ hx₀_pos hx₀_cons).2
  have hdyn_α₁ := (hdyn_unif x₀ hx₀_pos hx₀_dyn α₁ hα₁_pos.le hα₁_lt1).1
  rw [hdyn_α₁, hcons_x₀]
  linarith only [h1, h2, h3]

/-- Pure 1D real-analysis lemma: a function `τ` continuous on `[0, b]` for every `b ∈ (0, 1)`,
strictly smaller at some `α₁ ∈ (0, 1)` than at `0`, strictly positive on `(0, 1)`, and diverging
to `+∞` as `α → 1⁻` attains a positive interior minimum on `(0, 1)`. -/
private lemma exists_interior_isMinOn_Ico_one {τ : ℝ → ℝ}
    (hcont : ∀ b ∈ Ioo (0 : ℝ) 1, ContinuousOn τ (Icc 0 b))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_lt1 : α₁ < 1) (hα₁_lt0 : τ α₁ < τ 0)
    (hlim : Filter.Tendsto τ (nhdsWithin 1 (Iio 1)) Filter.atTop)
    (hpos : ∀ α ∈ Ioo (0 : ℝ) 1, 0 < τ α) :
    ∃ α_min ∈ Ioo (0 : ℝ) 1, 0 < τ α_min ∧ ∀ α ∈ Ico (0 : ℝ) 1, τ α_min ≤ τ α := by
  have hlim_ev := (tendsto_atTop.mp hlim) (τ 0 + 1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim_ev
  obtain ⟨r_top, hr_top, hr_top_spec⟩ := hlim_ev
  let α₂ : ℝ := max ((α₁ + 1) / 2) (1 - r_top / 2)
  have hα₁_lt_α₂ : α₁ < α₂ := lt_of_lt_of_le (by linarith only [hα₁_lt1]) (le_max_left _ _)
  have hα₂_lt1 : α₂ < 1 := max_lt (by linarith only [hα₁_lt1]) (by linarith only [hr_top])
  have htail_gt : ∀ α ∈ Ico α₂ 1, τ 0 < τ α := by
    intro α hα
    have hdist : dist α 1 < r_top := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hα.2)]
      have hge : 1 - r_top / 2 ≤ α := (le_max_right _ _).trans hα.1
      linarith only [hge, hr_top]
    have h1 := hr_top_spec hdist hα.2
    linarith only [h1]
  have hα₂_mem : α₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hα₁_pos hα₁_lt_α₂, hα₂_lt1⟩
  obtain ⟨α_min, hα_min_mem, hα_min_isMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hα₂_mem.1.le⟩ (hcont α₂ hα₂_mem)
  have hα₁_mem : α₁ ∈ Icc 0 α₂ := ⟨hα₁_pos.le, hα₁_lt_α₂.le⟩
  have hmin_lt_0 : τ α_min < τ 0 := (hα_min_isMin hα₁_mem).trans_lt hα₁_lt0
  have hα_min_pos : 0 < α_min := by
    rcases eq_or_lt_of_le hα_min_mem.1 with heq | hpos0
    · rw [← heq] at hmin_lt_0
      exact absurd hmin_lt_0 (lt_irrefl _)
    · exact hpos0
  have hα_min_lt1 : α_min < 1 := hα_min_mem.2.trans_lt hα₂_lt1
  have hα_min_oo : α_min ∈ Ioo (0 : ℝ) 1 := ⟨hα_min_pos, hα_min_lt1⟩
  refine ⟨α_min, hα_min_oo, hpos α_min hα_min_oo, fun α hα ↦ ?_⟩
  rcases le_or_gt α α₂ with hle | hgt
  · exact hα_min_isMin ⟨hα.1, hle⟩
  · exact hmin_lt_0.le.trans (htail_gt α ⟨hgt.le, hα.2⟩).le

/-- Main Theorem (`thm:main`, `main.tex` lines 311–346): for a softening restoring force
`HasSofteningRestoringForce f a`, there exists `δ > 0` such that for every fixed initial amplitude
`0 < x₀ ≤ δ`, the oscillation time `α ↦ τ(x₀, α)` tends to `+∞` as `α → 1⁻` and attains a
positive interior minimum on `(0, 1)`. -/
theorem exists_positive_min_oscillationTime {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      Filter.Tendsto (fun α ↦ oscillationTime f x₀ α) (nhdsWithin 1 (Iio 1)) Filter.atTop ∧
      ∃ α_min ∈ Ioo (0 : ℝ) 1,
        0 < oscillationTime f x₀ α_min ∧
        ∀ α ∈ Ico (0 : ℝ) 1, oscillationTime f x₀ α_min ≤ oscillationTime f x₀ α := by
  obtain ⟨δ_dec, hδ_dec, hdec⟩ := exists_small_damping_oscillationTime_lt hf
  obtain ⟨δ_lb, hδ_lb, hlb_unif⟩ := oscillationTime_uniform_lower_bound hf
  obtain ⟨δ_lim, hδ_lim, hlim_top⟩ := tendsto_oscillationTime_atTop hf
  obtain ⟨δ_co, hδ_co, hcont_osc⟩ := continuousOn_oscillationTime_alpha hf
  let δ : ℝ := min (min δ_dec δ_lb) (min δ_lim δ_co)
  have hδ : 0 < δ := lt_min (lt_min hδ_dec hδ_lb) (lt_min hδ_lim hδ_co)
  have hδ_dec_le : δ ≤ δ_dec := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lb_le : δ ≤ δ_lb := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lim_le : δ ≤ δ_lim := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_co_le : δ ≤ δ_co := (min_le_right _ _).trans (min_le_right _ _)
  clear_value δ
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  have hx₀_dec : x₀ ≤ δ_dec := hx₀_le.trans hδ_dec_le
  have hx₀_lb : x₀ ≤ δ_lb := hx₀_le.trans hδ_lb_le
  have hx₀_lim : x₀ ≤ δ_lim := hx₀_le.trans hδ_lim_le
  have hx₀_co : x₀ ≤ δ_co := hx₀_le.trans hδ_co_le
  obtain ⟨α₁, ⟨hα₁_pos, hα₁_lt1⟩, hosc_lt⟩ := hdec x₀ hx₀_pos hx₀_dec
  refine ⟨hlim_top x₀ hx₀_pos hx₀_lim,
    exists_interior_isMinOn_Ico_one
      (fun b hb ↦ hcont_osc x₀ hx₀_pos hx₀_co b hb.2)
      hα₁_pos hα₁_lt1 hosc_lt (hlim_top x₀ hx₀_pos hx₀_lim) fun α hα ↦ ?_⟩
  have hgt_lb := hlb_unif x₀ hx₀_pos hx₀_lb α hα.1.le hα.2
  have h2pi_pos : 0 < 2 * Real.pi / Real.sqrt (1 - α ^ 2) := by
    refine div_pos (by positivity) (Real.sqrt_pos.mpr ?_)
    nlinarith only [hα.1, hα.2]
  exact lt_trans h2pi_pos hgt_lb

/-- Section 4 concrete model: for the mathematical pendulum `mathPendulumRestoringForce`
(`f(x) = sin x / x - 1` for `x ≠ 0`, `f(0) = 0`, softening coefficient `a = 1 / 6`), for every
sufficiently small initial amplitude `0 < x₀ ≤ δ`, `α ↦ τ(x₀, α)` diverges as `α → 1⁻` and
attains a positive interior minimum on `(0, 1)`. -/
theorem exists_positive_min_oscillationTime_mathPendulum :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      Filter.Tendsto (fun α ↦ oscillationTime mathPendulumRestoringForce x₀ α)
        (nhdsWithin 1 (Iio 1)) Filter.atTop ∧
      ∃ α_min ∈ Ioo (0 : ℝ) 1,
        0 < oscillationTime mathPendulumRestoringForce x₀ α_min ∧
        ∀ α ∈ Ico (0 : ℝ) 1,
          oscillationTime mathPendulumRestoringForce x₀ α_min ≤
            oscillationTime mathPendulumRestoringForce x₀ α :=
  exists_positive_min_oscillationTime hasSofteningRestoringForce_mathPendulum

/-- Section 4 concrete model: for the softening Duffing oscillator `duffingRestoringForce a`
(`f(x) = -a * x ^ 2` with `a > 0`), for every sufficiently small initial amplitude `0 < x₀ ≤ δ`,
`α ↦ τ(x₀, α)` diverges as `α → 1⁻` and attains a positive interior minimum on `(0, 1)`. -/
theorem exists_positive_min_oscillationTime_duffing {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      Filter.Tendsto (fun α ↦ oscillationTime (duffingRestoringForce a) x₀ α)
        (nhdsWithin 1 (Iio 1)) Filter.atTop ∧
      ∃ α_min ∈ Ioo (0 : ℝ) 1,
        0 < oscillationTime (duffingRestoringForce a) x₀ α_min ∧
        ∀ α ∈ Ico (0 : ℝ) 1,
          oscillationTime (duffingRestoringForce a) x₀ α_min ≤
            oscillationTime (duffingRestoringForce a) x₀ α :=
  exists_positive_min_oscillationTime (hasSofteningRestoringForce_duffing ha)

end

end Papers.arxiv_2101_09400
