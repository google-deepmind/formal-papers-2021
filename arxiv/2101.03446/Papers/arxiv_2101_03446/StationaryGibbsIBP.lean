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

public import Papers.arxiv_2101_03446.StationaryGibbsPrep

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Phase-Space Integration by Parts Against the Stationary Gibbs Density

Establishes the three slicewise Gaussian/Gibbs integration-by-parts identities on `Euc2 d` for
bounded `C^2` test functions `φ` against `exp(-uldHamiltonian u g z)` (`integral_euc2_ibp_x`,
`integral_euc2_ibp_vx`, `integral_euc2_ibp_v_lap`), combined in `integral_euc2_ibp_x_and_v`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section GibbsIBPHelpers

private lemma hasDerivAt_line_v {n : ℕ} (x y₀ eⱼ : Euc (n + 1)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ vec2 x (y₀ + s • eⱼ)) (vec2 0 eⱼ) r := by
  have heq : (fun s : ℝ ↦ vec2 x (y₀ + s • eⱼ)) = fun s ↦ vec2 x y₀ + s • vec2 0 eⱼ :=
    funext fun s ↦ by apply vec2_ext <;> simp
  rw [heq]
  simpa using ((hasDerivAt_id r).smul_const (vec2 0 eⱼ)).const_add (vec2 x y₀)

private lemma hasDerivAt_exp_neg_ham_v {n : ℕ} {u : ℝ} (hu : 0 < u) (g : Euc (n + 1) → ℝ)
    {x y₀ eⱼ : Euc (n + 1)} (heⱼ : ‖eⱼ‖ = 1) (hy₀_orth : ⟪y₀, eⱼ⟫_ℝ = 0) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-uldHamiltonian u g (vec2 x (y₀ + s • eⱼ))))
      (-(r / u) * Real.exp (-uldHamiltonian u g (vec2 x (y₀ + r • eⱼ)))) r := by
  have hnorm : ∀ s : ℝ, ‖y₀ + s • eⱼ‖ ^ 2 = ‖y₀‖ ^ 2 + s ^ 2 := fun s ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, hy₀_orth, mul_zero, mul_zero, add_zero,
      norm_smul, heⱼ, mul_one, Real.norm_eq_abs, sq_abs]
  have hd_quad : HasDerivAt (fun s : ℝ ↦ -((2 * u)⁻¹ * (‖y₀‖ ^ 2 + s ^ 2))) (-(r / u)) r := by
    have h1 := (((hasDerivAt_pow 2 r).const_add (‖y₀‖ ^ 2)).const_mul (2 * u)⁻¹).neg
    refine h1.congr_deriv ?_
    field_simp [hu.ne']
    ring
  have heq : (fun s : ℝ ↦ Real.exp (-uldHamiltonian u g (vec2 x (y₀ + s • eⱼ)))) =
      fun s ↦ Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * (‖y₀‖ ^ 2 + s ^ 2))) := by
    ext s
    simp only [uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add, hnorm s]
  rw [heq]
  have hmul := (hd_quad.exp).const_mul (Real.exp (-g x))
  refine hmul.congr_deriv ?_
  rw [uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add, hnorm r]
  ring

private lemma ham_exp_split_v {n : ℕ} (u : ℝ) (g : Euc (n + 1) → ℝ)
    (x y₀ eⱼ : Euc (n + 1)) (r : ℝ) :
    Real.exp (-uldHamiltonian u g (vec2 x (y₀ + r • eⱼ))) =
      Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2)) := by
  rw [uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]

lemma integral_euc2_ibp_x {d : ℕ} {m M u : ℝ} {g : Euc d → ℝ}
    (hu : 0 < u) (hg : HasC1ULDBounds m M g) (C : ℝ) (hC : 0 ≤ C)
    {φ : Euc2 d → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_bd : ∀ z, |φ z| ≤ C) (hφ_d1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    ∀ i : Fin d,
      ∫ z : Euc2 d, z 1 i * fderiv ℝ φ z (vec2 (EuclideanSpace.single i 1) 0) *
          Real.exp (-uldHamiltonian u g z) =
        ∫ z : Euc2 d, φ z * (z 1 i * gradient g (z 0) i) *
          Real.exp (-uldHamiltonian u g z) := by
  rcases d with _ | n
  · exact fun i ↦ Fin.elim0 i
  intro i
  have hgrad_cont : Continuous (gradient g) := hg.lipschitzWith_gradient.continuous
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_c2.of_le one_le_two
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv one_ne_zero
  have hM : 0 ≤ M := hg.hM
  have hzn_le : ∀ z : Euc2 (n + 1), ‖z‖ ≤ 1 + ‖z‖ ^ 2 := fun z ↦ by
    nlinarith [sq_nonneg (‖z‖ - 1)]
  let eᵢ : Euc (n + 1) := EuclideanSpace.single i 1
  have heᵢ : ‖eᵢ‖ = 1 := by simp [eᵢ]
  have hvec_x : ‖vec2 eᵢ (0 : Euc (n + 1))‖ = 1 := by
    rw [norm_vec2_eq, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _), heᵢ]
  have hp0 : Continuous (fun z : Euc2 (n + 1) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc (n + 1)) 0
  have hp1 : Continuous (fun z : Euc2 (n + 1) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc (n + 1)) 1
  have hF₁_c : Continuous fun z : Euc2 (n + 1) ↦ z 1 i * fderiv ℝ φ z (vec2 eᵢ 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).comp hp1).mul
      (hfd_cont.clm_apply (continuous_const (y := vec2 eᵢ (0 : Euc (n + 1)))))
  have hF₂_c : Continuous fun z : Euc2 (n + 1) ↦ φ z * (z 1 i * gradient g (z 0) i) :=
    hφ_c1.continuous.mul (((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).comp hp1).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).comp (hgrad_cont.comp hp0)))
  have hlhs := decomp_euc2_slice_x hu hg (B := C) hC hF₁_c
    (fun z ↦ by
      have h1 : |z 1 i| ≤ ‖z‖ :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 1) i : |z 1 i| ≤ ‖z 1‖).trans
          (norm_snd_le_vec2 z)
      have h2 : |fderiv ℝ φ z (vec2 eᵢ 0)| ≤ C := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ φ z).le_opNorm _).trans (by rw [hvec_x, mul_one]; exact hφ_d1 z)
      rw [abs_mul]
      calc |z 1 i| * |fderiv ℝ φ z (vec2 eᵢ 0)| ≤ ‖z‖ * C :=
            mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg z)
        _ ≤ C * (1 + ‖z‖ ^ 2) := by nlinarith [hzn_le z]) i
  have hrhs := decomp_euc2_slice_x hu hg (B := C * (‖gradient g 0‖ + M + 1)) (by positivity) hF₂_c
    (fun z ↦ by
      have h1 : |z 1 i| ≤ ‖z‖ :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 1) i : |z 1 i| ≤ ‖z 1‖).trans
          (norm_snd_le_vec2 z)
      have h2 : |gradient g (z 0) i| ≤ ‖gradient g 0‖ + M * ‖z‖ := by
        have hsub : |gradient g (z 0) i| ≤ ‖gradient g (z 0)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient g (z 0)) i
        have hlin := hg.norm_gradient_le_linear (z 0)
        nlinarith [norm_fst_le_vec2 z]
      rw [abs_mul, abs_mul]
      have hp : |z 1 i| * |gradient g (z 0) i| ≤ (‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2) := by
        have h12 : |z 1 i| * |gradient g (z 0) i| ≤ ‖z‖ * (‖gradient g 0‖ + M * ‖z‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg z)
        have h3 : ‖z‖ * (‖gradient g 0‖ + M * ‖z‖) ≤
            (‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2) := by
          nlinarith [hzn_le z, sq_nonneg ‖z‖, norm_nonneg (gradient g 0)]
        exact h12.trans h3
      calc |φ z| * (|z 1 i| * |gradient g (z 0) i|)
          ≤ C * ((‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2)) :=
            mul_le_mul (hφ_bd z) hp (by positivity) hC
        _ = C * (‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2) := by ring) i
  have hH_cont : Continuous (uldHamiltonian u g) := by
    rw [show uldHamiltonian u g = fun z ↦ g (z 0) + (2 * u)⁻¹ * ‖z 1‖ ^ 2 from
      funext (uldHamiltonian_def u g)]
    exact (hg.contDiff.continuous.comp hp0).add (continuous_const.mul (hp1.norm.pow 2))
  rw [hlhs, hrhs]
  refine integral_congr_ae (.of_forall fun v ↦ integral_congr_ae (.of_forall fun x₀ ↦ ?_))
  let y₀ : Euc (n + 1) := WithLp.toLp 2 (i.insertNth 0 x₀)
  have hy₀_orth : ⟪y₀, eᵢ⟫_ℝ = 0 := by simp [y₀, eᵢ, EuclideanSpace.inner_single_right]
  let u₁ : ℝ → ℝ := fun r ↦ v i * φ (vec2 (y₀ + r • eᵢ) v)
  let u₁' : ℝ → ℝ := fun r ↦ v i * fderiv ℝ φ (vec2 (y₀ + r • eᵢ) v) (vec2 eᵢ 0)
  let v₁ : ℝ → ℝ := fun r ↦ Real.exp (-uldHamiltonian u g (vec2 (y₀ + r • eᵢ) v))
  let v₁' : ℝ → ℝ := fun r ↦ -gradient g (y₀ + r • eᵢ) i * v₁ r
  have hline_cont : Continuous (fun r : ℝ ↦ vec2 (y₀ + r • eᵢ) v) :=
    continuous_vec2.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
  have hu₁_cont : Continuous u₁ := continuous_const.mul (hφ_c1.continuous.comp hline_cont)
  have hu₁'_cont : Continuous u₁' :=
    continuous_const.mul ((hfd_cont.comp hline_cont).clm_apply continuous_const)
  have hv₁_cont : Continuous v₁ := Real.continuous_exp.comp (hH_cont.comp hline_cont).neg
  have hv₁'_cont : Continuous v₁' :=
    (continuous_neg.comp ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).comp
      (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))))).mul hv₁_cont
  have hline : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ vec2 (y₀ + s • eᵢ) v) (vec2 eᵢ 0) r := fun r ↦ by
    have heq : (fun s : ℝ ↦ vec2 (y₀ + s • eᵢ) v) = fun s ↦ vec2 y₀ v + s • vec2 eᵢ 0 :=
      funext fun s ↦ by apply vec2_ext <;> simp
    rw [heq]
    simpa using ((hasDerivAt_id r).smul_const (vec2 eᵢ 0)).const_add (vec2 y₀ v)
  have hu₁ : ∀ r : ℝ, HasDerivAt u₁ (u₁' r) r := fun r ↦
    ((hφ_c1.differentiable one_ne_zero (vec2 (y₀ + r • eᵢ) v)).hasFDerivAt.comp_hasDerivAt r
      (hline r)).const_mul (v i)
  have hv₁ : ∀ r : ℝ, HasDerivAt v₁ (v₁' r) r := fun r ↦ by
    have hg_d : HasDerivAt (fun s : ℝ ↦ g (y₀ + s • eᵢ)) (gradient g (y₀ + r • eᵢ) i) r := by
      have hl : HasDerivAt (fun s : ℝ ↦ y₀ + s • eᵢ) eᵢ r := by
        simpa using ((hasDerivAt_id r).smul_const eᵢ).const_add y₀
      have hcomp := (hg.hasFDerivAt_gradient (y₀ + r • eᵢ)).comp_hasDerivAt r hl
      rw [innerSL_apply_apply] at hcomp
      have hgr : ⟪gradient g (y₀ + r • eᵢ), eᵢ⟫_ℝ = gradient g (y₀ + r • eᵢ) i := by
        dsimp only [eᵢ]
        rw [EuclideanSpace.inner_single_right]
        simp
      rwa [hgr] at hcomp
    have heq_v₁ : v₁ = fun s ↦ Real.exp (-(2 * u)⁻¹ * ‖v‖ ^ 2) * Real.exp (-g (y₀ + s • eᵢ)) := by
      ext s
      simp only [v₁, uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]
      rw [show -(2 * u)⁻¹ * ‖v‖ ^ 2 = -((2 * u)⁻¹ * ‖v‖ ^ 2) by ring, mul_comm]
    rw [heq_v₁]
    refine ((hg_d.neg.exp).const_mul (Real.exp (-(2 * u)⁻¹ * ‖v‖ ^ 2))).congr_deriv ?_
    dsimp only [v₁', v₁]
    rw [uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]
    rw [show (-fun s ↦ g (y₀ + s • eᵢ)) r = -g (y₀ + r • eᵢ) by rfl,
      show -(2 * u)⁻¹ * ‖v‖ ^ 2 = -((2 * u)⁻¹ * ‖v‖ ^ 2) by ring]
    ring
  have hx_0 := integrable_1d_slice_x hg heᵢ hy₀_orth 0
  have hx_1 := integrable_1d_slice_x hg heᵢ hy₀_orth 1
  have h_mul : Integrable (u₁ * v₁) volume := by
    refine (hx_0.const_mul (|v i| * C * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)))).mono'
      (hu₁_cont.mul hv₁_cont).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁, v₁, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]
    calc |v i| * |φ (vec2 (y₀ + r • eᵢ) v)| *
            (Real.exp (-g (y₀ + r • eᵢ)) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)))
        ≤ |v i| * C * (Real.exp (-g (y₀ + r • eᵢ)) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) := by
          gcongr; exact hφ_bd _
      _ = |v i| * C * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)) *
            ((1 + |r|) ^ 0 * Real.exp (-g (y₀ + r • eᵢ))) := by simp; ring
  have hu'v : Integrable (u₁' * v₁) volume := by
    refine (hx_0.const_mul (|v i| * C * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)))).mono'
      (hu₁'_cont.mul hv₁_cont).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁', v₁, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]
    have h2 : |fderiv ℝ φ (vec2 (y₀ + r • eᵢ) v) (vec2 eᵢ 0)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ φ _).le_opNorm _).trans (by rw [hvec_x, mul_one]; exact hφ_d1 _)
    calc |v i| * |fderiv ℝ φ (vec2 (y₀ + r • eᵢ) v) (vec2 eᵢ 0)| *
            (Real.exp (-g (y₀ + r • eᵢ)) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)))
        ≤ |v i| * C * (Real.exp (-g (y₀ + r • eᵢ)) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) := by
          gcongr
      _ = |v i| * C * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)) *
            ((1 + |r|) ^ 0 * Real.exp (-g (y₀ + r • eᵢ))) := by simp; ring
  have huv' : Integrable (u₁ * v₁') volume := by
    let K₁ := (‖gradient g 0‖ + M * ‖y₀‖ + M) * (|v i| * C * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)))
    refine (hx_1.const_mul K₁).mono'
      (hu₁_cont.mul hv₁'_cont).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁, v₁', v₁, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]
    have hgrad_bd : |gradient g (y₀ + r • eᵢ) i| ≤ (‖gradient g 0‖ + M * ‖y₀‖ + M) * (1 + |r|) := by
      have h1 : |gradient g (y₀ + r • eᵢ) i| ≤ ‖gradient g (y₀ + r • eᵢ)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient g (y₀ + r • eᵢ)) i
      have h2 := hg.norm_gradient_le_linear (y₀ + r • eᵢ)
      have h3 : ‖y₀ + r • eᵢ‖ ≤ ‖y₀‖ + |r| := by
        calc ‖y₀ + r • eᵢ‖ ≤ ‖y₀‖ + ‖r • eᵢ‖ := norm_add_le _ _
          _ = ‖y₀‖ + |r| := by rw [norm_smul, Real.norm_eq_abs, heᵢ, mul_one]
      nlinarith [norm_nonneg (gradient g 0), norm_nonneg y₀, abs_nonneg r, hM,
        mul_nonneg hM (norm_nonneg y₀), mul_nonneg hM (abs_nonneg r)]
    calc |v i| * |φ (vec2 (y₀ + r • eᵢ) v)| * (|gradient g (y₀ + r • eᵢ) i| *
            (Real.exp (-g (y₀ + r • eᵢ)) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))))
        ≤ |v i| * C * ((‖gradient g 0‖ + M * ‖y₀‖ + M) * (1 + |r|) *
            (Real.exp (-g (y₀ + r • eᵢ)) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)))) := by
          gcongr; exact hφ_bd _
      _ = K₁ * ((1 + |r|) ^ 1 * Real.exp (-g (y₀ + r • eᵢ))) := by simp [K₁]; ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun r _ ↦ hu₁ r) (fun r _ ↦ hv₁ r) huv' hu'v h_mul
  change ∫ r : ℝ, u₁' r * v₁ r = ∫ r : ℝ, φ (vec2 (y₀ + r • eᵢ) v) *
      (v i * gradient g (y₀ + r • eᵢ) i) * v₁ r
  have hneg : ∫ r : ℝ, u₁' r * v₁ r = -(∫ r : ℝ, u₁ r * v₁' r) := by linarith
  rw [hneg, ← integral_neg]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only [u₁, v₁', v₁]
  ring

lemma integral_euc2_ibp_vx {d : ℕ} {m M u : ℝ} {g : Euc d → ℝ}
    (hu : 0 < u) (hg : HasC1ULDBounds m M g) (C : ℝ) (hC : 0 ≤ C)
    {φ : Euc2 d → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_bd : ∀ z, |φ z| ≤ C) (hφ_d1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    ∀ j : Fin d,
      ∫ z : Euc2 d, gradient g (z 0) j * fderiv ℝ φ z (vec2 0 (EuclideanSpace.single j 1)) *
          Real.exp (-uldHamiltonian u g z) =
        ∫ z : Euc2 d, φ z * (z 1 j / u * gradient g (z 0) j) *
          Real.exp (-uldHamiltonian u g z) := by
  rcases d with _ | n
  · exact fun j ↦ Fin.elim0 j
  intro j
  have hgrad_cont : Continuous (gradient g) := hg.lipschitzWith_gradient.continuous
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_c2.of_le one_le_two
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv one_ne_zero
  have hM : 0 ≤ M := hg.hM
  have hzn_le : ∀ z : Euc2 (n + 1), ‖z‖ ≤ 1 + ‖z‖ ^ 2 := fun z ↦ by
    nlinarith [sq_nonneg (‖z‖ - 1)]
  let eⱼ : Euc (n + 1) := EuclideanSpace.single j 1
  have heⱼ : ‖eⱼ‖ = 1 := by simp [eⱼ]
  have hvec_v : ‖vec2 (0 : Euc (n + 1)) eⱼ‖ = 1 := by
    rw [norm_vec2_eq, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _), heⱼ]
  have hp0 : Continuous (fun z : Euc2 (n + 1) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc (n + 1)) 0
  have hp1 : Continuous (fun z : Euc2 (n + 1) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc (n + 1)) 1
  have hF₁_c : Continuous fun z : Euc2 (n + 1) ↦ gradient g (z 0) j * fderiv ℝ φ z (vec2 0 eⱼ) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).comp (hgrad_cont.comp hp0)).mul
      (hfd_cont.clm_apply (continuous_const (y := vec2 (0 : Euc (n + 1)) eⱼ)))
  have hF₂_c : Continuous fun z : Euc2 (n + 1) ↦ φ z * (z 1 j / u * gradient g (z 0) j) :=
    hφ_c1.continuous.mul
      ((((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).comp hp1).div_const u).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).comp (hgrad_cont.comp hp0)))
  have hlhs := decomp_euc2_slice_v hu hg (B := ‖gradient g 0‖ * C + M * C + C) (by positivity) hF₁_c
    (fun z ↦ by
      have h1 : |gradient g (z 0) j| ≤ ‖gradient g 0‖ + M * ‖z‖ := by
        have hsub : |gradient g (z 0) j| ≤ ‖gradient g (z 0)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient g (z 0)) j
        have hlin := hg.norm_gradient_le_linear (z 0)
        nlinarith [norm_fst_le_vec2 z]
      have h2 : |fderiv ℝ φ z (vec2 0 eⱼ)| ≤ C := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ φ z).le_opNorm _).trans (by rw [hvec_v, mul_one]; exact hφ_d1 z)
      rw [abs_mul]
      calc |gradient g (z 0) j| * |fderiv ℝ φ z (vec2 0 eⱼ)|
          ≤ (‖gradient g 0‖ + M * ‖z‖) * C := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ (‖gradient g 0‖ * C + M * C + C) * (1 + ‖z‖ ^ 2) := by
            nlinarith [hzn_le z, norm_nonneg (gradient g 0), sq_nonneg ‖z‖, hC, hM,
              mul_nonneg hM hC, mul_nonneg (norm_nonneg (gradient g 0)) hC]) j
  have hrhs := decomp_euc2_slice_v hu hg (B := C * u⁻¹ * (‖gradient g 0‖ + M + 1))
    (by positivity) hF₂_c
    (fun z ↦ by
      have h1 : |z 1 j / u| ≤ u⁻¹ * ‖z‖ := by
        rw [div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.mpr hu)]
        have : |z 1 j| ≤ ‖z‖ :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 1) j : |z 1 j| ≤ ‖z 1‖).trans
            (norm_snd_le_vec2 z)
        gcongr
      have h2 : |gradient g (z 0) j| ≤ ‖gradient g 0‖ + M * ‖z‖ := by
        have hsub : |gradient g (z 0) j| ≤ ‖gradient g (z 0)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient g (z 0)) j
        have hlin := hg.norm_gradient_le_linear (z 0)
        nlinarith [norm_fst_le_vec2 z]
      rw [abs_mul, abs_mul]
      have hp : |z 1 j / u| * |gradient g (z 0) j| ≤
          u⁻¹ * (‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2) := by
        have h12 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        have h3 : (u⁻¹ * ‖z‖) * (‖gradient g 0‖ + M * ‖z‖) ≤
            u⁻¹ * (‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2) := by
          nlinarith [hzn_le z, sq_nonneg ‖z‖, norm_nonneg (gradient g 0), inv_pos.mpr hu, hM,
            mul_nonneg (inv_pos.mpr hu).le hM,
            mul_nonneg (inv_pos.mpr hu).le (norm_nonneg (gradient g 0))]
        exact h12.trans h3
      calc |φ z| * (|z 1 j / u| * |gradient g (z 0) j|)
          ≤ C * (u⁻¹ * (‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2)) :=
            mul_le_mul (hφ_bd z) hp (by positivity) hC
        _ = C * u⁻¹ * (‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2) := by ring) j
  have hH_cont : Continuous (uldHamiltonian u g) := by
    rw [show uldHamiltonian u g = fun z ↦ g (z 0) + (2 * u)⁻¹ * ‖z 1‖ ^ 2 from
      funext (uldHamiltonian_def u g)]
    exact (hg.contDiff.continuous.comp hp0).add (continuous_const.mul (hp1.norm.pow 2))
  rw [hlhs, hrhs]
  refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun v₀ ↦ ?_))
  let y₀ : Euc (n + 1) := WithLp.toLp 2 (j.insertNth 0 v₀)
  have hy₀_orth : ⟪y₀, eⱼ⟫_ℝ = 0 := by simp [y₀, eⱼ, EuclideanSpace.inner_single_right]
  have hcoord : ∀ r : ℝ, (y₀ + r • eⱼ) j = r := fun r ↦ by
    simp [y₀, eⱼ, PiLp.add_apply, PiLp.smul_apply]
  let u₁ : ℝ → ℝ := fun r ↦ gradient g x j * φ (vec2 x (y₀ + r • eⱼ))
  let u₁' : ℝ → ℝ := fun r ↦ gradient g x j * fderiv ℝ φ (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)
  let v₁ : ℝ → ℝ := fun r ↦ Real.exp (-uldHamiltonian u g (vec2 x (y₀ + r • eⱼ)))
  let v₁' : ℝ → ℝ := fun r ↦ -(r / u) * v₁ r
  have hline_cont : Continuous (fun r : ℝ ↦ vec2 x (y₀ + r • eⱼ)) :=
    continuous_vec2.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hu₁_cont : Continuous u₁ := continuous_const.mul (hφ_c1.continuous.comp hline_cont)
  have hu₁'_cont : Continuous u₁' :=
    continuous_const.mul ((hfd_cont.comp hline_cont).clm_apply continuous_const)
  have hv₁_cont : Continuous v₁ := Real.continuous_exp.comp (hH_cont.comp hline_cont).neg
  have hu₁ : ∀ r : ℝ, HasDerivAt u₁ (u₁' r) r := fun r ↦
    ((hφ_c1.differentiable one_ne_zero (vec2 x (y₀ + r • eⱼ))).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_line_v x y₀ eⱼ r)).const_mul (gradient g x j)
  have hv₁ : ∀ r : ℝ, HasDerivAt v₁ (v₁' r) r := fun r ↦
    hasDerivAt_exp_neg_ham_v hu g heⱼ hy₀_orth r
  have hv_0 := integrable_1d_slice_v hu heⱼ hy₀_orth 0
  have hv_1 := integrable_1d_slice_v hu heⱼ hy₀_orth 1
  have h_mul : Integrable (u₁ * v₁) volume := by
    refine (hv_0.const_mul (|gradient g x j| * C * Real.exp (-g x))).mono'
      (hu₁_cont.mul hv₁_cont).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁, v₁, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      ham_exp_split_v]
    calc |gradient g x j| * |φ (vec2 x (y₀ + r • eⱼ))| *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2)))
        ≤ |gradient g x j| * C *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by
          gcongr; exact hφ_bd _
      _ = |gradient g x j| * C * Real.exp (-g x) *
            ((1 + |r|) ^ 0 * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by simp; ring
  have hu'v : Integrable (u₁' * v₁) volume := by
    refine (hv_0.const_mul (|gradient g x j| * C * Real.exp (-g x))).mono'
      (hu₁'_cont.mul hv₁_cont).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁', v₁, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      ham_exp_split_v]
    have h2 : |fderiv ℝ φ (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ φ _).le_opNorm _).trans (by rw [hvec_v, mul_one]; exact hφ_d1 _)
    calc |gradient g x j| * |fderiv ℝ φ (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)| *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2)))
        ≤ |gradient g x j| * C *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by gcongr
      _ = |gradient g x j| * C * Real.exp (-g x) *
            ((1 + |r|) ^ 0 * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by simp; ring
  have huv' : Integrable (u₁ * v₁') volume := by
    refine (hv_1.const_mul (u⁻¹ * (|gradient g x j| * C * Real.exp (-g x)))).mono'
      (hu₁_cont.mul ((continuous_id.div_const u).neg.mul hv₁_cont)).aestronglyMeasurable
      (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁, v₁', v₁, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
      abs_of_pos hu, abs_of_pos (Real.exp_pos _), ham_exp_split_v]
    have hr : |r| / u ≤ u⁻¹ * (1 + |r|) := by rw [div_eq_inv_mul]; nlinarith [inv_pos.mpr hu]
    calc |gradient g x j| * |φ (vec2 x (y₀ + r • eⱼ))| * (|r| / u *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))))
        ≤ |gradient g x j| * C * (u⁻¹ * (1 + |r|) *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2)))) := by
          gcongr; exact hφ_bd _
      _ = u⁻¹ * (|gradient g x j| * C * Real.exp (-g x)) *
            ((1 + |r|) ^ 1 * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by simp; ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun r _ ↦ hu₁ r) (fun r _ ↦ hv₁ r) huv' hu'v h_mul
  change ∫ r : ℝ, u₁' r * v₁ r = ∫ r : ℝ, φ (vec2 x (y₀ + r • eⱼ)) *
      ((y₀ + r • eⱼ) j / u * gradient g x j) * v₁ r
  have hneg : ∫ r : ℝ, u₁' r * v₁ r = -(∫ r : ℝ, u₁ r * v₁' r) := by linarith
  rw [hneg, ← integral_neg]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only [u₁, v₁', v₁]
  rw [hcoord r]
  ring

lemma integral_euc2_ibp_v_lap {d : ℕ} {m M u : ℝ} {g : Euc d → ℝ}
    (hu : 0 < u) (hg : HasC1ULDBounds m M g) (γ C : ℝ)
    {φ : Euc2 d → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_d1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) (hφ_d2 : ∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ C) :
    ∀ j : Fin d,
      ∫ z : Euc2 d,
        (-γ * z 1 j * fderiv ℝ φ z (vec2 0 (EuclideanSpace.single j 1)) +
          (γ * u) * fderiv ℝ (fderiv ℝ φ) z
            (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1))) *
          Real.exp (-uldHamiltonian u g z) = 0 := by
  rcases d with _ | n
  · exact fun j ↦ Fin.elim0 j
  intro j
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_c2.of_le one_le_two
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv one_ne_zero
  have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hzn_le : ∀ z : Euc2 (n + 1), ‖z‖ ≤ 1 + ‖z‖ ^ 2 := fun z ↦ by
    nlinarith [sq_nonneg (‖z‖ - 1)]
  let eⱼ : Euc (n + 1) := EuclideanSpace.single j 1
  have heⱼ : ‖eⱼ‖ = 1 := by simp [eⱼ]
  have hvec_v : ‖vec2 (0 : Euc (n + 1)) eⱼ‖ = 1 := by
    rw [norm_vec2_eq, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _), heⱼ]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hφ_d1 0)
  have hp0 : Continuous (fun z : Euc2 (n + 1) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc (n + 1)) 0
  have hp1 : Continuous (fun z : Euc2 (n + 1) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc (n + 1)) 1
  have hH_cont : Continuous (uldHamiltonian u g) := by
    rw [show uldHamiltonian u g = fun z ↦ g (z 0) + (2 * u)⁻¹ * ‖z 1‖ ^ 2 from
      funext (uldHamiltonian_def u g)]
    exact (hg.contDiff.continuous.comp hp0).add (continuous_const.mul (hp1.norm.pow 2))
  have hcontF : Continuous fun z : Euc2 (n + 1) ↦
      -γ * z 1 j * fderiv ℝ φ z (vec2 0 eⱼ) +
        (γ * u) * fderiv ℝ (fderiv ℝ φ) z (vec2 0 eⱼ) (vec2 0 eⱼ) :=
    (((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).comp hp1))).mul
      (hfd_cont.clm_apply (continuous_const (y := vec2 (0 : Euc (n + 1)) eⱼ)))).add
      (continuous_const.mul
        (((hfd2_cont.clm_apply (continuous_const (y := vec2 (0 : Euc (n + 1)) eⱼ))).clm_apply
          (continuous_const (y := vec2 (0 : Euc (n + 1)) eⱼ)))))
  have hlhs := decomp_euc2_slice_v hu hg (B := |γ| * C + |γ * u| * C + C) (by positivity) hcontF
    (fun z ↦ by
      have h1 : |z 1 j| ≤ ‖z‖ :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 1) j : |z 1 j| ≤ ‖z 1‖).trans
          (norm_snd_le_vec2 z)
      have h2 : |fderiv ℝ φ z (vec2 0 eⱼ)| ≤ C := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ φ z).le_opNorm _).trans (by rw [hvec_v, mul_one]; exact hφ_d1 z)
      have h3 : |fderiv ℝ (fderiv ℝ φ) z (vec2 0 eⱼ) (vec2 0 eⱼ)| ≤ C := by
        rw [← Real.norm_eq_abs]
        have hiter : ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ C := by
          have := hφ_d2 z
          rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
        calc ‖fderiv ℝ (fderiv ℝ φ) z (vec2 0 eⱼ) (vec2 0 eⱼ)‖
            ≤ ‖fderiv ℝ (fderiv ℝ φ) z (vec2 0 eⱼ)‖ * ‖vec2 (0 : Euc (n + 1)) eⱼ‖ :=
              (fderiv ℝ (fderiv ℝ φ) z (vec2 0 eⱼ)).le_opNorm _
          _ ≤ (‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖vec2 (0 : Euc (n + 1)) eⱼ‖) *
                ‖vec2 (0 : Euc (n + 1)) eⱼ‖ := by
              gcongr; exact (fderiv ℝ (fderiv ℝ φ) z).le_opNorm _
          _ ≤ C := by rw [hvec_v]; simpa using hiter
      calc |-γ * z 1 j * fderiv ℝ φ z (vec2 0 eⱼ) +
              (γ * u) * fderiv ℝ (fderiv ℝ φ) z (vec2 0 eⱼ) (vec2 0 eⱼ)|
          ≤ |-γ * z 1 j * fderiv ℝ φ z (vec2 0 eⱼ)| +
              |(γ * u) * fderiv ℝ (fderiv ℝ φ) z (vec2 0 eⱼ) (vec2 0 eⱼ)| := abs_add_le _ _
        _ ≤ (|γ| * ‖z‖) * C + |γ * u| * C := by
            rw [abs_mul, abs_mul, abs_neg, abs_mul]
            exact add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
                (by positivity))
              (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
        _ ≤ (|γ| * C + |γ * u| * C + C) * (1 + ‖z‖ ^ 2) := by
            nlinarith [hzn_le z, sq_nonneg ‖z‖, hC,
              mul_nonneg (abs_nonneg γ) hC, mul_nonneg (abs_nonneg (γ * u)) hC]) j
  rw [hlhs]
  refine integral_eq_zero_of_ae (.of_forall fun x ↦ integral_eq_zero_of_ae (.of_forall fun v₀ ↦ ?_))
  let y₀ : Euc (n + 1) := WithLp.toLp 2 (j.insertNth 0 v₀)
  have hy₀_orth : ⟪y₀, eⱼ⟫_ℝ = 0 := by simp [y₀, eⱼ, EuclideanSpace.inner_single_right]
  have hcoord : ∀ r : ℝ, (y₀ + r • eⱼ) j = r := fun r ↦ by
    simp [y₀, eⱼ, PiLp.add_apply, PiLp.smul_apply]
  let u₁ : ℝ → ℝ := fun r ↦ fderiv ℝ φ (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)
  let u₁' : ℝ → ℝ := fun r ↦ fderiv ℝ (fderiv ℝ φ) (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ) (vec2 0 eⱼ)
  let v₁ : ℝ → ℝ := fun r ↦ Real.exp (-uldHamiltonian u g (vec2 x (y₀ + r • eⱼ)))
  let v₁' : ℝ → ℝ := fun r ↦ -(r / u) * v₁ r
  have hline_cont : Continuous (fun r : ℝ ↦ vec2 x (y₀ + r • eⱼ)) :=
    continuous_vec2.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hu₁_cont : Continuous u₁ :=
    (hfd_cont.comp hline_cont).clm_apply continuous_const
  have hu₁'_cont : Continuous u₁' :=
    ((hfd2_cont.comp hline_cont).clm_apply continuous_const).clm_apply continuous_const
  have hv₁_cont : Continuous v₁ := Real.continuous_exp.comp (hH_cont.comp hline_cont).neg
  have hu₁ : ∀ r : ℝ, HasDerivAt u₁ (u₁' r) r := fun r ↦ by
    have hfd := ((hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero (vec2 x (y₀ + r • eⱼ))).hasFDerivAt
    have hc := hfd.comp_hasDerivAt r (hasDerivAt_line_v x y₀ eⱼ r)
    exact ((ContinuousLinearMap.apply ℝ ℝ (vec2 0 eⱼ)).hasFDerivAt.comp_hasDerivAt r hc)
  have hv₁ : ∀ r : ℝ, HasDerivAt v₁ (v₁' r) r := fun r ↦
    hasDerivAt_exp_neg_ham_v hu g heⱼ hy₀_orth r
  have hv_0 := integrable_1d_slice_v hu heⱼ hy₀_orth 0
  have hv_1 := integrable_1d_slice_v hu heⱼ hy₀_orth 1
  have h_mul : Integrable (u₁ * v₁) volume := by
    refine (hv_0.const_mul (C * Real.exp (-g x))).mono'
      (hu₁_cont.mul hv₁_cont).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁, v₁, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      ham_exp_split_v]
    have h2 : |fderiv ℝ φ (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ φ _).le_opNorm _).trans (by rw [hvec_v, mul_one]; exact hφ_d1 _)
    calc |fderiv ℝ φ (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)| *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2)))
        ≤ C * (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by gcongr
      _ = C * Real.exp (-g x) *
            ((1 + |r|) ^ 0 * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by simp; ring
  have hu'v : Integrable (u₁' * v₁) volume := by
    refine (hv_0.const_mul (C * Real.exp (-g x))).mono'
      (hu₁'_cont.mul hv₁_cont).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁', v₁, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      ham_exp_split_v]
    have h3 : |fderiv ℝ (fderiv ℝ φ) (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ) (vec2 0 eⱼ)| ≤ C := by
      rw [← Real.norm_eq_abs]
      have hiter : ‖fderiv ℝ (fderiv ℝ φ) (vec2 x (y₀ + r • eⱼ))‖ ≤ C := by
        have := hφ_d2 (vec2 x (y₀ + r • eⱼ))
        rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
      calc ‖fderiv ℝ (fderiv ℝ φ) (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ) (vec2 0 eⱼ)‖
          ≤ ‖fderiv ℝ (fderiv ℝ φ) (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)‖ *
              ‖vec2 (0 : Euc (n + 1)) eⱼ‖ :=
            (fderiv ℝ (fderiv ℝ φ) _ _).le_opNorm _
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (vec2 x (y₀ + r • eⱼ))‖ *
              ‖vec2 (0 : Euc (n + 1)) eⱼ‖) * ‖vec2 (0 : Euc (n + 1)) eⱼ‖ := by
            gcongr; exact (fderiv ℝ (fderiv ℝ φ) _).le_opNorm _
        _ ≤ C := by rw [hvec_v]; simpa using hiter
    calc |fderiv ℝ (fderiv ℝ φ) (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ) (vec2 0 eⱼ)| *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2)))
        ≤ C * (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by gcongr
      _ = C * Real.exp (-g x) *
            ((1 + |r|) ^ 0 * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by simp; ring
  have huv' : Integrable (u₁ * v₁') volume := by
    refine (hv_1.const_mul (u⁻¹ * (C * Real.exp (-g x)))).mono'
      (hu₁_cont.mul ((continuous_id.div_const u).neg.mul hv₁_cont)).aestronglyMeasurable
      (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, u₁, v₁', v₁, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
      abs_of_pos hu, abs_of_pos (Real.exp_pos _), ham_exp_split_v]
    have h2 : |fderiv ℝ φ (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ φ _).le_opNorm _).trans (by rw [hvec_v, mul_one]; exact hφ_d1 _)
    have hr : |r| / u ≤ u⁻¹ * (1 + |r|) := by rw [div_eq_inv_mul]; nlinarith [inv_pos.mpr hu]
    calc |fderiv ℝ φ (vec2 x (y₀ + r • eⱼ)) (vec2 0 eⱼ)| * (|r| / u *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))))
        ≤ C * (u⁻¹ * (1 + |r|) *
            (Real.exp (-g x) * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2)))) := by gcongr
      _ = u⁻¹ * (C * Real.exp (-g x)) *
            ((1 + |r|) ^ 1 * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • eⱼ‖ ^ 2))) := by simp; ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun r _ ↦ hu₁ r) (fun r _ ↦ hv₁ r) huv' hu'v h_mul
  change ∫ r : ℝ, (-γ * (y₀ + r • eⱼ) j * u₁ r + (γ * u) * u₁' r) * v₁ r = 0
  have hsplit : (fun r : ℝ ↦ (-γ * (y₀ + r • eⱼ) j * u₁ r + (γ * u) * u₁' r) * v₁ r) =
      fun r : ℝ ↦ (γ * u) * (u₁ r * v₁' r + u₁' r * v₁ r) := by
    ext r
    dsimp only [v₁']
    rw [hcoord r]
    field_simp [hu.ne']
  rw [hsplit, integral_const_mul]
  change γ * u * ∫ r : ℝ, ((u₁ * v₁') r + (u₁' * v₁) r) = 0
  rw [integral_add huv' hu'v]
  have hsum0 : (∫ a : ℝ, (u₁ * v₁') a) + ∫ a : ℝ, (u₁' * v₁) a = 0 :=
    eq_neg_iff_add_eq_zero.mp hibp
  rw [hsum0, mul_zero]

lemma integral_euc2_ibp_x_and_v {d : ℕ} {m M u : ℝ} {g : Euc d → ℝ}
    (hu : 0 < u) (hg : HasC1ULDBounds m M g) (γ C : ℝ) (hC : 0 ≤ C)
    {φ : Euc2 d → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_bd : ∀ z, |φ z| ≤ C) (hφ_d1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    (hφ_d2 : ∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ C) :
    (∀ i : Fin d,
      ∫ z : Euc2 d, z 1 i * fderiv ℝ φ z (vec2 (EuclideanSpace.single i 1) 0) *
          Real.exp (-uldHamiltonian u g z) =
        ∫ z : Euc2 d, φ z * (z 1 i * gradient g (z 0) i) *
          Real.exp (-uldHamiltonian u g z)) ∧
    (∀ j : Fin d,
      ∫ z : Euc2 d, gradient g (z 0) j * fderiv ℝ φ z (vec2 0 (EuclideanSpace.single j 1)) *
          Real.exp (-uldHamiltonian u g z) =
        ∫ z : Euc2 d, φ z * (z 1 j / u * gradient g (z 0) j) *
          Real.exp (-uldHamiltonian u g z)) ∧
    (∀ j : Fin d,
      ∫ z : Euc2 d,
        (-γ * z 1 j * fderiv ℝ φ z (vec2 0 (EuclideanSpace.single j 1)) +
          (γ * u) * fderiv ℝ (fderiv ℝ φ) z
            (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1))) *
          Real.exp (-uldHamiltonian u g z) = 0) :=
  ⟨integral_euc2_ibp_x hu hg C hC hφ_c2 hφ_bd hφ_d1,
   integral_euc2_ibp_vx hu hg C hC hφ_c2 hφ_bd hφ_d1,
   integral_euc2_ibp_v_lap hu hg γ C hφ_c2 hφ_d1 hφ_d2⟩

end GibbsIBPHelpers

end Papers.arxiv_2101_03446
