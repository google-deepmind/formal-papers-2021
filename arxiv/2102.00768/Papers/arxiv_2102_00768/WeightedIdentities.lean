module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_00768.SimilarityPDE

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parametric Gaussian Differentiation and Weighted Similarity Identities

Establishes continuity and parametric differentiation of weighted Gaussian integrals for the
similarity transformation `w = similarityTransform p a T x₀ u`, the weighted PDE test identity
against `w ψ^2 ρ` and `w ρ`, and common Gaussian integrability helpers reused by the energy,
damped-functional, and global-bound modules in Hamza–Zaag (`arXiv:2102.00768v2`).

## Main declarations

- **Gaussian continuity & integrability**: `continuousOn_integral_mul_gaussianWeight_of_bound`,
  `integrable_w_sq_gaussianWeight`, `integrable_grad_w_sq_gaussianWeight`,
  `integrable_deriv_w_sq_gaussianWeight`, `integrable_scaled_log_nonlinearity_gaussianWeight`,
  `integrable_potential_gaussianWeight`, `integrable_potential_sub_nonlinearity_gaussianWeight`.
- **Parametric differentiation & weighted identities**:
  `hasDerivAt_integral_sq_mul_weight`, `hasDerivAt_integral_sq_mul_gaussianWeight`,
  `integral_mul_deriv_similarityTransform_eq`,
  `integral_mul_deriv_similarityTransform_gaussianWeight_eq`.

## Source correspondence

Formalizes the weighted PDE identities and Gaussian differentiation steps underlying Section 2.1
(`\eqref{E00}`, `\eqref{j2}`) and Appendix C (`\label{ap:upELc}`) in
`main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

private lemma log_two_add_sq_pos' (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith [sq_nonneg u])

private lemma integrable_cont_gaussianWeight {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Continuous f) {C : ℝ} {k : ℕ} (hbd : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ k)) :
    Integrable (fun y ↦ f y * gaussianWeight y) :=
  integrable_mul_gaussianWeight_of_bound hf.aestronglyMeasurable hbd

lemma exp_mul_scalingPhi_eq {p : ℝ} (hp : 1 < p) (a : ℝ) {s : ℝ} (hs0 : 0 < s) :
    Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) * scalingPhi p a s =
      Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) := by
  have hpm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [scalingPhi_def, show Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
      (Real.exp (s / (p - 1)) * s ^ (-a / (p - 1))) =
      (Real.exp (-(p + 1) * s / (p - 1)) * Real.exp (s / (p - 1))) *
        (s ^ (2 * a / (p - 1)) * s ^ (-a / (p - 1))) by ring,
    ← Real.exp_add, ← Real.rpow_add hs0]
  have h1 : -(p + 1) * s / (p - 1) + s / (p - 1) = -p * s / (p - 1) := by
    field_simp [hpm]; ring
  have h2 : 2 * a / (p - 1) + -a / (p - 1) = a / (p - 1) := by
    field_simp [hpm]; ring
  rw [h1, h2]

lemma hasDerivAt_scaledWeight {p : ℝ} (hp : 1 < p) (a : ℝ) {s : ℝ} (hs0 : 0 < s) :
    let W := fun τ : ℝ ↦ Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
    HasDerivAt W ((-(p + 1) / (p - 1) + 2 * a / ((p - 1) * s)) * W s) s := by
  intro W
  have hpm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(p + 1) * τ / (p - 1)))
      ((-(p + 1) / (p - 1)) * Real.exp (-(p + 1) * s / (p - 1))) s := by
    refine ((((hasDerivAt_id s).const_mul (-(p + 1))).div_const (p - 1)).exp).congr_deriv ?_
    simp only [id_eq]; ring
  have h2 : HasDerivAt (fun τ : ℝ ↦ τ ^ (2 * a / (p - 1)))
      ((2 * a / (p - 1)) * s ^ (2 * a / (p - 1) - 1)) s := by
    simpa using (hasDerivAt_id s).rpow_const (p := 2 * a / (p - 1)) (Or.inl hs0.ne')
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [W]
  rw [Real.rpow_sub_one hs0.ne']
  field_simp [hpm, hs0.ne']

lemma hasDerivAt_half_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : ℝ → V} {g' : V} {s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ 1 / 2 * ‖g τ‖ ^ 2) ⟪g s, g'⟫_ℝ s := by
  have hin : HasDerivAt (fun τ ↦ 1 / 2 * ⟪g τ, g τ⟫_ℝ) (1 / 2 * (⟪g s, g'⟫_ℝ + ⟪g', g s⟫_ℝ)) s :=
    (hg.inner ℝ hg).const_mul (1 / 2 : ℝ)
  convert hin using 1
  · ext τ; rw [real_inner_self_eq_norm_sq]
  · rw [real_inner_comm g' (g s)]; ring

lemma hasGradientAt_mul {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (y : EuclideanSpace ℝ (Fin N)) :
    ∇ (fun z ↦ f z * g z) y = g y • ∇ f y + f y • ∇ g y := by
  have hdf := ((hf.differentiable one_ne_zero y).hasFDerivAt).hasGradientAt
  have hdg := ((hg.differentiable one_ne_zero y).hasFDerivAt).hasGradientAt
  have hfd := ((hf.differentiable one_ne_zero y).hasFDerivAt.mul
    (hg.differentiable one_ne_zero y).hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt] at hdf hdg
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine hfd.congr_fderiv ?_
  ext v
  have hf_app := DFunLike.congr_fun hdf.fderiv.symm v
  have hg_app := DFunLike.congr_fun hdg.fderiv.symm v
  simp only [add_apply, smul_apply, smul_eq_mul, toDual_apply_apply] at hf_app hg_app ⊢
  change ⟪∇ f y, v⟫_ℝ = (fderiv ℝ f y) v at hf_app
  change ⟪∇ g y, v⟫_ℝ = (fderiv ℝ g y) v at hg_app
  rw [← hf_app, ← hg_app, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  ring

lemma hasGradientAt_mul_sq {N : ℕ} {f ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ) (y : EuclideanSpace ℝ (Fin N)) :
    ∇ (fun z ↦ f z * (ψ z) ^ 2) y =
      (ψ y) ^ 2 • ∇ f y + (2 * f y * ψ y) • ∇ ψ y := by
  have hψ2 : ContDiff ℝ 1 (fun z ↦ (ψ z) ^ 2) := by simpa [sq] using hψ.mul hψ
  have hgrad_ψ2 : ∇ (fun z ↦ (ψ z) ^ 2) y = (2 * ψ y) • ∇ ψ y := by
    have h := hasGradientAt_mul hψ hψ y
    have hfun : (fun z ↦ (ψ z) ^ 2) = fun z ↦ ψ z * ψ z := funext fun z ↦ sq (ψ z)
    rw [hfun, h, ← two_smul ℝ, smul_smul]
  rw [hasGradientAt_mul hf hψ2 y, hgrad_ψ2, smul_smul]
  congr 2; ring

/-- Reusable dominated continuity on `S : Set ℝ` for Gaussian-weighted integrals `τ ↦ ∫ y, F τ y *
gaussianWeight y` when `F` is continuous in `τ` for each `y`, measurable in `y` for each `τ ∈ S`,
and bounded by `C * (1 + ‖y‖ ^ k)`. -/
theorem continuousOn_integral_mul_gaussianWeight_of_bound {N : ℕ} {S : Set ℝ}
    (F : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) {C : ℝ} {k : ℕ}
    (hF_meas : ∀ τ ∈ S, AEStronglyMeasurable (F τ) volume)
    (hF_cont : ∀ τ ∈ S, ∀ y, ContinuousWithinAt (fun r ↦ F r y) S τ)
    (hF_bd : ∀ τ ∈ S, ∀ y, |F τ y| ≤ C * (1 + ‖y‖ ^ k)) :
    ContinuousOn (fun τ ↦ ∫ y, F τ y * gaussianWeight y) S := by
  intro s hs
  have hC : 0 ≤ C := by
    have h := hF_bd s hs 0
    have hpos : (0 : ℝ) < 1 + ‖(0 : EuclideanSpace ℝ (Fin N))‖ ^ k := by positivity
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hpos
  let bound : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ C * (1 + ‖y‖ ^ k) * gaussianWeight y
  have hbound_int : Integrable bound volume :=
    integrable_mul_gaussianWeight_of_bound (C := C) (k := k)
      (continuous_const.mul (continuous_const.add (continuous_norm.pow k))).aestronglyMeasurable
      fun y ↦ by rw [abs_of_nonneg (by positivity)]
  change Tendsto (fun τ ↦ ∫ y, F τ y * gaussianWeight y) (𝓝[S] s)
    (𝓝 (∫ y, F s y * gaussianWeight y))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine eventually_nhdsWithin_of_forall fun τ hτ ↦
      (hF_meas τ hτ).mul contDiff_gaussianWeight.continuous.aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun τ hτ ↦ ae_of_all _ fun y ↦ ?_
    dsimp only [bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos y)]
    exact mul_le_mul_of_nonneg_right (hF_bd τ hτ y) (gaussianWeight_pos y).le
  · refine ae_of_all _ fun y ↦ (hF_cont s hs y).mul continuousWithinAt_const

theorem integrable_w_sq_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ (w s y) ^ 2 * gaussianWeight y) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  exact integrable_cont_gaussianWeight (C := B ^ 2) (k := 0)
    ((contDiff_three_similarityTransform hp x₀ hu hsT).continuous.pow 2) fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _), pow_zero, ← sq_abs]
      have hsq : |w s y| ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hB_pt s ⟨le_rfl, le_rfl⟩ y).1 2
      nlinarith

theorem integrable_grad_w_sq_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  have hw2 := (contDiff_three_similarityTransform hp x₀ hu hsT).of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  exact integrable_cont_gaussianWeight (C := B ^ 2) (k := 0)
    (((toDual ℝ _).symm.continuous.comp (hw2.continuous_fderiv (by norm_num))).norm.pow 2)
    fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _), pow_zero]
      have hsq : ‖∇ (w s) y‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hB_pt s ⟨le_rfl, le_rfl⟩ y).2.1 2
      nlinarith

theorem integrable_deriv_w_sq_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  exact integrable_cont_gaussianWeight (C := 2 * B ^ 2) (k := 2)
    ((contDiff_one_deriv_similarityTransform hp x₀ hu hs0 hsT).continuous.pow 2) fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 : |deriv (fun τ ↦ w τ y) s| ^ 2 ≤ B ^ 2 * (1 + ‖y‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB_pt s ⟨le_rfl, le_rfl⟩ y).2.2.2.2.2.1 2
      have h2 : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
      nlinarith [sq_nonneg B]

theorem integrable_scaled_log_nonlinearity_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ |w s y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  have hw := (contDiff_three_similarityTransform hp x₀ hu hsT).continuous
  have hlog_c : Continuous (fun y ↦ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) :=
    (continuous_const.add (continuous_const.mul (hw.pow 2))).log fun y ↦ by
      change 2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2 ≠ 0
      nlinarith [sq_nonneg (scalingPhi p a s * w s y)]
  have hlog_pos : ∀ y, 0 < Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := fun y ↦ by
    rw [← mul_pow]; exact log_two_add_sq_pos' _
  let Lmax : ℝ := Real.log (2 + (scalingPhi p a s) ^ 2 * B ^ 2)
  have hLmax : 0 < Lmax := by
    dsimp only [Lmax]; rw [← mul_pow]; exact log_two_add_sq_pos' _
  let M : ℝ := B ^ (p + 1) * max ((Real.log 2) ^ a) (Lmax ^ a)
  have hM_nn : 0 ≤ M := by
    have hlog2 : 0 ≤ (Real.log 2) ^ a := Real.rpow_nonneg (Real.log_pos (by norm_num)).le a
    exact mul_nonneg (by positivity) (le_trans hlog2 (le_max_left _ _))
  refine integrable_cont_gaussianWeight (C := M) (k := 0)
    ((hw.abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)).mul
      (hlog_c.rpow_const fun y ↦ Or.inl (hlog_pos y).ne')) fun y ↦ ?_
  rw [abs_of_nonneg (by have := hlog_pos y; positivity), pow_zero]
  have hwb : |w s y| ≤ B := (hB_pt s ⟨le_rfl, le_rfl⟩ y).1
  have hwp : |w s y| ^ (p + 1) ≤ B ^ (p + 1) :=
    Real.rpow_le_rpow (abs_nonneg _) hwb (by linarith)
  have hL_lo : Real.log 2 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) :=
    Real.log_le_log (by norm_num) (by nlinarith [sq_nonneg (scalingPhi p a s * w s y)])
  have hL_hi : Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) ≤ Lmax := by
    dsimp only [Lmax]; apply Real.log_le_log (by positivity)
    have hsq : (w s y) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwb 2
    nlinarith [sq_nonneg (scalingPhi p a s)]
  have hLa : (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a ≤
      max ((Real.log 2) ^ a) (Lmax ^ a) := by
    rcases le_or_gt 0 a with ha | ha
    · exact (Real.rpow_le_rpow (hlog_pos y).le hL_hi ha).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num)) hL_lo ha.le).trans
        (le_max_left _ _)
  have hmul := mul_le_mul hwp hLa (Real.rpow_nonneg (hlog_pos y).le a) (by positivity)
  exact hmul.trans (by dsimp only [M]; nlinarith [hM_nn])

theorem integrable_potential_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ potential p a (scalingPhi p a s * w s y) * gaussianWeight y) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  let Umax : ℝ := |scalingPhi p a s| * B
  obtain ⟨MF, hMF⟩ := (isCompact_Icc (a := -Umax) (b := Umax)).exists_bound_of_continuousOn
    (continuous_potential hp a).continuousOn
  refine integrable_cont_gaussianWeight (C := max 1 MF) (k := 0)
    ((continuous_potential hp a).comp (continuous_const.mul
      (contDiff_three_similarityTransform hp x₀ hu hsT).continuous)) fun y ↦ ?_
  rw [pow_zero]
  have hmem : scalingPhi p a s * w s y ∈ Icc (-Umax) Umax := abs_le.mp (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB_pt s ⟨le_rfl, le_rfl⟩ y).1 (abs_nonneg _))
  have hbd := (Real.norm_eq_abs _ ▸ hMF _ hmem).trans (le_max_right (1 : ℝ) MF)
  have h1M : (0 : ℝ) ≤ max 1 MF := le_trans zero_le_one (le_max_left 1 MF)
  nlinarith

theorem integrable_potential_sub_nonlinearity_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ (potential p a (scalingPhi p a s * w s y) -
      scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
      gaussianWeight y) := by
  intro w
  have hp1 : 0 < p + 1 := by linarith
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hW_ne : W ≠ 0 := by dsimp only [W]; positivity
  have hint_F := integrable_potential_gaussianWeight hp x₀ hu hs0 hsT
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT
  have heq_f : (fun y ↦ (potential p a (scalingPhi p a s * w s y) -
      scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
      gaussianWeight y) =
      fun y ↦ potential p a (scalingPhi p a s * w s y) * gaussianWeight y -
        (W⁻¹ / (p + 1) * s ^ (-a)) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) := by
    ext y
    have hsc := scaling_nonlinearity_identity hp a hs0 (w s y)
    have hW_ne' : Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) ≠ 0 := by positivity
    dsimp only [W] at hsc ⊢
    calc (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          gaussianWeight y
        = potential p a (scalingPhi p a s * w s y) * gaussianWeight y -
          (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)))⁻¹ / (p + 1) *
            ((Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
              (scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y))) *
            gaussianWeight y := by
          field_simp [hW_ne', hp1.ne']
      _ = _ := by rw [hsc]; ring
  rw [heq_f]; exact hint_F.sub (hint_nl.const_mul _)

/-! ### Reusable `ContinuousOn` helpers on compact similarity intervals -/

theorem continuousOn_integral_w_sq_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s₁ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁T : -Real.log T < s₁) (hs₁₂ : s₁ ≤ s₂) :
    let w := similarityTransform p a T x₀ u
    ContinuousOn (fun τ ↦ ∫ y, (w τ y) ^ 2 * gaussianWeight y) (Icc s₁ s₂) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T hs₁₂
  obtain ⟨hB_pt, hw_c, _, _, _⟩ := hsub x₀
  refine continuousOn_integral_mul_gaussianWeight_of_bound (fun τ y ↦ (w τ y) ^ 2)
    (C := B ^ 2) (k := 0) ?_ ?_ ?_
  · intro τ hτ
    exact ((contDiff_three_similarityTransform hp x₀ hu
      (hs₁T.trans_le hτ.1)).continuous.pow 2).aestronglyMeasurable
  · intro τ hτ y
    exact ((hw_c.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r (_ : r ∈ Icc s₁ s₂) ↦ ⟨‹_›, trivial⟩) τ hτ)).pow 2
  · intro τ hτ y
    rw [abs_of_nonneg (sq_nonneg _), pow_zero, ← sq_abs]
    have hsq : |w τ y| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB_pt τ hτ y).1 2
    nlinarith

theorem continuousOn_integral_grad_w_sq_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s₁ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁T : -Real.log T < s₁) (hs₁₂ : s₁ ≤ s₂) :
    let w := similarityTransform p a T x₀ u
    ContinuousOn (fun τ ↦ ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) (Icc s₁ s₂) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T hs₁₂
  obtain ⟨hB_pt, _, hgw_c, _, _⟩ := hsub x₀
  refine continuousOn_integral_mul_gaussianWeight_of_bound (fun τ y ↦ ‖∇ (w τ) y‖ ^ 2)
    (C := B ^ 2) (k := 0) ?_ ?_ ?_
  · intro τ hτ
    have hw2 := (contDiff_three_similarityTransform hp x₀ hu
      (hs₁T.trans_le hτ.1)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    exact (((toDual ℝ _).symm.continuous.comp
      (hw2.continuous_fderiv (by norm_num))).norm.pow 2).aestronglyMeasurable
  · intro τ hτ y
    exact ((hgw_c.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r (_ : r ∈ Icc s₁ s₂) ↦ ⟨‹_›, trivial⟩) τ hτ).norm).pow 2
  · intro τ hτ y
    rw [abs_of_nonneg (sq_nonneg _), pow_zero]
    have hsq : ‖∇ (w τ) y‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB_pt τ hτ y).2.1 2
    nlinarith

theorem continuousOn_integral_deriv_w_sq_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s₁ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁T : -Real.log T < s₁) (hs₁₂ : s₁ ≤ s₂) :
    let w := similarityTransform p a T x₀ u
    ContinuousOn (fun τ ↦ ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) (Icc s₁ s₂) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T hs₁₂
  obtain ⟨hB_pt, _, _, _, hdt_c⟩ := hsub x₀
  refine continuousOn_integral_mul_gaussianWeight_of_bound
    (fun τ y ↦ (deriv (fun r ↦ w r y) τ) ^ 2) (C := 2 * B ^ 2) (k := 2) ?_ ?_ ?_
  · intro τ hτ
    exact ((contDiff_one_deriv_similarityTransform hp x₀ hu
      (hs₁0.trans_le hτ.1) (hs₁T.trans_le hτ.1)).continuous.pow 2).aestronglyMeasurable
  · intro τ hτ y
    exact (hdt_c.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r (_ : r ∈ Icc s₁ s₂) ↦ ⟨‹_›, trivial⟩) τ hτ).pow 2
  · intro τ hτ y
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |deriv (fun r ↦ w r y) τ| ^ 2 ≤ B ^ 2 * (1 + ‖y‖) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB_pt τ hτ y).2.2.2.2.2.1 2
    have h2 : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
    nlinarith [sq_nonneg B]

theorem continuousOn_integral_w_mul_deriv_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s₁ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁T : -Real.log T < s₁) (hs₁₂ : s₁ ≤ s₂) :
    let w := similarityTransform p a T x₀ u
    ContinuousOn (fun τ ↦ ∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y)
      (Icc s₁ s₂) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T hs₁₂
  obtain ⟨hB_pt, hw_c, _, _, hdt_c⟩ := hsub x₀
  refine continuousOn_integral_mul_gaussianWeight_of_bound
    (fun τ y ↦ w τ y * deriv (fun r ↦ w r y) τ) (C := B ^ 2) (k := 1) ?_ ?_ ?_
  · intro τ hτ
    exact ((contDiff_three_similarityTransform hp x₀ hu (hs₁T.trans_le hτ.1)).continuous.mul
      (contDiff_one_deriv_similarityTransform hp x₀ hu (hs₁0.trans_le hτ.1)
        (hs₁T.trans_le hτ.1)).continuous).aestronglyMeasurable
  · intro τ hτ y
    exact (hw_c.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r (_ : r ∈ Icc s₁ s₂) ↦ ⟨‹_›, trivial⟩) τ hτ).mul
      (hdt_c.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r (_ : r ∈ Icc s₁ s₂) ↦ ⟨‹_›, trivial⟩) τ hτ)
  · intro τ hτ y
    rw [abs_mul, pow_one]
    exact (mul_le_mul (hB_pt τ hτ y).1 (hB_pt τ hτ y).2.2.2.2.2.1 (abs_nonneg _)
      hB.le).trans_eq (by ring)

theorem continuousOn_integral_scaled_log_nonlinearity_gaussianWeight {N : ℕ} {p a T : ℝ}
    (hp : 1 < p) (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s₁ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁T : -Real.log T < s₁) (hs₁₂ : s₁ ≤ s₂) :
    let w := similarityTransform p a T x₀ u
    ContinuousOn (fun τ ↦ ∫ y, |w τ y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)
      (Icc s₁ s₂) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T hs₁₂
  obtain ⟨hB_pt, hw_c, _, _, _⟩ := hsub x₀
  have hphi_c : ContinuousOn (scalingPhi p a) (Icc s₁ s₂) := by
    rw [funext (scalingPhi_def p a)]
    exact (Real.continuous_exp.comp (continuous_id.div_const (p - 1))).continuousOn.mul
      (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (hs₁0.trans_le hτ.1).ne')
  obtain ⟨Mphi, hMphi⟩ := isCompact_Icc.exists_bound_of_continuousOn hphi_c
  let Mφ : ℝ := max 1 Mphi
  let M : ℝ := B ^ (p + 1) * max ((Real.log 2) ^ a) ((Real.log (2 + Mφ ^ 2 * B ^ 2)) ^ a)
  have hM_nn : 0 ≤ M := by
    have hlog2 : 0 ≤ (Real.log 2) ^ a := Real.rpow_nonneg (Real.log_pos (by norm_num)).le a
    exact mul_nonneg (by positivity) (le_trans hlog2 (le_max_left _ _))
  refine continuousOn_integral_mul_gaussianWeight_of_bound (fun τ y ↦ |w τ y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a) (C := M) (k := 0) ?_ ?_ ?_
  · intro τ hτ
    have hwτ := (contDiff_three_similarityTransform hp x₀ hu (hs₁T.trans_le hτ.1)).continuous
    have hlogτ : Continuous (fun y ↦ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) :=
      (continuous_const.add (continuous_const.mul (hwτ.pow 2))).log fun y ↦ by
        change 2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2 ≠ 0
        nlinarith [sq_nonneg (scalingPhi p a τ * w τ y)]
    have hlog_pos : ∀ y, 0 < Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := fun y ↦ by
      rw [← mul_pow]; exact log_two_add_sq_pos' _
    exact ((hwτ.abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)).mul
      (hlogτ.rpow_const fun y ↦ Or.inl (hlog_pos y).ne')).aestronglyMeasurable
  · intro τ hτ y
    have hw_r : ContinuousWithinAt (fun r ↦ w r y) (Icc s₁ s₂) τ :=
      hw_c.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r (_ : r ∈ Icc s₁ s₂) ↦ ⟨‹_›, trivial⟩) τ hτ
    have hprod_c : ContinuousWithinAt (fun r ↦ (scalingPhi p a r) ^ 2 * (w r y) ^ 2)
        (Icc s₁ s₂) τ :=
      ContinuousWithinAt.mul (ContinuousWithinAt.pow (hphi_c τ hτ) 2)
        (ContinuousWithinAt.pow hw_r 2)
    have hlog_r : ContinuousWithinAt (fun r ↦ Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2))
        (Icc s₁ s₂) τ :=
      (Real.continuousAt_log (by
        have hpos : (0 : ℝ) < 2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2 := by
          nlinarith [sq_nonneg (scalingPhi p a τ * w τ y)]
        exact hpos.ne')).comp_continuousWithinAt
        (ContinuousWithinAt.add (continuousWithinAt_const (b := (2 : ℝ))) hprod_c)
    have hlog_pos : 0 < Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
      rw [← mul_pow]; exact log_two_add_sq_pos' _
    exact ((hw_r.abs.rpow_const (Or.inr (by linarith : 0 ≤ p + 1))).mul
      (hlog_r.rpow_const (Or.inl hlog_pos.ne')))
  · intro τ hτ y
    have hlog_pos : 0 < Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
      rw [← mul_pow]; exact log_two_add_sq_pos' _
    rw [abs_of_nonneg (by positivity), pow_zero]
    have hwb : |w τ y| ≤ B := (hB_pt τ hτ y).1
    have hwp : |w τ y| ^ (p + 1) ≤ B ^ (p + 1) :=
      Real.rpow_le_rpow (abs_nonneg _) hwb (by linarith)
    have hpb : |scalingPhi p a τ| ≤ Mφ :=
      (Real.norm_eq_abs _ ▸ hMphi τ hτ).trans (le_max_right _ _)
    have hL_hi : Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) ≤
        Real.log (2 + Mφ ^ 2 * B ^ 2) := by
      apply Real.log_le_log (by nlinarith [sq_nonneg (scalingPhi p a τ * w τ y)])
      have h1 : (scalingPhi p a τ) ^ 2 ≤ Mφ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpb 2
      have h2 : (w τ y) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwb 2
      nlinarith [sq_nonneg Mφ, sq_nonneg B]
    have hLa : (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a ≤
        max ((Real.log 2) ^ a) ((Real.log (2 + Mφ ^ 2 * B ^ 2)) ^ a) := by
      rcases le_or_gt 0 a with ha | ha
      · exact (Real.rpow_le_rpow hlog_pos.le hL_hi ha).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num))
          (Real.log_le_log (by norm_num)
            (by nlinarith [sq_nonneg (scalingPhi p a τ * w τ y)])) ha.le).trans (le_max_left _ _)
    have hmul := mul_le_mul hwp hLa (Real.rpow_nonneg hlog_pos.le a) (by positivity)
    exact hmul.trans (by dsimp only [M]; nlinarith [hM_nn])

/-! ### Parametric differentiation and weighted PDE identities -/

/-- Parametric differentiation of $\tau \mapsto \int (w(\tau, y))^2 \omega(y)\,dy$ at $s$ for any
measurable weight $\omega$ dominated by a constant multiple of `gaussianWeight`. -/
theorem hasDerivAt_integral_sq_mul_weight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s)
    {wt : EuclideanSpace ℝ (Fin N) → ℝ} (hwt_meas : AEStronglyMeasurable wt volume)
    (hwt_bd : ∃ M ≥ 0, ∀ y, |wt y| ≤ M * gaussianWeight y) :
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun τ ↦ ∫ y, (w τ y) ^ 2 * wt y)
      (2 * ∫ y, w s y * deriv (fun τ ↦ w τ y) s * wt y) s := by
  intro w
  obtain ⟨M, hM0, hM⟩ := hwt_bd
  let s₁ : ℝ := (max 0 (-Real.log T) + s) / 2
  let s₂ : ℝ := s + 1
  have hs₁0 : 0 < s₁ := by dsimp only [s₁]; linarith [le_max_left (0 : ℝ) (-Real.log T)]
  have hs₁T : -Real.log T < s₁ := by
    dsimp only [s₁]; linarith [le_max_right (0 : ℝ) (-Real.log T)]
  have hs_in : s ∈ Ioo s₁ s₂ :=
    ⟨by dsimp only [s₁]; linarith [max_lt hs0 hsT], lt_add_one s⟩
  obtain ⟨B, hB_pos, hsub⟩ :=
    exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T (hs_in.1.trans hs_in.2).le
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  let F : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun τ y ↦ (w τ y) ^ 2 * wt y
  let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun τ y ↦ 2 * (w τ y * deriv (fun r ↦ w r y) τ * wt y)
  let bound : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ 2 * B ^ 2 * M * (1 + ‖y‖ ^ 1) * gaussianWeight y
  have hnhds : Ioo s₁ s₂ ∈ 𝓝 s := Ioo_mem_nhds hs_in.1 hs_in.2
  have hF_meas : ∀ᶠ τ in 𝓝 s, AEStronglyMeasurable (F τ) volume := by
    filter_upwards [hnhds] with τ hτ
    exact (((contDiff_three_similarityTransform hp x₀ hu
      (hs₁T.trans hτ.1)).continuous.pow 2).aestronglyMeasurable).mul hwt_meas
  have hFs_int : Integrable (F s) volume := by
    refine (integrable_gaussianWeight.const_mul (B ^ 2 * M)).mono'
      ((((contDiff_three_similarityTransform hp x₀ hu
        hsT).continuous.pow 2).aestronglyMeasurable).mul hwt_meas) (ae_of_all _ fun y ↦ ?_)
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hw_sq : (w s y) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_pt s ⟨hs_in.1.le, hs_in.2.le⟩ y).1 2
    exact (mul_le_mul hw_sq (hM y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hF'_meas : AEStronglyMeasurable (F' s) volume :=
    continuous_const.aestronglyMeasurable.mul
      ((((contDiff_three_similarityTransform hp x₀ hu hsT).continuous.mul
        (contDiff_one_deriv_similarityTransform hp x₀ hu hs0 hsT).continuous
        ).aestronglyMeasurable).mul hwt_meas)
  have hbound_int : Integrable bound volume :=
    integrable_cont_gaussianWeight (C := 2 * B ^ 2 * M) (k := 1)
      (continuous_const.mul (continuous_const.add (continuous_norm.pow 1)))
      fun y ↦ by rw [abs_of_nonneg (by positivity)]
  have h_bound : ∀ᵐ y ∂volume, ∀ τ ∈ Ioo s₁ s₂, ‖F' τ y‖ ≤ bound y :=
    ae_of_all _ fun y τ hτ ↦ by
      obtain ⟨hw_b, _, _, _, _, hdt_b, _⟩ := hB_pt τ ⟨hτ.1.le, hτ.2.le⟩ y
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        pow_one]
      have h1 := mul_le_mul hw_b hdt_b (abs_nonneg _) hB_pos.le
      have h2 := mul_le_mul h1 (hM y) (abs_nonneg _) (by positivity)
      linarith
  have h_diff : ∀ᵐ y ∂volume, ∀ τ ∈ Ioo s₁ s₂, HasDerivAt (F · y) (F' τ y) τ :=
    ae_of_all _ fun y τ hτ ↦ by
      have hd := hasDerivAt_similarityTransform hp x₀ hu (hs₁0.trans hτ.1) (hs₁T.trans hτ.1) y
      have hd_eq : HasDerivAt (fun r ↦ w r y) (deriv (fun r ↦ w r y) τ) τ := hd.deriv ▸ hd
      refine ((hd_eq.pow 2).mul_const (wt y)).congr_deriv ?_
      dsimp only [F']; ring
  obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hF_meas
    hFs_int hF'_meas h_bound hbound_int h_diff
  refine hder.congr_deriv ?_
  dsimp only [F']; rw [integral_const_mul]

/-- Parametric differentiation of $\tau \mapsto \int (w(\tau, y))^2 \rho(y)\,dy$ at $s$. -/
theorem hasDerivAt_integral_sq_mul_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun τ ↦ ∫ y, (w τ y) ^ 2 * gaussianWeight y)
      (2 * ∫ y, w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) s :=
  hasDerivAt_integral_sq_mul_weight hp x₀ hu hs0 hsT
    contDiff_gaussianWeight.continuous.aestronglyMeasurable
    ⟨1, zero_le_one, fun y ↦ by rw [one_mul, abs_of_pos (gaussianWeight_pos y)]⟩

/-- Weighted identity obtained by testing the similarity parabolic equation against
$w(s, y) (\psi(y))^2 \rho(y)$ and integrating by parts over $\mathbb{R}^N$. -/
theorem integral_mul_deriv_similarityTransform_eq {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψ_bd : ∃ M ≥ 0, ∀ y, |ψ y| ≤ M ∧ ‖∇ ψ y‖ ≤ M)
    {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    ∫ y, w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 * gaussianWeight y =
      -(∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y) -
        2 * (∫ y, w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) -
        1 / (p - 1) * (1 - a / s) * (∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
        s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
          gaussianWeight y := by
  intro w
  obtain ⟨M, hM0, hM⟩ := hψ_bd
  obtain ⟨B, hB_pos, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  have hBs := fun y ↦ hB_pt s ⟨le_rfl, le_rfl⟩ y
  have hw3 : ContDiff ℝ 3 (w s) := contDiff_three_similarityTransform hp x₀ hu hsT
  have hw2 : ContDiff ℝ 2 (w s) := hw3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hw1 : ContDiff ℝ 1 (w s) := hw3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ w s y * (ψ y) ^ 2
  have hφ : ContDiff ℝ 1 φ := hw1.mul (by simpa [sq] using hψ.mul hψ)
  have hψ_sq : ∀ y, (ψ y) ^ 2 ≤ M ^ 2 := fun y ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y).1 2
  let Cφ : ℝ := 3 * B * M ^ 2 + 3 * B * M
  have hCφ_nn : 0 ≤ Cφ := by dsimp only [Cφ]; positivity
  have hibp := integral_laplacian_sub_half_inner_mul_gaussianWeight hw2 hφ hB_pos.le
    hCφ_nn (k := 0) (fun y ↦ (hBs y).2.1) (fun y ↦ (hBs y).2.2.1)
    (fun y ↦ by
      dsimp only [φ]; rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_zero]
      have hm := mul_le_mul (hBs y).1 (hψ_sq y) (sq_nonneg _) hB_pos.le
      have : B * M ^ 2 ≤ Cφ := by dsimp only [Cφ]; nlinarith [mul_nonneg hB_pos.le hM0]
      nlinarith [hCφ_nn])
    (fun y ↦ by
      dsimp only [φ]; rw [hasGradientAt_mul_sq hw1 hψ y, pow_zero]
      have hn1 : ‖(ψ y) ^ 2 • ∇ (w s) y‖ ≤ M ^ 2 * B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ψ y))]
        exact mul_le_mul (hψ_sq y) (hBs y).2.1 (norm_nonneg _) (sq_nonneg M)
      have hn2 : ‖(2 * w s y * ψ y) • ∇ ψ y‖ ≤ 2 * B * M ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm := mul_le_mul (mul_le_mul (hBs y).1 (hM y).1 (abs_nonneg _) hB_pos.le)
          (hM y).2 (norm_nonneg _) (mul_nonneg hB_pos.le hM0)
        nlinarith
      have hbd : 3 * B * M ^ 2 ≤ Cφ := by dsimp only [Cφ]; nlinarith [mul_nonneg hB_pos.le hM0]
      exact (norm_add_le _ _).trans (by nlinarith [hCφ_nn]))
  have hgrad_w : Continuous (∇ (w s)) :=
    (toDual ℝ _).symm.continuous.comp (hw2.continuous_fderiv (by norm_num))
  have hgrad_ψ : Continuous (∇ ψ) :=
    (toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have hint_g1 : Integrable (fun y ↦ ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y) :=
    integrable_cont_gaussianWeight (C := B ^ 2 * M ^ 2) (k := 0)
      ((hgrad_w.norm.pow 2).mul (hψ.continuous.pow 2)) fun y ↦ by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), pow_zero]
        have hsq : ‖∇ (w s) y‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hBs y).2.1 2
        have hm := mul_le_mul hsq (hψ_sq y) (sq_nonneg _) (sq_nonneg B)
        nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg M)]
  have hint_g2 : Integrable (fun y ↦ w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) :=
    integrable_cont_gaussianWeight (C := B ^ 2 * M ^ 2) (k := 0)
      ((hw1.continuous.mul hψ.continuous).mul (hgrad_w.inner hgrad_ψ)) fun y ↦ by
        rw [abs_mul, abs_mul, pow_zero]
        have h1 := mul_le_mul (hBs y).1 (hM y).1 (abs_nonneg _) hB_pos.le
        have h2 : |⟪∇ (w s) y, ∇ ψ y⟫_ℝ| ≤ B * M :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hBs y).2.1 (hM y).2 (norm_nonneg _) hB_pos.le)
        have hm := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hB_pos.le hM0)
        nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg M)]
  have hint_w2 : Integrable (fun y ↦ (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) :=
    integrable_cont_gaussianWeight (C := B ^ 2 * M ^ 2) (k := 0)
      ((hw1.continuous.pow 2).mul (hψ.continuous.pow 2)) fun y ↦ by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), pow_zero]
        have hw_sq : (w s y) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBs y).1 2
        have hm := mul_le_mul hw_sq (hψ_sq y) (sq_nonneg _) (sq_nonneg B)
        nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg M)]
  have hint_nl : Integrable (fun y ↦ |w s y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
      (ψ y) ^ 2 * gaussianWeight y) := by
    have hlog_pos : ∀ y, 0 < Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := fun y ↦
      Real.log_pos (by nlinarith [sq_nonneg (scalingPhi p a s * w s y)])
    let Lmax : ℝ := Real.log (2 + (scalingPhi p a s) ^ 2 * B ^ 2)
    have hLmax_pos : 0 < Lmax := by
      dsimp only [Lmax]; exact Real.log_pos (by nlinarith [sq_nonneg (scalingPhi p a s * B)])
    let Mlog : ℝ := (Real.log 2) ^ a + Lmax ^ a
    refine integrable_cont_gaussianWeight (C := B ^ (p + 1) * Mlog * M ^ 2) (k := 0)
      (((hw1.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        (((continuous_const.add (continuous_const.mul (hw1.continuous.pow 2))).log
          fun y ↦ (by
            have hpos : (0 : ℝ) < 2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2 := by
              nlinarith [sq_nonneg (scalingPhi p a s * w s y)]
            exact hpos.ne')).rpow_const fun y ↦ Or.inl (hlog_pos y).ne')).mul
        (hψ.continuous.pow 2)) fun y ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (hlog_pos y).le _), abs_of_nonneg (sq_nonneg (ψ y)), pow_zero]
    have h2 : (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a ≤ Mlog := by
      have hlo : Real.log 2 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (scalingPhi p a s * w s y)])
      have hhi : Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) ≤ Lmax := by
        dsimp only [Lmax]; refine Real.log_le_log (by positivity) ?_
        have hw_sq : (w s y) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBs y).1 2
        nlinarith [sq_nonneg (scalingPhi p a s)]
      rcases le_or_gt 0 a with ha | ha
      · linarith [Real.rpow_le_rpow (hlog_pos y).le hhi ha,
          Real.rpow_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le a]
      · linarith [Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num)) hlo ha.le,
          Real.rpow_nonneg hLmax_pos.le a]
    have hMlog_nn : 0 ≤ Mlog := by
      dsimp only [Mlog]; exact add_nonneg (Real.rpow_nonneg (Real.log_pos (by norm_num)).le _)
        (Real.rpow_nonneg hLmax_pos.le _)
    have h12 := mul_le_mul
      (Real.rpow_le_rpow (abs_nonneg _) (hBs y).1 (z := p + 1) (by linarith)) h2
      (Real.rpow_nonneg (hlog_pos y).le a) (by positivity)
    have hm := mul_le_mul h12 (hψ_sq y) (sq_nonneg _) (by positivity)
    have hRHS_nn : 0 ≤ B ^ (p + 1) * Mlog * M ^ 2 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hB_pos.le (p + 1)) hMlog_nn) (sq_nonneg M)
    have hmul_le : B ^ (p + 1) * Mlog * M ^ 2 ≤ B ^ (p + 1) * Mlog * M ^ 2 * (1 + (‖y‖ ^ 0)) := by
      rw [pow_zero]
      linarith
    exact hm.trans hmul_le
  have hint_ou : Integrable (fun y ↦ (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y *
      gaussianWeight y) :=
    integrable_cont_gaussianWeight (C := B ^ 2 * M ^ 2) (k := 1)
      ((((hw3.laplacian (m := 1) (by norm_num)).continuous.sub
        (continuous_const.mul (continuous_id.inner hgrad_w))).mul hφ.continuous)) fun y ↦ by
        rw [abs_mul, pow_one]
        have hou : |Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ| ≤ B * (1 + ‖y‖) := by
          have hin : |1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ| ≤ B * ‖y‖ := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have := (abs_real_inner_le_norm y (∇ (w s) y)).trans
              (mul_le_mul_of_nonneg_left (hBs y).2.1 (norm_nonneg y))
            linarith [mul_nonneg hB_pos.le (norm_nonneg y)]
          exact (abs_sub _ _).trans (by linarith [(hBs y).2.2.2.1])
        have hφ_b : |φ y| ≤ B * M ^ 2 := by
          dsimp only [φ]; rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ y))]
          exact mul_le_mul (hBs y).1 (hψ_sq y) (sq_nonneg _) hB_pos.le
        exact (mul_le_mul hou hφ_b (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hpt : ∀ y, w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 * gaussianWeight y =
      (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
        1 / (p - 1) * (1 - a / s) * ((w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
        s ^ (-a) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
          gaussianWeight y) := fun y ↦ by
    rw [deriv_similarityTransform_eq hp x₀ hu hs0 hsT y]
    dsimp only [φ]
    linear_combination
      (w s y * nonlinearity p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y) *
        (exp_mul_scalingPhi_eq hp a hs0).symm +
      ((ψ y) ^ 2 * gaussianWeight y) * scaling_nonlinearity_identity hp a hs0 (w s y)
  have hgrad_phi : ∀ y, ⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y =
      ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y +
        2 * (w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) := fun y ↦ by
    dsimp only [φ]
    rw [hasGradientAt_mul_sq hw1 hψ y, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hibp_rw : ∫ y, (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y =
      -(∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y) -
        2 * (∫ y, w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) := by
    rw [hibp, integral_congr_ae (ae_of_all _ hgrad_phi)]
    have ha := integral_add hint_g1 (hint_g2.const_mul 2)
    have hlhs : (∫ y, (‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y +
        2 * (w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y))) =
        (∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
        ∫ y, 2 * (w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) := by
      convert ha using 1
    have hcm := integral_const_mul (μ := volume) (2 : ℝ)
      (fun y ↦ w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y)
    rw [hlhs, show (∫ y, 2 * (w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y)) =
      2 * ∫ y, w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y from by
        simpa only [mul_assoc] using hcm]
    ring
  let I_ou := ∫ y, (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y
  let I_w2 := ∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y
  let I_nl := ∫ y, |w s y| ^ (p + 1) *
    (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 * gaussianWeight y
  have h_sub_int : ∫ y, ((Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
      1 / (p - 1) * (1 - a / s) * ((w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y)) =
      I_ou - 1 / (p - 1) * (1 - a / s) * I_w2 := by
    have h_s := integral_sub hint_ou (hint_w2.const_mul (1 / (p - 1) * (1 - a / s)))
    have h_lhs : (∫ y, ((Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
        1 / (p - 1) * (1 - a / s) * ((w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y))) =
        (∫ y, (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y) -
        ∫ y, 1 / (p - 1) * (1 - a / s) * ((w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) := by
      convert h_s using 1
    rw [h_lhs, integral_const_mul]
  have h1 : ∫ y, ((Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
      1 / (p - 1) * (1 - a / s) * ((w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
      s ^ (-a) * (|w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
        gaussianWeight y)) =
      I_ou - 1 / (p - 1) * (1 - a / s) * I_w2 + s ^ (-a) * I_nl := by
    have h_a := integral_add (hint_ou.sub (hint_w2.const_mul (1 / (p - 1) * (1 - a / s))))
      (hint_nl.const_mul (s ^ (-a)))
    have h_lhs : (∫ y, ((Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
        1 / (p - 1) * (1 - a / s) * ((w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
        s ^ (-a) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
          gaussianWeight y))) =
        (∫ y, ((Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
          1 / (p - 1) * (1 - a / s) * ((w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y))) +
        ∫ y, s ^ (-a) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
          gaussianWeight y) := by
      convert h_a using 1
    rw [h_lhs, h_sub_int, integral_const_mul]
  calc ∫ y, w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 * gaussianWeight y
      = ∫ y, ((Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
          1 / (p - 1) * (1 - a / s) * ((w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
          s ^ (-a) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
            gaussianWeight y)) := integral_congr_ae (ae_of_all _ hpt)
    _ = I_ou - 1 / (p - 1) * (1 - a / s) * I_w2 + s ^ (-a) * I_nl := h1
    _ = (-(∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y) -
          2 * (∫ y, w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y)) -
          1 / (p - 1) * (1 - a / s) * I_w2 + s ^ (-a) * I_nl :=
        congrArg (fun x ↦ x - 1 / (p - 1) * (1 - a / s) * I_w2 + s ^ (-a) * I_nl) hibp_rw
    _ = -(∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y) -
          2 * (∫ y, w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) -
          1 / (p - 1) * (1 - a / s) * (∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
          s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
            gaussianWeight y := by
        dsimp only [I_w2, I_nl]

/-- Global Gaussian identity obtained by testing the similarity parabolic equation against
$w(s, y) \rho(y)$ and integrating by parts over $\mathbb{R}^N$. -/
theorem integral_mul_deriv_similarityTransform_gaussianWeight_eq {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    ∫ y, w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y =
      -(∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
        1 / (p - 1) * (1 - a / s) * (∫ y, (w s y) ^ 2 * gaussianWeight y) +
        s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y := by
  have hg1 : ∀ y : EuclideanSpace ℝ (Fin N),
      ∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) y = 0 := fun y ↦ by simp [gradient]
  have h := integral_mul_deriv_similarityTransform_eq hp x₀ hu
    (ψ := fun _ ↦ 1) contDiff_const
    ⟨1, zero_le_one, fun y ↦ ⟨by norm_num, by simp [hg1]⟩⟩ hs0 hsT
  simp only [hg1, one_pow, mul_one, inner_zero_right, mul_zero, zero_mul] at h
  have hz : (∫ _ : EuclideanSpace ℝ (Fin N), (0 : ℝ)) = 0 := integral_zero _ _
  rw [hz, mul_zero, sub_zero] at h
  exact h

end Papers.arxiv_2102_00768

end
