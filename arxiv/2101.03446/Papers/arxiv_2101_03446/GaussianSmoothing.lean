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

public import Papers.arxiv_2101_03446.GradientMoments

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Mollification and Smooth Kernel Convolution Calculus

Defines the isotropic Gaussian smoothing `gaussianSmooth ε f x = E[f(x + ε Z)]` against
`stdGaussian (Euc d)`, establishes preservation of `m`-strong convexity and `M`-Lipschitz
gradient (`strongConvexOn_gaussianSmooth`, `hasLipschitzGrad_gaussianSmooth`), and proves
parametric `C^2` differentiation (`conv_smooth_hasFDerivAt_and_c2`) for linearly growing
continuous convolutions against the `d`-dimensional Gaussian density `gaussKernel ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section GaussianSmoothingCore

/-- Gaussian mollification `f_ε(x) = E[f(x + ε Z)]` with `Z ~ N(0, I_d)`. -/
noncomputable def gaussianSmooth {d : ℕ} (ε : ℝ) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ z : Euc d, f (x + ε • z) ∂(stdGaussian (Euc d))

lemma gaussianSmooth_def {d : ℕ} (ε : ℝ) (f : Euc d → ℝ) (x : Euc d) :
    gaussianSmooth ε f x = ∫ z : Euc d, f (x + ε • z) ∂(stdGaussian (Euc d)) :=
  rfl

lemma stdGaussian_density_eq {d : ℕ} :
    stdGaussian (Euc d) =
      volume.withDensity (fun z : Euc d ↦
        ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))) := by
  simpa using TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d)

lemma integrable_rpow_norm_stdGaussian {d : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z : Euc d ↦ ‖z‖ ^ p) (stdGaussian (Euc d)) := by
  rw [stdGaussian_density_eq]
  refine (integrable_withDensity_iff (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
    ?_
  let c : ℝ := (2 * π) ^ (-(d : ℝ) / 2)
  have heq : (fun z : Euc d ↦
      ‖z‖ ^ p * (ENNReal.ofReal (c * Real.exp (-‖z‖ ^ 2 / 2))).toReal) =
      fun z : Euc d ↦ c * (‖z‖ ^ p * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
    ext z
    have hnn : 0 ≤ c * Real.exp (-‖z‖ ^ 2 / 2) := by positivity
    rw [ENNReal.toReal_ofReal hnn]
    rw [show -‖z‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖z‖ ^ 2 by ring]
    ring
  rw [heq]
  exact (integrable_rpow_norm_mul_exp_neg_sq (d := d) one_half_pos hp).const_mul c

lemma integrable_id_stdGaussian {d : ℕ} :
    Integrable (fun z : Euc d ↦ z) (stdGaussian (Euc d)) := by
  refine (integrable_rpow_norm_stdGaussian (d := d) zero_le_one).mono'
    continuous_id.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  simp [Real.rpow_one]

lemma integrable_stdGaussian_apply_add_smul {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) (ε : ℝ) :
    Integrable (fun z : Euc d ↦ f (x + ε • z)) (stdGaussian (Euc d)) := by
  have hm := hf.hm
  have hM := hf.hM
  let C₀ := f 0 - ‖gradient f 0‖ ^ 2 / m
  let B₀ := |C₀| + |f 0| + ‖gradient f 0‖ * ‖x‖ + M * ‖x‖ ^ 2
  let B₁ := |ε| * ‖gradient f 0‖
  let B₂ := ε ^ 2 * M
  have hint_dom : Integrable (fun z : Euc d ↦ B₀ + B₁ * ‖z‖ + B₂ * ‖z‖ ^ 2)
      (stdGaussian (Euc d)) :=
    ((integrable_const B₀).add ((integrable_rpow_norm_stdGaussian zero_le_one).congr
      (.of_forall fun z ↦ by simp) |>.const_mul B₁)).add
      ((integrable_rpow_norm_stdGaussian (by norm_num : (0 : ℝ) ≤ 2)).congr
        (.of_forall fun z ↦ by simp) |>.const_mul B₂)
  refine hint_dom.mono'
    ((hf.contDiff.continuous.comp (continuous_const.add
      (continuous_id.const_smul ε))).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  have hlow := hf.quad_lower_bound (x + ε • z)
  have hupp := hf.quad_upper_bound (x + ε • z)
  have hnorm_tri : ‖x + ε • z‖ ≤ ‖x‖ + |ε| * ‖z‖ := by
    calc ‖x + ε • z‖ ≤ ‖x‖ + ‖ε • z‖ := norm_add_le _ _
      _ = ‖x‖ + |ε| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hcs : ⟪gradient f 0, x + ε • z⟫_ℝ ≤ ‖gradient f 0‖ * (‖x‖ + |ε| * ‖z‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm_tri (norm_nonneg _))
  have hnorm_sq : ‖x + ε • z‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ε ^ 2 * ‖z‖ ^ 2 := by
    calc ‖x + ε • z‖ ^ 2 ≤ (‖x‖ + |ε| * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_tri 2
      _ ≤ 2 * ‖x‖ ^ 2 + 2 * (|ε| * ‖z‖) ^ 2 := by nlinarith [sq_nonneg (‖x‖ - |ε| * ‖z‖)]
      _ = 2 * ‖x‖ ^ 2 + 2 * ε ^ 2 * ‖z‖ ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hlow' : -(B₀ + B₁ * ‖z‖ + B₂ * ‖z‖ ^ 2) ≤ f (x + ε • z) := by
    have hnn : 0 ≤ (m / 4) * ‖x + ε • z‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hC₀ : -|C₀| ≤ C₀ := neg_abs_le C₀
    have hB : |C₀| ≤ B₀ + B₁ * ‖z‖ + B₂ * ‖z‖ ^ 2 := by
      dsimp only [B₀, B₁, B₂]
      have h1 : 0 ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + M * ‖x‖ ^ 2 := by positivity
      have h2 : 0 ≤ |ε| * ‖gradient f 0‖ * ‖z‖ := by positivity
      have h3 : 0 ≤ ε ^ 2 * M * ‖z‖ ^ 2 := by positivity
      linarith
    linarith
  have hupp' : f (x + ε • z) ≤ B₀ + B₁ * ‖z‖ + B₂ * ‖z‖ ^ 2 := by
    have h1 : f 0 ≤ |f 0| := le_abs_self _
    have h2 : (M / 2) * ‖x + ε • z‖ ^ 2 ≤ (M / 2) * (2 * ‖x‖ ^ 2 + 2 * ε ^ 2 * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    have h3 : 0 ≤ |C₀| := abs_nonneg _
    dsimp only [B₀, B₁, B₂]
    linarith
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hlow', hupp'⟩

lemma integrable_stdGaussian_grad_add_smul {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) (ε : ℝ) :
    Integrable (fun z : Euc d ↦ gradient f (x + ε • z)) (stdGaussian (Euc d)) := by
  have hM := hf.hM
  have hint_dom : Integrable (fun z : Euc d ↦
      (‖gradient f 0‖ + M * ‖x‖) + (M * |ε|) * ‖z‖) (stdGaussian (Euc d)) :=
    (integrable_const _).add ((integrable_rpow_norm_stdGaussian zero_le_one).congr
      (.of_forall fun z ↦ by simp) |>.const_mul _)
  refine hint_dom.mono'
    ((hf.lipschitzWith_gradient.continuous.comp (continuous_const.add
      (continuous_id.const_smul ε))).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  have hlin := hf.norm_gradient_le_linear (x + ε • z)
  have htri : ‖x + ε • z‖ ≤ ‖x‖ + |ε| * ‖z‖ := by
    calc ‖x + ε • z‖ ≤ ‖x‖ + ‖ε • z‖ := norm_add_le _ _
      _ = ‖x‖ + |ε| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
  nlinarith

lemma strongConvexOn_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (ε : ℝ) :
    StrongConvexOn univ m (gaussianSmooth ε f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hx := integrable_stdGaussian_apply_add_smul hf x ε
  have hy := integrable_stdGaussian_apply_add_smul hf y ε
  have hpt : ∀ z : Euc d,
      f ((a • x + b • y) + ε • z) ≤
        a * f (x + ε • z) + b * f (y + ε • z) - a * b * (m / 2 * ‖x - y‖ ^ 2) := fun z ↦ by
    have hsc := hf.strongConvex.2 (mem_univ (x + ε • z)) (mem_univ (y + ε • z)) ha hb hab
    have hcomb : a • (x + ε • z) + b • (y + ε • z) = (a • x + b • y) + ε • z := by
      calc a • (x + ε • z) + b • (y + ε • z)
          = (a • x + b • y) + (a + b) • (ε • z) := by rw [smul_add, smul_add, add_smul]; abel
        _ = (a • x + b • y) + ε • z := by rw [hab, one_smul]
    have hdiff : (x + ε • z) - (y + ε • z) = x - y := by abel
    rw [hcomb, hdiff] at hsc
    simpa [smul_eq_mul] using hsc
  have hcomb_int := integrable_stdGaussian_apply_add_smul hf (a • x + b • y) ε
  have hlin_int : Integrable (fun z : Euc d ↦ a * f (x + ε • z) + b * f (y + ε • z))
      (stdGaussian (Euc d)) := (hx.const_mul a).add (hy.const_mul b)
  have hrhs_int : Integrable (fun z : Euc d ↦
      a * f (x + ε • z) + b * f (y + ε • z) - a * b * (m / 2 * ‖x - y‖ ^ 2))
      (stdGaussian (Euc d)) := hlin_int.sub (integrable_const _)
  have hint := integral_mono hcomb_int hrhs_int hpt
  have hrhs_eq : ∫ z : Euc d,
      (a * f (x + ε • z) + b * f (y + ε • z) - a * b * (m / 2 * ‖x - y‖ ^ 2))
        ∂(stdGaussian (Euc d)) =
      a * gaussianSmooth ε f x + b * gaussianSmooth ε f y -
        a * b * (m / 2 * ‖x - y‖ ^ 2) := by
    rw [integral_sub hlin_int (integrable_const _),
      integral_add (hx.const_mul a) (hy.const_mul b),
      integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    rfl
  rw [hrhs_eq] at hint
  simpa [gaussianSmooth_def, smul_eq_mul] using hint

lemma hasFDerivAt_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (ε : ℝ) (x₀ : Euc d) :
    HasFDerivAt (gaussianSmooth ε f)
      (innerSL ℝ (∫ z : Euc d, gradient f (x₀ + ε • z) ∂(stdGaussian (Euc d)))) x₀ := by
  let F : Euc d → Euc d → ℝ := fun x z ↦ f (x + ε • z)
  let F' : Euc d → Euc d → (Euc d →L[ℝ] ℝ) := fun x z ↦ innerSL ℝ (gradient f (x + ε • z))
  let bound : Euc d → ℝ := fun z ↦ (‖gradient f 0‖ + M * (‖x₀‖ + 1)) + (M * |ε|) * ‖z‖
  have hM := hf.hM
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (stdGaussian (Euc d)) :=
    Eventually.of_forall fun x ↦
      (hf.contDiff.continuous.comp (continuous_const.add
        (continuous_id.const_smul ε))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) (stdGaussian (Euc d)) :=
    integrable_stdGaussian_apply_add_smul hf x₀ ε
  have hF'_meas : AEStronglyMeasurable (F' x₀) (stdGaussian (Euc d)) :=
    ((innerSL ℝ : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)).continuous.comp
      (hf.lipschitzWith_gradient.continuous.comp (continuous_const.add
        (continuous_id.const_smul ε)))).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂(stdGaussian (Euc d)), ∀ x ∈ ball x₀ 1, ‖F' x z‖ ≤ bound z := by
    refine .of_forall fun z x hx ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + 1 := by ring
    have htri : ‖x + ε • z‖ ≤ (‖x₀‖ + 1) + |ε| * ‖z‖ := by
      calc ‖x + ε • z‖ ≤ ‖x‖ + ‖ε • z‖ := norm_add_le _ _
        _ = ‖x‖ + |ε| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (‖x₀‖ + 1) + |ε| * ‖z‖ := by linarith
    have hgrad := hf.norm_gradient_le_linear (x + ε • z)
    dsimp only [F', bound]
    rw [innerSL_apply_norm]
    nlinarith
  have h_bint : Integrable bound (stdGaussian (Euc d)) :=
    (integrable_const _).add ((integrable_rpow_norm_stdGaussian zero_le_one).congr
      (.of_forall fun z ↦ by simp) |>.const_mul _)
  have h_diff : ∀ᵐ z ∂(stdGaussian (Euc d)), ∀ x ∈ ball x₀ 1,
      HasFDerivAt (F · z) (F' x z) x := by
    refine .of_forall fun z x _ ↦ ?_
    have hadd : HasFDerivAt (fun y : Euc d ↦ y + ε • z) (ContinuousLinearMap.id ℝ (Euc d)) x :=
      (hasFDerivAt_id x).add_const (ε • z)
    have hcomp : HasFDerivAt (F · z)
        ((innerSL ℝ (gradient f (x + ε • z))).comp (ContinuousLinearMap.id ℝ (Euc d))) x :=
      (hf.hasFDerivAt_gradient (x + ε • z)).comp x hadd
    exact hcomp.congr_fderiv (by ext v; simp [F'])
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound h_bint h_diff
  have hcomm : ∫ z : Euc d, innerSL ℝ (gradient f (x₀ + ε • z)) ∂(stdGaussian (Euc d)) =
      innerSL ℝ (∫ z : Euc d, gradient f (x₀ + ε • z) ∂(stdGaussian (Euc d))) :=
    (innerSL ℝ : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)).integral_comp_comm
      (integrable_stdGaussian_grad_add_smul hf x₀ ε)
  rw [hcomm] at hfd
  exact hfd

lemma gradient_gaussianSmooth_eq {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (ε : ℝ) (x : Euc d) :
    gradient (gaussianSmooth ε f) x =
      ∫ z : Euc d, gradient f (x + ε • z) ∂(stdGaussian (Euc d)) := by
  have hfd := hasFDerivAt_gaussianSmooth hf ε x
  exact hfd.hasGradientAt.gradient.trans ((InnerProductSpace.toDual ℝ (Euc d)).symm_apply_apply _)

lemma hasLipschitzGrad_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (ε : ℝ) :
    TauCeti.HasLipschitzGrad M (gaussianSmooth ε f) (gradient (gaussianSmooth ε f)) := by
  refine ⟨hf.hM, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [← gradient_gaussianSmooth_eq hf ε x] using hasFDerivAt_gaussianSmooth hf ε x
  · rw [gradient_gaussianSmooth_eq hf ε x, gradient_gaussianSmooth_eq hf ε y]
    have hx := integrable_stdGaussian_grad_add_smul hf x ε
    have hy := integrable_stdGaussian_grad_add_smul hf y ε
    rw [← integral_sub hx hy]
    calc ‖∫ z : Euc d, (gradient f (x + ε • z) - gradient f (y + ε • z)) ∂(stdGaussian (Euc d))‖
        ≤ ∫ z : Euc d, M * ‖x - y‖ ∂(stdGaussian (Euc d)) := by
          refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun z ↦ ?_)
          have h := hf.norm_gradient_sub_le (x + ε • z) (y + ε • z)
          rwa [show (x + ε • z) - (y + ε • z) = x - y by abel] at h
      _ = M * ‖x - y‖ := by simp

end GaussianSmoothingCore

section SmoothKernelDerivatives

private lemma norm_smulRight_le' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (v : F) :
    ‖c.smulRight v‖ ≤ ‖c‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |c u| * ‖v‖ ≤ (‖c‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (c.le_opNorm u) (norm_nonneg v)
    _ = ‖c‖ * ‖v‖ * ‖u‖ := by ring

/-- Normalized isotropic `d`-dimensional Gaussian mollifier kernel
`K_ε(w) = (2π)^{-d/2} ε^{-d} exp(-‖w‖² / (2 ε²))` on `Euc d`. -/
noncomputable def gaussKernel {d : ℕ} (ε : ℝ) (w : Euc d) : ℝ :=
  let c : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹
  let a : ℝ := (2 * ε ^ 2)⁻¹
  c * Real.exp (-a * ‖w‖ ^ 2)

lemma gaussKernel_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Euc d) :
    0 ≤ gaussKernel ε w := by
  unfold gaussKernel
  positivity

lemma gaussKernel_neg {d : ℕ} (ε : ℝ) (w : Euc d) :
    gaussKernel ε (-w) = gaussKernel ε w := by
  simp [gaussKernel]

/-- Riesz isometric isomorphism `Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)` viewed as a continuous linear map. -/
noncomputable def toDualCLM (d : ℕ) : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ (Euc d)).toContinuousLinearEquiv.toContinuousLinearMap

lemma toDualCLM_apply (d : ℕ) (w : Euc d) :
    toDualCLM d w = innerSL ℝ w := rfl

/-- First Fréchet derivative `D K_ε(w)` of the Gaussian mollifier kernel `gaussKernel ε`. -/
noncomputable def gaussKernelD1 {d : ℕ} (ε : ℝ) (w : Euc d) : Euc d →L[ℝ] ℝ :=
  (-(2 * ε ^ 2)⁻¹ * 2 * gaussKernel ε w) • innerSL ℝ w

/-- Second Fréchet derivative `D² K_ε(w)` of the Gaussian mollifier kernel `gaussKernel ε`. -/
noncomputable def gaussKernelD2 {d : ℕ} (ε : ℝ) (w : Euc d) :
    Euc d →L[ℝ] (Euc d →L[ℝ] ℝ) :=
  let a : ℝ := (2 * ε ^ 2)⁻¹
  (-2 * a * gaussKernel ε w) • toDualCLM d +
    ((-2 * a) • gaussKernelD1 ε w).smulRight (innerSL ℝ w)

private lemma hasFDerivAt_gaussKernel {d : ℕ} (ε : ℝ) (w : Euc d) :
    HasFDerivAt (gaussKernel ε) (gaussKernelD1 ε w) w := by
  let c : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹
  let a : ℝ := (2 * ε ^ 2)⁻¹
  have hnorm : HasFDerivAt (fun u : Euc d ↦ ‖u‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have harg : HasFDerivAt (fun u : Euc d ↦ -a * ‖u‖ ^ 2) (-a • (2 • innerSL ℝ w)) w :=
    hnorm.const_mul (-a)
  have hexp : HasFDerivAt (fun u : Euc d ↦ Real.exp (-a * ‖u‖ ^ 2))
      (Real.exp (-a * ‖w‖ ^ 2) • (-a • (2 • innerSL ℝ w))) w :=
    harg.exp
  have hfull := hexp.const_mul c
  refine hfull.congr_fderiv ?_
  ext v
  simp only [gaussKernelD1, gaussKernel, smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

private lemma hasFDerivAt_gaussKernelD1 {d : ℕ} (ε : ℝ) (w : Euc d) :
    HasFDerivAt (gaussKernelD1 ε) (gaussKernelD2 ε w) w := by
  let a : ℝ := (2 * ε ^ 2)⁻¹
  have hc : HasFDerivAt (fun u : Euc d ↦ (-2 * a) * gaussKernel ε u)
      ((-2 * a) • gaussKernelD1 ε w) w :=
    (hasFDerivAt_gaussKernel ε w).const_mul (-2 * a)
  have hL : HasFDerivAt (toDualCLM d) (toDualCLM d) w := (toDualCLM d).hasFDerivAt
  have heq : ((fun u : Euc d ↦ (-2 * a) * gaussKernel ε u) • ⇑(toDualCLM d)) = gaussKernelD1 ε := by
    ext u v
    change ((-2 * a * gaussKernel ε u) • toDualCLM d u) v = _
    simp only [gaussKernelD1, toDualCLM_apply, smul_apply, smul_eq_mul, a]
    ring
  have hsm := hc.smul hL
  rw [heq] at hsm
  refine hsm.congr_fderiv ?_
  ext u v
  simp only [gaussKernelD2, toDualCLM_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, a]

private lemma norm_toDualCLM_le_one (d : ℕ) : ‖toDualCLM d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [toDualCLM_apply, innerSL_apply_norm, one_mul]

lemma norm_gaussKernelD1_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Euc d) :
    ‖gaussKernelD1 ε w‖ ≤ ((ε ^ 2)⁻¹ * ‖w‖) * gaussKernel ε w := by
  let a : ℝ := (2 * ε ^ 2)⁻¹
  have heq : gaussKernelD1 ε w = (-2 * a * gaussKernel ε w) • innerSL ℝ w := by
    ext v
    simp only [gaussKernelD1, smul_apply, smul_eq_mul, a]
    ring
  have hneg : -2 * a * gaussKernel ε w ≤ 0 := by
    have hk := gaussKernel_nonneg hε w
    have ha : 0 ≤ a := by dsimp [a]; positivity
    nlinarith
  rw [heq, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_nonpos hneg]
  have h2a : 2 * a = (ε ^ 2)⁻¹ := by dsimp [a]; field_simp [hε.ne']
  rw [show -(-2 * a * gaussKernel ε w) * ‖w‖ = (2 * a) * ‖w‖ * gaussKernel ε w by ring, h2a]

lemma norm_gaussKernelD2_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Euc d) :
    ‖gaussKernelD2 ε w‖ ≤ ((ε ^ 2)⁻¹ + (ε ^ 2)⁻¹ ^ 2 * ‖w‖ ^ 2) * gaussKernel ε w := by
  let a : ℝ := (2 * ε ^ 2)⁻¹
  have h2a : 2 * a = (ε ^ 2)⁻¹ := by dsimp [a]; field_simp [hε.ne']
  have hk_nn : 0 ≤ gaussKernel ε w := gaussKernel_nonneg hε w
  have hneg : -2 * a * gaussKernel ε w ≤ 0 := by
    have ha : 0 ≤ a := by dsimp [a]; positivity
    nlinarith
  have h1 : ‖(-2 * a * gaussKernel ε w) • toDualCLM d‖ ≤ (ε ^ 2)⁻¹ * gaussKernel ε w := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hneg,
      show -(-2 * a * gaussKernel ε w) * ‖toDualCLM d‖ = (2 * a) * gaussKernel ε w * ‖toDualCLM d‖
        by ring, h2a]
    exact mul_le_of_le_one_right (by positivity) (norm_toDualCLM_le_one d)
  have h2 : ‖((-2 * a) • gaussKernelD1 ε w).smulRight (innerSL ℝ w)‖ ≤
      ((ε ^ 2)⁻¹ ^ 2 * ‖w‖ ^ 2) * gaussKernel ε w := by
    refine (norm_smulRight_le' _ _).trans ?_
    have ha_nn : 0 ≤ 2 * a := by dsimp [a]; positivity
    rw [norm_smul, Real.norm_eq_abs, show (-2 * a : ℝ) = -(2 * a) by ring, abs_neg,
      abs_of_nonneg ha_nn, h2a, innerSL_apply_norm]
    have hd1 := norm_gaussKernelD1_le hε w
    calc (ε ^ 2)⁻¹ * ‖gaussKernelD1 ε w‖ * ‖w‖
        ≤ (ε ^ 2)⁻¹ * (((ε ^ 2)⁻¹ * ‖w‖) * gaussKernel ε w) * ‖w‖ := by gcongr
      _ = ((ε ^ 2)⁻¹ ^ 2 * ‖w‖ ^ 2) * gaussKernel ε w := by ring
  dsimp only [gaussKernelD2]
  exact (norm_add_le _ _).trans (by linarith)

private lemma continuous_gaussKernel {d : ℕ} (ε : ℝ) : Continuous (gaussKernel (d := d) ε) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))

private lemma continuous_gaussKernelD1 {d : ℕ} (ε : ℝ) : Continuous (gaussKernelD1 (d := d) ε) :=
  (continuous_const.mul (continuous_gaussKernel ε)).smul (toDualCLM d).continuous

private lemma continuous_gaussKernelD2 {d : ℕ} (ε : ℝ) : Continuous (gaussKernelD2 (d := d) ε) := by
  unfold gaussKernelD2
  refine ((continuous_const.mul (continuous_gaussKernel ε)).smul continuous_const).add ?_
  have h1 : Continuous (fun w : Euc d ↦ (-2 * (2 * ε ^ 2)⁻¹) • gaussKernelD1 ε w) :=
    (continuous_gaussKernelD1 ε).const_smul (-2 * (2 * ε ^ 2)⁻¹)
  exact (ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d →L[ℝ] ℝ)).continuous₂.comp₂ h1
    (toDualCLM d).continuous

lemma integral_gaussKernel_eq_one {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ u : Euc d, gaussKernel ε u = 1 := by
  have h1 : ∫ z : Euc d, (1 : ℝ) ∂(stdGaussian (Euc d)) = 1 := by simp
  rw [stdGaussian_density_eq,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  have hstd_eq : ∫ z : Euc d, ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) =
      ∫ z : Euc d,
        (ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))).toReal •
          (1 : ℝ) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
  have h1' : ∫ z : Euc d, ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) = 1 :=
    hstd_eq.trans h1
  have hsc := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (fun u : Euc d ↦ ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2))) hε.le
  rw [finrank_euclideanSpace_fin] at hsc
  have h_eq : (fun u : Euc d ↦ ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖ε⁻¹ • u‖ ^ 2 / 2))) =
      fun u : Euc d ↦ ε ^ d * gaussKernel ε u := by
    ext u
    have hnorm : ‖ε⁻¹ • u‖ ^ 2 = (ε ^ 2)⁻¹ * ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), mul_pow, inv_pow]
    rw [hnorm]
    dsimp only [gaussKernel]
    have hpow : (ε ^ d) * (ε ^ d)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero d hε.ne')
    have hexp : Real.exp (-((ε ^ 2)⁻¹ * ‖u‖ ^ 2) / 2) =
        Real.exp (-((2 * ε ^ 2)⁻¹) * ‖u‖ ^ 2) := by
      congr 1; ring
    rw [hexp]
    calc (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * ε ^ 2)⁻¹ * ‖u‖ ^ 2)
        = (ε ^ d * (ε ^ d)⁻¹) *
            ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * ε ^ 2)⁻¹ * ‖u‖ ^ 2)) := by
          rw [hpow, one_mul]
      _ = ε ^ d * ((2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹ *
            Real.exp (-(2 * ε ^ 2)⁻¹ * ‖u‖ ^ 2)) := by ring
  rw [h_eq, integral_const_mul, h1', smul_eq_mul] at hsc
  exact mul_left_cancel₀ (pow_ne_zero d hε.ne') hsc

lemma integral_gaussKernel_smul {d : ℕ} {ε : ℝ} (hε : 0 < ε) (g : Euc d → Euc d) :
    ∫ z : Euc d, g (ε • z) ∂(stdGaussian (Euc d)) = ∫ u : Euc d, gaussKernel ε u • g u := by
  rw [stdGaussian_density_eq,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hstd_eq : ∫ z : Euc d,
      ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) • g (ε • z) =
      ∫ z : Euc d,
        (ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))).toReal •
          g (ε • z) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [← hstd_eq]
  have hsc := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (fun u : Euc d ↦ ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)) • g (ε • u)) hε.le
  rw [finrank_euclideanSpace_fin] at hsc
  have h1 : (fun u : Euc d ↦
      ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖ε⁻¹ • u‖ ^ 2 / 2)) • g (ε • (ε⁻¹ • u))) =
      fun u : Euc d ↦ (ε ^ d) • (gaussKernel ε u • g u) := by
    funext u
    have hsm : ε • (ε⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    have hnorm : ‖ε⁻¹ • u‖ ^ 2 = (ε ^ 2)⁻¹ * ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), mul_pow, inv_pow]
    have hexp : Real.exp (-((ε ^ 2)⁻¹ * ‖u‖ ^ 2) / 2) =
        Real.exp (-((2 * ε ^ 2)⁻¹) * ‖u‖ ^ 2) := by
      congr 1; ring
    have hpow : ε ^ d * (ε ^ d)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero d hε.ne')
    rw [hsm, hnorm, hexp, smul_smul]
    congr 1
    dsimp only [gaussKernel]
    calc (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * ε ^ 2)⁻¹ * ‖u‖ ^ 2)
        = (ε ^ d * (ε ^ d)⁻¹) *
            ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * ε ^ 2)⁻¹ * ‖u‖ ^ 2)) := by
          rw [hpow, one_mul]
      _ = ε ^ d * ((2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹ *
            Real.exp (-(2 * ε ^ 2)⁻¹ * ‖u‖ ^ 2)) := by ring
  rw [h1, integral_smul] at hsc
  have hpow_ne : (ε ^ d : ℝ) ≠ 0 := pow_ne_zero d hε.ne'
  have hinv := congrArg ((ε ^ d)⁻¹ • ·) hsc.symm
  simpa [smul_smul, hpow_ne] using hinv

lemma gradient_gaussianSmooth_eq_conv {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {ε : ℝ} (hε : 0 < ε) (x : Euc d) :
    gradient (gaussianSmooth ε f) x = ∫ y : Euc d, gaussKernel ε (x - y) • gradient f y := by
  rw [gradient_gaussianSmooth_eq hf ε x, integral_gaussKernel_smul hε (fun u ↦ gradient f (x + u))]
  rw [← MeasureTheory.integral_add_left_eq_self (μ := volume)
    (fun y : Euc d ↦ gaussKernel ε (x - y) • gradient f y) x]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hsub : x - (x + u) = -u := by abel
  rw [hsub, gaussKernel_neg]

lemma integrable_poly_gaussKernel {d : ℕ} {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p) :
    Integrable (fun u : Euc d ↦ ‖u‖ ^ p * gaussKernel ε u) volume := by
  let c : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹
  have hc : 0 < (2 * ε ^ 2)⁻¹ := inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos hε))
  have heq : (fun u : Euc d ↦ ‖u‖ ^ p * gaussKernel ε u) =
      fun u : Euc d ↦ c * (‖u‖ ^ p * Real.exp (-(2 * ε ^ 2)⁻¹ * ‖u‖ ^ 2)) := by
    ext u
    dsimp only [gaussKernel, c]
    ring
  rw [heq]
  exact (integrable_rpow_norm_mul_exp_neg_sq (d := d) hc hp).const_mul c

lemma integrable_gaussKernel_shifted_poly {d : ℕ} {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (x₀ : Euc d) :
    Integrable (fun y : Euc d ↦
      (1 + ‖x₀ - y‖ ^ p) * Real.exp (-a * ‖x₀ - y‖ ^ 2)) volume := by
  have hint0 : Integrable (fun u : Euc d ↦
      Real.exp (-a * ‖u‖ ^ 2) + ‖u‖ ^ p * Real.exp (-a * ‖u‖ ^ 2)) volume := by
    have h0 : Integrable (fun u : Euc d ↦ Real.exp (-a * ‖u‖ ^ 2)) volume := by
      simpa using integrable_rpow_norm_mul_exp_neg_sq (d := d) ha le_rfl
    exact h0.add (integrable_rpow_norm_mul_exp_neg_sq (d := d) ha hp)
  have hcomp := hint0.comp_sub_left x₀
  refine hcomp.congr (.of_forall fun y ↦ ?_)
  change Real.exp (-a * ‖x₀ - y‖ ^ 2) + ‖x₀ - y‖ ^ p * Real.exp (-a * ‖x₀ - y‖ ^ 2) = _
  ring

lemma gaussKernel_ball_dom {d : ℕ} {ε : ℝ} (hε : 0 < ε) {x₀ x y : Euc d}
    (hx : x ∈ ball x₀ 1) :
    gaussKernel ε (x - y) ≤
      ((2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹ * Real.exp ((2 * ε ^ 2)⁻¹)) *
        Real.exp (-((4 * ε ^ 2)⁻¹) * ‖x₀ - y‖ ^ 2) := by
  let a : ℝ := (2 * ε ^ 2)⁻¹
  let c : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹
  have hlt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have htri : ‖x₀ - y‖ ≤ ‖x - y‖ + 1 := by
    calc ‖x₀ - y‖ = ‖(x - y) - (x - x₀)‖ := by abel_nf
      _ ≤ ‖x - y‖ + ‖x - x₀‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ + 1 := by linarith
  have hsq : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 := by
    calc ‖x₀ - y‖ ^ 2 ≤ (‖x - y‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖x - y‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖x - y‖ - 1)]
  have ha_pos : 0 < a := inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos hε))
  have hexp : Real.exp (-a * ‖x - y‖ ^ 2) ≤
      Real.exp a * Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2) := by
    have hle : -(a / 2) * ‖x₀ - y‖ ^ 2 ≥ -a * ‖x - y‖ ^ 2 - a := by nlinarith
    calc Real.exp (-a * ‖x - y‖ ^ 2)
        ≤ Real.exp (a + -(a / 2) * ‖x₀ - y‖ ^ 2) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp a * Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2) := by rw [Real.exp_add]
  have h_eq : a / 2 = (4 * ε ^ 2)⁻¹ := by dsimp [a]; ring
  rw [h_eq] at hexp
  dsimp only [gaussKernel]
  calc c * Real.exp (-a * ‖x - y‖ ^ 2)
      ≤ c * (Real.exp a * Real.exp (-(4 * ε ^ 2)⁻¹ * ‖x₀ - y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (c * Real.exp a) * Real.exp (-(4 * ε ^ 2)⁻¹ * ‖x₀ - y‖ ^ 2) := by ring

private lemma integrable_gaussKernel_shifted_cube {d : ℕ} {a : ℝ} (ha : 0 < a) (x₀ : Euc d) :
    Integrable (fun y : Euc d ↦ (1 + ‖x₀ - y‖ ^ 3) * Real.exp (-a * ‖x₀ - y‖ ^ 2)) volume := by
  refine (integrable_gaussKernel_shifted_poly ha (by norm_num : (0 : ℝ) ≤ 3) x₀).congr
    (.of_forall fun y ↦ ?_)
  dsimp only
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma poly_prod_le {r M₀ B : ℝ} (hr0 : 0 ≤ r) (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B) :
    (1 + r) * (M₀ + B * r) ≤ 2 * (M₀ + B) * (1 + r ^ 3) ∧
    (1 + r ^ 2) * (M₀ + B * r) ≤ 2 * (M₀ + B) * (1 + r ^ 3) := by
  have hr : r ≤ 1 + r ^ 3 := by
    rcases le_total r 1 with hle | hle
    · linarith [pow_nonneg hr0 3]
    · have : 1 ≤ r ^ 2 := by nlinarith
      have : r ≤ r ^ 3 := by nlinarith
      linarith
  have hr2 : r ^ 2 ≤ 1 + r ^ 3 := by
    rcases le_total r 1 with hle | hle
    · have : r ^ 2 ≤ 1 := by nlinarith
      linarith [pow_nonneg hr0 3]
    · have : r ^ 2 ≤ r ^ 3 := by nlinarith
      linarith
  have hr3 : r ^ 3 ≤ 1 + r ^ 3 := le_add_of_nonneg_left zero_le_one
  have hr1 : 1 ≤ 1 + r ^ 3 := le_add_of_nonneg_right (pow_nonneg hr0 3)
  constructor
  · have h1 : M₀ * (1 + r) ≤ 2 * M₀ * (1 + r ^ 3) := by nlinarith
    have h2 : B * (r + r ^ 2) ≤ 2 * B * (1 + r ^ 3) := by nlinarith
    linarith
  · have h1 : M₀ * (1 + r ^ 2) ≤ 2 * M₀ * (1 + r ^ 3) := by nlinarith
    have h2 : B * (r + r ^ 3) ≤ 2 * B * (1 + r ^ 3) := by nlinarith
    linarith

lemma conv_smooth_integrable {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : Euc d → Euc d} (hg_cont : Continuous g) {A B : ℝ} (hB : 0 ≤ B)
    (hg_lin : ∀ y : Euc d, ‖g y‖ ≤ A + B * ‖y‖) (x : Euc d) :
    Integrable (fun y : Euc d ↦ gaussKernel ε (x - y) • g y) volume := by
  let a : ℝ := (2 * ε ^ 2)⁻¹
  let b₄ : ℝ := (4 * ε ^ 2)⁻¹
  have hb₄ : 0 < b₄ := inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hε))
  let c_dom : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹ * Real.exp a
  have hmeas : AEStronglyMeasurable (fun y : Euc d ↦ gaussKernel ε (x - y) • g y) volume :=
    (((continuous_gaussKernel ε).comp (continuous_const.sub continuous_id)).smul
      hg_cont).aestronglyMeasurable
  let C_x : ℝ := c_dom * (A + B * (‖x‖ + 1))
  have hint_dom : Integrable (fun y : Euc d ↦
      C_x * Real.exp (-b₄ * ‖x - y‖ ^ 2) +
        (c_dom * B) * (‖x - y‖ * Real.exp (-b₄ * ‖x - y‖ ^ 2))) volume := by
    have h0 := (integrable_rpow_norm_mul_exp_neg_sq (d := d) hb₄ le_rfl).comp_sub_left x
    have h1 := (integrable_rpow_norm_mul_exp_neg_sq (d := d) hb₄ zero_le_one).comp_sub_left x
    exact ((h0.congr (.of_forall fun _ ↦ by simp)).const_mul C_x).add
      ((h1.congr (.of_forall fun _ ↦ by simp)).const_mul (c_dom * B))
  refine hint_dom.mono' hmeas (.of_forall fun y ↦ ?_)
  have hk := gaussKernel_ball_dom hε (Metric.mem_ball_self zero_lt_one (x := x)) (y := y)
  have hy_le : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    simpa [sub_sub_cancel] using norm_sub_le x (x - y)
  have hgy : ‖g y‖ ≤ (A + B * ‖x‖) + B * ‖x - y‖ := by nlinarith [hg_lin y]
  rw [norm_smul, Real.norm_of_nonneg (gaussKernel_nonneg hε _)]
  calc gaussKernel ε (x - y) * ‖g y‖
      ≤ (c_dom * Real.exp (-b₄ * ‖x - y‖ ^ 2)) * ((A + B * ‖x‖) + B * ‖x - y‖) :=
        mul_le_mul hk hgy (norm_nonneg _) (by positivity)
    _ ≤ (c_dom * Real.exp (-b₄ * ‖x - y‖ ^ 2)) * ((A + B * (‖x‖ + 1)) + B * ‖x - y‖) := by
        gcongr; linarith
    _ = C_x * Real.exp (-b₄ * ‖x - y‖ ^ 2) +
          (c_dom * B) * (‖x - y‖ * Real.exp (-b₄ * ‖x - y‖ ^ 2)) := by
        dsimp only [C_x]; ring

private lemma conv_smooth_ball_dom1 {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : Euc d → Euc d} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg_lin : ∀ y : Euc d, ‖g y‖ ≤ A + B * ‖y‖) (x₀ : Euc d) :
    ∃ bound : Euc d → ℝ, Integrable bound volume ∧
      ∀ x ∈ ball x₀ 1, ∀ y : Euc d,
        ‖(gaussKernelD1 ε (x - y)).smulRight (g y)‖ ≤ bound y := by
  let a : ℝ := (2 * ε ^ 2)⁻¹
  let b₄ : ℝ := (4 * ε ^ 2)⁻¹
  have hb₄ : 0 < b₄ := inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hε))
  let c_dom : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹ * Real.exp a
  have hc_dom : 0 ≤ c_dom := by positivity
  let M₀ := A + B * ‖x₀‖
  have hM₀ : 0 ≤ M₀ := add_nonneg hA (mul_nonneg hB (norm_nonneg _))
  let bound : Euc d → ℝ := fun y ↦
    (c_dom * (ε ^ 2)⁻¹ * (2 * (M₀ + B))) *
      ((1 + ‖x₀ - y‖ ^ 3) * Real.exp (-b₄ * ‖x₀ - y‖ ^ 2))
  have hint_bd : Integrable bound volume :=
    (integrable_gaussKernel_shifted_cube hb₄ x₀).const_mul (c_dom * (ε ^ 2)⁻¹ * (2 * (M₀ + B)))
  refine ⟨bound, hint_bd, fun x hx y ↦ ?_⟩
  have hlt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hxy_le : ‖x - y‖ ≤ 1 + ‖x₀ - y‖ := by
    have h := norm_add_le (x - x₀) (x₀ - y)
    rw [show (x - x₀) + (x₀ - y) = x - y by abel] at h; linarith
  have hy_le : ‖y‖ ≤ ‖x₀‖ + ‖x₀ - y‖ := by
    simpa [sub_sub_cancel] using norm_sub_le x₀ (x₀ - y)
  have hgy : ‖g y‖ ≤ M₀ + B * ‖x₀ - y‖ := by dsimp only [M₀]; nlinarith [hg_lin y]
  have hk := gaussKernel_ball_dom hε hx (y := y)
  have hk_nn : 0 ≤ gaussKernel ε (x - y) := gaussKernel_nonneg hε (x - y)
  have hd1 := norm_gaussKernelD1_le hε (x - y)
  have hprod_le := (poly_prod_le (norm_nonneg (x₀ - y)) hM₀ hB).1
  have hφ1 : ‖(gaussKernelD1 ε (x - y)).smulRight (g y)‖ ≤
      ‖gaussKernelD1 ε (x - y)‖ * ‖g y‖ := norm_smulRight_le' _ _
  calc ‖(gaussKernelD1 ε (x - y)).smulRight (g y)‖
      ≤ ((ε ^ 2)⁻¹ * ‖x - y‖ * gaussKernel ε (x - y)) * ‖g y‖ :=
        hφ1.trans (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _))
    _ ≤ ((ε ^ 2)⁻¹ * (1 + ‖x₀ - y‖) *
          (c_dom * Real.exp (-b₄ * ‖x₀ - y‖ ^ 2))) * (M₀ + B * ‖x₀ - y‖) := by gcongr
    _ = c_dom * (ε ^ 2)⁻¹ * ((1 + ‖x₀ - y‖) * (M₀ + B * ‖x₀ - y‖)) *
          Real.exp (-b₄ * ‖x₀ - y‖ ^ 2) := by ring
    _ ≤ c_dom * (ε ^ 2)⁻¹ * (2 * (M₀ + B) * (1 + ‖x₀ - y‖ ^ 3)) *
          Real.exp (-b₄ * ‖x₀ - y‖ ^ 2) := by gcongr
    _ = bound y := by dsimp only [bound]; ring

private lemma conv_smooth_ball_dom2 {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : Euc d → Euc d} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg_lin : ∀ y : Euc d, ‖g y‖ ≤ A + B * ‖y‖) (x₀ : Euc d) :
    ∃ bound : Euc d → ℝ, Integrable bound volume ∧
      ∀ x ∈ ball x₀ 1, ∀ y : Euc d,
        ‖((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)).comp
          (gaussKernelD2 ε (x - y))‖ ≤ bound y := by
  let a : ℝ := (2 * ε ^ 2)⁻¹
  let b₄ : ℝ := (4 * ε ^ 2)⁻¹
  have hb₄ : 0 < b₄ := inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hε))
  let c_dom : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * (ε ^ d)⁻¹ * Real.exp a
  have hc_dom : 0 ≤ c_dom := by positivity
  let M₀ := A + B * ‖x₀‖
  have hM₀ : 0 ≤ M₀ := add_nonneg hA (mul_nonneg hB (norm_nonneg _))
  let Kε := (ε ^ 2)⁻¹ + 2 * (ε ^ 2)⁻¹ ^ 2
  let bound : Euc d → ℝ := fun y ↦
    (c_dom * Kε * (2 * (M₀ + B))) *
      ((1 + ‖x₀ - y‖ ^ 3) * Real.exp (-b₄ * ‖x₀ - y‖ ^ 2))
  have hint_bd : Integrable bound volume :=
    (integrable_gaussKernel_shifted_cube hb₄ x₀).const_mul (c_dom * Kε * (2 * (M₀ + B)))
  refine ⟨bound, hint_bd, fun x hx y ↦ ?_⟩
  have hlt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hxy_le : ‖x - y‖ ≤ 1 + ‖x₀ - y‖ := by
    have h := norm_add_le (x - x₀) (x₀ - y)
    rw [show (x - x₀) + (x₀ - y) = x - y by abel] at h; linarith
  have hxy_sq : ‖x - y‖ ^ 2 ≤ 2 + 2 * ‖x₀ - y‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hxy_le 2
    nlinarith [sq_nonneg (‖x₀ - y‖ - 1)]
  have hy_le : ‖y‖ ≤ ‖x₀‖ + ‖x₀ - y‖ := by
    simpa [sub_sub_cancel] using norm_sub_le x₀ (x₀ - y)
  have hgy : ‖g y‖ ≤ M₀ + B * ‖x₀ - y‖ := by dsimp only [M₀]; nlinarith [hg_lin y]
  have hk := gaussKernel_ball_dom hε hx (y := y)
  have hk_nn : 0 ≤ gaussKernel ε (x - y) := gaussKernel_nonneg hε (x - y)
  have hd2 := norm_gaussKernelD2_le hε (x - y)
  have hsm_norm : ‖(ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)‖ ≤ ‖g y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦ ?_
    exact (norm_smulRight_le' T (g y)).trans_eq (mul_comm _ _)
  have hφ2 : ‖((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)).comp
      (gaussKernelD2 ε (x - y))‖ ≤ ‖g y‖ * ‖gaussKernelD2 ε (x - y)‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hsm_norm (norm_nonneg _))
  have hK_poly : ((ε ^ 2)⁻¹ + (ε ^ 2)⁻¹ ^ 2 * ‖x - y‖ ^ 2) ≤ Kε * (1 + ‖x₀ - y‖ ^ 2) := by
    have hsq_term : (ε ^ 2)⁻¹ ^ 2 * ‖x - y‖ ^ 2 ≤ 2 * (ε ^ 2)⁻¹ ^ 2 * (1 + ‖x₀ - y‖ ^ 2) := by
      calc (ε ^ 2)⁻¹ ^ 2 * ‖x - y‖ ^ 2
          ≤ (ε ^ 2)⁻¹ ^ 2 * (2 + 2 * ‖x₀ - y‖ ^ 2) := by gcongr
        _ = 2 * (ε ^ 2)⁻¹ ^ 2 * (1 + ‖x₀ - y‖ ^ 2) := by ring
    have hconst_term : (ε ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ * (1 + ‖x₀ - y‖ ^ 2) :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    dsimp only [Kε]; linarith
  have hprod_le := (poly_prod_le (norm_nonneg (x₀ - y)) hM₀ hB).2
  calc ‖((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)).comp
        (gaussKernelD2 ε (x - y))‖
      ≤ ‖g y‖ * (((ε ^ 2)⁻¹ + (ε ^ 2)⁻¹ ^ 2 * ‖x - y‖ ^ 2) * gaussKernel ε (x - y)) :=
        hφ2.trans (mul_le_mul_of_nonneg_left hd2 (norm_nonneg _))
    _ ≤ (M₀ + B * ‖x₀ - y‖) *
          ((Kε * (1 + ‖x₀ - y‖ ^ 2)) * (c_dom * Real.exp (-b₄ * ‖x₀ - y‖ ^ 2))) := by gcongr
    _ = c_dom * Kε * ((1 + ‖x₀ - y‖ ^ 2) * (M₀ + B * ‖x₀ - y‖)) *
          Real.exp (-b₄ * ‖x₀ - y‖ ^ 2) := by ring
    _ ≤ c_dom * Kε * (2 * (M₀ + B) * (1 + ‖x₀ - y‖ ^ 3)) *
          Real.exp (-b₄ * ‖x₀ - y‖ ^ 2) := by gcongr
    _ = bound y := by dsimp only [bound]; ring

lemma conv_smooth_hasFDerivAt_and_c2 {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : Euc d → Euc d} (hg_cont : Continuous g) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg_lin : ∀ y : Euc d, ‖g y‖ ≤ A + B * ‖y‖) :
    let G : Euc d → Euc d := fun x ↦ ∫ y : Euc d, gaussKernel ε (x - y) • g y
    let Φ₁ : Euc d → Euc d → (Euc d →L[ℝ] Euc d) := fun x y ↦
      (gaussKernelD1 ε (x - y)).smulRight (g y)
    let Φ₂ : Euc d → Euc d → (Euc d →L[ℝ] (Euc d →L[ℝ] Euc d)) := fun x y ↦
      ((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)).comp
        (gaussKernelD2 ε (x - y))
    (∀ x, HasFDerivAt G (∫ y, Φ₁ x y) x) ∧
    (∀ x, HasFDerivAt (fderiv ℝ G) (∫ y, Φ₂ x y) x) ∧
    ContDiff ℝ 2 G := by
  let G : Euc d → Euc d := fun x ↦ ∫ y : Euc d, gaussKernel ε (x - y) • g y
  let Φ₁ : Euc d → Euc d → (Euc d →L[ℝ] Euc d) := fun x y ↦
    (gaussKernelD1 ε (x - y)).smulRight (g y)
  let Φ₂ : Euc d → Euc d → (Euc d →L[ℝ] (Euc d →L[ℝ] Euc d)) := fun x y ↦
    ((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)).comp
      (gaussKernelD2 ε (x - y))
  have hΦ₁_meas : ∀ x : Euc d, AEStronglyMeasurable (Φ₁ x) volume := fun x ↦
    ((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).continuous₂.comp₂
      ((continuous_gaussKernelD1 ε).comp (continuous_const.sub continuous_id))
      hg_cont).aestronglyMeasurable
  have hΦ₂_meas : ∀ x : Euc d, AEStronglyMeasurable (Φ₂ x) volume := fun x ↦ by
    have hcont : Continuous (fun y : Euc d ↦ Φ₂ x y) := by
      refine (ContinuousLinearMap.compL ℝ (Euc d) (Euc d →L[ℝ] ℝ)
        (Euc d →L[ℝ] Euc d)).continuous₂.comp₂ ?_
        ((continuous_gaussKernelD2 ε).comp (continuous_const.sub continuous_id))
      exact ((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip).continuous.comp hg_cont
    exact hcont.aestronglyMeasurable
  have hG_int : ∀ x : Euc d, Integrable (fun y : Euc d ↦ gaussKernel ε (x - y) • g y) volume :=
    conv_smooth_integrable hε hg_cont hB hg_lin
  have hG1 : ∀ x₀ : Euc d, HasFDerivAt G (∫ y, Φ₁ x₀ y) x₀ := fun x₀ ↦ by
    obtain ⟨bound, hbint, hbd⟩ := conv_smooth_ball_dom1 hε hA hB hg_lin x₀
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (((continuous_gaussKernel ε).comp
        (continuous_const.sub continuous_id)).smul hg_cont).aestronglyMeasurable)
      (hG_int x₀) (hΦ₁_meas x₀) (.of_forall fun y x hx ↦ hbd x hx y) hbint
      (.of_forall fun y x _ ↦ ?_)
    let Lv : ℝ →L[ℝ] Euc d := (ContinuousLinearMap.id ℝ ℝ).smulRight (g y)
    have hsub : HasFDerivAt (fun z : Euc d ↦ z - y) (ContinuousLinearMap.id ℝ (Euc d)) x :=
      (hasFDerivAt_id x).sub_const y
    have hk' := (hasFDerivAt_gaussKernel ε (x - y)).comp x hsub
    have hk : HasFDerivAt (fun z : Euc d ↦ gaussKernel ε (z - y)) (gaussKernelD1 ε (x - y)) x :=
      hk'.congr_fderiv (by ext u; simp)
    refine (Lv.hasFDerivAt.comp x hk).congr_fderiv ?_
    ext u; simp [Lv, Φ₁, ContinuousLinearMap.smulRight_apply]
  have hG2 : ∀ x₀ : Euc d, HasFDerivAt (fderiv ℝ G) (∫ y, Φ₂ x₀ y) x₀ := fun x₀ ↦ by
    obtain ⟨bound, hbint, hbd⟩ := conv_smooth_ball_dom2 hε hA hB hg_lin x₀
    have hfd_eq : fderiv ℝ G = fun x ↦ ∫ y, Φ₁ x y := funext fun x ↦ (hG1 x).fderiv
    rw [hfd_eq]
    have hΦ₁_int : Integrable (Φ₁ x₀) volume := by
      obtain ⟨b₁, hb₁_int, hb₁⟩ := conv_smooth_ball_dom1 hε hA hB hg_lin x₀
      exact hb₁_int.mono' (hΦ₁_meas x₀)
        (.of_forall fun y ↦ hb₁ x₀ (Metric.mem_ball_self zero_lt_one) y)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall hΦ₁_meas) hΦ₁_int (hΦ₂_meas x₀)
      (.of_forall fun y x hx ↦ hbd x hx y) hbint (.of_forall fun y x _ ↦ ?_)
    let Sy : (Euc d →L[ℝ] ℝ) →L[ℝ] (Euc d →L[ℝ] Euc d) :=
      (ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)
    have hsub : HasFDerivAt (fun z : Euc d ↦ z - y) (ContinuousLinearMap.id ℝ (Euc d)) x :=
      (hasFDerivAt_id x).sub_const y
    have hkd1' := (hasFDerivAt_gaussKernelD1 ε (x - y)).comp x hsub
    have hkd1 : HasFDerivAt (fun z : Euc d ↦ gaussKernelD1 ε (z - y))
        (gaussKernelD2 ε (x - y)) x :=
      hkd1'.congr_fderiv (by ext u v; simp)
    exact Sy.hasFDerivAt.comp x hkd1
  have hcont_d2 : Continuous (fderiv ℝ (fderiv ℝ G)) := by
    rw [show fderiv ℝ (fderiv ℝ G) = fun x ↦ ∫ y, Φ₂ x y from funext fun x ↦ (hG2 x).fderiv]
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨bound, hbint, hbd⟩ := conv_smooth_ball_dom2 hε hA hB hg_lin x₀
    refine continuousAt_of_dominated (Eventually.of_forall hΦ₂_meas) ?_ hbint
      (.of_forall fun y ↦ ?_)
    · filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
      exact .of_forall fun y ↦ hbd x hx y
    · let Sy : (Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)) →L[ℝ] (Euc d →L[ℝ] (Euc d →L[ℝ] Euc d)) :=
        (ContinuousLinearMap.compL ℝ (Euc d) (Euc d →L[ℝ] ℝ) (Euc d →L[ℝ] Euc d))
          ((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y))
      have hsub : ContinuousAt (fun z : Euc d ↦ z - y) x₀ :=
        (continuous_id.sub continuous_const : Continuous fun z : Euc d ↦ z - y).continuousAt
      exact Sy.continuous.continuousAt.comp (((continuous_gaussKernelD2 ε).continuousAt).comp hsub)
  have hc1_d1 : ContDiff ℝ 1 (fderiv ℝ G) :=
    contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hG2 x).differentiableAt, hcont_d2⟩
  have hc2 : ContDiff ℝ 2 G :=
    (contDiff_succ_iff_fderiv (n := 1)).mpr ⟨fun x ↦ (hG1 x).differentiableAt, by simp, hc1_d1⟩
  exact ⟨hG1, hG2, hc2⟩

end SmoothKernelDerivatives

end Papers.arxiv_2101_03446
