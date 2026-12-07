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

public import PaperLib.Analysis.NonlinearParabolicRegularity.SemilinearHeatBootstrap
public import Papers.arxiv_2102_00768.Defs
public import Papers.arxiv_2102_00768.ElementaryLemmas

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Gaussian Integration by Parts, Similarity PDE, and Subslab Regularity Bounds

Establishes Gaussian polynomial-moment integrability, Ornstein–Uhlenbeck integration by parts,
weighted Cauchy–Schwarz and power Jensen inequalities, a quantitative finite-time blow-up horizon
for superlinear scalar differential inequalities, and the parabolic bootstrap regularity,
mixed space-time gradient commutation, and center-uniform compact-subslab derivative bounds for the
similarity transformation $w_{x_0, T}(y, s)$ from Hamza–Zaag (`arXiv:2102.00768v2`).

## Main declarations

- **Gaussian calculus and ODE blow-up contradiction**:
  `integrable_norm_pow_mul_gaussianWeight`, `integrable_mul_gaussianWeight_of_bound`,
  `integral_laplacian_sub_half_inner_mul_gaussianWeight`, `integral_abs_mul_le_sqrt_mul_sqrt`,
  `rpow_integral_mul_le_integral_rpow_mul`, `exists_blowUp_horizon_of_superlinear_ode`.
- **Parabolic bootstrap bridge and similarity PDE**:
  `exists_hasLocallyHolderDeriv_nonlinearity`,
  `IsSemilinearHeatBlowUpSol.isClassicalSemilinearHeatSol`,
  `contDiff_three_similarityTransform`, `gradient_similarityTransform`,
  `laplacian_similarityTransform`, `hasDerivAt_similarityTransform`,
  `deriv_similarityTransform_eq`, `contDiff_one_deriv_similarityTransform`,
  `hasDerivAt_gradient_similarityTransform`, `exists_subslab_bounds_similarityTransform`.

## Source correspondence

Formalizes the similarity-variable parabolic equation and regularity infrastructure of Section 1.2
(`\eqref{A}`), Section 2.1–2.2, Section 3.3 (`\eqref{Abis}`), and Appendix C (`\label{ap:upELc}`)
in `main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric PDE Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Part 1: Gaussian integrability, integration by parts, Jensen, and ODE blow-up horizon -/

private lemma integrable_exp_neg_div_eight {N : ℕ} :
    Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖y‖ ^ 2 / 8)) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin N)) (b := (1 / 8 : ℂ)) (by norm_num) 0 0).norm.congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hcoe : -(1 / 8 : ℂ) * (‖y‖ : ℂ) ^ 2 + 0 * (⟪(0 : EuclideanSpace ℝ (Fin N)), y⟫ : ℂ) =
      ((-‖y‖ ^ 2 / 8 : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.norm_exp, hcoe, Complex.ofReal_re]

/-- Polynomial moments `‖y‖ ^ k * gaussianWeight y` are integrable on `ℝ^N` for every `k : ℕ`. -/
theorem integrable_norm_pow_mul_gaussianWeight {N : ℕ} (k : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ k * gaussianWeight y) := by
  let Ck : ℝ := 8 ^ k * (k.factorial : ℝ)
  have hCk_ge1 : 1 ≤ Ck := by
    dsimp only [Ck]
    have h1 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    nlinarith
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ k * gaussianWeight y) volume :=
    ((continuous_norm.pow k).mul contDiff_gaussianWeight.continuous).aestronglyMeasurable
  refine (integrable_exp_neg_div_eight.const_mul Ck).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) k)
    (gaussianWeight_pos y).le)]
  have hexp_split : gaussianWeight y = Real.exp (-‖y‖ ^ 2 / 8) * Real.exp (-‖y‖ ^ 2 / 8) := by
    rw [gaussianWeight_def, ← Real.exp_add]; congr 1; ring
  by_cases hy : ‖y‖ ≤ 1
  · have hpow : ‖y‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
    have hexp_le1 : Real.exp (-‖y‖ ^ 2 / 8) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
    rw [hexp_split]
    calc ‖y‖ ^ k * (Real.exp (-‖y‖ ^ 2 / 8) * Real.exp (-‖y‖ ^ 2 / 8))
        ≤ 1 * (Real.exp (-‖y‖ ^ 2 / 8) * 1) :=
          mul_le_mul hpow (mul_le_mul_of_nonneg_left hexp_le1 (Real.exp_pos _).le)
            (by positivity) zero_le_one
      _ = Real.exp (-‖y‖ ^ 2 / 8) := by ring
      _ ≤ Ck * Real.exp (-‖y‖ ^ 2 / 8) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hCk_ge1
  · have hy1 : 1 ≤ ‖y‖ := le_of_not_ge hy
    have hy_sq : ‖y‖ ≤ ‖y‖ ^ 2 := by nlinarith
    have hpow1 : ‖y‖ ^ k ≤ (‖y‖ ^ 2) ^ k := pow_le_pow_left₀ (norm_nonneg y) hy_sq k
    have hpow2 : (‖y‖ ^ 2) ^ k = 8 ^ k * (‖y‖ ^ 2 / 8) ^ k := by
      rw [div_pow]; field_simp
    have hfac := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k :
        (0 : ℝ) < (k.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp (‖y‖ ^ 2 / 8) (by positivity) k)
    have hpow3 : ‖y‖ ^ k ≤ Ck * Real.exp (‖y‖ ^ 2 / 8) := by
      dsimp only [Ck]
      calc ‖y‖ ^ k ≤ 8 ^ k * (‖y‖ ^ 2 / 8) ^ k := hpow1.trans_eq hpow2
        _ ≤ 8 ^ k * (Real.exp (‖y‖ ^ 2 / 8) * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = 8 ^ k * (k.factorial : ℝ) * Real.exp (‖y‖ ^ 2 / 8) := by ring
    calc ‖y‖ ^ k * gaussianWeight y
        ≤ Ck * Real.exp (‖y‖ ^ 2 / 8) * gaussianWeight y :=
          mul_le_mul_of_nonneg_right hpow3 (gaussianWeight_pos y).le
      _ = Ck * Real.exp (-‖y‖ ^ 2 / 8) := by
          rw [gaussianWeight_def, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Any measurable function polynomially bounded by `C * (1 + ‖y‖ ^ k)` is integrable against
`gaussianWeight`. -/
theorem integrable_mul_gaussianWeight_of_bound {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbd : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ k)) :
    Integrable (fun y ↦ f y * gaussianWeight y) := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      C * gaussianWeight y + C * (‖y‖ ^ k * gaussianWeight y)) :=
    (integrable_gaussianWeight.const_mul C).add
      ((integrable_norm_pow_mul_gaussianWeight k).const_mul C)
  refine hdom.mono' (hf.mul contDiff_gaussianWeight.continuous.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos y)]
  calc |f y| * gaussianWeight y
      ≤ C * (1 + ‖y‖ ^ k) * gaussianWeight y :=
        mul_le_mul_of_nonneg_right (hbd y) (gaussianWeight_pos y).le
    _ = C * gaussianWeight y + C * (‖y‖ ^ k * gaussianWeight y) := by ring

private lemma one_add_norm_pow_mul_norm_le {E : Type*} [SeminormedAddCommGroup E] (k : ℕ) (y : E) :
    (1 + ‖y‖ ^ k) * ‖y‖ ≤ 2 * (1 + ‖y‖ ^ (k + 1)) := by
  have h1 : ‖y‖ ≤ 1 + ‖y‖ ^ (k + 1) := by
    by_cases hy : ‖y‖ ≤ 1
    · linarith [pow_nonneg (norm_nonneg y) (k + 1)]
    · have hy1 : 1 ≤ ‖y‖ := le_of_not_ge hy
      have : ‖y‖ ^ 1 ≤ ‖y‖ ^ (k + 1) := pow_le_pow_right₀ hy1 (by omega)
      linarith [pow_one ‖y‖]
  calc (1 + ‖y‖ ^ k) * ‖y‖ = ‖y‖ + ‖y‖ ^ (k + 1) := by rw [add_mul, one_mul, pow_succ]
    _ ≤ (1 + ‖y‖ ^ (k + 1)) + (1 + ‖y‖ ^ (k + 1)) := by linarith
    _ = 2 * (1 + ‖y‖ ^ (k + 1)) := by ring

/-- Gaussian integration by parts for the Ornstein–Uhlenbeck operator
`Δ w - (1/2) ⟪y, ∇ w⟫`: for `w` of class `C²` with bounded first and second derivatives and `φ`
of class `C¹` with polynomially bounded value and gradient,
`∫ (Δ w - (1/2) ⟪y, ∇ w⟫) φ ρ = -∫ ⟪∇ w, ∇ φ⟫ ρ`. -/
theorem integral_laplacian_sub_half_inner_mul_gaussianWeight {N : ℕ}
    {w φ : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiff ℝ 2 w) (hφ : ContDiff ℝ 1 φ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {k : ℕ}
    (hw1 : ∀ y, ‖∇ w y‖ ≤ B) (hw2 : ∀ y, ‖iteratedFDeriv ℝ 2 w y‖ ≤ B)
    (hφ0 : ∀ y, |φ y| ≤ C * (1 + ‖y‖ ^ k))
    (hφ1 : ∀ y, ‖∇ φ y‖ ≤ C * (1 + ‖y‖ ^ k)) :
    ∫ y, (Δ w y - 1 / 2 * ⟪y, ∇ w y⟫_ℝ) * φ y * gaussianWeight y =
      -∫ y, ⟪∇ w y, ∇ φ y⟫_ℝ * gaussianWeight y := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hw_fd1 : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by norm_num)
  let u : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i y ↦ fderiv ℝ w y (b i)
  let v : EuclideanSpace ℝ (Fin N) → ℝ := φ * gaussianWeight
  have hu_cd : ∀ i, ContDiff ℝ 1 (u i) := fun i ↦ hw_fd1.clm_apply contDiff_const
  have hv_cd : ContDiff ℝ 1 v := hφ.mul (contDiff_gaussianWeight.of_le (by simp))
  have hu_eq : ∀ i y, u i y = ⟪∇ w y, b i⟫_ℝ := fun i y ↦ inner_gradient_left.symm
  have hu_bd : ∀ i y, |u i y| ≤ B := fun i y ↦ by
    rw [hu_eq, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (by rw [b.norm_eq_one i, mul_one]; exact hw1 y)
  have hdu_eq : ∀ i y, fderiv ℝ (u i) y (b i) = fderiv ℝ (fderiv ℝ w) y (b i) (b i) := fun i y ↦ by
    dsimp only [u]
    rw [fderiv_clm_apply (hw_fd1.differentiable one_ne_zero y) (differentiableAt_const (b i))]
    simp
  have hdu_bd : ∀ i y, |fderiv ℝ (u i) y (b i)| ≤ B := fun i y ↦ by
    rw [hdu_eq, ← Real.norm_eq_abs]
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ w) y (b i)) (b i)
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ w) y) (b i)
    rw [b.norm_eq_one i, mul_one] at h1 h2
    have h3 : ‖fderiv ℝ (fderiv ℝ w) y‖ = ‖iteratedFDeriv ℝ 2 w y‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h1.trans (h2.trans (h3.trans_le (hw2 y)))
  have hdv_eq : ∀ i y, fderiv ℝ v y (b i) =
      (⟪∇ φ y, b i⟫_ℝ - 1 / 2 * φ y * ⟪y, b i⟫_ℝ) * gaussianWeight y := fun i y ↦ by
    have hdφ := (hφ.differentiable one_ne_zero y).hasFDerivAt
    have hdρ := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_gaussianWeight y)
    have hmul := hdφ.mul hdρ
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (b i)) hmul.fderiv
    dsimp only [v] at happ ⊢
    rw [happ]
    simp only [add_apply, smul_apply, smul_eq_mul,
      toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
    rw [← inner_gradient_left]
    ring
  have hint_du_v : ∀ i, Integrable (fun y ↦ fderiv ℝ (u i) y (b i) * v y) := fun i ↦ by
    have hmeas : AEStronglyMeasurable (fun y ↦ fderiv ℝ (u i) y (b i) * φ y) volume :=
      ((((hu_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hφ.continuous).aestronglyMeasurable
    refine (integrable_mul_gaussianWeight_of_bound (C := B * C) (k := k) hmeas fun y ↦ ?_
      ).congr (ae_of_all _ fun y ↦ by dsimp only [v, Pi.mul_apply]; ring)
    rw [abs_mul]
    exact (mul_le_mul (hdu_bd i y) (hφ0 y) (abs_nonneg _) hB).trans_eq (by ring)
  have hint_u_dv : ∀ i, Integrable (fun y ↦ u i y * fderiv ℝ v y (b i)) := fun i ↦ by
    have hmeas : AEStronglyMeasurable
        (fun y ↦ u i y * (⟪∇ φ y, b i⟫_ℝ - 1 / 2 * φ y * ⟪y, b i⟫_ℝ)) volume :=
      ((hu_cd i).continuous.mul
        (((((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).congr fun y ↦
            inner_gradient_left.symm)).sub
          ((continuous_const.mul hφ.continuous).mul
            (continuous_id.inner continuous_const)))).aestronglyMeasurable
    refine (integrable_mul_gaussianWeight_of_bound (C := B * (3 * C)) (k := k + 1) hmeas
      fun y ↦ ?_).congr (ae_of_all _ fun y ↦ by dsimp only; rw [hdv_eq]; ring)
    rw [abs_mul]
    have h1 : |⟪∇ φ y, b i⟫_ℝ| ≤ C * (1 + ‖y‖ ^ k) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.norm_eq_one i, mul_one]; exact hφ1 y
    have h2 : |1 / 2 * φ y * ⟪y, b i⟫_ℝ| ≤ C * (1 + ‖y‖ ^ (k + 1)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hyb : |⟪y, b i⟫_ℝ| ≤ ‖y‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_; rw [b.norm_eq_one i, mul_one]
      have hmul := mul_le_mul (hφ0 y) hyb (abs_nonneg _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left (one_add_norm_pow_mul_norm_le k y) hC]
    have h1' : C * (1 + ‖y‖ ^ k) ≤ 2 * C * (1 + ‖y‖ ^ (k + 1)) := by
      rw [show 2 * C * (1 + ‖y‖ ^ (k + 1)) = C * (2 * (1 + ‖y‖ ^ (k + 1))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hC
      by_cases hy : ‖y‖ ≤ 1
      · have hk : ‖y‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
        have hk1 : 0 ≤ ‖y‖ ^ (k + 1) := pow_nonneg (norm_nonneg y) (k + 1)
        linarith only [hk, hk1]
      · have hk : ‖y‖ ^ k ≤ ‖y‖ ^ (k + 1) :=
          pow_le_pow_right₀ (le_of_not_ge hy) (Nat.le_succ k)
        have hk1 : 0 ≤ ‖y‖ ^ (k + 1) := pow_nonneg (norm_nonneg y) (k + 1)
        linarith only [hk, hk1]
    have hsub : |⟪∇ φ y, b i⟫_ℝ - 1 / 2 * φ y * ⟪y, b i⟫_ℝ| ≤ 3 * C * (1 + ‖y‖ ^ (k + 1)) :=
      (abs_sub _ _).trans (by linarith only [h1, h1', h2])
    exact (mul_le_mul (hu_bd i y) hsub (abs_nonneg _) hB).trans_eq (by ring)
  have hint_u_v : ∀ i, Integrable (fun y ↦ u i y * v y) := fun i ↦ by
    have hmeas : AEStronglyMeasurable (fun y ↦ u i y * φ y) volume :=
      ((hu_cd i).continuous.mul hφ.continuous).aestronglyMeasurable
    refine (integrable_mul_gaussianWeight_of_bound (C := B * C) (k := k) hmeas fun y ↦ ?_
      ).congr (ae_of_all _ fun y ↦ by dsimp only [v, Pi.mul_apply]; ring)
    rw [abs_mul]
    exact (mul_le_mul (hu_bd i y) (hφ0 y) (abs_nonneg _) hB).trans_eq (by ring)
  have hibp : ∀ i, ∫ y, u i y * fderiv ℝ v y (b i) = -∫ y, fderiv ℝ (u i) y (b i) * v y :=
    fun i ↦ integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint_du_v i) (hint_u_dv i)
      (hint_u_v i) (fun x _ ↦ (hu_cd i).differentiable one_ne_zero x)
      (fun x _ ↦ hv_cd.differentiable one_ne_zero x)
  have hsum_eq := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hibp i
  rw [← integral_finsetSum _ fun i _ ↦ hint_u_dv i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ ↦ hint_du_v i] at hsum_eq
  have hlhs_pt : ∀ y, (∑ i, u i y * fderiv ℝ v y (b i)) =
      ⟪∇ w y, ∇ φ y⟫_ℝ * gaussianWeight y - 1 / 2 * ⟪y, ∇ w y⟫_ℝ * φ y * gaussianWeight y := by
    intro y
    simp_rw [hu_eq, hdv_eq]
    have hsplit : (∑ i, ⟪∇ w y, b i⟫_ℝ *
        ((⟪∇ φ y, b i⟫_ℝ - 1 / 2 * φ y * ⟪y, b i⟫_ℝ) * gaussianWeight y)) =
        (∑ i, ⟪∇ w y, b i⟫_ℝ * ⟪b i, ∇ φ y⟫_ℝ) * gaussianWeight y -
          1 / 2 * (∑ i, ⟪∇ w y, b i⟫_ℝ * ⟪b i, y⟫_ℝ) * φ y * gaussianWeight y := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (b i) (∇ φ y), real_inner_comm (b i) y]; ring
    rw [hsplit, b.sum_inner_mul_inner (∇ w y) (∇ φ y), b.sum_inner_mul_inner (∇ w y) y,
      real_inner_comm (∇ w y) y]
  have hrhs_pt : ∀ y, (∑ i, fderiv ℝ (u i) y (b i) * v y) =
      Δ w y * φ y * gaussianWeight y := fun y ↦ by
    dsimp only [u, v, Pi.mul_apply]
    rw [← Finset.sum_mul,
      ← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hw_fd1.differentiable one_ne_zero y)]
    ring
  simp_rw [hlhs_pt, hrhs_pt] at hsum_eq
  have hint_grad : Integrable (fun y ↦ ⟪∇ w y, ∇ φ y⟫_ℝ * gaussianWeight y) := by
    have hmeas : AEStronglyMeasurable (fun y ↦ ⟪∇ w y, ∇ φ y⟫_ℝ) volume :=
      (((toDual ℝ _).symm.continuous.comp (hw.continuous_fderiv (by norm_num))).inner
        ((toDual ℝ _).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero))).aestronglyMeasurable
    refine integrable_mul_gaussianWeight_of_bound (C := B * C) (k := k) hmeas fun y ↦ ?_
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hw1 y) (hφ1 y) (norm_nonneg _) hB).trans_eq (by ring))
  have hint_y : Integrable (fun y ↦ 1 / 2 * ⟪y, ∇ w y⟫_ℝ * φ y * gaussianWeight y) := by
    have hmeas : AEStronglyMeasurable (fun y ↦ 1 / 2 * ⟪y, ∇ w y⟫_ℝ * φ y) volume :=
      ((continuous_const.mul (continuous_id.inner
        ((toDual ℝ _).symm.continuous.comp (hw.continuous_fderiv (by norm_num))))).mul
        hφ.continuous).aestronglyMeasurable
    refine integrable_mul_gaussianWeight_of_bound (C := B * C) (k := k + 1) hmeas fun y ↦ ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hyw : |⟪y, ∇ w y⟫_ℝ| ≤ B * ‖y‖ :=
      (abs_real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hw1 y) (norm_nonneg y))
    have hmul := mul_le_mul hyw (hφ0 y) (abs_nonneg _) (mul_nonneg hB (norm_nonneg y))
    linarith [mul_le_mul_of_nonneg_left (one_add_norm_pow_mul_norm_le k y) (mul_nonneg hB hC)]
  have hint_lap : Integrable (fun y ↦ Δ w y * φ y * gaussianWeight y) := by
    have hpt : (fun y ↦ Δ w y * φ y * gaussianWeight y) =
        fun y ↦ ∑ i, fderiv ℝ (u i) y (b i) * v y := funext fun y ↦ (hrhs_pt y).symm
    rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ hint_du_v i
  rw [integral_sub hint_grad hint_y] at hsum_eq
  have hcomb : (fun y ↦ (Δ w y - 1 / 2 * ⟪y, ∇ w y⟫_ℝ) * φ y * gaussianWeight y) =
      fun y ↦ Δ w y * φ y * gaussianWeight y -
        1 / 2 * ⟪y, ∇ w y⟫_ℝ * φ y * gaussianWeight y := funext fun y ↦ by ring
  rw [hcomb, integral_sub hint_lap hint_y]
  linarith

/-- Weighted Cauchy–Schwarz inequality against a nonnegative weight `wt`. -/
theorem integral_abs_mul_le_sqrt_mul_sqrt {N : ℕ} {wt f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hwt : ∀ y, 0 ≤ wt y)
    (hfg : Integrable (fun y ↦ |f y * g y| * wt y))
    (hf2 : Integrable (fun y ↦ (f y) ^ 2 * wt y))
    (hg2 : Integrable (fun y ↦ (g y) ^ 2 * wt y)) :
    ∫ y, |f y * g y| * wt y ≤
      Real.sqrt (∫ y, (f y) ^ 2 * wt y) * Real.sqrt (∫ y, (g y) ^ 2 * wt y) := by
  set I : ℝ := ∫ y, |f y * g y| * wt y
  set A : ℝ := ∫ y, (f y) ^ 2 * wt y
  set B : ℝ := ∫ y, (g y) ^ 2 * wt y
  have hA : 0 ≤ A := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hwt y)
  have hB : 0 ≤ B := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hwt y)
  have hyoung : ∀ ε > (0 : ℝ), I ≤ ε / 2 * A + 1 / (2 * ε) * B := by
    intro ε hε
    have hdom : Integrable
        (fun y ↦ ε / 2 * ((f y) ^ 2 * wt y) + 1 / (2 * ε) * ((g y) ^ 2 * wt y)) :=
      (hf2.const_mul (ε / 2)).add (hg2.const_mul (1 / (2 * ε)))
    have hle := integral_mono hfg hdom fun y ↦ by
      have hsq : 0 ≤ (Real.sqrt ε * |f y| - (Real.sqrt ε)⁻¹ * |g y|) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt ε * |f y| - (Real.sqrt ε)⁻¹ * |g y|) ^ 2 =
          ε * (f y) ^ 2 + ε⁻¹ * (g y) ^ 2 - 2 * |f y * g y| := by
        have hs_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hε.le, inv_pow, Real.sq_sqrt hε.le,
          sq_abs, sq_abs, abs_mul]
        field_simp [hs_ne]; ring
      have hpt : |f y * g y| ≤ ε / 2 * (f y) ^ 2 + 1 / (2 * ε) * (g y) ^ 2 := by
        rw [one_div, mul_inv]; linarith
      calc |f y * g y| * wt y
          ≤ (ε / 2 * (f y) ^ 2 + 1 / (2 * ε) * (g y) ^ 2) * wt y :=
            mul_le_mul_of_nonneg_right hpt (hwt y)
        _ = ε / 2 * ((f y) ^ 2 * wt y) + 1 / (2 * ε) * ((g y) ^ 2 * wt y) := by ring
    rwa [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul,
      integral_const_mul] at hle
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    have hε : 0 < B / I + 1 := add_pos_of_nonneg_of_pos (div_nonneg hB hlt.le) zero_lt_one
    have h := hyoung (B / I + 1) hε
    rw [← hA0, mul_zero, zero_add, one_div_mul_eq_div] at h
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (B / I + 1))).mp h
    have hBI : (B / I) * I = B := div_mul_cancel₀ B hlt.ne'
    nlinarith
  · rcases eq_or_lt_of_le hB with hB0 | hB_pos
    · rw [← hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      have h := hyoung (I / A) (div_pos hlt hA_pos)
      rw [← hB0, mul_zero, add_zero] at h
      have hsimp : (I / A) / 2 * A = I / 2 := by field_simp [hA_pos.ne']
      linarith
    · have h := hyoung (Real.sqrt B / Real.sqrt A)
        (div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos))
      have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      have hsimp : (Real.sqrt B / Real.sqrt A) / 2 * A +
          1 / (2 * (Real.sqrt B / Real.sqrt A)) * B = Real.sqrt A * Real.sqrt B := by
        field_simp [hsA, hsB]
        rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]; ring
      linarith

/-- Weighted power Jensen inequality for `q > 1` against any finite positive weight `wt`:
`(∫ wt)^{1 - q} (∫ f wt)^q ≤ ∫ f^q wt` for `f ≥ 0`. -/
theorem rpow_integral_mul_le_integral_rpow_mul {N : ℕ} {q : ℝ} (hq : 1 < q)
    {wt f : EuclideanSpace ℝ (Fin N) → ℝ} (hwt : ∀ y, 0 ≤ wt y) (hf : ∀ y, 0 ≤ f y)
    (hwt_pos : 0 < ∫ y, wt y) (hwt_int : Integrable wt)
    (hf_int : Integrable (fun y ↦ f y * wt y))
    (hfq_int : Integrable (fun y ↦ (f y) ^ q * wt y)) :
    (∫ y, wt y) ^ (1 - q) * (∫ y, f y * wt y) ^ q ≤ ∫ y, (f y) ^ q * wt y := by
  set M : ℝ := ∫ y, wt y
  set S : ℝ := ∫ y, f y * wt y
  have hS_nn : 0 ≤ S := integral_nonneg fun y ↦ mul_nonneg (hf y) (hwt y)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0, Real.zero_rpow (by linarith : q ≠ 0), mul_zero]
    exact integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (hf y) q) (hwt y)
  · have hq0 : 0 < q := by linarith
    let m : ℝ := S / M
    have hm : 0 < m := div_pos hS_pos hwt_pos
    have htan : ∀ x ≥ (0 : ℝ), q * m ^ (q - 1) * x - (q - 1) * m ^ q ≤ x ^ q := fun x hx ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / q) (w₂ := (q - 1) / q)
        (p₁ := x ^ q) (p₂ := m ^ q) (by positivity) (by positivity)
        (Real.rpow_nonneg hx q) (Real.rpow_nonneg hm.le q) (by field_simp [hq0.ne']; ring)
      have hx1 : (x ^ q) ^ (1 / q) = x := by
        rw [← Real.rpow_mul hx, mul_one_div_cancel hq0.ne', Real.rpow_one]
      have hm1 : (m ^ q) ^ ((q - 1) / q) = m ^ (q - 1) := by
        rw [← Real.rpow_mul hm.le, mul_div_cancel₀ _ hq0.ne']
      rw [hx1, hm1] at hgm
      have hmul := mul_le_mul_of_nonneg_left hgm hq0.le
      have hrhs : q * (1 / q * x ^ q + (q - 1) / q * m ^ q) = x ^ q + (q - 1) * m ^ q := by
        field_simp [hq0.ne']
      linarith
    have hint_lhs : Integrable (fun y ↦ (q * m ^ (q - 1)) * (f y * wt y) -
        ((q - 1) * m ^ q) * wt y) :=
      (hf_int.const_mul _).sub (hwt_int.const_mul _)
    have hmono := integral_mono hint_lhs hfq_int fun y ↦
      calc (q * m ^ (q - 1)) * (f y * wt y) - ((q - 1) * m ^ q) * wt y
          = (q * m ^ (q - 1) * f y - (q - 1) * m ^ q) * wt y := by ring
        _ ≤ (f y) ^ q * wt y := mul_le_mul_of_nonneg_right (htan (f y) (hf y)) (hwt y)
    rw [integral_sub (hf_int.const_mul _) (hwt_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hSM : S = m * M := by dsimp only [m]; exact (div_mul_cancel₀ S hwt_pos.ne').symm
    have hlhs_eq : q * m ^ (q - 1) * S - (q - 1) * m ^ q * M = M ^ (1 - q) * S ^ q := by
      have hm_pow : m ^ (q - 1) * m = m ^ q := by
        rw [Real.rpow_sub_one hm.ne', div_mul_cancel₀ _ hm.ne']
      have h1 : q * m ^ (q - 1) * S - (q - 1) * m ^ q * M = m ^ q * M := by
        rw [hSM, show q * m ^ (q - 1) * (m * M) = q * (m ^ (q - 1) * m) * M by ring, hm_pow]; ring
      rw [h1]; dsimp only [m]
      rw [Real.div_rpow hS_pos.le hwt_pos.le, div_eq_mul_inv,
        show S ^ q * (M ^ q)⁻¹ * M = ((M ^ q)⁻¹ * M) * S ^ q by ring,
        ← Real.rpow_neg hwt_pos.le, ← Real.rpow_add_one hwt_pos.ne', show -q + 1 = 1 - q by ring]
    linarith

/-- Quantitative finite-time blow-up horizon for superlinear scalar differential inequalities: for
`c > 0` and `q > 1`, there exists `T_star > 0` depending only on `(c, q)` such that no nonnegative
differentiable function `I` on `[s₀, s₀ + T_star]` can satisfy `1 + c * (I s) ^ q ≤ I' s`. -/
theorem exists_blowUp_horizon_of_superlinear_ode {c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    ∃ T_star > 0, ∀ {s₀ : ℝ} {I I' : ℝ → ℝ},
      (∀ s ∈ Icc s₀ (s₀ + T_star), 0 ≤ I s) →
      (∀ s ∈ Icc s₀ (s₀ + T_star), HasDerivAt I (I' s) s) →
      ¬ (∀ s ∈ Icc s₀ (s₀ + T_star), 1 + c * (I s) ^ q ≤ I' s) := by
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q - 1 := sub_pos.mpr hq
  let γ : ℝ := min 1 c / (2 : ℝ) ^ q
  have hγ : 0 < γ := div_pos (lt_min zero_lt_one hc) (by positivity)
  have hlow : ∀ x ≥ (0 : ℝ), γ * (1 + x) ^ q ≤ 1 + c * x ^ q := fun x hx ↦ by
    by_cases hx1 : x ≤ 1
    · have h1 : (1 + x) ^ q ≤ (2 : ℝ) ^ q := Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
      calc γ * (1 + x) ^ q ≤ (min 1 c / (2 : ℝ) ^ q) * (2 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_left h1 hγ.le
        _ = min 1 c := div_mul_cancel₀ _ (by positivity)
        _ ≤ 1 := min_le_left _ _
        _ ≤ 1 + c * x ^ q := le_add_of_nonneg_right (mul_nonneg hc.le (Real.rpow_nonneg hx q))
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      have h1 : (1 + x) ^ q ≤ (2 : ℝ) ^ q * x ^ q :=
        (Real.rpow_le_rpow (by positivity) (by linarith : 1 + x ≤ 2 * x) hq0.le).trans_eq
          (Real.mul_rpow zero_le_two hx)
      calc γ * (1 + x) ^ q ≤ (min 1 c / (2 : ℝ) ^ q) * ((2 : ℝ) ^ q * x ^ q) :=
            mul_le_mul_of_nonneg_left h1 hγ.le
        _ = min 1 c * x ^ q := by field_simp [(by positivity : (2 : ℝ) ^ q ≠ 0)]
        _ ≤ c * x ^ q := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx q)
        _ ≤ 1 + c * x ^ q := by linarith
  let T_star : ℝ := 2 / ((q - 1) * γ)
  have hT_pos : 0 < T_star := by dsimp only [T_star]; positivity
  refine ⟨T_star, hT_pos, fun {s₀ I I'} hI_nn hI_der hode ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ (1 + I s) ^ (-(q - 1))
  let g' : ℝ → ℝ := fun s ↦ -(q - 1) * (1 + I s) ^ (-q) * I' s
  have hg_der : ∀ s ∈ Icc s₀ (s₀ + T_star), HasDerivAt g (g' s) s := fun s hs ↦ by
    have hpos : 0 < 1 + I s := by linarith [hI_nn s hs]
    refine (((hI_der s hs).const_add 1).rpow_const (p := -(q - 1)) (Or.inl hpos.ne')).congr_deriv ?_
    dsimp only [g']
    rw [show -(q - 1) - 1 = -q by ring]; ring
  have hg_cont : ContinuousOn g (Icc s₀ (s₀ + T_star)) :=
    fun s hs ↦ (hg_der s hs).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g g' (lt_add_of_pos_right s₀ hT_pos) hg_cont
    fun s hs ↦ hg_der s ⟨hs.1.le, hs.2.le⟩
  have hξ_mem : ξ ∈ Icc s₀ (s₀ + T_star) := ⟨hξ.1.le, hξ.2.le⟩
  have h1I_pos : 0 < 1 + I ξ := by linarith [hI_nn ξ hξ_mem]
  have hI'_lo : γ * (1 + I ξ) ^ q ≤ I' ξ := (hlow (I ξ) (hI_nn ξ hξ_mem)).trans (hode ξ hξ_mem)
  have hg'_hi : g' ξ ≤ -(q - 1) * γ := by
    have hfac_np : -(q - 1) * (1 + I ξ) ^ (-q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg h1I_pos.le (-q))
    calc g' ξ = (-(q - 1) * (1 + I ξ) ^ (-q)) * I' ξ := rfl
      _ ≤ (-(q - 1) * (1 + I ξ) ^ (-q)) * (γ * (1 + I ξ) ^ q) :=
          mul_le_mul_of_nonpos_left hI'_lo hfac_np
      _ = -(q - 1) * γ * ((1 + I ξ) ^ (-q) * (1 + I ξ) ^ q) := by ring
      _ = -(q - 1) * γ := by rw [← Real.rpow_add h1I_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hdiff_eq : g (s₀ + T_star) - g s₀ = g' ξ * T_star := by
    rw [add_sub_cancel_left] at hmvt
    exact (div_eq_iff hT_pos.ne').mp hmvt.symm
  have hprod : g' ξ * T_star ≤ -2 := by
    have h1 := mul_le_mul_of_nonneg_right hg'_hi hT_pos.le
    have h2 : -(q - 1) * γ * T_star = -2 := by
      dsimp only [T_star]; field_simp [hqm.ne', hγ.ne']
    linarith
  have hg0_le1 : g s₀ ≤ 1 := by
    dsimp only [g]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [hI_nn s₀ ⟨le_rfl, (lt_add_of_pos_right s₀ hT_pos).le⟩]) (by linarith)
  have hgT_pos : 0 < g (s₀ + T_star) := by
    dsimp only [g]
    exact Real.rpow_pos_of_pos
      (by linarith [hI_nn (s₀ + T_star) ⟨(lt_add_of_pos_right s₀ hT_pos).le, le_rfl⟩]) _
  linarith

/-! ### Part 2: Parabolic bootstrap bridge, similarity PDE, and uniform subslab bounds -/

/-- For `1 < p` and `a ∈ ℝ`, `nonlinearity p a` has a locally `α`-Hölder derivative for some
`α ∈ (0, 1)`. -/
theorem exists_hasLocallyHolderDeriv_nonlinearity {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ PDE.HasLocallyHolderDeriv α (nonlinearity p a) := by
  obtain ⟨α, hα0, hα1, hhol⟩ := exists_holderOnWith_deriv_nonlinearity hp a
  exact ⟨α, hα0, hα1, PDE.hasLocallyHolderDeriv_iff _ _ |>.mpr
    ⟨contDiff_one_nonlinearity hp a, hhol⟩⟩

/-- Every `IsSemilinearHeatBlowUpSol N p a T u` satisfies `PDE.IsClassicalSemilinearHeatSol`. -/
theorem IsSemilinearHeatBlowUpSol.isClassicalSemilinearHeatSol {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    PDE.IsClassicalSemilinearHeatSol (nonlinearity p a) T u := by
  rw [PDE.isClassicalSemilinearHeatSol_iff]
  refine ⟨hu.blowUpTime_pos, hu.continuousOn, hu.contDiff_two, fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_,
    hu.hasDerivAt⟩
  obtain ⟨M, hM0, hM⟩ := hu.bounded_on_Ioc t₂ ⟨ht₁.trans_le ht₁₂, ht₂⟩
  exact ⟨M, hM0, fun t ht x ↦ hM t ⟨ht₁.trans_le ht.1, ht.2⟩ x⟩

private lemma sub_exp_neg_mem_Ioo {T s : ℝ} (hT : 0 < T) (hs : -Real.log T < s) :
    T - Real.exp (-s) ∈ Ioo 0 T := by
  have hexp : Real.exp (-s) < T := (Real.lt_log_iff_exp_lt hT).mp (by linarith)
  exact ⟨sub_pos.mpr hexp, sub_lt_self T (Real.exp_pos _)⟩

private lemma hasDerivAt_comp_time_space {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ Φ_t : ℝ → E → V} {t_a t_b s t' : ℝ} {x' : E} {t_fn : ℝ → ℝ} {x_fn : ℝ → E}
    {L : E →L[ℝ] V}
    (ht₀ : t_fn s ∈ Ioo t_a t_b)
    (hL : HasFDerivAt (Φ (t_fn s)) L (x_fn s))
    (hΦ_t : ∀ r ∈ Ioo t_a t_b, ∀ x, HasDerivAt (fun τ ↦ Φ τ x) (Φ_t r x) r)
    (hcont : ContinuousAt (Function.uncurry Φ_t) (t_fn s, x_fn s))
    (ht : HasDerivAt t_fn t' s) (hx : HasDerivAt x_fn x' s) :
    HasDerivAt (fun τ ↦ Φ (t_fn τ) (x_fn τ)) (t' • Φ_t (t_fn s) (x_fn s) + L x') s := by
  set t₀ := t_fn s
  set x₀ := x_fn s
  have hpart2 : HasDerivAt (fun τ ↦ Φ t₀ (x_fn τ)) (L x') s := hL.comp_hasDerivAt s hx
  have hlin : HasDerivAt (fun τ ↦ (t_fn τ - t₀) • Φ_t t₀ x₀) (t' • Φ_t t₀ x₀) s := by
    simpa using (ht.sub_const t₀).smul_const (Φ_t t₀ x₀)
  let R_rem : ℝ → V := fun τ ↦ Φ (t_fn τ) (x_fn τ) - Φ t₀ (x_fn τ) - (t_fn τ - t₀) • Φ_t t₀ x₀
  have hR0 : HasDerivAt R_rem 0 s := by
    rw [hasDerivAt_iff_isLittleO]
    have hRs : R_rem s = 0 := by simp [R_rem, t₀]
    simp only [hRs, sub_zero, smul_zero]
    have h_o : R_rem =o[𝓝 s] fun τ ↦ t_fn τ - t₀ := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
      filter_upwards [ht.continuousAt.eventually (Ioo_mem_nhds ht₀.1 ht₀.2),
        ht.continuousAt.eventually (Metric.ball_mem_nhds t₀ hδ_pos),
        hx.continuousAt.eventually (Metric.ball_mem_nhds x₀ hδ_pos)] with τ hτ_Ioo hτ_t hτ_x
      let g : ℝ → V := fun r ↦ Φ r (x_fn τ) - (r - t₀) • Φ_t t₀ x₀
      have hg_der : ∀ r ∈ uIcc t₀ (t_fn τ),
          HasDerivWithinAt g (Φ_t r (x_fn τ) - Φ_t t₀ x₀) (uIcc t₀ (t_fn τ)) r := fun r hr ↦ by
        have hr_Ioo : r ∈ Ioo t_a t_b :=
          ⟨lt_of_lt_of_le (lt_min ht₀.1 hτ_Ioo.1) hr.1,
            lt_of_le_of_lt hr.2 (max_lt ht₀.2 hτ_Ioo.2)⟩
        exact ((hΦ_t r hr_Ioo (x_fn τ)).sub
          (by simpa using ((hasDerivAt_id r).sub_const t₀).smul_const (Φ_t t₀ x₀))
          ).hasDerivWithinAt
      have hg_bd : ∀ r ∈ uIcc t₀ (t_fn τ), ‖Φ_t r (x_fn τ) - Φ_t t₀ x₀‖ ≤ ε := fun r hr ↦ by
        have hr_dist : dist r t₀ < δ := by
          rw [Real.dist_eq] at hτ_t ⊢
          rcases le_total t₀ (t_fn τ) with hle | hle
          · rw [uIcc_of_le hle] at hr
            rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hle)] at *
            linarith [hr.2]
          · rw [uIcc_of_ge hle] at hr
            rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hle)] at *
            linarith [hr.1]
        have hp_dist : dist (r, x_fn τ) (t₀, x₀) < δ :=
          max_lt hr_dist (mem_ball.mp hτ_x)
        exact ((dist_eq_norm (Φ_t r (x_fn τ)) (Φ_t t₀ x₀)).symm.trans_lt (hδ hp_dist)).le
      have hmvt := (convex_uIcc t₀ (t_fn τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_der hg_bd left_mem_uIcc right_mem_uIcc
      dsimp only [g] at hmvt
      rw [sub_self, zero_smul, sub_zero, sub_right_comm] at hmvt
      simpa only [R_rem, t₀, Real.norm_eq_abs] using hmvt
    have hbigO : (fun τ ↦ t_fn τ - t₀) =O[𝓝 s] fun τ ↦ τ - s := ht.isBigO_sub
    exact h_o.trans_isBigO hbigO
  have hsum := (hR0.add hlin).add hpart2
  rw [zero_add] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  dsimp only [R_rem, Pi.add_apply]
  abel

private lemma hasFDerivAt_affine_smul {N : ℕ} (x₀ z : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ x₀ + r • w)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z := by
  refine (((hasFDerivAt_const (𝕜 := ℝ) x₀ z).add ((hasFDerivAt_id z).const_smul r)).congr_fderiv
    (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_sub_exp_neg (T s : ℝ) :
    HasDerivAt (fun τ ↦ T - Real.exp (-τ)) (Real.exp (-s)) s := by
  refine (((hasDerivAt_const s T).sub ((hasDerivAt_id s).neg.exp)).congr_deriv
    (by simp only [Pi.neg_apply, id_eq]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_exp_neg_div_two (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ / 2)) (-(1 / 2 : ℝ) * Real.exp (-s / 2)) s := by
  refine ((((hasDerivAt_id s).neg.div_const 2).exp).congr_deriv
    (by simp only [Pi.neg_apply, id_eq]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_affine_exp_half {N : ℕ} (x₀ y : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    HasDerivAt (fun τ ↦ x₀ + Real.exp (-τ / 2) • y)
      ((-(1 / 2 : ℝ) * Real.exp (-s / 2)) • y) s := by
  refine (((hasDerivAt_const s x₀).add
    ((hasDerivAt_exp_neg_div_two s).smul_const y)).congr_deriv
    (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_inv_scalingPhi {p : ℝ} (hp : 1 < p) (a : ℝ) {s : ℝ} (hs0 : 0 < s) :
    HasDerivAt (fun τ ↦ (scalingPhi p a τ)⁻¹)
      (-(1 / (p - 1)) * (1 - a / s) * (scalingPhi p a s)⁻¹) s := by
  have hphi_pos := scalingPhi_pos p a hs0
  refine ((hasDerivAt_scalingPhi hp a hs0).inv hphi_pos.ne').congr_deriv ?_
  have hpm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp [hphi_pos.ne', hpm, hs0.ne']

private lemma fderiv_two_comp_affine {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContDiff ℝ 2 g) (c r : ℝ) (x₀ y : EuclideanSpace ℝ (Fin N)) :
    let h := fun z : EuclideanSpace ℝ (Fin N) ↦ c * g (x₀ + r • z)
    fderiv ℝ h y = (c * r) • fderiv ℝ g (x₀ + r • y) ∧
      fderiv ℝ (fderiv ℝ h) y = (c * r ^ 2) • fderiv ℝ (fderiv ℝ g) (x₀ + r • y) := by
  intro h
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hfd1 : ∀ z, fderiv ℝ h z = (c * r) • fderiv ℝ g (x₀ + r • z) := fun z ↦ by
    have hd := (((hg.of_le one_le_two).differentiable one_ne_zero (x₀ + r • z)).hasFDerivAt.comp z
      (hasFDerivAt_affine_smul x₀ z r)).const_mul c
    refine hd.fderiv.trans ?_
    ext v; simp [mul_assoc]
  refine ⟨hfd1 y, ?_⟩
  rw [funext hfd1]
  have hd2 := ((hg1.differentiable one_ne_zero (x₀ + r • y)).hasFDerivAt.comp y
    (hasFDerivAt_affine_smul x₀ y r)).const_smul (c * r)
  refine hd2.fderiv.trans ?_
  ext v w
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul]
  ring

private lemma iteratedFDeriv_comp_affine {N : ℕ} {i : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContDiff ℝ i g) (c r : ℝ) (x₀ y : EuclideanSpace ℝ (Fin N)) :
    iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin N) ↦ c * g (x₀ + r • z)) y =
      (c * r ^ i) • iteratedFDeriv ℝ i g (x₀ + r • y) := by
  let g₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ g (x₀ + z)
  have hg₁ : ContDiff ℝ i g₁ := hg.comp (contDiff_const.add contDiff_id)
  have hsmul : ContDiff ℝ i (fun z ↦ g₁ (r • z)) := hg₁.comp (contDiff_id.const_smul r)
  change iteratedFDeriv ℝ i (fun z ↦ c • g₁ (r • z)) y = _
  rw [iteratedFDeriv_const_smul_apply' hsmul.contDiffAt,
    congrFun (iteratedFDeriv_comp_const_smul r hg₁) y,
    show iteratedFDeriv ℝ i g₁ (r • y) = iteratedFDeriv ℝ i g (x₀ + r • y) from
      iteratedFDeriv_comp_add_left i x₀ (r • y),
    smul_smul]

/-- Spatial `C³` regularity of `similarityTransform p a T x₀ u s` for `-Real.log T < s`. -/
theorem contDiff_three_similarityTransform {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs : -Real.log T < s) :
    ContDiff ℝ 3 (similarityTransform p a T x₀ u s) := by
  obtain ⟨α, hα0, hα1, hF⟩ := exists_hasLocallyHolderDeriv_nonlinearity hp a
  have ht := sub_exp_neg_mem_Ioo hu.blowUpTime_pos hs
  have hu3 := PDE.contDiff_three_of_isClassicalSemilinearHeatSol hα0 hα1 hF
    hu.isClassicalSemilinearHeatSol ht
  rw [funext (similarityTransform_def p a T x₀ u s)]
  exact contDiff_const.mul (hu3.comp (contDiff_const.add (contDiff_id.const_smul _)))

/-- Spatial gradient of `similarityTransform` for `-Real.log T < s`. -/
theorem gradient_similarityTransform {N : ℕ} {p a T : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs : -Real.log T < s)
    (y : EuclideanSpace ℝ (Fin N)) :
    ∇ (similarityTransform p a T x₀ u s) y =
      ((scalingPhi p a s)⁻¹ * Real.exp (-s / 2)) •
        ∇ (u (T - Real.exp (-s))) (x₀ + Real.exp (-s / 2) • y) := by
  have ht := sub_exp_neg_mem_Ioo hu.blowUpTime_pos hs
  have h1 := (fderiv_two_comp_affine (hu.contDiff_two _ ht) (scalingPhi p a s)⁻¹
    (Real.exp (-s / 2)) x₀ y).1
  change (toDual ℝ _).symm (fderiv ℝ (similarityTransform p a T x₀ u s) y) = _
  rw [funext (similarityTransform_def p a T x₀ u s), h1, map_smul]; rfl

/-- Spatial Laplacian of `similarityTransform` for `-Real.log T < s`. -/
theorem laplacian_similarityTransform {N : ℕ} {p a T : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs : -Real.log T < s)
    (y : EuclideanSpace ℝ (Fin N)) :
    Δ (similarityTransform p a T x₀ u s) y =
      (scalingPhi p a s)⁻¹ * Real.exp (-s) *
        Δ (u (T - Real.exp (-s))) (x₀ + Real.exp (-s / 2) • y) := by
  have ht := sub_exp_neg_mem_Ioo hu.blowUpTime_pos hs
  have h2 := (fderiv_two_comp_affine (hu.contDiff_two _ ht) (scalingPhi p a s)⁻¹
    (Real.exp (-s / 2)) x₀ y).2
  have hexp : (Real.exp (-s / 2)) ^ 2 = Real.exp (-s) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    funext (similarityTransform_def p a T x₀ u s), h2, hexp, map_smul, smul_eq_mul]

/-- Pointwise similarity parabolic equation for `w = similarityTransform p a T x₀ u` whenever
`0 < s` and `-Real.log T < s`. -/
theorem hasDerivAt_similarityTransform {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s)
    (y : EuclideanSpace ℝ (Fin N)) :
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun τ ↦ w τ y)
      (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ - 1 / (p - 1) * (1 - a / s) * w s y +
        Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a s * w s y)) s := by
  intro w
  obtain ⟨α, hα0, hα1, hF⟩ := exists_hasLocallyHolderDeriv_nonlinearity hp a
  let s_a : ℝ := (max 0 (-Real.log T) + s) / 2
  let s_b : ℝ := s + 1
  have hsa_T : -Real.log T < s_a := by
    dsimp only [s_a]; linarith [le_max_right (0 : ℝ) (-Real.log T)]
  have hs_in : s ∈ Ioo s_a s_b :=
    ⟨by dsimp only [s_a]; linarith [max_lt hs0 hsT], lt_add_one s⟩
  let t_a : ℝ := T - Real.exp (-s_a)
  let t_b : ℝ := T - Real.exp (-s_b)
  have hta_pos : 0 < t_a := (sub_exp_neg_mem_Ioo hu.blowUpTime_pos hsa_T).1
  have htab : t_a ≤ t_b :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [hs_in.1, hs_in.2])) T
  have htb_T : t_b < T := sub_lt_self T (Real.exp_pos _)
  obtain ⟨_, _, _, _, _, _, hcont_dt, _⟩ :=
    PDE.exists_global_deriv_bounds_of_isClassicalSemilinearHeatSol hα0 hα1 hF
      hu.isClassicalSemilinearHeatSol hta_pos htab htb_T
  let t_fn : ℝ → ℝ := fun τ ↦ T - Real.exp (-τ)
  let x_fn : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ x₀ + Real.exp (-τ / 2) • y
  have ht_in : t_fn s ∈ Ioo t_a t_b :=
    ⟨sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith [hs_in.1])) T,
      sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith [hs_in.2])) T⟩
  have hu_fd := ((hu.contDiff_two (t_fn s) ⟨hta_pos.trans ht_in.1, ht_in.2.trans htb_T⟩
    ).of_le one_le_two).differentiable one_ne_zero (x_fn s) |>.hasFDerivAt
  have hdt_at : ContinuousAt (Function.uncurry fun t x ↦ deriv (fun τ ↦ u τ x) t)
      (t_fn s, x_fn s) :=
    hcont_dt.continuousAt (Filter.mem_of_superset
      (prod_mem_nhds (Ioo_mem_nhds ht_in.1 ht_in.2) univ_mem)
      (prod_mono Ioo_subset_Icc_self (subset_univ _)))
  have hu_comp := hasDerivAt_comp_time_space ht_in hu_fd
    (fun r hr x ↦ (hu.isClassicalSemilinearHeatSol.differentiableAt
      ⟨hta_pos.trans hr.1, hr.2.trans htb_T⟩ x).hasDerivAt)
    hdt_at (hasDerivAt_sub_exp_neg T s) (hasDerivAt_affine_exp_half x₀ y s)
  have hprod := (hasDerivAt_inv_scalingPhi hp a hs0).mul hu_comp
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
    similarityTransform_def p a T x₀ u τ y)).congr_deriv ?_
  have hpde := hu.isClassicalSemilinearHeatSol.deriv_eq
    ⟨hta_pos.trans ht_in.1, ht_in.2.trans htb_T⟩ (x_fn s)
  have hfderiv_inner : fderiv ℝ (u (t_fn s)) (x_fn s)
      ((-(1 / 2 : ℝ) * Real.exp (-s / 2)) • y) =
      -(1 / 2 : ℝ) * Real.exp (-s / 2) * ⟪y, ∇ (u (t_fn s)) (x_fn s)⟫_ℝ := by
    rw [map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_comm]
  have hexp_phi : (scalingPhi p a s)⁻¹ * Real.exp (-s) =
      Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) := by
    have hpm : p - 1 ≠ 0 := by linarith
    rw [scalingPhi_def, mul_inv, ← Real.exp_neg, ← Real.rpow_neg hs0.le,
      show Real.exp (-(s / (p - 1))) * s ^ (-(-a / (p - 1))) * Real.exp (-s) =
        (Real.exp (-(s / (p - 1))) * Real.exp (-s)) * s ^ (-(-a / (p - 1))) by ring,
      ← Real.exp_add]
    congr 1
    · congr 1; field_simp [hpm]; ring
    · congr 1; ring
  dsimp only [t_fn, x_fn, w] at hpde hfderiv_inner ⊢
  rw [smul_eq_mul, hpde, hfderiv_inner, laplacian_similarityTransform x₀ hu hsT y,
    gradient_similarityTransform x₀ hu hsT y, inner_smul_right,
    mul_similarityTransform_eq p a T x₀ u hs0 y, similarityTransform_def p a T x₀ u s y]
  linear_combination (nonlinearity p a (u (T - Real.exp (-s)) (x₀ + Real.exp (-s / 2) • y))) *
    hexp_phi

/-- Explicit formula for the similarity-time derivative `deriv (fun τ ↦ w τ y) s` whenever `0 < s`
and `-Real.log T < s`. -/
theorem deriv_similarityTransform_eq {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s)
    (y : EuclideanSpace ℝ (Fin N)) :
    let w := similarityTransform p a T x₀ u
    deriv (fun τ ↦ w τ y) s =
      Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ - 1 / (p - 1) * (1 - a / s) * w s y +
        Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a s * w s y) :=
  (hasDerivAt_similarityTransform hp x₀ hu hs0 hsT y).deriv

/-- Spatial `C¹` regularity of `y ↦ deriv (fun τ ↦ w τ y) s` for `0 < s` and `-Real.log T < s`. -/
theorem contDiff_one_deriv_similarityTransform {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    ContDiff ℝ 1 (fun y ↦ deriv (fun τ ↦ similarityTransform p a T x₀ u τ y) s) := by
  let w := similarityTransform p a T x₀ u
  have hw3 : ContDiff ℝ 3 (w s) := contDiff_three_similarityTransform hp x₀ hu hsT
  have hw1 : ContDiff ℝ 1 (w s) := hw3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hlap : ContDiff ℝ 1 (Δ (w s)) := hw3.laplacian (m := 1) (by norm_num)
  have hgrad : ContDiff ℝ 1 (∇ (w s)) :=
    (toDual ℝ _).symm.contDiff.comp
      ((hw3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right (m := 1) (by norm_num))
  have hinner : ContDiff ℝ 1 (fun y ↦ 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) :=
    contDiff_const.mul (contDiff_id.inner ℝ hgrad)
  have hlin : ContDiff ℝ 1 (fun y ↦ 1 / (p - 1) * (1 - a / s) * w s y) :=
    contDiff_const.mul hw1
  have hnl : ContDiff ℝ 1 (fun y ↦ Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
      nonlinearity p a (scalingPhi p a s * w s y)) :=
    contDiff_const.mul ((contDiff_one_nonlinearity hp a).comp (contDiff_const.mul hw1))
  have heq : (fun y ↦ deriv (fun τ ↦ w τ y) s) = fun y ↦
      Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ - 1 / (p - 1) * (1 - a / s) * w s y +
        Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a s * w s y) :=
    funext (deriv_similarityTransform_eq hp x₀ hu hs0 hsT)
  change ContDiff ℝ 1 (fun y ↦ deriv (fun τ ↦ w τ y) s)
  rw [heq]
  exact ((hlap.sub hinner).sub hlin).add hnl

/-- Commutation `∂_s (∇ (w s) y) = ∇ (∂_s w s) y` for `w = similarityTransform p a T x₀ u`
whenever `0 < s` and `-Real.log T < s`. -/
theorem hasDerivAt_gradient_similarityTransform {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s)
    (y : EuclideanSpace ℝ (Fin N)) :
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun τ ↦ ∇ (w τ) y) (∇ (fun z ↦ deriv (fun τ ↦ w τ z) s) y) s := by
  intro w
  obtain ⟨α, hα0, hα1, hF⟩ := exists_hasLocallyHolderDeriv_nonlinearity hp a
  let s_a : ℝ := (max 0 (-Real.log T) + s) / 2
  let s_b : ℝ := s + 1
  have hsa_T : -Real.log T < s_a := by
    dsimp only [s_a]; linarith [le_max_right (0 : ℝ) (-Real.log T)]
  have hs_in : s ∈ Ioo s_a s_b :=
    ⟨by dsimp only [s_a]; linarith [max_lt hs0 hsT], lt_add_one s⟩
  let t_a : ℝ := T - Real.exp (-s_a)
  let t_b : ℝ := T - Real.exp (-s_b)
  have hta_pos : 0 < t_a := (sub_exp_neg_mem_Ioo hu.blowUpTime_pos hsa_T).1
  have htab : t_a ≤ t_b :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [hs_in.1, hs_in.2])) T
  have htb_T : t_b < T := sub_lt_self T (Real.exp_pos _)
  obtain ⟨_, _, _, _, _, _, hcont_dt, hcont_grad_dt⟩ :=
    PDE.exists_global_deriv_bounds_of_isClassicalSemilinearHeatSol hα0 hα1 hF
      hu.isClassicalSemilinearHeatSol hta_pos htab htb_T
  let t_fn : ℝ → ℝ := fun τ ↦ T - Real.exp (-τ)
  let x_fn : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ x₀ + Real.exp (-τ / 2) • y
  have ht_in : t_fn s ∈ Ioo t_a t_b :=
    ⟨sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith [hs_in.1])) T,
      sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith [hs_in.2])) T⟩
  have ht_Ioo : t_fn s ∈ Ioo 0 T := ⟨hta_pos.trans ht_in.1, ht_in.2.trans htb_T⟩
  have hu3 := PDE.contDiff_three_of_isClassicalSemilinearHeatSol hα0 hα1 hF
    hu.isClassicalSemilinearHeatSol ht_Ioo
  have hgrad_cd2 : ContDiff ℝ 2 (∇ (u (t_fn s))) :=
    (toDual ℝ _).symm.contDiff.comp (hu3.fderiv_right (m := 2) (by norm_num))
  have ht_der := hasDerivAt_sub_exp_neg T s
  have hx_der := hasDerivAt_affine_exp_half x₀ y s
  have hgrad_at : ContinuousAt
      (Function.uncurry fun t x ↦ ∇ (fun z ↦ deriv (fun τ ↦ u τ z) t) x) (t_fn s, x_fn s) :=
    hcont_grad_dt.continuousAt (Filter.mem_of_superset
      (prod_mem_nhds (Ioo_mem_nhds ht_in.1 ht_in.2) univ_mem)
      (prod_mono Ioo_subset_Icc_self (subset_univ _)))
  have hg_comp := hasDerivAt_comp_time_space ht_in
    ((hgrad_cd2.of_le one_le_two).differentiable one_ne_zero (x_fn s) |>.hasFDerivAt)
    (fun r hr x ↦ PDE.hasDerivAt_gradient_of_isClassicalSemilinearHeatSol hα0 hα1 hF
      hu.isClassicalSemilinearHeatSol ⟨hta_pos.trans hr.1, hr.2.trans htb_T⟩ x)
    hgrad_at ht_der hx_der
  let c_fn : ℝ → ℝ := fun τ ↦ (scalingPhi p a τ)⁻¹ * Real.exp (-τ / 2)
  have hphi_inv := hasDerivAt_inv_scalingPhi hp a hs0
  have hc_der : HasDerivAt c_fn
      ((-(1 / (p - 1)) * (1 - a / s) - 1 / 2) * c_fn s) s := by
    refine (hphi_inv.mul (hasDerivAt_exp_neg_div_two s)).congr_deriv ?_
    dsimp only [c_fn]; ring
  have hsmul := (hc_der.smul hg_comp).congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds hsT] with τ hτ
    exact gradient_similarityTransform x₀ hu hτ y)
  refine hsmul.congr_deriv ?_
  set c₀ := (scalingPhi p a s)⁻¹
  set r₀ := Real.exp (-s / 2)
  set U := u (t_fn s)
  set V : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ deriv (fun τ ↦ u τ x) (t_fn s)
  let rhs : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    (-(1 / (p - 1)) * (1 - a / s) * c₀) * U (x₀ + r₀ • z) +
      (c₀ * Real.exp (-s)) * V (x₀ + r₀ • z) -
      1 / 2 * (c₀ * r₀) * fderiv ℝ U (x₀ + r₀ • z) z
  have hws_der : (fun z ↦ deriv (fun τ ↦ w τ z) s) = rhs := funext fun z ↦ by
    have hu_z := hasDerivAt_comp_time_space ht_in
      (((hu3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero
        (x₀ + r₀ • z)).hasFDerivAt)
      (fun r hr x ↦ (hu.isClassicalSemilinearHeatSol.differentiableAt
        ⟨hta_pos.trans hr.1, hr.2.trans htb_T⟩ x).hasDerivAt)
      (hcont_dt.continuousAt (Filter.mem_of_superset
        (prod_mem_nhds (Ioo_mem_nhds ht_in.1 ht_in.2) univ_mem)
        (prod_mono Ioo_subset_Icc_self (subset_univ _))))
      ht_der (hasDerivAt_affine_exp_half x₀ z s)
    have hprod := ((hphi_inv.mul hu_z).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
      similarityTransform_def p a T x₀ u τ z)).deriv
    dsimp only [w, U, V, c₀, r₀, t_fn, rhs] at hprod ⊢
    rw [hprod, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have haff_y := hasFDerivAt_affine_smul x₀ y r₀
  have hU_diff : DifferentiableAt ℝ U (x_fn s) :=
    (hu3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero (x_fn s)
  have hU_fd_diff : DifferentiableAt ℝ (fderiv ℝ U) (x_fn s) :=
    ((hu3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero (x_fn s)
  have hV_diff : DifferentiableAt ℝ V (x_fn s) := by
    have hV_eq : V = fun x ↦ Δ U x + nonlinearity p a (U x) :=
      funext fun x ↦ hu.isClassicalSemilinearHeatSol.deriv_eq ht_Ioo x
    rw [hV_eq]
    exact ((hu3.laplacian (m := 1) (by norm_num)).differentiable one_ne_zero (x_fn s)).add
      (((contDiff_one_nonlinearity hp a).differentiable one_ne_zero _).comp (x_fn s) hU_diff)
  have hterm1 : HasFDerivAt (fun z ↦ (-(1 / (p - 1)) * (1 - a / s) * c₀) * U (x₀ + r₀ • z))
      ((-(1 / (p - 1)) * (1 - a / s) * c₀) •
        (fderiv ℝ U (x_fn s) ∘L (r₀ • ContinuousLinearMap.id ℝ _))) y :=
    (hU_diff.hasFDerivAt.comp y haff_y).const_mul _
  have hterm2 : HasFDerivAt (fun z ↦ (c₀ * Real.exp (-s)) * V (x₀ + r₀ • z))
      ((c₀ * Real.exp (-s)) •
        (fderiv ℝ V (x_fn s) ∘L (r₀ • ContinuousLinearMap.id ℝ _))) y :=
    (hV_diff.hasFDerivAt.comp y haff_y).const_mul _
  have hterm3 : HasFDerivAt (fun z ↦ 1 / 2 * (c₀ * r₀) * fderiv ℝ U (x₀ + r₀ • z) z)
      ((1 / 2 * (c₀ * r₀)) •
        (fderiv ℝ U (x_fn s) ∘L ContinuousLinearMap.id ℝ _ +
          (fderiv ℝ (fderiv ℝ U) (x_fn s) ∘L (r₀ • ContinuousLinearMap.id ℝ _)).flip y)) y :=
    ((hU_fd_diff.hasFDerivAt.comp y haff_y).clm_apply (hasFDerivAt_id y)).const_mul _
  have hrhs_fd : HasFDerivAt rhs
      ((-(1 / (p - 1)) * (1 - a / s) * c₀) •
          (fderiv ℝ U (x_fn s) ∘L (r₀ • ContinuousLinearMap.id ℝ _)) +
        (c₀ * Real.exp (-s)) •
          (fderiv ℝ V (x_fn s) ∘L (r₀ • ContinuousLinearMap.id ℝ _)) -
        (1 / 2 * (c₀ * r₀)) •
          (fderiv ℝ U (x_fn s) ∘L ContinuousLinearMap.id ℝ _ +
            (fderiv ℝ (fderiv ℝ U) (x_fn s) ∘L (r₀ • ContinuousLinearMap.id ℝ _)).flip y)) y :=
    ((hterm1.add hterm2).sub hterm3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hws_der]
  change _ = (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ rhs y)
  rw [hrhs_fd.fderiv]
  apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  have hsym : fderiv ℝ (fderiv ℝ U) (x_fn s) v y = fderiv ℝ (fderiv ℝ U) (x_fn s) y v :=
    ((hu3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt.isSymmSndFDerivAt
      (by simp)).eq v y
  have hgrad_fd_y : fderiv ℝ (∇ U) (x_fn s) y =
      (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ (fderiv ℝ U) (x_fn s) y) := by
    have hfd := ((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap.hasFDerivAt.comp
      (x_fn s) hU_fd_diff.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hfd y
  simp only [toDual_apply_apply, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  rw [hsym, hgrad_fd_y, toDual_symm_apply, ← inner_gradient_left, ← inner_gradient_left]
  dsimp only [c_fn, c₀, r₀, U, V]
  ring

/-- Center-uniform derivative bounds and joint continuity of `similarityTransform` on any compact
similarity interval `[s₁, s₂]` with `0 < s₁`, `-Real.log T < s₁`, and `s₁ ≤ s₂`. -/
theorem exists_subslab_bounds_similarityTransform {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    {s₁ s₂ : ℝ} (hs₁0 : 0 < s₁) (hs₁T : -Real.log T < s₁) (hs₁₂ : s₁ ≤ s₂) :
    ∃ B > 0, ∀ x₀ : EuclideanSpace ℝ (Fin N),
      let w := similarityTransform p a T x₀ u
      (∀ s ∈ Icc s₁ s₂, ∀ y : EuclideanSpace ℝ (Fin N),
        |w s y| ≤ B ∧
        ‖∇ (w s) y‖ ≤ B ∧
        ‖iteratedFDeriv ℝ 2 (w s) y‖ ≤ B ∧
        |Δ (w s) y| ≤ B ∧
        ‖iteratedFDeriv ℝ 3 (w s) y‖ ≤ B ∧
        |deriv (fun τ ↦ w τ y) s| ≤ B * (1 + ‖y‖) ∧
        ‖∇ (fun z ↦ deriv (fun τ ↦ w τ z) s) y‖ ≤ B * (1 + ‖y‖)) ∧
      ContinuousOn (Function.uncurry w) (Icc s₁ s₂ ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (w q.1) q.2) (Icc s₁ s₂ ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (w q.1) q.2) (Icc s₁ s₂ ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun τ ↦ w τ q.2) q.1)
        (Icc s₁ s₂ ×ˢ univ) := by
  obtain ⟨α, hα0, hα1, hF⟩ := exists_hasLocallyHolderDeriv_nonlinearity hp a
  let s_a : ℝ := (max 0 (-Real.log T) + s₁) / 2
  let s_b : ℝ := s₂ + 1
  have hsa0 : 0 < s_a := by dsimp only [s_a]; linarith [le_max_left (0 : ℝ) (-Real.log T)]
  have hsaT : -Real.log T < s_a := by
    dsimp only [s_a]; linarith [le_max_right (0 : ℝ) (-Real.log T)]
  have hsab : s_a ≤ s_b := by dsimp only [s_a, s_b]; linarith [max_lt hs₁0 hs₁T]
  let t_a : ℝ := T - Real.exp (-s_a)
  let t_b : ℝ := T - Real.exp (-s_b)
  have hta_pos : 0 < t_a := (sub_exp_neg_mem_Ioo hu.blowUpTime_pos hsaT).1
  have htab : t_a ≤ t_b := sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) T
  have htb_T : t_b < T := sub_lt_self T (Real.exp_pos _)
  obtain ⟨Bu, hBu_pos, hBu, hcu, hcgrad, hclap, hcdt, hcgrad_dt⟩ :=
    PDE.exists_global_deriv_bounds_of_isClassicalSemilinearHeatSol hα0 hα1 hF
      hu.isClassicalSemilinearHeatSol hta_pos htab htb_T
  have hc_cont : ContinuousOn (fun s : ℝ ↦ (scalingPhi p a s)⁻¹) (Icc s₁ s₂) := by
    refine ContinuousOn.inv₀ ?_ fun s hs ↦ (scalingPhi_pos p a (hs₁0.trans_le hs.1)).ne'
    rw [funext (scalingPhi_def p a)]
    exact (Real.continuous_exp.comp (continuous_id.div_const (p - 1))).continuousOn.mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hs₁0.trans_le hs.1).ne')
  obtain ⟨Mc_raw, hMc_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  let Mc : ℝ := max 1 Mc_raw
  have hMc_pos : 0 < Mc := by positivity
  have hMc : ∀ s ∈ Icc s₁ s₂, (scalingPhi p a s)⁻¹ ≤ Mc := fun s hs ↦ by
    have h := hMc_raw s hs
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scalingPhi_pos p a (hs₁0.trans_le hs.1)))] at h
    exact h.trans (le_max_right 1 Mc_raw)
  let Kcoef : ℝ := 1 / (p - 1) * (1 + |a| / s₁) + 2
  have hKcoef_pos : 0 < Kcoef := by
    have : 0 < p - 1 := sub_pos.mpr hp
    positivity
  let B : ℝ := Kcoef * Mc * Bu
  refine ⟨B, by positivity, fun x₀ ↦ ?_⟩
  intro w
  let t_fn : ℝ → ℝ := fun τ ↦ T - Real.exp (-τ)
  have ht_in_Ioo : ∀ s ∈ Icc s₁ s₂, t_fn s ∈ Ioo t_a t_b := fun s hs ↦
    ⟨sub_lt_sub_left
        (Real.exp_lt_exp.mpr (by dsimp only [s_a]; linarith [hs.1, max_lt hs₁0 hs₁T])) T,
      sub_lt_sub_left (Real.exp_lt_exp.mpr (by dsimp only [s_b]; linarith [hs.2])) T⟩
  have hmap : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (T - Real.exp (-q.1), x₀ + Real.exp (-q.1 / 2) • q.2))
      (Icc s₁ s₂ ×ˢ univ) (Icc t_a t_b ×ˢ univ) :=
    fun q hq ↦ ⟨⟨(ht_in_Ioo q.1 hq.1).1.le, (ht_in_Ioo q.1 hq.1).2.le⟩, mem_univ _⟩
  have htr_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (T - Real.exp (-q.1), x₀ + Real.exp (-q.1 / 2) • q.2)) :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_fst.neg)).prodMk
      (continuous_const.add
        ((Real.continuous_exp.comp (continuous_fst.neg.div_const 2)).smul continuous_snd))
  have hc_fst : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ (scalingPhi p a q.1)⁻¹)
      (Icc s₁ s₂ ×ˢ univ) :=
    hc_cont.comp continuous_fst.continuousOn (s := Icc s₁ s₂ ×ˢ univ) fun _ hq ↦ hq.1
  have hcw : ContinuousOn (Function.uncurry w) (Icc s₁ s₂ ×ˢ univ) :=
    (hc_fst.mul (hcu.comp htr_cont.continuousOn hmap)).congr
      fun q _ ↦ similarityTransform_def p a T x₀ u q.1 q.2
  have hcgw : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (w q.1) q.2)
      (Icc s₁ s₂ ×ˢ univ) :=
    ((hc_fst.mul (Real.continuous_exp.comp (continuous_fst.neg.div_const 2)).continuousOn).smul
      (hcgrad.comp htr_cont.continuousOn hmap)).congr fun q hq ↦
        gradient_similarityTransform x₀ hu (hs₁T.trans_le hq.1.1) q.2
  have hclw : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (w q.1) q.2)
      (Icc s₁ s₂ ×ˢ univ) :=
    ((hc_fst.mul (Real.continuous_exp.comp continuous_fst.neg).continuousOn).mul
      (hclap.comp htr_cont.continuousOn hmap)).congr fun q hq ↦
        laplacian_similarityTransform x₀ hu (hs₁T.trans_le hq.1.1) q.2
  refine ⟨fun s hs y ↦ ?_, hcw, hcgw, hclw, ?_⟩
  · have hs0 : 0 < s := hs₁0.trans_le hs.1
    have hsT : -Real.log T < s := hs₁T.trans_le hs.1
    have ht_mem : t_fn s ∈ Icc t_a t_b := ⟨(ht_in_Ioo s hs).1.le, (ht_in_Ioo s hs).2.le⟩
    have ht_Ioo : t_fn s ∈ Ioo 0 T := ⟨hta_pos.trans_le ht_mem.1, ht_mem.2.trans_lt htb_T⟩
    have hu3 := PDE.contDiff_three_of_isClassicalSemilinearHeatSol hα0 hα1 hF
      hu.isClassicalSemilinearHeatSol ht_Ioo
    set c₀ := (scalingPhi p a s)⁻¹
    set r₀ := Real.exp (-s / 2)
    set xy := x₀ + r₀ • y
    obtain ⟨hbu, hbgrad, hbd2, hblap, hbd3, hbdt, hbgrad_dt⟩ := hBu (t_fn s) ht_mem xy
    have hc0_pos : 0 < c₀ := inv_pos.mpr (scalingPhi_pos p a hs0)
    have hc0_le : c₀ ≤ Mc := hMc s hs
    have hr0_pos : 0 < r₀ := Real.exp_pos _
    have hr0_le1 : r₀ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hK_ge1 : 1 ≤ Kcoef := by
      have : 0 ≤ 1 / (p - 1) * (1 + |a| / s₁) := by have := sub_pos.mpr hp; positivity
      dsimp only [Kcoef]; linarith
    have hMcBu_le : Mc * Bu ≤ B := by
      dsimp only [B]; nlinarith [mul_pos hMc_pos hBu_pos]
    have hw_bd : |w s y| ≤ B := by
      dsimp only [w]
      rw [similarityTransform_def, abs_mul, abs_of_pos hc0_pos]
      exact (mul_le_mul hc0_le hbu (abs_nonneg _) hMc_pos.le).trans hMcBu_le
    have hgrad_bd : ‖∇ (w s) y‖ ≤ B := by
      rw [gradient_similarityTransform x₀ hu hsT y, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc0_pos hr0_pos)]
      have hc1 : c₀ * r₀ ≤ Mc := (mul_le_of_le_one_right hc0_pos.le hr0_le1).trans hc0_le
      exact (mul_le_mul hc1 hbgrad (norm_nonneg _) hMc_pos.le).trans hMcBu_le
    have hd2_bd : ‖iteratedFDeriv ℝ 2 (w s) y‖ ≤ B := by
      have heq := iteratedFDeriv_comp_affine
        (hu3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) c₀ r₀ x₀ y
      dsimp only [w]
      rw [funext (similarityTransform_def p a T x₀ u s), heq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc0_pos (pow_pos hr0_pos 2))]
      have hc2 : c₀ * r₀ ^ 2 ≤ Mc :=
        (mul_le_of_le_one_right hc0_pos.le (pow_le_one₀ hr0_pos.le hr0_le1)).trans hc0_le
      exact (mul_le_mul hc2 hbd2 (norm_nonneg _) hMc_pos.le).trans hMcBu_le
    have hlap_bd : |Δ (w s) y| ≤ B := by
      rw [laplacian_similarityTransform x₀ hu hsT y, abs_mul,
        abs_of_pos (mul_pos hc0_pos (Real.exp_pos _))]
      have hc2 : c₀ * Real.exp (-s) ≤ Mc :=
        (mul_le_of_le_one_right hc0_pos.le hexp_le1).trans hc0_le
      exact (mul_le_mul hc2 hblap (abs_nonneg _) hMc_pos.le).trans hMcBu_le
    have hd3_bd : ‖iteratedFDeriv ℝ 3 (w s) y‖ ≤ B := by
      have heq := iteratedFDeriv_comp_affine hu3 c₀ r₀ x₀ y
      dsimp only [w]
      rw [funext (similarityTransform_def p a T x₀ u s), heq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc0_pos (pow_pos hr0_pos 3))]
      have hc3 : c₀ * r₀ ^ 3 ≤ Mc :=
        (mul_le_of_le_one_right hc0_pos.le (pow_le_one₀ hr0_pos.le hr0_le1)).trans hc0_le
      exact (mul_le_mul hc3 hbd3 (norm_nonneg _) hMc_pos.le).trans hMcBu_le
    have hcoef_bd : |1 / (p - 1) * (1 - a / s)| ≤ 1 / (p - 1) * (1 + |a| / s₁) := by
      have hpm : 0 < p - 1 := sub_pos.mpr hp
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hpm)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ha_s : |a / s| ≤ |a| / s₁ := by
        rw [abs_div, abs_of_pos hs0]
        exact div_le_div_of_nonneg_left (abs_nonneg a) hs₁0 hs.1
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
    have hdt_der := hasDerivAt_sub_exp_neg T s
    have hx_der := hasDerivAt_affine_exp_half x₀ y s
    have hphi_inv := hasDerivAt_inv_scalingPhi hp a hs0
    have hws_bd : |deriv (fun τ ↦ w τ y) s| ≤ B * (1 + ‖y‖) := by
      have hu_y := hasDerivAt_comp_time_space (ht_in_Ioo s hs)
        (((hu3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero
          xy).hasFDerivAt)
        (fun r hr x ↦ (hu.isClassicalSemilinearHeatSol.differentiableAt
          ⟨hta_pos.trans hr.1, hr.2.trans htb_T⟩ x).hasDerivAt)
        (hcdt.continuousAt (Filter.mem_of_superset
          (prod_mem_nhds (Ioo_mem_nhds (ht_in_Ioo s hs).1 (ht_in_Ioo s hs).2) univ_mem)
          (prod_mono Ioo_subset_Icc_self (subset_univ _))))
        hdt_der hx_der
      have hws_eq := ((hphi_inv.mul hu_y).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
        similarityTransform_def p a T x₀ u τ y)).deriv
      dsimp only [w]
      rw [hws_eq, smul_eq_mul, map_smul, smul_eq_mul, ← inner_gradient_left]
      have ht1 : |(-(1 / (p - 1)) * (1 - a / s) * c₀) * u (t_fn s) xy| ≤
          (1 / (p - 1) * (1 + |a| / s₁)) * Mc * Bu := by
        rw [abs_mul, abs_mul, show |-(1 / (p - 1)) * (1 - a / s)| = |1 / (p - 1) * (1 - a / s)| by
          rw [neg_mul, abs_neg], abs_of_pos hc0_pos]
        have hpm_nn : 0 ≤ 1 / (p - 1) * (1 + |a| / s₁) := by have := sub_pos.mpr hp; positivity
        exact mul_le_mul (mul_le_mul hcoef_bd hc0_le hc0_pos.le hpm_nn)
          hbu (abs_nonneg _) (mul_nonneg hpm_nn hMc_pos.le)
      have ht2 : |c₀ * (Real.exp (-s) * deriv (fun τ ↦ u τ xy) (t_fn s))| ≤ Mc * Bu := by
        rw [abs_mul, abs_mul, abs_of_pos hc0_pos, abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (-s) * |deriv (fun τ ↦ u τ xy) (t_fn s)| ≤ Bu :=
          (mul_le_of_le_one_left (abs_nonneg _) hexp_le1).trans hbdt
        exact mul_le_mul hc0_le h1 (by positivity) hMc_pos.le
      have ht3 : |c₀ * (-(1 / 2 : ℝ) * r₀ * ⟪∇ (u (t_fn s)) xy, y⟫_ℝ)| ≤
          (1 / 2) * Mc * Bu * ‖y‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc0_pos, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hr0_pos]
        have hin : |⟪∇ (u (t_fn s)) xy, y⟫_ℝ| ≤ Bu * ‖y‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbgrad (norm_nonneg y))
        have hr_in : 1 / 2 * r₀ * |⟪∇ (u (t_fn s)) xy, y⟫_ℝ| ≤ 1 / 2 * (Bu * ‖y‖) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul hr0_le1 hin (abs_nonneg _) zero_le_one)
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith
        exact (mul_le_mul hc0_le hr_in (by positivity) hMc_pos.le).trans_eq (by ring)
      have htri : |(-(1 / (p - 1)) * (1 - a / s) * c₀) * u (t_fn s) xy +
          c₀ * (Real.exp (-s) * deriv (fun τ ↦ u τ xy) (t_fn s) +
            -(1 / 2 : ℝ) * r₀ * ⟪∇ (u (t_fn s)) xy, y⟫_ℝ)| ≤
          |(-(1 / (p - 1)) * (1 - a / s) * c₀) * u (t_fn s) xy| +
            |c₀ * (Real.exp (-s) * deriv (fun τ ↦ u τ xy) (t_fn s))| +
            |c₀ * (-(1 / 2 : ℝ) * r₀ * ⟪∇ (u (t_fn s)) xy, y⟫_ℝ)| := by
        rw [mul_add]
        have htri2 := abs_add_le
          (c₀ * (Real.exp (-s) * deriv (fun τ ↦ u τ xy) (t_fn s)))
          (c₀ * (-(1 / 2 : ℝ) * r₀ * ⟪∇ (u (t_fn s)) xy, y⟫_ℝ))
        exact (abs_add_le _ _).trans (by linarith)
      dsimp only [B, Kcoef]
      nlinarith [norm_nonneg y, mul_pos hMc_pos hBu_pos]
    have hgrad_ws_bd : ‖∇ (fun z ↦ deriv (fun τ ↦ w τ z) s) y‖ ≤ B * (1 + ‖y‖) := by
      have hgrad_cd2 : ContDiff ℝ 2 (∇ (u (t_fn s))) :=
        (toDual ℝ _).symm.contDiff.comp (hu3.fderiv_right (m := 2) (by norm_num))
      have hg_comp := hasDerivAt_comp_time_space (ht_in_Ioo s hs)
        ((hgrad_cd2.of_le one_le_two).differentiable one_ne_zero xy |>.hasFDerivAt)
        (fun r hr x ↦ PDE.hasDerivAt_gradient_of_isClassicalSemilinearHeatSol hα0 hα1 hF
          hu.isClassicalSemilinearHeatSol ⟨hta_pos.trans hr.1, hr.2.trans htb_T⟩ x)
        (hcgrad_dt.continuousAt (Filter.mem_of_superset
          (prod_mem_nhds (Ioo_mem_nhds (ht_in_Ioo s hs).1 (ht_in_Ioo s hs).2) univ_mem)
          (prod_mono Ioo_subset_Icc_self (subset_univ _))))
        hdt_der hx_der
      let c_fn : ℝ → ℝ := fun τ ↦ (scalingPhi p a τ)⁻¹ * Real.exp (-τ / 2)
      have hc_der : HasDerivAt c_fn ((-(1 / (p - 1)) * (1 - a / s) - 1 / 2) * (c₀ * r₀)) s := by
        refine (hphi_inv.mul (hasDerivAt_exp_neg_div_two s)).congr_deriv ?_
        dsimp only [c₀, r₀]; ring
      have hsmul := (hc_der.smul hg_comp).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hsT] with τ hτ
        exact gradient_similarityTransform x₀ hu hτ y)
      have heq := hsmul.unique (hasDerivAt_gradient_similarityTransform hp x₀ hu hs0 hsT y)
      rw [← heq]
      have hcr_le : c₀ * r₀ ≤ Mc := (mul_le_of_le_one_right hc0_pos.le hr0_le1).trans hc0_le
      have hcr_nn : 0 ≤ c₀ * r₀ := mul_nonneg hc0_pos.le hr0_pos.le
      have hn1 : ‖((-(1 / (p - 1)) * (1 - a / s) - 1 / 2) * (c₀ * r₀)) • ∇ (u (t_fn s)) xy‖ ≤
          (1 / (p - 1) * (1 + |a| / s₁) + 1 / 2) * Mc * Bu := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hcr_nn]
        have habs : |-(1 / (p - 1)) * (1 - a / s) - 1 / 2| ≤
            1 / (p - 1) * (1 + |a| / s₁) + 1 / 2 := by
          have htri_c := abs_add_le (1 / (p - 1) * (1 - a / s)) (1 / 2 : ℝ)
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri_c
          rw [show -(1 / (p - 1)) * (1 - a / s) - 1 / 2 =
            -(1 / (p - 1) * (1 - a / s) + 1 / 2) by ring, abs_neg]
          linarith [hcoef_bd]
        exact (mul_le_mul (mul_le_mul habs hcr_le hcr_nn (by have := sub_pos.mpr hp; positivity))
          hbgrad (norm_nonneg _) (by have := sub_pos.mpr hp; positivity)).trans_eq (by ring)
      have hfd_grad_norm : ‖fderiv ℝ (∇ (u (t_fn s))) xy‖ ≤ Bu := by
        have hU_fd_diff : DifferentiableAt ℝ (fderiv ℝ (u (t_fn s))) xy :=
          ((hu3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right (m := 1)
            (by norm_num)).differentiable one_ne_zero xy
        have hgrad_fd : fderiv ℝ (∇ (u (t_fn s))) xy =
            (toDual ℝ _).symm.toContinuousLinearMap ∘L fderiv ℝ (fderiv ℝ (u (t_fn s))) xy :=
          ((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap.hasFDerivAt.comp
            xy hU_fd_diff.hasFDerivAt).fderiv
        rw [hgrad_fd]
        have hiso : ‖(toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap ∘L
            fderiv ℝ (fderiv ℝ (u (t_fn s))) xy‖ ≤ ‖fderiv ℝ (fderiv ℝ (u (t_fn s))) xy‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _
            (norm_nonneg (fderiv ℝ (fderiv ℝ (u (t_fn s))) xy)) fun v ↦ ?_
          change ‖(toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
            (fderiv ℝ (fderiv ℝ (u (t_fn s))) xy v)‖ ≤ _
          rw [LinearIsometryEquiv.norm_map]
          exact ContinuousLinearMap.le_opNorm _ _
        have hd2_eq : ‖fderiv ℝ (fderiv ℝ (u (t_fn s))) xy‖ =
            ‖iteratedFDeriv ℝ 2 (u (t_fn s)) xy‖ := by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hiso.trans (hd2_eq.trans_le hbd2)
      have hn2 : ‖(c₀ * r₀) • (Real.exp (-s) • ∇ (fun z ↦ deriv (fun τ ↦ u τ z) (t_fn s)) xy +
          fderiv ℝ (∇ (u (t_fn s))) xy ((-(1 / 2 : ℝ) * r₀) • y))‖ ≤
          Mc * Bu + (1 / 2) * Mc * Bu * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcr_nn]
        have ha1 : ‖Real.exp (-s) • ∇ (fun z ↦ deriv (fun τ ↦ u τ z) (t_fn s)) xy‖ ≤ Bu := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_left (norm_nonneg _) hexp_le1).trans hbgrad_dt
        have ha2 : ‖fderiv ℝ (∇ (u (t_fn s))) xy ((-(1 / 2 : ℝ) * r₀) • y)‖ ≤
            1 / 2 * Bu * ‖y‖ := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hr0_pos]
          have h1 : 1 / 2 * r₀ * ‖y‖ ≤ 1 / 2 * ‖y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (by norm_num) hr0_le1) (norm_nonneg y)
          exact (mul_le_mul hfd_grad_norm h1 (by positivity) hBu_pos.le).trans_eq (by ring)
        have hsum_in := (norm_add_le _ _).trans (add_le_add ha1 ha2)
        exact (mul_le_mul hcr_le hsum_in (norm_nonneg _) hMc_pos.le).trans_eq (by ring)
      have hMBU_nn : 0 ≤ Mc * Bu := mul_nonneg hMc_pos.le hBu_pos.le
      have hKc_nn : 0 ≤ 1 / (p - 1) * (1 + |a| / s₁) := by
        have := sub_pos.mpr hp; positivity
      have hpart1 : (1 / (p - 1) * (1 + |a| / s₁) + 1 / 2) * Mc * Bu + Mc * Bu ≤ B := by
        dsimp only [B, Kcoef]
        have hle := mul_le_mul_of_nonneg_right
          (show 1 / (p - 1) * (1 + |a| / s₁) + 3 / 2 ≤
            1 / (p - 1) * (1 + |a| / s₁) + 2 by norm_num) hMBU_nn
        linarith only [hle]
      have hpart2 : (1 / 2) * Mc * Bu * ‖y‖ ≤ B * ‖y‖ := by
        dsimp only [B, Kcoef]
        have hle : (1 / 2 : ℝ) * (Mc * Bu) ≤
            (1 / (p - 1) * (1 + |a| / s₁) + 2) * (Mc * Bu) :=
          mul_le_mul_of_nonneg_right (by linarith only [hKc_nn]) hMBU_nn
        have hle_y := mul_le_mul_of_nonneg_right hle (norm_nonneg y)
        linarith only [hle_y]
      exact (norm_add_le _ _).trans (by
        have hsum := add_le_add hn1 hn2
        have hp_sum := add_le_add hpart1 hpart2
        linarith only [hsum, hp_sum])
    exact ⟨hw_bd, hgrad_bd, hd2_bd, hlap_bd, hd3_bd, hws_bd, hgrad_ws_bd⟩
  · have hcphi : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ scalingPhi p a q.1)
        (Icc s₁ s₂ ×ˢ univ) := by
      have hphi_s : ContinuousOn (scalingPhi p a) (Icc s₁ s₂) := by
        rw [funext (scalingPhi_def p a)]
        exact (Real.continuous_exp.comp (continuous_id.div_const (p - 1))).continuousOn.mul
          (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hs₁0.trans_le hs.1).ne')
      exact hphi_s.comp continuous_fst.continuousOn (s := Icc s₁ s₂ ×ˢ univ) fun _ hq ↦ hq.1
    have hclin : ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ 1 / (p - 1) * (1 - a / q.1) * w q.1 q.2)
        (Icc s₁ s₂ ×ˢ univ) :=
      (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_const.div continuous_fst.continuousOn
          fun q (hq : q ∈ Icc s₁ s₂ ×ˢ univ) ↦ (hs₁0.trans_le hq.1.1).ne'))).mul hcw
    have hcnl : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        Real.exp (-p * q.1 / (p - 1)) * q.1 ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a q.1 * w q.1 q.2)) (Icc s₁ s₂ ×ˢ univ) :=
      (((Real.continuous_exp.comp
          ((continuous_const.mul continuous_fst).div_const (p - 1))).continuousOn.mul
        (continuous_fst.continuousOn.rpow_const
          fun q (hq : q ∈ Icc s₁ s₂ ×ˢ univ) ↦ Or.inl (hs₁0.trans_le hq.1.1).ne')).mul
        ((continuous_nonlinearity hp a).comp_continuousOn (hcphi.mul hcw)))
    refine (((hclw.sub (continuousOn_const.mul (continuous_snd.continuousOn.inner hcgw))).sub
      hclin).add hcnl).congr fun q hq ↦
        deriv_similarityTransform_eq hp x₀ hu (hs₁0.trans_le hq.1.1) (hs₁T.trans_le hq.1.1) q.2

end Papers.arxiv_2102_00768

end
