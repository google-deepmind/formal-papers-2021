module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrixUniversality.UnitaryInvariance
public import Papers.arxiv_2109_10880.TProdCore

import PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity
import PaperLib.Probability.RandomMatrixUniversality.HermiteContour
import PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# GUE Spectral Tail Bounds and Random GUE T-Product Tensor Ensembles

Non-asymptotic right-tail bounds for the largest eigenvalue and Euclidean operator norm of the
`m × m` complex Gaussian Unitary Ensemble (`gaussianEnsemble 2 m` under `gaussianMatrixMeasure m`)
for all `m ≥ 1` and `ε > 0` under standard Lean axioms, together with `IsGUETensorEnsemble`, its
marginal `GUE(m)` slice law, negation symmetry, product-space inhabitation, and union-bound tails.

## Source correspondence

Read against `TProd_Major_Ind_v3.tex` (`arXiv:2109.10880v2`):
* `\label{def:Random structure of discussed random symmetric T-product tensor}`:
  `IsGUETensorEnsemble`, `gueTensorOfCoords`, `exists_iIndepFun_gueTensorEnsemble`.
* Aubrun (2005, Proposition 1, Equations (2) and (8)) invoked in
  `\label{lma:exp of largest T eigen tensor exponential}` and
  `\label{lma:exp of largest T sv tensor exponential}`: `gue_largest_eigenvalue_tail`,
  `gue_largest_singularValue_tail`, `IsGUETensorEnsemble.largest_eigenvalue_tail`,
  `IsGUETensorEnsemble.largest_singularValue_tail`.

## Formalization Notes

* `\label{def:Random structure of discussed random symmetric T-product tensor}` writes
  `\mathcal{X} \in \mathbb{R}^{m \times m \times p}` while requiring every DFT block (including
  the `0`-th block `\sum_d \mathcal{X}_d`) to have strictly upper-triangular imaginary parts of
  variance `1 / (2 m)`; `IsGUETensorEnsemble` is therefore formulated on complex Hermitian tensors
  `Tensor3D (Fin m) (Fin m) p ℂ` (`IsHermitian (X ω)`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2109_10880

/-! ### 1. Universal Constants and Saddle-Point Hermite Kernel Bounds -/

/-- Universal prefactor constant `exp (4 / 3)` in the non-asymptotic GUE right-tail bound. -/
def gueTailC1 : ℝ := Real.exp (4 / 3)

theorem gueTailC1_def : gueTailC1 = Real.exp (4 / 3) := by rfl

/-- Universal exponent constant `4 / 3` in the non-asymptotic GUE right-tail bound. -/
def gueTailC2 : ℝ := 4 / 3

theorem gueTailC2_def : gueTailC2 = 4 / 3 := by rfl

/-- `gueTailC1` is at least `1`. -/
theorem one_le_gueTailC1 : 1 ≤ gueTailC1 := Real.one_le_exp (by positivity)

/-- `gueTailC1` is strictly positive. -/
theorem gueTailC1_pos : 0 < gueTailC1 := Real.exp_pos _

/-- `gueTailC2` is strictly positive. -/
theorem gueTailC2_pos : 0 < gueTailC2 := by rw [gueTailC2_def]; positivity

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma sinh_four_sub_ge {w : ℝ} (hw : 0 ≤ w) :
    (16 / 3 : ℝ) * Real.sinh w ^ 3 ≤ (Real.sinh (4 * w) - 4 * w) / 2 := by
  let f : ℝ → ℝ := fun x ↦ (Real.sinh (4 * x) - 4 * x) / 2 - (16 / 3) * Real.sinh x ^ 3
  let f' : ℝ → ℝ := fun x ↦ (4 * Real.cosh (4 * x) - 4) / 2 - 16 * Real.sinh x ^ 2 * Real.cosh x
  have hdf : ∀ x, HasDerivAt f (f' x) x := fun x ↦
    (((((Real.hasDerivAt_sinh (4 * x)).comp x ((hasDerivAt_id x).const_mul 4)).sub
      ((hasDerivAt_id x).const_mul 4)).div_const 2).sub
      (((Real.hasDerivAt_sinh x).pow 3).const_mul (16 / 3))).congr_deriv (by dsimp [f']; ring)
  have hf'_nn : ∀ x, 0 ≤ f' x := fun x ↦ by
    dsimp only [f']; rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
    set e := Real.exp x; set ei := Real.exp (-x)
    have he4 : Real.exp (4 * x) = e ^ 4 := by
      rw [show (4 : ℝ) * x = ((4 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul]
    have hei4 : Real.exp (-(4 * x)) = ei ^ 4 := by
      rw [show -(4 * x) = ((4 : ℕ) : ℝ) * (-x) by ring, Real.exp_nat_mul]
    have hm : e * ei = 1 := by dsimp [e, ei]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hfac : (4 * ((e ^ 4 + ei ^ 4) / 2) - 4) / 2 -
        16 * ((e - ei) / 2) ^ 2 * ((e + ei) / 2) = (e - ei) ^ 2 * (e + ei) * (e + ei - 2) := by
      linear_combination 2 * (e * ei + 1) * hm
    rw [he4, hei4, hfac, show e + ei - 2 = (e - 1) ^ 2 * ei by linear_combination -(e - 2) * hm]
    have := Real.exp_pos x; have := Real.exp_pos (-x); positivity
  have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hdf x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hdf x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ by rw [(hdf x).deriv]; exact hf'_nn x) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0; dsimp only [f] at h0; linarith

private lemma hermiteFunction_contour_upper {m n : ℕ} (hn : n ≤ m) {σ : ℝ}
    (hσ : 0 < σ) (hσm : (m : ℝ) < σ ^ 2) (z : ℝ) :
    |TauCeti.hermiteFunction n z| ≤
      Real.exp (z ^ 2 / 2 + σ ^ 2 / 2 - (z * Real.sqrt 2) * σ) *
        (σ ^ n / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        Real.sqrt (σ ^ 2 / (σ ^ 2 - (m : ℝ))) := by
  set z₂ := z * Real.sqrt 2; set a := (σ ^ 2 - (m : ℝ)) / (2 * σ ^ 2)
  have hd : 0 < σ ^ 2 - (m : ℝ) := sub_pos.mpr hσm
  have ha : 0 < a := div_pos hd (by positivity)
  have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hn
  have hpt : ∀ t, ‖hermiteContourIntegrand n σ z₂ t‖ ≤
      (Real.exp (σ ^ 2 / 2 - z₂ * σ) * σ ^ n) * Real.exp (-a * t ^ 2) := fun t ↦ by
    rw [norm_hermiteContourIntegrand,
      show -(t ^ 2 / 2) + σ ^ 2 / 2 - z₂ * σ = (σ ^ 2 / 2 - z₂ * σ) + -(t ^ 2 / 2) by ring,
      Real.exp_add, mul_left_comm]
    have ha_le : a ≤ (σ ^ 2 - (n : ℝ)) / (2 * σ ^ 2) := by dsimp only [a]; gcongr
    have hexp_le : Real.exp (-((σ ^ 2 - (n : ℝ)) / (2 * σ ^ 2)) * t ^ 2) ≤
        Real.exp (-a * t ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    exact ((mul_le_mul_of_nonneg_left (norm_sub_I_mul_pow_mul_exp_le (n := n) hσ t)
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hσ.le n)) (Real.exp_pos _).le)).trans_eq
      (by ring)
  have hc : Continuous (hermiteContourIntegrand n σ z₂) := by
    rw [funext (hermiteContourIntegrand_def n σ z₂)]; fun_prop
  have hi : Integrable (fun t ↦ (Real.exp (σ ^ 2 / 2 - z₂ * σ) * σ ^ n) *
      Real.exp (-a * t ^ 2)) := (integrable_exp_neg_mul_sq ha).const_mul _
  have hr : |(∫ t : ℝ, hermiteContourIntegrand n σ z₂ t).re| ≤
      (Real.exp (σ ^ 2 / 2 - z₂ * σ) * σ ^ n) * Real.sqrt (Real.pi / a) :=
    (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
      ((integral_mono (hi.mono' hc.norm.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)) hi hpt).trans_eq
        (by rw [integral_const_mul, integral_gaussian a])))
  have hg : Real.sqrt (Real.pi / a) / Real.sqrt (2 * Real.pi) =
      Real.sqrt (σ ^ 2 / (σ ^ 2 - (m : ℝ))) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ Real.pi / a)]; congr 1; dsimp only [a]
    field_simp [Real.pi_pos.ne', hσ.ne', hd.ne']
  rw [hermiteFunction_eq_contourIntegral n σ z, abs_mul,
    abs_of_pos (by have := TauCeti.sqrt_factorial_mul_sqrt_pi_pos n; positivity)]
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_
  rw [show Real.exp (z ^ 2 / 2) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        ((Real.exp (σ ^ 2 / 2 - z₂ * σ) * σ ^ n) * Real.sqrt (Real.pi / a)) =
      (Real.exp (z ^ 2 / 2) * Real.exp (σ ^ 2 / 2 - z₂ * σ)) *
        (σ ^ n / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        (Real.sqrt (Real.pi / a) / Real.sqrt (2 * Real.pi)) by ring, ← Real.exp_add, hg]
  congr 3; dsimp only [z₂]; ring

private lemma mul_abs_hermiteFunction_saddle_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    let z := Real.sqrt ((m : ℝ) / 2) * (2 + δ)
    |TauCeti.hermiteFunction m z| * |TauCeti.hermiteFunction (m - 1) z| ≤
      (1 / (2 * Real.pi * Real.sqrt (2 * (m : ℝ)) * Real.sqrt δ)) *
        Real.exp (-(4 / 3) * (m : ℝ) * δ ^ ((3 : ℝ) / 2)) := by
  intro z
  set s := Real.sqrt δ / 2; set r := Real.sqrt (1 + s ^ 2); set t := s + r; set v := r - s
  set w := Real.log t; set θ : ℝ := 2 * w
  have hr_ge : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith [sq_nonneg s])
  have htv : t * v = 1 := by
    have hr2 : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity); dsimp [t, v]; linarith
  have hs_pos : 0 < s := by have := Real.sqrt_pos.mpr hδ; positivity
  have hexp_w : Real.exp w = t := Real.exp_log (by linarith)
  have hexp_nw : Real.exp (-w) = v := by
    rw [Real.exp_neg, hexp_w]; exact inv_eq_of_mul_eq_one_right htv
  have he1 : Real.exp θ = t ^ 2 := by dsimp [θ]; rw [two_mul, Real.exp_add, hexp_w, sq]
  have he2 : Real.exp (-θ) = v ^ 2 := by
    dsimp [θ]; rw [show -(2 * w) = -w + -w by ring, Real.exp_add, hexp_nw, sq]
  have hdtv : t - v = Real.sqrt δ := by dsimp [t, v, s]; ring
  have hsum : Real.exp θ + Real.exp (-θ) = 2 + δ := by
    rw [he1, he2, show t ^ 2 + v ^ 2 = (t - v) ^ 2 + 2 * (t * v) by ring, hdtv, htv,
      Real.sq_sqrt hδ.le]; ring
  have hdiff : 2 * Real.sqrt δ ≤ Real.exp θ - Real.exp (-θ) := by
    rw [he1, he2, show t ^ 2 - v ^ 2 = (t - v) * (t + v) by ring, hdtv]; nlinarith
  have hsinh : (4 / 3 : ℝ) * δ ^ ((3 : ℝ) / 2) ≤ Real.sinh (2 * θ) - 2 * θ := by
    have h4 := sinh_four_sub_ge (Real.log_pos (by linarith) : 0 < w).le
    rw [show Real.sinh w = Real.sqrt δ / 2 by
        rw [Real.sinh_eq, hexp_w, hexp_nw]; dsimp [t, v, s]; ring,
      show 4 * w = 2 * θ by ring, show (16 / 3 : ℝ) * (Real.sqrt δ / 2) ^ 3 =
        (2 / 3 : ℝ) * δ ^ ((3 : ℝ) / 2) by
        rw [rpow_three_halves_eq_mul_sqrt hδ.le]
        linear_combination (2 / 3 : ℝ) * Real.sqrt δ * Real.sq_sqrt hδ.le] at h4; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set σ : ℝ := Real.sqrt (m : ℝ) * Real.exp θ; have hσ_pos : 0 < σ := by positivity
  have hσ_sq : σ ^ 2 = (m : ℝ) * Real.exp (2 * θ) := by
    dsimp [σ]; rw [mul_pow, Real.sq_sqrt hm_pos.le, sq, ← Real.exp_add, ← two_mul]
  have hσm : (m : ℝ) < σ ^ 2 := by
    have hw_pos : 0 < w := Real.log_pos (by linarith)
    rw [hσ_sq]; nlinarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 2 * θ by positivity)]
  have hb1 := hermiteFunction_contour_upper le_rfl hσ_pos hσm z
  have hb2 := hermiteFunction_contour_upper (Nat.sub_le m 1) hσ_pos hσm z
  have hpred : σ ^ (m - 1) / Real.sqrt (((m - 1).factorial : ℝ) * Real.sqrt Real.pi) =
      Real.exp (-θ) * (σ ^ m / Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)) := by
    have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
    have hm_pow : σ ^ m = σ * σ ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    rw [hfac, mul_assoc, Real.sqrt_mul hm_pos.le, hm_pow, Real.exp_neg]; dsimp [σ]
    field_simp [hsm_pos.ne', (Real.exp_pos θ).ne',
      (TauCeti.sqrt_factorial_mul_sqrt_pi_pos (m - 1)).ne']
  have hinv : Real.exp θ * Real.exp (-θ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hgauss : Real.exp (-θ) * (Real.sqrt (σ ^ 2 / (σ ^ 2 - (m : ℝ))) *
      Real.sqrt (σ ^ 2 / (σ ^ 2 - (m : ℝ)))) ≤ 1 / (2 * Real.sqrt δ) := by
    have hd : 0 < σ ^ 2 / (σ ^ 2 - (m : ℝ)) := div_pos (sq_pos_of_pos hσ_pos) (by linarith)
    have h2 : Real.exp (2 * θ) = Real.exp θ * Real.exp θ := by rw [← Real.exp_add, ← two_mul]
    have hsub : (m : ℝ) * Real.exp (2 * θ) - (m : ℝ) =
        (m : ℝ) * Real.exp θ * (Real.exp θ - Real.exp (-θ)) := by
      rw [h2]; linear_combination (m : ℝ) * hinv
    have hnum : Real.exp (-θ) * ((m : ℝ) * Real.exp (2 * θ)) = (m : ℝ) * Real.exp θ := by
      rw [h2]; linear_combination (m : ℝ) * Real.exp θ * hinv
    rw [Real.mul_self_sqrt hd.le, hσ_sq, ← mul_div_assoc, hnum, hsub]
    have hdiv : (m : ℝ) * Real.exp θ / ((m : ℝ) * Real.exp θ * (Real.exp θ - Real.exp (-θ))) =
        1 / (Real.exp θ - Real.exp (-θ)) :=
      div_mul_cancel_left₀ (by positivity : (m : ℝ) * Real.exp θ ≠ 0) _ |>.trans
        (one_div _).symm
    rw [hdiv]; exact one_div_le_one_div_of_le (by positivity) hdiff
  have hstirling : Real.sqrt (2 * (m : ℝ)) * Real.pi * ((m : ℝ) ^ m * Real.exp (-(m : ℝ))) ≤
      (m.factorial : ℝ) * Real.sqrt Real.pi := by
    have hsq : Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt Real.pi =
        Real.sqrt (2 * (m : ℝ)) * Real.pi := by
      rw [show 2 * Real.pi * (m : ℝ) = 2 * (m : ℝ) * Real.pi by ring,
        Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    have hex : ((m : ℝ) / Real.exp 1) ^ m = (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
    calc Real.sqrt (2 * (m : ℝ)) * Real.pi * ((m : ℝ) ^ m * Real.exp (-(m : ℝ)))
        = Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m * Real.sqrt Real.pi := by
          rw [hex, ← hsq]; ring
      _ ≤ (m.factorial : ℝ) * Real.sqrt Real.pi :=
          mul_le_mul_of_nonneg_right (Stirling.le_factorial_stirling m) (Real.sqrt_nonneg _)
  have hfac_bound : (σ ^ m / Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)) ^ 2 ≤
      (1 / (Real.pi * Real.sqrt (2 * (m : ℝ)))) * Real.exp (2 * (m : ℝ) * θ + (m : ℝ)) := by
    rw [div_pow, Real.sq_sqrt (by positivity),
      show (σ ^ m) ^ 2 = (m : ℝ) ^ m * Real.exp (2 * (m : ℝ) * θ) by
        rw [← pow_mul, mul_comm m 2, pow_mul, hσ_sq, mul_pow, ← Real.exp_nat_mul]; congr 2; ring,
      div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ) * Real.sqrt Real.pi)]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hstirling (by positivity))
    rw [Real.exp_add, Real.exp_neg]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (m : ℝ))).ne',
      (Real.exp_pos (m : ℝ)).ne']
  have hphase : 2 * (z ^ 2 / 2 + σ ^ 2 / 2 - (z * Real.sqrt 2) * σ) +
      (2 * (m : ℝ) * θ + (m : ℝ)) = -(m : ℝ) * (Real.sinh (2 * θ) - 2 * θ) := by
    have hz2 : z * Real.sqrt 2 = Real.sqrt (m : ℝ) * (2 + δ) := by
      dsimp [z]; rw [Real.sqrt_div hm_pos.le, mul_right_comm,
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne']
    rw [show z ^ 2 = ((m : ℝ) / 2) * (2 + δ) ^ 2 by
        dsimp [z]; rw [mul_pow, Real.sq_sqrt (by positivity)],
      hσ_sq, show (z * Real.sqrt 2) * σ = (m : ℝ) * (2 + δ) * Real.exp θ by
        rw [hz2]; dsimp [σ]
        rw [show Real.sqrt (m : ℝ) * (2 + δ) * (Real.sqrt (m : ℝ) * Real.exp θ) =
            (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (2 + δ) * Real.exp θ by ring,
          Real.mul_self_sqrt hm_pos.le],
      ← hsum, Real.sinh_eq,
      show Real.exp (2 * θ) = Real.exp θ ^ 2 by rw [two_mul, Real.exp_add, sq],
      show Real.exp (-(2 * θ)) = Real.exp (-θ) ^ 2 by
        rw [show -(2 * θ) = -θ + -θ by ring, Real.exp_add, sq]]
    linear_combination -(m : ℝ) * hinv
  rw [hpred] at hb2
  set E := Real.exp (z ^ 2 / 2 + σ ^ 2 / 2 - (z * Real.sqrt 2) * σ)
  set F := σ ^ m / Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)
  set G := Real.sqrt (σ ^ 2 / (σ ^ 2 - (m : ℝ)))
  have hE : (E * E) * Real.exp (2 * (m : ℝ) * θ + (m : ℝ)) =
      Real.exp (-(m : ℝ) * (Real.sinh (2 * θ) - 2 * θ)) := by
    dsimp [E]; rw [← Real.exp_add, ← Real.exp_add, ← hphase]; congr 1; ring
  calc |TauCeti.hermiteFunction m z| * |TauCeti.hermiteFunction (m - 1) z|
      ≤ (E * E) * F ^ 2 * (Real.exp (-θ) * (G * G)) :=
        (mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ (E * E) * ((1 / (Real.pi * Real.sqrt (2 * (m : ℝ)))) *
          Real.exp (2 * (m : ℝ) * θ + (m : ℝ))) * (1 / (2 * Real.sqrt δ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac_bound (by positivity)) hgauss
          (by positivity) (by positivity)
    _ = (1 / (2 * Real.pi * Real.sqrt (2 * (m : ℝ)) * Real.sqrt δ)) *
          Real.exp (-(m : ℝ) * (Real.sinh (2 * θ) - 2 * θ)) := by rw [← hE]; ring
    _ ≤ (1 / (2 * Real.pi * Real.sqrt (2 * (m : ℝ)) * Real.sqrt δ)) *
          Real.exp (-(4 / 3) * (m : ℝ) * δ ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma hermiteKernel_diag_saddle_le {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) :
    hermiteKernel m (Real.sqrt ((m : ℝ) / 2) * (2 + η))
        (Real.sqrt ((m : ℝ) / 2) * (2 + η)) ≤
      (3 * Real.sqrt ((m : ℝ) / 2) / (8 * Real.pi * (m : ℝ) * η)) *
        Real.exp (-(4 / 3) * (m : ℝ) * η ^ ((3 : ℝ) / 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set c : ℝ := Real.sqrt ((m : ℝ) / 2); have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set y : ℝ := c * (2 + η)
  let g : ℝ → ℝ := fun t ↦
    TauCeti.hermiteFunction m (y + t) * TauCeti.hermiteFunction (m - 1) (y + t) +
      TauCeti.hermiteFunction (m - 1) (y + t) * TauCeti.hermiteFunction m (y + t)
  rw [hermiteKernel_eq_integral_Ioi hm y y]
  have hchg := integral_comp_mul_left_Ioi' g 0 hc_pos
  rw [mul_zero, smul_eq_mul] at hchg; change c * ∫ t in Ioi 0, g t ≤ _; rw [← hchg]
  set A : ℝ := (4 / 3) * (m : ℝ); set B : ℝ := A * Real.sqrt η; have hB_pos : 0 < B := by positivity
  set K₀ : ℝ := 2 / (2 * Real.pi * Real.sqrt (2 * (m : ℝ)) * Real.sqrt η) *
    Real.exp (-A * η ^ ((3 : ℝ) / 2))
  have hpt : ∀ w ∈ Ioi (0 : ℝ), g (c * w) ≤ K₀ * Real.exp (-B * w) := fun w hw ↦ by
    have hw_pos : 0 < w := mem_Ioi.mp hw
    have h1 := mul_abs_hermiteFunction_saddle_le hm (add_pos hη hw_pos)
    have hsqrt_le : Real.sqrt η ≤ Real.sqrt (η + w) := Real.sqrt_le_sqrt (by linarith)
    have hrpow_ge : η ^ ((3 : ℝ) / 2) + Real.sqrt η * w ≤ (η + w) ^ ((3 : ℝ) / 2) := by
      rw [rpow_three_halves_eq_mul_sqrt hη.le, rpow_three_halves_eq_mul_sqrt (by linarith)]
      nlinarith [hsqrt_le]
    have hexp_le : Real.exp (-(4 / 3) * (m : ℝ) * (η + w) ^ ((3 : ℝ) / 2)) ≤
        Real.exp (-A * η ^ ((3 : ℝ) / 2)) * Real.exp (-B * w) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [A, B]; nlinarith [hrpow_ge])
    dsimp only [g]
    rw [show y + c * w = c * (2 + (η + w)) by dsimp [y]; ring,
      show ∀ a b : ℝ, a * b + b * a = 2 * (a * b) by intros; ring]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _) |>.trans h1)
      two_pos.le).trans ((by gcongr : _ ≤ 2 * ((1 / (2 * Real.pi * Real.sqrt (2 * (m : ℝ)) *
        Real.sqrt η)) * (Real.exp (-A * η ^ ((3 : ℝ) / 2)) * Real.exp (-B * w)))).trans_eq
      (by dsimp [K₀]; ring))
  have hint_le : ∫ w in Ioi (0 : ℝ), g (c * w) ≤ K₀ / B := by
    have hlin : Continuous (fun w : ℝ ↦ y + c * w) := by fun_prop
    have hint_dom : Integrable (fun w : ℝ ↦ TauCeti.hermiteFunction m (y + c * w) *
        TauCeti.hermiteFunction (m - 1) (y + c * w)) :=
      Integrable.mono' (((TauCeti.memLp_two_hermiteFunction m).integrable_sq.comp_mul_left'
          hc_pos.ne' |>.comp_add_left (y / c)).add ((TauCeti.memLp_two_hermiteFunction
          (m - 1)).integrable_sq.comp_mul_left' hc_pos.ne' |>.comp_add_left (y / c)))
        (((TauCeti.continuous_hermiteFunction m).comp hlin).mul
          ((TauCeti.continuous_hermiteFunction (m - 1)).comp hlin)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          have harg : c * (y / c + w) = y + c * w := by field_simp [hc_pos.ne']
          simp only [Pi.add_apply, Real.norm_eq_abs, harg, abs_mul]
          nlinarith [sq_nonneg (|TauCeti.hermiteFunction m (y + c * w)| -
            |TauCeti.hermiteFunction (m - 1) (y + c * w)|),
            sq_abs (TauCeti.hermiteFunction m (y + c * w)),
            sq_abs (TauCeti.hermiteFunction (m - 1) (y + c * w))])
    refine (setIntegral_mono_on (hint_dom.add (hint_dom.congr (ae_of_all _ fun w ↦
        mul_comm _ _))).integrableOn ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hB_pos)
        0).const_mul K₀) measurableSet_Ioi hpt).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hB_pos) 0]; simp; ring
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint_le hc_pos.le) hc_pos.le).trans_eq ?_
  have hsm_eq : Real.sqrt (2 * (m : ℝ)) = 2 * c := by
    dsimp [c]; rw [show (2 : ℝ) * (m : ℝ) = 4 * ((m : ℝ) / 2) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
  dsimp only [K₀, B, A]
  rw [hsm_eq, show c * (c * (2 / (2 * Real.pi * (2 * c) * Real.sqrt η) *
        Real.exp (-((4 / 3) * (m : ℝ)) * η ^ ((3 : ℝ) / 2)) /
        ((4 / 3) * (m : ℝ) * Real.sqrt η))) =
      (c * c * 2 / (2 * Real.pi * (2 * c) * (Real.sqrt η * Real.sqrt η) * ((4 / 3) * (m : ℝ)))) *
        Real.exp (-(4 / 3) * (m : ℝ) * η ^ ((3 : ℝ) / 2)) by ring, Real.mul_self_sqrt hη.le]
  congr 1; field_simp [Real.pi_pos.ne', hm_pos.ne', hc_pos.ne', hη.ne']; ring

private lemma setIntegral_hermiteKernel_Ici_le {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in Set.Ici (Real.sqrt ((m : ℝ) / 2) * (2 + ε)), hermiteKernel m y y ≤
      (3 / (32 * Real.pi * (m : ℝ) * ε ^ ((3 : ℝ) / 2))) *
        Real.exp (-(4 / 3) * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set c : ℝ := Real.sqrt ((m : ℝ) / 2); have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  rw [integral_Ici_eq_integral_Ioi, ← (integral_comp_mul_left_Ioi'
    (fun y : ℝ ↦ hermiteKernel m y y) (2 + ε) hc_pos), smul_eq_mul]
  have hint_ker : IntegrableOn (fun v ↦ hermiteKernel m (c * v) (c * v)) (Ioi (2 + ε)) := by
    have hsum : (fun y : ℝ ↦ hermiteKernel m y y) =
        ∑ j ∈ Finset.range m, fun y : ℝ ↦ TauCeti.hermiteFunction j y ^ 2 := by
      ext y; simp only [hermiteKernel_def, Finset.sum_apply, sq]
    exact ((hsum ▸ Finset.sum_induction _ (fun g : ℝ → ℝ ↦ Integrable g volume)
      (fun _ _ ha hb ↦ ha.add hb) (integrable_zero ℝ ℝ volume) fun j _ ↦
      (TauCeti.memLp_two_hermiteFunction j).integrable_sq).comp_mul_left' hc_pos.ne').integrableOn
  set P : ℝ := 3 * c / (8 * Real.pi * (m : ℝ) * ε ^ ((3 : ℝ) / 2))
  let φ : ℝ → ℝ := fun v ↦
    Real.sqrt (v - 2) * Real.exp (-(4 / 3) * (m : ℝ) * (v - 2) ^ ((3 : ℝ) / 2))
  have hpt : ∀ v ∈ Ioi (2 + ε), hermiteKernel m (c * v) (c * v) ≤ P * φ v := fun v hv ↦ by
    have hv_gt : ε < v - 2 := by linarith [mem_Ioi.mp hv]
    have hv2 : 0 < v - 2 := hε.trans hv_gt
    have hratio : 1 / (v - 2) ≤ Real.sqrt (v - 2) / ε ^ ((3 : ℝ) / 2) := by
      rw [div_le_div_iff₀ hv2 (by positivity), one_mul, mul_comm (Real.sqrt (v - 2)),
        ← rpow_three_halves_eq_mul_sqrt hv2.le]
      exact Real.rpow_le_rpow hε.le hv_gt.le (by positivity)
    rw [show c * v = c * (2 + (v - 2)) by ring]
    refine (hermiteKernel_diag_saddle_le hm hv2).trans ?_
    have hc_eq : 3 * Real.sqrt ((m : ℝ) / 2) / (8 * Real.pi * (m : ℝ) * (v - 2)) =
        (3 * c / (8 * Real.pi * (m : ℝ))) * (1 / (v - 2)) := by
      dsimp [c]; field_simp [Real.pi_pos.ne', hm_pos.ne', hv2.ne']
    rw [hc_eq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity))
      (Real.exp_pos _).le).trans_eq (by dsimp [P, φ]; ring)
  let F : ℝ → ℝ := fun v ↦
    -(1 / (2 * (m : ℝ))) * Real.exp (-(4 / 3) * (m : ℝ) * (v - 2) ^ ((3 : ℝ) / 2))
  have hF_deriv : ∀ v ∈ Ici (2 + ε), HasDerivAt F (φ v) v := fun v hv ↦ by
    have hv2 : 0 < v - 2 := by linarith [mem_Ici.mp hv]
    have hrp : HasDerivAt (fun x : ℝ ↦ (x - 2) ^ ((3 : ℝ) / 2))
        ((3 / 2 : ℝ) * Real.sqrt (v - 2)) v := by
      refine (((hasDerivAt_id v).sub_const 2).rpow_const (p := (3 : ℝ) / 2)
        (Or.inl hv2.ne')).congr_deriv ?_
      dsimp [id]; rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by ring, ← Real.sqrt_eq_rpow]; ring
    exact (((hrp.const_mul (-(4 / 3) * (m : ℝ))).exp).const_mul
      (-(1 / (2 * (m : ℝ))))).congr_deriv (by dsimp [φ]; field_simp [hm_pos.ne']; ring)
  have hφ_int : ∀ R : ℝ, (2 + ε) ≤ R → IntervalIntegrable φ volume (2 + ε) R := fun R hR ↦
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hR]
      exact ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
        (Real.continuous_exp.comp_continuousOn (ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
            fun v hv ↦ Or.inl (by linarith [hv.1])))))
  have hmono : ∀ᶠ R : ℝ in atTop,
      ∫ v in (2 + ε)..R, hermiteKernel m (c * v) (c * v) ≤ P * (0 - F (2 + ε)) := by
    filter_upwards [eventually_ge_atTop (2 + ε)] with R hR
    have hFR : F R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Real.exp_pos _).le
    have hle : ∫ v in (2 + ε)..R, hermiteKernel m (c * v) (c * v) ≤
        ∫ v in (2 + ε)..R, P * φ v := by
      rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
      exact setIntegral_mono_on (hint_ker.mono_set Set.Ioc_subset_Ioi_self)
        (((hφ_int R hR).const_mul P).1) measurableSet_Ioc fun v hv ↦ hpt v hv.1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv ↦ hF_deriv v (Set.uIcc_of_le hR ▸ hv).1) (hφ_int R hR)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hint_pos := le_of_tendsto (intervalIntegral_tendsto_integral_Ioi (2 + ε) hint_ker tendsto_id)
    hmono
  refine (mul_le_mul_of_nonneg_left hint_pos hc_pos.le).trans_eq ?_
  rw [show 0 - F (2 + ε) =
      (1 / (2 * (m : ℝ))) * Real.exp (-(4 / 3) * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) by simp [F]]
  dsimp [P]
  rw [show c * (3 * c / (8 * Real.pi * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) *
        (1 / (2 * (m : ℝ)) * Real.exp (-(4 / 3) * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))) =
      (3 * (c * c) / (16 * Real.pi * (m : ℝ) * (m : ℝ) * ε ^ ((3 : ℝ) / 2))) *
        Real.exp (-(4 / 3) * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) by ring,
    Real.mul_self_sqrt (by positivity : 0 ≤ (m : ℝ) / 2)]
  congr 1; field_simp [Real.pi_pos.ne', hm_pos.ne', (Real.rpow_pos_of_pos hε _).ne']; ring

/-! ### 2. Non-Asymptotic GUE Largest-Eigenvalue and Singular-Value Tail Bounds -/

private lemma gue_prob_le_setIntegral_hermiteKernel {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    (gaussianMatrixMeasure m).real
      {g | 2 + ε ≤ (isHermitian_gaussianEnsemble 2 m g).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩} ≤
      ∫ y in Set.Ici (Real.sqrt ((m : ℝ) / 2) * (2 + ε)), hermiteKernel m y y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set c : ℝ := Real.sqrt ((m : ℝ) / 2); have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set x₀ : ℝ := c * (2 + ε); let E : Set (Fin m → ℝ) := {x | ∃ i : Fin m, x₀ ≤ x i}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ i : Fin m, (fun x : Fin m → ℝ ↦ x i) ⁻¹' Set.Ici x₀ by ext x; simp [E]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_Ici.preimage (measurable_pi_apply i)
  have hset_eq : {g : Fin m × Fin m → ℝ | 2 + ε ≤ (isHermitian_gaussianEnsemble 2 m g).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩} = {g | (fun i : Fin m ↦ c *
      (isHermitian_gaussianEnsemble 2 m g).eigenvalues₀ (finCongr (Fintype.card_fin m).symm i)) ∈
      E} := by
    ext g; simp only [E, Set.mem_ofPred_eq]
    refine ⟨fun hg ↦ ⟨⟨0, hm⟩, mul_le_mul_of_nonneg_left hg hc_pos.le⟩, fun ⟨i, hi⟩ ↦
      (mul_le_mul_iff_right₀ hc_pos).mp (hi.trans (mul_le_mul_of_nonneg_left
        ((isHermitian_gaussianEnsemble 2 m g).eigenvalues₀_antitone
          (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))) hc_pos.le))⟩
  rw [hset_eq, measureReal_gue_rescaled_eigenvalues_eq_integral_detDensity m hm hE_meas
    (fun σ x ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩)]
  let ψ : Fin m → ℝ → ℝ := fun j ↦ TauCeti.hermiteFunction j.val
  let gT : Fin 1 → ℝ → ℝ := fun _ ↦ (Set.Ici x₀).indicator fun _ ↦ (1 : ℝ)
  have hL2 : ∀ j : Fin m, MemLp (ψ j) 2 volume := fun j ↦ TauCeti.memLp_two_hermiteFunction j.val
  have hortho : ∀ j k : Fin m, ∫ x : ℝ, ψ j x * ψ k x = if j = k then 1 else 0 := fun j k ↦ by
    rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction]; simp [Fin.ext_iff]
  have hgm : ∀ a : Fin 1, Measurable (gT a) := fun _ ↦ measurable_const.indicator measurableSet_Ici
  have hgb : ∀ a : Fin 1, ∃ C, ∀ x : ℝ, |gT a x| ≤ C :=
    fun _ ↦ ⟨1, fun x ↦ by by_cases hx : x ∈ Set.Ici x₀ <;> simp [gT, hx]⟩
  have hint_det := integrable_detDensity hL2
  have hint_rhs : Integrable (fun x : Fin m → ℝ ↦
      (∑ ι : Fin 1 ↪ Fin m, ∏ a : Fin 1, gT a (x (ι a))) * detDensity ψ x) volume := by
    refine Integrable.bdd_mul (c := (Fintype.card (Fin 1 ↪ Fin m) : ℝ)) hint_det
      (Finset.measurable_sum Finset.univ fun ι _ ↦ Finset.measurable_prod Finset.univ fun a _ ↦
        (hgm a).comp (measurable_pi_apply (ι a))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
      fun ι _ ↦ ?_).trans_eq (by simp))
    rw [Fin.prod_univ_one]; by_cases hx : x (ι 0) ∈ Set.Ici x₀ <;> simp [gT, hx]
  have hpt : ∀ x : Fin m → ℝ, E.indicator (detDensity ψ) x ≤
      (∑ ι : Fin 1 ↪ Fin m, ∏ a : Fin 1, gT a (x (ι a))) * detDensity ψ x := fun x ↦ by
    have hnn : ∀ ι : Fin 1 ↪ Fin m, 0 ≤ ∏ a : Fin 1, gT a (x (ι a)) := fun ι ↦ by
      rw [Fin.prod_univ_one]; by_cases hx : x (ι 0) ∈ Set.Ici x₀ <;> simp [gT, hx]
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE]; obtain ⟨i₀, hi₀⟩ := hxE
      let ι₀ : Fin 1 ↪ Fin m := ⟨fun _ ↦ i₀, fun a b _ ↦ Subsingleton.elim a b⟩
      have h1 : 1 ≤ ∑ ι : Fin 1 ↪ Fin m, ∏ a : Fin 1, gT a (x (ι a)) := by
        rw [← show (∏ a : Fin 1, gT a (x (ι₀ a))) = 1 by
          rw [Fin.prod_univ_one]; exact Set.indicator_of_mem (Set.mem_Ici.mpr hi₀) _]
        exact Finset.single_le_sum (fun ι _ ↦ hnn ι) (Finset.mem_univ ι₀)
      simpa using mul_le_mul_of_nonneg_right h1 (detDensity_nonneg ψ x)
    · rw [Set.indicator_of_notMem hxE]
      exact mul_nonneg (Finset.sum_nonneg fun ι _ ↦ hnn ι) (detDensity_nonneg ψ x)
  calc ∫ x : Fin m → ℝ, E.indicator (detDensity ψ) x ∂volume
      ≤ ∫ x : Fin m → ℝ, (∑ ι : Fin 1 ↪ Fin m, ∏ a : Fin 1, gT a (x (ι a))) *
          detDensity ψ x ∂volume := integral_mono (hint_det.indicator hE_meas) hint_rhs hpt
    _ = ∫ y : Fin 1 → ℝ, (∏ a : Fin 1, gT a (y a)) *
          (gramKernelMatrix (gramKernel ψ) y).det :=
        integral_sum_emb_mul_detDensity hL2 hortho hgm hgb
    _ = ∫ v : ℝ, (Set.Ici x₀).indicator (fun v ↦ hermiteKernel m v v) v := by
        rw [← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [Fin.prod_univ_one, Matrix.det_unique]
        simp only [MeasurableEquiv.funUnique_apply, default, gramKernelMatrix_apply,
          gramKernel_apply, ψ]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦
          TauCeti.hermiteFunction j (y 0) * TauCeti.hermiteFunction j (y 0)), ← hermiteKernel_def]
        by_cases hy : y 0 ∈ Set.Ici x₀ <;> simp [gT, hy]
    _ = ∫ v in Set.Ici x₀, hermiteKernel m v v := integral_indicator measurableSet_Ici

/-- **Non-asymptotic GUE largest-eigenvalue right-tail bound** (Aubrun 2005, Proposition 1):
for every matrix dimension `m ≥ 1` and every `ε > 0`, the largest eigenvalue of
`TauCeti.Probability.gaussianEnsemble 2 m` under `ProbabilityTheory.gaussianMatrixMeasure m`
satisfies `P(λ_max ≥ 2 + ε) ≤ gueTailC1 * exp (-gueTailC2 * m * ε ^ (3 / 2))`. -/
theorem gue_largest_eigenvalue_tail {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (ProbabilityTheory.gaussianMatrixMeasure m).real
      {g | 2 + ε ≤ (isHermitian_gaussianEnsemble 2 m g).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩} ≤
      gueTailC1 * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := by
  rw [gueTailC1_def, gueTailC2_def]
  by_cases hreg : (m : ℝ) * ε ^ ((3 : ℝ) / 2) ≤ 1
  · refine ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans ?_
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  · push Not at hreg
    have hcoeff : 3 / (32 * Real.pi * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) ≤ Real.exp (4 / 3) := by
      refine le_trans ?_ (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 4 / 3))
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    exact (gue_prob_le_setIntegral_hermiteKernel hm ε).trans
      ((setIntegral_hermiteKernel_Ici_le hm hε).trans
        (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le))

/-- Strict-inequality GUE largest-eigenvalue right-tail bound `P(λ_max > 2 + ε)`. -/
theorem gue_largest_eigenvalue_tail_lt {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (ProbabilityTheory.gaussianMatrixMeasure m).real
      {g | 2 + ε < (isHermitian_gaussianEnsemble 2 m g).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩} ≤
      gueTailC1 * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) :=
  (measureReal_mono fun _ hg ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hg))).trans
    (gue_largest_eigenvalue_tail hm hε)

private lemma eigenvalues₀_eq_of_eq {m : ℕ} {B C : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (h : B = C) :
    hB.eigenvalues₀ = hC.eigenvalues₀ := by subst h; rfl

private lemma le_eigenvalues₀_or_neg_of_le_norm {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : c ≤ ‖A‖) :
    c ≤ hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ ∨
      c ≤ hA.neg.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m ↦ ‖hA.eigenvalues j‖)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hic : c ≤ |hA.eigenvalues i| := by
    simpa [Real.norm_eq_abs] using
      hc.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hi j (Finset.mem_univ j))
  let j : Fin (Fintype.card (Fin m)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm i
  rcases le_abs.mp hic with hpos | hneg
  · exact Or.inl (hpos.trans (hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))))
  · right
    have h1 : -hA.eigenvalues₀ j = hA.neg.eigenvalues₀ j.rev :=
      ((hA.eigenvalues₀_neg j.rev).trans (by rw [Fin.rev_rev])).symm
    have hanti := hA.neg.eigenvalues₀_antitone
      (show (⟨0, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin m))) ≤ j.rev from
        Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    change c ≤ -hA.eigenvalues₀ j at hneg; rw [h1] at hneg; exact hneg.trans hanti

/-- Non-strict operator-norm (largest singular value) right-tail bound
`P(‖G‖ ≥ 2 + ε) ≤ 2 * gueTailC1 * exp (-gueTailC2 * m * ε ^ (3 / 2))` for `GUE(m)`. -/
theorem gue_largest_singularValue_tail_le {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (ProbabilityTheory.gaussianMatrixMeasure m).real {g | 2 + ε ≤ ‖gaussianEnsemble 2 m g‖} ≤
      (2 * gueTailC1) * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := by
  let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  let Epos : Set (Fin m × Fin m → ℝ) :=
    {g | 2 + ε ≤ (isHermitian_gaussianEnsemble 2 m g).eigenvalues₀ i₀}
  let Eneg : Set (Fin m × Fin m → ℝ) := (fun g : Fin m × Fin m → ℝ ↦ -g) ⁻¹' Epos
  have hneg_ge : ∀ g, gaussianEnsemble 2 m (-g) = -gaussianEnsemble 2 m g := fun g ↦ by
    rw [gaussianEnsemble_two_eq_smul_gueMat, gaussianEnsemble_two_eq_smul_gueMat, ← smul_neg]
    congr 1; ext i j; simp only [gueMat_apply, Pi.neg_apply, Matrix.neg_apply]
    split_ifs <;> push_cast <;> ring
  have hsub : {g | 2 + ε ≤ ‖gaussianEnsemble 2 m g‖} ⊆ Epos ∪ Eneg := fun g hg ↦ by
    rcases le_eigenvalues₀_or_neg_of_le_norm hm (isHermitian_gaussianEnsemble 2 m g) hg with h1 | h2
    · exact Or.inl h1
    · right; change 2 + ε ≤ (isHermitian_gaussianEnsemble 2 m (-g)).eigenvalues₀ i₀
      rwa [eigenvalues₀_eq_of_eq _ _ (hneg_ge g)]
  have hsub_meas : Measurable (fun g : Fin m × Fin m → ℝ ↦ (⟨gaussianEnsemble 2 m g,
      isHermitian_gaussianEnsemble 2 m g⟩ : {B : Matrix (Fin m) (Fin m) ℂ // B.IsHermitian})) :=
    Measurable.subtype_mk (measurable_gaussianEnsemble_two m)
  have hEpos_meas : MeasurableSet Epos := measurableSet_Ici.preimage
    ((measurable_pi_apply i₀).comp (Matrix.measurable_eigenvalues₀.comp hsub_meas))
  have hmp : MeasurePreserving (fun g : Fin m × Fin m → ℝ ↦ -g)
      (gaussianMatrixMeasure m) (gaussianMatrixMeasure m) := by
    rw [gaussianMatrixMeasure_def]
    exact measurePreserving_pi_gaussianReal_of_sum_sq_eq (-LinearMap.id) (by simp)
  have hEneg_eq : (gaussianMatrixMeasure m).real Eneg = (gaussianMatrixMeasure m).real Epos := by
    simp only [Measure.real, Eneg]; rw [hmp.measure_preimage hEpos_meas.nullMeasurableSet]
  calc (gaussianMatrixMeasure m).real {g | 2 + ε ≤ ‖gaussianEnsemble 2 m g‖}
      ≤ (gaussianMatrixMeasure m).real Epos + (gaussianMatrixMeasure m).real Eneg :=
        (measureReal_mono hsub).trans (measureReal_union_le Epos Eneg)
    _ = 2 * (gaussianMatrixMeasure m).real Epos := by rw [hEneg_eq]; ring
    _ ≤ (2 * gueTailC1) * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) :=
        (mul_le_mul_of_nonneg_left (gue_largest_eigenvalue_tail hm hε) two_pos.le).trans_eq
          (by ring)

/-- **Non-asymptotic GUE largest-singular-value right-tail bound** (Aubrun 2005, Equation (8)):
for every `m ≥ 1` and every `ε > 0`, the Euclidean operator norm of
`TauCeti.Probability.gaussianEnsemble 2 m` under `ProbabilityTheory.gaussianMatrixMeasure m`
satisfies `P(‖G‖ > 2 + ε) ≤ (2 * gueTailC1) * exp (-gueTailC2 * m * ε ^ (3 / 2))`. -/
theorem gue_largest_singularValue_tail {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (ProbabilityTheory.gaussianMatrixMeasure m).real {g | 2 + ε < ‖gaussianEnsemble 2 m g‖} ≤
      (2 * gueTailC1) * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) :=
  (measureReal_mono fun _ hg ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hg))).trans
    (gue_largest_singularValue_tail_le hm hε)

/-! ### 3. Random GUE T-Product Tensor Ensembles -/

/-- Random Hermitian T-product tensor ensemble on `Tensor3D (Fin m) (Fin m) p ℂ` whose `p`
Fourier frequency slices `Matrix.blockCirculantFreq (X ω) k` (`k : Fin p`) are `m × m` Hermitian
matrices with independent real diagonal entries `N(0, 1 / m)` and independent real and imaginary
strictly upper-triangular entries `N(0, 1 / (2 m))`. -/
structure IsGUETensorEnsemble {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ} [NeZero m] [NeZero p]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Tensor3D (Fin m) (Fin m) p ℂ) : Prop where
  /-- Pointwise Hermitian T-product tensor (`tConjTranspose (X ω) = X ω`). -/
  isHermitian : ∀ ω, IsHermitian (X ω)
  /-- Measurability of `X` as a third-order tensor random variable. -/
  measurable : Measurable X
  /-- Mutual independence of the `m²` real coordinates within each frequency block `k : Fin p`. -/
  indep_block_entries : ∀ k : Fin p,
    ProbabilityTheory.iIndepFun (fun q : Fin m × Fin m ↦ fun ω ↦
      ProbabilityTheory.hermitianRealCoords (Matrix.blockCirculantFreq (X ω) k) q) P
  /-- Diagonal Gaussian law `N(0, 1 / m)` on `(Matrix.blockCirculantFreq (X ω) k j j).re`. -/
  hasLaw_diag : ∀ (k : Fin p) (j : Fin m),
    P.map (fun ω ↦ (Matrix.blockCirculantFreq (X ω) k j j).re) =
      ProbabilityTheory.gaussianReal 0 ⟨1 / (m : ℝ), by have := NeZero.pos m; positivity⟩
  /-- Strictly upper-triangular real-part Gaussian law `N(0, 1 / (2 m))` (`j < l`). -/
  hasLaw_offDiag_re : ∀ (k : Fin p) {j l : Fin m}, j < l →
    P.map (fun ω ↦ (Matrix.blockCirculantFreq (X ω) k j l).re) =
      ProbabilityTheory.gaussianReal 0 ⟨1 / (2 * (m : ℝ)), by have := NeZero.pos m; positivity⟩
  /-- Strictly upper-triangular imaginary-part Gaussian law `N(0, 1 / (2 m))` (`j < l`). -/
  hasLaw_offDiag_im : ∀ (k : Fin p) {j l : Fin m}, j < l →
    P.map (fun ω ↦ (Matrix.blockCirculantFreq (X ω) k j l).im) =
      ProbabilityTheory.gaussianReal 0 ⟨1 / (2 * (m : ℝ)), by have := NeZero.pos m; positivity⟩

/-- Characterization of `IsGUETensorEnsemble` in terms of its defining conditions. -/
theorem isGUETensorEnsemble_iff {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ} [NeZero m] [NeZero p]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Tensor3D (Fin m) (Fin m) p ℂ) :
    IsGUETensorEnsemble P X ↔
      (∀ ω, IsHermitian (X ω)) ∧ Measurable X ∧
      (∀ k : Fin p, ProbabilityTheory.iIndepFun (fun q : Fin m × Fin m ↦ fun ω ↦
        ProbabilityTheory.hermitianRealCoords (Matrix.blockCirculantFreq (X ω) k) q) P) ∧
      (∀ (k : Fin p) (j : Fin m), P.map (fun ω ↦ (Matrix.blockCirculantFreq (X ω) k j j).re) =
        ProbabilityTheory.gaussianReal 0 ⟨1 / (m : ℝ), by have := NeZero.pos m; positivity⟩) ∧
      (∀ (k : Fin p) {j l : Fin m}, j < l →
        P.map (fun ω ↦ (Matrix.blockCirculantFreq (X ω) k j l).re) =
          ProbabilityTheory.gaussianReal 0
            ⟨1 / (2 * (m : ℝ)), by have := NeZero.pos m; positivity⟩) ∧
      (∀ (k : Fin p) {j l : Fin m}, j < l →
        P.map (fun ω ↦ (Matrix.blockCirculantFreq (X ω) k j l).im) =
          ProbabilityTheory.gaussianReal 0
            ⟨1 / (2 * (m : ℝ)), by have := NeZero.pos m; positivity⟩) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

private lemma isHermitian_blockCirculantFreq_tensor {α : Type*} {p : ℕ}
    {C : Tensor3D α α p ℂ} (hC : IsHermitian C) (k : Fin p) :
    (Matrix.blockCirculantFreq C k).IsHermitian := by
  rw [isHermitian_def, tConjTranspose_def] at hC
  change (blockCirculantFreq C k)ᴴ = blockCirculantFreq C k
  rw [← blockCirculantFreq_conjTranspose_neg]; exact congrFun (congrArg _ hC) k

/-- Every Fourier frequency block of `X` under `IsGUETensorEnsemble P X` is pointwise Hermitian. -/
theorem IsGUETensorEnsemble.isHermitian_blockCirculantFreq {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) (ω : Ω) (k : Fin p) :
    (Matrix.blockCirculantFreq (X ω) k).IsHermitian :=
  isHermitian_blockCirculantFreq_tensor (hX.isHermitian ω) k

/-- Measurability of each Fourier frequency block `ω ↦ Matrix.blockCirculantFreq (X ω) k`. -/
theorem IsGUETensorEnsemble.measurable_blockCirculantFreq {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) (k : Fin p) :
    Measurable (fun ω ↦ Matrix.blockCirculantFreq (X ω) k) := by
  refine Matrix.measurable_iff.mpr fun a b ↦ ?_; simp only [blockCirculantFreq_apply]
  exact Finset.measurable_sum Finset.univ fun d _ ↦ measurable_const.mul
    (Matrix.measurable_iff.mp ((measurable_pi_apply d).comp hX.measurable) a b)

private lemma measurable_hermitianRealCoords_comp {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {A : Ω → Matrix (Fin m) (Fin m) ℂ} (hA : Measurable A) (q : Fin m × Fin m) :
    Measurable (fun ω ↦ hermitianRealCoords (A ω) q) := by
  have he := Matrix.measurable_iff.mp hA
  rcases le_or_gt q.1 q.2 with hjl | hlj
  · simp only [hermitianRealCoords_of_le _ hjl]; exact Complex.measurable_re.comp (he _ _)
  · simp only [hermitianRealCoords_of_gt _ hlj]; exact Complex.measurable_im.comp (he _ _)

private lemma gueCoords_eq_scale_hermitianRealCoords {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (q : Fin m × Fin m) :
    gueCoords A q = (if q.1 = q.2 then (1 : ℝ) else Real.sqrt 2) * hermitianRealCoords A q := by
  rcases q with ⟨j, l⟩; rw [gueCoords_apply]
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · simp [hjl.ne, hjl, hermitianRealCoords_of_le A hjl.le]
  · simp [hermitianRealCoords_of_le A le_rfl]
  · simp [hlj.ne', hlj.not_gt, hermitianRealCoords_of_gt A hlj]

/-- Mutual independence of the `m²` normalized `ProbabilityTheory.gueCoords` coordinates within
each Fourier frequency block `k : Fin p`. -/
theorem IsGUETensorEnsemble.indep_gueCoords {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) (k : Fin p) :
    ProbabilityTheory.iIndepFun (fun q : Fin m × Fin m ↦ fun ω ↦
      ProbabilityTheory.gueCoords (Matrix.blockCirculantFreq (X ω) k) q) P := by
  convert (hX.indep_block_entries k).comp
    (fun q : Fin m × Fin m ↦ fun x : ℝ ↦ (if q.1 = q.2 then (1 : ℝ) else Real.sqrt 2) * x)
    (fun _ ↦ measurable_const_mul _) using 1
  ext q ω; exact gueCoords_eq_scale_hermitianRealCoords (blockCirculantFreq (X ω) k) q

private lemma map_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) {u v : ℝ≥0} (hcv : c ^ 2 * (u : ℝ) = (v : ℝ))
    (hlaw : P.map f = gaussianReal 0 u) : P.map (fun ω ↦ c * f ω) = gaussianReal 0 v := by
  change P.map ((c * ·) ∘ f) = _
  rw [← Measure.map_map (measurable_const_mul c) hf, hlaw, gaussianReal_map_const_mul, mul_zero]
  congr 1; exact NNReal.eq hcv

/-- **Marginal Equivalence Theorem**: for every frequency index `k : Fin p`, the Fourier frequency
block `Matrix.blockCirculantFreq (X ω) k` of `hX : IsGUETensorEnsemble P X` has the exact law of
`TauCeti.Probability.gaussianEnsemble 2 m` under `ProbabilityTheory.gaussianMatrixMeasure m`. -/
theorem IsGUETensorEnsemble.map_blockCirculantFreq_eq_gaussianEnsemble
    {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ} [NeZero m] [NeZero p]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ}
    (hX : IsGUETensorEnsemble P X) (k : Fin p) :
    P.map (fun ω ↦ Matrix.blockCirculantFreq (X ω) k) =
      (ProbabilityTheory.gaussianMatrixMeasure m).map (gaussianEnsemble 2 m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  let A : Ω → Matrix (Fin m) (Fin m) ℂ := fun ω ↦ blockCirculantFreq (X ω) k
  have hA_meas := hX.measurable_blockCirculantFreq k
  let Z : Ω → Fin m × Fin m → ℝ := fun ω q ↦ Real.sqrt (m : ℝ) * gueCoords (A ω) q
  have hZ_meas : ∀ q : Fin m × Fin m, Measurable (fun ω ↦ Z ω q) := fun q ↦ by
    simp only [Z, gueCoords_eq_scale_hermitianRealCoords]
    exact measurable_const.mul
      (measurable_const.mul (measurable_hermitianRealCoords_comp hA_meas q))
  have hA_eq : A = gaussianEnsemble 2 m ∘ Z := by
    ext ω i j; simp only [Function.comp_apply, gaussianEnsemble_two_eq_smul_gueMat]
    have hsmul : gueMat (Z ω) = ((Real.sqrt (m : ℝ) : ℝ) : ℂ) • gueMat (gueCoords (A ω)) := by
      ext r s; simp only [Z, gueMat_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    rw [hsmul, gueMat_gueCoords (hX.isHermitian_blockCirculantFreq ω k), smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hsm_ne, Complex.ofReal_one, one_smul]
  have hZ_law : ∀ q, P.map (fun ω ↦ Z ω q) = gaussianReal 0 1 := fun ⟨j, l⟩ ↦ by
    have hAe := Matrix.measurable_iff.mp hA_meas
    rcases lt_trichotomy j l with hjl | rfl | hlj
    · refine (congrArg P.map (funext fun ω ↦ by
        dsimp only [Z]; simp only [gueCoords_apply, hjl.ne, ↓reduceIte, hjl]
        rw [mul_assoc]; rfl)).trans
        (map_mul_gaussianReal (Complex.measurable_re.comp (hAe j l))
          (Real.sqrt (m : ℝ) * Real.sqrt 2) ?_ (hX.hasLaw_offDiag_re k hjl))
      change (Real.sqrt (m : ℝ) * Real.sqrt 2) ^ 2 * (1 / (2 * (m : ℝ))) = 1
      rw [mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt two_pos.le]; field_simp [hm_pos.ne']
    · refine (congrArg P.map (funext fun ω ↦ by
        dsimp only [Z]; simp only [gueCoords_apply, ↓reduceIte]; rfl)).trans (map_mul_gaussianReal
          (Complex.measurable_re.comp (hAe j j)) (Real.sqrt (m : ℝ)) ?_ (hX.hasLaw_diag k j))
      change (Real.sqrt (m : ℝ)) ^ 2 * (1 / (m : ℝ)) = 1
      rw [Real.sq_sqrt hm_pos.le, one_div, mul_inv_cancel₀ hm_pos.ne']
    · refine (congrArg P.map (funext fun ω ↦ by
        dsimp only [Z]; simp only [gueCoords_apply, hlj.ne', ↓reduceIte, hlj.not_gt]
        rw [mul_assoc]; rfl)).trans
        (map_mul_gaussianReal (Complex.measurable_im.comp (hAe l j))
          (Real.sqrt (m : ℝ) * Real.sqrt 2) ?_ (hX.hasLaw_offDiag_im k hlj))
      change (Real.sqrt (m : ℝ) * Real.sqrt 2) ^ 2 * (1 / (2 * (m : ℝ))) = 1
      rw [mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt two_pos.le]; field_simp [hm_pos.ne']
  have hmap_Z : P.map Z = gaussianMatrixMeasure m := by
    rw [gaussianMatrixMeasure_def]
    simpa only [hZ_law] using
      (iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ (hZ_meas q).aemeasurable)).mp
        ((hX.indep_gueCoords k).comp (fun _ x ↦ Real.sqrt (m : ℝ) * x)
          fun _ ↦ measurable_const_mul _)
  change P.map A = _
  rw [hA_eq, ← Measure.map_map (measurable_gaussianEnsemble_two m) (measurable_pi_iff.mpr hZ_meas),
    hmap_Z]

private lemma blockCirculantFreq_neg_tensor {α : Type*} {p : ℕ} (C : Tensor3D α α p ℂ)
    (k : Fin p) : blockCirculantFreq (-C) k = -blockCirculantFreq C k := by
  ext a b; simp [blockCirculantFreq_apply, Finset.sum_neg_distrib]

private lemma map_neg_eq_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {v : ℝ≥0} (hlaw : P.map f = gaussianReal 0 v) :
    P.map (fun ω ↦ -f ω) = gaussianReal 0 v := by
  change P.map ((fun x : ℝ ↦ -x) ∘ f) = _
  rw [← Measure.map_map measurable_neg hf, hlaw, gaussianReal_map_neg, neg_zero]

/-- **Symmetry Under Negation**: negating a random GUE T-product tensor preserves
`IsGUETensorEnsemble`. -/
theorem IsGUETensorEnsemble.neg {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ} [NeZero m] [NeZero p]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ}
    (hX : IsGUETensorEnsemble P X) : IsGUETensorEnsemble P (-X) where
  isHermitian ω := by
    rw [isHermitian_def]; ext d a b
    simpa [tConjTranspose_apply] using congrArg Neg.neg
      (congrFun (congrFun (congrFun ((isHermitian_def _).mp (hX.isHermitian ω)) d) a) b)
  measurable := measurable_pi_iff.mpr fun d ↦ Matrix.measurable_iff.mpr fun a b ↦
    (Matrix.measurable_iff.mp ((measurable_pi_apply d).comp hX.measurable) a b).neg
  indep_block_entries k := by
    convert (hX.indep_block_entries k).comp (fun _ : Fin m × Fin m ↦ fun x : ℝ ↦ -x)
      (fun _ ↦ measurable_neg) using 1
    ext ⟨j, l⟩ ω; simp only [Pi.neg_apply, blockCirculantFreq_neg_tensor, Function.comp_apply]
    rcases le_or_gt j l with hjl | hlj
    · simp [hermitianRealCoords_of_le _ hjl]
    · simp [hermitianRealCoords_of_gt _ hlj]
  hasLaw_diag k j := by
    simpa [Pi.neg_apply, blockCirculantFreq_neg_tensor] using map_neg_eq_gaussianReal_zero
      (Complex.measurable_re.comp
        (Matrix.measurable_iff.mp (hX.measurable_blockCirculantFreq k) j j))
      (hX.hasLaw_diag k j)
  hasLaw_offDiag_re k {j l} hjl := by
    simpa [Pi.neg_apply, blockCirculantFreq_neg_tensor] using map_neg_eq_gaussianReal_zero
      (Complex.measurable_re.comp
        (Matrix.measurable_iff.mp (hX.measurable_blockCirculantFreq k) j l))
      (hX.hasLaw_offDiag_re k hjl)
  hasLaw_offDiag_im k {j l} hjl := by
    simpa [Pi.neg_apply, blockCirculantFreq_neg_tensor] using map_neg_eq_gaussianReal_zero
      (Complex.measurable_im.comp
        (Matrix.measurable_iff.mp (hX.measurable_blockCirculantFreq k) j l))
      (hX.hasLaw_offDiag_im k hjl)

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β]
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω' → Ω} (hf : MeasurePreserving f P' P)
    {g : ι → Ω → β} (hg : ∀ q, Measurable (g q)) (hind : iIndepFun g P) :
    iIndepFun (fun q ω' ↦ g q (f ω')) P' := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  have hpre : (⋂ q ∈ S, (fun ω' ↦ g q (f ω')) ⁻¹' sets q) = f ⁻¹' (⋂ q ∈ S, g q ⁻¹' sets q) := by
    ext ω'; simp
  rw [hpre, hf.measure_preimage
      (Finset.measurableSet_biInter S fun q hq ↦ (hg q) (hsets q hq)).nullMeasurableSet,
    hind.measure_inter_preimage_eq_mul S hsets]
  exact Finset.prod_congr rfl fun q hq ↦
    (hf.measure_preimage ((hg q) (hsets q hq)).nullMeasurableSet).symm

/-- Pulling back `IsGUETensorEnsemble` along any measure-preserving map between probability
spaces. -/
theorem IsGUETensorEnsemble.comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {m p : ℕ} [NeZero m] [NeZero p]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} {f : Ω' → Ω}
    (hX : IsGUETensorEnsemble P X) (hf : MeasurePreserving f P' P) :
    IsGUETensorEnsemble P' (X ∘ f) := by
  have hmap : ∀ {g : Ω → ℝ}, Measurable g → P'.map (fun ω' ↦ g (f ω')) = P.map g :=
    fun {g} hg ↦ by change P'.map (g ∘ f) = _; rw [← Measure.map_map hg hf.measurable, hf.map_eq]
  refine ⟨fun ω' ↦ hX.isHermitian (f ω'), hX.measurable.comp hf.measurable,
    fun k ↦ iIndepFun_comp_measurePreserving hf
      (measurable_hermitianRealCoords_comp (hX.measurable_blockCirculantFreq k))
      (hX.indep_block_entries k),
    fun k j ↦ (hmap (Complex.measurable_re.comp (Matrix.measurable_iff.mp
      (hX.measurable_blockCirculantFreq k) j j))).trans (hX.hasLaw_diag k j),
    fun k {j l} hjl ↦ (hmap (Complex.measurable_re.comp (Matrix.measurable_iff.mp
      (hX.measurable_blockCirculantFreq k) j l))).trans (hX.hasLaw_offDiag_re k hjl),
    fun k {j l} hjl ↦ (hmap (Complex.measurable_im.comp (Matrix.measurable_iff.mp
      (hX.measurable_blockCirculantFreq k) j l))).trans (hX.hasLaw_offDiag_im k hjl)⟩

/-! ### 4. Canonical Product-Space Construction and Union-Bound Tail Inequalities -/

/-- Canonical Hermitian T-product tensor constructed by inverse Kronecker DFT from `p` complex GUE
blocks `TauCeti.Probability.gaussianEnsemble 2 m (g k)`. -/
def gueTensorOfCoords {m p : ℕ} [NeZero p]
    (g : Fin p → Fin m × Fin m → ℝ) : Tensor3D (Fin m) (Fin m) p ℂ :=
  bcircInv ((kronDFT p m)ᴴ *
    Matrix.blockDiagRect (fun k : Fin p ↦ gaussianEnsemble 2 m (g k)) * kronDFT p m)

theorem gueTensorOfCoords_def {m p : ℕ} [NeZero p] (g : Fin p → Fin m × Fin m → ℝ) :
    gueTensorOfCoords g = bcircInv ((kronDFT p m)ᴴ *
      Matrix.blockDiagRect (fun k : Fin p ↦ gaussianEnsemble 2 m (g k)) * kronDFT p m) := by rfl

/-- The `k`-th Fourier frequency block of `gueTensorOfCoords g` recovers
`gaussianEnsemble 2 m (g k)`. -/
@[simp]
theorem blockCirculantFreq_gueTensorOfCoords {m p : ℕ} [NeZero p]
    (g : Fin p → Fin m × Fin m → ℝ) (k : Fin p) :
    Matrix.blockCirculantFreq (gueTensorOfCoords g) k = gaussianEnsemble 2 m (g k) := by
  set B : Fin p → Matrix (Fin m) (Fin m) ℂ := fun r ↦ gaussianEnsemble 2 m (g r)
  have hsp_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p))).ne'
  have hcol0 : ∀ (d : Fin p) (a c : Fin m), gueTensorOfCoords g d a c =
      (Real.sqrt p : ℂ)⁻¹ * ∑ r : Fin p, (posDFTMatrix p)ᴴ d r * B r a c := fun d a c ↦ by
    rw [gueTensorOfCoords_def, bcircInv_apply, kronDFT_def, conjTranspose_kronecker,
      conjTranspose_one, mul_kronecker_one_apply]
    simp_rw [kronecker_one_mul_apply, blockDiagRect_apply]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, posDFTMatrix_apply, Fin.val_zero, Nat.cast_zero, mul_zero,
        zero_div, Complex.exp_zero, mul_one]; ring
    · exact fun l _ hlr ↦ by simp [hlr]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  ext a c; rw [blockCirculantFreq_apply_eq_sqrt_mul_posDFTMatrix_mulVec, mulVec, dotProduct]
  simp_rw [hcol0 _ a c, ← mul_assoc]
  have hsum : ∑ d : Fin p, posDFTMatrix p k d * (Real.sqrt p : ℂ)⁻¹ *
      (∑ r : Fin p, (posDFTMatrix p)ᴴ d r * B r a c) = (Real.sqrt p : ℂ)⁻¹ * B k a c := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ r : Fin p, ∑ d : Fin p, posDFTMatrix p k d * (Real.sqrt p : ℂ)⁻¹ *
          ((posDFTMatrix p)ᴴ d r * B r a c) =
        (Real.sqrt p : ℂ)⁻¹ * ((posDFTMatrix p * (posDFTMatrix p)ᴴ) k r * B r a c) := fun r ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    simp_rw [hinner, posDFTMatrix_mul_conjTranspose_self p, Matrix.one_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · exact fun r _ hrk ↦ by simp [Ne.symm hrk]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  rw [hsum, ← mul_assoc, mul_inv_cancel₀ hsp_ne, one_mul]

/-- `bcirc (gueTensorOfCoords g)` equals the inverse Kronecker DFT block-diagonal matrix. -/
theorem bcirc_gueTensorOfCoords {m p : ℕ} [NeZero p] (g : Fin p → Fin m × Fin m → ℝ) :
    bcirc (gueTensorOfCoords g) = (kronDFT p m)ᴴ *
      Matrix.blockDiagRect (fun k : Fin p ↦ gaussianEnsemble 2 m (g k)) * kronDFT p m := by
  rw [bcirc_eq_conjTranspose_kronDFT_mul_blockDiagRect (gueTensorOfCoords g),
    funext (blockCirculantFreq_gueTensorOfCoords g)]

/-- Every `gueTensorOfCoords g` is a Hermitian T-product tensor. -/
theorem isHermitian_gueTensorOfCoords {m p : ℕ} [NeZero p] (g : Fin p → Fin m × Fin m → ℝ) :
    IsHermitian (gueTensorOfCoords g) := by
  rw [isHermitian_iff_bcirc, bcirc_gueTensorOfCoords]
  change ((kronDFT p m)ᴴ *
    blockDiagRect (fun k : Fin p ↦ gaussianEnsemble 2 m (g k)) * kronDFT p m)ᴴ = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    blockDiagRect_conjTranspose, show (fun k : Fin p ↦ (gaussianEnsemble 2 m (g k))ᴴ) =
      fun k : Fin p ↦ gaussianEnsemble 2 m (g k) from
      funext fun k ↦ (isHermitian_gaussianEnsemble 2 m (g k)).eq, Matrix.mul_assoc]

/-- `gueTensorOfCoords` is measurable on `Fin p → Fin m × Fin m → ℝ`. -/
theorem measurable_gueTensorOfCoords {m p : ℕ} [NeZero p] :
    Measurable (gueTensorOfCoords (m := m) (p := p)) := by
  refine measurable_pi_iff.mpr fun d ↦ Matrix.measurable_iff.mpr fun a b ↦ ?_
  simp only [gueTensorOfCoords_def, bcircInv_apply, kronDFT_def, conjTranspose_kronecker,
    conjTranspose_one, mul_kronecker_one_apply, kronecker_one_mul_apply, blockDiagRect_apply]
  refine Finset.measurable_sum Finset.univ fun r _ ↦ Measurable.mul ?_ measurable_const
  refine Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul ?_
  split_ifs
  · exact (measurable_gaussianEnsemble_two_apply m a b).comp (measurable_pi_apply l)
  · exact measurable_const

/-- **Canonical Inhabitation Theorem**: under `p` independent copies of
`ProbabilityTheory.gaussianMatrixMeasure m`, `gueTensorOfCoords` satisfies `IsGUETensorEnsemble`. -/
theorem isGUETensorEnsemble_gueTensorOfCoords {m p : ℕ} [NeZero m] [NeZero p] :
    IsGUETensorEnsemble
      (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianMatrixMeasure m)
      (gueTensorOfCoords (m := m) (p := p)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let P₀ := Measure.pi fun _ : Fin p ↦ gaussianMatrixMeasure m
  have hmp : ∀ k : Fin p, MeasurePreserving (fun g : Fin p → Fin m × Fin m → ℝ ↦ g k) P₀
      (gaussianMatrixMeasure m) := fun k ↦ measurePreserving_eval _ k
  have hscale : ∀ (k : Fin p) (q : Fin m × Fin m) (c : ℝ) (v : ℝ≥0), (c ^ 2 : ℝ) = (v : ℝ) →
      P₀.map (fun g ↦ c * g k q) = gaussianReal 0 v := fun k q c v hcv ↦
    map_mul_gaussianReal (u := 1) ((measurable_pi_apply q).comp (hmp k).measurable) c
      (by simpa using hcv) (by rw [← Measure.map_map (measurable_pi_apply q)
        (hmp k).measurable, (hmp k).map_eq, (hasLaw_eval_gaussianMatrixMeasure m q).map_eq])
  refine ⟨isHermitian_gueTensorOfCoords, measurable_gueTensorOfCoords,
    fun k ↦ ?_, fun k j ↦ ?_, fun k {j l} hjl ↦ ?_, fun k {j l} hjl ↦ ?_⟩
  · convert (iIndepFun_comp_measurePreserving (hmp k) measurable_pi_apply
      (iIndepFun_eval_gaussianMatrixMeasure m)).comp (fun q : Fin m × Fin m ↦ fun x : ℝ ↦
        (if q.1 = q.2 then (Real.sqrt (m : ℝ))⁻¹ else (Real.sqrt (m : ℝ))⁻¹ / Real.sqrt 2) * x)
      (fun _ ↦ measurable_const_mul _) using 1
    ext ⟨j, l⟩ g; simp only [blockCirculantFreq_gueTensorOfCoords, Function.comp_apply]
    rcases lt_trichotomy j l with hjl | rfl | hlj
    · rw [hermitianRealCoords_of_le _ hjl.le, re_gaussianEnsemble_two_of_lt (g k) hjl]
      simp [hjl.ne]
    · rw [hermitianRealCoords_of_le _ le_rfl, re_gaussianEnsemble_two_self (g k) j]; simp
    · rw [hermitianRealCoords_of_gt _ hlj, im_gaussianEnsemble_two_of_lt (g k) hlj]; simp [hlj.ne']
  · refine (congrArg P₀.map (funext fun g ↦ by
      rw [blockCirculantFreq_gueTensorOfCoords, re_gaussianEnsemble_two_self])).trans
      (hscale k (j, j) (Real.sqrt (m : ℝ))⁻¹ _ ?_)
    change ((Real.sqrt (m : ℝ))⁻¹) ^ 2 = 1 / (m : ℝ); rw [inv_pow, Real.sq_sqrt hm_pos.le, one_div]
  · refine (congrArg P₀.map (funext fun g ↦ by
      rw [blockCirculantFreq_gueTensorOfCoords, re_gaussianEnsemble_two_of_lt _ hjl])).trans
      (hscale k (j, l) ((Real.sqrt (m : ℝ))⁻¹ / Real.sqrt 2) _ ?_)
    change ((Real.sqrt (m : ℝ))⁻¹ / Real.sqrt 2) ^ 2 = 1 / (2 * (m : ℝ))
    rw [div_pow, inv_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt two_pos.le]; ring
  · refine (congrArg P₀.map (funext fun g ↦ by
      rw [blockCirculantFreq_gueTensorOfCoords, im_gaussianEnsemble_two_of_lt _ hjl])).trans
      (hscale k (l, j) ((Real.sqrt (m : ℝ))⁻¹ / Real.sqrt 2) _ ?_)
    change ((Real.sqrt (m : ℝ))⁻¹ / Real.sqrt 2) ^ 2 = 1 / (2 * (m : ℝ))
    rw [div_pow, inv_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt two_pos.le]; ring

/-- Non-vacuity witness: for every `m ≥ 1` and `p ≥ 1`, there exists a probability space carrying a
random Hermitian T-product tensor satisfying `IsGUETensorEnsemble`. -/
theorem exists_gueTensorEnsemble (m p : ℕ) [NeZero m] [NeZero p] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Tensor3D (Fin m) (Fin m) p ℂ), IsGUETensorEnsemble P X :=
  ⟨Fin p → Fin m × Fin m → ℝ, inferInstance, Measure.pi fun _ : Fin p ↦ gaussianMatrixMeasure m,
    inferInstance, gueTensorOfCoords, isGUETensorEnsemble_gueTensorOfCoords⟩

/-- Existence of a finite family `(X i)_{i : ι}` of mutually independent random GUE T-product
tensors on a common probability space for every `m ≥ 1` and `p ≥ 1`. -/
theorem exists_iIndepFun_gueTensorEnsemble.{u} (ι : Type u) [Finite ι] (m p : ℕ)
    [NeZero m] [NeZero p] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ι → Ω → Tensor3D (Fin m) (Fin m) p ℂ),
      (∀ i : ι, IsGUETensorEnsemble P (X i)) ∧ ProbabilityTheory.iIndepFun X P := by
  cases nonempty_fintype ι
  let P₁ := Measure.pi fun _ : Fin p ↦ gaussianMatrixMeasure m
  refine ⟨ι → Fin p → Fin m × Fin m → ℝ, inferInstance, Measure.pi fun _ : ι ↦ P₁, inferInstance,
    fun i ω ↦ gueTensorOfCoords (ω i), fun i ↦
      isGUETensorEnsemble_gueTensorOfCoords.comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ P₁) i), ?_⟩
  exact (iIndepFun_pi fun _ : ι ↦ aemeasurable_id).comp
    (fun _ ↦ gueTensorOfCoords) (fun _ ↦ measurable_gueTensorOfCoords)

private def hermitianSymmProj {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) :
    {M : Matrix (Fin m) (Fin m) ℂ // M.IsHermitian} :=
  ⟨(2⁻¹ : ℂ) • (B + Bᴴ), by
    ext i j; simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', star_inv₀, star_ofNat, star_add, star_star]; ring⟩

private lemma hermitianSymmProj_eq_self {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.IsHermitian) : (hermitianSymmProj B).1 = B := by
  ext i j; have h : Bᴴ i j = B i j := congrFun (congrFun hB.eq i) j
  simp only [hermitianSymmProj, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h]
  rw [show (2⁻¹ : ℂ) * (B i j + B i j) = ((2⁻¹ : ℂ) * 2) * B i j by ring]; norm_num

private def hermitianEigenvalue0 {m : ℕ} [NeZero m] (B : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  (hermitianSymmProj B).2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩

private lemma hermitianEigenvalue0_eq_of_isHermitian {m : ℕ} [NeZero m]
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian) :
    hermitianEigenvalue0 B = hB.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩ :=
  congrFun (eigenvalues₀_eq_of_eq (hermitianSymmProj B).2 hB (hermitianSymmProj_eq_self hB))
    ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩

/-- **Frequency-Block Largest-Eigenvalue Union Bound**: for `hX : IsGUETensorEnsemble P X` and
`ε > 0`, the probability that any of the `p` Fourier frequency blocks has largest eigenvalue at
least `2 + ε` is at most `p * gueTailC1 * exp (-gueTailC2 * m * ε ^ (3 / 2))`. -/
theorem IsGUETensorEnsemble.largest_eigenvalue_tail {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k : Fin p, 2 + ε ≤ (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩} ≤
      (p : ℝ) * gueTailC1 * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩
  have hsub : Measurable (hermitianSymmProj (m := m)) := by
    refine Measurable.subtype_mk (Matrix.measurable_iff.mpr fun i j ↦ ?_)
    simp only [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul]
    exact measurable_const.mul ((Matrix.measurable_iff.mp measurable_id i j).add
      (continuous_star.measurable.comp (Matrix.measurable_iff.mp measurable_id j i)))
  have hmeas_ev : Measurable (hermitianEigenvalue0 (m := m)) := by
    change Measurable (fun B ↦ (hermitianSymmProj B).2.eigenvalues₀ i₀)
    exact (measurable_pi_apply i₀).comp (Matrix.measurable_eigenvalues₀.comp hsub)
  let S : Set (Matrix (Fin m) (Fin m) ℂ) := hermitianEigenvalue0 ⁻¹' Set.Ici (2 + ε)
  have hS_meas : MeasurableSet S := measurableSet_Ici.preimage hmeas_ev
  have hblock : ∀ k : Fin p,
      P.real {ω | 2 + ε ≤ (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀ i₀} ≤
        gueTailC1 * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := fun k ↦ by
    have hset : {ω | 2 + ε ≤ (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀ i₀} =
        (fun ω ↦ blockCirculantFreq (X ω) k) ⁻¹' S := by
      ext ω; change (2 + ε ≤ _) ↔ (2 + ε ≤ hermitianEigenvalue0 _)
      rw [hermitianEigenvalue0_eq_of_isHermitian (hX.isHermitian_blockCirculantFreq ω k)]
    have hprob_eq : P.real ((fun ω ↦ blockCirculantFreq (X ω) k) ⁻¹' S) =
        (gaussianMatrixMeasure m).real
          {g | 2 + ε ≤ (isHermitian_gaussianEnsemble 2 m g).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩} := by
      simp only [Measure.real]
      rw [← Measure.map_apply (hX.measurable_blockCirculantFreq k) hS_meas,
        hX.map_blockCirculantFreq_eq_gaussianEnsemble k,
        Measure.map_apply (measurable_gaussianEnsemble_two m) hS_meas]
      congr 2; ext g; change (2 + ε ≤ hermitianEigenvalue0 _) ↔ (2 + ε ≤ _)
      rw [hermitianEigenvalue0_eq_of_isHermitian (isHermitian_gaussianEnsemble 2 m g)]
    rw [hset, hprob_eq]; exact gue_largest_eigenvalue_tail hm hε
  rw [show {ω | ∃ k : Fin p, 2 + ε ≤ (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀ i₀} =
      ⋃ k : Fin p, {ω | 2 + ε ≤ (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀ i₀} by
    ext ω; simp]
  exact (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun k _ ↦ hblock k).trans_eq (by simp [mul_assoc]))

/-- Strict-inequality frequency-block largest-eigenvalue union bound. -/
theorem IsGUETensorEnsemble.largest_eigenvalue_tail_lt {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k : Fin p, 2 + ε < (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩} ≤
      (p : ℝ) * gueTailC1 * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := by
  refine (measureReal_mono ?_).trans (hX.largest_eigenvalue_tail hε)
  rintro ω ⟨k, hk⟩; exact ⟨k, le_of_lt hk⟩

/-- Non-strict frequency-block operator-norm union bound
`P(∃ k, 2 + ε ≤ ‖X_freq k‖) ≤ (2 * p * gueTailC1) * exp (-gueTailC2 * m * ε ^ (3 / 2))`. -/
theorem IsGUETensorEnsemble.largest_singularValue_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k : Fin p, 2 + ε ≤ ‖Matrix.blockCirculantFreq (X ω) k‖} ≤
      (2 * (p : ℝ) * gueTailC1) * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos m⟩
  let Epos := {ω | ∃ k : Fin p, 2 + ε ≤ (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀ i₀}
  let Eneg := {ω | ∃ k : Fin p, 2 + ε ≤ (hX.neg.isHermitian_blockCirculantFreq ω k).eigenvalues₀ i₀}
  have hsub : {ω | ∃ k : Fin p, 2 + ε ≤ ‖blockCirculantFreq (X ω) k‖} ⊆ Epos ∪ Eneg := by
    rintro ω ⟨k, hk⟩
    rcases le_eigenvalues₀_or_neg_of_le_norm hm (hX.isHermitian_blockCirculantFreq ω k) hk with
      h1 | h2
    · exact Or.inl ⟨k, h1⟩
    · right; refine ⟨k, ?_⟩
      rwa [eigenvalues₀_eq_of_eq _ _ (blockCirculantFreq_neg_tensor (X ω) k)]
  calc P.real {ω | ∃ k : Fin p, 2 + ε ≤ ‖blockCirculantFreq (X ω) k‖}
      ≤ P.real Epos + P.real Eneg := (measureReal_mono hsub).trans (measureReal_union_le Epos Eneg)
    _ ≤ (p : ℝ) * gueTailC1 * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) +
          (p : ℝ) * gueTailC1 * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) :=
        add_le_add (hX.largest_eigenvalue_tail hε) (hX.neg.largest_eigenvalue_tail hε)
    _ = (2 * (p : ℝ) * gueTailC1) * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := by ring

/-- **Frequency-Block Largest-Singular-Value Union Bound**: for `hX : IsGUETensorEnsemble P X` and
`ε > 0`, the probability that any of the `p` Fourier frequency blocks has Euclidean operator norm
strictly exceeding `2 + ε` is at most `(2 * p * gueTailC1) * exp (-gueTailC2 * m * ε ^ (3 / 2))`. -/
theorem IsGUETensorEnsemble.largest_singularValue_tail {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k : Fin p, 2 + ε < ‖Matrix.blockCirculantFreq (X ω) k‖} ≤
      (2 * (p : ℝ) * gueTailC1) * Real.exp (-gueTailC2 * (m : ℝ) * ε ^ ((3 : ℝ) / 2)) := by
  refine (measureReal_mono ?_).trans (hX.largest_singularValue_tail_le hε)
  rintro ω ⟨k, hk⟩; exact ⟨k, le_of_lt hk⟩

end Papers.arxiv_2109_10880
