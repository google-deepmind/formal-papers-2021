module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08766.GaussianWitnessHelpers

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Witness Evaluators for Correlated-Noise and Lattice KPZ Path Integrals

Reusable evaluation and admissibility lemmas for finite-dimensional Gaussian Berezin–Lebesgue
witnesses:

1. `fin3_η'_coercive`, `fin3_witness_eval_ne_zero`, `fin3_witness_k_affine_int`, and
   `fin3_witness_adj_hibp`: $K = 3$ correlated-noise witness helpers.
2. `integrable_mul_cexp_diag`, `integral_mul_cexp_diag_of_ne`: diagonal Gaussian quadratic
   integrability and off-diagonal vanishing on `Fin K → ℝ`.
3. `matCLM`, `matCLM_coercive`, `linearInv_poly_cexp_int_and_eq`, and
   `linearInv_quad_form_ne_zero`: Jacobian change-of-variables evaluator for arbitrary
   invertible matrices `M` with explicit inverse `Minv` on `Fin K → ℝ`.
-/

public section

open scoped Matrix
open MeasureTheory Superalgebra

namespace Papers.arxiv_2101_08766

section WitnessEvaluators

theorem fin3_η'_coercive (h : Fin 3 → ℝ) :
    let u0 := h 0 + h 1; let v0 := h 0 + 3 * h 1 + 2 * h 2; let w0 := 2 * h 0 + 3 * h 2
    (1 / 40 : ℝ) * ∑ p : Fin 3, (h p) ^ 2 ≤ u0 ^ 2 / 8 + (v0 / 2) ^ 2 / 6 + w0 ^ 2 / 4 := by
  intro u0 v0 w0
  have h0 : 100 * (h 0) ^ 2 ≤ 37 * (3 * u0 ^ 2 + v0 ^ 2 + 6 * w0 ^ 2) := by
    have : 10 * h 0 = 9 * u0 - 3 * v0 + 2 * w0 := by dsimp [u0, v0, w0]; ring
    nlinarith [sq_nonneg (u0 + v0), sq_nonneg (u0 - 9 * w0), sq_nonneg (v0 + 6 * w0)]
  have h1 : 100 * (h 1) ^ 2 ≤ 10 * (3 * u0 ^ 2 + v0 ^ 2 + 6 * w0 ^ 2) := by
    have : 10 * h 1 = u0 + 3 * v0 - 2 * w0 := by dsimp [u0, v0, w0]; ring
    nlinarith [sq_nonneg (v0 - 3 * u0 + 6 * w0), sq_nonneg (u0 + w0)]
  have h2 : 100 * (h 2) ^ 2 ≤ 17 * (3 * u0 ^ 2 + v0 ^ 2 + 6 * w0 ^ 2) := by
    have : 10 * h 2 = -6 * u0 + 2 * v0 + 2 * w0 := by dsimp [u0, v0, w0]; ring
    nlinarith [sq_nonneg (u0 + v0), sq_nonneg (u0 + 4 * w0), sq_nonneg (v0 - 4 * w0)]
  rw [Fin.sum_univ_three, show (v0 / 2) ^ 2 / 6 = v0 ^ 2 / 24 by ring]
  linarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]

theorem fin3_witness_eval_ne_zero (γ α β : ℂ) (hres : γ + 2 * (β - 7 / 5 * α) ≠ 0) :
    let η' : (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun h ↦ ![h 0 + h 1, (h 0 + 3 * h 1 + 2 * h 2) / 2, 2 * h 0 + 3 * h 2]
    let d' : Fin 3 → ℝ := ![2, 3 / 2, 1]
    (∫ h : Fin 3 → ℝ, (γ + α * (h 0 : ℂ) * (h 2 : ℂ) + β * (h 2 : ℂ) ^ 2) *
      Complex.exp (-∑ p : Fin 3, (η' h p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ)))) ≠ 0 := by
  intro η' d'
  have hd' : ∀ p : Fin 3, (0 : ℝ) < d' p := fun p ↦ by fin_cases p <;> norm_num [d']
  let b₃ : Fin 3 → ℝ := ![25 / 24, 1 / 2, 1 / 4]
  have hb₃ : ∀ p : Fin 3, (0 : ℝ) < b₃ p := fun p ↦ by fin_cases p <;> norm_num [b₃]
  let S₁ (v : Fin 3 → ℝ) : Fin 3 → ℝ := Function.update v 1 (v 1 - (v 0 + v 2) / 2)
  let S₀ (v : Fin 3 → ℝ) : Fin 3 → ℝ := Function.update v 0 (v 0 - (7 / 5) * v 2)
  have hS₁_exp (v : Fin 3 → ℝ) : (∑ p : Fin 3, (η' (S₁ v) p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ))) =
      (((25 / 24 : ℝ) * (v 0 + 7 / 5 * v 2) ^ 2 + (1 / 2 : ℝ) * v 1 ^ 2 +
        (1 / 4 : ℝ) * v 2 ^ 2 : ℝ) : ℂ) := by
    rw [Fin.sum_univ_three]
    simp only [η', d', S₁, Fin.isValue, Matrix.cons_val_zero,
      Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
    push_cast; ring
  have hS₀_exp (h : Fin 3 → ℝ) :
      (∑ p : Fin 3, (η' (S₁ (S₀ h)) p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ))) =
        ∑ p : Fin 3, (b₃ p : ℂ) * (h p : ℂ) ^ 2 := by
    rw [hS₁_exp, Fin.sum_univ_three]
    simp only [b₃, S₀, Fin.isValue, Matrix.cons_val_zero,
      Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    push_cast; ring
  have hη'_lb (h : Fin 3 → ℝ) :
      (1 / 40 : ℝ) * ∑ p, (h p) ^ 2 ≤ ∑ p, (η' h p) ^ 2 / (4 * 1 * d' p) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hc := fin3_η'_coercive h
    rw [Fin.sum_univ_three] at hc
    refine hc.trans_eq ?_
    simp [η', d']
    ring
  have hsum_nn (h : Fin 3 → ℝ) : 0 ≤ ∑ p : Fin 3, (h p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg (h p)
  have hg_bd (h : Fin 3 → ℝ) : ‖γ + α * (h 0 : ℂ) * (h 2 : ℂ) + β * (h 2 : ℂ) ^ 2‖ ≤
      (‖γ‖ + ‖α‖ + ‖β‖) * (1 + ∑ p : Fin 3, (h p) ^ 2) := by
    have h02 : |h 0| * |h 2| ≤ ∑ p, (h p) ^ 2 := by
      rw [Fin.sum_univ_three]
      nlinarith [sq_abs (h 0), sq_abs (h 2), sq_nonneg (|h 0| - |h 2|), sq_nonneg (h 1)]
    have h22 : (h 2) ^ 2 ≤ ∑ p, (h p) ^ 2 :=
      Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ 2)
    have hna := norm_add_le (γ + α * (h 0 : ℂ) * (h 2 : ℂ)) (β * (h 2 : ℂ) ^ 2)
    have hnb := norm_add_le γ (α * (h 0 : ℂ) * (h 2 : ℂ))
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hna hnb
    rw [mul_assoc (α : ℂ)] at hna hnb ⊢
    have h1 : ‖γ‖ ≤ ‖γ‖ * (1 + ∑ p, (h p) ^ 2) :=
      le_mul_of_one_le_right (norm_nonneg γ) (by linarith [hsum_nn h])
    have h2 : ‖α‖ * (|h 0| * |h 2|) ≤ ‖α‖ * (1 + ∑ p, (h p) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg α)
    have h3 : ‖β‖ * (h 2) ^ 2 ≤ ‖β‖ * (1 + ∑ p, (h p) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg β)
    linarith [mul_assoc ‖α‖ (|h 0|) (|h 2|)]
  have hint0 : Integrable (fun h : Fin 3 → ℝ ↦ (γ + α * (h 0 : ℂ) * (h 2 : ℂ) + β * (h 2 : ℂ) ^ 2) *
      Complex.exp (-∑ p : Fin 3, (η' h p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ)))) :=
    poly_cexp_quad_int hd' one_pos η' (by fun_prop) (by norm_num : (0 : ℝ) < 1 / 40) hη'_lb
      (by fun_prop) hg_bd
  have hS₁_eq : (∫ v : Fin 3 → ℝ, (γ + α * (v 0 : ℂ) * (v 2 : ℂ) + β * (v 2 : ℂ) ^ 2) *
        Complex.exp (-∑ p : Fin 3, (η' (S₁ v) p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ)))) =
      ∫ h : Fin 3 → ℝ, (γ + α * (h 0 : ℂ) * (h 2 : ℂ) + β * (h 2 : ℂ) ^ 2) *
        Complex.exp (-∑ p : Fin 3, (η' h p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ))) := by
    have hsh := fin3_shear1_integral_eq (c := fun v ↦ -(v 0 + v 2) / 2)
      (fun v w h0 h2 ↦ by rw [h0, h2]) (by fun_prop) hint0
    refine Eq.trans ?_ hsh; congr 1; ext v
    simp only [S₁, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), sub_eq_add_neg]; ring_nf
  have hint1 : Integrable (fun v : Fin 3 → ℝ ↦ (γ + α * (v 0 : ℂ) * (v 2 : ℂ) + β * (v 2 : ℂ) ^ 2) *
      Complex.exp (-∑ p : Fin 3, (η' (S₁ v) p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ)))) := by
    simp_rw [hS₁_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    refine integrable_quad_cexp_fin (b := 1 / 40) (by norm_num) (by fun_prop) (‖γ‖ + ‖α‖ + ‖β‖)
      fun v ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : (25 / 24 : ℝ) * (v 0 + 7 / 5 * v 2) ^ 2 + (1 / 2 : ℝ) * v 1 ^ 2 +
        (1 / 4 : ℝ) * v 2 ^ 2 ≥ (1 / 40 : ℝ) * ∑ p : Fin 3, (v p) ^ 2 := by
      rw [Fin.sum_univ_three]
      nlinarith [sq_nonneg (5 * v 0 + 7 * v 2), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact mul_le_mul (hg_bd v) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)
  have hS₀_eq := shear0_integral_eq (n := 2) (c := fun t ↦ -(7 / 5) * t 1) (by fun_prop) hint1
  have hS₀_val : (∫ h : Fin 3 → ℝ, (γ + α * (h 0 : ℂ) * (h 2 : ℂ) + β * (h 2 : ℂ) ^ 2) *
      Complex.exp (-∑ p : Fin 3, (η' h p : ℂ) ^ 2 / (4 * 1 * (d' p : ℂ)))) =
      ∫ h : Fin 3 → ℝ, (γ + α * (h 0 : ℂ) * (h 2 : ℂ) + (β - 7 / 5 * α) * (h 2 : ℂ) ^ 2) *
        Complex.exp (-∑ p : Fin 3, (b₃ p : ℂ) * (h p : ℂ) ^ 2) := by
    rw [← hS₁_eq, ← hS₀_eq]
    refine congrArg (fun g : (Fin 3 → ℝ) → ℂ ↦ ∫ h : Fin 3 → ℝ, g h) (funext fun h ↦ ?_)
    have hcb : (Function.update h 0 (h 0 + -(7 / 5) * Fin.tail h 1)) = S₀ h := by
      ext i; fin_cases i <;> simp [S₀, Fin.tail]; ring
    rw [hcb, hS₀_exp]
    simp only [S₀, Function.update_self, Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    push_cast; ring
  have hint_b3 (p : (Fin 3 → ℝ) → ℂ) (hp : Continuous p) (C : ℝ)
      (hbd : ∀ h, ‖p h‖ ≤ C * (1 + ∑ q, (h q) ^ 2)) :
      Integrable (fun h : Fin 3 → ℝ ↦ p h * Complex.exp (-∑ q, (b₃ q : ℂ) * (h q : ℂ) ^ 2)) := by
    simp_rw [show ∀ h : Fin 3 → ℝ, (∑ q, (b₃ q : ℂ) * (h q : ℂ) ^ 2) =
      ∑ q, (h q : ℂ) ^ 2 * (b₃ q : ℂ) from fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine integrable_quad_cexp_fin (b := 1 / 4) (by norm_num)
      ((hp.mul (by fun_prop)).aestronglyMeasurable) (max C 0) fun h ↦ ?_
    have hq : (∑ q : Fin 3, (h q) ^ 2 * b₃ q) ≥ (1 / 4 : ℝ) * ∑ q : Fin 3, (h q) ^ 2 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [b₃]
      nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_sum]
    have hre : (∑ q : Fin 3, ((h q : ℂ) ^ 2 * (b₃ q : ℂ)).re) = ∑ q : Fin 3, (h q) ^ 2 * b₃ q :=
      Finset.sum_congr rfl fun q _ ↦ by simp [← Complex.ofReal_pow]
    rw [hre]
    exact mul_le_mul ((hbd h).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (by linarith [hsum_nn h]))) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)
  have hint_c := hint_b3 (fun _ ↦ 1) continuous_const 1 fun h ↦ by
    rw [norm_one, one_mul]; linarith [hsum_nn h]
  have hint_o := hint_b3 (fun h ↦ (h 0 : ℂ) * (h 2 : ℂ)) (by fun_prop) 1 fun h ↦ by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      one_mul, Fin.sum_univ_three]
    nlinarith [sq_abs (h 0), sq_abs (h 2), sq_nonneg (|h 0| - |h 2|), sq_nonneg (h 1)]
  have hint_s := hint_b3 (fun h ↦ (h 2 : ℂ) ^ 2) (by fun_prop) 1 fun h ↦ by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_mul]
    linarith [Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ (2 : Fin 3))]
  have hodd : (∫ h : Fin 3 → ℝ, (h 0 : ℂ) * (h 2 : ℂ) *
      Complex.exp (-∑ p : Fin 3, (b₃ p : ℂ) * (h p : ℂ) ^ 2)) = 0 := by
    have hneg := fin3_neg0_integral_eq hint_o
    have hflip : (fun h : Fin 3 → ℝ ↦ ((Function.update h 0 (-h 0) 0 : ℝ) : ℂ) *
        ((Function.update h 0 (-h 0) 2 : ℝ) : ℂ) * Complex.exp (-∑ p, (b₃ p : ℂ) *
          ((Function.update h 0 (-h 0) p : ℝ) : ℂ) ^ 2)) = fun h ↦ -((h 0 : ℂ) * (h 2 : ℂ) *
            Complex.exp (-∑ p, (b₃ p : ℂ) * (h p : ℂ) ^ 2)) := by
      funext h
      simp only [Fin.sum_univ_three, Function.update_self,
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
      push_cast; ring_nf
    rw [hflip, integral_neg] at hneg
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination -hneg)
  have hgauss : (∫ h : Fin 3 → ℝ, Complex.exp (-∑ p : Fin 3, (b₃ p : ℂ) * (h p : ℂ) ^ 2)) ≠ 0 := by
    rw [show (∫ h : Fin 3 → ℝ, Complex.exp (-∑ p, (b₃ p : ℂ) * (h p : ℂ) ^ 2)) = ∫ v : Fin 3 → ℝ,
        Complex.exp (-∑ i, (b₃ i : ℂ) * (v i : ℂ) ^ 2 + ∑ i, (0 : Fin 3 → ℂ) i * (v i : ℂ)) by simp,
      GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun i : Fin 3 ↦ (b₃ i : ℂ))
        (fun i ↦ by fin_cases i <;> norm_num [b₃]) 0]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simp only [Pi.zero_apply, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div,
      Complex.exp_zero, mul_one]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr (hb₃ i).ne')))
  have hsplit : (∫ h : Fin 3 → ℝ,
        (γ + α * (h 0 : ℂ) * (h 2 : ℂ) + (β - 7 / 5 * α) * (h 2 : ℂ) ^ 2) *
          Complex.exp (-∑ p : Fin 3, (b₃ p : ℂ) * (h p : ℂ) ^ 2)) =
      (γ + 2 * (β - 7 / 5 * α)) *
        ∫ h : Fin 3 → ℝ, Complex.exp (-∑ p : Fin 3, (b₃ p : ℂ) * (h p : ℂ) ^ 2) := by
    have heq : (fun h : Fin 3 → ℝ ↦ (γ + α * (h 0 : ℂ) * (h 2 : ℂ) +
        (β - 7 / 5 * α) * (h 2 : ℂ) ^ 2) * Complex.exp (-∑ p, (b₃ p : ℂ) * (h p : ℂ) ^ 2)) =
        fun h ↦ (γ * (1 * Complex.exp (-∑ p, (b₃ p : ℂ) * (h p : ℂ) ^ 2)) +
          α * ((h 0 : ℂ) * (h 2 : ℂ) * Complex.exp (-∑ p, (b₃ p : ℂ) * (h p : ℂ) ^ 2))) +
          (β - 7 / 5 * α) * ((h 2 : ℂ) ^ 2 * Complex.exp (-∑ p, (b₃ p : ℂ) * (h p : ℂ) ^ 2)) :=
      funext fun h ↦ by ring
    rw [heq, integral_add ((hint_c.const_mul _).fun_add (hint_o.const_mul _)) (hint_s.const_mul _),
      integral_add (hint_c.const_mul _) (hint_o.const_mul _)]
    simp_rw [integral_const_mul]
    rw [hodd, integral_sq_mul_cexp_diag hb₃ 2]
    simp only [one_mul]; rw [show (2 * (b₃ 2 : ℂ))⁻¹ = 2 by norm_num [b₃]]; ring
  rw [hS₀_val, hsplit]; exact mul_ne_zero hres hgauss

theorem fin3_witness_k_affine_int (a b₀ b₁ b₂ : (Fin 3 → ℝ) → ℂ)
    (_ha_c : Continuous a) (_hb₀_c : Continuous b₀) (_hb₁_c : Continuous b₁)
    (_hb₂_c : Continuous b₂) {Ca Cb : ℝ} (ha_bd : ∀ h, ‖a h‖ ≤ Ca * (1 + ∑ p : Fin 3, (h p) ^ 2))
    (hb_bd : ∀ h, ‖b₀ h‖ + ‖b₁ h‖ + ‖b₂ h‖ ≤ Cb * (1 + ∑ p : Fin 3, |h p|)) :
    let η : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 1, h 0 + 2 * h 1 + h 2, 2 * h 0 + 3 * h 2]
    (∀ h, Integrable (fun k : Fin 3 → ℝ ↦
      (a h + (b₀ h * (k 0 : ℂ) + b₁ h * (k 1 : ℂ) + b₂ h * (k 2 : ℂ))) *
        Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h k))) ∧
    Integrable (fun h : Fin 3 → ℝ ↦ ∫ k : Fin 3 → ℝ,
      (a h + (b₀ h * (k 0 : ℂ) + b₁ h * (k 1 : ℂ) + b₂ h * (k 2 : ℂ))) *
        Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h k)) := by
  intro η
  refine ⟨fun h ↦ fin3_poly_cexp_k_int η h (a h) (b₀ h) (b₁ h) (b₂ h), ?_⟩
  simp_rw [fin3_k_affine_int η _ (a _) (b₀ _) (b₁ _) (b₂ _)]
  let d' : Fin 3 → ℝ := ![2, 3 / 2, 1]
  let η' : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v ↦ ![η v 0, η v 1 - η v 0 / 2, η v 2]
  have hd' : ∀ p : Fin 3, (0 : ℝ) < d' p := fun p ↦ by fin_cases p <;> norm_num [d']
  have hη'_lb (h : Fin 3 → ℝ) :
      (1 / 40 : ℝ) * ∑ p, (h p) ^ 2 ≤ ∑ p, (η' h p) ^ 2 / (4 * 1 * d' p) := by
    have he := fin3_η'_coercive h
    rw [Fin.sum_univ_three] at he
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    refine he.trans_eq ?_
    simp [η', η, d']
    ring
  let c₃ := ∏ p : Fin 3, (Real.pi / (1 * (d' p : ℂ))) ^ (1 / 2 : ℂ)
  have hsum_nn (h : Fin 3 → ℝ) : 0 ≤ ∑ p : Fin 3, (h p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg (h p)
  refine poly_cexp_quad_int hd' one_pos η' (by fun_prop) (by norm_num : (0 : ℝ) < 1 / 40) hη'_lb
    (by fun_prop) (C := ‖c₃‖ * (max Ca 0 + 18 * max Cb 0 + 1)) fun h ↦ ?_
  have hη'_bd (j : Fin 3) : |η' h j| ≤ 3 * (1 + ∑ p : Fin 3, |h p|) := by
    have hs : ∑ p : Fin 3, |h p| = |h 0| + |h 1| + |h 2| := by rw [Fin.sum_univ_three]
    rw [hs]
    have hj : η' h 0 = h 0 + h 1 ∧ η' h 1 = (h 0 + 3 * h 1 + 2 * h 2) / 2 ∧
        η' h 2 = 2 * h 0 + 3 * h 2 := by
      refine ⟨by simp [η', η], ?_, by simp [η', η]⟩
      simp [η', η]; ring
    fin_cases j
    · dsimp; rw [hj.1, abs_le]; constructor <;> linarith [neg_abs_le (h 0), neg_abs_le (h 1),
        le_abs_self (h 0), le_abs_self (h 1), abs_nonneg (h 0), abs_nonneg (h 1), abs_nonneg (h 2)]
    · dsimp; rw [hj.2.1, abs_le]; constructor <;> linarith [neg_abs_le (h 0), neg_abs_le (h 1),
        neg_abs_le (h 2), le_abs_self (h 0), le_abs_self (h 1), le_abs_self (h 2)]
    · dsimp; rw [hj.2.2, abs_le]; constructor <;> linarith [neg_abs_le (h 0), neg_abs_le (h 2),
        le_abs_self (h 0), le_abs_self (h 2), abs_nonneg (h 1)]
  have hsq : (1 + ∑ p : Fin 3, |h p|) ^ 2 ≤ 4 * (1 + ∑ p : Fin 3, (h p) ^ 2) := by
    have hs := sum_abs_sq_le_card h; norm_num at hs
    nlinarith [hs, sq_nonneg (3 - ∑ p : Fin 3, |h p|)]
  have hlin : ‖a h - Complex.I / 2 * (b₀ h * (η' h 0 : ℂ) / 2 +
      (b₁ h - b₀ h / 2) * (η' h 1 : ℂ) / (3 / 2 : ℂ) + b₂ h * (η' h 2 : ℂ))‖ ≤
      max Ca 0 * (1 + ∑ p, (h p) ^ 2) + 18 * max Cb 0 * (1 + ∑ p, (h p) ^ 2) := by
    have ha' : ‖a h‖ ≤ max Ca 0 * (1 + ∑ p, (h p) ^ 2) :=
      (ha_bd h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hsum_nn h]))
    have hsum_abs : 0 ≤ ∑ p : Fin 3, |h p| := Finset.sum_nonneg fun p _ ↦ abs_nonneg (h p)
    have hb' : ‖b₀ h‖ + ‖b₁ h‖ + ‖b₂ h‖ ≤ max Cb 0 * (1 + ∑ p, |h p|) :=
      (hb_bd h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have hI2 : ‖Complex.I / 2‖ = 1 / 2 := by simp
    have hsum := norm_sub_le (a h) (Complex.I / 2 * (b₀ h * (η' h 0 : ℂ) / 2 +
      (b₁ h - b₀ h / 2) * (η' h 1 : ℂ) / (3 / 2 : ℂ) + b₂ h * (η' h 2 : ℂ)))
    rw [norm_mul, hI2] at hsum
    have hbr : ‖b₀ h * (η' h 0 : ℂ) / 2 + (b₁ h - b₀ h / 2) * (η' h 1 : ℂ) / (3 / 2 : ℂ) +
        b₂ h * (η' h 2 : ℂ)‖ ≤ ‖b₀ h‖ * |η' h 0| + (‖b₁ h‖ + ‖b₀ h‖) * |η' h 1| +
        ‖b₂ h‖ * |η' h 2| := by
      have h1 := norm_add_le (b₀ h * (η' h 0 : ℂ) / 2 +
        (b₁ h - b₀ h / 2) * (η' h 1 : ℂ) / (3 / 2 : ℂ)) (b₂ h * (η' h 2 : ℂ))
      have h2 := norm_add_le (b₀ h * (η' h 0 : ℂ) / 2)
        ((b₁ h - b₀ h / 2) * (η' h 1 : ℂ) / (3 / 2 : ℂ))
      have h3 : ‖b₁ h - b₀ h / 2‖ ≤ ‖b₁ h‖ + ‖b₀ h‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1 h2
      have hd2 : ‖b₀ h‖ * |η' h 0| / ‖(2 : ℂ)‖ ≤ ‖b₀ h‖ * |η' h 0| := by
        rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        exact div_le_self (by positivity) (by norm_num)
      have hd3 : ‖b₁ h - b₀ h / 2‖ * |η' h 1| / (‖(3 : ℂ)‖ / ‖(2 : ℂ)‖) ≤
          (‖b₁ h‖ + ‖b₀ h‖) * |η' h 1| := by
        rw [show ‖(3 : ℂ)‖ / ‖(2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num]
        exact (div_le_self (by positivity) (by norm_num)).trans
          (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
      linarith
    have hprod : ‖b₀ h‖ * |η' h 0| + (‖b₁ h‖ + ‖b₀ h‖) * |η' h 1| + ‖b₂ h‖ * |η' h 2| ≤
        (2 * (‖b₀ h‖ + ‖b₁ h‖ + ‖b₂ h‖)) * (3 * (1 + ∑ p, |h p|)) := by
      have hnn0 : 0 ≤ ‖b₀ h‖ := norm_nonneg _; have hnn1 : 0 ≤ ‖b₁ h‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖b₂ h‖ := norm_nonneg _
      have ha0 : 0 ≤ |η' h 0| := abs_nonneg _; have ha1 : 0 ≤ |η' h 1| := abs_nonneg _
      have ha2 : 0 ≤ |η' h 2| := abs_nonneg _
      nlinarith [hη'_bd 0, hη'_bd 1, hη'_bd 2]
    have hcb0 : 0 ≤ max Cb 0 := le_max_right _ _
    have hca0 : 0 ≤ max Ca 0 := le_max_right _ _
    have hmul_b : (2 * (‖b₀ h‖ + ‖b₁ h‖ + ‖b₂ h‖)) * (3 * (1 + ∑ p, |h p|)) ≤
        6 * max Cb 0 * (1 + ∑ p, |h p|) ^ 2 := by
      have : ‖b₀ h‖ + ‖b₁ h‖ + ‖b₂ h‖ ≤ max Cb 0 * (1 + ∑ p, |h p|) := hb'
      nlinarith
    nlinarith [hsum_nn h]
  rw [norm_mul, show ‖c₃‖ = ‖c₃‖ from rfl]
  refine (mul_le_mul_of_nonneg_left hlin (norm_nonneg c₃)).trans ?_
  nlinarith [norm_nonneg c₃, hsum_nn h]

theorem fin3_witness_adj_hibp
    (u gradH : (Fin 3 → ℝ) → Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : ∀ h, corrAdjSusyMat 3 fin3CorrD u gradH h = B)
    (hsum0 : ∀ h, (∑ p : Fin 3, (u h p : ℂ) * (gradH h p : ℂ)) = 0)
    (hu_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hu_fd : ∀ h a b, fderiv ℝ (fun v ↦ u v a) h (Pi.single b 1) =
      !![-1, 0, -2; 0, 0, 0; 1, 0, 1] a b)
    (hg_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hg_fd : ∀ h a b, fderiv ℝ (fun v ↦ gradH v a) h (Pi.single b 1) =
      !![1, 0, 1; 0, 1, 0; 1, 0, 2] a b)
    (hη_eq : ∀ h, (fun p ↦ u h p + ∑ j, fin3CorrD p j * gradH h j) =
      ![h 0 + h 1, h 0 + 2 * h 1 + h 2, 2 * h 0 + 3 * h 2])
    (dη : Fin 3 → Fin 3 → ℝ) (hη_diff : ∀ h p, DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦
      (![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2] : Fin 3 → ℝ) p) h)
    (hη_fd : ∀ h a b, fderiv ℝ (fun v : Fin 3 → ℝ ↦
      (![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2] : Fin 3 → ℝ) a) h (Pi.single b 1) =
      dη a b) (p₂ r : Fin 3) :
    IsHIBPAdmissible 3 (fun h k ↦ ((1 : ℂ) • grassmannConjGen 3 r) *
      ((hAlg 3 2 h k * grassmannGen 3 p₂) * corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k)) := by
  let F : Superfield 3 := fun h k ↦ ((1 : ℂ) • grassmannConjGen 3 r) *
    ((hAlg 3 2 h k * grassmannGen 3 p₂) * corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k)
  let a : (Fin 3 → ℝ) → ℂ := fun h ↦ B.adjugate p₂ r * (h 2 : ℂ)
  let η : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 1, h 0 + 2 * h 1 + h 2, 2 * h 0 + 3 * h 2]
  have hsum_nn (h : Fin 3 → ℝ) : 0 ≤ ∑ p : Fin 3, (h p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg (h p)
  have hbos (h k : Fin 3 → ℝ) :
      corrAdjSusyBos 3 fin3CorrD 1 u gradH h k = corrSusyBos 3 fin3CorrD 1 η h k := by
    simp only [corrAdjSusyBos_def, corrSusyBos_def, hsum0, mul_zero, sub_zero]
    refine congrArg (fun S ↦ Complex.I * S +
        (1 : ℂ) * ∑ p, ∑ q, (fin3CorrD p q : ℂ) * (k p : ℂ) * (k q : ℂ))
      (Finset.sum_congr rfl fun p _ ↦ ?_)
    have hp := congrFun (hη_eq h) p
    congr 1; exact_mod_cast hp
  have hF (h k : Fin 3 → ℝ) : berezinIntegral 3 (F h k) =
      a h * Complex.exp (-corrAdjSusyBos 3 fin3CorrD 1 u gradH h k) := by
    have hmul : F h k = (h 2 : ℂ) • ((grassmannConjGen 3 r * grassmannGen 3 p₂) *
        corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k) := by
      dsimp only [F]
      rw [one_smul, hAlg_def, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [hmul, map_smul, corrAdjSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
      berezinIntegral_conjGen_mul_gen_exp_quadratic, hB h, smul_eq_mul, smul_eq_mul]
    dsimp only [a]; ring
  have ha_fd (h : Fin 3 → ℝ) : HasFDerivAt a (B.adjugate p₂ r •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2))) h :=
    (Complex.ofRealCLM.hasFDerivAt.comp h
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2).hasFDerivAt).const_mul _
  have ha_bd (h : Fin 3 → ℝ) : ‖a h‖ ≤ (‖B.adjugate p₂ r‖ + 1) * (1 + ∑ p, (h p) ^ 2) := by
    have h2 : |h 2| ≤ 1 + ∑ p, (h p) ^ 2 := by
      have hq : |h 2| ≤ 1 + (h 2) ^ 2 := by nlinarith [sq_abs (h 2), sq_nonneg (|h 2| - 1)]
      linarith [Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ (2 : Fin 3))]
    rw [show a h = B.adjugate p₂ r * (h 2 : ℂ) from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    nlinarith [norm_nonneg (B.adjugate p₂ r), hsum_nn h]
  have hh_int : Integrable (fun h ↦ ∫ k, berezinIntegral 3 (F h k)) := by
    simp_rw [hF, hbos]
    simpa using (fin3_witness_k_affine_int a (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (by fun_prop)
      continuous_const continuous_const continuous_const ha_bd (Cb := 0) (fun h ↦ by simp)).2
  have hdH_int (s : Fin 3) : Integrable (fun h ↦ ∫ k, berezinIntegral 3 (dH 3 s F h k)) := by
    have hderiv (h k : Fin 3 → ℝ) : berezinIntegral 3 (dH 3 s F h k) =
        ((if (2 : Fin 3) = s then B.adjugate p₂ r else 0) +
          ((-B.adjugate p₂ r * (h 2 : ℂ) * Complex.I * (dη 0 s : ℂ)) * (k 0 : ℂ) +
           (-B.adjugate p₂ r * (h 2 : ℂ) * Complex.I * (dη 1 s : ℂ)) * (k 1 : ℂ) +
           (-B.adjugate p₂ r * (h 2 : ℂ) * Complex.I * (dη 2 s : ℂ)) * (k 2 : ℂ))) *
          Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h k) := by
      rw [berezinIntegral_dH]
      have hFeq : (fun v ↦ berezinIntegral 3 (F v k)) =
          fun v ↦ a v * Complex.exp (-corrSusyBos 3 fin3CorrD 1 η v k) :=
        funext fun v ↦ by rw [hF, hbos]
      have hηsum : HasFDerivAt (fun v ↦ -corrSusyBos 3 fin3CorrD 1 η v k)
          (-Complex.I • ∑ p : Fin 3, (k p : ℂ) •
            (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) h))) h := by
        have ht (p : Fin 3) : HasFDerivAt (fun v ↦ (k p : ℂ) * (η v p : ℂ))
            ((k p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) h))) h :=
          (Complex.ofRealCLM.hasFDerivAt.comp h (hη_diff h p).hasFDerivAt).const_mul (k p : ℂ)
        have hs := ((HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
          fun p _ ↦ ht p).const_mul Complex.I).add_const
          ((1 : ℂ) * ∑ p, ∑ q, (fin3CorrD p q : ℂ) * (k p : ℂ) * (k q : ℂ)) |>.neg
        refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
          simp [corrSusyBos_def])).congr_fderiv ?_
        ext v; simp [smul_eq_mul, Finset.mul_sum]
      have hprod : HasFDerivAt (fun v ↦ a v * Complex.exp (-corrSusyBos 3 fin3CorrD 1 η v k))
          (a h • (Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h k) •
            (-Complex.I • ∑ p : Fin 3, (k p : ℂ) •
              (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) h)))) +
          Complex.exp (-corrSusyBos 3 fin3CorrD 1 η h k) •
            (B.adjugate p₂ r • (Complex.ofRealCLM.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2)))) h :=
        (ha_fd h).mul (hηsum.cexp)
      have hη_fd' (a b : Fin 3) : fderiv ℝ (fun v ↦ η v a) h (Pi.single b 1) = dη a b :=
        hη_fd h a b
      rw [hFeq, hprod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, hη_fd', Fin.sum_univ_three]
      dsimp only [a]; split_ifs <;> ring
    simp_rw [hderiv]
    let Ck := ‖B.adjugate p₂ r‖ * (|dη 0 s| + |dη 1 s| + |dη 2 s|) + 1
    refine (fin3_witness_k_affine_int (fun _ ↦ if (2 : Fin 3) = s then B.adjugate p₂ r else 0)
      (fun h ↦ -B.adjugate p₂ r * (h 2 : ℂ) * Complex.I * (dη 0 s : ℂ))
      (fun h ↦ -B.adjugate p₂ r * (h 2 : ℂ) * Complex.I * (dη 1 s : ℂ))
      (fun h ↦ -B.adjugate p₂ r * (h 2 : ℂ) * Complex.I * (dη 2 s : ℂ))
      continuous_const (by fun_prop) (by fun_prop) (by fun_prop)
      (Ca := ‖B.adjugate p₂ r‖ + 1) (fun h ↦ by
        split_ifs
        · calc ‖B.adjugate p₂ r‖ ≤ (‖B.adjugate p₂ r‖ + 1) * 1 := by
                linarith [norm_nonneg (B.adjugate p₂ r)]
            _ ≤ (‖B.adjugate p₂ r‖ + 1) * (1 + ∑ p, (h p) ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith [hsum_nn h]) (by positivity)
        · rw [norm_zero]; exact mul_nonneg (by positivity) (by linarith [hsum_nn h]))
      (Cb := Ck) fun h ↦ ?_).2
    have h2 : |h 2| ≤ 1 + ∑ p : Fin 3, |h p| :=
      le_trans (Finset.single_le_sum (fun p _ ↦ abs_nonneg (h p)) (Finset.mem_univ 2))
        (by linarith)
    simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have _hsum_pos : 0 ≤ ‖B.adjugate p₂ r‖ * (|dη 0 s| + |dη 1 s| + |dη 2 s|) := by positivity
    nlinarith [abs_nonneg (h 2)]
  exact isHIBPAdmissible_of_factor_corrAdjSusyBos one_pos one_pos fin3CorrD_pos_quad u gradH F a hF
    (fun h ↦ (ha_fd h).differentiableAt)
    (fun s ↦ by
      simp_rw [fun h ↦ (ha_fd h).fderiv]
      exact continuous_const)
    hu_diff (fun p r ↦ by simp_rw [hu_fd]; exact continuous_const)
    hg_diff (fun p r ↦ by simp_rw [hg_fd]; exact continuous_const) hh_int hdH_int

theorem fin3_witness_heval_ne
    (η : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hη_eq : ∀ h : Fin 3 → ℝ, η h = ![h 0 + h 1, h 0 + 2 * h 1 + h 2, 2 * h 0 + 3 * h 2])
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hM_eq : ∀ h, corrSusyMat 3 η h = M) (hM_det : M.det = 5)
    (γ α β : ℂ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ∀ h, γ + (h 2 : ℂ) * (f h : ℂ) = γ + α * (h 0 : ℂ) * (h 2 : ℂ) + β * (h 2 : ℂ) ^ 2)
    (hres : γ + 2 * (β - 7 / 5 * α) ≠ 0) :
    pathExpectation 3 (corrSusyWeight 3 fin3CorrD 1 η) (fun h _k ↦
      algebraMap ℂ (ComplexGrassmannAlgebra 3) (γ + (h 2 : ℂ) * (f h : ℂ))) ≠ 0 := by
  let η₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 1, h 0 + 2 * h 1 + h 2, 2 * h 0 + 3 * h 2]
  rw [pathExpectation_def, pathIntegral_def]
  have hk (h : Fin 3 → ℝ) : ∫ k, berezinIntegral 3
      ((algebraMap ℂ (ComplexGrassmannAlgebra 3) (γ + (h 2 : ℂ) * (f h : ℂ))) *
        corrSusyWeight 3 fin3CorrD 1 η h k) =
      (M.det * (∏ p : Fin 3, (Real.pi / (1 * ((![(2 : ℝ), 3 / 2, 1] : Fin 3 → ℝ) p : ℂ))) ^
        (1 / 2 : ℂ))) * ((γ + (h 2 : ℂ) * (f h : ℂ)) * Complex.exp (-∑ p : Fin 3,
          ((![h 0 + h 1, (h 0 + 3 * h 1 + 2 * h 2) / 2,
            2 * h 0 + 3 * h 2] : Fin 3 → ℝ) p : ℂ) ^ 2 /
            (4 * 1 * ((![(2 : ℝ), 3 / 2, 1] : Fin 3 → ℝ) p : ℂ)))) := by
    have hB (k : Fin 3 → ℝ) : berezinIntegral 3 ((algebraMap ℂ (ComplexGrassmannAlgebra 3)
        (γ + (h 2 : ℂ) * (f h : ℂ))) * corrSusyWeight 3 fin3CorrD 1 η h k) =
        (M.det * (γ + (h 2 : ℂ) * (f h : ℂ)) +
          (0 * (k 0 : ℂ) + 0 * (k 1 : ℂ) + 0 * (k 2 : ℂ))) *
          Complex.exp (-corrSusyBos 3 fin3CorrD 1 η₀ h k) := by
      rw [← Algebra.smul_def, corrSusyWeight_eq_smul_exp, map_smul, map_smul,
        berezinIntegral_exp_quadratic, hM_eq, smul_eq_mul, smul_eq_mul]
      have hcb : corrSusyBos 3 fin3CorrD 1 η h k = corrSusyBos 3 fin3CorrD 1 η₀ h k := by
        rw [corrSusyBos_def, corrSusyBos_def]
        exact congrArg (fun x ↦ Complex.I * ∑ p, (k p : ℂ) * (x p : ℂ) +
          (1 : ℂ) * ∑ p, ∑ q, (fin3CorrD p q : ℂ) * (k p : ℂ) * (k q : ℂ)) (hη_eq h)
      rw [hcb]; ring
    have hη₀_simp : ![η₀ h 0, η₀ h 1 - η₀ h 0 / 2, η₀ h 2] =
        ![h 0 + h 1, (h 0 + 3 * h 1 + 2 * h 2) / 2, 2 * h 0 + 3 * h 2] := by
      ext i; fin_cases i <;> simp [η₀]; ring
    simp_rw [hB, fin3_k_affine_int η₀ h, hη₀_simp]; ring
  simp_rw [hk, MeasureTheory.integral_const_mul, hf]
  have hc3 : (∏ p : Fin 3, (Real.pi / (1 * ((![(2 : ℝ), 3 / 2, 1] : Fin 3 → ℝ) p : ℂ))) ^
      (1 / 2 : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ Complex.cpow_ne_zero_iff.mpr
    (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by fin_cases p <;> norm_num)))
  exact mul_ne_zero (mul_ne_zero (by rw [hM_det]; norm_num) hc3)
    (fin3_witness_eval_ne_zero γ α β hres)

theorem fin3_witness_scalar_int (u gradH : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℂ) (hB_eq : ∀ h, corrAdjSusyMat 3 fin3CorrD u gradH h = B)
    (hbos : ∀ h k, corrAdjSusyBos 3 fin3CorrD 1 u gradH h k =
      corrSusyBos 3 fin3CorrD 1
        (fun v ↦ ![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2]) h k)
    (f : (Fin 3 → ℝ) → ℂ) (hf_c : Continuous f) {C : ℝ}
    (hf_bd : ∀ h, ‖f h‖ ≤ C * (1 + ∑ p : Fin 3, (h p) ^ 2)) :
    (∀ h, Integrable (fun k ↦ berezinIntegral 3
      ((algebraMap ℂ (ComplexGrassmannAlgebra 3) (f h)) *
        corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral 3
      ((algebraMap ℂ (ComplexGrassmannAlgebra 3) (f h)) *
        corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k)) := by
  let η₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v ↦ ![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2]
  have hber (h k : Fin 3 → ℝ) : berezinIntegral 3
      ((algebraMap ℂ (ComplexGrassmannAlgebra 3) (f h)) *
        corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k) =
      (B.det * f h + (0 * (k 0 : ℂ) + 0 * (k 1 : ℂ) + 0 * (k 2 : ℂ))) *
        Complex.exp (-corrSusyBos 3 fin3CorrD 1 η₀ h k) := by
    rw [← Algebra.smul_def, corrAdjSusyWeight_eq_smul_exp, map_smul, map_smul,
      berezinIntegral_exp_quadratic, hB_eq, hbos, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [hber]
  have hsum_nn (h : Fin 3 → ℝ) : 0 ≤ ∑ p : Fin 3, (h p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg (h p)
  exact fin3_witness_k_affine_int (fun h ↦ B.det * f h) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (hf_c.const_mul _) continuous_const continuous_const continuous_const (Ca := ‖B.det‖ * max C 0)
    (fun h ↦ by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hf_bd h).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith [hsum_nn h])))
        (norm_nonneg _)) (Cb := 0) (fun h ↦ by simp)

theorem fin3_witness_hat_int (u gradH : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℂ) (hB_eq : ∀ h, corrAdjSusyMat 3 fin3CorrD u gradH h = B)
    (hbos : ∀ h k, corrAdjSusyBos 3 fin3CorrD 1 u gradH h k =
      corrSusyBos 3 fin3CorrD 1
        (fun v ↦ ![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2]) h k)
    (q : Fin 3) :
    (∀ h, Integrable (fun k ↦ berezinIntegral 3
      (((1 : ℂ) • (hAlg 3 2 h k * hHatAlg 3 q h k)) *
        corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral 3
      (((1 : ℂ) • (hAlg 3 2 h k * hHatAlg 3 q h k)) *
        corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k)) := by
  let η₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v ↦ ![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2]
  have hber (h k : Fin 3 → ℝ) : berezinIntegral 3 (((1 : ℂ) • (hAlg 3 2 h k * hHatAlg 3 q h k)) *
      corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k) = (0 + ((if q = 0 then B.det * (h 2 : ℂ) *
      Complex.I else 0) * (k 0 : ℂ) + (if q = 1 then B.det * (h 2 : ℂ) * Complex.I else 0) *
      (k 1 : ℂ) + (if q = 2 then B.det * (h 2 : ℂ) * Complex.I else 0) * (k 2 : ℂ))) *
      Complex.exp (-corrSusyBos 3 fin3CorrD 1 η₀ h k) := by
    rw [one_smul, hAlg_def, hHatAlg_def, ← map_mul, ← Algebra.smul_def,
      corrAdjSusyWeight_eq_smul_exp, map_smul, map_smul, berezinIntegral_exp_quadratic, hB_eq,
      hbos, smul_eq_mul, smul_eq_mul]
    fin_cases q <;> simp <;> ring
  simp_rw [hber]
  refine fin3_witness_k_affine_int (fun _ ↦ 0) _ _ _ continuous_const
    (by split_ifs <;> fun_prop) (by split_ifs <;> fun_prop) (by split_ifs <;> fun_prop)
    (Ca := 0) (fun _ ↦ by simp) (Cb := 3 * ‖B.det‖ + 1) fun h ↦ ?_
  have h2 : |h 2| ≤ 1 + ∑ p : Fin 3, |h p| :=
    le_trans (Finset.single_le_sum (fun p _ ↦ abs_nonneg (h p)) (Finset.mem_univ 2))
      (by linarith)
  fin_cases q <;> simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] <;>
    nlinarith [norm_nonneg B.det, abs_nonneg (h 2), sum_abs_sq_le_card h]

theorem fin3_witness_grass_int (u gradH : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℂ) (hB_eq : ∀ h, corrAdjSusyMat 3 fin3CorrD u gradH h = B)
    (hbos : ∀ h k, corrAdjSusyBos 3 fin3CorrD 1 u gradH h k =
      corrSusyBos 3 fin3CorrD 1
        (fun v ↦ ![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2]) h k)
    (p₂ : Fin 3) :
    (∀ h, Integrable (fun k ↦ berezinIntegral 3 (((1 : ℂ) •
      (grassmannConjGen 3 2 * grassmannGen 3 p₂)) *
        corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral 3 (((1 : ℂ) •
      (grassmannConjGen 3 2 * grassmannGen 3 p₂)) *
        corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k)) := by
  let η₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v ↦ ![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2]
  have hber (h k : Fin 3 → ℝ) : berezinIntegral 3 (((1 : ℂ) • (grassmannConjGen 3 2 *
      grassmannGen 3 p₂)) * corrAdjSusyWeight 3 fin3CorrD 1 u gradH h k) =
      (B.adjugate p₂ 2 + (0 * (k 0 : ℂ) + 0 * (k 1 : ℂ) + 0 * (k 2 : ℂ))) *
        Complex.exp (-corrSusyBos 3 fin3CorrD 1 η₀ h k) := by
    rw [one_smul, corrAdjSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
      berezinIntegral_conjGen_mul_gen_exp_quadratic, hB_eq, hbos, smul_eq_mul]; ring
  simp_rw [hber]
  have hsum_nn (h : Fin 3 → ℝ) : 0 ≤ ∑ p : Fin 3, (h p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg (h p)
  exact fin3_witness_k_affine_int (fun _ ↦ B.adjugate p₂ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    continuous_const continuous_const continuous_const continuous_const (Ca := ‖B.adjugate p₂ 2‖)
    (fun h ↦ le_mul_of_one_le_right (norm_nonneg _) (by linarith [hsum_nn h]))
    (Cb := 0) (fun h ↦ by simp)

theorem fin3_witness_grass_ne :
    grassmannConjGen 3 2 * ∑ p₂ : Fin 3, (fin3CorrD 0 p₂ : ℂ) • grassmannGen 3 p₂ ≠ 0 := by
  intro heq
  let U : Matrix (Fin 3) (Fin 3) ℂ := !![(1 : ℂ), 0, 1; 0, 1, 0; 0, 0, 1]
  let Uinv : Matrix (Fin 3) (Fin 3) ℂ := !![(1 : ℂ), 0, -1; 0, 1, 0; 0, 0, 1]
  have hU : U * Uinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hU_det : U.det = 1 := by rw [Matrix.det_fin_three]; norm_num [U]
  have hU_adj : U.adjugate = Uinv := by
    have hinv : U⁻¹ = Uinv := Matrix.inv_eq_right_inv hU
    rw [← hinv, Matrix.inv_def, hU_det, Ring.inverse_one, one_smul]
  have h0 := congr_arg (fun x ↦ berezinIntegral 3 (x * grassmannExp 3
    (∑ r : Fin 3, ∑ q : Fin 3, U r q • (grassmannConjGen 3 r * grassmannGen 3 q)))) heq
  simp only [Finset.mul_sum, mul_smul_comm, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    map_zero, zero_mul, berezinIntegral_conjGen_mul_gen_exp_quadratic, hU_adj] at h0
  rw [Fin.sum_univ_three] at h0
  simp only [fin3CorrD_eq, Uinv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h0
  norm_num at h0

theorem integrable_mul_cexp_diag {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p) (r s : Fin K) :
    Integrable (fun h : Fin K → ℝ ↦
      (h r : ℂ) * (h s : ℂ) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (h p : ℂ) ^ 2)) := by
  let bmin : ℝ := (Finset.univ : Finset (Fin K)).inf' ⟨r, Finset.mem_univ r⟩ b
  have hbmin : 0 < bmin := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hb p
  have hb_le (p : Fin K) : bmin ≤ b p := Finset.inf'_le b (Finset.mem_univ p)
  refine integrable_quad_cexp_fin hbmin ((by fun_prop : Continuous fun h : Fin K → ℝ ↦
    (h r : ℂ) * (h s : ℂ) *
      Complex.exp (-∑ p : Fin K, (b p : ℂ) * (h p : ℂ) ^ 2)).aestronglyMeasurable) 1 fun h ↦ ?_
  have hrs : |h r * h s| ≤ 1 + ∑ p : Fin K, (h p) ^ 2 := by
    have h1 : |h r * h s| ≤ (h r) ^ 2 + (h s) ^ 2 := by
      rw [abs_mul, ← sq_abs (h r), ← sq_abs (h s)]
      nlinarith [sq_nonneg (|h r| - |h s|)]
    by_cases heq : r = s
    · subst heq; rw [← pow_two, abs_sq]
      linarith [Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ r)]
    · have hsum := Finset.add_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ r)
        (Finset.mem_univ s) heq
      linarith
  have hsum_le : bmin * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, b p * (h p) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_; nlinarith [hb_le p, sq_nonneg (h p)]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    ← abs_mul, Complex.norm_exp, Complex.neg_re, Complex.re_sum]
  have hre : (∑ p : Fin K, ((b p : ℂ) * (h p : ℂ) ^ 2).re) = ∑ p : Fin K, b p * (h p) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by simp [← Complex.ofReal_pow]
  rw [hre, one_mul]
  exact mul_le_mul hrs (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)

theorem integral_mul_cexp_diag_of_ne {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p)
    {r s : Fin K} (hne : r ≠ s) :
    (∫ h : Fin K → ℝ,
      (h r : ℂ) * (h s : ℂ) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (h p : ℂ) ^ 2)) = 0 := by
  let G : (Fin K → ℝ) → ℂ := fun h ↦ Complex.exp (-∑ p, (b p : ℂ) * (h p : ℂ) ^ 2)
  let F : (Fin K → ℝ) → ℂ := fun h ↦ (h r : ℂ) * G h
  let bmin : ℝ := (Finset.univ : Finset (Fin K)).inf' ⟨r, Finset.mem_univ r⟩ b
  have hbmin : 0 < bmin := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hb p
  have hb_le (p : Fin K) : bmin ≤ b p := Finset.inf'_le b (Finset.mem_univ p)
  have hk_fd (h : Fin K → ℝ) (p : Fin K) : HasFDerivAt (fun v : Fin K → ℝ ↦ (v p : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)) h :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)).hasFDerivAt
  have hG_hfd (h : Fin K → ℝ) : HasFDerivAt G (Complex.exp (-∑ p, (b p : ℂ) * (h p : ℂ) ^ 2) •
      (-(∑ p : Fin K, ((b p : ℂ) • (((2 : ℕ) • (h p : ℂ) ^ (2 - 1)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))))))) h :=
    (HasFDerivAt.fun_sum fun p _ ↦ ((hk_fd h p).pow 2).const_mul (b p : ℂ)).neg.cexp
  have hF_hfd (h : Fin K → ℝ) : HasFDerivAt F
      ((h r : ℂ) • (Complex.exp (-∑ p, (b p : ℂ) * (h p : ℂ) ^ 2) •
        (-(∑ p : Fin K, ((b p : ℂ) • (((2 : ℕ) • (h p : ℂ) ^ (2 - 1)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))))))) +
        G h • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj r))) h :=
    (hk_fd h r).mul (hG_hfd h)
  have hF_fd (h : Fin K → ℝ) : fderiv ℝ F h (Pi.single s 1) =
      -(2 * (b s : ℂ)) * ((h r : ℂ) * (h s : ℂ) * G h) := by
    rw [(hF_hfd h).fderiv, add_apply, smul_apply, smul_apply, smul_apply, neg_apply, sum_apply]
    have hproj (p : Fin K) : (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)) (Pi.single s 1) =
        if p = s then (1 : ℂ) else 0 := by simp [Pi.single_apply, apply_ite Complex.ofReal]
    simp only [smul_apply, smul_eq_mul, hproj, hne, ↓reduceIte, mul_zero,
      add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
    dsimp only [G]; norm_num; ring
  have hF_int : Integrable F := by
    refine integrable_quad_cexp_fin hbmin ((by fun_prop : Continuous F).aestronglyMeasurable) 1
      fun h ↦ ?_
    have hr : |h r| ≤ 1 + ∑ p : Fin K, (h p) ^ 2 := by
      have h1 : |h r| ≤ 1 + (h r) ^ 2 := by nlinarith [sq_abs (h r), sq_nonneg (|h r| - 1)]
      linarith [Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ r)]
    have hsum_le : bmin * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, b p * (h p) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
      nlinarith [hb_le p, sq_nonneg (h p)]
    dsimp only [F, G]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.neg_re, Complex.re_sum]
    have hre : (∑ p : Fin K, ((b p : ℂ) * (h p : ℂ) ^ 2).re) = ∑ p : Fin K, b p * (h p) ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by simp [← Complex.ofReal_pow]
    rw [hre, one_mul]
    exact mul_le_mul hr (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  have hdF_int : Integrable (fun h ↦ fderiv ℝ F h (Pi.single s 1)) := by
    rw [funext hF_fd]
    exact (integrable_mul_cexp_diag hb r s).const_mul _
  have hibp := integral_fderiv_coord_eq_zero s (fun h ↦ (hF_hfd h).differentiableAt) hF_int hdF_int
  rw [funext hF_fd, integral_const_mul, mul_eq_zero] at hibp
  refine hibp.resolve_left ?_
  exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hb s).ne'))

/-- Continuous linear map on `Fin K → ℝ` induced by a `Matrix (Fin K) (Fin K) ℝ`. -/
noncomputable def matCLM {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) :
    (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin K, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j

theorem matCLM_apply {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (h : Fin K → ℝ) (i : Fin K) :
    matCLM M h i = ∑ j : Fin K, M i j * h j := by simp [matCLM, smul_eq_mul]

theorem matCLM_comp {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ) (h : Fin K → ℝ) :
    matCLM A (matCLM B h) = matCLM (A * B) h := by
  ext i; simp only [matCLM_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem matCLM_one {K : ℕ} (h : Fin K → ℝ) : matCLM (1 : Matrix (Fin K) (Fin K) ℝ) h = h := by
  ext i; simp [matCLM_apply, Matrix.one_apply]

theorem matCLM_det_ne_zero {K : ℕ} {M Minv : Matrix (Fin K) (Fin K) ℝ} (hMM : M * Minv = 1) :
    (matCLM M).det ≠ 0 := by
  have hcomp : (matCLM M).toLinearMap.comp (matCLM Minv).toLinearMap = LinearMap.id := by
    ext h; simp [matCLM_comp, hMM, matCLM_one]
  have hdet : (matCLM M).det * (matCLM Minv).det = 1 := by
    have hd := congr_arg LinearMap.det hcomp; rwa [LinearMap.det_comp, LinearMap.det_id] at hd
  exact left_ne_zero_of_mul_eq_one hdet

theorem matCLM_coercive {K : ℕ} (M Minv : Matrix (Fin K) (Fin K) ℝ) (hMinvM : Minv * M = 1) :
    let b : ℝ := (4 * (1 + ∑ i : Fin K, ∑ j : Fin K, (Minv i j) ^ 2))⁻¹
    0 < b ∧ ∀ h : Fin K → ℝ, b * ∑ p : Fin K, (h p) ^ 2 ≤ ∑ p : Fin K, (matCLM M h p) ^ 2 / 4 := by
  intro b
  have hpos : 0 < 1 + ∑ i : Fin K, ∑ j : Fin K, (Minv i j) ^ 2 := by positivity
  refine ⟨inv_pos.mpr (mul_pos (by norm_num) hpos), fun h ↦ ?_⟩
  have hsq : ∑ p : Fin K, (h p) ^ 2 ≤
      (1 + ∑ i : Fin K, ∑ j : Fin K, (Minv i j) ^ 2) * ∑ q : Fin K, (matCLM M h q) ^ 2 := by
    have hhi (i : Fin K) : (h i) ^ 2 ≤
        (∑ j : Fin K, (Minv i j) ^ 2) * ∑ q : Fin K, (matCLM M h q) ^ 2 := by
      have hid : h i = ∑ j : Fin K, Minv i j * matCLM M h j := by
        have := congr_fun (matCLM_comp Minv M h) i; rw [hMinvM, matCLM_one] at this
        simpa [matCLM_apply] using this.symm
      rw [hid]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Minv i j) (matCLM M h)
    calc _ ≤ ∑ i : Fin K, (∑ j : Fin K, (Minv i j) ^ 2) * ∑ q : Fin K, (matCLM M h q) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hhi i
      _ = (∑ i : Fin K, ∑ j : Fin K, (Minv i j) ^ 2) * ∑ q : Fin K, (matCLM M h q) ^ 2 := by
          rw [← Finset.sum_mul]
      _ ≤ _ := by gcongr; linarith
  have hdiv : (1 + ∑ i : Fin K, ∑ j : Fin K, (Minv i j) ^ 2)⁻¹ * ∑ p : Fin K, (h p) ^ 2 ≤
      ∑ q : Fin K, (matCLM M h q) ^ 2 := (inv_mul_le_iff₀ hpos).mpr hsq
  calc b * ∑ p : Fin K, (h p) ^ 2
      = ((1 + ∑ i : Fin K, ∑ j : Fin K, (Minv i j) ^ 2)⁻¹ * ∑ p : Fin K, (h p) ^ 2) / 4 := by
        dsimp only [b]; field_simp
    _ ≤ (∑ q : Fin K, (matCLM M h q) ^ 2) / 4 := div_le_div_of_nonneg_right hdiv (by norm_num)
    _ = ∑ p : Fin K, (matCLM M h p) ^ 2 / 4 := Finset.sum_div _ _ _

theorem linearInv_poly_cexp_int_and_eq {K : ℕ} (M Minv : Matrix (Fin K) (Fin K) ℝ)
    (hMM : M * Minv = 1) (hMinvM : Minv * M = 1) (P : (Fin K → ℝ) → ℂ) (hP_c : Continuous P)
    {C : ℝ} (hP_bd : ∀ h : Fin K → ℝ, ‖P h‖ ≤ C * (1 + ∑ p : Fin K, (h p) ^ 2)) :
    Integrable (fun h : Fin K → ℝ ↦
      P h * Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) ∧
    |(matCLM M).det| •
        (∫ h : Fin K → ℝ, P h * Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) =
      ∫ w : Fin K → ℝ, P (matCLM Minv w) * Complex.exp (-∑ p : Fin K, (w p : ℂ) ^ 2 / 4) := by
  let g : (Fin K → ℝ) → ℂ := fun w ↦
    P (matCLM Minv w) * Complex.exp (-∑ p : Fin K, (w p : ℂ) ^ 2 / 4)
  have hg_int : Integrable g := by
    let Cinv : ℝ := 1 + ∑ i : Fin K, ∑ j : Fin K, (Minv i j) ^ 2
    have hCinv : 1 ≤ Cinv := by
      dsimp only [Cinv]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (Minv i j)]
    refine integrable_quad_cexp_fin (b := 1 / 4) (by norm_num)
      ((hP_c.comp (matCLM Minv).continuous).mul (by fun_prop) |>.aestronglyMeasurable)
      (max C 0 * Cinv) fun w ↦ ?_
    have hw_bd : 1 + ∑ p : Fin K, (matCLM Minv w p) ^ 2 ≤ Cinv * (1 + ∑ q : Fin K, (w q) ^ 2) := by
      have hhi (i : Fin K) : (matCLM Minv w i) ^ 2 ≤
          (∑ j : Fin K, (Minv i j) ^ 2) * ∑ q : Fin K, (w q) ^ 2 := by
        rw [matCLM_apply]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Minv i j) w
      have hsum : ∑ i : Fin K, (matCLM Minv w i) ^ 2 ≤
          (∑ i : Fin K, ∑ j : Fin K, (Minv i j) ^ 2) * ∑ q : Fin K, (w q) ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hhi i).trans_eq (by rw [← Finset.sum_mul])
      have hwnn : 0 ≤ ∑ q : Fin K, (w q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have hP_w : ‖P (matCLM Minv w)‖ ≤ max C 0 * Cinv * (1 + ∑ q : Fin K, (w q) ^ 2) := by
      have hnon : 0 ≤ 1 + ∑ p : Fin K, (matCLM Minv w p) ^ 2 := by positivity
      calc ‖P (matCLM Minv w)‖ ≤ C * (1 + ∑ p : Fin K, (matCLM Minv w p) ^ 2) := hP_bd _
        _ ≤ max C 0 * (1 + ∑ p : Fin K, (matCLM Minv w p) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hnon
        _ ≤ max C 0 * (Cinv * (1 + ∑ q : Fin K, (w q) ^ 2)) :=
            mul_le_mul_of_nonneg_left hw_bd (le_max_right _ _)
        _ = _ := by ring
    dsimp only [g]; rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_sum]
    have hre : (∑ p : Fin K, ((w p : ℂ) ^ 2 / 4).re) = ∑ p : Fin K, (w p) ^ 2 / 4 :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [show (w p : ℂ) ^ 2 / 4 = (((w p) ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
    rw [hre, show -(∑ p : Fin K, (w p) ^ 2 / 4) = -(1 / 4 : ℝ) * ∑ p : Fin K, (w p) ^ 2 by
      rw [← Finset.sum_div]; ring]
    exact mul_le_mul_of_nonneg_right hP_w (Real.exp_pos _).le
  have him : (⇑(matCLM M) '' Set.univ) = Set.univ := by
    ext w; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨matCLM Minv w, by rw [matCLM_comp, hMM, matCLM_one]⟩
  have hinj : Set.InjOn (⇑(matCLM M)) Set.univ := fun x _ y _ hxy ↦ by
    simpa only [matCLM_comp, hMinvM, matCLM_one] using congr_arg (matCLM Minv) hxy
  have hfd : ∀ x ∈ (Set.univ : Set (Fin K → ℝ)), HasFDerivWithinAt (⇑(matCLM M)) (matCLM M)
      Set.univ x := fun x _ ↦ (matCLM M).hasFDerivAt.hasFDerivWithinAt
  have hcomp_eq : (fun h : Fin K → ℝ ↦ |(matCLM M).det| • g (matCLM M h)) =
      fun h ↦ |(matCLM M).det| •
        (P h * Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) := by
    ext h; simp only [g, matCLM_comp, hMinvM, matCLM_one]
  have hint_lhs : Integrable (fun h : Fin K → ℝ ↦
      |(matCLM M).det| • (P h * Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4))) := by
    rwa [← hcomp_eq, ← integrableOn_univ, ← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume MeasurableSet.univ hfd hinj g, him, integrableOn_univ]
  have hdet_ne : |(matCLM M).det| ≠ 0 := abs_ne_zero.mpr (matCLM_det_ne_zero hMM)
  have hint_clean : Integrable (fun h : Fin K → ℝ ↦
      P h * Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) := by
    convert hint_lhs.smul |(matCLM M).det|⁻¹ using 1; ext h; simp [hdet_ne]
  refine ⟨hint_clean, ?_⟩
  have heq := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hfd hinj g
  rw [him, setIntegral_univ, setIntegral_univ, hcomp_eq, integral_smul] at heq; exact heq.symm

theorem linearInv_quad_form_ne_zero {K : ℕ} (M Minv : Matrix (Fin K) (Fin K) ℝ)
    (hMM : M * Minv = 1) (hMinvM : Minv * M = 1) (γ : ℂ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (hres : γ + 2 * ∑ a : Fin K, ∑ r : Fin K, ∑ s : Fin K,
      Q r s * (Minv r a : ℂ) * (Minv s a : ℂ) ≠ 0) :
    (∫ h : Fin K → ℝ, (γ + ∑ r : Fin K, ∑ s : Fin K, Q r s * (h r : ℂ) * (h s : ℂ)) *
      Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) ≠ 0 := by
  let P : (Fin K → ℝ) → ℂ := fun h ↦ γ + ∑ r : Fin K, ∑ s : Fin K, Q r s * (h r : ℂ) * (h s : ℂ)
  let C : ℝ := ‖γ‖ + ∑ r : Fin K, ∑ s : Fin K, ‖Q r s‖
  have hP_bd (h : Fin K → ℝ) : ‖P h‖ ≤ C * (1 + ∑ p : Fin K, (h p) ^ 2) := by
    have hrs (r s : Fin K) : ‖Q r s * (h r : ℂ) * (h s : ℂ)‖ ≤
        ‖Q r s‖ * (1 + ∑ p : Fin K, (h p) ^ 2) := by
      have h1 : |h r * h s| ≤ 1 + ∑ p : Fin K, (h p) ^ 2 := by
        have h2 : |h r * h s| ≤ (h r) ^ 2 + (h s) ^ 2 := by
          rw [abs_mul, ← sq_abs (h r), ← sq_abs (h s)]; nlinarith [sq_nonneg (|h r| - |h s|)]
        by_cases heq : r = s
        · subst heq; rw [← pow_two, abs_sq]
          linarith [Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ r)]
        · have hs := Finset.add_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ r)
            (Finset.mem_univ s) heq
          linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_assoc, ← abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have hsum_nn : 0 ≤ ∑ p : Fin K, (h p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_bd : ‖∑ r : Fin K, ∑ s : Fin K, Q r s * (h r : ℂ) * (h s : ℂ)‖ ≤
        (∑ r : Fin K, ∑ s : Fin K, ‖Q r s‖) * (1 + ∑ p : Fin K, (h p) ^ 2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun s _ ↦ hrs r s)).trans_eq ?_)
      simp_rw [← Finset.sum_mul]
    calc ‖P h‖ ≤ ‖γ‖ + ‖∑ r : Fin K, ∑ s : Fin K, Q r s * (h r : ℂ) * (h s : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖γ‖ * (1 + ∑ p : Fin K, (h p) ^ 2) +
          (∑ r : Fin K, ∑ s : Fin K, ‖Q r s‖) * (1 + ∑ p : Fin K, (h p) ^ 2) := by
          gcongr; exact le_mul_of_one_le_right (norm_nonneg γ) (by linarith)
      _ = C * (1 + ∑ p : Fin K, (h p) ^ 2) := by dsimp only [C]; ring
  have heq := (linearInv_poly_cexp_int_and_eq M Minv hMM hMinvM P (by fun_prop) hP_bd).2
  let b : Fin K → ℝ := fun _ ↦ 1 / 4; have hb : ∀ p, 0 < b p := fun _ ↦ by norm_num [b]
  let G : (Fin K → ℝ) → ℂ := fun w ↦ Complex.exp (-∑ p : Fin K, (b p : ℂ) * (w p : ℂ) ^ 2)
  have hG_eq (w : Fin K → ℝ) : Complex.exp (-∑ p : Fin K, (w p : ℂ) ^ 2 / 4) = G w := by
    dsimp only [G, b]; congr 2; refine Finset.sum_congr rfl fun p _ ↦ by push_cast; ring
  let Q' : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.of fun a c ↦ ∑ r : Fin K, ∑ s : Fin K, Q r s * (Minv r a : ℂ) * (Minv s c : ℂ)
  have hPw (w : Fin K → ℝ) : P (matCLM Minv w) * G w =
      γ * G w + ∑ a : Fin K, ∑ c : Fin K, Q' a c * ((w a : ℂ) * (w c : ℂ) * G w) := by
    have hsum : (∑ r : Fin K, ∑ s : Fin K,
        Q r s * (matCLM Minv w r : ℂ) * (matCLM Minv w s : ℂ)) =
        ∑ a : Fin K, ∑ c : Fin K, Q' a c * ((w a : ℂ) * (w c : ℂ)) := by
      have hexp (r s : Fin K) : Q r s * (matCLM Minv w r : ℂ) * (matCLM Minv w s : ℂ) =
          ∑ a : Fin K, ∑ c : Fin K,
            Q r s * (Minv r a : ℂ) * (Minv s c : ℂ) * ((w a : ℂ) * (w c : ℂ)) := by
        simp_rw [matCLM_apply, Complex.ofReal_sum, Complex.ofReal_mul]
        calc Q r s * (∑ a : Fin K, (Minv r a : ℂ) * (w a : ℂ)) *
              (∑ c : Fin K, (Minv s c : ℂ) * (w c : ℂ))
            = (∑ a : Fin K, Q r s * (Minv r a : ℂ) * (w a : ℂ)) *
              (∑ c : Fin K, (Minv s c : ℂ) * (w c : ℂ)) := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
          _ = ∑ a : Fin K, ∑ c : Fin K,
              Q r s * (Minv r a : ℂ) * (Minv s c : ℂ) * ((w a : ℂ) * (w c : ℂ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      have hswap : (∑ r : Fin K, ∑ s : Fin K, ∑ a : Fin K, ∑ c : Fin K,
            Q r s * (Minv r a : ℂ) * (Minv s c : ℂ) * ((w a : ℂ) * (w c : ℂ))) =
          ∑ a : Fin K, ∑ c : Fin K, ∑ r : Fin K, ∑ s : Fin K,
            Q r s * (Minv r a : ℂ) * (Minv s c : ℂ) * ((w a : ℂ) * (w c : ℂ)) := by
        have h1 : ∀ r : Fin K, (∑ s, ∑ a, ∑ c, Q r s * (Minv r a : ℂ) * (Minv s c : ℂ) *
              ((w a : ℂ) * (w c : ℂ))) = ∑ a, ∑ s, ∑ c, Q r s * (Minv r a : ℂ) *
              (Minv s c : ℂ) * ((w a : ℂ) * (w c : ℂ)) := fun _ ↦ Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h2 : ∀ r : Fin K, (∑ s, ∑ c, Q r s * (Minv r a : ℂ) * (Minv s c : ℂ) *
              ((w a : ℂ) * (w c : ℂ))) = ∑ c, ∑ s, Q r s * (Minv r a : ℂ) *
              (Minv s c : ℂ) * ((w a : ℂ) * (w c : ℂ)) := fun _ ↦ Finset.sum_comm
        simp_rw [h2]; exact Finset.sum_comm
      simp_rw [hexp, hswap, Q', Matrix.of_apply, Finset.sum_mul]
    dsimp only [P]; rw [hsum, add_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hG_int : Integrable G := by
    simpa [G] using GaussianFourier.integrable_cexp_neg_sum_mul_add
      (b := fun p ↦ (b p : ℂ)) (fun p ↦ by simp [hb p]) 0
  have hterm_int (a c : Fin K) : Integrable (fun w : Fin K → ℝ ↦
      Q' a c * ((w a : ℂ) * (w c : ℂ) * G w)) :=
    (integrable_mul_cexp_diag hb a c).const_mul (Q' a c)
  have hrow_int (a : Fin K) : Integrable (fun w : Fin K → ℝ ↦
      ∑ c : Fin K, Q' a c * ((w a : ℂ) * (w c : ℂ) * G w)) :=
    integrable_finsetSum Finset.univ fun c _ ↦ hterm_int a c
  have hmat_int : Integrable (fun w : Fin K → ℝ ↦
      ∑ a : Fin K, ∑ c : Fin K, Q' a c * ((w a : ℂ) * (w c : ℂ) * G w)) :=
    integrable_finsetSum Finset.univ fun a _ ↦ hrow_int a
  have hrhs_eq : (∫ w : Fin K → ℝ,
        P (matCLM Minv w) * Complex.exp (-∑ p : Fin K, (w p : ℂ) ^ 2 / 4)) =
      (γ + 2 * ∑ a : Fin K, Q' a a) * ∫ w : Fin K → ℝ, G w := by
    simp_rw [hG_eq, hPw]
    rw [integral_add (hG_int.const_mul γ) hmat_int, integral_const_mul,
      integral_finsetSum Finset.univ fun a _ ↦ hrow_int a]
    have hdiag (a : Fin K) : (∫ w : Fin K → ℝ, ∑ c : Fin K,
        Q' a c * ((w a : ℂ) * (w c : ℂ) * G w)) = Q' a a * (2 * ∫ w : Fin K → ℝ, G w) := by
      rw [integral_finsetSum Finset.univ fun c _ ↦ hterm_int a c, Finset.sum_eq_single a]
      · rw [integral_const_mul, show (fun w : Fin K → ℝ ↦ (w a : ℂ) * (w a : ℂ) * G w) =
          fun w ↦ (w a : ℂ) ^ 2 * G w from funext fun w ↦ by ring,
          integral_sq_mul_cexp_diag hb a, show (2 * (b a : ℂ))⁻¹ = (2 : ℂ) by norm_num [b]]
      · intro c _ hca; rw [integral_const_mul, integral_mul_cexp_diag_of_ne hb hca.symm, mul_zero]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    simp_rw [hdiag, ← Finset.sum_mul]; ring
  have hG_ne : (∫ w : Fin K → ℝ, G w) ≠ 0 := by
    rw [show (∫ w : Fin K → ℝ, G w) = ∫ v : Fin K → ℝ,
        Complex.exp (-∑ i, (b i : ℂ) * (v i : ℂ) ^ 2 + ∑ i, (0 : Fin K → ℂ) i * (v i : ℂ)) by
        simp [G],
      GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun i : Fin K ↦ (b i : ℂ))
        (fun i ↦ by norm_num [b]) 0]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simp only [Pi.zero_apply, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div,
      Complex.exp_zero, mul_one]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num [b])))
  have hQ'_eq : γ + 2 * ∑ a : Fin K, Q' a a =
      γ + 2 * ∑ a : Fin K, ∑ r : Fin K, ∑ s : Fin K, Q r s * (Minv r a : ℂ) * (Minv s a : ℂ) := rfl
  have hrhs_ne : (∫ w : Fin K → ℝ, P (matCLM Minv w) *
      Complex.exp (-∑ p : Fin K, (w p : ℂ) ^ 2 / 4)) ≠ 0 := by
    rw [hrhs_eq, hQ'_eq]; exact mul_ne_zero hres hG_ne
  intro hzero; rw [hzero, smul_zero] at heq; exact hrhs_ne heq.symm

lemma corrAdjSusyBos_unit_exp_eq {K : ℕ} (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) =
      Complex.exp (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        Complex.exp (-corrSusyBos K (Matrix.diagonal (fun _ ↦ 1)) 1
          (fun v p ↦ u v p + gradH v p) h k) := by
  have h1 (p : Fin K) :
      (u h p : ℂ) + ∑ q : Fin K, ((1 : Matrix (Fin K) (Fin K) ℝ) p q : ℂ) * (gradH h q : ℂ) =
        (u h p + gradH h p : ℂ) := by
    simp [Matrix.one_apply, apply_ite Complex.ofReal]
  rw [← Complex.exp_add]; congr 1
  rw [corrAdjSusyBos_def, corrSusyBos_def, Matrix.diagonal_one]
  simp_rw [h1]; simp only [Complex.ofReal_one, Complex.ofReal_add, inv_one, one_mul]; ring

theorem unitAdj_k_affine_int {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (hdiff_eq : ∀ h p, gradH h p - u h p = matCLM M h p)
    (h : Fin K → ℝ) (a : ℂ) (b : Fin K → ℂ) :
    Integrable (fun k : Fin K → ℝ ↦
      (a + ∑ q : Fin K, b q * (k q : ℂ)) * Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k)) ∧
    (∫ k : Fin K → ℝ, (a + ∑ q : Fin K, b q * (k q : ℂ)) *
        Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k)) =
      (∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)) *
        (a - Complex.I / 2 * ∑ q : Fin K, b q * (u h q + gradH h q : ℂ)) *
        Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4) := by
  have hd : ∀ _p : Fin K, (0 : ℝ) < 1 := fun _ ↦ one_pos
  obtain ⟨hint, heval⟩ := diag_k_affine_int hd one_pos (fun v p ↦ u v p + gradH v p) h a b
  have heq : (fun k : Fin K → ℝ ↦ (a + ∑ q, b q * (k q : ℂ)) *
        Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k)) =
      fun k ↦ Complex.exp (∑ p, (u h p : ℂ) * (gradH h p : ℂ)) *
        ((a + ∑ q, b q * (k q : ℂ)) *
          Complex.exp (-corrSusyBos K (Matrix.diagonal (fun _ ↦ 1)) 1
            (fun v p ↦ u v p + gradH v p) h k)) := funext fun k ↦ by
    rw [corrAdjSusyBos_unit_exp_eq]; ring
  rw [heq]; refine ⟨hint.const_mul _, ?_⟩
  have hexp : Complex.exp (∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
      Complex.exp (-∑ p : Fin K, (u h p + gradH h p : ℂ) ^ 2 / (4 * (1 : ℂ) * ((1 : ℝ) : ℂ))) =
      Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4) := by
    rw [← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_one, mul_one, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp := congrArg (fun x : ℝ ↦ (x : ℂ)) (hdiff_eq h p); push_cast at hp; rw [← hp]; ring
  rw [integral_const_mul, heval]
  calc Complex.exp (∑ p, (u h p : ℂ) * (gradH h p : ℂ)) *
        ((∏ p : Fin K, (Real.pi / ((1 : ℂ) * ((1 : ℝ) : ℂ))) ^ (1 / 2 : ℂ)) *
          (a - Complex.I / (2 * (1 : ℂ)) * ∑ q, b q * ((u h q + gradH h q : ℝ) : ℂ) /
            ((1 : ℝ) : ℂ)) * Complex.exp (-∑ p, ((u h p + gradH h p : ℝ) : ℂ) ^ 2 /
            (4 * (1 : ℂ) * ((1 : ℝ) : ℂ))))
      = (∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)) *
          (a - Complex.I / 2 * ∑ q, b q * (u h q + gradH h q : ℂ)) *
          (Complex.exp (∑ p, (u h p : ℂ) * (gradH h p : ℂ)) *
            Complex.exp (-∑ p, (u h p + gradH h p : ℂ) ^ 2 / (4 * (1 : ℂ) * ((1 : ℝ) : ℂ)))) := by
        simp only [Complex.ofReal_one, Complex.ofReal_add, div_one, mul_one]; ring
    _ = _ := by rw [hexp]

theorem finK_sq_norm_le_sum_sq {K : ℕ} [NeZero K] (h : Fin K → ℝ) :
    ‖h‖ ^ 2 ≤ ∑ p : Fin K, (h p) ^ 2 := by
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_max_image Finset.univ (fun p : Fin K ↦ |h p|)
    Finset.univ_nonempty
  have hnorm : ‖h‖ ≤ |h q₀| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun p ↦ hq₀ p (Finset.mem_univ p)
  have hsq : ‖h‖ ^ 2 ≤ |h q₀| ^ 2 := sq_le_sq' (by linarith [norm_nonneg h]) hnorm
  rw [sq_abs] at hsq
  exact hsq.trans (Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ q₀))

theorem finK_clm_quad_bd {K : ℕ} [NeZero K] (L : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ))
    (p₁ p₂ : Fin K) (h : Fin K → ℝ) :
    ‖(h p₁ : ℂ) * (L h p₂ : ℂ)‖ ≤ (‖L‖ + 1) * (1 + ∑ p : Fin K, (h p) ^ 2) := by
  have h1 : |h p₁| ≤ ‖h‖ := norm_le_pi_norm h p₁
  have h2 : |L h p₂| ≤ ‖L‖ * ‖h‖ := (norm_le_pi_norm (L h) p₂).trans (L.le_opNorm h)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 : |h p₁| * |L h p₂| ≤ ‖L‖ * ‖h‖ ^ 2 :=
    (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  nlinarith [finK_sq_norm_le_sum_sq h, sq_nonneg ‖h‖, norm_nonneg L]

lemma unitAdj_mat_eq {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (Lgrad : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hgradH : ∀ h, gradH h = Lgrad h) (h : Fin K → ℝ) :
    corrAdjSusyMat K 1 (fun v p ↦ gradH v p - matCLM M v p) gradH h = Mᵀ.map Complex.ofReal := by
  let LuCLM := Lgrad - matCLM M
  have hu_fd (a b : Fin K) :
      fderiv ℝ (fun v ↦ gradH v a - matCLM M v a) h (Pi.single b 1) = LuCLM (Pi.single b 1) a := by
    have heq : (fun v ↦ gradH v a - matCLM M v a) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) a).comp LuCLM := by
      ext v; simp [LuCLM, hgradH v]
    rw [heq, ContinuousLinearMap.fderiv]; rfl
  have hg_fd (a b : Fin K) :
      fderiv ℝ (fun v ↦ gradH v a) h (Pi.single b 1) = Lgrad (Pi.single b 1) a := by
    have heq : (fun v ↦ gradH v a) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) a).comp Lgrad := by
      ext v; simp [hgradH v]
    rw [heq, ContinuousLinearMap.fderiv]; rfl
  ext r q
  simp only [corrAdjSusyMat_def, Matrix.of_apply, Matrix.one_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, hg_fd, hu_fd, ← Complex.ofReal_sub]
  have hsub : Lgrad (Pi.single r 1) q - LuCLM (Pi.single r 1) q = matCLM M (Pi.single r 1) q := by
    simp [LuCLM]
  rw [hsub, matCLM_apply]; simp [Matrix.transpose_apply, Pi.single_apply]

theorem unitAdj_det_ne_zero {K : ℕ} (M Minv : Matrix (Fin K) (Fin K) ℝ) (hMM : M * Minv = 1)
    (Lgrad : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hgradH : ∀ h, gradH h = Lgrad h) (h : Fin K → ℝ) :
    (corrAdjSusyMat K 1 (fun v p ↦ gradH v p - matCLM M v p) gradH h).det ≠ 0 := by
  rw [unitAdj_mat_eq M Lgrad gradH hgradH h]
  have hdet1 : M.det * Minv.det = 1 := by rw [← Matrix.det_mul, hMM, Matrix.det_one]
  have hm_ne : M.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet1
  have hmap : (Mᵀ.map Complex.ofReal).det = (Mᵀ.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom Mᵀ).symm
  rw [hmap, Matrix.det_transpose]
  exact Complex.ofReal_ne_zero.mpr hm_ne

theorem unitAdj_scalar_int {K : ℕ} (M Minv : Matrix (Fin K) (Fin K) ℝ)
    (hMM : M * Minv = 1) (hMinvM : Minv * M = 1)
    (Lgrad : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hgradH : ∀ h, gradH h = Lgrad h) (P : (Fin K → ℝ) → ℂ) (hP_c : Continuous P) {C : ℝ}
    (hP_bd : ∀ h : Fin K → ℝ, ‖P h‖ ≤ C * (1 + ∑ p : Fin K, (h p) ^ 2)) :
    let u : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ gradH h p - matCLM M h p
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      ((algebraMap ℂ (ComplexGrassmannAlgebra K) (P h)) * corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K ((algebraMap ℂ (ComplexGrassmannAlgebra K) (P h)) *
      corrAdjSusyWeight K 1 1 u gradH h k)) := by
  intro u; let B := Mᵀ.map Complex.ofReal
  have hdiff_eq : ∀ h p, gradH h p - u h p = matCLM M h p := fun h p ↦ by dsimp only [u]; ring
  have hber (h k : Fin K → ℝ) : berezinIntegral K
      ((algebraMap ℂ (ComplexGrassmannAlgebra K) (P h)) * corrAdjSusyWeight K 1 1 u gradH h k) =
      (B.det * P h + ∑ q : Fin K, (0 : ℂ) * (k q : ℂ)) *
        Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
    rw [← Algebra.smul_def, corrAdjSusyWeight_eq_smul_exp, map_smul, map_smul,
      berezinIntegral_exp_quadratic, unitAdj_mat_eq M Lgrad gradH hgradH h, smul_eq_mul,
      smul_eq_mul]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]; ring
  simp_rw [hber]; refine ⟨fun h ↦ (unitAdj_k_affine_int M u gradH hdiff_eq h _ _).1, ?_⟩
  simp_rw [(unitAdj_k_affine_int M u gradH hdiff_eq _ _ _).2]
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
  let cK : ℂ := ∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)
  have heq : (fun h : Fin K → ℝ ↦ cK * (B.det * P h) *
        Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) =
      fun h ↦ (cK * B.det * P h) *
        Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4) := funext fun _ ↦ by ring
  rw [heq]
  exact (linearInv_poly_cexp_int_and_eq M Minv hMM hMinvM (fun h ↦ cK * B.det * P h)
    (continuous_const.mul hP_c) (C := ‖cK * B.det‖ * max C 0) fun h ↦ by
      rw [norm_mul (cK * B.det) (P h)]
      have hnn : 0 ≤ 1 + ∑ p : Fin K, (h p) ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_left ((hP_bd h).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hnn))
        (norm_nonneg (cK * B.det))).trans_eq (by ring)).1

theorem unitAdj_hat_int {K : ℕ} [NeZero K] (M Minv : Matrix (Fin K) (Fin K) ℝ)
    (hMM : M * Minv = 1) (hMinvM : Minv * M = 1)
    (Lgrad : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hgradH : ∀ h, gradH h = Lgrad h) (p₁ q : Fin K) :
    let u : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ gradH h p - matCLM M h p
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      (((1 : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((1 : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) * corrAdjSusyWeight K 1 1 u gradH h k)) := by
  intro u; let B := Mᵀ.map Complex.ofReal
  have hdiff_eq : ∀ h p, gradH h p - u h p = matCLM M h p := fun h p ↦ by dsimp only [u]; ring
  have hber (h k : Fin K → ℝ) :
      berezinIntegral K (((1 : ℂ) • (hAlg K p₁ h k * hHatAlg K q h k)) *
        corrAdjSusyWeight K 1 1 u gradH h k) =
        ((0 : ℂ) + ∑ r : Fin K, (if r = q then B.det * (h p₁ : ℂ) * Complex.I else 0) *
          (k r : ℂ)) * Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
    rw [one_smul, hAlg_def, hHatAlg_def, ← map_mul, ← Algebra.smul_def,
      corrAdjSusyWeight_eq_smul_exp, map_smul, map_smul, berezinIntegral_exp_quadratic,
      unitAdj_mat_eq M Lgrad gradH hgradH h, smul_eq_mul, smul_eq_mul]
    simp only [zero_add, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [hber]; refine ⟨fun h ↦ (unitAdj_k_affine_int M u gradH hdiff_eq h _ _).1, ?_⟩
  simp_rw [(unitAdj_k_affine_int M u gradH hdiff_eq _ _ _).2]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_sub]
  let Lsum : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) := (Lgrad - matCLM M) + Lgrad
  have hLsum (h : Fin K → ℝ) : (u h q : ℂ) + (gradH h q : ℂ) = (Lsum h q : ℂ) := by
    have h1 : gradH h q = Lgrad h q := congrFun (hgradH h) q
    dsimp only [u, Lsum]; simp [h1]
  let cK : ℂ := ∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)
  let α : ℂ := cK * (-(Complex.I / 2) * (B.det * Complex.I))
  have heq : (fun h : Fin K → ℝ ↦ cK * -(Complex.I / 2 *
        (B.det * (h p₁ : ℂ) * Complex.I * ((u h q : ℂ) + (gradH h q : ℂ)))) *
        Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) =
      fun h ↦ (α * ((h p₁ : ℂ) * (Lsum h q : ℂ))) *
        Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4) := funext fun h ↦ by
    rw [hLsum]; dsimp only [α]; ring
  rw [heq]
  have hP_c : Continuous fun h : Fin K → ℝ ↦ α * ((h p₁ : ℂ) * (Lsum h q : ℂ)) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_apply p₁)).mul
      (Complex.continuous_ofReal.comp ((continuous_apply q).comp Lsum.continuous)))
  exact (linearInv_poly_cexp_int_and_eq M Minv hMM hMinvM _ hP_c
    (C := ‖α‖ * (‖Lsum‖ + 1)) fun h ↦ by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (finK_clm_quad_bd Lsum p₁ q h) (norm_nonneg α)).trans_eq
        (by ring)).1

theorem unitAdj_grass_int {K : ℕ} (M Minv : Matrix (Fin K) (Fin K) ℝ)
    (hMM : M * Minv = 1) (hMinvM : Minv * M = 1)
    (Lgrad : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hgradH : ∀ h, gradH h = Lgrad h) (p₁ q : Fin K) :
    let u : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ gradH h p - matCLM M h p
    (∀ h, Integrable (fun k ↦ berezinIntegral K
      (((1 : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 1 u gradH h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((1 : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 1 u gradH h k)) := by
  intro u; let B := Mᵀ.map Complex.ofReal
  have hdiff_eq : ∀ h p, gradH h p - u h p = matCLM M h p := fun h p ↦ by dsimp only [u]; ring
  have hber (h k : Fin K → ℝ) :
      berezinIntegral K (((1 : ℂ) • (grassmannConjGen K p₁ * grassmannGen K q)) *
        corrAdjSusyWeight K 1 1 u gradH h k) =
        (B.adjugate q p₁ + ∑ r : Fin K, (0 : ℂ) * (k r : ℂ)) *
          Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
    rw [one_smul, corrAdjSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
      berezinIntegral_conjGen_mul_gen_exp_quadratic, unitAdj_mat_eq M Lgrad gradH hgradH h,
      smul_eq_mul]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]; ring
  simp_rw [hber]; refine ⟨fun h ↦ (unitAdj_k_affine_int M u gradH hdiff_eq h _ _).1, ?_⟩
  simp_rw [(unitAdj_k_affine_int M u gradH hdiff_eq _ _ _).2]
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
  let cK : ℂ := ∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)
  exact (linearInv_poly_cexp_int_and_eq M Minv hMM hMinvM (fun _ ↦ cK * B.adjugate q p₁)
    continuous_const (C := ‖cK * B.adjugate q p₁‖) fun h ↦
      le_mul_of_one_le_right (norm_nonneg _) (by
        have hnn : 0 ≤ ∑ p : Fin K, (h p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith)).1

theorem unitAdj_hibp {K : ℕ} [NeZero K] (M Minv : Matrix (Fin K) (Fin K) ℝ)
    (hMM : M * Minv = 1) (hMinvM : Minv * M = 1)
    (Lgrad : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hgradH : ∀ h, gradH h = Lgrad h) (p₁ q r : Fin K) :
    let u : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ gradH h p - matCLM M h p
    IsHIBPAdmissible K (fun h k ↦ ((1 : ℂ) • grassmannConjGen K r) *
      ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 1 u gradH h k)) := by
  intro u; let LuCLM := Lgrad - matCLM M; let B := Mᵀ.map Complex.ofReal
  let F : Superfield K := fun h k ↦ ((1 : ℂ) • grassmannConjGen K r) *
    ((hAlg K p₁ h k * grassmannGen K q) * corrAdjSusyWeight K 1 1 u gradH h k)
  let a : (Fin K → ℝ) → ℂ := fun h ↦ B.adjugate q r * (h p₁ : ℂ)
  have hdiff_eq : ∀ h p, gradH h p - u h p = matCLM M h p := fun h p ↦ by dsimp only [u]; ring
  have hF (h k : Fin K → ℝ) :
      berezinIntegral K (F h k) = a h * Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
    have hmul : F h k = (h p₁ : ℂ) • ((grassmannConjGen K r * grassmannGen K q) *
        corrAdjSusyWeight K 1 1 u gradH h k) := by
      dsimp only [F]
      rw [one_smul, hAlg_def, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [hmul, map_smul, corrAdjSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
      berezinIntegral_conjGen_mul_gen_exp_quadratic, unitAdj_mat_eq M Lgrad gradH hgradH h,
      smul_eq_mul, smul_eq_mul]; dsimp only [a]; ring
  have ha_fd' (h : Fin K → ℝ) : HasFDerivAt a (B.adjugate q r •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) p₁)))
      h := (Complex.ofRealCLM.hasFDerivAt.comp h
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) p₁).hasFDerivAt).const_mul _
  have ha_diff : ∀ h, DifferentiableAt ℝ a h := fun h ↦ (ha_fd' h).differentiableAt
  have ha_fd (h : Fin K → ℝ) (s : Fin K) :
      fderiv ℝ a h (Pi.single s 1) = if p₁ = s then B.adjugate q r else 0 := by
    rw [(ha_fd' h).fderiv]; simp [Pi.single_apply, apply_ite Complex.ofReal]
  have ha_cont : ∀ s, Continuous fun h ↦ fderiv ℝ a h (Pi.single s 1) := fun s ↦ by
    simp_rw [ha_fd _ s]; exact continuous_const
  have hu_eq : u = fun v p ↦ LuCLM v p := by ext v p; simp [u, LuCLM, hgradH v]
  have hu_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h := fun h p ↦ by
    rw [hu_eq]; exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) p).comp
      LuCLM).differentiableAt
  have hu_fd (h : Fin K → ℝ) (m s : Fin K) :
      fderiv ℝ (fun v ↦ u v m) h (Pi.single s 1) = LuCLM (Pi.single s 1) m := by
    rw [hu_eq]; change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin K ↦ ℝ) m).comp LuCLM) h (Pi.single s 1) = _
    rw [ContinuousLinearMap.fderiv]; rfl
  have hu_cont : ∀ m s, Continuous fun h ↦ fderiv ℝ (fun v ↦ u v m) h (Pi.single s 1) :=
    fun m s ↦ by simp_rw [hu_fd _ m s]; exact continuous_const
  have hg_eq : gradH = fun v p ↦ Lgrad v p := funext fun v ↦ hgradH v
  have hg_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h := fun h p ↦ by
    rw [hg_eq]; exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) p).comp
      Lgrad).differentiableAt
  have hg_fd (h : Fin K → ℝ) (m s : Fin K) :
      fderiv ℝ (fun v ↦ gradH v m) h (Pi.single s 1) = Lgrad (Pi.single s 1) m := by
    rw [hg_eq]; change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin K ↦ ℝ) m).comp Lgrad) h (Pi.single s 1) = _
    rw [ContinuousLinearMap.fderiv]; rfl
  have hg_cont : ∀ m s, Continuous fun h ↦ fderiv ℝ (fun v ↦ gradH v m) h (Pi.single s 1) :=
    fun m s ↦ by simp_rw [hg_fd _ m s]; exact continuous_const
  have hh_int : Integrable (fun h ↦ ∫ k, berezinIntegral K (F h k)) := by
    simp_rw [hF]
    have hber (h k : Fin K → ℝ) : a h * Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) =
        (a h + ∑ _q : Fin K, (0 : ℂ) * (k _q : ℂ)) *
          Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by simp
    simp_rw [hber, (unitAdj_k_affine_int M u gradH hdiff_eq _ _ _).2]
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
    let cK : ℂ := ∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)
    have hP_c : Continuous fun h : Fin K → ℝ ↦ cK * a h :=
      continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_apply p₁)).const_mul _)
    refine (linearInv_poly_cexp_int_and_eq M Minv hMM hMinvM (fun h ↦ cK * a h) hP_c
      (C := ‖cK * B.adjugate q r‖ + 1) fun h ↦ ?_).1
    have h1 : |h p₁| ≤ 1 + ∑ p : Fin K, (h p) ^ 2 := by
      have hsq : |h p₁| ≤ 1 + (h p₁) ^ 2 := by nlinarith [sq_abs (h p₁), sq_nonneg (|h p₁| - 1)]
      linarith [Finset.single_le_sum (fun p _ ↦ sq_nonneg (h p)) (Finset.mem_univ p₁)]
    have heq' : cK * a h = (cK * B.adjugate q r) * (h p₁ : ℂ) := by dsimp only [a]; ring
    rw [heq', norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg (cK * B.adjugate q r),
      Finset.sum_nonneg (fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg (h p))]
  have hD_pos : ∀ v : Fin K → ℝ, (1 : ℝ) * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q' : Fin K, (1 : Matrix (Fin K) (Fin K) ℝ) p q' * v p * v q' := fun v ↦ by
    simp only [one_mul, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← sq, le_refl]
  refine isHIBPAdmissible_of_factor_corrAdjSusyBos one_pos one_pos hD_pos u gradH F a hF ha_diff
    ha_cont hu_diff hu_cont hg_diff hg_cont hh_int fun s ↦ ?_
  have hd_eq (h k : Fin K → ℝ) : berezinIntegral K (dH K s F h k) =
      (fderiv ℝ a h (Pi.single s 1) +
        a h * ∑ p : Fin K, ((LuCLM (Pi.single s 1) p : ℂ) * (gradH h p : ℂ) +
          (u h p : ℂ) * (Lgrad (Pi.single s 1) p : ℂ)) +
        ∑ p : Fin K, (-a h * Complex.I * ((LuCLM (Pi.single s 1) p : ℂ) +
          (Lgrad (Pi.single s 1) p : ℂ))) * (k p : ℂ)) *
        Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
    rw [berezinIntegral_dH]
    have hug (p : Fin K) : HasFDerivAt (fun v ↦ (u v p : ℂ) * (gradH v p : ℂ))
        ((u h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ gradH v p) h)) +
         (gradH h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ u v p) h))) h :=
      (Complex.ofRealCLM.hasFDerivAt.comp h (hu_diff h p).hasFDerivAt).mul
        (Complex.ofRealCLM.hasFDerivAt.comp h (hg_diff h p).hasFDerivAt)
    have hsum_ug := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K)))
      fun p _ ↦ hug p).const_mul ((1 : ℂ)⁻¹)
    have hk_term (p : Fin K) : HasFDerivAt (fun v ↦ (k p : ℂ) * ((u v p : ℂ) + (gradH v p : ℂ)))
        ((k p : ℂ) • (Complex.ofRealCLM.comp
          (fderiv ℝ (fun v ↦ u v p) h + fderiv ℝ (fun v ↦ gradH v p) h))) h := by
      have hadd := (hu_diff h p).hasFDerivAt.add (hg_diff h p).hasFDerivAt
      refine ((Complex.ofRealCLM.hasFDerivAt.comp h hadd).const_mul (k p : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ ?_) |>.congr_fderiv ?_
      · dsimp [Complex.ofRealCLM_apply]; push_cast; ring
      · ext v; simp
    have hbos_fd : HasFDerivAt (fun v ↦ -corrAdjSusyBos K 1 1 u gradH v k)
        (-(Complex.I • ∑ p : Fin K, (k p : ℂ) • (Complex.ofRealCLM.comp
            (fderiv ℝ (fun v ↦ u v p) h + fderiv ℝ (fun v ↦ gradH v p) h))) +
          ((1 : ℂ)⁻¹) • ∑ p : Fin K,
            ((u h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ gradH v p) h)) +
             (gradH h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ u v p) h)))) h := by
      have hI := ((HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K)))
        fun p _ ↦ hk_term p).const_mul Complex.I).add_const
        ((1 : ℂ) * ∑ p, ∑ q', ((1 : Matrix (Fin K) (Fin K) ℝ) p q' : ℂ) * (k p : ℂ) * (k q' : ℂ))
      have heq : (fun v ↦ -corrAdjSusyBos K 1 1 u gradH v k) = fun v ↦
          -(Complex.I * ∑ p, (k p : ℂ) * ((u v p : ℂ) + (gradH v p : ℂ)) +
            (1 : ℂ) * ∑ p, ∑ q', ((1 : Matrix (Fin K) (Fin K) ℝ) p q' : ℂ) * (k p : ℂ) *
              (k q' : ℂ)) +
          ((1 : ℂ)⁻¹) * ∑ p, (u v p : ℂ) * (gradH v p : ℂ) := funext fun v ↦ by
        have h1 (p : Fin K) : (u v p : ℂ) +
            ∑ q', ((1 : Matrix (Fin K) (Fin K) ℝ) p q' : ℂ) * (gradH v q' : ℂ) =
              (u v p : ℂ) + (gradH v p : ℂ) := by
          simp [Matrix.one_apply, apply_ite Complex.ofReal]
        simp only [corrAdjSusyBos_def, h1, Complex.ofReal_one, inv_one, one_mul, mul_add,
          Finset.sum_add_distrib]
        ring
      rw [heq]; exact hI.fun_neg.add hsum_ug
    have hprod := ((ha_diff h).hasFDerivAt.mul (HasFDerivAt.cexp hbos_fd)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ hF v k)
    rw [hprod.fderiv]
    simp only [add_apply, neg_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, inv_one, one_mul, hu_fd, hg_fd, Complex.ofReal_add]
    have hsum1 : a h * (Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) *
        ∑ x : Fin K, ((u h x : ℂ) * (Lgrad (Pi.single s 1) x : ℂ) +
          (gradH h x : ℂ) * (LuCLM (Pi.single s 1) x : ℂ))) =
        (a h * ∑ p : Fin K, ((LuCLM (Pi.single s 1) p : ℂ) * (gradH h p : ℂ) +
          (u h p : ℂ) * (Lgrad (Pi.single s 1) p : ℂ))) *
          Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
      calc _ = ∑ x : Fin K, a h * (Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) *
            ((u h x : ℂ) * (Lgrad (Pi.single s 1) x : ℂ) +
              (gradH h x : ℂ) * (LuCLM (Pi.single s 1) x : ℂ))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ p : Fin K, a h * ((LuCLM (Pi.single s 1) p : ℂ) * (gradH h p : ℂ) +
              (u h p : ℂ) * (Lgrad (Pi.single s 1) p : ℂ)) *
              Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) :=
            Finset.sum_congr rfl fun p _ ↦ by ring
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsum2 : a h * (Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) *
        -(Complex.I * ∑ x : Fin K, (k x : ℂ) * ((LuCLM (Pi.single s 1) x : ℂ) +
          (Lgrad (Pi.single s 1) x : ℂ)))) =
        (∑ p : Fin K, (-a h * Complex.I * ((LuCLM (Pi.single s 1) p : ℂ) +
          (Lgrad (Pi.single s 1) p : ℂ))) * (k p : ℂ)) *
          Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
      calc _ = ∑ x : Fin K, a h * (Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) *
            -(Complex.I * ((k x : ℂ) * ((LuCLM (Pi.single s 1) x : ℂ) +
              (Lgrad (Pi.single s 1) x : ℂ))))) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = ∑ p : Fin K, (-a h * Complex.I * ((LuCLM (Pi.single s 1) p : ℂ) +
              (Lgrad (Pi.single s 1) p : ℂ))) * (k p : ℂ) *
              Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) :=
            Finset.sum_congr rfl fun p _ ↦ by ring
        _ = _ := by rw [← Finset.sum_mul]
    rw [mul_add (Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k)), mul_add (a h), hsum1, hsum2]
    ring
  simp_rw [hd_eq, (unitAdj_k_affine_int M u gradH hdiff_eq _ _ _).2]
  let cK : ℂ := ∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)
  let cs : ℂ := if p₁ = s then B.adjugate q r else 0
  let P : (Fin K → ℝ) → ℂ := fun h ↦ cK * ((cs + a h * ∑ p : Fin K,
    ((LuCLM (Pi.single s 1) p : ℂ) * (gradH h p : ℂ) +
      (u h p : ℂ) * (Lgrad (Pi.single s 1) p : ℂ))) -
    Complex.I / 2 * ∑ p : Fin K, (-a h * Complex.I * ((LuCLM (Pi.single s 1) p : ℂ) +
      (Lgrad (Pi.single s 1) p : ℂ))) * (u h p + gradH h p : ℂ))
  have hP_eq : (fun h : Fin K → ℝ ↦ cK * ((fderiv ℝ a h (Pi.single s 1) +
        a h * ∑ p : Fin K, ((LuCLM (Pi.single s 1) p : ℂ) * (gradH h p : ℂ) +
          (u h p : ℂ) * (Lgrad (Pi.single s 1) p : ℂ))) -
      Complex.I / 2 * ∑ p : Fin K, (-a h * Complex.I * ((LuCLM (Pi.single s 1) p : ℂ) +
        (Lgrad (Pi.single s 1) p : ℂ))) * (u h p + gradH h p : ℂ)) *
      Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) =
      fun h ↦ P h * Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4) :=
    funext fun h ↦ by simp only [P, ha_fd h s, cs]
  rw [hP_eq]
  have hP_c : Continuous P := by
    have ha_c : Continuous a := continuous_iff_continuousAt.mpr fun h ↦ (ha_diff h).continuousAt
    have hu_c (p : Fin K) : Continuous fun h ↦ (u h p : ℂ) := Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun h ↦ (hu_diff h p).continuousAt)
    have hg_c (p : Fin K) : Continuous fun h ↦ (gradH h p : ℂ) := Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun h ↦ (hg_diff h p).continuousAt)
    dsimp only [P]; fun_prop
  let M_g := ‖Lgrad‖ + 1; let M_u := ‖LuCLM‖ + 1
  let C_b := ∑ p : Fin K, (|LuCLM (Pi.single s 1) p| + |Lgrad (Pi.single s 1) p|)
  let Ctot := ‖cK‖ * (‖cs‖ + ‖B.adjugate q r‖ * C_b * (M_g + M_u) +
    (1 / 2 : ℝ) * ‖B.adjugate q r‖ * C_b * (M_u + M_g) + 1)
  refine (linearInv_poly_cexp_int_and_eq M Minv hMM hMinvM P hP_c (C := Ctot) fun h ↦ ?_).1
  have hsum_nn : 0 ≤ ∑ p : Fin K, (h p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hMg0 : 0 ≤ M_g := by dsimp only [M_g]; positivity
  have hMu0 : 0 ≤ M_u := by dsimp only [M_u]; positivity
  have hbd_g (p : Fin K) : ‖(h p₁ : ℂ) * (gradH h p : ℂ)‖ ≤ M_g * (1 + ∑ q', (h q') ^ 2) := by
    have heqg := congrFun (hgradH h) p; rw [heqg]; exact finK_clm_quad_bd Lgrad p₁ p h
  have hbd_u (p : Fin K) : ‖(h p₁ : ℂ) * (u h p : ℂ)‖ ≤ M_u * (1 + ∑ q', (h q') ^ 2) := by
    have hequ := congrFun (congrFun hu_eq h) p; rw [hequ]; exact finK_clm_quad_bd LuCLM p₁ p h
  have h1 : ‖a h * ∑ p : Fin K, ((LuCLM (Pi.single s 1) p : ℂ) * (gradH h p : ℂ) +
      (u h p : ℂ) * (Lgrad (Pi.single s 1) p : ℂ))‖ ≤
      ‖B.adjugate q r‖ * C_b * (M_g + M_u) * (1 + ∑ q', (h q') ^ 2) := by
    have hrw : a h * ∑ p : Fin K, ((LuCLM (Pi.single s 1) p : ℂ) * (gradH h p : ℂ) +
        (u h p : ℂ) * (Lgrad (Pi.single s 1) p : ℂ)) = B.adjugate q r * ∑ p : Fin K,
          ((LuCLM (Pi.single s 1) p : ℂ) * ((h p₁ : ℂ) * (gradH h p : ℂ)) +
            (Lgrad (Pi.single s 1) p : ℂ) * ((h p₁ : ℂ) * (u h p : ℂ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only [a]; ring
    rw [hrw, norm_mul]
    have hsum_le : ‖∑ p : Fin K, ((LuCLM (Pi.single s 1) p : ℂ) * ((h p₁ : ℂ) * (gradH h p : ℂ)) +
          (Lgrad (Pi.single s 1) p : ℂ) * ((h p₁ : ℂ) * (u h p : ℂ)))‖ ≤
        C_b * (M_g + M_u) * (1 + ∑ q', (h q') ^ 2) := by
      calc _ ≤ ∑ p : Fin K, ‖(LuCLM (Pi.single s 1) p : ℂ) * ((h p₁ : ℂ) * (gradH h p : ℂ)) +
            (Lgrad (Pi.single s 1) p : ℂ) * ((h p₁ : ℂ) * (u h p : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ p : Fin K, (|LuCLM (Pi.single s 1) p| * (M_g * (1 + ∑ q', (h q') ^ 2)) +
            |Lgrad (Pi.single s 1) p| * (M_u * (1 + ∑ q', (h q') ^ 2))) := by
          refine Finset.sum_le_sum fun p _ ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hbd_g p) (abs_nonneg _)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hbd_u p) (abs_nonneg _)
        _ ≤ ∑ p : Fin K, (|LuCLM (Pi.single s 1) p| + |Lgrad (Pi.single s 1) p|) *
              ((M_g + M_u) * (1 + ∑ q', (h q') ^ 2)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have h12 : |LuCLM (Pi.single s 1) p| * M_g + |Lgrad (Pi.single s 1) p| * M_u ≤
              (|LuCLM (Pi.single s 1) p| + |Lgrad (Pi.single s 1) p|) * (M_g + M_u) := by
            nlinarith [abs_nonneg (LuCLM (Pi.single s 1) p), abs_nonneg (Lgrad (Pi.single s 1) p)]
          calc _ = (|LuCLM (Pi.single s 1) p| * M_g + |Lgrad (Pi.single s 1) p| * M_u) *
                  (1 + ∑ q', (h q') ^ 2) := by ring
            _ ≤ _ := (mul_le_mul_of_nonneg_right h12 (by linarith)).trans_eq (by ring)
        _ = C_b * (M_g + M_u) * (1 + ∑ q', (h q') ^ 2) := by
          rw [← Finset.sum_mul]; dsimp only [C_b]; ring
    exact (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)).trans_eq (by ring)
  have h2 : ‖Complex.I / 2 * ∑ p : Fin K, (-a h * Complex.I *
      ((LuCLM (Pi.single s 1) p : ℂ) + (Lgrad (Pi.single s 1) p : ℂ))) *
      (u h p + gradH h p : ℂ)‖ ≤
      (1 / 2 : ℝ) * ‖B.adjugate q r‖ * C_b * (M_u + M_g) * (1 + ∑ q', (h q') ^ 2) := by
    have hrw : Complex.I / 2 * ∑ p : Fin K, (-a h * Complex.I *
        ((LuCLM (Pi.single s 1) p : ℂ) + (Lgrad (Pi.single s 1) p : ℂ))) *
        (u h p + gradH h p : ℂ) = ((1 / 2 : ℂ) * B.adjugate q r) * ∑ p : Fin K,
          ((LuCLM (Pi.single s 1) p : ℂ) + (Lgrad (Pi.single s 1) p : ℂ)) *
            ((h p₁ : ℂ) * (u h p : ℂ) + (h p₁ : ℂ) * (gradH h p : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [a]
      calc _ = -(Complex.I * Complex.I) / 2 * B.adjugate q r * (↑(LuCLM (Pi.single s 1) p) +
            ↑(Lgrad (Pi.single s 1) p)) * (↑(h p₁) * ↑(u h p) + ↑(h p₁) * ↑(gradH h p)) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [hrw, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hsum_le : ‖∑ p : Fin K, ((LuCLM (Pi.single s 1) p : ℂ) + (Lgrad (Pi.single s 1) p : ℂ)) *
          ((h p₁ : ℂ) * (u h p : ℂ) + (h p₁ : ℂ) * (gradH h p : ℂ))‖ ≤
        C_b * (M_u + M_g) * (1 + ∑ q', (h q') ^ 2) := by
      calc _ ≤ ∑ p : Fin K, ‖((LuCLM (Pi.single s 1) p : ℂ) + (Lgrad (Pi.single s 1) p : ℂ)) *
            ((h p₁ : ℂ) * (u h p : ℂ) + (h p₁ : ℂ) * (gradH h p : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ p : Fin K, (|LuCLM (Pi.single s 1) p| + |Lgrad (Pi.single s 1) p|) *
              ((M_u + M_g) * (1 + ∑ q', (h q') ^ 2)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_; rw [norm_mul]
          refine mul_le_mul ?_ ((norm_add_le _ _).trans (by linarith [hbd_u p, hbd_g p]))
            (norm_nonneg _) (by positivity)
          rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact abs_add_le _ _
        _ = C_b * (M_u + M_g) * (1 + ∑ q', (h q') ^ 2) := by
          rw [← Finset.sum_mul]; dsimp only [C_b]; ring
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have hcs : ‖cs‖ ≤ ‖cs‖ * (1 + ∑ q', (h q') ^ 2) :=
    le_mul_of_one_le_right (norm_nonneg cs) (by linarith)
  have htri := (norm_sub_le (cs + a h * ∑ p : Fin K, ((LuCLM (Pi.single s 1) p : ℂ) *
      (gradH h p : ℂ) + (u h p : ℂ) * (Lgrad (Pi.single s 1) p : ℂ)))
    (Complex.I / 2 * ∑ p : Fin K, (-a h * Complex.I * ((LuCLM (Pi.single s 1) p : ℂ) +
      (Lgrad (Pi.single s 1) p : ℂ))) * (u h p + gradH h p : ℂ))).trans
    (add_le_add (norm_add_le cs _) le_rfl)
  dsimp only [P, Ctot]; rw [norm_mul, mul_assoc ‖cK‖]
  exact mul_le_mul_of_nonneg_left (by linarith [htri, h1, h2, hcs]) (norm_nonneg cK)

theorem unitAdj_odd_h_eq_zero {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (Lgrad : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hgradH : ∀ h, gradH h = Lgrad h) (p₁ : Fin K) :
    let u : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ gradH h p - matCLM M h p
    pathExpectation K (corrAdjSusyWeight K 1 1 u gradH) (fun h k ↦ hAlg K p₁ h k) = 0 := by
  intro u; let B := Mᵀ.map Complex.ofReal
  have hdiff_eq : ∀ h p, gradH h p - u h p = matCLM M h p := fun h p ↦ by dsimp only [u]; ring
  have hber (h k : Fin K → ℝ) : berezinIntegral K (hAlg K p₁ h k *
      corrAdjSusyWeight K 1 1 u gradH h k) = (B.det * (h p₁ : ℂ) + ∑ _q : Fin K, (0 : ℂ) *
        (k _q : ℂ)) * Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
    rw [hAlg_def, ← Algebra.smul_def, corrAdjSusyWeight_eq_smul_exp, map_smul, map_smul,
      berezinIntegral_exp_quadratic, unitAdj_mat_eq M Lgrad gradH hgradH h, smul_eq_mul,
      smul_eq_mul]; simp only [zero_mul, Finset.sum_const_zero, add_zero]; ring
  rw [pathExpectation_def, pathIntegral_def]
  simp_rw [hber, (unitAdj_k_affine_int M u gradH hdiff_eq _ _ _).2]
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
  let cK : ℂ := ∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)
  let g : (Fin K → ℝ) → ℂ := fun h ↦ cK * (B.det * (h p₁ : ℂ)) *
    Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)
  have hneg : (∫ h : Fin K → ℝ, g (-h)) = ∫ h : Fin K → ℝ, g h :=
    (Measure.measurePreserving_neg (volume : Measure (Fin K → ℝ))).integral_comp
      (MeasurableEquiv.neg (Fin K → ℝ)).measurableEmbedding g
  have hg_neg : (fun h : Fin K → ℝ ↦ g (-h)) = fun h ↦ -g h := funext fun h ↦ by
    have hMneg (p : Fin K) : matCLM M (-h) p = -matCLM M h p := by rw [(matCLM M).map_neg]; rfl
    simp only [g, Pi.neg_apply, Complex.ofReal_neg, hMneg, neg_sq]; ring
  change (∫ h : Fin K → ℝ, g h) = 0; rw [hg_neg, integral_neg] at hneg
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination -hneg)

theorem unitAdj_quad_ne_zero {K : ℕ} (M Minv : Matrix (Fin K) (Fin K) ℝ)
    (hMM : M * Minv = 1) (hMinvM : Minv * M = 1)
    (Lgrad : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hgradH : ∀ h, gradH h = Lgrad h) (p₁ : Fin K)
    (P : (Fin K → ℝ) → ℂ) (γ : ℂ) (q : Fin K → ℂ)
    (hP : ∀ h : Fin K → ℝ, P h = γ + (h p₁ : ℂ) * ∑ s : Fin K, q s * (h s : ℂ))
    (hres : γ + 2 * ∑ a : Fin K, ∑ s : Fin K, q s * (Minv p₁ a : ℂ) * (Minv s a : ℂ) ≠ 0) :
    let u : (Fin K → ℝ) → Fin K → ℝ := fun h p ↦ gradH h p - matCLM M h p
    pathExpectation K (corrAdjSusyWeight K 1 1 u gradH)
      (fun h _ ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (P h)) ≠ 0 := by
  intro u; let B := Mᵀ.map Complex.ofReal
  have hdiff_eq : ∀ h p, gradH h p - u h p = matCLM M h p := fun h p ↦ by dsimp only [u]; ring
  have hber (h k : Fin K → ℝ) :
      berezinIntegral K ((algebraMap ℂ (ComplexGrassmannAlgebra K) (P h)) *
        corrAdjSusyWeight K 1 1 u gradH h k) =
        (B.det * P h + ∑ _q : Fin K, (0 : ℂ) * (k _q : ℂ)) *
          Complex.exp (-corrAdjSusyBos K 1 1 u gradH h k) := by
    rw [← Algebra.smul_def, corrAdjSusyWeight_eq_smul_exp, map_smul, map_smul,
      berezinIntegral_exp_quadratic, unitAdj_mat_eq M Lgrad gradH hgradH h, smul_eq_mul,
      smul_eq_mul]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]; ring
  rw [pathExpectation_def, pathIntegral_def]
  simp_rw [hber, (unitAdj_k_affine_int M u gradH hdiff_eq _ _ _).2]
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
  let cK : ℂ := ∏ _p : Fin K, (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)
  have hcK : cK ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      one_ne_zero))
  have hdet_ne : B.det ≠ 0 := by
    have h := unitAdj_det_ne_zero M Minv hMM Lgrad gradH hgradH 0
    rwa [unitAdj_mat_eq M Lgrad gradH hgradH 0] at h
  let Q : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun r s ↦ if r = p₁ then q s else 0
  have heq : (fun h : Fin K → ℝ ↦ cK * (B.det * P h) *
        Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) =
      fun h ↦ (cK * B.det) • ((γ + ∑ r : Fin K, ∑ s : Fin K, Q r s * (h r : ℂ) * (h s : ℂ)) *
        Complex.exp (-∑ p : Fin K, (matCLM M h p : ℂ) ^ 2 / 4)) := funext fun h ↦ by
    rw [hP h]
    have hq : ∑ r : Fin K, ∑ s : Fin K, Q r s * (h r : ℂ) * (h s : ℂ) =
        (h p₁ : ℂ) * ∑ s : Fin K, q s * (h s : ℂ) := by
      rw [Finset.sum_comm]
      simp only [Q, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
    rw [hq, smul_eq_mul]; ring
  rw [heq, integral_smul, smul_eq_mul]
  have hQ_res : γ + 2 * ∑ a : Fin K, ∑ r : Fin K, ∑ s : Fin K,
      Q r s * (Minv r a : ℂ) * (Minv s a : ℂ) ≠ 0 := by
    have hsum : (∑ a : Fin K, ∑ r : Fin K, ∑ s : Fin K,
        Q r s * (Minv r a : ℂ) * (Minv s a : ℂ)) =
        ∑ a : Fin K, ∑ s : Fin K, q s * (Minv p₁ a : ℂ) * (Minv s a : ℂ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; simp [Q, Matrix.of_apply, ite_mul, zero_mul]
    rwa [hsum]
  exact mul_ne_zero (mul_ne_zero hcK hdet_ne)
    (linearInv_quad_form_ne_zero M Minv hMM hMinvM γ Q hQ_res)

end WitnessEvaluators

end Papers.arxiv_2101_08766
