module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Blanes, F. Casas, A. Escorihuela-Tomàs,
   "Applying splitting methods with complex coefficients to the numerical integration of unitary
   problems", arXiv:2104.02412 (v2), https://arxiv.org/abs/2104.02412. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ComplexSplitting
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Normed

/-!
# Concrete Complex Splitting Schemes and Real-Projection Order Boost

Formalization of Section 1 and the complex-`a` / real-projection schemes of Section 4 of
Blanes–Casas–Escorihuela-Tomàs (`Schro-RC-R1tex.tex:206-297, 676-689`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_02412

open scoped Topology
open Filter Asymptotics NumericalAnalysis

/-! ### Private Helpers -/

private lemma isTripleCompOrder4_of_palindromic_cube {g c : ℂ}
    (hc3 : c ^ 3 = 2) (hgc : (2 - c) * g = 1) : IsTripleCompOrder4 ![g, 1 - 2 * g, g] := by
  have hg1 : 1 - 2 * g = -c * g := by linear_combination -hgc
  refine ⟨by rw [Fin.sum_univ_three]; simp; ring, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    rw [hg1, show g ^ 3 + (-c * g) ^ 3 + g ^ 3 = (2 - c ^ 3) * g ^ 3 by ring, hc3]; ring
  · rw [Fin.sum_univ_three]
    simp only [Finset.sum_filter, Fin.sum_univ_three, Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    norm_num; ring

private lemma sum_pow_five_of_palindromic_cube {g c : ℂ}
    (hc3 : c ^ 3 = 2) (hgc : (2 - c) * g = 1) :
    (∑ j : Fin 3, (![g, 1 - 2 * g, g] : Fin 3 → ℂ) j ^ 5) = 2 * (1 - c ^ 2) * g ^ 5 := by
  have hg1 : 1 - 2 * g = -c * g := by linear_combination -hgc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  rw [hg1, show g ^ 5 + (-c * g) ^ 5 + g ^ 5 = (2 - c ^ 3 * c ^ 2) * g ^ 5 by ring, hc3]; ring

private lemma strangCompose3_isPalindromic_of_eq {γ : Fin 3 → ℂ} (h : γ 2 = γ 0) :
    (strangCompose3 γ).IsPalindromic := by
  rw [strangCompose3_def]
  exact ⟨fun j ↦ by fin_cases j <;> simp [h],
   fun j ↦ by fin_cases j <;> simp [h, add_comm]⟩

private lemma strangCompose3_isConsistent_of_sum {γ : Fin 3 → ℂ}
    (h : ∑ j : Fin 3, γ j = 1) : (strangCompose3 γ).IsConsistent := by
  simp only [Fin.sum_univ_three] at h
  rw [strangCompose3_def]
  refine ⟨by simp [Fin.sum_univ_three, h], ?_⟩
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h

private lemma pair_isOrder3_of_eq {m n : ℕ} (hmn : m = n)
    {P : PairSplittingScheme m} {Q : PairSplittingScheme n}
    (ha : ∀ j : Fin n, P.a ⟨j.val, hmn ▸ j.isLt⟩ = Q.a j)
    (hb : ∀ j : Fin n, P.b ⟨j.val, hmn ▸ j.isLt⟩ = Q.b j)
    (hQ : Q.IsOrder3) : P.IsOrder3 := by
  subst hmn; exact (PairSplittingScheme.ext (funext ha) (funext hb)) ▸ hQ

private lemma pair_isOrder4_of_eq {m n : ℕ} (hmn : m = n)
    {P : PairSplittingScheme m} {Q : PairSplittingScheme n}
    (ha : ∀ j : Fin n, P.a ⟨j.val, hmn ▸ j.isLt⟩ = Q.a j)
    (hb : ∀ j : Fin n, P.b ⟨j.val, hmn ▸ j.isLt⟩ = Q.b j)
    (hQ : Q.IsOrder4) : P.IsOrder4 := by
  subst hmn; exact (PairSplittingScheme.ext (funext ha) (funext hb)) ▸ hQ

private def prefA {m : ℕ} (P : PairSplittingScheme m) (i : Fin m) : ℂ :=
  ∑ j : Fin m, if j.val ≤ i.val then P.a j else 0
private def prefALt {m : ℕ} (P : PairSplittingScheme m) (i : Fin m) : ℂ :=
  ∑ j : Fin m, if j.val < i.val then P.a j else 0
private def suffB {m : ℕ} (P : PairSplittingScheme m) (i : Fin m) : ℂ :=
  ∑ j : Fin m, if i.val ≤ j.val then P.b j else 0

private lemma isOrder3_of_aux {m : ℕ} (P : PairSplittingScheme m)
    (ha : ∑ i : Fin m, P.a i = 1) (hb : ∑ i : Fin m, P.b i = 1)
    (h2 : ∑ i : Fin m, P.b i * prefA P i = 1 / 2)
    (h3a : ∑ i : Fin m, P.b i * prefA P i ^ 2 = 1 / 3)
    (h3b : ∑ i : Fin m, P.a i * suffB P i ^ 2 = 1 / 3) : P.IsOrder3 := by
  simp only [prefA, suffB, ← Finset.sum_filter, ← Fin.le_def] at h2 h3a h3b
  exact ⟨⟨⟨ha, hb⟩, h2⟩, h3a, h3b⟩

private lemma isOrder4_of_aux {m : ℕ} (P : PairSplittingScheme m) (h3 : P.IsOrder3)
    (h4a : ∑ i : Fin m, P.b i * prefA P i ^ 3 = 1 / 4)
    (h4b : ∑ i : Fin m, P.a i * suffB P i ^ 3 = 1 / 4)
    (h4c : (∑ i : Fin m, P.a i ^ 2 * suffB P i ^ 2) +
      2 * ∑ i : Fin m, P.a i * prefALt P i * suffB P i ^ 2 = 1 / 6) : P.IsOrder4 := by
  simp only [prefA, prefALt, suffB, ← Finset.sum_filter, ← Fin.le_def, ← Fin.lt_def] at h4a h4b h4c
  exact ⟨h3, h4a, h4b, h4c⟩

/-! ### Section 1: Triple-Composition Fourth-Order Schemes -/

/-- Step weights `γ` for Yoshida's real 4th-order scheme (`Schro-RC-R1tex.tex:229-230`). -/
@[expose, nolint defsWithUnderscore]
def yoshida4Gamma : Fin 3 → ℂ :=
  let g : ℂ := 1 / (2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)); ![g, 1 - 2 * g, g]
theorem yoshida4Gamma_def : yoshida4Gamma =
    let g : ℂ := 1 / (2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)); ![g, 1 - 2 * g, g] := rfl
@[simp] theorem yoshida4Gamma_apply (j : Fin 3) : yoshida4Gamma j =
    (let g : ℂ := 1 / (2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)); ![g, 1 - 2 * g, g]) j := rfl

/-- Yoshida's real 4th-order splitting scheme `\mathcal{S}^{[4]}` (`Schro-RC-R1tex.tex:229-232`). -/
@[expose, nolint defsWithUnderscore]
def yoshida4Scheme : ComplexSplittingScheme 3 := strangCompose3 yoshida4Gamma
theorem yoshida4Scheme_def : yoshida4Scheme = strangCompose3 yoshida4Gamma := rfl

private lemma cbrt2_real_cube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
private lemma cbrt2_complex_cube : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) ^ 3 = 2 := by
  exact_mod_cast cbrt2_real_cube
private lemma two_sub_cbrt2_ne_zero : (2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) ≠ 0 := by
  have hc : (2 : ℝ) ^ (1 / 3 : ℝ) < 2 :=
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [cbrt2_real_cube]; norm_num)
  intro h; have hre := congrArg Complex.re h; simp at hre; linarith

theorem yoshida4Gamma_isTripleCompOrder4 : IsTripleCompOrder4 yoshida4Gamma :=
  isTripleCompOrder4_of_palindromic_cube cbrt2_complex_cube
    (mul_one_div_cancel two_sub_cbrt2_ne_zero)
theorem yoshida4Scheme_isPalindromic : yoshida4Scheme.IsPalindromic :=
  strangCompose3_isPalindromic_of_eq rfl
theorem yoshida4Scheme_isRealCoeffs : yoshida4Scheme.IsRealCoeffs := by
  rw [yoshida4Scheme_def, strangCompose3_def]
  exact ⟨fun j ↦ by fin_cases j <;> simp [yoshida4Gamma],
    fun j ↦ by fin_cases j <;> simp [yoshida4Gamma]⟩
theorem yoshida4Scheme_isConsistent : yoshida4Scheme.IsConsistent :=
  strangCompose3_isConsistent_of_sum yoshida4Gamma_isTripleCompOrder4.1
theorem yoshida4Scheme_toPair_isOrder4 : yoshida4Scheme.toPair.IsOrder4 :=
  strangCompose3_isOrder4_of_isTripleCompOrder4 yoshida4Gamma_isTripleCompOrder4

/-- Fifth-order error measure for Yoshida's scheme exceeds `5` (`Schro-RC-R1tex.tex:258`). -/
theorem yoshida4Gamma_order5_error_gt : 5 < ‖∑ j : Fin 3, yoshida4Gamma j ^ 5‖ := by
  let cR : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ); have hc3 : cR ^ 3 = 2 := cbrt2_real_cube
  have hc_lb : (1259 / 1000 : ℝ) < cR :=
    lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [hc3]; norm_num)
  have hc_ub : cR < (126 / 100 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hc3]; norm_num)
  have hsum : (∑ j : Fin 3, yoshida4Gamma j ^ 5) =
      ((2 * (1 - cR ^ 2) / (2 - cR) ^ 5 : ℝ) : ℂ) := by
    have h1 := sum_pow_five_of_palindromic_cube cbrt2_complex_cube
      (mul_one_div_cancel two_sub_cbrt2_ne_zero)
    rw [yoshida4Gamma_def]; dsimp only; rw [h1]
    change 2 * (1 - (cR : ℂ) ^ 2) * (1 / (2 - (cR : ℂ))) ^ 5 =
      ((2 * (1 - cR ^ 2) / (2 - cR) ^ 5 : ℝ) : ℂ)
    push_cast; rw [one_div, inv_pow]; ring
  rw [hsum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (div_neg_of_neg_of_pos (by nlinarith) (pow_pos (by linarith) 5))]
  have hdiv := div_lt_div₀
    (by nlinarith : 2 * ((1259 / 1000 : ℝ) ^ 2 - 1) < 2 * (cR ^ 2 - 1))
    (pow_lt_pow_left₀ (by linarith : 2 - cR < 741 / 1000) (by linarith) (by norm_num)).le
    (by nlinarith : 0 ≤ 2 * (cR ^ 2 - 1)) (pow_pos (by linarith) 5)
  rw [← neg_div, show -(2 * (1 - cR ^ 2)) = 2 * (cR ^ 2 - 1) by ring]; norm_num at hdiv; linarith

/-- Step weights `γ` for `\Psi_{P,c}^{[4]}` (`Schro-RC-R1tex.tex:235-239`, Eq. `(1.7)`). -/
@[expose, nolint defsWithUnderscore]
def psiPc4Gamma (k : Fin 2) : Fin 3 → ℂ :=
  let c : ℂ := (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
    Complex.exp (2 * Complex.I * Real.pi * ((k.val + 1 : ℕ) : ℂ) / 3)
  let g : ℂ := 1 / (2 - c); ![g, 1 - 2 * g, g]
theorem psiPc4Gamma_def (k : Fin 2) : psiPc4Gamma k =
    let c : ℂ := (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Complex.I * Real.pi * ((k.val + 1 : ℕ) : ℂ) / 3)
    let g : ℂ := 1 / (2 - c); ![g, 1 - 2 * g, g] := rfl
@[simp] theorem psiPc4Gamma_apply (k : Fin 2) (j : Fin 3) : psiPc4Gamma k j =
    (let c : ℂ := (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Complex.I * Real.pi * ((k.val + 1 : ℕ) : ℂ) / 3)
    let g : ℂ := 1 / (2 - c); ![g, 1 - 2 * g, g]) j := rfl

/-- Palindromic complex 4th-order splitting schemes `\Psi_{P,c}^{[4]}` (`k = 1, 2`). -/
@[expose, nolint defsWithUnderscore]
def psiPc4Scheme (k : Fin 2) : ComplexSplittingScheme 3 :=
  strangCompose3 (psiPc4Gamma k)
theorem psiPc4Scheme_def (k : Fin 2) : psiPc4Scheme k = strangCompose3 (psiPc4Gamma k) := rfl

private def omega3 (k : Fin 2) : ℂ :=
  Complex.exp (2 * Complex.I * Real.pi * ((k.val + 1 : ℕ) : ℂ) / 3)

private lemma omega3_eq_cartesian (k : Fin 2) : omega3 k = (-1 / 2 : ℂ) +
    ((if k.val = 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
  fin_cases k
  · rw [omega3, show 2 * Complex.I * Real.pi * ((0 + 1 : ℕ) : ℂ) / 3 =
        ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; simp; ring
  · rw [omega3, show 2 * Complex.I * Real.pi * ((1 + 1 : ℕ) : ℂ) / 3 =
        ((2 * Real.pi - (Real.pi - Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; simp; ring

private lemma omega3_sq_add (k : Fin 2) : omega3 k ^ 2 + omega3 k + 1 = 0 := by
  rw [omega3_eq_cartesian]; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> (apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, sq] <;> linarith)
private lemma omega3_cube (k : Fin 2) : omega3 k ^ 3 = 1 := by
  linear_combination (omega3 k - 1) * omega3_sq_add k
private lemma star_omega3 (k : Fin 2) : star (omega3 k) = omega3 k ^ 2 := by
  rw [omega3_eq_cartesian]; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> (apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, sq] <;> linarith)
private lemma two_sub_cbrt2_mul_omega3_ne_zero (k : Fin 2) :
    2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * omega3 k ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; rw [omega3_eq_cartesian] at hre
  have hc : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  fin_cases k <;> (simp [Complex.sub_re, Complex.mul_re] at hre; linarith)

theorem psiPc4Gamma_isTripleCompOrder4 (k : Fin 2) : IsTripleCompOrder4 (psiPc4Gamma k) := by
  change IsTripleCompOrder4 ![1 / (2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * omega3 k),
    1 - 2 * (1 / (2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * omega3 k)),
    1 / (2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * omega3 k)]
  exact isTripleCompOrder4_of_palindromic_cube
    (by rw [mul_pow, cbrt2_complex_cube, omega3_cube, mul_one])
    (mul_one_div_cancel (two_sub_cbrt2_mul_omega3_ne_zero k))
theorem psiPc4Scheme_isPalindromic (k : Fin 2) : (psiPc4Scheme k).IsPalindromic :=
  strangCompose3_isPalindromic_of_eq rfl
theorem psiPc4Scheme_isConsistent (k : Fin 2) : (psiPc4Scheme k).IsConsistent :=
  strangCompose3_isConsistent_of_sum (psiPc4Gamma_isTripleCompOrder4 k).1
theorem psiPc4Scheme_toPair_isOrder4 (k : Fin 2) : (psiPc4Scheme k).toPair.IsOrder4 :=
  strangCompose3_isOrder4_of_isTripleCompOrder4 (psiPc4Gamma_isTripleCompOrder4 k)

private lemma psiPc4_normSq_two_sub (k : Fin 2) :
    Complex.normSq (2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * omega3 k) =
      4 + 2 * (2 : ℝ) ^ (1 / 3 : ℝ) + ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  let c₂ : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hc : (2 - (c₂ : ℂ) * omega3 k) * star (2 - (c₂ : ℂ) * omega3 k) =
      ((4 + 2 * c₂ + c₂ ^ 2 : ℝ) : ℂ) := by
    have hs : star (2 - (c₂ : ℂ) * omega3 k) = 2 - (c₂ : ℂ) * omega3 k ^ 2 := by
      rw [Complex.star_def, map_sub, map_ofNat, map_mul, Complex.conj_ofReal,
        ← Complex.star_def, star_omega3]
    rw [hs]
    calc (2 - (c₂ : ℂ) * omega3 k) * (2 - (c₂ : ℂ) * omega3 k ^ 2)
        = 4 - 2 * (c₂ : ℂ) * (omega3 k ^ 2 + omega3 k) + (c₂ : ℂ) ^ 2 * omega3 k ^ 3 := by ring
      _ = 4 - 2 * (c₂ : ℂ) * (-1) + (c₂ : ℂ) ^ 2 * 1 := by
          rw [show omega3 k ^ 2 + omega3 k = -1 by linear_combination omega3_sq_add k, omega3_cube]
      _ = ((4 + 2 * c₂ + c₂ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [← Complex.ofReal_re (4 + 2 * c₂ + c₂ ^ 2), ← hc, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re]

theorem psiPc4Scheme_isPositiveRealPart (k : Fin 2) : (psiPc4Scheme k).IsPositiveRealPart := by
  let c₂ : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ); have hc₂ : 0 < c₂ := by positivity
  let w : ℂ := 2 - (c₂ : ℂ) * omega3 k
  have hns : Complex.normSq w = 4 + 2 * c₂ + c₂ ^ 2 := psiPc4_normSq_two_sub k
  have hns_pos : 0 < Complex.normSq w := by rw [hns]; positivity
  have hg_re : (1 / w).re = (2 + c₂ / 2) / Complex.normSq w := by
    rw [one_div, Complex.inv_re, show w.re = 2 + c₂ / 2 by
      dsimp [w]; rw [omega3_eq_cartesian]; fin_cases k <;> simp <;> ring]
  have hg0 : 0 < (psiPc4Gamma k 0).re := by
    change 0 < (1 / w).re; rw [hg_re]; exact div_pos (by positivity) hns_pos
  have hg1 : 0 < (psiPc4Gamma k 1).re := by
    change 0 < (1 - 2 * (1 / w)).re
    rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, hg_re, show 1 - 2 * ((2 + c₂ / 2) / Complex.normSq w) =
      (c₂ + c₂ ^ 2) / Complex.normSq w by field_simp; rw [hns]; ring]
    exact div_pos (by positivity) hns_pos
  have hg2 : 0 < (psiPc4Gamma k 2).re := hg0
  have hhalf : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z ↦ by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num, mul_comm,
      Complex.re_ofReal_mul]; ring
  refine ⟨fun j ↦ by fin_cases j <;> assumption, fun j ↦ ?_⟩
  rw [psiPc4Scheme_def, strangCompose3_def]
  fin_cases j
  · change 0 < (psiPc4Gamma k 0 / 2).re; rw [hhalf]; linarith
  · change 0 < ((psiPc4Gamma k 0 + psiPc4Gamma k 1) / 2).re; rw [hhalf, Complex.add_re]; linarith
  · change 0 < ((psiPc4Gamma k 1 + psiPc4Gamma k 2) / 2).re; rw [hhalf, Complex.add_re]; linarith
  · change 0 < (psiPc4Gamma k 2 / 2).re; rw [hhalf]; linarith

/-- Fifth-order error measure for `psiPc4Scheme k` is `< 3 / 100` (`Schro-RC-R1tex.tex:259`). -/
theorem psiPc4Gamma_order5_error_lt (k : Fin 2) :
    ‖∑ j : Fin 3, psiPc4Gamma k j ^ 5‖ < (3 / 100 : ℝ) := by
  let c₂ : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ); have hc3 : c₂ ^ 3 = 2 := cbrt2_real_cube
  have hc_lb : (5 / 4 : ℝ) < c₂ := lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [hc3]; norm_num)
  have hc_ub : c₂ < (4 / 3 : ℝ) := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hc3]; norm_num)
  let c : ℂ := (c₂ : ℂ) * omega3 k
  have hsum : (∑ j : Fin 3, psiPc4Gamma k j ^ 5) = 2 * (1 - c ^ 2) * (1 / (2 - c)) ^ 5 :=
    sum_pow_five_of_palindromic_cube (by dsimp [c]; rw [mul_pow, cbrt2_complex_cube, omega3_cube,
      mul_one]) (mul_one_div_cancel (two_sub_cbrt2_mul_omega3_ne_zero k))
  have hns_num : Complex.normSq (1 - c ^ 2) = (1 + c₂) ^ 2 := by
    have hc : (1 - c ^ 2) * star (1 - c ^ 2) = (((1 + c₂) ^ 2 : ℝ) : ℂ) := by
      have hs : star (1 - c ^ 2) = 1 - ((c₂ : ℂ) * omega3 k ^ 2) ^ 2 := by
        rw [star_sub, star_one, star_pow, show c = (c₂ : ℂ) * omega3 k from rfl, star_mul,
          Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_omega3,
          mul_comm (omega3 k ^ 2)]
      have ho4 : omega3 k ^ 4 = omega3 k := by rw [pow_succ, omega3_cube, one_mul]
      have ho6 : omega3 k ^ 6 = 1 := by
        rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, omega3_cube, one_pow]
      have hc4 : (c₂ : ℂ) ^ 4 = 2 * (c₂ : ℂ) := by
        rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ← Complex.ofReal_pow, hc3]; push_cast; ring
      rw [hs]; dsimp [c]
      calc (1 - ((c₂ : ℂ) * omega3 k) ^ 2) * (1 - ((c₂ : ℂ) * omega3 k ^ 2) ^ 2)
          = 1 - (c₂ : ℂ) ^ 2 * (omega3 k ^ 2 + omega3 k ^ 4) + (c₂ : ℂ) ^ 4 * omega3 k ^ 6 := by
            ring
        _ = 1 - (c₂ : ℂ) ^ 2 * (-1) + 2 * (c₂ : ℂ) * 1 := by
            rw [ho4, show omega3 k ^ 2 + omega3 k = -1 by linear_combination omega3_sq_add k, hc4,
              ho6]
        _ = (((1 + c₂) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [← Complex.ofReal_re ((1 + c₂) ^ 2), ← hc, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
  have h1 : ‖1 - c ^ 2‖ ^ 2 = (1 + c₂) ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hns_num]
  have h2 : ‖2 - c‖ ^ 2 = 4 + 2 * c₂ + c₂ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, psiPc4_normSq_two_sub k]
  have hnorm_sq : ‖∑ j : Fin 3, psiPc4Gamma k j ^ 5‖ ^ 2 =
      4 * (1 + c₂) ^ 2 / (4 + 2 * c₂ + c₂ ^ 2) ^ 5 := by
    rw [hsum, norm_mul, norm_mul, norm_pow, one_div, norm_inv, Complex.norm_ofNat]
    calc (2 * ‖1 - c ^ 2‖ * (‖2 - c‖)⁻¹ ^ 5) ^ 2
        = 4 * ‖1 - c ^ 2‖ ^ 2 / (‖2 - c‖ ^ 2) ^ 5 := by ring
      _ = 4 * (1 + c₂) ^ 2 / (4 + 2 * c₂ + c₂ ^ 2) ^ 5 := by rw [h1, h2]
  have hdiv := div_lt_div₀ (by nlinarith : 4 * (1 + c₂) ^ 2 < 4 * (7 / 3 : ℝ) ^ 2)
    (pow_lt_pow_left₀ (by nlinarith : (8 : ℝ) < 4 + 2 * c₂ + c₂ ^ 2)
      (by norm_num) (by norm_num)).le
    (by positivity : (0 : ℝ) ≤ 4 * (7 / 3 : ℝ) ^ 2) (by positivity : (0 : ℝ) < (8 : ℝ) ^ 5)
  have hsq_lt : ‖∑ j : Fin 3, psiPc4Gamma k j ^ 5‖ ^ 2 < (3 / 100 : ℝ) ^ 2 := by
    rw [hnorm_sq]; norm_num at hdiv ⊢; linarith
  nlinarith [norm_nonneg (∑ j : Fin 3, psiPc4Gamma k j ^ 5)]

/-- Step weights `γ` for `\Psi_{SC,c}^{[4]}` (`Schro-RC-R1tex.tex:242-245`, Eq. `(1.8)`). -/
@[expose, nolint defsWithUnderscore]
def psiSCc4Gamma (sign : ℝ) : Fin 3 → ℂ :=
  let g₁ : ℂ := (1 / 4 : ℂ) + (sign : ℂ) * (Complex.I / 4) * ((Real.sqrt (5 / 3) : ℝ) : ℂ)
  let g₃ : ℂ := (1 / 4 : ℂ) - (sign : ℂ) * (Complex.I / 4) * ((Real.sqrt (5 / 3) : ℝ) : ℂ)
  ![g₁, 1 / 2, g₃]
theorem psiSCc4Gamma_def (sign : ℝ) : psiSCc4Gamma sign =
    let g₁ : ℂ := (1 / 4 : ℂ) + (sign : ℂ) * (Complex.I / 4) * ((Real.sqrt (5 / 3) : ℝ) : ℂ)
    let g₃ : ℂ := (1 / 4 : ℂ) - (sign : ℂ) * (Complex.I / 4) * ((Real.sqrt (5 / 3) : ℝ) : ℂ)
    ![g₁, 1 / 2, g₃] := rfl
@[simp] theorem psiSCc4Gamma_apply (sign : ℝ) (j : Fin 3) : psiSCc4Gamma sign j =
    (let g₁ : ℂ := (1 / 4 : ℂ) + (sign : ℂ) * (Complex.I / 4) * ((Real.sqrt (5 / 3) : ℝ) : ℂ)
    let g₃ : ℂ := (1 / 4 : ℂ) - (sign : ℂ) * (Complex.I / 4) * ((Real.sqrt (5 / 3) : ℝ) : ℂ)
    ![g₁, 1 / 2, g₃]) j := rfl

/-- Symmetric-conjugate complex 4th-order splitting schemes `\Psi_{SC,c}^{[4]}` (`sign = ±1`). -/
@[expose, nolint defsWithUnderscore]
def psiSCc4Scheme (sign : ℝ) : ComplexSplittingScheme 3 :=
  strangCompose3 (psiSCc4Gamma sign)
theorem psiSCc4Scheme_def (sign : ℝ) : psiSCc4Scheme sign = strangCompose3 (psiSCc4Gamma sign) :=
  rfl

private lemma psiSCc4Gamma_eq (sign : ℝ) : psiSCc4Gamma sign =
    ![(1 / 4 : ℂ) + (sign : ℂ) * ((Real.sqrt (5 / 3) : ℝ) : ℂ) / 4 * Complex.I, (1 / 2 : ℂ),
      (1 / 4 : ℂ) - (sign : ℂ) * ((Real.sqrt (5 / 3) : ℝ) : ℂ) / 4 * Complex.I] := by
  ext j; fin_cases j <;> simp [psiSCc4Gamma] <;> ring

theorem psiSCc4Gamma_isTripleCompOrder4 {sign : ℝ} (hs : sign = 1 ∨ sign = -1) :
    IsTripleCompOrder4 (psiSCc4Gamma sign) := by
  have hs2 : (sign : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hr2 : ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 2 = 5 / 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [psiSCc4Gamma_eq]
  refine ⟨by simp [Fin.sum_univ_three]; ring, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring_nf; rw [hi2, hr2, hs2]; ring
  · rw [Fin.sum_univ_three]
    simp only [Finset.sum_filter, Fin.sum_univ_three, Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    norm_num; ring

theorem psiSCc4Scheme_isSymmetricConjugate (sign : ℝ) :
    (psiSCc4Scheme sign).IsSymmetricConjugate := by
  rw [psiSCc4Scheme_def, strangCompose3_def, psiSCc4Gamma_eq]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

theorem psiSCc4Scheme_isConsistent (sign : ℝ) : (psiSCc4Scheme sign).IsConsistent :=
  strangCompose3_isConsistent_of_sum (by simp [psiSCc4Gamma, Fin.sum_univ_three]; ring)
theorem psiSCc4Scheme_toPair_isOrder4 {sign : ℝ} (hs : sign = 1 ∨ sign = -1) :
    (psiSCc4Scheme sign).toPair.IsOrder4 :=
  strangCompose3_isOrder4_of_isTripleCompOrder4 (psiSCc4Gamma_isTripleCompOrder4 hs)
theorem psiSCc4Scheme_isPositiveRealPart (sign : ℝ) :
    (psiSCc4Scheme sign).IsPositiveRealPart := by
  rw [psiSCc4Scheme_def, strangCompose3_def, psiSCc4Gamma_eq]
  exact ⟨fun j ↦ by fin_cases j <;> simp,
    fun j ↦ by fin_cases j <;> simp <;> norm_num⟩

/-- For `sign = ±1`, `‖∑ j, psiSCc4Gamma sign j ^ 5‖ = 1 / 36` (`Schro-RC-R1tex.tex:260`). -/
theorem psiSCc4Gamma_order5_error_eq {sign : ℝ} (hs : sign = 1 ∨ sign = -1) :
    ‖∑ j : Fin 3, psiSCc4Gamma sign j ^ 5‖ = 1 / 36 := by
  have hs2 : (sign : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hr2 : ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 2 = 5 / 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsum : (∑ j : Fin 3, psiSCc4Gamma sign j ^ 5) = (1 / 36 : ℂ) := by
    rw [psiSCc4Gamma_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring_nf
    rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, hi2,
      show ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 4 = (((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 2) ^ 2 by ring,
      hr2, show (sign : ℂ) ^ 4 = ((sign : ℂ) ^ 2) ^ 2 by ring, hs2]; ring
  rw [hsum]; norm_num

/-! ### Section 2: Order-3 Complex Splitting Schemes -/

/-- Parameter `α = 1 / 2 + i √3 / 6` for `\Psi_{SC,c}^{[3]}` (`Schro-RC-R1tex.tex:285`). -/
@[expose, nolint defsWithUnderscore]
def psiSCc3Alpha : ℂ := (1 / 2 : ℂ) + ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I
theorem psiSCc3Alpha_def :
    psiSCc3Alpha = (1 / 2 : ℂ) + ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I := rfl

/-- Two-stage symmetric-conjugate 3rd-order scheme `\Psi_{SC,c}^{[3]}`
(`Schro-RC-R1tex.tex:289-291, 684`, Eqs. `(1.11)` and `(4.3)`). -/
@[expose, nolint defsWithUnderscore]
def psiSCc3Scheme : ComplexSplittingScheme 2 where
  a := ![psiSCc3Alpha, star psiSCc3Alpha]
  b := ![psiSCc3Alpha / 2, 1 / 2, star psiSCc3Alpha / 2]
theorem psiSCc3Scheme_def : psiSCc3Scheme =
    ⟨![psiSCc3Alpha, star psiSCc3Alpha], ![psiSCc3Alpha / 2, 1 / 2, star psiSCc3Alpha / 2]⟩ := rfl
@[simp] theorem psiSCc3Scheme_a : psiSCc3Scheme.a = ![psiSCc3Alpha, star psiSCc3Alpha] := rfl
@[simp] theorem psiSCc3Scheme_b :
    psiSCc3Scheme.b = ![psiSCc3Alpha / 2, 1 / 2, star psiSCc3Alpha / 2] := rfl

theorem psiSCc3Scheme_isSymmetricConjugate : psiSCc3Scheme.IsSymmetricConjugate :=
  ⟨fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp⟩
theorem psiSCc3Scheme_isConsistent : psiSCc3Scheme.IsConsistent := by
  have hstar : star psiSCc3Alpha = 1 - psiSCc3Alpha := by simp [psiSCc3Alpha]; ring
  refine ⟨by simp [Fin.sum_univ_two, hstar], ?_⟩
  rw [Fin.sum_univ_three]
  simp only [psiSCc3Scheme_b, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hstar]; ring
theorem psiSCc3Scheme_isPositiveRealPart : psiSCc3Scheme.IsPositiveRealPart := by
  have hre : psiSCc3Alpha.re = 1 / 2 := by simp [psiSCc3Alpha]
  exact ⟨fun j ↦ by fin_cases j <;> simp [hre], fun j ↦ by fin_cases j <;> simp [hre]⟩

theorem psiSCc3Scheme_toPair_isOrder3 : psiSCc3Scheme.toPair.IsOrder3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hstar : star psiSCc3Alpha = 1 - psiSCc3Alpha := by simp [psiSCc3Alpha]; ring
  have hquad : psiSCc3Alpha ^ 2 = psiSCc3Alpha - 1 / 3 := by
    apply Complex.ext
    · simp [psiSCc3Alpha, sq, Complex.add_re, Complex.mul_re]; linarith
    · simp [psiSCc3Alpha, sq, Complex.add_im, Complex.mul_im]; ring
  let P : PairSplittingScheme 3 :=
    ⟨![0, psiSCc3Alpha, star psiSCc3Alpha], ![psiSCc3Alpha / 2, 1 / 2, star psiSCc3Alpha / 2]⟩
  refine pair_isOrder3_of_eq rfl (Q := P)
    (fun j ↦ by fin_cases j <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
    (isOrder3_of_aux P ?_ ?_ ?_ ?_ ?_)
  · simp [P, Fin.sum_univ_three, hstar]
  · simp [P, Fin.sum_univ_three, hstar]; ring
  · simp [P, prefA, Fin.sum_univ_three, hstar]; ring
  · simp [P, prefA, Fin.sum_univ_three, hstar]; ring_nf; rw [hquad]; ring
  · simp [P, suffB, Fin.sum_univ_three, hstar]; ring_nf; rw [hquad]; ring

theorem eval_psiSCc3Scheme {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (A B : R) (h : ℂ) : psiSCc3Scheme.eval A B h =
      strangScheme.eval A B (star psiSCc3Alpha * h) *
        strangScheme.eval A B (psiSCc3Alpha * h) := by
  have heq : psiSCc3Scheme =
      (strangScheme.scale (star psiSCc3Alpha)).compose (strangScheme.scale psiSCc3Alpha) := by
    rw [psiSCc3Scheme_def, strangScheme_def, ComplexSplittingScheme.scale_def,
      ComplexSplittingScheme.compose_def]
    ext j <;> fin_cases j <;> simp [psiSCc3Alpha] <;> ring
  rw [heq, ComplexSplittingScheme.eval_compose, ComplexSplittingScheme.eval_scale,
    ComplexSplittingScheme.eval_scale]

/-- Three-stage symmetric-conjugate 3rd-order scheme `\Psi_{SC,r}^{[3]}`
(`Schro-RC-R1tex.tex:676-680`, Eq. `(4.2)`). -/
@[expose, nolint defsWithUnderscore]
def psiSCr3Scheme : ComplexSplittingScheme 3 where
  a := ![3 / 10, 2 / 5, 3 / 10]
  b :=
    let b₁ : ℂ := (13 / 126 : ℂ) - ((Real.sqrt (59 / 2) / 63 : ℝ) : ℂ) * Complex.I
    let b₂ : ℂ := (25 / 63 : ℂ) + ((5 * Real.sqrt (59 / 2) / 126 : ℝ) : ℂ) * Complex.I
    ![b₁, b₂, star b₂, star b₁]
theorem psiSCr3Scheme_def : psiSCr3Scheme =
    ⟨![3 / 10, 2 / 5, 3 / 10],
      let b₁ : ℂ := (13 / 126 : ℂ) - ((Real.sqrt (59 / 2) / 63 : ℝ) : ℂ) * Complex.I
      let b₂ : ℂ := (25 / 63 : ℂ) + ((5 * Real.sqrt (59 / 2) / 126 : ℝ) : ℂ) * Complex.I
      ![b₁, b₂, star b₂, star b₁]⟩ := rfl
@[simp] theorem psiSCr3Scheme_a : psiSCr3Scheme.a = ![3 / 10, 2 / 5, 3 / 10] := rfl
@[simp] theorem psiSCr3Scheme_b : psiSCr3Scheme.b =
    (let b₁ : ℂ := (13 / 126 : ℂ) - ((Real.sqrt (59 / 2) / 63 : ℝ) : ℂ) * Complex.I
    let b₂ : ℂ := (25 / 63 : ℂ) + ((5 * Real.sqrt (59 / 2) / 126 : ℝ) : ℂ) * Complex.I
    ![b₁, b₂, star b₂, star b₁]) := rfl

theorem psiSCr3Scheme_isSymmetricConjugate : psiSCr3Scheme.IsSymmetricConjugate :=
  ⟨fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> dsimp <;> apply Complex.ext <;> simp⟩
theorem psiSCr3Scheme_isRealA : psiSCr3Scheme.IsRealA := fun j ↦ by fin_cases j <;> simp
theorem psiSCr3Scheme_isPositiveRealPart : psiSCr3Scheme.IsPositiveRealPart :=
  ⟨fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp [Complex.mul_re]⟩
theorem psiSCr3Scheme_isConsistent : psiSCr3Scheme.IsConsistent :=
  ⟨by simp [Fin.sum_univ_three]; norm_num, by simp [Fin.sum_univ_four]; ring⟩

theorem psiSCr3Scheme_toPair_isOrder3 : psiSCr3Scheme.toPair.IsOrder3 := by
  let s : ℝ := Real.sqrt (59 / 2); have hsq : s ^ 2 = 59 / 2 := Real.sq_sqrt (by norm_num)
  let b₁ : ℂ := ((13 / 126 : ℝ) : ℂ) - ((s / 63 : ℝ) : ℂ) * Complex.I
  let b₂ : ℂ := ((25 / 63 : ℝ) : ℂ) + ((5 * s / 126 : ℝ) : ℂ) * Complex.I
  let P : PairSplittingScheme 4 := ⟨![0, 3 / 10, 2 / 5, 3 / 10], ![b₁, b₂, star b₂, star b₁]⟩
  refine pair_isOrder3_of_eq rfl (Q := P) (fun j ↦ by fin_cases j <;> rfl)
    (fun j ↦ by fin_cases j <;> simp [psiSCr3Scheme, P, b₁, b₂, s])
    (isOrder3_of_aux P ?_ ?_ ?_ ?_ ?_)
  · simp [P, Fin.sum_univ_four]; norm_num
  · simp [P, Fin.sum_univ_four, b₁, b₂]; ring
  · simp [P, prefA, Fin.sum_univ_four, b₁, b₂]; ring
  · simp [P, prefA, Fin.sum_univ_four, b₁, b₂]; ring
  · apply Complex.ext
    · simp [P, suffB, Fin.sum_univ_four, b₁, b₂, Complex.add_re, Complex.mul_re, sq]
      ring_nf; rw [hsq]; norm_num
    · simp [P, suffB, Fin.sum_univ_four, b₁, b₂, Complex.add_im, Complex.mul_im, sq]; ring

/-! ### Section 3: Real Projection, Order-4 Accuracy, and Order-7 Pseudo-Symmetry -/

/-- Entrywise real part projection of a complex matrix (`Schro-RC-R1tex.tex:293-294`). -/
@[expose, nolint defsWithUnderscore]
def realProj {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℝ :=
  M.map Complex.re
theorem realProj_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : realProj M = M.map Complex.re := rfl
@[simp] theorem realProj_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    realProj M i j = (M i j).re := rfl

/-- Entrywise complexification of a real matrix. -/
@[expose, nolint defsWithUnderscore]
def liftReal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  A.map Complex.ofReal
theorem liftReal_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : liftReal A = A.map Complex.ofReal :=
    rfl
@[simp] theorem liftReal_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    liftReal A i j = (A i j : ℂ) := rfl

private lemma liftReal_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    liftReal (A + B) = liftReal A + liftReal B := by ext i j; simp
private lemma liftReal_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    liftReal (A - B) = liftReal A - liftReal B := by ext i j; simp
private lemma liftReal_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    liftReal (A * B) = liftReal A * liftReal B := by ext i j; simp [Matrix.mul_apply]
private lemma liftReal_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    liftReal (A ^ k) = liftReal A ^ k := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply, apply_ite Complex.ofReal]
  | succ k ih => rw [pow_succ, pow_succ, liftReal_mul, ih]
private lemma realProj_mul_conj_decomp {N : ℕ} (R₁ J₁ R₂ J₂ : Matrix (Fin N) (Fin N) ℝ) :
    realProj ((liftReal R₁ - Complex.I • liftReal J₁) *
      (liftReal R₂ + Complex.I • liftReal J₂)) = R₁ * R₂ + J₁ * J₂ := by
  ext i j; simp [Matrix.mul_apply, mul_add]

private def evalPoly4 {R : Type*} [Ring R] [Algebra ℂ R] (c : Fin 5 → R) (z : ℂ) : R :=
  c 0 + z • c 1 + z ^ 2 • c 2 + z ^ 3 • c 3 + z ^ 4 • c 4
private def mulPoly4 {R : Type*} [Ring R] (c d : Fin 5 → R) : Fin 5 → R
  | ⟨0, _⟩ => c 0 * d 0
  | ⟨1, _⟩ => c 0 * d 1 + c 1 * d 0
  | ⟨2, _⟩ => c 0 * d 2 + c 1 * d 1 + c 2 * d 0
  | ⟨3, _⟩ => c 0 * d 3 + c 1 * d 2 + c 2 * d 1 + c 3 * d 0
  | ⟨4, _⟩ => c 0 * d 4 + c 1 * d 3 + c 2 * d 2 + c 3 * d 1 + c 4 * d 0
private def scalePoly4 {R : Type*} [Ring R] [Algebra ℂ R] (a : ℂ) (c : Fin 5 → R) : Fin 5 → R
  | ⟨0, _⟩ => c 0
  | ⟨1, _⟩ => a • c 1
  | ⟨2, _⟩ => a ^ 2 • c 2
  | ⟨3, _⟩ => a ^ 3 • c 3
  | ⟨4, _⟩ => a ^ 4 • c 4
private def expCoeffs {R : Type*} [Ring R] [Algebra ℂ R] (X : R) : Fin 5 → R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X
  | ⟨2, _⟩ => (1 / 2 : ℂ) • X ^ 2
  | ⟨3, _⟩ => (1 / 6 : ℂ) • X ^ 3
  | ⟨4, _⟩ => (1 / 24 : ℂ) • X ^ 4

private lemma evalPoly4_mul {R : Type*} [Ring R] [Algebra ℂ R] (c d : Fin 5 → R) (z : ℂ) :
    evalPoly4 c z * evalPoly4 d z = evalPoly4 (mulPoly4 c d) z +
      (z ^ 5 • (c 1 * d 4 + c 2 * d 3 + c 3 * d 2 + c 4 * d 1) +
       z ^ 6 • (c 2 * d 4 + c 3 * d 3 + c 4 * d 2) +
       z ^ 7 • (c 3 * d 4 + c 4 * d 3) + z ^ 8 • (c 4 * d 4)) := by
  simp only [evalPoly4, mulPoly4, mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  have hp : z * z = z ^ 2 ∧ z ^ 2 * z = z ^ 3 ∧ z * z ^ 2 = z ^ 3 ∧ z ^ 3 * z = z ^ 4 ∧
      z ^ 2 * z ^ 2 = z ^ 4 ∧ z * z ^ 3 = z ^ 4 ∧ z ^ 4 * z = z ^ 5 ∧ z ^ 3 * z ^ 2 = z ^ 5 ∧
      z ^ 2 * z ^ 3 = z ^ 5 ∧ z * z ^ 4 = z ^ 5 ∧ z ^ 4 * z ^ 2 = z ^ 6 ∧
      z ^ 3 * z ^ 3 = z ^ 6 ∧ z ^ 2 * z ^ 4 = z ^ 6 ∧ z ^ 4 * z ^ 3 = z ^ 7 ∧
      z ^ 3 * z ^ 4 = z ^ 7 ∧ z ^ 4 * z ^ 4 = z ^ 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; abel

private lemma pow_smul_isBigO_five {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {k : ℕ} (hk : 5 ≤ k) (X : R) :
    (fun z : ℂ ↦ (z ^ k) • X) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 5 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨‖X‖, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg z) hle hk)
    (norm_nonneg X)).trans_eq (mul_comm _ _)

private lemma evalPoly4_isBigO_one {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (c : Fin 5 → R) :
    evalPoly4 c =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
  (show ContinuousAt (evalPoly4 c) 0 by
    unfold evalPoly4; fun_prop).norm.isBoundedUnder_le.isBigO_one ℝ

private lemma isBigO_evalPoly4_mul {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {f g : ℂ → R} {c d : Fin 5 → R}
    (hf : (fun z ↦ f z - evalPoly4 c z) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 5)
    (hg : (fun z ↦ g z - evalPoly4 d z) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 5) :
    (fun z ↦ f z * g z - evalPoly4 (mulPoly4 c d) z) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 5 := by
  have hpow1 : (fun z : ℂ ↦ ‖z‖ ^ 5) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    simpa using (show ContinuousAt (fun z : ℂ ↦ ‖z‖ ^ 5) 0 by
      fun_prop).norm.isBoundedUnder_le.isBigO_one ℝ
  have hg_one : g =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    rw [show g = fun z ↦ (g z - evalPoly4 d z) + evalPoly4 d z by ext z; abel]
    exact (hg.trans hpow1).add (evalPoly4_isBigO_one d)
  have hrem : (fun z : ℂ ↦
      z ^ 5 • (c 1 * d 4 + c 2 * d 3 + c 3 * d 2 + c 4 * d 1) +
      z ^ 6 • (c 2 * d 4 + c 3 * d 3 + c 4 * d 2) +
      z ^ 7 • (c 3 * d 4 + c 4 * d 3) + z ^ 8 • (c 4 * d 4)) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 5 :=
    (((pow_smul_isBigO_five (by norm_num) _).add (pow_smul_isBigO_five (by norm_num) _)).add
      (pow_smul_isBigO_five (by norm_num) _)).add (pow_smul_isBigO_five (by norm_num) _)
  have hid : ∀ z, f z * g z - evalPoly4 (mulPoly4 c d) z =
      (f z - evalPoly4 c z) * g z + evalPoly4 c z * (g z - evalPoly4 d z) +
      (z ^ 5 • (c 1 * d 4 + c 2 * d 3 + c 3 * d 2 + c 4 * d 1) +
       z ^ 6 • (c 2 * d 4 + c 3 * d 3 + c 4 * d 2) +
       z ^ 7 • (c 3 * d 4 + c 4 * d 3) + z ^ 8 • (c 4 * d 4)) := fun z ↦ by
    have h := evalPoly4_mul c d z; rw [sub_eq_iff_eq_add]
    calc f z * g z = (f z - evalPoly4 c z) * g z + evalPoly4 c z * g z := by noncomm_ring
      _ = (f z - evalPoly4 c z) * g z + (evalPoly4 c z * (g z - evalPoly4 d z) +
          evalPoly4 c z * evalPoly4 d z) := by noncomm_ring
      _ = _ := by rw [h]; abel
  simp_rw [hid]
  have h1 : (fun z ↦ (f z - evalPoly4 c z) * g z) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 5 := by
    simpa using hf.mul hg_one
  have h2 : (fun z ↦ evalPoly4 c z * (g z - evalPoly4 d z)) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 5 := by
    simpa using (evalPoly4_isBigO_one c).mul hg
  exact (h1.add h2).add hrem

private lemma isBigO_evalPoly4_comp_mul {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {f : ℂ → R} {c : Fin 5 → R} (a : ℂ)
    (hf : (fun z ↦ f z - evalPoly4 c z) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 5) :
    (fun h ↦ f (a * h) - evalPoly4 (scalePoly4 a c) h) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 5 := by
  have hnorm : (fun h : ℂ ↦ ‖a * h‖ ^ 5) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 5 := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨‖a‖ ^ 5, Filter.Eventually.of_forall fun h ↦ by
      rw [norm_mul, mul_pow, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]⟩
  have hev : ∀ h : ℂ, evalPoly4 (scalePoly4 a c) h = evalPoly4 c (a * h) := fun h ↦ by
    simp [evalPoly4, scalePoly4, mul_pow, smul_smul, mul_comm]
  have hc : Continuous (fun h : ℂ ↦ a * h) := by fun_prop
  simpa only [Function.comp_def, hev] using
    (hf.comp_tendsto (by simpa using hc.tendsto (0 : ℂ))).trans hnorm

private lemma exp_sub_evalPoly4_isBigO {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (X : R) :
    (fun z : ℂ ↦ NormedSpace.exp (z • X) - evalPoly4 (expCoeffs X) z) =O[𝓝 (0 : ℂ)]
      fun z ↦ ‖z‖ ^ 5 := by
  have hsub : ∀ z : ℂ, NormedSpace.exp (z • X) - evalPoly4 (expCoeffs X) z =
      NormedSpace.expTail 5 (z • X) := fun z ↦ by
    have h1 := NormedSpace.expTail_eq_sub_sum ℂ 5 (z • X)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_succ, Nat.reduceMul, Nat.cast_one, inv_one, pow_zero, pow_one, zero_add,
      smul_pow, smul_smul] at h1
    rw [h1]; simp only [evalPoly4, expCoeffs, one_div, smul_smul]; norm_num
    simp only [mul_comm (z ^ _)]
  simp_rw [hsub]
  let _ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp ‖X‖ * (‖X‖ ^ 5 / ((5 : ℕ).factorial : ℝ)), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hnorm : ‖z • X‖ ≤ ‖X‖ := (norm_smul z X).le.trans (mul_le_of_le_one_left (norm_nonneg X) hle)
  have htail := NormedSpace.norm_expTail_succ_le 4 (z • X)
  have hexp : Real.exp ‖z • X‖ ≤ Real.exp ‖X‖ := Real.exp_le_exp.mpr hnorm
  have hpow : ‖z • X‖ ^ 5 = ‖z‖ ^ 5 * ‖X‖ ^ 5 := by rw [norm_smul, mul_pow]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)]
  calc ‖NormedSpace.expTail 5 (z • X)‖
      ≤ Real.exp ‖z • X‖ * (‖z • X‖ ^ 5 / ((5 : ℕ).factorial : ℝ)) := htail
    _ ≤ Real.exp ‖X‖ * (‖z • X‖ ^ 5 / ((5 : ℕ).factorial : ℝ)) := by gcongr
    _ = Real.exp ‖X‖ * (‖X‖ ^ 5 / ((5 : ℕ).factorial : ℝ)) * ‖z‖ ^ 5 := by rw [hpow]; ring

private def strangD1 {R : Type*} [Add R] (A B : R) : R := A + B
private def strangD2 {R : Type*} [Ring R] [Algebra ℂ R] (A B : R) : R := (1 / 2 : ℂ) • (A + B) ^ 2
private def strangD3 {R : Type*} [Ring R] [Algebra ℂ R] (A B : R) : R :=
  (1 / 8 : ℂ) • (A * B ^ 2 + B ^ 2 * A) + (1 / 4 : ℂ) • (A ^ 2 * B + B * A * B + B * A ^ 2) +
  (1 / 6 : ℂ) • (A ^ 3 + B ^ 3)
private def strangD4 {R : Type*} [Ring R] [Algebra ℂ R] (A B : R) : R :=
  (1 / 48 : ℂ) • (A * B ^ 3 + B ^ 3 * A) +
  (1 / 16 : ℂ) • (A ^ 2 * B ^ 2 + B * A * B ^ 2 + B ^ 2 * A * B + B ^ 2 * A ^ 2) +
  (1 / 12 : ℂ) • (A ^ 3 * B + B * A ^ 3) + (1 / 8 : ℂ) • (B * A ^ 2 * B) +
  (1 / 24 : ℂ) • (A ^ 4 + B ^ 4)
private def strangCoeffs {R : Type*} [Ring R] [Algebra ℂ R] (A B : R) : Fin 5 → R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => strangD1 A B
  | ⟨2, _⟩ => strangD2 A B
  | ⟨3, _⟩ => strangD3 A B
  | ⟨4, _⟩ => strangD4 A B

private lemma strangScheme_taylor4 {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (A B : R) : (fun z : ℂ ↦ strangScheme.eval A B z - evalPoly4 (strangCoeffs A B) z) =O[𝓝 (0 : ℂ)]
      fun z ↦ ‖z‖ ^ 5 := by
  have hmul : mulPoly4 (mulPoly4 (scalePoly4 (1 / 2 : ℂ) (expCoeffs B)) (expCoeffs A))
      (scalePoly4 (1 / 2 : ℂ) (expCoeffs B)) = strangCoeffs A B := by
    ext k; fin_cases k
    all_goals
      simp only [mulPoly4, scalePoly4, expCoeffs, strangCoeffs, strangD1, strangD2, strangD3,
        strangD4, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, one_mul,
        mul_one, pow_succ, pow_zero, mul_assoc]
    all_goals module
  simp_rw [eval_strangScheme, ← hmul]
  have hB := isBigO_evalPoly4_comp_mul (1 / 2 : ℂ) (exp_sub_evalPoly4_isBigO B)
  exact isBigO_evalPoly4_mul (isBigO_evalPoly4_mul hB (exp_sub_evalPoly4_isBigO A)) hB

private lemma psiSCc3_poly_eq {R : Type*} [Ring R] [Algebra ℂ R] (A B : R) (z : ℂ) :
    evalPoly4 (mulPoly4 (scalePoly4 (star psiSCc3Alpha) (strangCoeffs A B))
      (scalePoly4 psiSCc3Alpha (strangCoeffs A B))) z -
      evalPoly4 (expCoeffs (A + B)) z =
    (z ^ 4 * (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I)) •
      (strangD1 A B * strangD3 A B - strangD3 A B * strangD1 A B) := by
  set α : ℂ := psiSCc3Alpha
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hstar : star α = 1 - α := by simp [α, psiSCc3Alpha]; ring
  have hquad : α ^ 2 - α + 1 / 3 = 0 := by
    apply Complex.ext
    · simp [α, psiSCc3Alpha, sq, Complex.add_re, Complex.mul_re]; ring_nf; rw [hsq]; norm_num
    · simp [α, psiSCc3Alpha, sq, Complex.add_im, Complex.mul_im]; ring
  have h4s : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; norm_num
  have h3s : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  have h13 : (1 - α) * α ^ 3 = (1 / 18 : ℂ) + ((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [α, psiSCc3Alpha, pow_three, Complex.sub_re, Complex.add_re, Complex.mul_re]
      ring_nf; rw [h4s]; norm_num
    · simp [α, psiSCc3Alpha, pow_three, Complex.sub_im, Complex.add_im, Complex.mul_im]
      ring_nf; rw [h3s]; ring
  have h31 : (1 - α) ^ 3 * α = (1 / 18 : ℂ) - ((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I := by
    linear_combination -h13 + (-2 * α ^ 2 + 2 * α - 1 / 3) * hquad
  have h4 : (1 - α) ^ 4 + α ^ 4 = -1 / 9 := by
    linear_combination (2 * α ^ 2 - 2 * α + 10 / 3) * hquad
  have h22 : (1 - α) ^ 2 * α ^ 2 = 1 / 9 := by
    linear_combination (α ^ 2 - α - 1 / 3) * hquad
  have hpal : strangD1 A B * strangD3 A B + strangD3 A B * strangD1 A B =
      (2 : ℂ) • strangD4 A B + strangD2 A B * strangD2 A B := by
    simp only [strangD1, strangD2, strangD3, strangD4, mul_add, add_mul, smul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul, pow_succ, pow_zero, one_mul, mul_assoc]; module
  have hd22 : strangD2 A B * strangD2 A B = (1 / 4 : ℂ) • (A + B) ^ 4 := by
    simp only [strangD2, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]; norm_num
  have hd12 : strangD1 A B * strangD2 A B = (1 / 2 : ℂ) • (A + B) ^ 3 := by
    simp only [strangD1, strangD2, mul_smul_comm, ← pow_succ']
  have hd21 : strangD2 A B * strangD1 A B = (1 / 2 : ℂ) • (A + B) ^ 3 := by
    simp only [strangD1, strangD2, smul_mul_assoc, ← pow_succ]
  simp only [evalPoly4, mulPoly4, scalePoly4, strangCoeffs, expCoeffs, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_smul, hstar,
    mul_comm α (1 - α), mul_comm (α ^ 2) (1 - α), mul_comm α ((1 - α) ^ 2),
    mul_comm (α ^ 3) (1 - α), mul_comm (α ^ 2) ((1 - α) ^ 2), mul_comm α ((1 - α) ^ 3)]
  have hc1 : α • strangD1 A B + (1 - α) • strangD1 A B = A + B := by simp [strangD1]; module
  have hc2 : α ^ 2 • strangD2 A B + ((1 - α) * α) • (strangD1 A B * strangD1 A B) +
      (1 - α) ^ 2 • strangD2 A B = (1 / 2 : ℂ) • (A + B) ^ 2 := by
    have h2 : (1 - α) ^ 2 + α ^ 2 = 1 / 3 := by linear_combination 2 * hquad
    have h11 : (1 - α) * α = 1 / 3 := by linear_combination -hquad
    rw [show α ^ 2 • strangD2 A B + ((1 - α) * α) • (strangD1 A B * strangD1 A B) +
      (1 - α) ^ 2 • strangD2 A B = ((1 - α) ^ 2 + α ^ 2) • strangD2 A B +
        ((1 - α) * α) • (A + B) ^ 2 by simp [strangD1, sq]; module, h2, h11, strangD2, smul_smul]
    norm_num; module
  have hc3 : α ^ 3 • strangD3 A B + ((1 - α) * α ^ 2) • (strangD1 A B * strangD2 A B) +
      ((1 - α) ^ 2 * α) • (strangD2 A B * strangD1 A B) + (1 - α) ^ 3 • strangD3 A B =
      (1 / 6 : ℂ) • (A + B) ^ 3 := by
    have h3 : (1 - α) ^ 3 + α ^ 3 = 0 := by linear_combination 3 * hquad
    have h12 : (1 - α) * α ^ 2 + (1 - α) ^ 2 * α = 1 / 3 := by linear_combination -hquad
    rw [hd12, hd21, show α ^ 3 • strangD3 A B +
      ((1 - α) * α ^ 2) • ((1 / 2 : ℂ) • (A + B) ^ 3) +
      ((1 - α) ^ 2 * α) • ((1 / 2 : ℂ) • (A + B) ^ 3) + (1 - α) ^ 3 • strangD3 A B =
      ((1 - α) ^ 3 + α ^ 3) • strangD3 A B +
      (((1 - α) * α ^ 2 + (1 - α) ^ 2 * α) * (1 / 2 : ℂ)) • (A + B) ^ 3 by module,
      h3, h12, zero_smul, zero_add]; norm_num
  have hc4 : α ^ 4 • strangD4 A B + ((1 - α) * α ^ 3) • (strangD1 A B * strangD3 A B) +
      ((1 - α) ^ 2 * α ^ 2) • (strangD2 A B * strangD2 A B) +
      ((1 - α) ^ 3 * α) • (strangD3 A B * strangD1 A B) + (1 - α) ^ 4 • strangD4 A B =
      (1 / 24 : ℂ) • (A + B) ^ 4 + (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I) •
        (strangD1 A B * strangD3 A B - strangD3 A B * strangD1 A B) := by
    rw [show α ^ 4 • strangD4 A B + ((1 - α) * α ^ 3) • (strangD1 A B * strangD3 A B) +
      ((1 - α) ^ 2 * α ^ 2) • (strangD2 A B * strangD2 A B) +
      ((1 - α) ^ 3 * α) • (strangD3 A B * strangD1 A B) + (1 - α) ^ 4 • strangD4 A B =
      ((1 - α) ^ 4 + α ^ 4) • strangD4 A B + ((1 - α) ^ 2 * α ^ 2) • (strangD2 A B * strangD2 A B) +
      ((1 - α) * α ^ 3) • (strangD1 A B * strangD3 A B) +
      ((1 - α) ^ 3 * α) • (strangD3 A B * strangD1 A B) by module, h4, h22, h13, h31,
      show (-1 / 9 : ℂ) • strangD4 A B + (1 / 9 : ℂ) • (strangD2 A B * strangD2 A B) +
        ((1 / 18 : ℂ) + ((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I) •
          (strangD1 A B * strangD3 A B) +
        ((1 / 18 : ℂ) - ((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I) •
          (strangD3 A B * strangD1 A B) =
        (-1 / 9 : ℂ) • strangD4 A B + (1 / 9 : ℂ) • (strangD2 A B * strangD2 A B) +
        (1 / 18 : ℂ) • (strangD1 A B * strangD3 A B + strangD3 A B * strangD1 A B) +
        (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I) •
          (strangD1 A B * strangD3 A B - strangD3 A B * strangD1 A B) by module, hpal,
      show (-1 / 9 : ℂ) • strangD4 A B + (1 / 9 : ℂ) • (strangD2 A B * strangD2 A B) +
        (1 / 18 : ℂ) • ((2 : ℂ) • strangD4 A B + strangD2 A B * strangD2 A B) =
        (1 / 6 : ℂ) • (strangD2 A B * strangD2 A B) by module, hd22, smul_smul,
      show ((1 / 6 : ℂ) * (1 / 4 : ℂ)) = (1 / 24 : ℂ) by norm_num]
  rw [hc1, hc2, hc3, hc4]; simp only [smul_add, smul_smul]; module

section RealProjection

open scoped Matrix.Norms.Operator

private lemma norm_realProj_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ‖realProj M‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  exact NNReal.coe_le_coe.mpr (Finset.sup_mono_fun fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    by simpa [← NNReal.coe_le_coe] using Complex.abs_re_le_norm (M i j))

private lemma norm_im_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ‖M.map Complex.im‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  exact NNReal.coe_le_coe.mpr (Finset.sup_mono_fun fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    by simpa [← NNReal.coe_le_coe] using Complex.abs_im_le_norm (M i j))

private lemma map_exp_of_ringHom {N : ℕ} {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [CompleteSpace 𝕜₁]
    [NormedAlgebra ℚ (Matrix (Fin N) (Fin N) 𝕜₁)] [Algebra ℚ (Matrix (Fin N) (Fin N) 𝕜₂)]
    (f : 𝕜₁ →+* 𝕜₂) (hf : Continuous f) (X : Matrix (Fin N) (Fin N) 𝕜₁) :
    (NormedSpace.exp X).map f = NormedSpace.exp (X.map f) := by
  have hcont : Continuous (RingHom.mapMatrix f :
      Matrix (Fin N) (Fin N) 𝕜₁ → Matrix (Fin N) (Fin N) 𝕜₂) :=
    continuous_matrix fun i j ↦ hf.comp ((continuous_apply j).comp (continuous_apply i))
  exact NormedSpace.map_exp (RingHom.mapMatrix f) hcont X

private lemma scheme_conj_eval_liftReal {s N : ℕ} (S : ComplexSplittingScheme s)
    (A B : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    S.conj.eval (liftReal A) (liftReal B) (h : ℂ) =
      (S.eval (liftReal A) (liftReal B) (h : ℂ)).map star := by
  have hexp : ∀ c : ℂ, ∀ X : Matrix (Fin N) (Fin N) ℝ,
      (NormedSpace.exp (c • liftReal X)).map star = NormedSpace.exp (star c • liftReal X) := by
    intro c X
    have h1 := map_exp_of_ringHom (starRingEnd ℂ) Complex.continuous_conj (c • liftReal X)
    have h2 : (c • liftReal X).map (starRingEnd ℂ) = star c • liftReal X := by ext i j; simp
    have h3 : (NormedSpace.exp (c • liftReal X)).map (starRingEnd ℂ) =
        (NormedSpace.exp (c • liftReal X)).map star := by ext i j; simp
    exact h3.symm.trans (h1.trans (congrArg NormedSpace.exp h2))
  suffices ∀ (k : ℕ) (T : ComplexSplittingScheme k),
      T.conj.eval (liftReal A) (liftReal B) (h : ℂ) =
        (T.eval (liftReal A) (liftReal B) (h : ℂ)).map star from this s S
  intro k; induction k with
  | zero =>
    intro T
    rw [ComplexSplittingScheme.eval_def, ComplexSplittingScheme.eval_def]
    simp only [List.finRange_zero, List.foldl_nil, ComplexSplittingScheme.conj_b]
    rw [show star (T.b 0) * (h : ℂ) = star (T.b 0 * (h : ℂ)) by simp [mul_comm]]
    exact (hexp (T.b 0 * (h : ℂ)) B).symm
  | succ m ih =>
    intro T
    rw [ComplexSplittingScheme.eval_def, ComplexSplittingScheme.eval_def]
    simp only [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map]
    let T' : ComplexSplittingScheme m := ⟨fun j ↦ T.a j.castSucc, fun j ↦ T.b j.castSucc⟩
    have hT' : (⟨fun j ↦ T.conj.a j.castSucc, fun j ↦ T.conj.b j.castSucc⟩ :
        ComplexSplittingScheme m) = T'.conj := rfl
    change NormedSpace.exp ((T.conj.b (Fin.last (m + 1)) * (h : ℂ)) • liftReal B) *
        NormedSpace.exp ((T.conj.a (Fin.last m) * (h : ℂ)) • liftReal A) *
        (⟨fun j ↦ T.conj.a j.castSucc, fun j ↦ T.conj.b j.castSucc⟩ :
          ComplexSplittingScheme m).eval (liftReal A) (liftReal B) (h : ℂ) =
      (NormedSpace.exp ((T.b (Fin.last (m + 1)) * (h : ℂ)) • liftReal B) *
        NormedSpace.exp ((T.a (Fin.last m) * (h : ℂ)) • liftReal A) *
        T'.eval (liftReal A) (liftReal B) (h : ℂ)).map star
    rw [hT', ih T']
    have hmul : ∀ X Y : Matrix (Fin N) (Fin N) ℂ, (X * Y).map star = X.map star * Y.map star :=
      fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
    rw [hmul, hmul,
      show T.conj.b (Fin.last (m + 1)) * (h : ℂ) = star (T.b (Fin.last (m + 1)) * (h : ℂ)) by
        simp [mul_comm],
      show T.conj.a (Fin.last m) * (h : ℂ) = star (T.a (Fin.last m) * (h : ℂ)) by
        simp [mul_comm]]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hexp _ _).symm (hexp _ _).symm) rfl

private lemma psiSCc3Scheme_eval_taylor_decomp {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    ∃ E₄ : Matrix (Fin N) (Fin N) ℝ,
      (fun h : ℝ ↦ psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ) -
        (liftReal (NormedSpace.exp (h • (A + B))) +
          ((h : ℂ) ^ 4 * (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I)) • liftReal E₄))
      =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 5 := by
  let D3R : Matrix (Fin N) (Fin N) ℝ :=
    (1 / 8 : ℝ) • (A * B ^ 2 + B ^ 2 * A) + (1 / 4 : ℝ) • (A ^ 2 * B + B * A * B + B * A ^ 2) +
    (1 / 6 : ℝ) • (A ^ 3 + B ^ 3)
  let E₄ : Matrix (Fin N) (Fin N) ℝ := (A + B) * D3R - D3R * (A + B)
  refine ⟨E₄, ?_⟩
  have hD3 : strangD3 (liftReal A) (liftReal B) = liftReal D3R := by
    simp only [strangD3, D3R, ← liftReal_pow, ← liftReal_mul, ← liftReal_add]
    ext i j; simp [Matrix.smul_apply, smul_eq_mul]; ring
  have hE4 : strangD1 (liftReal A) (liftReal B) * strangD3 (liftReal A) (liftReal B) -
      strangD3 (liftReal A) (liftReal B) * strangD1 (liftReal A) (liftReal B) = liftReal E₄ := by
    rw [show strangD1 (liftReal A) (liftReal B) = liftReal (A + B) by simp [strangD1, liftReal_add],
      hD3, ← liftReal_mul, ← liftReal_mul, ← liftReal_sub]
  have hpsi : (fun z : ℂ ↦ psiSCc3Scheme.eval (liftReal A) (liftReal B) z -
      evalPoly4 (mulPoly4 (scalePoly4 (star psiSCc3Alpha) (strangCoeffs (liftReal A) (liftReal B)))
        (scalePoly4 psiSCc3Alpha (strangCoeffs (liftReal A) (liftReal B)))) z) =O[𝓝 (0 : ℂ)]
      fun z ↦ ‖z‖ ^ 5 := by
    simp_rw [eval_psiSCc3Scheme]
    exact isBigO_evalPoly4_mul
      (isBigO_evalPoly4_comp_mul (star psiSCc3Alpha) (strangScheme_taylor4 _ _))
      (isBigO_evalPoly4_comp_mul psiSCc3Alpha (strangScheme_taylor4 _ _))
  have hdiffC : (fun z : ℂ ↦ psiSCc3Scheme.eval (liftReal A) (liftReal B) z -
      (NormedSpace.exp (z • liftReal (A + B)) +
        (z ^ 4 * (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I)) • liftReal E₄)) =O[𝓝 (0 : ℂ)]
      fun z ↦ ‖z‖ ^ 5 := by
    rw [show (fun z : ℂ ↦ psiSCc3Scheme.eval (liftReal A) (liftReal B) z -
        (NormedSpace.exp (z • liftReal (A + B)) +
          (z ^ 4 * (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I)) • liftReal E₄)) =
        fun z ↦ (psiSCc3Scheme.eval (liftReal A) (liftReal B) z -
          evalPoly4 (mulPoly4 (scalePoly4 (star psiSCc3Alpha)
            (strangCoeffs (liftReal A) (liftReal B)))
            (scalePoly4 psiSCc3Alpha (strangCoeffs (liftReal A) (liftReal B)))) z) -
          (NormedSpace.exp (z • liftReal (A + B)) -
            evalPoly4 (expCoeffs (liftReal (A + B))) z) by
      funext z; rw [← hE4, liftReal_add, ← psiSCc3_poly_eq (liftReal A) (liftReal B) z]; abel]
    exact hpsi.sub (exp_sub_evalPoly4_isBigO (liftReal (A + B)))
  have hexpR : ∀ h : ℝ, NormedSpace.exp ((h : ℂ) • liftReal (A + B)) =
      liftReal (NormedSpace.exp (h • (A + B))) := fun h ↦ by
    have h1 := map_exp_of_ringHom Complex.ofRealHom Complex.continuous_ofReal (h • (A + B))
    have h2 : (h • (A + B)).map Complex.ofRealHom = (h : ℂ) • liftReal (A + B) := by
      ext i j; simp [Complex.ofRealHom]; ring
    have h3 : (NormedSpace.exp (h • (A + B))).map Complex.ofRealHom =
        liftReal (NormedSpace.exp (h • (A + B))) := rfl
    rw [← h2, ← h3]; exact h1.symm
  rw [show (fun h : ℝ ↦ psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ) -
      (liftReal (NormedSpace.exp (h • (A + B))) +
        ((h : ℂ) ^ 4 * (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I)) • liftReal E₄)) =
      (fun z : ℂ ↦ psiSCc3Scheme.eval (liftReal A) (liftReal B) z -
        (NormedSpace.exp (z • liftReal (A + B)) +
          (z ^ 4 * (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I)) • liftReal E₄)) ∘
        fun h : ℝ ↦ (h : ℂ) by ext h; simp only [Function.comp_def, hexpR]]
  simpa only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs] using
    hdiffC.comp_tendsto (Complex.continuous_ofReal.tendsto 0)

/-- Real-projection theorem, part (a): imaginary part of `psiSCc3Scheme.eval` on real matrices
is `O(|h|^4)` (`Schro-RC-R1tex.tex:293`). -/
theorem psiSCc3Scheme_im_isBigO {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    (fun h : ℝ ↦ (psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ)).map Complex.im)
      =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 4 := by
  obtain ⟨E₄, hdecomp⟩ := psiSCc3Scheme_eval_taylor_decomp A B
  have him_rem : (fun h : ℝ ↦
      (psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ)).map Complex.im -
        (h ^ 4 * (Real.sqrt 3 / 18 : ℝ)) • E₄) =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 5 := by
    rw [Asymptotics.isBigO_iff] at hdecomp ⊢; obtain ⟨C, hC⟩ := hdecomp; refine ⟨C, ?_⟩
    filter_upwards [hC] with h hh
    rw [show (psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ)).map Complex.im -
        (h ^ 4 * (Real.sqrt 3 / 18 : ℝ)) • E₄ =
        (psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ) -
          (liftReal (NormedSpace.exp (h • (A + B))) +
            ((h : ℂ) ^ 4 * (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I)) • liftReal E₄)).map
          Complex.im by ext i j; simp [← Complex.ofReal_pow]]
    exact (norm_im_le _).trans hh
  have hpow5 : (fun h : ℝ ↦ |h| ^ 5) =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 4 := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    have hle : |h| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact pow_le_pow_of_le_one (abs_nonneg h) hle (by norm_num)
  have hlead : (fun h : ℝ ↦ (h ^ 4 * (Real.sqrt 3 / 18 : ℝ)) • E₄) =O[𝓝 (0 : ℝ)]
      fun h ↦ |h| ^ 4 := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨(Real.sqrt 3 / 18) * ‖E₄‖, Filter.Eventually.of_forall fun h ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 18),
        Real.norm_of_nonneg (by positivity)]; ring_nf; rfl⟩
  simpa using (him_rem.trans hpow5).add hlead

/-- Real-projection theorem, part (b): order-7 pseudo-symmetry `R(-h) * R(h) - 1 = O(|h|^8)`
(`Schro-RC-R1tex.tex:295`). -/
theorem psiSCc3Scheme_realProj_pseudoSymm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    (fun h : ℝ ↦
      realProj (psiSCc3Scheme.eval (liftReal A) (liftReal B) ((-h : ℝ) : ℂ)) *
        realProj (psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ)) - 1) =O[𝓝 (0 : ℝ)]
      fun h ↦ |h| ^ 8 := by
  let M : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun h ↦ psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ)
  let R : ℝ → Matrix (Fin N) (Fin N) ℝ := fun h ↦ realProj (M h)
  let J : ℝ → Matrix (Fin N) (Fin N) ℝ := fun h ↦ (M h).map Complex.im
  have hid : ∀ h : ℝ, R (-h) * R h - 1 = -(J (-h) * J h) := fun h ↦ by
    have hadj := ComplexSplittingScheme.conj_eval_mul_eval_neg_of_isSymmetricConjugate
      psiSCc3Scheme_isSymmetricConjugate (liftReal A) (liftReal B) ((-h : ℝ) : ℂ)
    rw [show -((-h : ℝ) : ℂ) = (h : ℂ) by push_cast; ring,
      scheme_conj_eval_liftReal psiSCc3Scheme A B (-h)] at hadj
    have hmul : (liftReal (R (-h)) - Complex.I • liftReal (J (-h))) *
        (liftReal (R h) + Complex.I • liftReal (J h)) = 1 := by
      simpa only [M,
        show (M (-h)).map star = liftReal (R (-h)) - Complex.I • liftReal (J (-h)) by
          ext i j; apply Complex.ext <;> simp [M, R, J, sub_eq_add_neg],
        ← show M h = liftReal (R h) + Complex.I • liftReal (J h) by
          ext i j; apply Complex.ext <;> simp [M, R, J]] using hadj
    have hrp := congrArg realProj hmul
    rw [realProj_mul_conj_decomp, show realProj (1 : Matrix (Fin N) (Fin N) ℂ) = 1 by
      ext i j; simp [Matrix.one_apply, apply_ite Complex.re]] at hrp
    rw [← hrp]; abel
  have hJ : J =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 4 := psiSCc3Scheme_im_isBigO A B
  have hJneg1 : (fun h : ℝ ↦ J (-h)) =O[𝓝 (0 : ℝ)] fun h ↦ |(-h)| ^ 4 :=
    hJ.comp_tendsto (by simpa using (continuous_neg.tendsto (0 : ℝ)))
  have hJneg : (fun h : ℝ ↦ J (-h)) =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 4 := by
    simpa [abs_neg] using hJneg1
  simpa [R, M, ← hid, show (fun h : ℝ ↦ |h| ^ 4 * |h| ^ 4) = fun h : ℝ ↦ |h| ^ 8 by
    ext h; ring] using (hJneg.mul hJ).neg_left

/-- Real-projection theorem, part (c): real projection of `psiSCc3Scheme` has order 4
`R(h) - exp(h (A + B)) = O(|h|^5)` (`Schro-RC-R1tex.tex:293-294`). -/
theorem psiSCc3Scheme_realProj_order4 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    (fun h : ℝ ↦
      realProj (psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ)) -
        NormedSpace.exp (h • (A + B))) =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 5 := by
  obtain ⟨E₄, hdecomp⟩ := psiSCc3Scheme_eval_taylor_decomp A B
  rw [Asymptotics.isBigO_iff] at hdecomp ⊢; obtain ⟨C, hC⟩ := hdecomp; refine ⟨C, ?_⟩
  filter_upwards [hC] with h hh
  rw [show realProj (psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ)) -
      NormedSpace.exp (h • (A + B)) =
      realProj (psiSCc3Scheme.eval (liftReal A) (liftReal B) (h : ℂ) -
        (liftReal (NormedSpace.exp (h • (A + B))) +
          ((h : ℂ) ^ 4 * (((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.I)) • liftReal E₄)) by
    ext i j; simp [← Complex.ofReal_pow]]
  exact (norm_realProj_le _).trans hh

end RealProjection

/-! ### Section 5: Non-Vacuity Witnesses -/

theorem exists_pairSplittingScheme_isOrder3 :
    ∃ P : PairSplittingScheme 3, P.IsOrder3 ∧ ∀ i, 0 < (P.b i).re :=
  ⟨psiSCc3Scheme.toPair, psiSCc3Scheme_toPair_isOrder3, psiSCc3Scheme_isPositiveRealPart.2⟩

theorem exists_isTripleCompOrder4 :
    ∃ γ : Fin 3 → ℂ, IsTripleCompOrder4 γ ∧ ∀ j, 0 < (γ j).re :=
  ⟨psiSCc4Gamma 1, psiSCc4Gamma_isTripleCompOrder4 (Or.inl rfl), fun j ↦ by
    fin_cases j <;> simp [psiSCc4Gamma, Complex.mul_re]⟩

end Papers.arxiv_2104_02412
