module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Hendrickson, Claude F. Leibovici,
   "Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$", arXiv:2105.00135
   (v1), https://arxiv.org/abs/2105.00135. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ThreeFTwo
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Generalized Hypergeometric Reduction and Gauss Summation Identities

This module formalizes the hypergeometric reduction and summation identities used in Section 4 of
Aaron Hendrickson and Claude F. Leibovici,
*Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$* (`arXiv:2105.00135v4`),
under standard Lean axioms:

1. **${}_3F_2$ to ${}_2F_1$ reduction** (`generalized_3F2_eq_2F1`, `generalized_3F2_one_eq_2F1`,
   `generalized_3F2_one_eq_2F1_of_lt`, `complex_generalized_3F2_eq_2F1`,
   `complex_generalized_3F2_one_eq_2F1`): for $\beta, \gamma, \varepsilon \ne 1$ and $z \ne 0$,
   whenever ${}_3F_2(1, \beta, \gamma; 2, \varepsilon; z)$ converges,
   $${}_3F_2(1, \beta, \gamma; 2, \varepsilon; z) =
     \frac{\varepsilon - 1}{(\beta - 1)(\gamma - 1)z}
     \bigl({}_2F_1(\beta - 1, \gamma - 1; \varepsilon - 1; z) - 1\bigr),$$
   together with its real and complex specializations at $z = 1$ and automatic unit-argument
   convergence when $\beta + \gamma < \varepsilon$ and $\varepsilon \notin -\mathbb{N}$.
2. **Gauss's ${}_2F_1(1)$ summation theorem** (`gauss_2F1_one_eq_gamma`,
   `complex_gauss_2F1_one_eq_gamma`): for parameters with $c + n \ne 0$ ($n \in \mathbb{N}$) and
   $a + b < c$ (over $\mathbb{R}$) or $\Re(c - a - b) > 0$ (over $\mathbb{C}$), convergence of
   ${}_2F_1(a, b; c; 1)$ and evaluation in terms of Gamma functions
   $\Gamma(c)\Gamma(c - a - b) / (\Gamma(c - a)\Gamma(c - b))$.
3. **Explicit ${}_2F_1(1)$ evaluations** (`generalized_2F1_one_sixth_five_sixths`,
   `generalized_2F1_two_thirds_one_third`, `generalized_2F1_neg_one_third_one_third`):
   closed-form values of ${}_2F_1(1/6, 5/6; 3/2; 1) = 3\sqrt{3}/4$,
   ${}_2F_1(2/3, 1/3; 3/2; 1) = 3/2$, and ${}_2F_1(-1/3, 1/3; 1/2; 1) = 1/2$, each deduced
   directly from Gauss's summation theorem and Euler's reflection formula.

## Main declarations

* `Papers.arxiv_2105_00135.generalized_3F2_eq_2F1`,
  `Papers.arxiv_2105_00135.complex_generalized_3F2_eq_2F1`: real and complex reductions of
  ${}_3F_2(1, \beta, \gamma; 2, \varepsilon; z)$ to
  ${}_2F_1(\beta - 1, \gamma - 1; \varepsilon - 1; z)$ for $z \ne 0$.
* `Papers.arxiv_2105_00135.generalized_3F2_one_eq_2F1`,
  `Papers.arxiv_2105_00135.complex_generalized_3F2_one_eq_2F1`,
  `Papers.arxiv_2105_00135.generalized_3F2_one_eq_2F1_of_lt`: unit-argument specializations of
  the ${}_3F_2$ to ${}_2F_1$ reduction identity.
* `Papers.arxiv_2105_00135.gauss_2F1_one_eq_gamma`,
  `Papers.arxiv_2105_00135.complex_gauss_2F1_one_eq_gamma`: real and complex Gauss summation
  theorems at unit argument under the sharp condition $c + n \ne 0$ and $\Re(c - a - b) > 0$.
* `Papers.arxiv_2105_00135.generalized_2F1_one_sixth_five_sixths`,
  `Papers.arxiv_2105_00135.generalized_2F1_two_thirds_one_third`,
  `Papers.arxiv_2105_00135.generalized_2F1_neg_one_third_one_third`: exact ${}_2F_1(1)$
  values needed for the $m = 2$ specialization of Theorem 2.

## Source correspondence

* `hendrickson_leibovici_manuscript.tex` (`arXiv:2105.00135v4`,
  Section 4 ``):
  * ${}_3F_2(1, \beta, \gamma; 2, \epsilon; z)$ reduction identity: `generalized_3F2_eq_2F1`,
    `generalized_3F2_one_eq_2F1`, `generalized_3F2_one_eq_2F1_of_lt`,
    `complex_generalized_3F2_eq_2F1`, `complex_generalized_3F2_one_eq_2F1`.
  * Gauss's hypergeometric summation theorem: `gauss_2F1_one_eq_gamma`,
    `complex_gauss_2F1_one_eq_gamma`, `generalized_2F1_one_sixth_five_sixths`,
    `generalized_2F1_two_thirds_one_third`, `generalized_2F1_neg_one_third_one_third`.

## Formalization notes

* None.
-/

public section

namespace Papers.arxiv_2105_00135

private lemma ascPochhammer_succ_eval_sub_one {K : Type*} [CommRing K] (x : K) (n : ℕ) :
    (ascPochhammer K (n + 1)).eval (x - 1) = (x - 1) * (ascPochhammer K n).eval x := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    sub_add_cancel]

private lemma ascPochhammer_eval_two {K : Type*} [CommRing K] (n : ℕ) :
    (ascPochhammer K n).eval (2 : K) = (((n + 1).factorial : ℕ) : K) := by
  have h := ascPochhammer_succ_eval_sub_one (2 : K) n
  rw [show (2 : K) - 1 = 1 by ring, ascPochhammer_eval_one, one_mul] at h
  exact h.symm

private lemma generalized_3F2_eq_2F1_aux {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {β γ ε z : K} (hβ : β ≠ 1) (hγ : γ ≠ 1) (hε : ε ≠ 1) (hz : z ≠ 0)
    (hsum : Summable (Hypergeometric.generalizedCoeff ![1, β, γ] ![2, ε] z)) :
    Hypergeometric.generalized ![1, β, γ] ![2, ε] z =
      ((ε - 1) / ((β - 1) * (γ - 1) * z)) *
        (Hypergeometric.generalized ![β - 1, γ - 1] ![ε - 1] z - 1) := by
  have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hε1 : ε - 1 ≠ 0 := sub_ne_zero.mpr hε
  have hshift :
      ∀ n : ℕ,
        Hypergeometric.generalizedCoeff ![β - 1, γ - 1] ![ε - 1] z (n + 1) =
          (((β - 1) * (γ - 1) * z) / (ε - 1)) *
            Hypergeometric.generalizedCoeff ![1, β, γ] ![2, ε] z n := by
    intro n
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [ascPochhammer_succ_eval_sub_one, ascPochhammer_succ_eval_sub_one,
      ascPochhammer_succ_eval_sub_one, ascPochhammer_eval_one, ascPochhammer_eval_two, pow_succ]
    have hjf_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hj1f_ne : (((n + 1).factorial : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp
  have hsum_succ :
      Summable (fun n : ℕ ↦
        Hypergeometric.generalizedCoeff ![β - 1, γ - 1] ![ε - 1] z (n + 1)) :=
    (hsum.mul_left (((β - 1) * (γ - 1) * z) / (ε - 1))).congr fun n ↦ (hshift n).symm
  have hsum21 :
      Summable (Hypergeometric.generalizedCoeff ![β - 1, γ - 1] ![ε - 1] z) :=
    (summable_nat_add_iff 1).mp hsum_succ
  have hsplit := hsum21.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, Hypergeometric.generalizedCoeff_zero] at hsplit
  simp_rw [hshift, tsum_mul_left] at hsplit
  rw [← Hypergeometric.generalized_def, ← Hypergeometric.generalized_def] at hsplit
  rw [← hsplit]
  field_simp
  ring

/-- Reduction of ${}_3F_2(1, \beta, \gamma; 2, \varepsilon; z)$ to
${}_2F_1(\beta - 1, \gamma - 1; \varepsilon - 1; z)$ when $\beta, \gamma, \varepsilon \ne 1$,
$z \ne 0$, and the ${}_3F_2$ series converges. -/
theorem generalized_3F2_eq_2F1 {β γ ε z : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (hε : ε ≠ 1) (hz : z ≠ 0)
    (hsum : Summable (Hypergeometric.generalizedCoeff ![1, β, γ] ![2, ε] z)) :
    Hypergeometric.generalized ![1, β, γ] ![2, ε] z =
      ((ε - 1) / ((β - 1) * (γ - 1) * z)) *
        (Hypergeometric.generalized ![β - 1, γ - 1] ![ε - 1] z - 1) :=
  generalized_3F2_eq_2F1_aux hβ hγ hε hz hsum

/-- Reduction of ${}_3F_2(1, \beta, \gamma; 2, \varepsilon; 1)$ to
${}_2F_1(\beta - 1, \gamma - 1; \varepsilon - 1; 1)$ when $\beta, \gamma, \varepsilon \ne 1$
and the ${}_3F_2$ series converges. -/
theorem generalized_3F2_one_eq_2F1 {β γ ε : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (hε : ε ≠ 1)
    (hsum : Summable (Hypergeometric.generalizedCoeff ![1, β, γ] ![2, ε] 1)) :
    Hypergeometric.generalized ![1, β, γ] ![2, ε] 1 =
      ((ε - 1) / ((β - 1) * (γ - 1))) *
        (Hypergeometric.generalized ![β - 1, γ - 1] ![ε - 1] 1 - 1) := by
  simpa only [mul_one] using generalized_3F2_eq_2F1 hβ hγ hε one_ne_zero hsum

/-- Reduction of ${}_3F_2(1, \beta, \gamma; 2, \varepsilon; 1)$ to
${}_2F_1(\beta - 1, \gamma - 1; \varepsilon - 1; 1)$ when $\beta, \gamma, \varepsilon \ne 1$,
$\varepsilon + n \ne 0$ for all $n \in \mathbb{N}$, and $\beta + \gamma < \varepsilon$, with
convergence proved automatically via `Hypergeometric.summable_generalizedCoeff_of_re_pos`. -/
theorem generalized_3F2_one_eq_2F1_of_lt {β γ ε : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (hε : ε ≠ 1)
    (hε_pole : ∀ n : ℕ, ε + (n : ℝ) ≠ 0) (hβγε : β + γ < ε) :
    Hypergeometric.generalized ![1, β, γ] ![2, ε] 1 =
      ((ε - 1) / ((β - 1) * (γ - 1))) *
        (Hypergeometric.generalized ![β - 1, γ - 1] ![ε - 1] 1 - 1) := by
  have hb : ∀ j : Fin 2, ∀ n : ℕ, (![(2 : ℂ), (ε : ℂ)] j) + (n : ℂ) ≠ 0 := by
    intro j n
    fin_cases j
    · change (2 : ℂ) + (n : ℂ) ≠ 0
      exact_mod_cast (by omega : 2 + n ≠ 0)
    · change (ε : ℂ) + (n : ℂ) ≠ 0
      exact_mod_cast hε_pole n
  have hre :
      0 < (∑ j : Fin 2, ![(2 : ℂ), (ε : ℂ)] j -
        ∑ i : Fin 3, ![(1 : ℂ), (β : ℂ), (γ : ℂ)] i).re := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    norm_num
    linarith
  have hsumC :
      Summable (fun n : ℕ ↦
        Hypergeometric.generalizedCoeff ![(1 : ℂ), (β : ℂ), (γ : ℂ)] ![(2 : ℂ), (ε : ℂ)] 1 n) :=
    Hypergeometric.summable_generalizedCoeff_of_re_pos
      ![(1 : ℂ), (β : ℂ), (γ : ℂ)] (b := ![(2 : ℂ), (ε : ℂ)]) (z := (1 : ℂ))
      (by simp) hb hre
  have ha_eq : Complex.ofRealHom ∘ (![1, β, γ] : Fin 3 → ℝ) = ![(1 : ℂ), (β : ℂ), (γ : ℂ)] := by
    funext i
    fin_cases i <;> simp
  have hb_eq : Complex.ofRealHom ∘ (![2, ε] : Fin 2 → ℝ) = ![(2 : ℂ), (ε : ℂ)] := by
    funext j
    fin_cases j <;> simp
  have hsumR : Summable (Hypergeometric.generalizedCoeff ![1, β, γ] ![2, ε] 1) := by
    refine Complex.summable_ofReal.mp ?_
    refine hsumC.congr fun n ↦ ?_
    have hmap := Hypergeometric.map_generalizedCoeff Complex.ofRealHom ![1, β, γ] ![2, ε] 1 n
    rw [ha_eq, hb_eq, map_one] at hmap
    exact hmap.symm
  exact generalized_3F2_one_eq_2F1 hβ hγ hε hsumR

/-- Complex reduction of ${}_3F_2(1, \beta, \gamma; 2, \varepsilon; z)$ to
${}_2F_1(\beta - 1, \gamma - 1; \varepsilon - 1; z)$ when $\beta, \gamma, \varepsilon \ne 1$,
$z \ne 0$, and the ${}_3F_2$ series converges. -/
theorem complex_generalized_3F2_eq_2F1 {β γ ε z : ℂ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (hε : ε ≠ 1)
    (hz : z ≠ 0) (hsum : Summable (Hypergeometric.generalizedCoeff ![1, β, γ] ![2, ε] z)) :
    Hypergeometric.generalized ![1, β, γ] ![2, ε] z =
      ((ε - 1) / ((β - 1) * (γ - 1) * z)) *
        (Hypergeometric.generalized ![β - 1, γ - 1] ![ε - 1] z - 1) :=
  generalized_3F2_eq_2F1_aux hβ hγ hε hz hsum

/-- Complex reduction of ${}_3F_2(1, \beta, \gamma; 2, \varepsilon; 1)$ to
${}_2F_1(\beta - 1, \gamma - 1; \varepsilon - 1; 1)$ when $\beta, \gamma, \varepsilon \ne 1$
and the ${}_3F_2$ series converges. -/
theorem complex_generalized_3F2_one_eq_2F1 {β γ ε : ℂ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (hε : ε ≠ 1)
    (hsum : Summable (Hypergeometric.generalizedCoeff ![1, β, γ] ![2, ε] 1)) :
    Hypergeometric.generalized ![1, β, γ] ![2, ε] 1 =
      ((ε - 1) / ((β - 1) * (γ - 1))) *
        (Hypergeometric.generalized ![β - 1, γ - 1] ![ε - 1] 1 - 1) := by
  simpa only [mul_one] using complex_generalized_3F2_eq_2F1 hβ hγ hε one_ne_zero hsum

/-- Gauss's hypergeometric summation theorem at unit argument over $\mathbb{R}$: for
$c + n \ne 0$ ($n \in \mathbb{N}$) and $a + b < c$, ${}_2F_1(a, b; c; 1)$ converges and equals
$\Gamma(c)\Gamma(c - a - b) / (\Gamma(c - a)\Gamma(c - b))$. -/
theorem gauss_2F1_one_eq_gamma {a b c : ℝ} (hc : ∀ n : ℕ, c + (n : ℝ) ≠ 0) (habc : a + b < c) :
    Summable (Hypergeometric.generalizedCoeff ![a, b] ![c] 1) ∧
      Hypergeometric.generalized ![a, b] ![c] 1 =
        Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  have hcab : 0 < c - a - b := by linarith
  refine ⟨?_, ?_⟩
  · exact (Real.summable_ordinaryHypergeometricCoefficient hc hcab).of_abs.congr fun k ↦ by
      simp [Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient]
  · rw [Hypergeometric.generalized_def]
    simp_rw [Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient, one_pow,
      mul_one]
    exact Real.tsum_ordinaryHypergeometricCoefficient hc hcab

/-- Complex Gauss hypergeometric summation theorem at unit argument: for $c + n \ne 0$
($n \in \mathbb{N}$) and $\Re(c - a - b) > 0$, ${}_2F_1(a, b; c; 1)$ converges and equals
$\Gamma(c)\Gamma(c - a - b) / (\Gamma(c - a)\Gamma(c - b))$. -/
theorem complex_gauss_2F1_one_eq_gamma {a b c : ℂ} (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0)
    (habc : 0 < (c - a - b).re) :
    Summable (Hypergeometric.generalizedCoeff ![a, b] ![c] 1) ∧
      Hypergeometric.generalized ![a, b] ![c] 1 =
        Complex.Gamma c * Complex.Gamma (c - a - b) /
          (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  refine ⟨?_, ?_⟩
  · exact (Complex.summable_ordinaryHypergeometricCoefficient hc habc).congr fun k ↦ by
      simp [Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient]
  · rw [Hypergeometric.generalized_def]
    simp_rw [Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient, one_pow,
      mul_one]
    exact Complex.tsum_ordinaryHypergeometricCoefficient hc habc

private lemma gamma_three_halves :
    Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
  have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  norm_num at h
  exact h

private lemma gamma_one_half_sq : Real.Gamma (1 / 2 : ℝ) ^ 2 = Real.pi := by
  rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]

private lemma gamma_one_sixth_mul_five_sixths :
    Real.Gamma (1 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ) = 2 * Real.pi := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
  have hsub : (1 : ℝ) - 1 / 6 = 5 / 6 := by norm_num
  rw [hsub, show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six] at hrefl
  linarith

/-- Closed-form evaluation ${}_2F_1(1/6, 5/6; 3/2; 1) = 3\sqrt{3}/4$ via Gauss's summation
theorem and Euler's reflection formula. -/
theorem generalized_2F1_one_sixth_five_sixths :
    Hypergeometric.generalized ![(1 / 6 : ℝ), 5 / 6] ![(3 / 2 : ℝ)] 1 = 3 * Real.sqrt 3 / 4 := by
  rw [(gauss_2F1_one_eq_gamma (fun n ↦ by positivity)
    (by norm_num : (1 / 6 : ℝ) + 5 / 6 < 3 / 2)).2]
  have hsub1 : (3 / 2 : ℝ) - 1 / 6 - 5 / 6 = 1 / 2 := by norm_num
  have hsub2 : (3 / 2 : ℝ) - 1 / 6 = 4 / 3 := by norm_num
  have hsub3 : (3 / 2 : ℝ) - 5 / 6 = 2 / 3 := by norm_num
  rw [hsub1, hsub2, hsub3]
  have hG43 : Real.Gamma (4 / 3 : ℝ) = (1 / 3 : ℝ) * Real.Gamma (1 / 3 : ℝ) := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 3 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have hG13_23 : Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ) = 2 * Real.pi / Real.sqrt 3 := by
    have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    have hsub : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [hsub, show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at hrefl
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    rw [hrefl]
    field_simp
  have hG13_ne : Real.Gamma (1 / 3 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have hG23_ne : Real.Gamma (2 / 3 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rw [gamma_three_halves, hG43]
  calc
    (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) /
        ((1 / 3 : ℝ) * Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ))
        = ((1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) ^ 2) /
            ((1 / 3 : ℝ) * (Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ))) := by ring
    _ = ((1 / 2 : ℝ) * Real.pi) / ((1 / 3 : ℝ) * (2 * Real.pi / Real.sqrt 3)) := by
            rw [gamma_one_half_sq, hG13_23]
    _ = 3 * Real.sqrt 3 / 4 := by
            field_simp
            ring

/-- Closed-form evaluation ${}_2F_1(2/3, 1/3; 3/2; 1) = 3/2$ via Gauss's summation theorem and
Euler's reflection formula. -/
theorem generalized_2F1_two_thirds_one_third :
    Hypergeometric.generalized ![(2 / 3 : ℝ), 1 / 3] ![(3 / 2 : ℝ)] 1 = 3 / 2 := by
  rw [(gauss_2F1_one_eq_gamma (fun n ↦ by positivity)
    (by norm_num : (2 / 3 : ℝ) + 1 / 3 < 3 / 2)).2]
  have hsub1 : (3 / 2 : ℝ) - 2 / 3 - 1 / 3 = 1 / 2 := by norm_num
  have hsub2 : (3 / 2 : ℝ) - 2 / 3 = 5 / 6 := by norm_num
  have hsub3 : (3 / 2 : ℝ) - 1 / 3 = 7 / 6 := by norm_num
  rw [hsub1, hsub2, hsub3]
  have hG76 : Real.Gamma (7 / 6 : ℝ) = (1 / 6 : ℝ) * Real.Gamma (1 / 6 : ℝ) := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 6 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have hG16_ne : Real.Gamma (1 / 6 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)).ne'
  have hG56_ne : Real.Gamma (5 / 6 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [gamma_three_halves, hG76]
  calc
    (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) /
        (Real.Gamma (5 / 6 : ℝ) * ((1 / 6 : ℝ) * Real.Gamma (1 / 6 : ℝ)))
        = ((1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) ^ 2) /
            ((1 / 6 : ℝ) * (Real.Gamma (1 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ))) := by ring
    _ = ((1 / 2 : ℝ) * Real.pi) / ((1 / 6 : ℝ) * (2 * Real.pi)) := by
            rw [gamma_one_half_sq, gamma_one_sixth_mul_five_sixths]
    _ = 3 / 2 := by
            field_simp
            ring

/-- Closed-form evaluation ${}_2F_1(-1/3, 1/3; 1/2; 1) = 1/2$ via Gauss's summation theorem and
Euler's reflection formula. -/
theorem generalized_2F1_neg_one_third_one_third :
    Hypergeometric.generalized ![(-1 / 3 : ℝ), 1 / 3] ![(1 / 2 : ℝ)] 1 = 1 / 2 := by
  rw [(gauss_2F1_one_eq_gamma (fun n ↦ by positivity)
    (by norm_num : (-1 / 3 : ℝ) + 1 / 3 < 1 / 2)).2]
  have hsub1 : (1 / 2 : ℝ) - (-1 / 3 : ℝ) - 1 / 3 = 1 / 2 := by norm_num
  have hsub2 : (1 / 2 : ℝ) - (-1 / 3 : ℝ) = 5 / 6 := by norm_num
  have hsub3 : (1 / 2 : ℝ) - 1 / 3 = 1 / 6 := by norm_num
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hsub1, hsub2, hsub3]
  calc
    Real.Gamma (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) /
        (Real.Gamma (5 / 6 : ℝ) * Real.Gamma (1 / 6 : ℝ))
        = Real.Gamma (1 / 2 : ℝ) ^ 2 / (Real.Gamma (1 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ)) := by
            ring
    _ = Real.pi / (2 * Real.pi) := by rw [gamma_one_half_sq, gamma_one_sixth_mul_five_sixths]
    _ = 1 / 2 := by field_simp

end Papers.arxiv_2105_00135
