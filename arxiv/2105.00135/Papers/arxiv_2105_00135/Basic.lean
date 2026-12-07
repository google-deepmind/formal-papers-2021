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

public import PaperLib.Analysis.SpecialFunctions.FallingFactorial
public import PaperLib.Analysis.SpecialFunctions.KGamma
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2105_00135.PolynomialConvexity

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2 Recalls, Unique Minimizer $x_m$, and Minimum Asymptotics of $f_m(x)$

This module builds on `Papers.arxiv_2105_00135.PolynomialConvexity` to formalize the Section 2
preliminaries, the Section 3 minimizer existence, uniqueness, explicit formula, and asymptotic
limits, and the Section 4 limiting envelope in Aaron Hendrickson and Claude F. Leibovici,
*Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$* (`arXiv:2105.00135v4`):

1. **Section 2 special-function recalls**:
   * `gamma_eq_integral` and `complex_gamma_eq_integral`: Euler's integral representation
     $\Gamma(s) = \int_0^\infty t^{s-1} e^{-t}\, \mathrm{d}t$ for $s > 0$ and $\mathrm{Re}\, s > 0$
     (Definition 1).
   * `fallingFactorial_eq_gamma_div` and `complex_fallingFactorial_eq_gamma_div`: generalized
     falling factorial $(s)^{(n)} = \Gamma(s + 1) / \Gamma(s + 1 - n)$ (Definition 2).
   * `ascPochhammer_eval_eq_gamma_div` and `ascPochhammer_eval_eq_gamma_div_of_ne_neg_nat`: rising
     Pochhammer symbol $(s)_n = \Gamma(s + n) / \Gamma(s)$ for $s > 0$ and more generally for
     $s \notin -\mathbb{N}$ (Definition 3).
   * `generalized_hypergeom_eq_tsum`: generalized hypergeometric series ${}_pF_q(a; b; z)$
     (Definition 4).
   * `Real.kGamma`, `Real.kPochhammer` (imported from
     `PaperLib.Analysis.SpecialFunctions.KGamma`), `kGamma_eq`, `kPochhammer_eq` (Definition 5),
     and `kPochhammer_eq_pow_mul_ascPochhammer`: the Mubeen–Rehman scaling identity
     $(\alpha)_{n,k} = k^n (\alpha / k)_n$ (Relation 1).
2. **Existence, uniqueness, and localization of the minimizer** (`existsUnique_isMinOn_f`,
   `existsUnique_isMinOn_f_mem_Icc`, `minimizer`, `minimizer_isMinOn`, `minimizer_unique`,
   `deriv_f_minimizer`, `minimizer_eq_of_deriv_eq_zero`, `minimizer_mem_Icc`, `minimizer_mem_Ioc`,
   `exists_minimizer_witness`): for every positive even $m$, $f_m'$ has a unique real root
   $x_m \in (-1, -1/2]$, which is the unique global minimizer of $f_m$ on $\mathbb{R}$ (Theorem 1).
3. **Explicit minimum value and asymptotic limits** (`f_minimizer_eq`, `f_eq_of_isMinOn`,
   `f_minimizer_mem_Icc`, `f_minimizer_two`, `tendsto_f_minimizer`, `tendsto_minimizer`,
   `tendsto_f_minimizer_even`, `tendsto_minimizer_even`, `tendsto_f_of_abs_lt_one`,
   `strictMonoOn_inv_one_sub`): $f_m(x_m) = (1 + m)/(1 + m(1 - x_m)) \in [1/2, 3/4]$ with
   $f_2(x_2) = 3/4$, $\lim_{m \to \infty} f_m(x_m) = 1/2$ (Lemma 2), $\lim_{m \to \infty} x_m = -1$,
   and $\lim_{m \to \infty} f_m(x) = (1 - x)^{-1}$ on $|x| < 1$ (Section 4).

## Main declarations

* `Papers.arxiv_2105_00135.gamma_eq_integral`,
  `Papers.arxiv_2105_00135.complex_gamma_eq_integral`,
  `Papers.arxiv_2105_00135.fallingFactorial_eq_gamma_div`,
  `Papers.arxiv_2105_00135.complex_fallingFactorial_eq_gamma_div`,
  `Papers.arxiv_2105_00135.ascPochhammer_eval_eq_gamma_div`,
  `Papers.arxiv_2105_00135.ascPochhammer_eval_eq_gamma_div_of_ne_neg_nat`,
  `Papers.arxiv_2105_00135.complex_ascPochhammer_eval_eq_gamma_div_of_ne_neg_nat`,
  `Papers.arxiv_2105_00135.generalized_hypergeom_eq_tsum`,
  `Papers.arxiv_2105_00135.kGamma_eq`,
  `Papers.arxiv_2105_00135.kPochhammer_eq`,
  `Papers.arxiv_2105_00135.kPochhammer_eq_pow_mul_ascPochhammer`: Section 2 recalls.
* `Papers.arxiv_2105_00135.existsUnique_isMinOn_f`,
  `Papers.arxiv_2105_00135.existsUnique_isMinOn_f_mem_Icc`,
  `Papers.arxiv_2105_00135.minimizer`, `Papers.arxiv_2105_00135.minimizer_isMinOn`,
  `Papers.arxiv_2105_00135.minimizer_unique`, `Papers.arxiv_2105_00135.deriv_f_minimizer`,
  `Papers.arxiv_2105_00135.minimizer_eq_of_deriv_eq_zero`,
  `Papers.arxiv_2105_00135.existsUnique_deriv_f_eq_zero`,
  `Papers.arxiv_2105_00135.minimizer_mem_Icc`, `Papers.arxiv_2105_00135.minimizer_mem_Ioc`,
  `Papers.arxiv_2105_00135.gPoly_eval_minimizer`,
  `Papers.arxiv_2105_00135.exists_minimizer_witness`: Theorem 1, root characterization, and
  standing-hypothesis witness.
* `Papers.arxiv_2105_00135.f_minimizer_eq_sInf`, `Papers.arxiv_2105_00135.f_minimizer_eq`,
  `Papers.arxiv_2105_00135.f_eq_of_isMinOn`,
  `Papers.arxiv_2105_00135.f_minimizer_mem_Icc`, `Papers.arxiv_2105_00135.f_minimizer_two`,
  `Papers.arxiv_2105_00135.tendsto_f_minimizer`,
  `Papers.arxiv_2105_00135.minimizer_eq_of_f_minimizer`,
  `Papers.arxiv_2105_00135.tendsto_minimizer`,
  `Papers.arxiv_2105_00135.tendsto_f_minimizer_even`,
  `Papers.arxiv_2105_00135.tendsto_minimizer_even`,
  `Papers.arxiv_2105_00135.tendsto_f_of_abs_lt_one`,
  `Papers.arxiv_2105_00135.strictMonoOn_inv_one_sub`: Lemma 2, even-subtype limits, and
  Section 4 limiting observations.

## Source correspondence

* `hendrickson_leibovici_manuscript.tex` (`arXiv:2105.00135v4`):
  * Section 2, Definition 1 (``): `gamma_eq_integral`,
    `complex_gamma_eq_integral`.
  * Section 2, Definition 2 (``): `fallingFactorial_eq_gamma_div`,
    `complex_fallingFactorial_eq_gamma_div`.
  * Section 2, Definition 3 (``): `ascPochhammer_eval_eq_gamma_div`,
    `ascPochhammer_eval_eq_gamma_div_of_ne_neg_nat`,
    `complex_ascPochhammer_eval_eq_gamma_div_of_ne_neg_nat`.
  * Section 2, Definition 4 (``): `generalized_hypergeom_eq_tsum`.
  * Section 2, Definition 5 (``) & Relation 1: `kGamma_eq`,
    `kPochhammer_eq`, `kPochhammer_eq_pow_mul_ascPochhammer`.
  * Section 3, Theorem 1 (``):
    `existsUnique_isMinOn_f`, `existsUnique_isMinOn_f_mem_Icc`, `minimizer`, `minimizer_mem_Icc`,
    `deriv_f_minimizer`, `existsUnique_deriv_f_eq_zero`, `gPoly_eval_minimizer`,
    `exists_minimizer_witness`.
  * Section 3, Lemma 2 (``): `f_minimizer_eq`, `f_eq_of_isMinOn`,
    `f_minimizer_mem_Icc`, `f_minimizer_two`, `tendsto_f_minimizer`, `tendsto_f_minimizer_even`.
  * Section 4 (``): `minimizer_eq_of_f_minimizer`, `tendsto_minimizer`,
    `tendsto_minimizer_even`, `tendsto_f_of_abs_lt_one`, `strictMonoOn_inv_one_sub`.

## Formalization notes

* None.
-/

public section

namespace Papers.arxiv_2105_00135

open scoped Polynomial

/-! ### Section 2 explicit recalls -/

/-- **Section 2, Definition 1** (`def:poch_sym`): Euler's Gamma function integral representation
$\Gamma(s) = \int_0^\infty t^{s-1} e^{-t}\, \mathrm{d}t$ for $s > 0$. -/
theorem gamma_eq_integral {s : ℝ} (hs : 0 < s) :
    Real.Gamma s = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (s - 1) :=
  Real.Gamma_eq_integral hs

/-- **Section 2, Definition 1** (`def:poch_sym`, complex domain): Euler's Gamma function integral
representation $\Gamma(s) =
  \int_0^\infty t^{s-1} e^{-t}\, \mathrm{d}t$ for $\mathrm{Re}\, s > 0$. -/
theorem complex_gamma_eq_integral {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- **Section 2, Definition 2** (`def:FactorialPower`): generalized falling factorial
$(t)^{(\alpha)} = \Gamma(t + 1) / \Gamma(t + 1 - \alpha)$. -/
theorem fallingFactorial_eq_gamma_div (t α : ℝ) :
    PaperLib.Real.fallingFactorial t α = Real.Gamma (t + 1) / Real.Gamma (t + 1 - α) :=
  PaperLib.Real.fallingFactorial_def t α

/-- **Section 2, Definition 2** (`def:FactorialPower`, complex domain): generalized falling
factorial $(z)^{(\alpha)} = \Gamma(z + 1) / \Gamma(z + 1 - \alpha)$. -/
theorem complex_fallingFactorial_eq_gamma_div (z α : ℂ) :
    PaperLib.Complex.fallingFactorial z α = Complex.Gamma (z + 1) / Complex.Gamma (z + 1 - α) :=
  PaperLib.Complex.fallingFactorial_def z α

/-- **Section 2, Definition 3** (`def:pochhammer_symbol`): rising Pochhammer symbol
$(s)_n = \Gamma(s + n) / \Gamma(s)$ for $s > 0$ and $n \in \mathbb{N}$. -/
theorem ascPochhammer_eval_eq_gamma_div {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (ascPochhammer ℝ n).eval s = Real.Gamma (s + (n : ℝ)) / Real.Gamma s := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero, ascPochhammer_zero, Polynomial.eval_one,
      div_self (Real.Gamma_pos_of_pos hs).ne']
  | succ n ih =>
    have hsn : s + (n : ℝ) ≠ 0 := by positivity
    have hadd : s + ((n + 1 : ℕ) : ℝ) = (s + (n : ℝ)) + 1 := by
      push_cast
      ring
    rw [ascPochhammer_succ_eval, ih, hadd, Real.Gamma_add_one hsn]
    ring

/-- **Section 2, Definition 3** (`def:pochhammer_symbol`, non-pole domain): rising Pochhammer
symbol $(s)_n = \Gamma(s + n) / \Gamma(s)$ for any $s \in \mathbb{R} \setminus (-\mathbb{N})$ and
$n \in \mathbb{N}$. -/
theorem ascPochhammer_eval_eq_gamma_div_of_ne_neg_nat {s : ℝ} (hs : ∀ k : ℕ, s + (k : ℝ) ≠ 0)
    (n : ℕ) :
    (ascPochhammer ℝ n).eval s = Real.Gamma (s + (n : ℝ)) / Real.Gamma s := by
  have hs_ne_neg : ∀ k : ℕ, s ≠ -(k : ℝ) := fun k hk ↦ hs k (by rw [hk, neg_add_cancel])
  have hGamma0 : Real.Gamma s ≠ 0 := Real.Gamma_ne_zero hs_ne_neg
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero, ascPochhammer_zero, Polynomial.eval_one, div_self hGamma0]
  | succ n ih =>
    have hsn : s + (n : ℝ) ≠ 0 := hs n
    have hadd : s + ((n + 1 : ℕ) : ℝ) = (s + (n : ℝ)) + 1 := by
      push_cast
      ring
    rw [ascPochhammer_succ_eval, ih, hadd, Real.Gamma_add_one hsn]
    ring

/-- **Section 2, Definition 3** (`def:pochhammer_symbol`, complex non-pole domain): rising
Pochhammer symbol $(s)_n = \Gamma(s + n) / \Gamma(s)$ for any
$s \in \mathbb{C} \setminus (-\mathbb{N})$ and $n \in \mathbb{N}$. -/
theorem complex_ascPochhammer_eval_eq_gamma_div_of_ne_neg_nat {s : ℂ}
    (hs : ∀ k : ℕ, s + (k : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval s = Complex.Gamma (s + (n : ℂ)) / Complex.Gamma s := by
  have hs_ne_neg : ∀ k : ℕ, s ≠ -(k : ℂ) := fun k hk ↦ hs k (by rw [hk, neg_add_cancel])
  have hGamma0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs_ne_neg
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero, ascPochhammer_zero, Polynomial.eval_one, div_self hGamma0]
  | succ n ih =>
    have hsn : s + (n : ℂ) ≠ 0 := hs n
    have hadd : s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 := by
      push_cast
      ring
    rw [ascPochhammer_succ_eval, ih, hadd, Complex.Gamma_add_one (s + (n : ℂ)) hsn]
    ring

/-- **Section 2, Definition 4** (`def:pFq_function`): series expansion of the generalized
hypergeometric series ${}_pF_q(a_1, \dots, a_p; b_1, \dots, b_q; z)$. -/
theorem generalized_hypergeom_eq_tsum {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) :
    Hypergeometric.generalized a b z = ∑' k : ℕ,
      ((∏ i : Fin p, (ascPochhammer K k).eval (a i)) * z ^ k) /
        ((k.factorial : K) * ∏ j : Fin q, (ascPochhammer K k).eval (b j)) := by
  rw [Hypergeometric.generalized_def]
  simp_rw [Hypergeometric.generalizedCoeff_def]

/-- **Section 2, Definition 5** (`def:k_gamma_function`): Díaz–Pariguan $k$-gamma function
$\Gamma_k(x) = k^{x / k - 1} \Gamma(x / k)$. -/
theorem kGamma_eq (k x : ℝ) :
    Real.kGamma k x = k ^ (x / k - 1) * Real.Gamma (x / k) :=
  Real.kGamma_def k x

/-- **Section 2, Definition 5** (`def:k_gamma_function`): Pochhammer $k$-symbol
$(x)_{n,k} = \Gamma_k(x + n k) / \Gamma_k(x)$. -/
theorem kPochhammer_eq (k x : ℝ) (n : ℤ) :
    Real.kPochhammer k x n = Real.kGamma k (x + (n : ℝ) * k) / Real.kGamma k x :=
  Real.kPochhammer_def k x n

/-- **Section 2, Relation 1** (`def:k_gamma_function`): Mubeen–Rehman scaling relation
$(\alpha)_{n,k} = k^n (\alpha / k)_n$ for $k > 0$, $\alpha > 0$, and $n \in \mathbb{N}$. -/
theorem kPochhammer_eq_pow_mul_ascPochhammer {k α : ℝ} (hk : 0 < k) (hα : 0 < α) (n : ℕ) :
    Real.kPochhammer k α n = k ^ n * (ascPochhammer ℝ n).eval (α / k) :=
  Real.kPochhammer_natCast_eq_pow_mul_ascPochhammer hk hα n

/-! ### Theorem 1: Existence, uniqueness, and localization of the minimizer $x_m$ -/

private lemma isMinOn_of_strictConvexOn_of_deriv_eq_zero {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {x₀ : ℝ} (hx₀_deriv : deriv (f m) x₀ = 0) :
    IsMinOn (f m) Set.univ x₀ := by
  have hsc : StrictConvexOn ℝ Set.univ (f m) := f_strictConvexOn hm hm0
  intro y _
  rw [Set.mem_ofPred_eq]
  by_cases hyx : y = x₀
  · rw [hyx]
  · have hd_line : HasDerivAt (fun t : ℝ ↦ f m (x₀ + t * (y - x₀))) 0 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t * (y - x₀)) (y - x₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x₀)).const_add x₀
      have hf0 : HasDerivAt (f m) 0 (x₀ + (0 : ℝ) * (y - x₀)) := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (fPoly m).eval x) 0 x₀ := by
          rw [← hx₀_deriv, deriv_f_eq_eval_derivative]
          exact (fPoly m).hasDerivAt x₀
        have hpt0 : x₀ + (0 : ℝ) * (y - x₀) = x₀ := by ring
        rw [hpt0]
        exact h1
      exact (HasDerivAt.comp (0 : ℝ) hf0 hlin).congr_deriv (zero_mul _)
    have hslope_lim : Filter.Tendsto
        (fun t : ℝ ↦ (f m (x₀ + t * (y - x₀)) - f m x₀) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 := hd_line.tendsto_slope_zero_right
      refine h1.congr fun t ↦ ?_
      simp [div_eq_inv_mul]
    have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (f m (x₀ + t * (y - x₀)) - f m x₀) / t ≤ f m y - f m x₀ := by
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo] with t ht
      have hconv := hsc.2 (Set.mem_univ x₀) (Set.mem_univ y) (Ne.symm hyx)
        (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hpt : (1 - t) • x₀ + t • y = x₀ + t * (y - x₀) := by
        simp [smul_eq_mul]
        ring
      rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
      rw [div_le_iff₀ ht.1]
      linarith
    have hnonneg : 0 ≤ f m y - f m x₀ :=
      le_of_tendsto hslope_lim hbound
    linarith

private lemma eq_of_strictConvexOn_of_isMinOn {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {x₀ y : ℝ} (hx₀ : IsMinOn (f m) Set.univ x₀) (hy : IsMinOn (f m) Set.univ y) :
    y = x₀ := by
  by_contra hyx
  have hsc : StrictConvexOn ℝ Set.univ (f m) := f_strictConvexOn hm hm0
  have hmid := hsc.2 (Set.mem_univ x₀) (Set.mem_univ y) (Ne.symm hyx)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmin1 := hx₀ (Set.mem_univ ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y))
  have hmin2 := hy (Set.mem_univ x₀)
  rw [Set.mem_ofPred_eq] at hmin1 hmin2
  simp only [smul_eq_mul] at hmid hmin1
  linarith

private lemma exists_isMinOn_f_mem_Icc {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ∃ x₀ ∈ Set.Icc (-1 : ℝ) (-1 / 2), IsMinOn (f m) Set.univ x₀ := by
  have hcont : ContinuousOn (deriv (f m)) (Set.Icc (-1 : ℝ) (-1 / 2)) := by
    have heq : deriv (f m) = fun y ↦ (Polynomial.derivative (fPoly m)).eval y := by
      ext y
      exact deriv_f_eq_eval_derivative m y
    rw [heq]
    exact (Polynomial.derivative (fPoly m)).continuous.continuousOn
  have hneg1 : deriv (f m) (-1) < 0 := by
    rw [deriv_f_neg_one hm]
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_deriv⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -1 / 2) hcont
    ⟨hneg1.le, deriv_f_neg_half_nonneg hm hm0⟩
  exact ⟨x₀, hx₀_mem, isMinOn_of_strictConvexOn_of_deriv_eq_zero hm hm0 hx₀_deriv⟩

/-- **Theorem 1** (`thm:fn_has_a_unique_minimizer`): for every positive even integer $m$,
$f_m$ admits a unique global minimizer on $\mathbb{R}$. -/
theorem existsUnique_isMinOn_f {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ∃! x : ℝ, IsMinOn (f m) Set.univ x := by
  obtain ⟨x₀, _, hmin⟩ := exists_isMinOn_f_mem_Icc hm hm0
  exact ⟨x₀, hmin, fun y hy ↦ eq_of_strictConvexOn_of_isMinOn hm hm0 hmin hy⟩

/-- **Theorem 1** (`thm:fn_has_a_unique_minimizer`, bundled localization): for every positive even
integer $m$, $f_m$ admits a unique global minimizer on $\mathbb{R}$ lying in $[-1, -1/2]$. -/
theorem existsUnique_isMinOn_f_mem_Icc {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ∃! x : ℝ, IsMinOn (f m) Set.univ x ∧ x ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
  obtain ⟨x₀, hx₀_mem, hmin⟩ := exists_isMinOn_f_mem_Icc hm hm0
  exact ⟨x₀, ⟨hmin, hx₀_mem⟩, fun y hy ↦ eq_of_strictConvexOn_of_isMinOn hm hm0 hmin hy.1⟩

/-- The unique global minimizer $x_m = \arg\inf_{x \in \mathbb{R}} f_m(x)$ for positive even $m$. -/
noncomputable def minimizer {m : ℕ} (hm : Even m) (hm0 : 0 < m) : ℝ :=
  Classical.choose (existsUnique_isMinOn_f hm hm0).exists

/-- `minimizer hm hm0` is a global minimizer of $f_m$ on $\mathbb{R}$. -/
theorem minimizer_isMinOn {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    IsMinOn (f m) Set.univ (minimizer hm hm0) :=
  Classical.choose_spec (existsUnique_isMinOn_f hm hm0).exists

/-- Uniqueness of the global minimizer of $f_m$ on $\mathbb{R}$. -/
theorem minimizer_unique {m : ℕ} (hm : Even m) (hm0 : 0 < m) {y : ℝ}
    (hy : IsMinOn (f m) Set.univ y) :
    y = minimizer hm hm0 :=
  (existsUnique_isMinOn_f hm hm0).unique hy (minimizer_isMinOn hm hm0)

/-- The derivative $f_m'$ vanishes at $x_m$. -/
theorem deriv_f_minimizer {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    deriv (f m) (minimizer hm hm0) = 0 :=
  (minimizer_isMinOn hm hm0).isLocalMin (Filter.univ_mem) |>.deriv_eq_zero

/-- Any critical point of $f_m$ on $\mathbb{R}$ coincides with $x_m$. -/
theorem minimizer_eq_of_deriv_eq_zero {m : ℕ} (hm : Even m) (hm0 : 0 < m) {y : ℝ}
    (hy : deriv (f m) y = 0) :
    y = minimizer hm hm0 :=
  minimizer_unique hm hm0 (isMinOn_of_strictConvexOn_of_deriv_eq_zero hm hm0 hy)

/-- Uniqueness of the real root of $f_m'$ on $\mathbb{R}$ for every positive even $m$
(Theorem 1 proof, `thm:fn_has_a_unique_minimizer`). -/
theorem existsUnique_deriv_f_eq_zero {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ∃! x : ℝ, deriv (f m) x = 0 :=
  ⟨minimizer hm hm0, deriv_f_minimizer hm hm0,
    fun _ hy ↦ minimizer_eq_of_deriv_eq_zero hm hm0 hy⟩

/-- Localization $x_m \in [-1, -1/2]$ for every positive even $m$ (Theorem 1). -/
theorem minimizer_mem_Icc {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    minimizer hm hm0 ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
  obtain ⟨x₀, hx₀_mem, hmin⟩ := exists_isMinOn_f_mem_Icc hm hm0
  rw [← minimizer_unique hm hm0 hmin]
  exact hx₀_mem

/-- Strict lower localization $x_m \in (-1, -1/2]$ for every positive even $m$. -/
theorem minimizer_mem_Ioc {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    minimizer hm hm0 ∈ Set.Ioc (-1 : ℝ) (-1 / 2) := by
  have hmem := minimizer_mem_Icc hm hm0
  refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
  intro heq
  have hd := deriv_f_minimizer hm hm0
  rw [← heq, deriv_f_neg_one hm] at hd
  have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  linarith

/-- Root equation $g_m(x_m) = m x_m^{m+1} - (m + 1) x_m^m + 1 = 0$. -/
theorem gPoly_eval_minimizer {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (gPoly m).eval (minimizer hm hm0) = 0 := by
  have hmem := minimizer_mem_Icc hm hm0
  have hx1 : minimizer hm hm0 ≠ 1 := by linarith [hmem.2]
  have hd := deriv_f_minimizer hm hm0
  rw [deriv_f_eq_gPoly_div hx1 m, div_eq_zero_iff] at hd
  rcases hd with h0 | hden
  · exact h0
  · exfalso
    exact pow_ne_zero 2 (sub_ne_zero.mpr hx1.symm) hden

/-! ### Lemma 2: Explicit minimum value, bounds, and asymptotic limits -/

/-- The minimum value $f_m(x_m)$ equals $\inf_{x \in \mathbb{R}} f_m(x)$. -/
theorem f_minimizer_eq_sInf {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    f m (minimizer hm hm0) = sInf (Set.range (f m)) := by
  have hmin := minimizer_isMinOn hm hm0
  refine le_antisymm ?_ (csInf_le ⟨f m (minimizer hm hm0), ?_⟩ ⟨minimizer hm hm0, rfl⟩)
  · refine le_csInf ⟨f m 0, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨y, rfl⟩
    exact hmin (Set.mem_univ y)
  · rintro _ ⟨y, rfl⟩
    exact hmin (Set.mem_univ y)

/-- **Lemma 2(i)** (`lem:fmin_explicit_form`): $f_m(x_m) = \frac{1 + m}{1 + m(1 - x_m)}$. -/
theorem f_minimizer_eq {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    f m (minimizer hm hm0) = (1 + (m : ℝ)) / (1 + (m : ℝ) * (1 - minimizer hm hm0)) := by
  set x := minimizer hm hm0
  have hmem := minimizer_mem_Icc hm hm0
  have hx1 : x ≠ 1 := by linarith [hmem.2]
  have hg := gPoly_eval_minimizer hm hm0
  rw [gPoly_eval] at hg
  push_cast at hg
  have hden1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hden2 : 1 + (m : ℝ) * (1 - x) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    nlinarith [hmem.2]
  have hpow : x ^ (m + 1) * (1 + (m : ℝ) * (1 - x)) = x := by
    calc
      x ^ (m + 1) * (1 + (m : ℝ) * (1 - x))
          = x * (1 - ((m : ℝ) * x ^ (m + 1) - ((m : ℝ) + 1) * x ^ m + 1)) := by
              rw [pow_succ]
              ring
      _ = x * (1 - 0) := by rw [hg]
      _ = x := by ring
  rw [f_eq_one_sub_pow_div hx1 m, div_eq_div_iff hden1 hden2]
  calc
    (1 - x ^ (m + 1)) * (1 + (m : ℝ) * (1 - x))
        = 1 + (m : ℝ) * (1 - x) - x ^ (m + 1) * (1 + (m : ℝ) * (1 - x)) := by ring
    _ = 1 + (m : ℝ) * (1 - x) - x := by rw [hpow]
    _ = (1 + (m : ℝ)) * (1 - x) := by ring

/-- **Lemma 2(i)** (`lem:fmin_explicit_form`, unbundled form): if $x$ minimizes $f_m$ on
$\mathbb{R}$ for positive even $m$, then $f_m(x) = \frac{1 + m}{1 + m(1 - x)}$. -/
theorem f_eq_of_isMinOn {m : ℕ} (hm : Even m) (hm0 : 0 < m) {x : ℝ}
    (hx : IsMinOn (f m) Set.univ x) :
    f m x = (1 + (m : ℝ)) / (1 + (m : ℝ) * (1 - x)) := by
  rw [minimizer_unique hm hm0 hx]
  exact f_minimizer_eq hm hm0

/-- **Lemma 2(ii)** (`lem:fmin_explicit_form`): $f_m(x_m) \in [1/2, 3/4]$ for all positive
even $m$. -/
theorem f_minimizer_mem_Icc {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    f m (minimizer hm hm0) ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (two_le_of_even_of_pos hm hm0)
  have hmem := minimizer_mem_Icc hm hm0
  rw [f_minimizer_eq hm hm0]
  have hden_pos : 0 < 1 + (m : ℝ) * (1 - minimizer hm hm0) := by nlinarith [hmem.2]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]
    nlinarith [hmem.1]
  · rw [div_le_iff₀ hden_pos]
    nlinarith [hmem.2]

/-- **Lemma 2(iii)** (`lem:fmin_explicit_form`): at $m = 2$, $f_2(x_2) = 3/4$. -/
theorem f_minimizer_two :
    f 2 (minimizer even_two zero_lt_two) = 3 / 4 := by
  have hnh : deriv (f 2) (-1 / 2) = 0 := by
    rw [deriv_f_neg_half even_two]
    norm_num
  have hx2 : minimizer even_two zero_lt_two = -1 / 2 :=
    (minimizer_eq_of_deriv_eq_zero even_two zero_lt_two hnh).symm
  rw [f_minimizer_eq even_two zero_lt_two, hx2]
  norm_num

/-- **Lemma 2(iv)** (`lem:fmin_explicit_form`): $\lim_{m \to \infty} f_m(x_m) = 1/2$ along
positive even integers $m = 2(n + 1)$. -/
theorem tendsto_f_minimizer :
    Filter.Tendsto
      (fun n : ℕ ↦ f (2 * (n + 1)) (minimizer (even_two_mul (n + 1)) (by positivity)))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy_gt, hy_lt⟩ : ∃ y : ℝ, -1 < y ∧ y < -1 / 2 ∧ 1 / (1 - y) < 1 / 2 + ε / 2 := by
    refine ⟨-1 + min (1 / 4) (ε / 2), ?_, ?_, ?_⟩
    · have : 0 < min (1 / 4 : ℝ) (ε / 2) := lt_min (by norm_num) (half_pos hε)
      linarith
    · have : min (1 / 4 : ℝ) (ε / 2) ≤ 1 / 4 := min_le_left _ _
      linarith
    · have hmin_pos : 0 < min (1 / 4 : ℝ) (ε / 2) := lt_min (by norm_num) (half_pos hε)
      have hmin_le1 : min (1 / 4 : ℝ) (ε / 2) ≤ 1 / 4 := min_le_left _ _
      have hmin_le2 : min (1 / 4 : ℝ) (ε / 2) ≤ ε / 2 := min_le_right _ _
      have hden : 1 - (-1 + min (1 / 4 : ℝ) (ε / 2)) = 2 - min (1 / 4 : ℝ) (ε / 2) := by ring
      rw [hden, div_lt_iff₀ (by linarith)]
      nlinarith
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨hy_gt, by linarith [hy_lt.1]⟩
  have hy_ne1 : y ≠ 1 := by linarith [hy_lt.1]
  have hy_den : 0 < 1 - y := by linarith [hy_lt.1]
  have hpow_lim : Filter.Tendsto (fun n : ℕ ↦ |y| ^ (2 * (n + 1) + 1) / (1 - y))
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg y) hy_abs
    have hsub : Filter.Tendsto (fun n : ℕ ↦ 2 * (n + 1) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 2 * (n + 1) + 1))
        (Filter.tendsto_id (α := ℕ))
    simpa using (h1.comp hsub).div_const (1 - y)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  set m := 2 * (n + 1)
  have hm_even : Even m := even_two_mul (n + 1)
  have hm_pos : 0 < m := by positivity
  have hlower : 1 / 2 ≤ f m (minimizer hm_even hm_pos) :=
    (f_minimizer_mem_Icc hm_even hm_pos).1
  have hupper1 : f m (minimizer hm_even hm_pos) ≤ f m y :=
    minimizer_isMinOn hm_even hm_pos (Set.mem_univ y)
  have hupper2 : f m y ≤ 1 / (1 - y) + |y| ^ (m + 1) / (1 - y) := by
    rw [f_eq_one_sub_pow_div hy_ne1 m, sub_div]
    have hneg_le : -y ^ (m + 1) ≤ |y| ^ (m + 1) := by
      calc
        -y ^ (m + 1) ≤ |y ^ (m + 1)| := neg_le_abs _
        _ = |y| ^ (m + 1) := abs_pow y (m + 1)
    have hdiv_le : -y ^ (m + 1) / (1 - y) ≤ |y| ^ (m + 1) / (1 - y) :=
      div_le_div_of_nonneg_right hneg_le hy_den.le
    linarith [sub_eq_add_neg (1 / (1 - y)) (y ^ (m + 1) / (1 - y)),
      neg_div (1 - y) (y ^ (m + 1))]
  have hpow_bound : |y| ^ (m + 1) / (1 - y) < ε / 2 := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg y) _) hy_den.le)]
      at this
    exact this
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith [hy_lt.2]

/-- Algebraic inversion of Lemma 2(i):
$x_m = 1 + \frac{1}{m} - \frac{1 + 1/m}{f_m(x_m)}$. -/
theorem minimizer_eq_of_f_minimizer {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    minimizer hm hm0 =
      1 + 1 / (m : ℝ) - (1 + 1 / (m : ℝ)) / f m (minimizer hm hm0) := by
  set x := minimizer hm hm0
  have hmem := minimizer_mem_Icc hm hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hf_pos : 0 < f m x := by
    have := (f_minimizer_mem_Icc hm hm0).1
    linarith
  have hden_pos : 0 < 1 + (m : ℝ) * (1 - x) := by nlinarith [hmem.2]
  rw [f_minimizer_eq hm hm0]
  field_simp
  ring

/-- Limiting behavior $\lim_{m \to \infty} x_m = -1$ along positive even integers
$m = 2(n + 1)$. -/
theorem tendsto_minimizer :
    Filter.Tendsto
      (fun n : ℕ ↦ minimizer (even_two_mul (n + 1)) (by positivity))
      Filter.atTop (nhds (-1 : ℝ)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((2 * (n + 1) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ ((2 * (n + 1) : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 2 * (n + 1)))
          (Filter.tendsto_id (α := ℕ)))
    exact tendsto_const_nhds.div_atTop hsub
  have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / ((2 * (n + 1) : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hquot : Filter.Tendsto
      (fun n : ℕ ↦ (1 + (1 : ℝ) / ((2 * (n + 1) : ℕ) : ℝ)) /
        f (2 * (n + 1)) (minimizer (even_two_mul (n + 1)) (by positivity)))
      Filter.atTop (nhds (1 / (1 / 2 : ℝ))) :=
    hnum.div tendsto_f_minimizer (by norm_num)
  have hdiff : Filter.Tendsto
      (fun n : ℕ ↦ (1 + (1 : ℝ) / ((2 * (n + 1) : ℕ) : ℝ)) -
        (1 + (1 : ℝ) / ((2 * (n + 1) : ℕ) : ℝ)) /
          f (2 * (n + 1)) (minimizer (even_two_mul (n + 1)) (by positivity)))
      Filter.atTop (nhds (-1 : ℝ)) := by
    have hsub := hnum.sub hquot
    have hval : (1 : ℝ) - 1 / (1 / 2 : ℝ) = -1 := by norm_num
    rw [hval] at hsub
    exact hsub
  refine hdiff.congr fun n ↦ ?_
  exact (minimizer_eq_of_f_minimizer (even_two_mul (n + 1)) (by positivity)).symm

private lemma minimizer_subtype_eq (m : {m : ℕ // Even m ∧ 0 < m}) :
    minimizer m.2.1 m.2.2 =
      minimizer (even_two_mul (m.1 / 2 - 1 + 1)) (by positivity) := by
  have hm_eq : m.1 = 2 * (m.1 / 2 - 1 + 1) := by
    rcases m.2.1 with ⟨k, hk⟩
    have := m.2.2
    omega
  have hmin : IsMinOn (f (2 * (m.1 / 2 - 1 + 1))) Set.univ (minimizer m.2.1 m.2.2) := by
    simpa [← hm_eq] using minimizer_isMinOn m.2.1 m.2.2
  exact minimizer_unique (even_two_mul (m.1 / 2 - 1 + 1)) (by positivity) hmin

private lemma f_minimizer_subtype_eq (m : {m : ℕ // Even m ∧ 0 < m}) :
    f m.1 (minimizer m.2.1 m.2.2) =
      f (2 * (m.1 / 2 - 1 + 1))
        (minimizer (even_two_mul (m.1 / 2 - 1 + 1)) (by positivity)) := by
  have hm_eq : m.1 = 2 * (m.1 / 2 - 1 + 1) := by
    rcases m.2.1 with ⟨k, hk⟩
    have := m.2.2
    omega
  rw [minimizer_subtype_eq m]
  exact congrArg (fun k ↦ f k (minimizer (even_two_mul (m.1 / 2 - 1 + 1)) (by positivity))) hm_eq

private lemma tendsto_half_sub_one_even :
    Filter.Tendsto (fun m : {m : ℕ // Even m ∧ 0 < m} ↦ m.1 / 2 - 1)
      (Filter.comap Subtype.val Filter.atTop) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (2 * (N + 1))] with k hk m hmk
  subst hmk
  omega

/-- **Lemma 2(iv)** (`lem:fmin_explicit_form`, subtype-filter form):
$\lim_{m \to \infty,\, m \in 2\mathbb{N}} f_m(x_m) = 1/2$. -/
theorem tendsto_f_minimizer_even :
    Filter.Tendsto
      (fun m : {m : ℕ // Even m ∧ 0 < m} ↦ f m.1 (minimizer m.2.1 m.2.2))
      (Filter.comap Subtype.val Filter.atTop) (nhds (1 / 2 : ℝ)) :=
  (tendsto_f_minimizer.comp tendsto_half_sub_one_even).congr
    fun m ↦ (f_minimizer_subtype_eq m).symm

/-- Limiting behavior $\lim_{m \to \infty,\, m \in 2\mathbb{N}} x_m = -1$ on the subtype
of positive even integers. -/
theorem tendsto_minimizer_even :
    Filter.Tendsto
      (fun m : {m : ℕ // Even m ∧ 0 < m} ↦ minimizer m.2.1 m.2.2)
      (Filter.comap Subtype.val Filter.atTop) (nhds (-1 : ℝ)) :=
  (tendsto_minimizer.comp tendsto_half_sub_one_even).congr
    fun m ↦ (minimizer_subtype_eq m).symm

/-! ### Section 4 limiting envelope and standing-hypothesis witness -/

/-- **Section 4** (`sec:xm_exact_form`): for every $x \in \mathbb{R}$ with $|x| < 1$,
$\lim_{m \to \infty} f_m(x) = (1 - x)^{-1}$. -/
theorem tendsto_f_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    Filter.Tendsto (fun m : ℕ ↦ f m x) Filter.atTop (nhds ((1 - x)⁻¹)) := by
  have hx1 : x ≠ 1 := by linarith [abs_lt.mp hx]
  have hpow : Filter.Tendsto (fun m : ℕ ↦ x ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_iff.mpr hx).comp (Filter.tendsto_add_atTop_nat 1)
  have hnum : Filter.Tendsto (fun m : ℕ ↦ (1 - x ^ (m + 1)) / (1 - x))
      Filter.atTop (nhds ((1 - 0) / (1 - x))) :=
    (tendsto_const_nhds.sub hpow).div_const (1 - x)
  have hlim : (1 - (0 : ℝ)) / (1 - x) = (1 - x)⁻¹ := by
    rw [sub_zero, one_div]
  rw [hlim] at hnum
  refine hnum.congr fun m ↦ ?_
  exact (f_eq_one_sub_pow_div hx1 m).symm

/-- **Section 4** (`sec:xm_exact_form`): the limit function $x \mapsto (1 - x)^{-1}$ is
strictly increasing on $(-1, -1/2]$. -/
theorem strictMonoOn_inv_one_sub :
    StrictMonoOn (fun x : ℝ ↦ (1 - x)⁻¹) (Set.Ioc (-1) (-1 / 2)) := by
  intro x hx y hy hxy
  have hxpos : 0 < 1 - x := by linarith [hx.2]
  have hypos : 0 < 1 - y := by linarith [hy.2]
  exact (inv_lt_inv₀ hxpos hypos).mpr (by linarith)

/-- Standing-hypothesis witness at $m = 2$: $x_2 \in (-1, -1/2]$ minimizes $f_2$ on $\mathbb{R}$
with $f_2(x_2) = 3/4$. -/
theorem exists_minimizer_witness :
    ∃ (m : ℕ) (hm : Even m) (hm0 : 0 < m),
      IsMinOn (f m) Set.univ (minimizer hm hm0) ∧
        minimizer hm hm0 ∈ Set.Ioc (-1 : ℝ) (-1 / 2) ∧ f m (minimizer hm hm0) = 3 / 4 :=
  ⟨2, even_two, zero_lt_two, minimizer_isMinOn even_two zero_lt_two,
    minimizer_mem_Ioc even_two zero_lt_two, f_minimizer_two⟩

end Papers.arxiv_2105_00135
