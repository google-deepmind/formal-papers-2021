module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.CoefficientsBase

import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Alternating Asymptotic Moment Coefficients $B_k(\lambda)$

This module re-exports `CoefficientsBase` and develops in Lean with standard axioms the theory of
the alternating-series asymptotic moment coefficients
$B_k(\lambda) = \int_0^\infty \tau^{2k} \frac{\sin \lambda\tau}{\sinh \pi\tau}\,\mathrm{d}\tau$.

## Main declarations

* `Papers.arxiv_2111_09623.asympCoeffMinus`, `Papers.arxiv_2111_09623.asympCoeffMinus_def`,
  `Papers.arxiv_2111_09623.integrableOn_pow_mul_sin_div_sinh_Ioi`,
  `Papers.arxiv_2111_09623.integrableOn_asympCoeffMinus`.
* `Papers.arxiv_2111_09623.hasSum_alt_exp_zero`,
  `Papers.arxiv_2111_09623.hasSum_alt_pow_even_mul_exp`,
  `Papers.arxiv_2111_09623.hasSum_alt_pow_even_mul_exp_eq_asympCoeffMinus`.
* `Papers.arxiv_2111_09623.asympCoeffMinus_eq_hurwitzZetaComplex`,
  `Papers.arxiv_2111_09623.asympCoeffMinus_eq_polygamma`,
  `Papers.arxiv_2111_09623.asympCoeffMinus_eq_iteratedDeriv_tanh`.
* Explicit closed forms `Papers.arxiv_2111_09623.asympCoeffMinus_zero` through
  `Papers.arxiv_2111_09623.asympCoeffMinus_four`.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 2.1 (lines 226–240):
  definition, Hurwitz-zeta, polygamma, and $\tanh$-derivative representations of $B_k(\lambda)$
  and closed forms for $k = 0, 1, 2, 3, 4$.

## Formalization Notes

None (see `CoefficientsBase` for the Maclaurin convergence and $A_3$ sign errata).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Nat Topology

namespace Papers.arxiv_2111_09623

/-! ### Alternating Asymptotic Moment Coefficients $B_k(\lambda)$ -/

/-- Asymptotic moment coefficient $B_k(\lambda)$ for the alternating Mathieu-exponential series
$S_\mu^-(a;\lambda)$, defined on canonical real integrals as
$B_k(\lambda) = \int_0^\infty \tau^{2k} \frac{\sin(\lambda\tau)}{\sinh(\pi\tau)}\,\mathrm{d}\tau$.
-/
def asympCoeffMinus (lam : ℝ) (k : ℕ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), τ ^ (2 * k) * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ))

/-- Definitional unfolding of `asympCoeffMinus`. -/
theorem asympCoeffMinus_def (lam : ℝ) (k : ℕ) :
    asympCoeffMinus lam k =
      ∫ τ in Ioi (0 : ℝ), τ ^ (2 * k) * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) := by
  rfl

/-- Absolute integrability of $\tau^m \frac{\sin(\lambda\tau)}{\sinh(\pi\tau)}$ on $(0, \infty)$
for every $m \in \mathbb{N}$ and $\lambda \in \mathbb{R}$. -/
theorem integrableOn_pow_mul_sin_div_sinh_Ioi (lam : ℝ) (m : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ m * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)))
      (Ioi 0) := by
  have h01 : IntegrableOn (fun τ : ℝ ↦ τ ^ m * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)))
      (Ioc 0 1) := by
    refine Integrable.mono'
      (integrableOn_const (C := |lam| / Real.pi) (hs := measure_Ioc_lt_top.ne))
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ ⟨hτ0, hτ1⟩
    have hpτ : 0 < Real.pi * τ := mul_pos Real.pi_pos hτ0
    have hsh_pos : 0 < Real.sinh (Real.pi * τ) := Real.sinh_pos_iff.mpr hpτ
    have hsh_ge : Real.pi * τ ≤ Real.sinh (Real.pi * τ) := Real.self_le_sinh_iff.mpr hpτ.le
    have hsin_le : |Real.sin (lam * τ)| ≤ |lam| * τ := by
      calc
        |Real.sin (lam * τ)| ≤ |lam * τ| := Real.abs_sin_le_abs
        _ = |lam| * τ := by rw [abs_mul, abs_of_pos hτ0]
    have hpow_le : τ ^ m ≤ 1 := pow_le_one₀ hτ0.le hτ1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hτ0 m), abs_of_pos hsh_pos]
    calc
      τ ^ m * (|Real.sin (lam * τ)| / Real.sinh (Real.pi * τ))
        ≤ 1 * ((|lam| * τ) / (Real.pi * τ)) := by
            refine mul_le_mul hpow_le ?_ (by positivity) zero_le_one
            exact div_le_div₀ (by positivity) hsin_le hpτ hsh_ge
      _ = |lam| / Real.pi := by rw [one_mul]; field_simp [hτ0.ne']
  have h1inf : IntegrableOn (fun τ : ℝ ↦ τ ^ m * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)))
      (Ioi 1) := by
    let C : ℝ := 2 / (1 - Real.exp (-2 * Real.pi))
    have h1_exp : 0 < 1 - Real.exp (-2 * Real.pi) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
    have hg_int : IntegrableOn (fun τ : ℝ ↦ C * (τ ^ m * Real.exp (-(Real.pi * τ)))) (Ioi 1) := by
      have hg0 : IntegrableOn (fun τ : ℝ ↦ τ ^ ((m + 1 : ℝ) - 1) * Real.exp (-(Real.pi * τ)))
          (Ioi 0) := by
        have hg := Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < m + 1)
        have hcomp : IntegrableOn
            (fun τ : ℝ ↦ Real.exp (-(Real.pi * τ)) * (Real.pi * τ) ^ ((m + 1 : ℝ) - 1))
            (Ioi 0) :=
          (integrableOn_Ioi_comp_mul_left_iff
            (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((m + 1 : ℝ) - 1)) (c := 0) Real.pi_pos).mpr
            (by simpa using hg)
        refine IntegrableOn.congr_fun (hcomp.const_mul (Real.pi ^ (-((m + 1 : ℝ) - 1))))
          (fun τ hτ ↦ ?_) measurableSet_Ioi
        rw [Real.mul_rpow Real.pi_pos.le (mem_Ioi.mp hτ).le]
        have hp : Real.pi ^ (-((m + 1 : ℝ) - 1)) * Real.pi ^ ((m + 1 : ℝ) - 1) = 1 := by
          rw [← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero]
        linear_combination τ ^ ((m + 1 : ℝ) - 1) * Real.exp (-(Real.pi * τ)) * hp
      have hg0' : IntegrableOn (fun τ : ℝ ↦ C * (τ ^ m * Real.exp (-(Real.pi * τ)))) (Ioi 0) :=
        IntegrableOn.congr_fun (hg0.const_mul C) (fun τ _ ↦ by
          rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, Real.rpow_natCast]) measurableSet_Ioi
      exact hg0'.mono_set (Ioi_subset_Ioi zero_le_one)
    refine hg_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 1 < τ)
    have hτ0 : 0 < τ := zero_lt_one.trans hτ
    have hpτ : 0 < Real.pi * τ := mul_pos Real.pi_pos hτ0
    have hsh_pos : 0 < Real.sinh (Real.pi * τ) := Real.sinh_pos_iff.mpr hpτ
    have hsh_ge : Real.exp (Real.pi * τ) * (1 - Real.exp (-2 * Real.pi)) / 2 ≤
        Real.sinh (Real.pi * τ) := by
      rw [Real.sinh_eq]
      have hexp2 : Real.exp (-2 * Real.pi * τ) ≤ Real.exp (-2 * Real.pi) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hid : Real.exp (Real.pi * τ) * Real.exp (-2 * Real.pi * τ) =
          Real.exp (-(Real.pi * τ)) := by rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos (Real.pi * τ)).le
      rw [hid] at hmul; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hτ0 m), abs_of_pos hsh_pos]
    calc
      τ ^ m * (|Real.sin (lam * τ)| / Real.sinh (Real.pi * τ))
        ≤ τ ^ m * (1 / (Real.exp (Real.pi * τ) * (1 - Real.exp (-2 * Real.pi)) / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hτ0.le m)
            exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _)
              (div_pos (mul_pos (Real.exp_pos _) h1_exp) two_pos) hsh_ge
      _ = C * (τ ^ m * Real.exp (-(Real.pi * τ))) := by
            dsimp [C]; rw [Real.exp_neg]
            field_simp [(Real.exp_pos (Real.pi * τ)).ne', h1_exp.ne']
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h01.union h1inf

/-- Integrability of the integrand defining `asympCoeffMinus`. -/
theorem integrableOn_asympCoeffMinus (lam : ℝ) (k : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (2 * k) * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)))
      (Ioi 0) :=
  integrableOn_pow_mul_sin_div_sinh_Ioi lam (2 * k)

/-- Alternating geometric moment sum of order $0$: for every $\lambda > 0$,
$\sum_{n=0}^\infty (-1)^n e^{-\lambda n} - \frac{1}{2} =
\frac{1}{2}\tanh\bigl(\frac{\lambda}{2}\bigr)$.
-/
theorem hasSum_alt_exp_zero {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.exp (-lam * (n : ℝ)))
      (1 / 2 + 1 / 2 * Real.tanh (lam / 2)) := by
  have hnorm : ‖-Real.exp (-lam)‖ < 1 := by
    rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  have hg := hasSum_geometric_of_norm_lt_one hnorm
  have hval : (1 - -Real.exp (-lam))⁻¹ = 1 / 2 + 1 / 2 * Real.tanh (lam / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hprod : Real.exp (lam / 2) * Real.exp (-(lam / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_half : Real.exp (-lam) = Real.exp (-(lam / 2)) * Real.exp (-(lam / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1_pos : 0 < 1 + Real.exp (-lam) := by positivity
    have hcosh_pos : 0 < Real.exp (lam / 2) + Real.exp (-(lam / 2)) := by positivity
    rw [sub_neg_eq_add, inv_eq_one_div]
    field_simp [h1_pos.ne', hcosh_pos.ne']
    rw [hexp_half]
    calc
      2 * (Real.exp (lam / 2) + Real.exp (-(lam / 2)))
        = 2 * Real.exp (lam / 2) + 2 * Real.exp (-(lam / 2)) := by ring
      _ = 2 * Real.exp (lam / 2) +
            2 * (Real.exp (lam / 2) * Real.exp (-(lam / 2))) * Real.exp (-(lam / 2)) := by
          rw [hprod, mul_one]
      _ = (1 + Real.exp (-(lam / 2)) * Real.exp (-(lam / 2))) *
            (Real.exp (lam / 2) + Real.exp (-(lam / 2)) +
              (Real.exp (lam / 2) - Real.exp (-(lam / 2)))) := by ring
  rw [← hval]
  refine hg.congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul (Real.exp (-lam)), mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

private lemma differentiableAt_iteratedDeriv_tanh (m : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (iteratedDeriv m Real.tanh) x :=
  (Real.contDiff_tanh.of_le le_top).differentiable_iteratedDeriv' m x

private lemma hasSum_alt_signed_pow_mul_exp :
    ∀ m : ℕ, 1 ≤ m → ∀ {lam : ℝ}, 0 < lam →
      HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (-(n : ℝ)) ^ m * Real.exp (-lam * (n : ℝ)))
        ((1 / 2 : ℝ) ^ (m + 1) * iteratedDeriv m Real.tanh (lam / 2)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ j ih =>
    intro lam hlam
    let a := lam / 2
    have ha : 0 < a := half_pos hlam
    rcases eq_or_ne j 0 with rfl | hj
    · let g : ℕ → ℝ → ℝ := fun n y ↦ (-1 : ℝ) ^ n * Real.exp (-y * (n : ℝ))
      let g' : ℕ → ℝ → ℝ := fun n y ↦ (-1 : ℝ) ^ n * (-(n : ℝ)) * Real.exp (-y * (n : ℝ))
      let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 1 * Real.exp (-a * (n : ℝ))
      have hu : Summable u := Real.summable_pow_mul_exp_neg_nat_mul 1 ha
      have hg_deriv : ∀ n y, y ∈ Ioi a → HasDerivAt (g n) (g' n y) y := by
        intro n y _
        exact ((((hasDerivAt_id' y).neg.mul_const (n : ℝ)).exp).const_mul
          ((-1 : ℝ) ^ n)).congr_deriv
          (by dsimp [g']; ring)
      have hg_bound : ∀ n y, y ∈ Ioi a → ‖g' n y‖ ≤ u n := by
        intro n y hy
        change |g' n y| ≤ u n
        dsimp [g', u]
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_neg, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (Real.exp_pos _), pow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hy, Nat.cast_nonneg (α := ℝ) n]))
          (Nat.cast_nonneg n)
      have hlam_mem : lam ∈ Ioi a := by change lam / 2 < lam; linarith
      have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
        hg_deriv hg_bound hlam_mem (hasSum_alt_exp_zero hlam).summable hlam_mem
      have hd_rhs : HasDerivAt (fun y : ℝ ↦ 1 / 2 + 1 / 2 * Real.tanh (y / 2))
          ((1 / 2 : ℝ) ^ 2 * iteratedDeriv 1 Real.tanh (lam / 2)) lam := by
        have hlin : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) lam := by
          simpa using (hasDerivAt_id' lam).div_const 2
        have ht : HasDerivAt Real.tanh (deriv Real.tanh (lam / 2)) (lam / 2) :=
          (Real.hasDerivAt_tanh (lam / 2)).congr_deriv (Real.deriv_tanh (lam / 2)).symm
        refine (((ht.comp lam hlin).const_mul (1 / 2)).const_add (1 / 2)).congr_deriv ?_
        rw [iteratedDeriv_one]; ring
      have heq_on : (fun y : ℝ ↦ ∑' n, g n y) =ᶠ[𝓝 lam]
          (fun y : ℝ ↦ 1 / 2 + 1 / 2 * Real.tanh (y / 2)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hlam] with y hy
        exact (hasSum_alt_exp_zero hy).tsum_eq
      have hval := (hd_tsum.congr_of_eventuallyEq heq_on.symm).unique hd_rhs
      have hsum_g' : Summable fun n ↦ g' n lam :=
        .of_norm_bounded hu fun n ↦ hg_bound n lam hlam_mem
      rw [← hval]
      exact hsum_g'.hasSum.congr_fun fun n ↦ by dsimp [g']; rw [pow_one]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      have ih_j := fun {y : ℝ} (hy : 0 < y) ↦ ih hj1 hy
      let g : ℕ → ℝ → ℝ := fun n y ↦ (-1 : ℝ) ^ n * (-(n : ℝ)) ^ j * Real.exp (-y * (n : ℝ))
      let g' : ℕ → ℝ → ℝ := fun n y ↦
        (-1 : ℝ) ^ n * (-(n : ℝ)) ^ (j + 1) * Real.exp (-y * (n : ℝ))
      let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (j + 1) * Real.exp (-a * (n : ℝ))
      have hu : Summable u := Real.summable_pow_mul_exp_neg_nat_mul (j + 1) ha
      have hg_deriv : ∀ n y, y ∈ Ioi a → HasDerivAt (g n) (g' n y) y := by
        intro n y _
        exact ((((hasDerivAt_id' y).neg.mul_const (n : ℝ)).exp).const_mul
          ((-1 : ℝ) ^ n * (-(n : ℝ)) ^ j)).congr_deriv (by dsimp [g']; rw [pow_succ]; ring)
      have hg_bound : ∀ n y, y ∈ Ioi a → ‖g' n y‖ ≤ u n := by
        intro n y hy
        change |g' n y| ≤ u n
        dsimp [g', u]
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hy, Nat.cast_nonneg (α := ℝ) n]))
          (pow_nonneg (Nat.cast_nonneg n) _)
      have hlam_mem : lam ∈ Ioi a := by change lam / 2 < lam; linarith
      have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
        hg_deriv hg_bound hlam_mem (ih_j hlam).summable hlam_mem
      have hd_rhs : HasDerivAt
          (fun y : ℝ ↦ (1 / 2 : ℝ) ^ (j + 1) * iteratedDeriv j Real.tanh (y / 2))
          ((1 / 2 : ℝ) ^ (j + 2) * iteratedDeriv (j + 1) Real.tanh (lam / 2)) lam := by
        have hlin : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) lam := by
          simpa using (hasDerivAt_id' lam).div_const 2
        have ht : DifferentiableAt ℝ (iteratedDeriv j Real.tanh) (lam / 2) :=
          differentiableAt_iteratedDeriv_tanh j (lam / 2)
        refine ((ht.hasDerivAt.comp lam hlin).const_mul ((1 / 2 : ℝ) ^ (j + 1))).congr_deriv ?_
        rw [iteratedDeriv_succ, pow_succ ((1 / 2 : ℝ)) (j + 1)]; ring
      have heq_on : (fun y : ℝ ↦ ∑' n, g n y) =ᶠ[𝓝 lam]
          (fun y : ℝ ↦ (1 / 2 : ℝ) ^ (j + 1) * iteratedDeriv j Real.tanh (y / 2)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hlam] with y hy
        exact (ih_j hy).tsum_eq
      have hval := (hd_tsum.congr_of_eventuallyEq heq_on.symm).unique hd_rhs
      have hsum_g' : Summable fun n ↦ g' n lam :=
        .of_norm_bounded hu fun n ↦ hg_bound n lam hlam_mem
      rw [← hval]
      exact hsum_g'.hasSum

/-- Alternating exponential-moment sum of order $2k$: for $k \ge 1$ and $\lambda > 0$,
$\sum_{n=0}^\infty (-1)^n n^{2k} e^{-\lambda n} = (-1)^k B_k(\lambda)$ in terms of the iterated
derivative of $\tanh$. -/
theorem hasSum_alt_pow_even_mul_exp {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (n : ℝ) ^ (2 * k) * Real.exp (-lam * (n : ℝ)))
      ((1 / 2 : ℝ) ^ (2 * k + 1) * iteratedDeriv (2 * k) Real.tanh (lam / 2)) := by
  refine (hasSum_alt_signed_pow_mul_exp (2 * k) (by omega) hlam).congr_fun fun n ↦ ?_
  have hev : (-(n : ℝ)) ^ (2 * k) = (n : ℝ) ^ (2 * k) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hev]

private lemma complex_cot_pi_half_sub_I_div_two_pi (y : ℝ) :
    Complex.cot ((Real.pi : ℂ) * ((1 / 2 : ℂ) - Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ)))) =
      Complex.I * ((Real.tanh (y / 2) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (Real.pi : ℂ) * ((1 / 2 : ℂ) - Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ))) =
      (Real.pi : ℂ) / 2 - (((y / 2 : ℝ) : ℂ)) * Complex.I := by
    push_cast; field_simp [hpi]
  rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_sub, Complex.sin_sub]
  have hcos_pi2 : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by
    rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin_pi2 : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
    rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [hcos_pi2, hsin_pi2, zero_mul, one_mul, zero_add]
  have hcos_arg : Complex.cos ((((y / 2 : ℝ) : ℂ)) * Complex.I) =
      ((Real.cosh (y / 2) : ℝ) : ℂ) := by
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hsin_arg : Complex.sin ((((y / 2 : ℝ) : ℂ)) * Complex.I) =
      ((Real.sinh (y / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  rw [hcos_arg, hsin_arg, Real.tanh_eq_sinh_div_cosh]
  simp only [Complex.ofReal_div, one_mul]
  ring

private lemma contDiff_complex_tanh_strip (m : ℕ) {z : ℂ} (hch : Complex.cosh z ≠ 0) :
    ContDiffAt ℂ m Complex.tanh z :=
  (Complex.contDiff_sinh.contDiffAt.div Complex.contDiff_cosh.contDiffAt hch).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (Complex.tanh_eq_sinh_div_cosh w).symm)

private lemma complex_cosh_ne_zero_of_im_mem_Ioo {z : ℂ}
    (hz : z.im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Complex.cosh z ≠ 0 := by
  intro h0
  have hre : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
    rw [Complex.cosh, Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.exp_re,
      Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.cosh_eq]; ring
  rw [h0, Complex.zero_re] at hre
  linarith [mul_pos (Real.cosh_pos z.re) (Real.cos_pos_of_mem_Ioo hz)]

private lemma iteratedDeriv_real_tanh_eq_complex :
    ∀ m : ℕ, ∀ x : ℝ,
      ((iteratedDeriv m Real.tanh x : ℝ) : ℂ) = iteratedDeriv m Complex.tanh (x : ℂ) := by
  intro m
  induction m with
  | zero => intro x; simp [Complex.ofReal_tanh]
  | succ m ih =>
    intro x
    have hdiff_c : DifferentiableAt ℂ (iteratedDeriv m Complex.tanh) (x : ℂ) := by
      let strip : Set ℂ := {z : ℂ | z.im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
      have hop : IsOpen strip := isOpen_Ioo.preimage Complex.continuous_im
      have hc : ContDiffOn ℂ (m + 1 : ℕ) Complex.tanh strip := fun z hz ↦
        (contDiff_complex_tanh_strip (m + 1)
          (complex_cosh_ne_zero_of_im_mem_Ioo hz)).contDiffWithinAt
      have hx_mem : (x : ℂ) ∈ strip := by simp [strip, Real.pi_pos]
      have hd_on := hc.differentiableOn_iteratedDerivWithin (m := m) (by
        exact_mod_cast Nat.lt_succ_self m) hop.uniqueDiffOn
      have hd_at := hd_on.differentiableAt (hop.mem_nhds hx_mem)
      refine hd_at.congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hx_mem] with w hw
      exact (iteratedDerivWithin_of_isOpen hop hw).symm
    have hc_real := hdiff_c.hasDerivAt.comp_ofReal
    have hr_real := (differentiableAt_iteratedDeriv_tanh m x).hasDerivAt.ofReal_comp
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact (hr_real.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (ih y).symm)).unique hc_real

private lemma polygamma_diff_half_imag (k : ℕ) (lam : ℝ) :
    Complex.polygamma (2 * k) ((1 / 2 : ℂ) - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) -
        Complex.polygamma (2 * k) ((1 / 2 : ℂ) + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) =
      -((-1 : ℂ) ^ k * Complex.I * (Real.pi : ℂ) ^ (2 * k + 1) *
        ((iteratedDeriv (2 * k) Real.tanh (lam / 2) : ℝ) : ℂ)) := by
  let z₀ : ℂ := (1 / 2 : ℂ) + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))
  have hz₀_re : z₀.re = 1 / 2 := by
    dsimp [z₀]
    have him : (Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))).re = 0 := by
      rw [show Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
        (((lam / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    change (1 / 2 : ℂ).re + (Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))).re = 1 / 2
    rw [him]; norm_num
  have hz₀_int : ∀ n : ℤ, z₀ ≠ (n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    rw [hz₀_re, Complex.intCast_re] at hre
    have h2 : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : 2 * (n : ℝ) = 1)
    omega
  have h1z₀ : 1 - z₀ = (1 / 2 : ℂ) - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) := by
    dsimp [z₀]; ring
  rw [← h1z₀, polygamma_even_one_sub_sub k hz₀_int]
  let U : Set ℂ := {w : ℂ | w.re ∈ Ioo (1 / 4 : ℝ) (3 / 4 : ℝ)}
  have hU_open : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hz₀_U : z₀ ∈ U := by simp [U, hz₀_re]; norm_num
  have heq_cot_tanh :
      (fun w : ℂ ↦ Complex.cot ((Real.pi : ℂ) * w)) =ᶠ[𝓝 z₀]
        (fun w : ℂ ↦ -Complex.I * Complex.tanh (-Complex.I * (Real.pi : ℂ) * (w - 1 / 2))) := by
    filter_upwards [hU_open.mem_nhds hz₀_U] with w _
    have harg : (Real.pi : ℂ) * w =
        (Real.pi : ℂ) / 2 + ((-Complex.I * (Real.pi : ℂ) * (w - 1 / 2)) * Complex.I) := by
      calc
        (Real.pi : ℂ) * w
          = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * (w - 1 / 2) * (Complex.I * Complex.I) := by
              rw [Complex.I_mul_I]; ring
        _ = (Real.pi : ℂ) / 2 + ((-Complex.I * (Real.pi : ℂ) * (w - 1 / 2)) * Complex.I) := by ring
    rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_add, Complex.sin_add]
    have hcos_pi2 : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by
      rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hsin_pi2 : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
      rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    rw [hcos_pi2, hsin_pi2, zero_mul, one_mul, zero_mul, add_zero, zero_sub,
      Complex.sin_mul_I, Complex.cos_mul_I, Complex.tanh_eq_sinh_div_cosh]
    ring
  rw [heq_cot_tanh.iteratedDeriv_eq (2 * k), iteratedDeriv_const_mul_field]
  have hchain : ∀ m : ℕ, ∀ w ∈ U,
      iteratedDeriv m (fun v : ℂ ↦ Complex.tanh (-Complex.I * (Real.pi : ℂ) * (v - 1 / 2))) w =
        (-Complex.I * (Real.pi : ℂ)) ^ m *
          iteratedDeriv m Complex.tanh (-Complex.I * (Real.pi : ℂ) * (w - 1 / 2)) := by
    intro m
    induction m with
    | zero => intro w _; simp
    | succ m ih =>
      intro w hw
      let strip : Set ℂ := {u : ℂ | u.im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
      have hop_strip : IsOpen strip := isOpen_Ioo.preimage Complex.continuous_im
      have hu_mem : ∀ v ∈ U, (-Complex.I * (Real.pi : ℂ) * (v - 1 / 2)) ∈ strip := by
        intro v hv
        simp only [U, Set.mem_ofPred_eq, mem_Ioo] at hv
        have him : (-Complex.I * (Real.pi : ℂ) * (v - 1 / 2)).im =
            -Real.pi * (v.re - 1 / 2) := by
          simp [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im]
        exact ⟨by rw [him]; nlinarith [Real.pi_pos], by rw [him]; nlinarith [Real.pi_pos]⟩
      have hdiff_m : DifferentiableAt ℂ (iteratedDeriv m Complex.tanh)
          (-Complex.I * (Real.pi : ℂ) * (w - 1 / 2)) := by
        have hc : ContDiffOn ℂ (m + 1 : ℕ) Complex.tanh strip := fun u hu ↦
          (contDiff_complex_tanh_strip (m + 1)
            (complex_cosh_ne_zero_of_im_mem_Ioo hu)).contDiffWithinAt
        have hd_on := hc.differentiableOn_iteratedDerivWithin (m := m) (by
          exact_mod_cast Nat.lt_succ_self m) hop_strip.uniqueDiffOn
        have hd_at := hd_on.differentiableAt (hop_strip.mem_nhds (hu_mem w hw))
        refine hd_at.congr_of_eventuallyEq ?_
        filter_upwards [hop_strip.mem_nhds (hu_mem w hw)] with u hu
        exact (iteratedDerivWithin_of_isOpen hop_strip hu).symm
      have haff : HasDerivAt (fun v : ℂ ↦ -Complex.I * (Real.pi : ℂ) * (v - 1 / 2))
          (-Complex.I * (Real.pi : ℂ)) w := by
        simpa using ((hasDerivAt_id' w).sub_const (1 / 2 : ℂ)).const_mul
          (-Complex.I * (Real.pi : ℂ))
      have hd_comp := ((hdiff_m.hasDerivAt.comp w haff).const_mul
        ((-Complex.I * (Real.pi : ℂ)) ^ m))
      have hev : (iteratedDeriv m fun v : ℂ ↦
          Complex.tanh (-Complex.I * (Real.pi : ℂ) * (v - 1 / 2))) =ᶠ[𝓝 w]
          (fun v : ℂ ↦ (-Complex.I * (Real.pi : ℂ)) ^ m *
            iteratedDeriv m Complex.tanh (-Complex.I * (Real.pi : ℂ) * (v - 1 / 2))) := by
        filter_upwards [hU_open.mem_nhds hw] with v hv
        exact ih v hv
      have hcomp_eq : (fun v : ℂ ↦ (-Complex.I * (Real.pi : ℂ)) ^ m *
          iteratedDeriv m Complex.tanh (-Complex.I * (Real.pi : ℂ) * (v - 1 / 2))) =
          (fun y : ℂ ↦ (-Complex.I * (Real.pi : ℂ)) ^ m *
            (iteratedDeriv m Complex.tanh ∘
              fun v : ℂ ↦ -Complex.I * (Real.pi : ℂ) * (v - 1 / 2)) y) := rfl
      rw [iteratedDeriv_succ, hev.deriv_eq, hcomp_eq, hd_comp.deriv, iteratedDeriv_succ, pow_succ]
      ring
  rw [hchain (2 * k) z₀ hz₀_U]
  have harg_z₀ : -Complex.I * (Real.pi : ℂ) * (z₀ - 1 / 2) = ((lam / 2 : ℝ) : ℂ) := by
    dsimp [z₀]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
    rw [show -(Complex.I * (Real.pi + Complex.I * lam - Real.pi)) =
      -(Complex.I * Complex.I) * lam by ring, Complex.I_mul_I]; ring
  rw [harg_z₀, ← iteratedDeriv_real_tanh_eq_complex, mul_pow, pow_mul (-Complex.I),
    show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
  ring

/-- Evaluation of $B_0(\lambda)$: for every $\lambda \in \mathbb{R}$,
$B_0(\lambda) = \frac{1}{2} \tanh\bigl(\frac{\lambda}{2}\bigr)$. -/
theorem asympCoeffMinus_zero (lam : ℝ) :
    asympCoeffMinus lam 0 = 1 / 2 * Real.tanh (lam / 2) := by
  by_cases hlam0 : lam = 0
  · subst hlam0; simp [asympCoeffMinus_def]
  have hodd : asympCoeffMinus (-lam) 0 = -asympCoeffMinus lam 0 := by
    simp only [asympCoeffMinus_def, mul_zero, pow_zero, one_mul, neg_mul, Real.sin_neg, neg_div]
    exact integral_neg (fun τ : ℝ ↦ Real.sin (lam * τ) / Real.sinh (Real.pi * τ))
  suffices hpos : ∀ {y : ℝ}, 0 < y → asympCoeffMinus y 0 = 1 / 2 * Real.tanh (y / 2) by
    rcases lt_trichotomy lam 0 with hlt | rfl | hgt
    · have hp := hpos (neg_pos.mpr hlt)
      have hth : Real.tanh ((-lam) / 2) = -Real.tanh (lam / 2) := by rw [neg_div, Real.tanh_neg]
      linarith
    · exact absurd rfl hlam0
    · exact hpos hgt
  intro y hy
  let μ := volume.restrict (Ioi (0 : ℝ))
  let G : ℕ → ℝ → ℝ := fun n τ ↦
    2 * Real.sin (y * τ) * Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ))
  have hG_int (n : ℕ) : Integrable (G n) μ := by
    have hr : 0 < ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by positivity
    have h1 : IntegrableOn (fun τ : ℝ ↦ 2 * Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ)))
        (Ioi 0) := by
      have hg := Real.GammaIntegral_convergent zero_lt_one
      have hcomp : IntegrableOn
          (fun τ : ℝ ↦ Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ)) *
            (((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ) ^ ((1 : ℝ) - 1)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff
          (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((1 : ℝ) - 1)) (c := 0) hr).mpr (by simpa using hg)
      have hcomp' : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ)))
          (Ioi 0) := by simpa using hcomp
      exact hcomp'.const_mul 2
    refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    change |G n τ| ≤ 2 * Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ))
    dsimp [G]
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_sin_le_one (y * τ), Real.exp_pos (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ))]
  have hG_norm_int (n : ℕ) :
      ∫ τ, ‖G n τ‖ ∂μ ≤ 2 * y / (((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
    have hr : 0 < ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by positivity
    have hmaj_int : IntegrableOn
        (fun τ : ℝ ↦ (2 * y) * (τ ^ ((2 : ℝ) - 1) *
          Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ)))) (Ioi 0) := by
      have hg := Real.GammaIntegral_convergent two_pos
      have hcomp : IntegrableOn
          (fun τ : ℝ ↦ Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ)) *
            (((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ) ^ ((2 : ℝ) - 1)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff
          (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((2 : ℝ) - 1)) (c := 0) hr).mpr (by simpa using hg)
      refine IntegrableOn.congr_fun (hcomp.const_mul (2 * y / (((2 * n + 1 : ℕ) : ℝ) * Real.pi)))
        (fun τ _ ↦ ?_) measurableSet_Ioi
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
      field_simp [hr.ne']
    have hle : ∀ᵐ τ ∂μ, ‖G n τ‖ ≤ (2 * y) * (τ ^ ((2 : ℝ) - 1) *
        Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      change |G n τ| ≤ _
      dsimp [G]
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two,
        abs_of_pos (Real.exp_pos _), show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have hsin : |Real.sin (y * τ)| ≤ y * τ := by
        calc
          |Real.sin (y * τ)| ≤ |y * τ| := Real.abs_sin_le_abs
          _ = y * τ := abs_of_pos (mul_pos hy hτ)
      nlinarith [Real.exp_pos (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ))]
    calc
      ∫ τ, ‖G n τ‖ ∂μ
        ≤ ∫ τ, (2 * y) * (τ ^ ((2 : ℝ) - 1) *
            Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi * τ))) ∂μ :=
          integral_mono_ae (hG_int n).norm hmaj_int hle
      _ = (2 * y) * ∫ τ in Ioi (0 : ℝ), τ ^ ((2 : ℝ) - 1) *
            Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi) * τ) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring_nf
      _ = 2 * y / (((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
          have hint_eq :
              ∫ τ in Ioi (0 : ℝ), τ ^ ((2 : ℝ) - 1) *
                  Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi) * τ) =
                ∫ τ in Ioi (0 : ℝ), τ ^ ((2 : ℝ) - 1) *
                  Real.exp (-((((2 * n + 1 : ℕ) : ℝ) * Real.pi) * τ)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_; ring_nf
          rw [hint_eq, Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hr,
            show Real.Gamma 2 = 1 by
              rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp,
            one_div, Real.inv_rpow hr.le, Real.rpow_two]; ring
  have hsum_norm : Summable fun n : ℕ ↦ ∫ τ, ‖G n τ‖ ∂μ := by
    have hmaj : Summable fun n : ℕ ↦ (2 * y / Real.pi ^ 2) * (1 / ((n : ℝ) ^ (2 : ℝ))) :=
      (Real.summable_one_div_nat_rpow.mpr one_lt_two).mul_left _
    rw [← summable_nat_add_iff 1] at hmaj ⊢
    refine hmaj.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    refine (hG_norm_int (n + 1)).trans ?_
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hsq_le : (((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 ≤
        (((2 * (n + 1) + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hn_le 2) (sq_nonneg _)
    rw [Real.rpow_two]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le).trans_eq (by ring)
  have hdom := hasSum_integral_of_summable_integral_norm hG_int hsum_norm
  have hpoint : ∀ᵐ τ ∂μ, ∑' n : ℕ, G n τ = Real.sin (y * τ) / Real.sinh (Real.pi * τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hpτ : 0 < Real.pi * τ := mul_pos Real.pi_pos hτ
    have hnorm : ‖Real.exp (-2 * Real.pi * τ)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
      (2 * Real.sin (y * τ) * Real.exp (-(Real.pi * τ)))
    have hG_sum : HasSum (fun n : ℕ ↦ G n τ)
        (2 * Real.sin (y * τ) * Real.exp (-(Real.pi * τ)) *
          (1 - Real.exp (-2 * Real.pi * τ))⁻¹) := by
      refine hg.congr_fun fun n ↦ ?_
      dsimp [G]
      rw [mul_assoc (2 * Real.sin (y * τ)), ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    rw [hG_sum.tsum_eq, Real.sinh_eq]
    have h1_ne : 1 - Real.exp (-2 * Real.pi * τ) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith : (-2 : ℝ) * Real.pi * τ < 0)).ne'
    have hsh_ne : Real.exp (Real.pi * τ) - Real.exp (-(Real.pi * τ)) ≠ 0 := by
      have := Real.sinh_pos_iff.mpr hpτ; rw [Real.sinh_eq] at this; linarith
    have hexp2 : Real.exp (-2 * Real.pi * τ) = (Real.exp (Real.pi * τ))⁻¹ ^ 2 := by
      rw [sq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [Real.exp_neg, hexp2]
    field_simp [(Real.exp_pos (Real.pi * τ)).ne', h1_ne, hsh_ne]
  have hterm (n : ℕ) : ∫ τ, G n τ ∂μ =
      2 * y / ((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2) := by
    let r : ℝ := ((2 * n + 1 : ℕ) : ℝ) * Real.pi
    have hr : 0 < r := by positivity
    have hc := Complex.integral_cexp_neg_mul_rpow_Ioi (a := 1) zero_lt_one
      (w := (r : ℂ) - Complex.I * (y : ℂ)) (by simp [hr])
    simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one, Complex.Gamma_one,
      Complex.cpow_one] at hc
    have hc_im := congrArg Complex.im hc
    have hinv_im : (1 / ((r : ℂ) - Complex.I * (y : ℂ))).im = y / (r ^ 2 + y ^ 2) := by
      have hzw : ((r : ℂ) - Complex.I * (y : ℂ)) * ((r : ℂ) + Complex.I * (y : ℂ)) =
          (((r ^ 2 + y ^ 2 : ℝ) : ℂ)) := by
        calc
          ((r : ℂ) - Complex.I * (y : ℂ)) * ((r : ℂ) + Complex.I * (y : ℂ))
            = (r : ℂ) ^ 2 - (Complex.I * Complex.I) * (y : ℂ) ^ 2 := by ring
          _ = (((r ^ 2 + y ^ 2 : ℝ) : ℂ)) := by rw [Complex.I_mul_I]; push_cast; ring
      have hne_denom : (((r ^ 2 + y ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have hne_z : (r : ℂ) - Complex.I * (y : ℂ) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hzw; exact hne_denom hzw.symm
      have hdiv : 1 / ((r : ℂ) - Complex.I * (y : ℂ)) =
          (((r ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) * ((r : ℂ) + Complex.I * (y : ℂ)) := by
        rw [Complex.ofReal_inv, inv_mul_eq_div, div_eq_div_iff hne_z hne_denom, one_mul,
          mul_comm, hzw]
      rw [hdiv, Complex.im_ofReal_mul]
      simp [div_eq_inv_mul, mul_comm]
    have hint_c : Integrable (fun τ : ℝ ↦ Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ)))
        μ := by
      have hreal : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(r * τ))) (Ioi 0) := by
        have hg := Real.GammaIntegral_convergent zero_lt_one
        have hcomp : IntegrableOn
            (fun τ : ℝ ↦ Real.exp (-(r * τ)) * (r * τ) ^ ((1 : ℝ) - 1)) (Ioi 0) :=
          (integrableOn_Ioi_comp_mul_left_iff
            (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((1 : ℝ) - 1))
            (c := 0) hr).mpr (by simpa using hg)
        simpa using hcomp
      refine hreal.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
    have him_comm : (∫ τ : ℝ, Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ)) ∂μ).im =
        ∫ τ : ℝ, (Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ))).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint_c).symm
    change (∫ τ : ℝ, Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ)) ∂μ).im = _ at hc_im
    rw [him_comm] at hc_im
    have him_pt (τ : ℝ) :
        (Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ))).im =
          Real.sin (y * τ) * Real.exp (-(r * τ)) := by
      have hexp : -((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ) =
          ((-(r * τ) : ℝ) : ℂ) + (((y * τ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.im_ofReal_mul]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]
      ring
    change ∫ τ, 2 * Real.sin (y * τ) * Real.exp (-(r * τ)) ∂μ = 2 * y / (r ^ 2 + y ^ 2)
    simp_rw [mul_assoc 2 (Real.sin _) _, integral_const_mul, ← him_pt]
    change 2 * ∫ τ, (Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ))).im ∂μ = _
    rw [hc_im, hinv_im]; ring
  let z₀ : ℂ := (1 / 2 : ℂ) + Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ))
  have hz₀_re : z₀.re = 1 / 2 := by
    dsimp [z₀]
    have him : (Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ))).re = 0 := by
      rw [show Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ)) =
        (((y / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    change (1 / 2 : ℂ).re + (Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ))).re = 1 / 2
    rw [him]; norm_num
  have hz₀_reg : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    rw [hz₀_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1z₀_reg : ∀ m : ℕ, 1 - z₀ ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    rw [Complex.sub_re, Complex.one_re, hz₀_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hz₀_int : ∀ n : ℤ, z₀ ≠ (n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    rw [hz₀_re, Complex.intCast_re] at hre
    have h2 : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : 2 * (n : ℝ) = 1)
    omega
  have hdiff_gauss :=
    (((Complex.summable_gaussSeries (1 - z₀)).hasSum).sub
      (Complex.summable_gaussSeries z₀).hasSum).mul_left (Complex.I / (2 * (Real.pi : ℂ)))
  have hdigamma_diff :
      (Complex.I / (2 * (Real.pi : ℂ))) *
        ((∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ)))) -
          (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z₀ + (n : ℂ))))) =
      (((1 / 2 * Real.tanh (y / 2) : ℝ)) : ℂ) := by
    have he1 := Complex.digamma_eq_gaussSeries h1z₀_reg
    have he2 := Complex.digamma_eq_gaussSeries hz₀_reg
    have hsub :
        (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ)))) -
          (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z₀ + (n : ℂ)))) =
        Complex.digamma (1 - z₀) - Complex.digamma z₀ := by linear_combination -(he1) + he2
    rw [hsub, Complex.digamma_one_sub hz₀_int, add_sub_cancel_left]
    have hcot := complex_cot_pi_half_sub_I_div_two_pi (-y)
    have harg_eq : (Real.pi : ℂ) * z₀ =
        (Real.pi : ℂ) * ((1 / 2 : ℂ) - Complex.I * ((-y : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) := by
      dsimp [z₀]; push_cast; ring
    rw [harg_eq, hcot, neg_div, Real.tanh_neg, Complex.ofReal_neg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]; rw [Complex.I_sq]; ring
  rw [hdigamma_diff] at hdiff_gauss
  have hre_gauss := Complex.hasSum_re hdiff_gauss
  rw [Complex.ofReal_re] at hre_gauss
  have hgauss_term (n : ℕ) :
      ((Complex.I / (2 * (Real.pi : ℂ))) *
        ((1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ))) -
          (1 / ((n : ℂ) + 1) - 1 / (z₀ + (n : ℂ))))).re =
      2 * y / ((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2) := by
    suffices hcomplex :
        (Complex.I / (2 * (Real.pi : ℂ))) *
          ((1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ))) -
            (1 / ((n : ℂ) + 1) - 1 / (z₀ + (n : ℂ)))) =
        (((2 * y / ((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2) : ℝ)) : ℂ) by
      rw [hcomplex, Complex.ofReal_re]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz1 : z₀ + (n : ℂ) =
        (((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ)) / (2 * (Real.pi : ℂ)) := by
      dsimp [z₀]; push_cast; field_simp [hpi]; ring
    have hz2 : (1 - z₀) + (n : ℂ) =
        (((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ)) / (2 * (Real.pi : ℂ)) := by
      dsimp [z₀]; push_cast; field_simp [hpi]; ring
    have hprod :
        (((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ)) *
          (((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ)) =
        (((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      calc
        (((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ)) *
            (((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ))
          = (((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 -
              (Complex.I * Complex.I) * (y : ℂ) ^ 2 := by ring
        _ = (((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
    have hden_ne : (((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hf1_ne : ((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod; exact hden_ne hprod.symm
    have hf2_ne : ((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod; exact hden_ne hprod.symm
    have hdiff_sub :
        (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ))) -
          (1 / ((n : ℂ) + 1) - 1 / (z₀ + (n : ℂ))) =
        1 / (z₀ + (n : ℂ)) - 1 / ((1 - z₀) + (n : ℂ)) := by ring
    rw [hdiff_sub, hz1, hz2, one_div_div, one_div_div, div_sub_div _ _ hf1_ne hf2_ne, hprod,
      Complex.ofReal_div]
    push_cast
    field_simp [hpi, hden_ne]
    ring_nf
    rw [Complex.I_sq]; ring
  have hsum_terms : HasSum (fun n : ℕ ↦ ∫ τ, G n τ ∂μ) (1 / 2 * Real.tanh (y / 2)) :=
    hre_gauss.congr_fun fun n ↦ (hterm n).trans (hgauss_term n).symm
  rw [asympCoeffMinus_def]
  simp only [mul_zero, pow_zero, one_mul]
  rw [← integral_congr_ae hpoint]
  exact hdom.unique hsum_terms

/-- Hurwitz zeta representation of the alternating asymptotic moment coefficients $B_k(\lambda)$
(`[GR (3.524.1)]`): for integer $k \ge 1$ and $\lambda \in \mathbb{R}$,
$B_k(\lambda) = \frac{i(2k)!}{(2\pi)^{2k+1}}
\Bigl\{\zeta\bigl(2k + 1, \frac{1}{2} + \frac{i\lambda}{2\pi}\bigr) -
\zeta\bigl(2k + 1, \frac{1}{2} - \frac{i\lambda}{2\pi}\bigr)\Bigr\}$. -/
theorem asympCoeffMinus_eq_hurwitzZetaComplex {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    (asympCoeffMinus lam k : ℂ) =
      (Complex.I * ((2 * k).factorial : ℂ) / (2 * (Real.pi : ℂ)) ^ (2 * k + 1)) *
        (hurwitzZetaComplex (2 * (k : ℂ) + 1)
            ((1 / 2 : ℂ) + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) -
          hurwitzZetaComplex (2 * (k : ℂ) + 1)
            ((1 / 2 : ℂ) - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)))) := by
  let α : ℝ := (2 * k : ℕ) + 1
  have hα : 1 < α := by dsimp [α]; exact_mod_cast Nat.succ_lt_succ (by omega : 0 < 2 * k)
  let β₁ : ℂ := -Complex.I * (lam : ℂ) / (Real.pi : ℂ)
  let β₂ : ℂ := Complex.I * (lam : ℂ) / (Real.pi : ℂ)
  have hβ₁ : -1 < β₁.re := by
    dsimp [β₁]
    rw [show -Complex.I * (lam : ℂ) / (Real.pi : ℂ) =
      (((-lam / Real.pi : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im]; norm_num
  have hβ₂ : -1 < β₂.re := by
    dsimp [β₂]
    rw [show Complex.I * (lam : ℂ) / (Real.pi : ℂ) =
      (((lam / Real.pi : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im]; norm_num
  have h1 := integral_rpow_mul_cexp_div_sinh_Ioi hα hβ₁
  have h2 := integral_rpow_mul_cexp_div_sinh_Ioi hα hβ₂
  have hsub_int :
      (asympCoeffMinus lam k : ℂ) =
        (1 / (2 * Complex.I * (Real.pi : ℂ) ^ (2 * k + 1))) *
          ((∫ x in Ioi (0 : ℝ),
              ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β₁ * (x : ℂ)) / Complex.sinh (x : ℂ)) -
            (∫ x in Ioi (0 : ℝ),
              ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β₂ * (x : ℂ)) / Complex.sinh (x : ℂ))) := by
    have hint_fn (β : ℂ) (hre : ∀ x : ℝ, (-β * (x : ℂ)).re = 0) :
        IntegrableOn
          (fun x : ℝ ↦ ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β * (x : ℂ)) / Complex.sinh (x : ℂ))
          (Ioi 0) := by
      have hb01 : IntegrableOn
          (fun x : ℝ ↦ ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β * (x : ℂ)) /
            Complex.sinh (x : ℂ)) (Ioc 0 1) := by
        refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x ⟨hx0, hx1⟩
        have hrpow : (x ^ (α - 1) : ℝ) = x ^ (2 * k) := by
          dsimp [α]; rw [add_sub_cancel_right, Real.rpow_natCast]
        have hexp_n : ‖Complex.exp (-β * (x : ℂ))‖ = 1 := by
          rw [Complex.norm_exp, hre x, Real.exp_zero]
        rw [hrpow, norm_div, norm_mul, hexp_n, mul_one, ← Complex.ofReal_sinh,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hx0.le _),
          Real.norm_of_nonneg (Real.sinh_pos_iff.mpr hx0).le]
        have hx_le : x ^ (2 * k) ≤ x := by
          calc
            x ^ (2 * k) = x * x ^ (2 * k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
            _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1) hx0.le
            _ = x := mul_one x
        exact div_le_one_of_le₀ (hx_le.trans (Real.self_le_sinh_iff.mpr hx0.le))
          (Real.sinh_pos_iff.mpr hx0).le
      have hb1 : IntegrableOn
          (fun x : ℝ ↦ ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β * (x : ℂ)) /
            Complex.sinh (x : ℂ)) (Ioi 1) := by
        let C : ℝ := 2 / (1 - Real.exp (-2))
        have h1e : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
        have hg : IntegrableOn (fun x : ℝ ↦ C * (x ^ (α - 1) * Real.exp (-x))) (Ioi 1) :=
          (IntegrableOn.congr_fun
            ((Real.GammaIntegral_convergent (by positivity : 0 < α)).const_mul C)
            (fun x _ ↦ by ring) measurableSet_Ioi).mono_set (Ioi_subset_Ioi zero_le_one)
        refine hg.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
        have hx0 : 0 < x := zero_lt_one.trans hx
        have hexp_n : ‖Complex.exp (-β * (x : ℂ))‖ = 1 := by
          rw [Complex.norm_exp, hre x, Real.exp_zero]
        have hsh_ge : Real.exp x * (1 - Real.exp (-2)) / 2 ≤ Real.sinh x := by
          rw [Real.sinh_eq]
          have hle2 : Real.exp (-2 * x) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
          have hid : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
            rw [← Real.exp_add]; congr 1; ring
          have hm := mul_le_mul_of_nonneg_left hle2 (Real.exp_pos x).le
          rw [hid] at hm; linarith
        rw [norm_div, norm_mul, hexp_n, mul_one, ← Complex.ofReal_sinh, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
          Real.norm_of_nonneg (Real.sinh_pos_iff.mpr hx0).le]
        calc
          x ^ (α - 1) / Real.sinh x
            ≤ x ^ (α - 1) / (Real.exp x * (1 - Real.exp (-2)) / 2) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _)
                (div_pos (mul_pos (Real.exp_pos x) h1e) two_pos) hsh_ge
          _ = C * (x ^ (α - 1) * Real.exp (-x)) := by
              dsimp [C]; rw [Real.exp_neg]
              field_simp [(Real.exp_pos x).ne', h1e.ne']
              have hexpx : Real.exp x * Real.exp (-x) = 1 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              rw [hexpx]
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hb01.union hb1
    have hint1 := hint_fn β₁ fun x ↦ by
      dsimp [β₁]
      rw [show -(-Complex.I * (lam : ℂ) / (Real.pi : ℂ)) * (x : ℂ) =
        (((lam * x / Real.pi : ℝ)) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    have hint2 := hint_fn β₂ fun x ↦ by
      dsimp [β₂]
      rw [show -(Complex.I * (lam : ℂ) / (Real.pi : ℂ)) * (x : ℂ) =
        (((-lam * x / Real.pi : ℝ)) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [← integral_sub hint1 hint2]
    have hdiff_fn :
        ∫ x in Ioi (0 : ℝ),
            (((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β₁ * (x : ℂ)) / Complex.sinh (x : ℂ) -
              ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β₂ * (x : ℂ)) / Complex.sinh (x : ℂ)) =
          (2 * Complex.I) * ((∫ x in Ioi (0 : ℝ),
            x ^ (2 * k) * (Real.sin (lam / Real.pi * x) / Real.sinh x) : ℝ) : ℂ) := by
      have hpt : ∀ x ∈ Ioi (0 : ℝ),
          (((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β₁ * (x : ℂ)) / Complex.sinh (x : ℂ) -
            ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-β₂ * (x : ℂ)) / Complex.sinh (x : ℂ)) =
          (2 * Complex.I) * (((x ^ (2 * k) *
            (Real.sin (lam / Real.pi * x) / Real.sinh x) : ℝ)) : ℂ) := by
        intro x _
        have hrpow : (x ^ (α - 1) : ℝ) = x ^ (2 * k) := by
          dsimp [α]; rw [add_sub_cancel_right, Real.rpow_natCast]
        have hsin_eq : Complex.exp (-β₁ * (x : ℂ)) - Complex.exp (-β₂ * (x : ℂ)) =
            2 * Complex.I * ((Real.sin (lam / Real.pi * x) : ℝ) : ℂ) := by
          have he1 : -β₁ * (x : ℂ) = (((lam / Real.pi * x : ℝ)) : ℂ) * Complex.I := by
            dsimp [β₁]; push_cast; ring
          have he2 : -β₂ * (x : ℂ) = -((((lam / Real.pi * x : ℝ)) : ℂ) * Complex.I) := by
            dsimp [β₂]; push_cast; ring
          rw [he1, he2, Complex.ofReal_sin, Complex.sin]
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          field_simp [hI]; rw [Complex.I_sq]; ring
        rw [hrpow, ← sub_div, ← mul_sub, hsin_eq, ← Complex.ofReal_sinh]; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
      congr 1
      change ∫ x in Ioi (0 : ℝ),
        (((x ^ (2 * k) * (Real.sin (lam / Real.pi * x) / Real.sinh x) : ℝ)) : ℂ) = _
      exact integral_ofReal
    rw [hdiff_fn]
    have hcomp_pi := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun x : ℝ ↦ x ^ (2 * k) * (Real.sin (lam / Real.pi * x) / Real.sinh x))
      0 Real.pi_pos
    simp only [mul_zero, smul_eq_mul] at hcomp_pi
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcongr_real :
        ∫ x in Ioi (0 : ℝ),
            (Real.pi * x) ^ (2 * k) * (Real.sin (lam / Real.pi * (Real.pi * x)) /
              Real.sinh (Real.pi * x)) =
          Real.pi ^ (2 * k) * asympCoeffMinus lam k := by
      rw [asympCoeffMinus_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      rw [mul_pow, show lam / Real.pi * (Real.pi * τ) = lam * τ by field_simp [hpi_ne]]; ring
    rw [hcongr_real] at hcomp_pi
    have hint_x :
        ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * (Real.sin (lam / Real.pi * x) / Real.sinh x) =
          Real.pi ^ (2 * k + 1) * asympCoeffMinus lam k := by
      have hmul_pi : Real.pi * (Real.pi ^ (2 * k) * asympCoeffMinus lam k) =
          ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * (Real.sin (lam / Real.pi * x) / Real.sinh x) := by
        rw [hcomp_pi]; field_simp [hpi_ne]
      rw [← hmul_pi, pow_succ']; ring
    rw [hint_x, Complex.ofReal_mul, Complex.ofReal_pow]
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_ne
    field_simp [hpi_c, Complex.I_ne_zero]
  rw [hsub_int, h1, h2]
  have hα_cast : (α : ℂ) = 2 * (k : ℂ) + 1 := by dsimp [α]; push_cast; ring
  have hGamma : Complex.Gamma (α : ℂ) = ((2 * k).factorial : ℂ) := by
    rw [Complex.Gamma_ofReal, show α = ((2 * k : ℕ) : ℝ) + 1 by rfl,
      Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]
  have h2pow : (2 : ℂ) ^ (1 - (α : ℂ)) = ((2 : ℂ) ^ (2 * k))⁻¹ := by
    rw [hα_cast, show 1 - (2 * (k : ℂ) + 1) = -(((2 * k : ℕ) : ℂ)) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg1 : (1 + β₁) / 2 = (1 / 2 : ℂ) - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) := by
    dsimp [β₁]; field_simp [hpi]; ring
  have harg2 : (1 + β₂) / 2 = (1 / 2 : ℂ) + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) := by
    dsimp [β₂]; field_simp [hpi]
  rw [hGamma, h2pow, harg1, harg2, hα_cast, ← mul_sub, mul_pow (2 : ℂ) (Real.pi : ℂ),
    pow_succ (2 : ℂ)]
  have h2k : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hpi, Complex.I_ne_zero, h2k]
  rw [Complex.I_sq]; ring

/-- Polygamma representation of $B_k(\lambda)$: for every $k \in \mathbb{N}$ and
$\lambda \in \mathbb{R}$,
$B_k(\lambda) = \frac{i}{(2\pi)^{2k+1}}
\Bigl\{\psi^{(2k)}\bigl(\frac{1}{2} - \frac{i\lambda}{2\pi}\bigr) -
\psi^{(2k)}\bigl(\frac{1}{2} + \frac{i\lambda}{2\pi}\bigr)\Bigr\}$. -/
theorem asympCoeffMinus_eq_polygamma (k : ℕ) (lam : ℝ) :
    (asympCoeffMinus lam k : ℂ) =
      (Complex.I / (2 * (Real.pi : ℂ)) ^ (2 * k + 1)) *
        (Complex.polygamma (2 * k) ((1 / 2 : ℂ) - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) -
          Complex.polygamma (2 * k)
            ((1 / 2 : ℂ) + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)))) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [asympCoeffMinus_zero]
    have hp := polygamma_diff_half_imag 0 lam
    simp only [mul_zero, pow_zero, one_mul, zero_add, pow_one, iteratedDeriv_zero] at hp
    simp only [mul_zero, zero_add, pow_one]
    rw [hp]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
    rw [show Complex.tanh ((lam : ℂ) / 2) * Complex.I ^ 2 =
      Complex.tanh ((lam : ℂ) / 2) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [asympCoeffMinus_eq_hurwitzZetaComplex hk lam]
    have hz1 : ∀ n : ℕ,
        ((1 / 2 : ℂ) + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) + (n : ℂ) ≠ 0 := by
      intro n h0
      have hre := congrArg Complex.re h0
      have him : (Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))).re = 0 := by
        rw [show Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
          (((lam / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, him, add_zero,
        Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz2 : ∀ n : ℕ,
        ((1 / 2 : ℂ) - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) + (n : ℂ) ≠ 0 := by
      intro n h0
      have hre := congrArg Complex.re h0
      have him : (Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))).re = 0 := by
        rw [show Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
          (((lam / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, him,
        sub_zero, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hurwitzZetaComplex_odd_eq_polygamma hk hz1, hurwitzZetaComplex_odd_eq_polygamma hk hz2]
    have hfac : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero
    have h2pi : (2 * (Real.pi : ℂ)) ^ (2 * k + 1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    field_simp [hfac, h2pi]; ring

/-- Closed-form derivative representation of $B_k(\lambda)$: for every $k \in \mathbb{N}$ and
$\lambda \in \mathbb{R}$,
$B_k(\lambda) = \frac{(-1)^k}{2^{2k+1}}
\bigl(\frac{\mathrm{d}^{2k}}{\mathrm{d}x^{2k}} \tanh x\bigr)_{x=\lambda/2}$. -/
theorem asympCoeffMinus_eq_iteratedDeriv_tanh (lam : ℝ) (k : ℕ) :
    asympCoeffMinus lam k =
      (-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k + 1) * iteratedDeriv (2 * k) Real.tanh (lam / 2) := by
  have hc := asympCoeffMinus_eq_polygamma k lam
  rw [polygamma_diff_half_imag k lam] at hc
  have hrhs :
      (Complex.I / (2 * (Real.pi : ℂ)) ^ (2 * k + 1)) *
        (-((-1 : ℂ) ^ k * Complex.I * (Real.pi : ℂ) ^ (2 * k + 1) *
          ((iteratedDeriv (2 * k) Real.tanh (lam / 2) : ℝ) : ℂ))) =
      ((((-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k + 1) *
        iteratedDeriv (2 * k) Real.tanh (lam / 2) : ℝ)) : ℂ) := by
    have hpi : (Real.pi : ℂ) ^ (2 * k + 1) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have h2 : (2 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [mul_pow (2 : ℂ) (Real.pi : ℂ)]
    push_cast; field_simp [hpi, h2]
    rw [show -(Complex.I ^ 2 * ((iteratedDeriv (2 * k) Real.tanh (lam / 2) : ℝ) : ℂ)) =
        -((Complex.I * Complex.I) * ((iteratedDeriv (2 * k) Real.tanh (lam / 2) : ℝ) : ℂ)) by ring,
      Complex.I_mul_I]; ring
  rw [hrhs] at hc
  exact Complex.ofReal_injective hc

/-- Alternating exponential-moment sum of order $2k$ in terms of `asympCoeffMinus`: for $k \ge 1$
and $\lambda > 0$,
$\sum_{n=0}^\infty (-1)^n n^{2k} e^{-\lambda n} = (-1)^k B_k(\lambda)$. -/
theorem hasSum_alt_pow_even_mul_exp_eq_asympCoeffMinus {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (n : ℝ) ^ (2 * k) * Real.exp (-lam * (n : ℝ)))
      ((-1 : ℝ) ^ k * asympCoeffMinus lam k) := by
  have hs := hasSum_alt_pow_even_mul_exp hk hlam
  have hrhs : (1 / 2 : ℝ) ^ (2 * k + 1) * iteratedDeriv (2 * k) Real.tanh (lam / 2) =
      (-1 : ℝ) ^ k * asympCoeffMinus lam k := by
    rw [asympCoeffMinus_eq_iteratedDeriv_tanh, one_div_pow]
    have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination -(1 / 2 ^ (2 * k + 1) * iteratedDeriv (2 * k) Real.tanh (lam / 2)) * h1
  rwa [← hrhs]

private lemma hasDerivAt_sinh_pow_mul_inv_cosh_pow (a b : ℕ) (hb : 1 ≤ b) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ a / Real.cosh t ^ b)
      ((a : ℝ) * Real.sinh x ^ (a - 1) / Real.cosh x ^ (b - 1) -
        (b : ℝ) * Real.sinh x ^ (a + 1) / Real.cosh x ^ (b + 1)) x := by
  have hch_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd_num : HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ a)
      ((a : ℝ) * Real.sinh x ^ (a - 1) * Real.cosh x) x := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [hasDerivAt_const]
    · have hp := (Real.hasDerivAt_sinh x).pow a
      exact hp
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ b)
      ((b : ℝ) * Real.cosh x ^ (b - 1) * Real.sinh x) x := (Real.hasDerivAt_cosh x).pow b
  refine (hd_num.div hd_den (pow_ne_zero b hch_ne)).congr_deriv ?_
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hpow_b : Real.cosh x ^ b = Real.cosh x ^ (b - 1) * Real.cosh x := by
    conv_lhs => rw [← hb1, pow_succ]
  have hpow_b1 : Real.cosh x ^ (b + 1) = Real.cosh x ^ b * Real.cosh x := pow_succ _ _
  field_simp [hch_ne]
  rw [hpow_b1, hpow_b]
  ring

/-- Explicit closed form of $B_1(\lambda)$: with $x = \lambda / 2$,
$B_1(\lambda) = \frac{\sinh x}{4 \cosh^3 x}$. -/
theorem asympCoeffMinus_one (lam : ℝ) :
    asympCoeffMinus lam 1 = Real.sinh (lam / 2) / (4 * Real.cosh (lam / 2) ^ 3) := by
  have hd1 : deriv Real.tanh = fun t : ℝ ↦ 1 / Real.cosh t ^ 2 := funext Real.deriv_tanh
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 Real.tanh x = -2 * Real.sinh x / Real.cosh x ^ 3 := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h := hasDerivAt_sinh_pow_mul_inv_cosh_pow 0 2 (by omega) x
    simp only [pow_zero, one_div, Nat.cast_zero, zero_mul, zero_div, zero_sub, Nat.cast_ofNat,
      zero_add, pow_one] at h
    have hd_inv : deriv (fun t : ℝ ↦ 1 / Real.cosh t ^ 2) x =
        deriv (fun t : ℝ ↦ (Real.cosh t ^ 2)⁻¹) x := by simp only [one_div]
    rw [hd_inv, h.deriv]; ring
  rw [asympCoeffMinus_eq_iteratedDeriv_tanh, hd2]
  have hch : Real.cosh (lam / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hch]; ring

/-- Explicit closed form of $B_2(\lambda)$: with $x = \lambda / 2$,
$B_2(\lambda) = \frac{\sinh x}{4 \cosh^5 x} (2 - \sinh^2 x)$. -/
theorem asympCoeffMinus_two (lam : ℝ) :
    asympCoeffMinus lam 2 =
      Real.sinh (lam / 2) / (4 * Real.cosh (lam / 2) ^ 5) *
        (2 - Real.sinh (lam / 2) ^ 2) := by
  have hd1 : deriv Real.tanh = fun t : ℝ ↦ 1 / Real.cosh t ^ 2 := funext Real.deriv_tanh
  have hd2_fn : iteratedDeriv 2 Real.tanh =
      fun t : ℝ ↦ -2 * (Real.sinh t ^ 1 / Real.cosh t ^ 3) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h := hasDerivAt_sinh_pow_mul_inv_cosh_pow 0 2 (by omega) x
    simp only [pow_zero, one_div, Nat.cast_zero, zero_mul, zero_div, zero_sub, Nat.cast_ofNat,
      zero_add, pow_one] at h
    have hd_inv : deriv (fun t : ℝ ↦ 1 / Real.cosh t ^ 2) x =
        deriv (fun t : ℝ ↦ (Real.cosh t ^ 2)⁻¹) x := by simp only [one_div]
    rw [hd_inv, h.deriv]; ring
  have hd3_fn : iteratedDeriv 3 Real.tanh =
      fun t : ℝ ↦ -2 * (1 / Real.cosh t ^ 2) + 6 * (Real.sinh t ^ 2 / Real.cosh t ^ 4) := by
    ext x
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, hd2_fn]
    have h := (hasDerivAt_sinh_pow_mul_inv_cosh_pow 1 3 (by omega) x).const_mul (-2)
    rw [h.deriv]; simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat]
    ring
  have hd4 : ∀ x : ℝ, iteratedDeriv 4 Real.tanh x =
      16 * Real.sinh x / Real.cosh x ^ 5 - 8 * Real.sinh x ^ 3 / Real.cosh x ^ 5 := by
    intro x
    rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ, hd3_fn]
    have h1 := ((hasDerivAt_sinh_pow_mul_inv_cosh_pow 0 2 (by omega) x).congr_of_eventuallyEq
      (Eventually.of_forall fun t : ℝ ↦ show (1 / Real.cosh t ^ 2 : ℝ) =
        Real.sinh t ^ 0 / Real.cosh t ^ 2 by simp)).const_mul (-2)
    have h2 := (hasDerivAt_sinh_pow_mul_inv_cosh_pow 2 4 (by omega) x).const_mul 6
    have h12 : (fun t : ℝ ↦ -2 * (1 / Real.cosh t ^ 2) + 6 * (Real.sinh t ^ 2 / Real.cosh t ^ 4)) =
        ((fun y : ℝ ↦ -2 * (1 / Real.cosh y ^ 2)) +
          fun y : ℝ ↦ 6 * (Real.sinh y ^ 2 / Real.cosh y ^ 4)) := rfl
    rw [h12, (h1.add h2).deriv]
    have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hid : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
      linear_combination Real.cosh_sq_sub_sinh_sq x
    simp only [Nat.cast_zero, zero_mul, Nat.cast_ofNat, pow_one, show (2 - 1 : ℕ) = 1 by rfl,
      show (2 + 1 : ℕ) = 3 by rfl, show (4 - 1 : ℕ) = 3 by rfl, show (4 + 1 : ℕ) = 5 by rfl]
    field_simp [hch]
    rw [hid]
    ring
  rw [asympCoeffMinus_eq_iteratedDeriv_tanh, hd4]
  have hch : Real.cosh (lam / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hch]; ring

private lemma hasDerivAt_tanh_poly_step
    (f : ℝ → ℝ) (f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (b : ℕ) (hb : 1 ≤ b) (x : ℝ)
    (P Q : Polynomial ℝ) (hP : ∀ t, f t = P.eval (Real.sinh t))
    (hQ : ∀ t, f' t = Q.eval (Real.sinh t) * Real.cosh t) :
    HasDerivAt (fun t : ℝ ↦ f t / Real.cosh t ^ b)
      (((Q.eval (Real.sinh x) * (Real.sinh x ^ 2 + 1) -
        (b : ℝ) * Real.sinh x * P.eval (Real.sinh x))) /
        Real.cosh x ^ (b + 1)) x := by
  have hch_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ b)
      ((b : ℝ) * Real.cosh x ^ (b - 1) * Real.sinh x) x := (Real.hasDerivAt_cosh x).pow b
  have hd := (hf x).div hd_den (pow_ne_zero b hch_ne)
  refine hd.congr_deriv ?_
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hpow_b : Real.cosh x ^ b = Real.cosh x ^ (b - 1) * Real.cosh x := by
    conv_lhs => rw [← hb1, pow_succ]
  have hpow_b1 : Real.cosh x ^ (b + 1) = Real.cosh x ^ b * Real.cosh x := pow_succ _ _
  have hid : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq x
  rw [hP x, hQ x]
  field_simp [hch_ne]
  rw [hpow_b1, hpow_b]
  calc
    (Q.eval (Real.sinh x) * Real.cosh x * (Real.cosh x ^ (b - 1) * Real.cosh x) -
        P.eval (Real.sinh x) * (b : ℝ) * Real.cosh x ^ (b - 1) * Real.sinh x) *
        (Real.cosh x ^ (b - 1) * Real.cosh x * Real.cosh x)
      = Real.cosh x ^ (b - 1) * (Real.cosh x ^ (b - 1) * Real.cosh x) *
          (Q.eval (Real.sinh x) * Real.cosh x ^ 2 -
            P.eval (Real.sinh x) * (b : ℝ) * Real.sinh x) * Real.cosh x := by ring
    _ = (Real.cosh x ^ (b - 1) * Real.cosh x) ^ 2 *
          (Q.eval (Real.sinh x) * (Real.sinh x ^ 2 + 1) -
            P.eval (Real.sinh x) * (b : ℝ) * Real.sinh x) := by rw [hid]; ring

private lemma hasDerivAt_sinh_poly (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (Real.sinh t))
      (P.derivative.eval (Real.sinh x) * Real.cosh x) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun t : ℝ ↦ (p + q).eval (Real.sinh t)) =
        (fun t : ℝ ↦ p.eval (Real.sinh t) + q.eval (Real.sinh t)) := by
      ext t; simp [Polynomial.eval_add]
    rw [heq]
    exact (hp.add hq).congr_deriv (by rw [Polynomial.derivative_add, Polynomial.eval_add, add_mul])
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hasDerivAt_const]
    · have hp := ((Real.hasDerivAt_sinh x).pow n).const_mul a
      refine hp.congr_deriv ?_
      ring

private lemma hasDerivAt_poly_sinh_div_cosh_pow (P : Polynomial ℝ) (b : ℕ) (hb : 1 ≤ b) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (Real.sinh t) / Real.cosh t ^ b)
      (((Polynomial.X ^ 2 + 1) * P.derivative - (b : ℝ) • Polynomial.X * P).eval (Real.sinh x) /
        Real.cosh x ^ (b + 1)) x := by
  have hd := hasDerivAt_tanh_poly_step (fun t ↦ P.eval (Real.sinh t))
    (fun t ↦ P.derivative.eval (Real.sinh t) * Real.cosh t) (hasDerivAt_sinh_poly P)
    b hb x P P.derivative (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine hd.congr_deriv ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul]
  ring

private def tanhDerivPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | m + 1 =>
      (Polynomial.X ^ 2 + 1) * (tanhDerivPoly m).derivative -
        ((m + 1 : ℕ) : ℝ) • Polynomial.X * tanhDerivPoly m

private lemma iteratedDeriv_tanh_eq_poly (m : ℕ) :
    iteratedDeriv m Real.tanh =
      fun x : ℝ ↦ (tanhDerivPoly m).eval (Real.sinh x) / Real.cosh x ^ (m + 1) := by
  induction m with
  | zero => ext x; simp [tanhDerivPoly, Real.tanh_eq_sinh_div_cosh]
  | succ m ih =>
    ext x
    rw [iteratedDeriv_succ, ih,
      (hasDerivAt_poly_sinh_div_cosh_pow (tanhDerivPoly m) (m + 1) (by omega) x).deriv]
    rfl

private lemma eval_tanhDerivPoly_step (m : ℕ) (P : Polynomial ℝ)
    (hP : ∀ s : ℝ, (tanhDerivPoly m).eval s = P.eval s) :
    ∀ s : ℝ, (tanhDerivPoly (m + 1)).eval s =
      (s ^ 2 + 1) * P.derivative.eval s - ((m + 1 : ℕ) : ℝ) * s * P.eval s := by
  have heq : tanhDerivPoly m = P := Polynomial.funext fun s ↦ hP s
  intro s
  simp only [tanhDerivPoly, heq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul]

private lemma tanhDerivPoly_eval_1 (s : ℝ) :
    (tanhDerivPoly 1).eval s = (Polynomial.C (1 : ℝ)).eval s := by
  have := eval_tanhDerivPoly_step 0 (Polynomial.X : Polynomial ℝ)
    (fun t ↦ by simp [tanhDerivPoly]) s
  simp only [Polynomial.derivative_X, Polynomial.eval_one, mul_one,
    Polynomial.eval_X, Polynomial.eval_C] at this ⊢
  rw [this]; push_cast; ring

private lemma tanhDerivPoly_eval_2 (s : ℝ) :
    (tanhDerivPoly 2).eval s = (-(Polynomial.C (2 : ℝ) * Polynomial.X)).eval s := by
  have := eval_tanhDerivPoly_step 1 (Polynomial.C (1 : ℝ)) tanhDerivPoly_eval_1 s
  simp only [Polynomial.derivative_C, Polynomial.eval_zero, mul_zero, zero_sub,
    Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_X] at this ⊢
  rw [this]; push_cast; ring

private lemma tanhDerivPoly_eval_3 (s : ℝ) :
    (tanhDerivPoly 3).eval s =
      (Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)).eval s := by
  have := eval_tanhDerivPoly_step 2
    (-(Polynomial.C (2 : ℝ) * Polynomial.X)) tanhDerivPoly_eval_2 s
  simp only [Polynomial.derivative_neg, Polynomial.derivative_C_mul, Polynomial.derivative_X,
    mul_one, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

private lemma tanhDerivPoly_eval_4 (s : ℝ) :
    (tanhDerivPoly 4).eval s =
      (Polynomial.C (16 : ℝ) * Polynomial.X - Polynomial.C (8 : ℝ) * Polynomial.X ^ 3).eval s := by
  have := eval_tanhDerivPoly_step 3
    (Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) tanhDerivPoly_eval_3 s
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, sub_zero, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

private lemma tanhDerivPoly_eval_5 (s : ℝ) :
    (tanhDerivPoly 5).eval s =
      (Polynomial.C (-88 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (16 : ℝ) * Polynomial.X ^ 4 +
        Polynomial.C (16 : ℝ)).eval s := by
  have := eval_tanhDerivPoly_step 4
    (Polynomial.C (16 : ℝ) * Polynomial.X - Polynomial.C (8 : ℝ) * Polynomial.X ^ 3)
    tanhDerivPoly_eval_4 s
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X,
    mul_one, Polynomial.derivative_X_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

private lemma tanhDerivPoly_eval_6 (s : ℝ) :
    (tanhDerivPoly 6).eval s =
      (Polynomial.C (-272 : ℝ) * Polynomial.X + Polynomial.C (416 : ℝ) * Polynomial.X ^ 3 -
        Polynomial.C (32 : ℝ) * Polynomial.X ^ 5).eval s := by
  have := eval_tanhDerivPoly_step 5
    (Polynomial.C (-88 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (16 : ℝ) * Polynomial.X ^ 4 +
      Polynomial.C (16 : ℝ)) tanhDerivPoly_eval_5 s
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, add_zero, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

private lemma tanhDerivPoly_eval_7 (s : ℝ) :
    (tanhDerivPoly 7).eval s =
      (Polynomial.C (2880 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1824 : ℝ) * Polynomial.X ^ 4 +
        Polynomial.C (64 : ℝ) * Polynomial.X ^ 6 - Polynomial.C (272 : ℝ)).eval s := by
  have := eval_tanhDerivPoly_step 6
    (Polynomial.C (-272 : ℝ) * Polynomial.X + Polynomial.C (416 : ℝ) * Polynomial.X ^ 3 -
      Polynomial.C (32 : ℝ) * Polynomial.X ^ 5) tanhDerivPoly_eval_6 s
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, mul_one, Polynomial.derivative_X_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

private lemma tanhDerivPoly_eval_8 (s : ℝ) :
    (tanhDerivPoly 8).eval s =
      (Polynomial.C (7936 : ℝ) * Polynomial.X - Polynomial.C (24576 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (7680 : ℝ) * Polynomial.X ^ 5 -
        Polynomial.C (128 : ℝ) * Polynomial.X ^ 7).eval s := by
  have := eval_tanhDerivPoly_step 7
    (Polynomial.C (2880 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1824 : ℝ) * Polynomial.X ^ 4 +
      Polynomial.C (64 : ℝ) * Polynomial.X ^ 6 - Polynomial.C (272 : ℝ)) tanhDerivPoly_eval_7 s
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

/-- Explicit closed form of $B_3(\lambda)$: with $x = \lambda / 2$,
$B_3(\lambda) = \frac{\sinh x}{8 \cosh^7 x} (17 - 26 \sinh^2 x + 2 \sinh^4 x)$. -/
theorem asympCoeffMinus_three (lam : ℝ) :
    asympCoeffMinus lam 3 =
      Real.sinh (lam / 2) / (8 * Real.cosh (lam / 2) ^ 7) *
        (17 - 26 * Real.sinh (lam / 2) ^ 2 + 2 * Real.sinh (lam / 2) ^ 4) := by
  rw [asympCoeffMinus_eq_iteratedDeriv_tanh,
    show iteratedDeriv (2 * 3) Real.tanh (lam / 2) =
      (tanhDerivPoly 6).eval (Real.sinh (lam / 2)) / Real.cosh (lam / 2) ^ 7 by
      simpa using congrFun (iteratedDeriv_tanh_eq_poly 6) (lam / 2),
    tanhDerivPoly_eval_6 (Real.sinh (lam / 2))]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  have hch : Real.cosh (lam / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hch]; ring

/-- Explicit closed form of $B_4(\lambda)$: with $x = \lambda / 2$,
$B_4(\lambda) = \frac{\sinh x}{4 \cosh^9 x}
(62 - 192 \sinh^2 x + 60 \sinh^4 x - \sinh^6 x)$. -/
theorem asympCoeffMinus_four (lam : ℝ) :
    asympCoeffMinus lam 4 =
      Real.sinh (lam / 2) / (4 * Real.cosh (lam / 2) ^ 9) *
        (62 - 192 * Real.sinh (lam / 2) ^ 2 + 60 * Real.sinh (lam / 2) ^ 4 -
          Real.sinh (lam / 2) ^ 6) := by
  rw [asympCoeffMinus_eq_iteratedDeriv_tanh,
    show iteratedDeriv (2 * 4) Real.tanh (lam / 2) =
      (tanhDerivPoly 8).eval (Real.sinh (lam / 2)) / Real.cosh (lam / 2) ^ 9 by
      simpa using congrFun (iteratedDeriv_tanh_eq_poly 8) (lam / 2),
    tanhDerivPoly_eval_8 (Real.sinh (lam / 2))]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  have hch : Real.cosh (lam / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hch]; ring

end Papers.arxiv_2111_09623

end
