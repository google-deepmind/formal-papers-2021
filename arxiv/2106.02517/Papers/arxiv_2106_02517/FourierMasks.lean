module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Michael Perlmutter, Nada
   Sissouno, Aditya Viswanathan, "Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably
   Accurate and Noise Robust Numerical Inversion of Spectrogram Measurements", arXiv:2106.02517,
   https://arxiv.org/abs/2106.02517, DOI: https://doi.org/10.1007/s00041-022-09988-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2106_02517.Notation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuous Fourier Analysis on `[-π, π]`, Fourier Decay, and Masks

Continuous Fourier coefficients, Fourier projection operators `P_A`, `L²([-π, π])` norms,
`β`-Fourier decay windows and classes, trigonometric polynomial
masks (Assumption 1), and `2π`-periodized compactly supported masks (Assumption 2)
for *Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably Accurate and Noise Robust Numerical
Inversion of Spectrogram Measurements* (`arXiv:2106.02517`).

## Main declarations

* `Papers.arxiv_2106_02517.fourierCoeffPi`, `Papers.arxiv_2106_02517.fourierProj`,
  `Papers.arxiv_2106_02517.intervalL2Sq`, `Papers.arxiv_2106_02517.intervalL2Sq_trigPoly_eq`:
  continuous Fourier series, projections, and Parseval identity on `[-π, π]`.
* `Papers.arxiv_2106_02517.fourierWindow`, `Papers.arxiv_2106_02517.fourierDecaySup`,
  `Papers.arxiv_2106_02517.hasFourierDecay`,
  `Papers.arxiv_2106_02517.exists_mem_fourierWindow_ge_of_hasFourierDecay`: `β`-Fourier decay
  definition and window dominance.
* `Papers.arxiv_2106_02517.trigPolyMask`, `Papers.arxiv_2106_02517.periodizeMask`:
  trigonometric polynomial masks and `2π`-periodized compactly supported masks.

## Source correspondence

* `arXiv_main.tex`: Definition 1 & Remark 1 (`fourierWindow`, `fourierDecaySup`,
  `hasFourierDecay`, `exists_mem_fourierWindow_ge_of_hasFourierDecay`); Sec 1.1 (`trigPolyMask`);
  Sec 2 (`periodizeMask`, `fourierCoeffPi`, `fourierProj`, `intervalL2Sq`).

## Formalization notes

None.
-/

public section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace Papers.arxiv_2106_02517

private lemma neg_pi_lt_pi : -Real.pi < Real.pi := by linarith [Real.pi_pos]

/-- Continuous Fourier coefficient on `[-π, π]`:
`f̂(n) = (1 / (2π)) ∫ x in -π..π, f x * exp (-i n x)`. -/
@[expose] noncomputable def fourierCoeffPi (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ x in (-Real.pi)..Real.pi, f x * Complex.exp (-Complex.I * n * x)

/-- Definitional formula for `fourierCoeffPi`. -/
theorem fourierCoeffPi_def (f : ℝ → ℂ) (n : ℤ) : fourierCoeffPi f n =
    (1 / (2 * Real.pi : ℂ)) * ∫ x in (-Real.pi)..Real.pi, f x * Complex.exp (-Complex.I * n * x) :=
  rfl

/-- Bridge between `fourierCoeffPi` and Mathlib's `fourierCoeffOn` on `[-π, π]`. -/
theorem fourierCoeffPi_eq_fourierCoeffOn (f : ℝ → ℂ) (n : ℤ)
    (hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]) :
    fourierCoeffPi f n = fourierCoeffOn hab f n := by
  rw [fourierCoeffPi_def, fourierCoeffOn_eq_integral]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, Complex.real_smul]; push_cast; congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, mul_comm (f x)]; congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp

/-- Additivity of `fourierCoeffPi` for interval-integrable functions. -/
theorem fourierCoeffPi_add {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) (n : ℤ) :
    fourierCoeffPi (fun x ↦ f x + g x) n = fourierCoeffPi f n + fourierCoeffPi g n := by
  simp only [fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi)]
  exact TauCeti.fourierCoeffOn_add neg_pi_lt_pi hf hg n

/-- Subtractivity of `fourierCoeffPi` for interval-integrable functions. -/
theorem fourierCoeffPi_sub {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) (n : ℤ) :
    fourierCoeffPi (fun x ↦ f x - g x) n = fourierCoeffPi f n - fourierCoeffPi g n := by
  simp only [fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi)]
  exact TauCeti.fourierCoeffOn_sub neg_pi_lt_pi hf hg n

/-- Linearity of `fourierCoeffPi` under constant scalar multiplication. -/
theorem fourierCoeffPi_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffPi (fun x ↦ c * f x) n = c * fourierCoeffPi f n := by
  simp only [fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi)]
  exact fourierCoeffOn.const_mul (hab := neg_pi_lt_pi) (f := f) c n

/-- Orthogonality of complex exponentials under `fourierCoeffPi`. -/
theorem fourierCoeffPi_exp (m n : ℤ) :
    fourierCoeffPi (fun x ↦ Complex.exp (Complex.I * m * x)) n = if m = n then 1 else 0 := by
  rw [fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi)]
  have hfun : (fun x : ℝ ↦ Complex.exp (Complex.I * m * x)) =
      fun x : ℝ ↦ fourier m (x : AddCircle (Real.pi - -Real.pi)) := by
    ext x; rw [fourier_coe_apply]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp; ring
  rw [hfun, TauCeti.fourierCoeffOn_fourier]; simp [Pi.single_apply, eq_comm]

/-- Translation of a `2π`-periodic function multiplies its Fourier coefficients by
`exp (-i n t)`. -/
theorem fourierCoeffPi_periodic_shift {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (t : ℝ) (n : ℤ) :
    fourierCoeffPi (fun x ↦ f (x - t)) n =
      Complex.exp (-Complex.I * n * t) * fourierCoeffPi f n := by
  rw [fourierCoeffPi_def, fourierCoeffPi_def]
  have hcomp : ∫ x in (-Real.pi)..Real.pi, f (x - t) * Complex.exp (-Complex.I * n * x) =
      ∫ u in (-Real.pi - t)..(Real.pi - t), f u * Complex.exp (-Complex.I * n * (u + t)) := by
    simpa only [Complex.ofReal_sub, sub_add_cancel] using intervalIntegral.integral_comp_sub_right
      (a := -Real.pi) (b := Real.pi) (fun u ↦ f u * Complex.exp (-Complex.I * n * (u + t))) t
  have hpull : ∫ u in (-Real.pi - t)..(Real.pi - t),
        f u * Complex.exp (-Complex.I * n * (u + t)) =
      Complex.exp (-Complex.I * n * t) *
        ∫ u in (-Real.pi - t)..(Real.pi - t), f u * Complex.exp (-Complex.I * n * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  have hper' :
      Function.Periodic (fun u ↦ f u * Complex.exp (-Complex.I * n * u)) (2 * Real.pi) := by
    intro u; change f (u + 2 * Real.pi) * Complex.exp (-Complex.I * n * (u + 2 * Real.pi : ℝ)) =
      f u * Complex.exp (-Complex.I * n * u); rw [hper u]; congr 1
    have harg : -Complex.I * (n : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * u + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hint := hper'.intervalIntegral_add_eq (-Real.pi - t) (-Real.pi)
  rw [show -Real.pi - t + 2 * Real.pi = Real.pi - t by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hint
  rw [hcomp, hpull, hint]; ring

private lemma trigSum_periodic (A : Finset ℤ) (c : ℤ → ℂ) :
    Function.Periodic (fun (x : ℝ) ↦ ∑ n ∈ A, c n * Complex.exp (Complex.I * n * x))
      (2 * Real.pi) := by
  intro x; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
  have harg : Complex.I * (n : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (n : ℂ) * x + (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma trigSum_contDiff (A : Finset ℤ) (c : ℤ → ℂ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun (x : ℝ) ↦ ∑ n ∈ A, c n * Complex.exp (Complex.I * n * x)) :=
  ContDiff.sum fun _ _ ↦ ContDiff.mul contDiff_const
    (ContDiff.cexp (ContDiff.mul contDiff_const Complex.ofRealCLM.contDiff))

private lemma integral_cexp_mul_cexp_neg (m n : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, Complex.exp (Complex.I * m * x) * Complex.exp (-Complex.I * n * x) =
      if m = n then (2 * (Real.pi : ℂ)) else 0 := by
  have hcoeff := fourierCoeffPi_exp m n; rw [fourierCoeffPi_def] at hcoeff
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  simpa only [one_div, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul, mul_ite, mul_one, mul_zero]
    using congrArg ((2 * (Real.pi : ℂ)) * ·) hcoeff

private lemma fourierCoeffPi_trigSum (A : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    fourierCoeffPi (fun (x : ℝ) ↦ ∑ m ∈ A, c m * Complex.exp (Complex.I * m * x)) n =
      if n ∈ A then c n else 0 := by
  rw [fourierCoeffPi_def]
  have hsum : ∫ x in (-Real.pi)..Real.pi,
        (∑ m ∈ A, c m * Complex.exp (Complex.I * m * x)) * Complex.exp (-Complex.I * n * x) =
      ∑ m ∈ A, c m * ∫ x in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * m * x) * Complex.exp (-Complex.I * n * x) := by
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  rw [hsum, Finset.mul_sum]
  have hterm : ∀ m ∈ A, (1 / (2 * Real.pi : ℂ)) * (c m * ∫ x in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * m * x) * Complex.exp (-Complex.I * n * x)) =
      if m = n then c m else 0 := fun m _ ↦ by
    rw [integral_cexp_mul_cexp_neg m n]
    split_ifs with hmn
    · field_simp [Real.pi_ne_zero]
    · simp
  rw [Finset.sum_congr rfl hterm]; simp [eq_comm]

/-- Trigonometric projection `P_A g(x) = ∑_{n ∈ A} ĝ(n) exp(i n x)` onto a frequency set `A`. -/
@[expose] noncomputable def fourierProj (A : Finset ℤ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ A, fourierCoeffPi g n * Complex.exp (Complex.I * n * x)

/-- Definitional formula for `fourierProj`. -/
theorem fourierProj_def (A : Finset ℤ) (g : ℝ → ℂ) : fourierProj A g =
    fun (x : ℝ) ↦ ∑ n ∈ A, fourierCoeffPi g n * Complex.exp (Complex.I * n * x) := rfl

/-- Pointwise evaluation formula for `fourierProj`. -/
@[simp, grind =]
theorem fourierProj_apply (A : Finset ℤ) (g : ℝ → ℂ) (x : ℝ) :
    fourierProj A g x = ∑ n ∈ A, fourierCoeffPi g n * Complex.exp (Complex.I * n * x) := rfl

/-- `fourierProj A g` is `2π`-periodic. -/
theorem fourierProj_periodic (A : Finset ℤ) (g : ℝ → ℂ) :
    Function.Periodic (fourierProj A g) (2 * Real.pi) := trigSum_periodic A (fourierCoeffPi g)

/-- `fourierProj A g` is smooth (`ContDiff ℝ k`) for any `k : ℕ∞ω`. -/
theorem fourierProj_contDiff (A : Finset ℤ) (g : ℝ → ℂ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fourierProj A g) := trigSum_contDiff A (fourierCoeffPi g) k

/-- `fourierProj A g` is continuous. -/
theorem fourierProj_continuous (A : Finset ℤ) (g : ℝ → ℂ) : Continuous (fourierProj A g) :=
  (fourierProj_contDiff A g 0).continuous

/-- Fourier coefficients of `fourierProj A g` restrict those of `g` to `A`. -/
theorem fourierCoeffPi_fourierProj (A : Finset ℤ) (g : ℝ → ℂ) (n : ℤ) :
    fourierCoeffPi (fourierProj A g) n = if n ∈ A then fourierCoeffPi g n else 0 :=
  fourierCoeffPi_trigSum A (fourierCoeffPi g) n

/-- Squared `L²([-π, π])` norm `∫ x in -π..π, ‖g x‖²`. -/
@[expose] noncomputable def intervalL2Sq (g : ℝ → ℂ) : ℝ := ∫ x in (-Real.pi)..Real.pi, ‖g x‖ ^ 2

/-- Definitional formula for `intervalL2Sq`. -/
theorem intervalL2Sq_def (g : ℝ → ℂ) : intervalL2Sq g = ∫ x in (-Real.pi)..Real.pi, ‖g x‖ ^ 2 := rfl

/-- Nonnegativity of `intervalL2Sq`. -/
theorem intervalL2Sq_nonneg (g : ℝ → ℂ) : 0 ≤ intervalL2Sq g :=
  intervalIntegral.integral_nonneg neg_pi_lt_pi.le fun _ _ ↦ sq_nonneg _

/-- Scalar homogeneity of `intervalL2Sq`. -/
theorem intervalL2Sq_const_mul (c : ℂ) (g : ℝ → ℂ) :
    intervalL2Sq (fun x ↦ c * g x) = ‖c‖ ^ 2 * intervalL2Sq g := by
  simp only [intervalL2Sq_def, norm_mul, mul_pow, intervalIntegral.integral_const_mul]

/-- Parallelogram-style `L²` bound `‖f + g‖_{L²}^2 ≤ 2‖f‖_{L²}^2 + 2‖g‖_{L²}^2`. -/
theorem intervalL2Sq_add_le {f g : ℝ → ℂ}
    (hf : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable (fun x ↦ ‖g x‖ ^ 2) volume (-Real.pi) Real.pi)
    (hfg : IntervalIntegrable (fun x ↦ ‖f x + g x‖ ^ 2) volume (-Real.pi) Real.pi) :
    intervalL2Sq (fun x ↦ f x + g x) ≤ 2 * intervalL2Sq f + 2 * intervalL2Sq g := by
  rw [intervalL2Sq_def, intervalL2Sq_def, intervalL2Sq_def]
  have hsum_int : IntervalIntegrable
      (fun x ↦ 2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2) volume (-Real.pi) Real.pi :=
    (hf.const_mul 2).add (hg.const_mul 2)
  have hle := intervalIntegral.integral_mono_ae neg_pi_lt_pi.le hfg hsum_int
    (Filter.Eventually.of_forall fun x ↦ by
      have := norm_add_le (f x) (g x)
      nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x + g x), norm_nonneg (f x),
        norm_nonneg (g x)])
  rw [intervalIntegral.integral_add (hf.const_mul 2) (hg.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  exact hle

/-- Bounding `intervalL2Sq g` by `2π * M²` when `‖g x‖ ≤ M` on `[-π, π]`. -/
theorem intervalL2Sq_le_two_pi_mul_sup {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : IntervalIntegrable (fun x ↦ ‖g x‖ ^ 2) volume (-Real.pi) Real.pi)
    (hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖g x‖ ≤ M) :
    intervalL2Sq g ≤ 2 * Real.pi * M ^ 2 := by
  rw [intervalL2Sq_def]
  calc ∫ x in (-Real.pi)..Real.pi, ‖g x‖ ^ 2 ≤ ∫ _ in (-Real.pi)..Real.pi, M ^ 2 :=
        intervalIntegral.integral_mono_on neg_pi_lt_pi.le hg intervalIntegrable_const
          fun x hx ↦ by have := hbound x hx; nlinarith [norm_nonneg (g x)]
    _ = 2 * Real.pi * M ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Parseval identity for finite trigonometric polynomials on `[-π, π]`. -/
theorem intervalL2Sq_trigPoly_eq (A : Finset ℤ) (c : ℤ → ℂ) :
    intervalL2Sq (fun (x : ℝ) ↦ ∑ n ∈ A, c n * Complex.exp (Complex.I * n * x)) =
      2 * Real.pi * ∑ n ∈ A, ‖c n‖ ^ 2 := by
  rw [intervalL2Sq_def]; apply Complex.ofReal_injective
  have hnorm : ∀ x : ℝ, ((‖∑ n ∈ A, c n * Complex.exp (Complex.I * n * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ A, ∑ n ∈ A, (c m * star (c n)) *
        (Complex.exp (Complex.I * m * x) * Complex.exp (-Complex.I * n * x)) := fun x ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, Complex.star_def,
      ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul, Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (Complex.I * (n : ℂ) * (x : ℂ)) =
        -Complex.I * (n : ℂ) * (x : ℂ) := by
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
    rw [hconj, ← Complex.star_def]; ring
  rw [← intervalIntegral.integral_ofReal]; simp_rw [hnorm]
  rw [intervalIntegral.integral_finsetSum
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hdouble : ∀ m ∈ A, (∫ x in (-Real.pi)..Real.pi, ∑ n ∈ A, (c m * star (c n)) *
        (Complex.exp (Complex.I * m * x) * Complex.exp (-Complex.I * n * x))) =
      2 * Real.pi * (c m * star (c m)) := fun m hm ↦ by
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hinner : ∀ n ∈ A, (∫ x in (-Real.pi)..Real.pi, (c m * star (c n)) *
          (Complex.exp (Complex.I * m * x) * Complex.exp (-Complex.I * n * x))) =
        if m = n then 2 * Real.pi * (c m * star (c m)) else 0 := fun n _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_cexp_mul_cexp_neg m n]
      split_ifs with hmn <;> simp [hmn]; ring
    rw [Finset.sum_congr rfl hinner]; simp [hm]
  rw [Finset.sum_congr rfl hdouble, ← Finset.mul_sum]; push_cast; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsq := congrArg Complex.ofReal (Complex.normSq_eq_norm_sq (c m))
  rw [Complex.normSq_eq_conj_mul_self, mul_comm, ← Complex.star_def] at hsq; simpa using hsq

private instance period_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Shift invariance of `intervalL2Sq` for `2π`-periodic functions. -/
theorem intervalL2Sq_comp_sub {h : ℝ → ℂ} (hper : Function.Periodic h (2 * Real.pi)) (t : ℝ) :
    intervalL2Sq (fun x ↦ h (x - t)) = intervalL2Sq h := by
  rw [intervalL2Sq_def, intervalL2Sq_def]
  have hcomp : ∫ x in (-Real.pi)..Real.pi, ‖h (x - t)‖ ^ 2 =
      ∫ u in (-Real.pi - t)..(Real.pi - t), ‖h u‖ ^ 2 :=
    intervalIntegral.integral_comp_sub_right (a := -Real.pi) (b := Real.pi)
      (fun u ↦ ‖h u‖ ^ 2) t
  have hper_norm : Function.Periodic (fun u ↦ ‖h u‖ ^ 2) (2 * Real.pi) := fun u ↦ by
    dsimp only; rw [hper u]
  have hint := hper_norm.intervalIntegral_add_eq (-Real.pi - t) (-Real.pi)
  rw [show -Real.pi - t + 2 * Real.pi = Real.pi - t by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hint
  exact hcomp.trans hint

private lemma continuous_memLp_two_Ioc {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} (hu : Continuous u) :
    MemLp u 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
  hu.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
    Set.Ioc_subset_Icc_self 2

/-- Cauchy–Schwarz inequality on `[-π, π]` in terms of `intervalL2Sq`. -/
theorem intervalIntegral_mul_norm_le_sqrt_intervalL2Sq {u v : ℝ → ℂ} (hu : Continuous u)
    (hv : Continuous v) :
    ‖∫ x in (-Real.pi)..Real.pi, u x * v x‖ ≤
      Real.sqrt (intervalL2Sq u) * Real.sqrt (intervalL2Sq v) := by
  have htri : ‖∫ x in (-Real.pi)..Real.pi, u x * v x‖ ≤
      ∫ x in (-Real.pi)..Real.pi, ‖u x‖ * ‖v x‖ := by
    have hle := intervalIntegral.norm_integral_le_integral_norm (a := -Real.pi) (b := Real.pi)
      (μ := volume) (f := fun x ↦ u x * v x) neg_pi_lt_pi.le
    refine hle.trans_eq ?_
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [norm_mul]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (continuous_memLp_two_Ioc hu.norm) (continuous_memLp_two_Ioc hv.norm)
  rw [← intervalIntegral.integral_of_le neg_pi_lt_pi.le,
    ← intervalIntegral.integral_of_le neg_pi_lt_pi.le,
    ← intervalIntegral.integral_of_le neg_pi_lt_pi.le] at hcs
  have hsqrt : ∫ x in (-Real.pi)..Real.pi, ‖u x‖ * ‖v x‖ ≤
      Real.sqrt (intervalL2Sq u * intervalL2Sq v) := by
    rw [intervalL2Sq_def, intervalL2Sq_def]
    exact Real.le_sqrt_of_sq_le hcs
  exact htri.trans (hsqrt.trans_eq (Real.sqrt_mul (intervalL2Sq_nonneg u) _))

/-- Parseval identity (`HasSum`) for continuous functions on `[-π, π]`. -/
theorem hasSum_norm_sq_fourierCoeffPi {g : ℝ → ℂ} (hg : Continuous g) :
    HasSum (fun n : ℤ ↦ ‖fourierCoeffPi g n‖ ^ 2) ((2 * Real.pi)⁻¹ * intervalL2Sq g) := by
  have h := hasSum_sq_fourierCoeffOn neg_pi_lt_pi (continuous_memLp_two_Ioc hg)
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_eq_mul, ← intervalL2Sq_def] at h
  refine h.congr_fun fun n ↦ ?_
  rw [fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi)]

/-- Summability of `‖ĝ(n)‖²` for continuous functions on `[-π, π]`. -/
theorem summable_norm_sq_fourierCoeffPi {g : ℝ → ℂ} (hg : Continuous g) :
    Summable (fun n : ℤ ↦ ‖fourierCoeffPi g n‖ ^ 2) :=
  (hasSum_norm_sq_fourierCoeffPi hg).summable

/-- Parseval `tsum` identity for continuous functions on `[-π, π]`. -/
theorem tsum_norm_sq_fourierCoeffPi_eq {g : ℝ → ℂ} (hg : Continuous g) :
    ∑' n : ℤ, ‖fourierCoeffPi g n‖ ^ 2 = (2 * Real.pi)⁻¹ * intervalL2Sq g :=
  (hasSum_norm_sq_fourierCoeffPi hg).tsum_eq

/-- Bessel inequality: `intervalL2Sq (fourierProj A g) ≤ intervalL2Sq g`. -/
theorem intervalL2Sq_fourierProj_le {g : ℝ → ℂ} (hg : Continuous g) (A : Finset ℤ) :
    intervalL2Sq (fourierProj A g) ≤ intervalL2Sq g := by
  rw [fourierProj_def, intervalL2Sq_trigPoly_eq]
  have hle : ∑ n ∈ A, ‖fourierCoeffPi g n‖ ^ 2 ≤ ∑' n : ℤ, ‖fourierCoeffPi g n‖ ^ 2 :=
    (summable_norm_sq_fourierCoeffPi hg).sum_le_tsum A (fun _ _ ↦ sq_nonneg _)
  rw [tsum_norm_sq_fourierCoeffPi_eq hg] at hle
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc 2 * Real.pi * ∑ n ∈ A, ‖fourierCoeffPi g n‖ ^ 2
      ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * intervalL2Sq g) := by gcongr
    _ = intervalL2Sq g := by field_simp

/-- Exact Parseval tail formula for `intervalL2Sq (g - P_A g)`. -/
theorem intervalL2Sq_sub_fourierProj_eq_tsum {g : ℝ → ℂ} (hg : Continuous g) (A : Finset ℤ) :
    intervalL2Sq (fun x ↦ g x - fourierProj A g x) =
      2 * Real.pi * ∑' n : ℤ, if n ∈ A then 0 else ‖fourierCoeffPi g n‖ ^ 2 := by
  have hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi :=
    hg.intervalIntegrable _ _
  have hp_int : IntervalIntegrable (fourierProj A g) volume (-Real.pi) Real.pi :=
    (fourierProj_continuous A g).intervalIntegrable _ _
  have hcoeff : ∀ n : ℤ,
      ‖fourierCoeffPi (fun x ↦ g x - fourierProj A g x) n‖ ^ 2 =
        if n ∈ A then 0 else ‖fourierCoeffPi g n‖ ^ 2 := fun n ↦ by
    rw [fourierCoeffPi_sub hg_int hp_int, fourierCoeffPi_fourierProj]
    split_ifs
    · rw [sub_self, norm_zero, zero_pow (by decide)]
    · rw [sub_zero]
  have hsub_cont : Continuous (fun x ↦ g x - fourierProj A g x) :=
    hg.sub (fourierProj_continuous A g)
  have htsum := tsum_norm_sq_fourierCoeffPi_eq hsub_cont
  rw [tsum_congr hcoeff] at htsum
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc intervalL2Sq (fun x ↦ g x - fourierProj A g x)
      = 2 * Real.pi * ((2 * Real.pi)⁻¹ * intervalL2Sq (fun x ↦ g x - fourierProj A g x)) := by
        field_simp
    _ = 2 * Real.pi * ∑' n : ℤ, if n ∈ A then 0 else ‖fourierCoeffPi g n‖ ^ 2 := by
        rw [htsum]

private lemma fourierCoeffPi_iteratedDeriv {k : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ k g)
    (hper : Function.Periodic g (2 * Real.pi)) (n : ℤ) :
    fourierCoeffPi (iteratedDeriv k g) n =
      (Complex.I * (n : ℂ)) ^ k * fourierCoeffPi g n := by
  have hderiv := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi) hg hper (-Real.pi) n
    (le_refl k)
  have hI : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have heq1 : fourierCoeffOn (lt_add_of_pos_right (-Real.pi) period_two_pi_pos.out)
      (iteratedDeriv k g) n = fourierCoeffPi (iteratedDeriv k g) n := by
    rw [fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi),
      fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, hI]
  have heq2 : fourierCoeffOn (lt_add_of_pos_right (-Real.pi) period_two_pi_pos.out) g n =
      fourierCoeffPi g n := by
    rw [fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi),
      fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, hI]
  rw [heq1, heq2] at hderiv
  rw [hderiv]
  congr 2
  push_cast
  field_simp [h2pi_c]

/-- Weighted Parseval identity (`HasSum`) for `n ^ (2k) * ‖ĝ(n)‖²` when `g` is `C^k` and
`2π`-periodic. -/
theorem hasSum_pow_two_mul_norm_sq_fourierCoeffPi {k : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ k g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    HasSum (fun n : ℤ ↦ (n : ℝ) ^ (2 * k) * ‖fourierCoeffPi g n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * intervalL2Sq (iteratedDeriv k g)) := by
  have hcont : Continuous (iteratedDeriv k g) :=
    hg.continuous_iteratedDeriv k (by norm_cast : (k : WithTop ℕ∞) ≤ k)
  have h := hasSum_norm_sq_fourierCoeffPi hcont
  refine h.congr_fun fun n ↦ ?_
  rw [fourierCoeffPi_iteratedDeriv hg hper n, norm_mul, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_intCast, mul_pow]
  congr 1
  have hsq : |(n : ℝ)| ^ (2 * k) = (n : ℝ) ^ (2 * k) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  rw [← pow_mul, mul_comm k 2, hsq]

/-- Summability of `n ^ (2k) * ‖ĝ(n)‖²` when `g` is `C^k` and `2π`-periodic. -/
theorem summable_pow_two_mul_norm_sq_fourierCoeffPi {k : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ k g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    Summable (fun n : ℤ ↦ (n : ℝ) ^ (2 * k) * ‖fourierCoeffPi g n‖ ^ 2) :=
  (hasSum_pow_two_mul_norm_sq_fourierCoeffPi hg hper).summable

/-- Sharp `L²` Fourier truncation tail bound `‖g - P_S g‖_{L²}² ≤ C_g (1 / s)^(2k)` for
`2π`-periodic `C^k` functions. -/
theorem intervalL2Sq_sub_fourierProj_le_pow_two_k_of_periodic {k : ℕ} {g : ℝ → ℂ}
    (hg : ContDiff ℝ k g) (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ {s : ℕ}, 2 ≤ s →
      intervalL2Sq (fun x ↦ g x - fourierProj (centeredRange s) g x) ≤
        C_g * ((s : ℝ)⁻¹) ^ (2 * k) := by
  have hcont : Continuous g := hg.continuous
  have hsumm_sob := summable_pow_two_mul_norm_sq_fourierCoeffPi hg hper
  have htsum_sob : ∑' n : ℤ, (n : ℝ) ^ (2 * k) * ‖fourierCoeffPi g n‖ ^ 2 =
      (2 * Real.pi)⁻¹ * intervalL2Sq (iteratedDeriv k g) :=
    (hasSum_pow_two_mul_norm_sq_fourierCoeffPi hg hper).tsum_eq
  refine ⟨2 ^ (2 * k) * intervalL2Sq (iteratedDeriv k g) + 1, by
    have := intervalL2Sq_nonneg (iteratedDeriv k g); positivity, fun {s} hs ↦ ?_⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  rw [intervalL2Sq_sub_fourierProj_eq_tsum hcont (centeredRange s)]
  have hsumm_rem :
      Summable (fun n : ℤ ↦ if n ∈ centeredRange s then 0 else ‖fourierCoeffPi g n‖ ^ 2) :=
    (summable_norm_sq_fourierCoeffPi hcont).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [positivity; exact le_rfl])
  have hbound_n : ∀ n : ℤ,
      (if n ∈ centeredRange s then 0 else ‖fourierCoeffPi g n‖ ^ 2) ≤
        ((2 : ℝ) ^ (2 * k) * ((s : ℝ)⁻¹) ^ (2 * k)) *
          ((n : ℝ) ^ (2 * k) * ‖fourierCoeffPi g n‖ ^ 2) := fun n ↦ by
    have hn2k : 0 ≤ (n : ℝ) ^ (2 * k) := Even.pow_nonneg (even_two_mul k) _
    split_ifs with hn
    · exact mul_nonneg (by positivity) (mul_nonneg hn2k (sq_nonneg _))
    · rw [mem_centeredRange_iff] at hn
      have habs : (s : ℤ) ≤ 2 * |n| := by
        have := abs_nonneg n
        rcases le_or_gt 0 n with hn0 | hn0
        · rw [abs_of_nonneg hn0]; omega
        · rw [abs_of_neg hn0]; omega
      have hs_le : (s : ℝ) ≤ 2 * |(n : ℝ)| := by exact_mod_cast habs
      have hpow_le : (s : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        calc (s : ℝ) ^ (2 * k) ≤ (2 * |(n : ℝ)|) ^ (2 * k) := pow_le_pow_left₀ hs_pos.le hs_le _
          _ = (2 : ℝ) ^ (2 * k) * |(n : ℝ)| ^ (2 * k) := mul_pow _ _ _
          _ = (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
              congr 1; rw [pow_mul, sq_abs, ← pow_mul]
      have hdiv : 1 ≤ ((2 : ℝ) ^ (2 * k) * ((s : ℝ)⁻¹) ^ (2 * k)) * (n : ℝ) ^ (2 * k) := by
        have hs2k : 0 < (s : ℝ) ^ (2 * k) := pow_pos hs_pos _
        calc (1 : ℝ) = (s : ℝ) ^ (2 * k) * ((s : ℝ) ^ (2 * k))⁻¹ := (mul_inv_cancel₀ hs2k.ne').symm
          _ ≤ ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k)) * ((s : ℝ) ^ (2 * k))⁻¹ := by gcongr
          _ = ((2 : ℝ) ^ (2 * k) * ((s : ℝ)⁻¹) ^ (2 * k)) * (n : ℝ) ^ (2 * k) := by
              rw [← inv_pow]; ring
      calc ‖fourierCoeffPi g n‖ ^ 2
          = 1 * ‖fourierCoeffPi g n‖ ^ 2 := (one_mul _).symm
        _ ≤ (((2 : ℝ) ^ (2 * k) * ((s : ℝ)⁻¹) ^ (2 * k)) * (n : ℝ) ^ (2 * k)) *
              ‖fourierCoeffPi g n‖ ^ 2 := by gcongr
        _ = _ := by ring
  have htsum_le := hsumm_rem.tsum_le_tsum hbound_n (hsumm_sob.mul_left _)
  rw [tsum_mul_left, htsum_sob] at htsum_le
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc 2 * Real.pi * ∑' n : ℤ, (if n ∈ centeredRange s then 0 else ‖fourierCoeffPi g n‖ ^ 2)
      ≤ 2 * Real.pi * ((2 ^ (2 * k) * ((s : ℝ)⁻¹) ^ (2 * k)) *
          ((2 * Real.pi)⁻¹ * intervalL2Sq (iteratedDeriv k g))) := by gcongr
    _ = (2 ^ (2 * k) * intervalL2Sq (iteratedDeriv k g)) * ((s : ℝ)⁻¹) ^ (2 * k) := by
        field_simp
    _ ≤ (2 ^ (2 * k) * intervalL2Sq (iteratedDeriv k g) + 1) * ((s : ℝ)⁻¹) ^ (2 * k) := by
        gcongr; linarith

/-- Frequency window `{m : ℤ | 2 * |m - n| < β}` centered at `n`. -/
@[expose] def fourierWindow (β : ℕ) (n : ℤ) : Finset ℤ :=
  (Finset.Icc (n - (β : ℤ)) (n + (β : ℤ))).filter fun m ↦ 2 * |m - n| < (β : ℤ)

/-- Definitional formula for `fourierWindow`. -/
theorem fourierWindow_def (β : ℕ) (n : ℤ) : fourierWindow β n =
    (Finset.Icc (n - (β : ℤ)) (n + (β : ℤ))).filter fun m ↦ 2 * |m - n| < (β : ℤ) := rfl

/-- Membership characterization for `fourierWindow`. -/
@[simp, grind =] theorem mem_fourierWindow_iff {β : ℕ} {n m : ℤ} :
    m ∈ fourierWindow β n ↔ 2 * |m - n| < (β : ℤ) := by
  rw [fourierWindow_def, Finset.mem_filter, Finset.mem_Icc]; refine ⟨And.right, fun h ↦ ?_⟩
  have habs : |m - n| ≤ (β : ℤ) := by have := abs_nonneg (m - n); omega
  rw [abs_le] at habs; exact ⟨by omega, h⟩

/-- For `1 ≤ β`, the center `n` belongs to `fourierWindow β n`. -/
theorem self_mem_fourierWindow {β : ℕ} (hβ : 1 ≤ β) (n : ℤ) : n ∈ fourierWindow β n := by
  rw [mem_fourierWindow_iff, sub_self, abs_zero]; omega

/-- For `1 ≤ β`, `fourierWindow β n` is nonempty. -/
theorem fourierWindow_nonempty {β : ℕ} (hβ : 1 ≤ β) (n : ℤ) : (fourierWindow β n).Nonempty :=
  ⟨n, self_mem_fourierWindow hβ n⟩

/-- Local window supremum `D_n = max_{|m - n| < β / 2} |f̂(m)|`. -/
@[expose] noncomputable def fourierDecaySup (β : ℕ) (f : ℝ → ℂ) (n : ℤ) : ℝ :=
  (((fourierWindow β n).sup fun m ↦ ‖fourierCoeffPi f m‖₊ : NNReal) : ℝ)

/-- Definitional formula for `fourierDecaySup`. -/
theorem fourierDecaySup_def (β : ℕ) (f : ℝ → ℂ) (n : ℤ) : fourierDecaySup β f n =
    (((fourierWindow β n).sup fun m ↦ ‖fourierCoeffPi f m‖₊ : NNReal) : ℝ) := rfl

/-- Nonnegativity of `fourierDecaySup`. -/
theorem fourierDecaySup_nonneg (β : ℕ) (f : ℝ → ℂ) (n : ℤ) : 0 ≤ fourierDecaySup β f n :=
  NNReal.coe_nonneg _

/-- Any Fourier coefficient in `fourierWindow β n` is bounded by `fourierDecaySup β f n`. -/
theorem norm_fourierCoeffPi_le_fourierDecaySup {β : ℕ} {f : ℝ → ℂ} {n m : ℤ}
    (hm : m ∈ fourierWindow β n) : ‖fourierCoeffPi f m‖ ≤ fourierDecaySup β f n := by
  rw [fourierDecaySup_def]; exact_mod_cast Finset.le_sup (f := fun k ↦ ‖fourierCoeffPi f k‖₊) hm

/-- When `1 ≤ β`, `fourierDecaySup β f n` is attained at some frequency in `fourierWindow β n`. -/
theorem exists_mem_fourierWindow_eq_fourierDecaySup {β : ℕ} (hβ : 1 ≤ β) (f : ℝ → ℂ) (n : ℤ) :
    ∃ m ∈ fourierWindow β n, ‖fourierCoeffPi f m‖ = fourierDecaySup β f n := by
  obtain ⟨m, hm, hsup⟩ :=
    Finset.exists_mem_eq_sup' (fourierWindow_nonempty hβ n) (fun k ↦ ‖fourierCoeffPi f k‖₊)
  refine ⟨m, hm, ?_⟩; rw [fourierDecaySup_def, Finset.sup'_eq_sup] at *
  simpa using (show (‖fourierCoeffPi f m‖₊ : ℝ) =
    (((fourierWindow β n).sup fun k ↦ ‖fourierCoeffPi f k‖₊ : NNReal) : ℝ) from
      by exact_mod_cast hsup.symm)

/-- `β`-Fourier decay property: `1 ≤ β` and `D_n ≥ D_{n'}` whenever `|n| ≤ |n'|`. -/
@[expose] def hasFourierDecay (β : ℕ) (f : ℝ → ℂ) : Prop :=
  1 ≤ β ∧ ∀ n n' : ℤ, |n| ≤ |n'| → fourierDecaySup β f n' ≤ fourierDecaySup β f n

/-- Definitional characterization of `hasFourierDecay`. -/
theorem hasFourierDecay_iff (β : ℕ) (f : ℝ → ℂ) : hasFourierDecay β f ↔
    1 ≤ β ∧ ∀ n n' : ℤ, |n| ≤ |n'| → fourierDecaySup β f n' ≤ fourierDecaySup β f n := Iff.rfl

/-- Under `hasFourierDecay β f` and `|a| ≤ |n|`, `fourierWindow β a` contains a frequency `m`
with `|f̂(n)| ≤ |f̂(m)|`. -/
theorem exists_mem_fourierWindow_ge_of_hasFourierDecay {β : ℕ} {f : ℝ → ℂ}
    (hf : hasFourierDecay β f) {a n : ℤ} (han : |a| ≤ |n|) :
    ∃ m ∈ fourierWindow β a, ‖fourierCoeffPi f n‖ ≤ ‖fourierCoeffPi f m‖ := by
  obtain ⟨hβ, hdec⟩ := (hasFourierDecay_iff β f).mp hf
  obtain ⟨m, hm, heq⟩ := exists_mem_fourierWindow_eq_fourierDecaySup hβ f a
  exact ⟨m, hm, (norm_fourierCoeffPi_le_fourierDecaySup (self_mem_fourierWindow hβ n)).trans
    ((hdec a n han).trans heq.symm.le)⟩

/-- Trigonometric polynomial mask `m̃(x) = ∑_{p ∈ [ρ + 1]_c} c p * exp(i p x)`. -/
@[expose] noncomputable def trigPolyMask (c : ℤ → ℂ) (ρ : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ centeredRange (ρ + 1), c p * Complex.exp (Complex.I * p * x)

/-- Definitional formula for `trigPolyMask`. -/
theorem trigPolyMask_def (c : ℤ → ℂ) (ρ : ℕ) : trigPolyMask c ρ =
    fun (x : ℝ) ↦ ∑ p ∈ centeredRange (ρ + 1), c p * Complex.exp (Complex.I * p * x) := rfl

/-- Pointwise evaluation formula for `trigPolyMask`. -/
@[simp, grind =] theorem trigPolyMask_apply (c : ℤ → ℂ) (ρ : ℕ) (x : ℝ) : trigPolyMask c ρ x =
    ∑ p ∈ centeredRange (ρ + 1), c p * Complex.exp (Complex.I * p * x) := rfl

/-- `trigPolyMask` is `2π`-periodic. -/
theorem trigPolyMask_periodic (c : ℤ → ℂ) (ρ : ℕ) :
    Function.Periodic (trigPolyMask c ρ) (2 * Real.pi) := trigSum_periodic (centeredRange (ρ + 1)) c

/-- `trigPolyMask` is smooth (`ContDiff ℝ k`) for any `k : ℕ∞ω`. -/
theorem trigPolyMask_contDiff (c : ℤ → ℂ) (ρ : ℕ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (trigPolyMask c ρ) := trigSum_contDiff (centeredRange (ρ + 1)) c k

/-- Fourier coefficients of `trigPolyMask c ρ`. -/
theorem fourierCoeffPi_trigPolyMask (c : ℤ → ℂ) (ρ : ℕ) (n : ℤ) :
    fourierCoeffPi (trigPolyMask c ρ) n = if n ∈ centeredRange (ρ + 1) then c n else 0 :=
  fourierCoeffPi_trigSum (centeredRange (ρ + 1)) c n

/-- `2π`-periodization `m(x) = ∑' n : ℤ, m̃(x + 2π n)` of a compactly supported mask `m̃`. -/
@[expose] noncomputable def periodizeMask (m_tilde : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, m_tilde (x + 2 * Real.pi * n)

/-- Definitional formula for `periodizeMask`. -/
theorem periodizeMask_def (m_tilde : ℝ → ℂ) :
    periodizeMask m_tilde = fun x ↦ ∑' n : ℤ, m_tilde (x + 2 * Real.pi * n) := rfl

/-- Pointwise evaluation formula for `periodizeMask`. -/
theorem periodizeMask_apply (m_tilde : ℝ → ℂ) (x : ℝ) :
    periodizeMask m_tilde x = ∑' n : ℤ, m_tilde (x + 2 * Real.pi * n) := rfl

private lemma periodizeMask_finite_support {m_tilde : ℝ → ℂ} {b : ℝ}
    (hsupp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (x₀ : ℝ) :
    ∃ s : Finset ℤ, ∀ x ∈ Set.Ioo (x₀ - 1) (x₀ + 1), ∀ n : ℤ,
      n ∉ s → m_tilde (x + 2 * Real.pi * n) = 0 := by
  let B : ℤ := ⌈(|b| + |x₀| + 1) / (2 * Real.pi)⌉ + 1
  refine ⟨Finset.Icc (-B) B, fun x hx n hn ↦ ?_⟩; by_contra hne
  have hmem := hsupp hne; rw [Set.mem_Ioo] at hx hmem; have hpi : 0 < 2 * Real.pi := by positivity
  have habs_x : |x| < |x₀| + 1 :=
    abs_lt.mpr ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
  have habs_sum : |x + 2 * Real.pi * n| < |b| :=
    abs_lt.mpr ⟨by linarith [neg_le_neg (le_abs_self b)], by linarith [le_abs_self b]⟩
  have h2pin : 2 * Real.pi * |(n : ℝ)| < |b| + |x₀| + 1 := by
    rw [show 2 * Real.pi * |(n : ℝ)| = |(x + 2 * Real.pi * n) - x| by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hpi]]
    exact (abs_sub_le (x + 2 * Real.pi * n) 0 x).trans_lt
      (by simp only [sub_zero, zero_sub, abs_neg]; linarith)
  have hn_lt : |(n : ℝ)| < (B : ℝ) := by
    have := (lt_div_iff₀' hpi).mpr h2pin; have := Int.le_ceil ((|b| + |x₀| + 1) / (2 * Real.pi))
    have : (B : ℝ) = (⌈(|b| + |x₀| + 1) / (2 * Real.pi)⌉ : ℝ) + 1 := by simp [B]
    linarith
  have hn_int : |n| < B := by exact_mod_cast hn_lt
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn; rw [abs_lt] at hn_int; omega

/-- `periodizeMask m_tilde` is `2π`-periodic. -/
theorem periodizeMask_periodic (m_tilde : ℝ → ℂ) :
    Function.Periodic (periodizeMask m_tilde) (2 * Real.pi) := by
  intro x; rw [periodizeMask_apply, periodizeMask_apply]
  have hshift : (fun n : ℤ ↦ m_tilde ((x + 2 * Real.pi) + 2 * Real.pi * n)) =
      fun n : ℤ ↦ m_tilde (x + 2 * Real.pi * ((Equiv.addRight (1 : ℤ) n : ℤ) : ℝ)) := by
    ext n; congr 1; simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]; ring
  rw [hshift]; exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n ↦ m_tilde (x + 2 * Real.pi * n))

/-- If `support m_tilde ⊆ (-b, b)` and `|x| < 2π - b`, then `periodizeMask m_tilde x = m_tilde x`.
-/
theorem periodizeMask_eq_self_of_abs_lt {m_tilde : ℝ → ℂ} {b : ℝ}
    (hsupp : Function.support m_tilde ⊆ Set.Ioo (-b) b) {x : ℝ}
    (hx : |x| < 2 * Real.pi - b) : periodizeMask m_tilde x = m_tilde x := by
  rw [periodizeMask_apply]
  calc ∑' n : ℤ, m_tilde (x + 2 * Real.pi * n) = m_tilde (x + 2 * Real.pi * (0 : ℤ)) := by
        refine tsum_eq_single (0 : ℤ) fun n hn ↦ ?_; by_contra hne
        have hmem := hsupp hne; rw [Set.mem_Ioo] at hmem; rw [abs_lt] at hx
        rcases lt_or_gt_of_ne hn with hneg | hpos
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
          nlinarith [Real.pi_pos]
    _ = m_tilde x := by simp

/-- If `support m_tilde ⊆ (-b, b)` with `b ≤ π`, then `periodizeMask m_tilde` agrees with `m_tilde`
everywhere on `[-π, π]`. -/
theorem periodizeMask_eq_self_on_Icc {m_tilde : ℝ → ℂ} {b : ℝ} (hb : b ≤ Real.pi)
    (hsupp : Function.support m_tilde ⊆ Set.Ioo (-b) b) {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) : periodizeMask m_tilde x = m_tilde x := by
  by_cases hlt : |x| < 2 * Real.pi - b
  · exact periodizeMask_eq_self_of_abs_lt hsupp hlt
  · rw [Set.mem_Icc] at hx; have hpi : |x| ≤ Real.pi := abs_le.mpr hx
    have hb_eq : b = Real.pi := by linarith
    have hx_eq : |x| = Real.pi := by linarith
    rw [periodizeMask_apply]
    have hzero : ∀ n : ℤ, m_tilde (x + 2 * Real.pi * n) = 0 := fun n ↦ by
      by_contra hne; have hmem := hsupp hne; rw [Set.mem_Ioo, hb_eq] at hmem
      rcases (abs_eq Real.pi_pos.le).mp hx_eq with rfl | rfl
      · have : (-2 : ℤ) < n := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-2 : ℝ) < n)
        have : n < (0 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (n : ℝ) < 0)
        obtain rfl : n = -1 := by omega
        norm_num at hmem; linarith
      · have : (0 : ℤ) < n := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < n)
        have : n < (2 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (n : ℝ) < 2)
        obtain rfl : n = 1 := by omega
        norm_num at hmem; linarith
    simp [hzero, show m_tilde x = 0 by simpa using hzero 0]

/-- Smoothness (`ContDiff ℝ k`) of `periodizeMask m_tilde` when `m_tilde` is `ContDiff ℝ k` and
compactly supported in `(-b, b)`. -/
theorem periodizeMask_contDiff {m_tilde : ℝ → ℂ} {b : ℝ} {k : WithTop ℕ∞}
    (hm : ContDiff ℝ k m_tilde) (hsupp : Function.support m_tilde ⊆ Set.Ioo (-b) b) :
    ContDiff ℝ k (periodizeMask m_tilde) := by
  rw [contDiff_iff_contDiffAt]; intro x₀; obtain ⟨s, hs⟩ := periodizeMask_finite_support hsupp x₀
  have hsum_cd : ContDiff ℝ k (fun x : ℝ ↦ ∑ n ∈ s, m_tilde (x + 2 * Real.pi * n)) :=
    ContDiff.sum fun _ _ ↦ hm.comp (contDiff_id.add contDiff_const)
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  refine hsum_cd.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx₀] with x hx
  rw [periodizeMask_apply]; exact tsum_eq_sum (hs x hx)

end Papers.arxiv_2106_02517
