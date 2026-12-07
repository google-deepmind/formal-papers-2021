module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Chen, Hau-Tieng Wu, "Disentangling
   modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from
   theory to application", arXiv:2112.01857 (v2), https://arxiv.org/abs/2112.01857, DOI:
   https://doi.org/10.1016/j.acha.2022.08.004. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01857.ChirpletTransform
public import Papers.arxiv_2112_01857.IntrinsicChirpTypeSecondDeriv
public import Papers.arxiv_2112_01857.SctAlgorithm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence and Counterexample Analysis for Synchrosqueezed Chirplet Transforms

This module formalizes Gaussian window decay admissibility (Remark 2), the unconditional
intermediate reassignment bounds of Appendix Lemmas 5 and 6, uniform single-component (`K = 1`)
convergence (`maintheorem_single_component`), non-vacuity for crossover instantaneous frequencies,
and a constructive counterexample refuting literal Theorem 1 (`\label{maintheorem}`) for
multi-component signals (`K ≥ 2`) in the coupled limit `√Δ = ε⁻¹` under standard Lean axioms.

## Main declarations

* `ictWindowChirpTransform_gaussian_eq_chirpletTransform`,
  `norm_ictWindowChirpTransform_gaussian_zero`, `norm_ictWindowChirpTransform_gaussian_one`,
  `ictWindowChirpTransform_gaussian_two`, `norm_ictWindowChirpTransform_gaussian_two_le`,
  `exists_hasWindowDecay_gaussianWindow`: Remark 2 (`arxiv.tex:584-603`).
* `ictMulXSchwartz_one_eq_mulXSchwartz`, `norm_chirpRateReassign_sub_iteratedDeriv_two_le`,
  `norm_freqReassign_sub_deriv_le`: unconditional Appendix Lemmas 5 and 6 (`arxiv.tex:1411-1462`).
* `maintheorem_single_component`, `exists_single_component_ict_nonvacuous`: sound `K = 1`
  convergence and non-vacuity.
* `exists_crossover_wellSeparatedICTSuperposition_and_window`,
  `max_supNorm_deriv_phi_ge_of_wellSeparated`, `not_exists_small_eps_of_two_comp`,
  `maintheorem_disproof`: crossover non-vacuity, failure of the proof's `ε` condition for
  `K ≥ 2`, and literal disproof of Theorem 1 (`arxiv.tex:568-581`).

## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Section 3.1
  (`arxiv.tex:568-603`) and Appendix A.2 (`arxiv.tex:1271-1275`, `1411-1462`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex Filter MeasureTheory SchwartzMap Topology
open scoped Real

/-! ### Equivalence of `ictMulXSchwartz` and `mulXSchwartz` -/

/-- The monomial multiplier `ictMulXSchwartz` agrees identically with `mulXSchwartz`. -/
theorem ictMulXSchwartz_eq_mulXSchwartz (n : ℕ) (g : 𝓢(ℝ, ℂ)) :
    ictMulXSchwartz n g = mulXSchwartz n g := by
  ext x; simp [ictMulXSchwartz_apply, mulXSchwartz_apply]

/-- For `n = 1`, `ictMulXSchwartz 1 g` equals `mulXSchwartz 1 g`. -/
theorem ictMulXSchwartz_one_eq_mulXSchwartz (g : 𝓢(ℝ, ℂ)) :
    ictMulXSchwartz 1 g = mulXSchwartz 1 g := ictMulXSchwartz_eq_mulXSchwartz 1 g

/-! ### Remark 2: Gaussian window satisfies `HasWindowDecay` -/

private theorem star_mulXSchwartz_gaussian (n : ℕ) (x : ℝ) :
    star (mulXSchwartz n (gaussianWindow one_pos) x) =
      mulXSchwartz n (gaussianWindow one_pos) x := by
  rw [mulXSchwartz_apply, gaussianWindow_apply,
    show (-Real.pi * (1 : ℝ) * (x : ℂ) ^ 2 : ℂ) = ((-Real.pi * x ^ 2 : ℝ) : ℂ) by
      push_cast; ring,
    star_mul, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal, map_pow,
    Complex.conj_ofReal]; ring

/-- Relation between the 2D chirp-Fourier transform `ictWindowChirpTransform` of `x^n g₀` (for the
standard Gaussian `g₀(x) = exp(-π x²)`) and the chirplet transform of the trivial linear chirp `1`
at `t = 0`. -/
theorem ictWindowChirpTransform_gaussian_eq_chirpletTransform (n : ℕ) (ξ lam : ℝ) :
    ictWindowChirpTransform (ictMulXSchwartz n (gaussianWindow one_pos)) ξ lam =
      chirpletTransform (hasTemperateGrowth_linearChirp 0 0).toTemperedDistribution
        (mulXSchwartz n (gaussianWindow one_pos)) 0 ξ lam := by
  rw [ictWindowChirpTransform_def, ictMulXSchwartz_eq_mulXSchwartz,
    chirpletTransform_hasTemperateGrowth_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [linearChirp_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
    Complex.exp_zero, one_mul, sub_zero, star_mulXSchwartz_gaussian]

private theorem one_add_I_mul_ne_zero (lam : ℝ) : (1 : ℂ) + Complex.I * lam ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h; simp at hre

private theorem norm_one_add_I_mul (lam : ℝ) :
    ‖(1 : ℂ) + Complex.I * lam‖ = Real.sqrt (1 + lam ^ 2) := by
  have hsq : ‖(1 : ℂ) + Complex.I * lam‖ ^ 2 = 1 + lam ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, one_mul, zero_add]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem ictMulXSchwartz_zero_eq (g : 𝓢(ℝ, ℂ)) : ictMulXSchwartz 0 g = g := by
  ext x; simp [ictMulXSchwartz_apply]

private theorem mulXSchwartz_zero_eq (g : 𝓢(ℝ, ℂ)) : mulXSchwartz 0 g = g := by
  ext x; simp [mulXSchwartz_apply]

private theorem ictWindowChirpTransform_gaussian_zero_eq (ξ lam : ℝ) :
    ictWindowChirpTransform (gaussianWindow one_pos) ξ lam =
      (Real.pi / (Real.pi * ((1 : ℂ) + Complex.I * lam))) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / ((1 : ℂ) + Complex.I * lam)) := by
  have heq := ictWindowChirpTransform_gaussian_eq_chirpletTransform 0 ξ lam
  rw [ictMulXSchwartz_zero_eq, mulXSchwartz_zero_eq,
    chirpletTransform_linearChirp_gaussian one_pos 0 0 0 ξ lam] at heq
  simpa using heq

/-- Exact magnitude of `w̌(ξ, λ)` for the Gaussian window `g₀(x) = exp(-π x²)` (`Remark 2`,
`arxiv.tex:589`). -/
theorem norm_ictWindowChirpTransform_gaussian_zero (ξ lam : ℝ) :
    ‖ictWindowChirpTransform (ictMulXSchwartz 0 (gaussianWindow one_pos)) ξ lam‖ =
      (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) := by
  rw [ictWindowChirpTransform_gaussian_eq_chirpletTransform, mulXSchwartz_zero_eq,
    norm_chirpletTransform_linearChirp_gaussian one_pos 0 0 0 ξ lam]
  simp

private theorem hasDerivAt_gaussian_xi_exp (z : ℂ) (ξ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (-Real.pi * (u : ℂ) ^ 2 / z))
      ((-2 * Real.pi * (ξ : ℂ) / z) * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z)) ξ := by
  have harg : HasDerivAt (fun u : ℝ ↦ -Real.pi * (u : ℂ) ^ 2 / z)
      (-2 * Real.pi * (ξ : ℂ) / z) ξ := by
    convert ((((hasDerivAt_id ξ).ofReal_comp).pow 2).const_mul (-Real.pi : ℂ)).div_const z
      using 1
    · dsimp
    · dsimp; norm_num; ring
  convert harg.cexp using 1; ring

/-- Exact closed-form formula for `w̌₁(ξ, λ) = \widecheck{(x g₀)}(ξ, λ)` (`Remark 2`,
`arxiv.tex:591-594`). -/
theorem ictWindowChirpTransform_gaussian_one (ξ lam : ℝ) :
    ictWindowChirpTransform (ictMulXSchwartz 1 (gaussianWindow one_pos)) ξ lam =
      (-Complex.I * (ξ : ℂ) / ((1 : ℂ) + Complex.I * lam)) *
        ictWindowChirpTransform (gaussianWindow one_pos) ξ lam := by
  let f₀ := (hasTemperateGrowth_linearChirp 0 0).toTemperedDistribution
  let g₀ := gaussianWindow one_pos
  let z : ℂ := (1 : ℂ) + Complex.I * lam
  let c : ℂ := (Real.pi / (Real.pi * z)) ^ (1 / 2 : ℂ)
  have hd1 := hasDerivAt_chirpletTransform_xi f₀ g₀ 0 ξ lam
  have hfun : (fun u : ℝ ↦ chirpletTransform f₀ g₀ 0 u lam) =
      fun u : ℝ ↦ c * Complex.exp (-Real.pi * (u : ℂ) ^ 2 / z) := by
    ext u
    have heq := ictWindowChirpTransform_gaussian_eq_chirpletTransform 0 u lam
    rw [ictMulXSchwartz_zero_eq, mulXSchwartz_zero_eq] at heq
    exact heq.symm.trans (ictWindowChirpTransform_gaussian_zero_eq u lam)
  have hd2 : HasDerivAt (fun u : ℝ ↦ chirpletTransform f₀ g₀ 0 u lam)
      (c * ((-2 * Real.pi * (ξ : ℂ) / z) * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z))) ξ := by
    rw [hfun]; exact (hasDerivAt_gaussian_xi_exp z ξ).const_mul c
  have hpi_i : (-2 * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [ictWindowChirpTransform_gaussian_eq_chirpletTransform,
    ictWindowChirpTransform_gaussian_zero_eq]
  apply mul_left_cancel₀ hpi_i
  rw [hd1.unique hd2,
    show c * ((-2 * Real.pi * (ξ : ℂ) / z) * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z)) =
      (-2 * Real.pi * (-Complex.I ^ 2) * (ξ : ℂ) / z) *
          (c * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z)) by rw [Complex.I_sq]; ring]; ring

/-- Exact magnitude of `w̌₁(ξ, λ)` for the Gaussian window (`Remark 2`, `arxiv.tex:595`). -/
theorem norm_ictWindowChirpTransform_gaussian_one (ξ lam : ℝ) :
    ‖ictWindowChirpTransform (ictMulXSchwartz 1 (gaussianWindow one_pos)) ξ lam‖ =
      |ξ| / (1 + lam ^ 2) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) := by
  rw [ictWindowChirpTransform_gaussian_one, norm_mul, ← ictMulXSchwartz_zero_eq (gaussianWindow _),
    norm_ictWindowChirpTransform_gaussian_zero, norm_div, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, norm_one_add_I_mul]
  have hpos : 0 < 1 + lam ^ 2 := by positivity
  have hden : Real.sqrt (1 + lam ^ 2) * ((1 + lam ^ 2) ^ (1 / 4 : ℝ)) =
      (1 + lam ^ 2) ^ (3 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]; norm_num
  rw [Real.rpow_neg hpos.le, ← one_div, ← hden]; ring

/-- Exact closed-form formula for `w̌₂(ξ, λ) = \widecheck{(x² g₀)}(ξ, λ)` (`Remark 2`,
correcting the `-2π ξ / (1 + i λ)` typo in `arxiv.tex:601` to `-2π / (1 + i λ)`). -/
theorem ictWindowChirpTransform_gaussian_two (ξ lam : ℝ) :
    ictWindowChirpTransform (ictMulXSchwartz 2 (gaussianWindow one_pos)) ξ lam =
      (-1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 / ((1 : ℂ) + Complex.I * lam) ^ 2 -
          2 * (Real.pi : ℂ) / ((1 : ℂ) + Complex.I * lam)) *
        ictWindowChirpTransform (gaussianWindow one_pos) ξ lam := by
  let f₀ := (hasTemperateGrowth_linearChirp 0 0).toTemperedDistribution
  let g₀ := gaussianWindow one_pos
  let z : ℂ := (1 : ℂ) + Complex.I * lam
  let c : ℂ := (Real.pi / (Real.pi * z)) ^ (1 / 2 : ℂ)
  have hz : z ≠ 0 := one_add_I_mul_ne_zero lam
  have hm2 : mulXSchwartz 1 (mulXSchwartz 1 g₀) = mulXSchwartz 2 g₀ := by
    ext x; simp [mulXSchwartz_apply, sq, mul_assoc]
  have hd1 := hasDerivAt_chirpletTransform_xi f₀ (mulXSchwartz 1 g₀) 0 ξ lam; rw [hm2] at hd1
  have hfun : (fun u : ℝ ↦ chirpletTransform f₀ (mulXSchwartz 1 g₀) 0 u lam) =
      fun u : ℝ ↦ (-Complex.I / z * (u : ℂ)) * (c * Complex.exp (-Real.pi * (u : ℂ) ^ 2 / z)) := by
    ext u
    have heq := ictWindowChirpTransform_gaussian_one u lam
    rw [ictWindowChirpTransform_gaussian_zero_eq] at heq
    convert (ictWindowChirpTransform_gaussian_eq_chirpletTransform 1 u lam).symm.trans heq using 1
    ring
  have hd_pref : HasDerivAt (fun u : ℝ ↦ -Complex.I / z * (u : ℂ)) (-Complex.I / z) ξ := by
    simpa using (((hasDerivAt_id ξ).ofReal_comp).const_mul (-Complex.I / z))
  have hd2 : HasDerivAt (fun u : ℝ ↦ chirpletTransform f₀ (mulXSchwartz 1 g₀) 0 u lam)
      ((-Complex.I / z) * (c * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z)) +
        (-Complex.I / z * (ξ : ℂ)) *
          (c * ((-2 * Real.pi * (ξ : ℂ) / z) * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z)))) ξ := by
    rw [hfun]; exact hd_pref.mul ((hasDerivAt_gaussian_xi_exp z ξ).const_mul c)
  have hpi_i : (-2 * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have halg : -Complex.I / z + (-Complex.I / z * (ξ : ℂ)) * (-2 * Real.pi * (ξ : ℂ) / z) =
      -2 * Real.pi * Complex.I * ((-1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 / z ^ 2 - 2 * (Real.pi : ℂ) / z)) := by
    field_simp [hz, hpi_ne]; ring_nf
  rw [ictWindowChirpTransform_gaussian_eq_chirpletTransform,
    ictWindowChirpTransform_gaussian_zero_eq]
  apply mul_left_cancel₀ hpi_i
  rw [hd1.unique hd2,
    show (-Complex.I / z) * (c * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z)) +
        (-Complex.I / z * (ξ : ℂ)) *
          (c * ((-2 * Real.pi * (ξ : ℂ) / z) * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z))) =
      (-Complex.I / z + (-Complex.I / z * (ξ : ℂ)) * (-2 * Real.pi * (ξ : ℂ) / z)) *
        (c * Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z)) by ring, halg]; ring

/-- Magnitude upper bound for `w̌₂(ξ, λ)` with the Gaussian window (`Remark 2`, `arxiv.tex:602`). -/
theorem norm_ictWindowChirpTransform_gaussian_two_le (ξ lam : ℝ) :
    ‖ictWindowChirpTransform (ictMulXSchwartz 2 (gaussianWindow one_pos)) ξ lam‖ ≤
      (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) *
        (ξ ^ 2 / (1 + lam ^ 2) + 1 / (2 * Real.pi * Real.sqrt (1 + lam ^ 2))) *
        Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) := by
  rw [ictWindowChirpTransform_gaussian_two, norm_mul, norm_mul,
    ← ictMulXSchwartz_zero_eq (gaussianWindow _), norm_ictWindowChirpTransform_gaussian_zero]
  have hfac1 : ‖(-1 / (4 * (Real.pi : ℂ) ^ 2))‖ = 1 / (4 * Real.pi ^ 2) := by
    rw [show (-1 / (4 * (Real.pi : ℂ) ^ 2) : ℂ) = ((-1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_of_pos (by positivity)]
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hfac2 : ‖4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 / ((1 : ℂ) + Complex.I * lam) ^ 2 -
      2 * (Real.pi : ℂ) / ((1 : ℂ) + Complex.I * lam)‖ ≤
      4 * Real.pi ^ 2 * ξ ^ 2 / (1 + lam ^ 2) + 2 * Real.pi / Real.sqrt (1 + lam ^ 2) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_ofNat, hpi,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_one_add_I_mul,
        Real.sq_sqrt (by positivity)]
    · rw [norm_div, norm_mul, Complex.norm_ofNat, hpi, norm_one_add_I_mul]
  calc _ ≤ (1 / (4 * Real.pi ^ 2)) *
          (4 * Real.pi ^ 2 * ξ ^ 2 / (1 + lam ^ 2) + 2 * Real.pi / Real.sqrt (1 + lam ^ 2)) *
          ((1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2))) := by
        rw [hfac1]; gcongr
    _ = _ := by field_simp [Real.pi_ne_zero]; ring

private theorem pow_mul_exp_neg_two_pi_sq_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ k * Real.exp (-2 * Real.pi * y ^ 2) ≤
      1 + ((Nat.factorial ((k + 1) / 2) : ℝ) / (2 * Real.pi) ^ ((k + 1) / 2)) := by
  let m : ℕ := (k + 1) / 2
  have hpow_le : y ^ k ≤ 1 + y ^ (2 * m) := by
    rcases le_total y 1 with hy1 | hy1
    · exact (pow_le_one₀ hy hy1).trans (by linarith [pow_nonneg hy (2 * m)])
    · exact (pow_le_pow_right₀ hy1 (by omega : k ≤ 2 * m)).trans (by linarith)
  have hfact := Real.pow_div_factorial_le_exp (x := 2 * Real.pi * y ^ 2) (by positivity) m
  have hexp_pos : 0 < Real.exp (2 * Real.pi * y ^ 2) := Real.exp_pos _
  have hterm : y ^ (2 * m) * Real.exp (-2 * Real.pi * y ^ 2) ≤
      (Nat.factorial m : ℝ) / (2 * Real.pi) ^ m := by
    rw [show Real.exp (-2 * Real.pi * y ^ 2) = (Real.exp (2 * Real.pi * y ^ 2))⁻¹ by
      rw [← Real.exp_neg]; ring_nf, pow_mul, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    calc (y ^ 2) ^ m = (2 * Real.pi * y ^ 2) ^ m / (2 * Real.pi) ^ m := by
          field_simp [Real.pi_ne_zero]; rw [mul_pow]; ring
      _ ≤ ((Nat.factorial m : ℝ) * Real.exp (2 * Real.pi * y ^ 2)) / (2 * Real.pi) ^ m := by
          gcongr; exact (div_le_iff₀' (by positivity)).mp hfact
      _ = (Nat.factorial m : ℝ) / (2 * Real.pi) ^ m * Real.exp (2 * Real.pi * y ^ 2) := by ring
  have hexp1 : Real.exp (-2 * Real.pi * y ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, sq_nonneg y]
  have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-2 * Real.pi * y ^ 2)).le
  rw [add_mul, one_mul] at hmul; linarith [hexp1, hterm]

private theorem abs_add_abs_pos_of_ne {ξ lam : ℝ} (hne : (ξ, lam) ≠ (0, 0)) :
    0 < |ξ| + |lam| := by
  by_contra h; push Not at h
  exact hne (Prod.ext (abs_nonpos_iff.mp (by linarith [abs_nonneg ξ, abs_nonneg lam]))
    (abs_nonpos_iff.mp (by linarith [abs_nonneg ξ, abs_nonneg lam])))

private theorem gaussian_decay_term_le (j : ℕ) {ξ lam : ℝ} (hne : (ξ, lam) ≠ (0, 0)) :
    (|ξ| / Real.sqrt (1 + lam ^ 2)) ^ j * (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) ≤
      Real.sqrt ((1 + (Nat.factorial ((2 * j + 2) / 2) : ℝ) / (2 * Real.pi) ^ ((2 * j + 2) / 2)) +
        (1 + (Nat.factorial ((2 * j + 1) / 2) : ℝ) / (2 * Real.pi) ^ ((2 * j + 1) / 2))) /
        Real.sqrt (|ξ| + |lam|) := by
  let C : ℝ := Real.sqrt
    ((1 + (Nat.factorial ((2 * j + 2) / 2) : ℝ) / (2 * Real.pi) ^ ((2 * j + 2) / 2)) +
      (1 + (Nat.factorial ((2 * j + 1) / 2) : ℝ) / (2 * Real.pi) ^ ((2 * j + 1) / 2)))
  have hden : 0 < 1 + lam ^ 2 := by positivity
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (abs_add_abs_pos_of_ne hne))]
  have hexp_sq : (Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2))) ^ 2 =
      Real.exp (-2 * Real.pi * ξ ^ 2 / (1 + lam ^ 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpow_sq : ((1 + lam ^ 2) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt (1 + lam ^ 2))⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden.le,
      show (-(1 / 4 : ℝ)) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hden.le,
      ← Real.sqrt_eq_rpow]
  have hy : ∀ m : ℕ, (|ξ| / Real.sqrt (1 + lam ^ 2)) ^ m *
      Real.exp (-2 * Real.pi * ξ ^ 2 / (1 + lam ^ 2)) ≤
      1 + (Nat.factorial ((m + 1) / 2) : ℝ) / (2 * Real.pi) ^ ((m + 1) / 2) := fun m ↦ by
    rw [show -2 * Real.pi * ξ ^ 2 / (1 + lam ^ 2) =
      -2 * Real.pi * (|ξ| / Real.sqrt (1 + lam ^ 2)) ^ 2 by
      rw [div_pow, sq_abs, Real.sq_sqrt hden.le]; ring]
    exact pow_mul_exp_neg_two_pi_sq_le m (by positivity)
  have hlam : |lam| / Real.sqrt (1 + lam ^ 2) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr hden), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : (((|ξ| / Real.sqrt (1 + lam ^ 2)) ^ j * (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2))) * Real.sqrt (|ξ| + |lam|)) ^ 2 ≤ C ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_add_abs_pos_of_ne hne).le, mul_pow, mul_pow, ← pow_mul,
      mul_comm j 2, hpow_sq, hexp_sq, Real.sq_sqrt (by positivity),
      show (|ξ| / Real.sqrt (1 + lam ^ 2)) ^ (2 * j) * (Real.sqrt (1 + lam ^ 2))⁻¹ *
          Real.exp (-2 * Real.pi * ξ ^ 2 / (1 + lam ^ 2)) * (|ξ| + |lam|) =
        (|ξ| / Real.sqrt (1 + lam ^ 2)) ^ (2 * j + 1) *
            Real.exp (-2 * Real.pi * ξ ^ 2 / (1 + lam ^ 2)) +
          (|lam| / Real.sqrt (1 + lam ^ 2)) * ((|ξ| / Real.sqrt (1 + lam ^ 2)) ^ (2 * j) *
            Real.exp (-2 * Real.pi * ξ ^ 2 / (1 + lam ^ 2))) by rw [pow_succ]; ring]
    have h1 := hy (2 * j + 1)
    have h2 := mul_le_mul hlam (hy (2 * j)) (by positivity) zero_le_one; linarith
  exact (abs_le_of_sq_le_sq' hsq hC.le).2

/-- Remark 2 (`arxiv.tex:588-603`): the standard Gaussian window `g₀(x) = exp(-π x²)` satisfies
`HasWindowDecay g₀ G` for an explicit constant vector `G : Fin 3 → ℝ`. -/
theorem exists_hasWindowDecay_gaussianWindow :
    ∃ G : Fin 3 → ℝ, HasWindowDecay (gaussianWindow one_pos) G := by
  let c : ℕ → ℝ := fun k ↦
    1 + ((Nat.factorial ((k + 1) / 2) : ℝ) / (2 * Real.pi) ^ ((k + 1) / 2))
  let G₀ := Real.sqrt (c 1 + c 0); let G₁ := Real.sqrt (c 3 + c 2)
  let G₂ := Real.sqrt (c 5 + c 4) + G₀ / (2 * Real.pi)
  have h0_bound : ∀ ξ lam : ℝ, (ξ, lam) ≠ (0, 0) →
      ‖ictWindowChirpTransform (ictMulXSchwartz 0 (gaussianWindow one_pos)) ξ lam‖ ≤
        G₀ / Real.sqrt (|ξ| + |lam|) := fun ξ lam hne ↦ by
    rw [norm_ictWindowChirpTransform_gaussian_zero]
    simpa [G₀, c] using gaussian_decay_term_le 0 hne
  have h1_bound : ∀ ξ lam : ℝ, (ξ, lam) ≠ (0, 0) →
      ‖ictWindowChirpTransform (ictMulXSchwartz 1 (gaussianWindow one_pos)) ξ lam‖ ≤
        G₁ / Real.sqrt (|ξ| + |lam|) := fun ξ lam hne ↦ by
    rw [norm_ictWindowChirpTransform_gaussian_one]
    have hpos : 0 < 1 + lam ^ 2 := by positivity
    rw [show |ξ| / (1 + lam ^ 2) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) =
        (|ξ| / Real.sqrt (1 + lam ^ 2)) ^ 1 * (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) *
          Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) by
      rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add hpos, ← Real.sqrt_eq_rpow,
        Real.rpow_neg hpos.le, pow_one]; field_simp]
    simpa [G₁, c] using gaussian_decay_term_le 1 hne
  have h2_bound : ∀ ξ lam : ℝ, (ξ, lam) ≠ (0, 0) →
      ‖ictWindowChirpTransform (ictMulXSchwartz 2 (gaussianWindow one_pos)) ξ lam‖ ≤
        G₂ / Real.sqrt (|ξ| + |lam|) := fun ξ lam hne ↦ by
    have hpos : 0 < 1 + lam ^ 2 := by positivity
    have hterm_a : (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) * (ξ ^ 2 / (1 + lam ^ 2)) *
        Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) ≤
        Real.sqrt (c 5 + c 4) / Real.sqrt (|ξ| + |lam|) := by
      rw [show (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) * (ξ ^ 2 / (1 + lam ^ 2)) =
        (|ξ| / Real.sqrt (1 + lam ^ 2)) ^ 2 * (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) by
        rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]; ring]
      simpa [c] using gaussian_decay_term_le 2 hne
    have hterm_b : (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / (2 * Real.pi * Real.sqrt (1 + lam ^ 2))) *
        Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) ≤
        (G₀ / (2 * Real.pi)) / Real.sqrt (|ξ| + |lam|) := by
      have hinv : 1 / (2 * Real.pi * Real.sqrt (1 + lam ^ 2)) ≤ 1 / (2 * Real.pi) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (le_mul_of_one_le_right (by positivity)
            (Real.one_le_sqrt.mpr (by linarith [sq_nonneg lam])))
      have h0b := h0_bound ξ lam hne; rw [norm_ictWindowChirpTransform_gaussian_zero] at h0b
      calc _ = (1 / (2 * Real.pi * Real.sqrt (1 + lam ^ 2))) *
            ((1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2))) := by
              ring
        _ ≤ (1 / (2 * Real.pi)) * (G₀ / Real.sqrt (|ξ| + |lam|)) :=
            mul_le_mul hinv h0b (by positivity) (by positivity)
        _ = (G₀ / (2 * Real.pi)) / Real.sqrt (|ξ| + |lam|) := by ring
    calc ‖ictWindowChirpTransform (ictMulXSchwartz 2 (gaussianWindow one_pos)) ξ lam‖
        ≤ _ := norm_ictWindowChirpTransform_gaussian_two_le ξ lam
      _ = (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) * (ξ ^ 2 / (1 + lam ^ 2)) *
            Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) +
          (1 + lam ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / (2 * Real.pi * Real.sqrt (1 + lam ^ 2))) *
            Real.exp (-Real.pi * ξ ^ 2 / (1 + lam ^ 2)) := by ring
      _ ≤ G₂ / Real.sqrt (|ξ| + |lam|) := by
          dsimp only [G₂]; rw [add_div]; exact add_le_add hterm_a hterm_b
  refine ⟨![G₀, G₁, G₂], (hasWindowDecay_iff _ _).mpr fun n ↦ ?_⟩
  fin_cases n
  · exact ⟨Real.sqrt_pos.mpr (by dsimp only [c]; positivity), h0_bound⟩
  · exact ⟨Real.sqrt_pos.mpr (by dsimp only [c]; positivity), h1_bound⟩
  · exact ⟨add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by dsimp only [c]; positivity))
      (by dsimp only [G₀]; positivity), h2_bound⟩

/-! ### Unconditional Appendix Lemmas 5 and 6 intermediate estimates -/

/-- Unconditional intermediate bound of Appendix Lemma 5 (`arxiv.tex:1422-1435`): inside `Z_k`,
when `‖T_f^{(g)}‖ > ε^(1/6)` and `2π ‖1 + ∂_t(T_f^{(xg)} / T_f^{(g)})‖ > ε^(1/6)`, the
chirp-rate reassignment error `|μ_f^{(g)} - φ_k''(t)|` is bounded by
`ε^(1/2) * (B_{k,1}(t) * ‖∂_t T_f^{(g)}‖ + B_{k,2}(t) * ‖T_f^{(g)}‖)`. -/
theorem norm_chirpRateReassign_sub_iteratedDeriv_two_le {K : ℕ} {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G)
    (hΔ : Real.sqrt Δ = ε⁻¹) {k : Fin K} {t ξ lam : ℝ}
    (hin : (t, ξ, lam) ∈ resonantZone (φ k) Δ)
    (hT_gt : ε ^ (1 / 6 : ℝ) <
      ‖chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam‖)
    (hlog_gt : ε ^ (1 / 6 : ℝ) <
      2 * Real.pi * ‖1 + deriv (fun s : ℝ ↦
        chirpletTransform (ictSuperpositionDistribution hWS) (mulXSchwartz 1 g) s ξ lam /
          chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t‖) :
    |chirpRateReassign (ictSuperpositionDistribution hWS) g t ξ lam -
        iteratedDeriv 2 (φ k) t| ≤
      ε ^ (1 / 2 : ℝ) *
        (ictBoundB1 g G A φ k t *
            ‖deriv (fun s : ℝ ↦
              chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t‖ +
          ictBoundB2 g G A φ k t *
            ‖chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam‖) := by
  let f := ictSuperpositionDistribution hWS; let T := chirpletTransform f g t ξ lam
  let Tx := chirpletTransform f (mulXSchwartz 1 g) t ξ lam
  let dT := deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t
  let dTx := deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ lam) t
  let d2T := iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t
  let D : ℂ := 2 * Real.pi * Complex.I * T ^ 2 + 2 * Real.pi * Complex.I * (T * dTx - Tx * dT)
  have hε := hWS.eps_pos; have hε6 : 0 < ε ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hε _
  have hε2 : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hT_ne : T ≠ 0 := norm_pos_iff.mp (hε6.trans hT_gt)
  have hD_norm : ‖D‖ = 2 * Real.pi * ‖1 + deriv (fun s : ℝ ↦
      chirpletTransform f (mulXSchwartz 1 g) s ξ lam / chirpletTransform f g s ξ lam) t‖ *
      ‖T‖ ^ 2 := by
    dsimp only [D, T, Tx, dT, dTx]
    rw [chirpRateReassign_denom_eq_logDeriv f g t ξ lam hT_ne, norm_mul, norm_mul, norm_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, norm_pow]
  have hD_gt : ε ^ (1 / 2 : ℝ) < ‖D‖ := by
    rw [hD_norm, show ε ^ (1 / 2 : ℝ) = ε ^ (1 / 6 : ℝ) * (ε ^ (1 / 6 : ℝ)) ^ 2 by
      rw [← pow_succ', ← Real.rpow_natCast _ 3, ← Real.rpow_mul hε.le]; norm_num]
    exact mul_lt_mul' hlog_gt.le (by gcongr) (by positivity) (hε6.trans hlog_gt)
  have hD_ne : D ≠ 0 := norm_pos_iff.mp (hε2.trans hD_gt)
  let R₁ : ℂ := dT - 2 * Real.pi * Complex.I *
    (((deriv (φ k) t : ℝ) : ℂ) * T + ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) * Tx)
  let R₂ : ℂ := d2T - 2 * Real.pi * Complex.I *
    (((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) * T + ((deriv (φ k) t : ℝ) : ℂ) * dT +
      ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) * dTx)
  have hR₁ : ‖R₁‖ ≤ ε * ictBoundB1 g G A φ k t := by
    simpa [R₁, f, dT, T, Tx, ictMulXSchwartz_one_eq_mulXSchwartz] using
      norm_deriv_t_chirpletTransform_approx hWS hG hΔ hin
  have hR₂ : ‖R₂‖ ≤ ε * ictBoundB2 g G A φ k t := by
    simpa [R₂, f, d2T, T, dT, dTx, ictMulXSchwartz_one_eq_mulXSchwartz] using
      norm_iteratedDeriv_two_chirpletTransform_approx hWS hG hΔ hin
  have hident : (T * d2T - dT ^ 2) / D - ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) =
      (dT * R₁ - T * R₂) / (-D) := by field_simp [hD_ne]; dsimp only [R₁, R₂, D]; ring
  have hε_div : ε / ‖D‖ ≤ ε ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ (hε2.trans hD_gt)]
    nth_rw 1 [show ε = ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) by rw [← Real.rpow_add hε]; norm_num]
    exact mul_le_mul_of_nonneg_left hD_gt.le hε2.le
  have hB1 := ictBoundB1_nonneg hWS hG k t; have hB2 := ictBoundB2_nonneg hWS hG k t
  calc |chirpRateReassign f g t ξ lam - iteratedDeriv 2 (φ k) t|
      = |((T * d2T - dT ^ 2) / D - ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ)).re| := by
        rw [chirpRateReassign_def]; simp only [Complex.sub_re, Complex.ofReal_re]; rfl
    _ ≤ ‖(T * d2T - dT ^ 2) / D - ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖dT * R₁ - T * R₂‖ / ‖D‖ := by rw [hident, norm_div, norm_neg]
    _ ≤ (‖dT‖ * (ε * ictBoundB1 g G A φ k t) + ‖T‖ * (ε * ictBoundB2 g G A φ k t)) / ‖D‖ := by
        gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul]; gcongr)
    _ = (ε / ‖D‖) * (ictBoundB1 g G A φ k t * ‖dT‖ + ictBoundB2 g G A φ k t * ‖T‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hε_div (by positivity)

/-- Unconditional intermediate bound of Appendix Lemma 6 (`arxiv.tex:1453-1459`): inside `Z_k`,
under the same threshold hypotheses, `|ω_f^{(g)} - φ_k'(t)|` is bounded by
`ε^(5/6) * B_{k,1}(t) / (2π) +`
`ε^(1/3) * (B_{k,1}(t) * ‖∂_t T_f^{(g)}‖ + B_{k,2}(t) * ‖T_f^{(g)}‖) * ‖T_f^{(xg)}‖`. -/
theorem norm_freqReassign_sub_deriv_le {K : ℕ} {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G)
    (hΔ : Real.sqrt Δ = ε⁻¹) {k : Fin K} {t ξ lam : ℝ}
    (hin : (t, ξ, lam) ∈ resonantZone (φ k) Δ)
    (hT_gt : ε ^ (1 / 6 : ℝ) <
      ‖chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam‖)
    (hlog_gt : ε ^ (1 / 6 : ℝ) <
      2 * Real.pi * ‖1 + deriv (fun s : ℝ ↦
        chirpletTransform (ictSuperpositionDistribution hWS) (mulXSchwartz 1 g) s ξ lam /
          chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t‖) :
    |freqReassign (ictSuperpositionDistribution hWS) g t ξ lam - deriv (φ k) t| ≤
      ε ^ (5 / 6 : ℝ) * ictBoundB1 g G A φ k t / (2 * Real.pi) +
        ε ^ (1 / 3 : ℝ) *
          (ictBoundB1 g G A φ k t *
              ‖deriv (fun s : ℝ ↦
                chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t‖ +
            ictBoundB2 g G A φ k t *
              ‖chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam‖) *
          ‖chirpletTransform (ictSuperpositionDistribution hWS) (mulXSchwartz 1 g) t ξ lam‖ := by
  let f := ictSuperpositionDistribution hWS; let T := chirpletTransform f g t ξ lam
  let Tx := chirpletTransform f (mulXSchwartz 1 g) t ξ lam
  let dT := deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t
  let μ := chirpRateReassign f g t ξ lam
  have hε := hWS.eps_pos; have hε6 : 0 < ε ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hε _
  have hT_ne : T ≠ 0 := norm_pos_iff.mp (hε6.trans hT_gt)
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let R₁ : ℂ := dT - 2 * Real.pi * Complex.I *
    (((deriv (φ k) t : ℝ) : ℂ) * T + ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) * Tx)
  have hR₁ : ‖R₁‖ ≤ ε * ictBoundB1 g G A φ k t := by
    simpa [R₁, f, dT, T, Tx, ictMulXSchwartz_one_eq_mulXSchwartz] using
      norm_deriv_t_chirpletTransform_approx hWS hG hΔ hin
  have hμ := norm_chirpRateReassign_sub_iteratedDeriv_two_le hWS hG hΔ hin hT_gt hlog_gt
  have hident : (dT - 2 * Real.pi * Complex.I * (μ : ℂ) * Tx) / (2 * Real.pi * Complex.I * T) -
      ((deriv (φ k) t : ℝ) : ℂ) =
      R₁ / (2 * Real.pi * Complex.I * T) + (((iteratedDeriv 2 (φ k) t - μ : ℝ) : ℂ) * Tx) / T := by
    field_simp [h2piI_ne, hT_ne]; dsimp only [R₁]; push_cast; ring
  have hden_norm : ‖2 * Real.pi * Complex.I * T‖ = 2 * Real.pi * ‖T‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hε56 : ε / (2 * Real.pi * ‖T‖) ≤ ε ^ (5 / 6 : ℝ) / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nth_rw 1 [show ε = ε ^ (5 / 6 : ℝ) * ε ^ (1 / 6 : ℝ) by rw [← Real.rpow_add hε]; norm_num]
    rw [mul_assoc, mul_comm (ε ^ (1 / 6 : ℝ))]; gcongr
  have hε13 : ε ^ (1 / 2 : ℝ) / ‖T‖ ≤ ε ^ (1 / 3 : ℝ) := by
    rw [div_le_iff₀ (hε6.trans hT_gt)]
    nth_rw 1 [show ε ^ (1 / 2 : ℝ) = ε ^ (1 / 3 : ℝ) * ε ^ (1 / 6 : ℝ) by
      rw [← Real.rpow_add hε]; norm_num]
    gcongr
  have hB1 := ictBoundB1_nonneg hWS hG k t; have hB2 := ictBoundB2_nonneg hWS hG k t
  have hterm1 : ‖R₁ / (2 * Real.pi * Complex.I * T)‖ ≤
      ε ^ (5 / 6 : ℝ) * ictBoundB1 g G A φ k t / (2 * Real.pi) := by
    rw [norm_div, hden_norm]
    calc ‖R₁‖ / (2 * Real.pi * ‖T‖)
        ≤ (ε * ictBoundB1 g G A φ k t) / (2 * Real.pi * ‖T‖) := by gcongr
      _ = (ε / (2 * Real.pi * ‖T‖)) * ictBoundB1 g G A φ k t := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hε56 hB1).trans_eq (div_mul_eq_mul_div _ _ _)
  have hterm2 : ‖(((iteratedDeriv 2 (φ k) t - μ : ℝ) : ℂ) * Tx) / T‖ ≤
      ε ^ (1 / 3 : ℝ) * (ictBoundB1 g G A φ k t * ‖dT‖ + ictBoundB2 g G A φ k t * ‖T‖) *
        ‖Tx‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc |μ - iteratedDeriv 2 (φ k) t| * ‖Tx‖ / ‖T‖
        ≤ (ε ^ (1 / 2 : ℝ) * (ictBoundB1 g G A φ k t * ‖dT‖ + ictBoundB2 g G A φ k t * ‖T‖)) *
            ‖Tx‖ / ‖T‖ := by gcongr
      _ = (ε ^ (1 / 2 : ℝ) / ‖T‖) *
            (ictBoundB1 g G A φ k t * ‖dT‖ + ictBoundB2 g G A φ k t * ‖T‖) * ‖Tx‖ := by ring
      _ ≤ _ := by gcongr
  calc |freqReassign f g t ξ lam - deriv (φ k) t|
      = |((dT - 2 * Real.pi * Complex.I * (μ : ℂ) * Tx) / (2 * Real.pi * Complex.I * T) -
          ((deriv (φ k) t : ℝ) : ℂ)).re| := by
        rw [freqReassign_def]; simp only [Complex.sub_re, Complex.ofReal_re]; rfl
    _ ≤ ‖(dT - 2 * Real.pi * Complex.I * (μ : ℂ) * Tx) / (2 * Real.pi * Complex.I * T) -
          ((deriv (φ k) t : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖R₁ / (2 * Real.pi * Complex.I * T)‖ +
          ‖(((iteratedDeriv 2 (φ k) t - μ : ℝ) : ℂ) * Tx) / T‖ := by
        rw [hident]; exact norm_add_le _ _
    _ ≤ _ := add_le_add hterm1 hterm2

/-! ### Sound single-component (`K = 1`) convergence and non-vacuity -/

private theorem norm_chirpletTransform_single_le_envelope {ε Δ : ℝ} {A φ : Fin 1 → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) {M_A : ℝ}
    (hA_le : ∀ x : ℝ, |A 0 x| ≤ M_A) (ψ : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    ‖chirpletTransform (ictSuperpositionDistribution hWS) ψ t ξ lam‖ ≤
      M_A * windowMoment ψ 0 := by
  rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Fin.sum_univ_one,
    chirpletTransform_ictComponentDistribution_apply]
  simpa only [ictMulXSchwartz_zero_eq, Nat.zero_add] using
    norm_integral_mul_chirpWindow_le (continuous_ictComponent (hWS.ict 0)) t
      (fun x ↦ by rw [norm_ictComponent_of_pos ((hWS.ict 0).A_pos x), pow_zero, mul_one]
                  exact (le_abs_self _).trans (hA_le x)) ψ 0 ξ lam

private theorem windowMoment_mulXSchwartz_one (g : 𝓢(ℝ, ℂ)) :
    windowMoment (mulXSchwartz 1 g) 0 = windowMoment g 1 := by
  rw [windowMoment_apply, windowMoment_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mulXSchwartz_apply])

private theorem norm_deriv_t_chirpletTransform_single_le_envelope {ε Δ : ℝ}
    {A φ : Fin 1 → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    (hε_le : ε ≤ 1) {M_A M_φ1 : ℝ} (hA_le : ∀ x : ℝ, |A 0 x| ≤ M_A)
    (hφ1_le : ∀ x : ℝ, |deriv (φ 0) x| ≤ M_φ1) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    ‖deriv (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t‖ ≤
      (M_φ1 + 2 * Real.pi * M_φ1 * M_A) * windowMoment g 0 := by
  have hfun : (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) =
      fun s : ℝ ↦ chirpletTransform (ictComponentDistribution (hWS.ict 0)) g s ξ lam := by
    ext s; rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Fin.sum_univ_one]
  rw [hfun, (hasDerivAt_chirpletTransform_ictComponent_t (hWS.ict 0) g t ξ lam).deriv]
  have hbnd : ∀ x : ℝ, ‖ictComponentDeriv (A 0) (φ 0) x‖ ≤
      (M_φ1 + 2 * Real.pi * M_φ1 * M_A) * |x - t| ^ 0 := fun x ↦ by
    rw [ictComponentDeriv_apply, norm_mul, norm_exp_two_pi_I_mul_real, mul_one, pow_zero, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact ((hWS.ict 0).abs_deriv_A_le x).trans ((mul_le_mul hε_le ((le_abs_self _).trans
        (hφ1_le x)) ((hWS.ict 0).deriv_phi_pos x).le zero_le_one).trans_eq (one_mul M_φ1))
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have h1 := hφ1_le x; have h2 := hA_le x; have hM1 : 0 ≤ M_φ1 := (abs_nonneg _).trans h1
      gcongr
  simpa only [ictMulXSchwartz_zero_eq, Nat.zero_add] using
    norm_integral_mul_chirpWindow_le (continuous_ictComponentDeriv (hWS.ict 0)) t hbnd g 0 ξ lam

private theorem ictErrorE_single_le_envelope {ε Δ : ℝ} {A φ : Fin 1 → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ}
    (hG : HasWindowDecay g G) {M_A M_φ1 : ℝ} (hA_le : ∀ x : ℝ, |A 0 x| ≤ M_A)
    (hφ1_le : ∀ x : ℝ, |deriv (φ 0) x| ≤ M_φ1) (t : ℝ) :
    ictErrorE g G (A 0) (φ 0) 0 t ≤
      M_φ1 * windowMoment g 1 + (G 0 + Real.pi / 3 * M_φ1 * windowMoment g 3) * M_A := by
  rw [ictErrorE_def]; simp only [Fin.val_zero, zero_add]
  have h1 := supNormReal_le hφ1_le; have h2 : A 0 t ≤ M_A := (le_abs_self _).trans (hA_le t)
  have hGn := ((hasWindowDecay_iff g G).mp hG 0).1.le
  have hm1 := windowMoment_nonneg g 1; have hm3 := windowMoment_nonneg g 3
  have hMφ1 : 0 ≤ M_φ1 := (abs_nonneg _).trans (hφ1_le 0)
  have hsup := supNormReal_nonneg (deriv (φ 0)); have hApos := ((hWS.ict 0).A_pos t).le; gcongr

private theorem ictBoundB1_single_le_envelope {A φ : Fin 1 → ℝ → ℝ}
    (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) {M_A M_φ1 : ℝ}
    (hA_le : ∀ x : ℝ, |A 0 x| ≤ M_A) (hφ1_le : ∀ x : ℝ, |deriv (φ 0) x| ≤ M_φ1) (t : ℝ) :
    ictBoundB1 g G A φ 0 t ≤ M_φ1 * (windowMoment g 0 + Real.pi * M_A * windowMoment g 2) := by
  rw [ictBoundB1_def]
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by ext x; simp [Fin.eq_zero x]
  simp only [herase, Finset.sum_empty, mul_zero, add_zero, Fin.sum_univ_one]
  have h1 := supNormReal_le hφ1_le; have h2 := supNormReal_le hA_le
  have hMφ1 : 0 ≤ M_φ1 := (abs_nonneg _).trans (hφ1_le 0)
  have hMA : 0 ≤ M_A := (abs_nonneg _).trans (hA_le 0)
  have hm0 := windowMoment_nonneg g 0; have hm2 := windowMoment_nonneg g 2
  have hsupA := supNormReal_nonneg (A 0); have hsupφ := supNormReal_nonneg (deriv (φ 0)); gcongr

private theorem ictBoundB2_single_le_envelope {ε Δ : ℝ} {A φ : Fin 1 → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) (hε_le : ε ≤ 1)
    (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) {M_A M_φ1 : ℝ}
    (hA_le : ∀ x : ℝ, |A 0 x| ≤ M_A) (hφ1_le : ∀ x : ℝ, |deriv (φ 0) x| ≤ M_φ1) (t : ℝ) :
    ictBoundB2 g G A φ 0 t ≤
      M_φ1 * windowMoment g 0 + 2 * Real.pi * M_A * M_φ1 * windowMoment g 1 +
        2 * Real.pi * M_φ1 ^ 2 * windowMoment g 0 +
        Real.pi * M_φ1 * (M_φ1 + 2 * Real.pi * M_φ1 * M_A) * windowMoment g 2 := by
  rw [ictBoundB2_def, ictOmega2_def]
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by ext x; simp [Fin.eq_zero x]
  simp only [herase, Finset.sum_empty, mul_zero, add_zero, Fin.sum_univ_one]
  have h1 := supNormReal_le hφ1_le; have h2 := supNormReal_le hA_le
  have h3 : supNormReal (deriv (A 0)) ≤ M_φ1 := supNormReal_le fun x ↦
    ((hWS.ict 0).abs_deriv_A_le x).trans ((mul_le_mul hε_le
      ((le_abs_self _).trans (hφ1_le x)) ((hWS.ict 0).deriv_phi_pos x).le zero_le_one).trans_eq
      (one_mul M_φ1))
  have hMφ1 : 0 ≤ M_φ1 := (abs_nonneg _).trans (hφ1_le 0)
  have hMA : 0 ≤ M_A := (abs_nonneg _).trans (hA_le 0)
  have hm0 := windowMoment_nonneg g 0; have hm1 := windowMoment_nonneg g 1
  have hm2 := windowMoment_nonneg g 2; have hsupA := supNormReal_nonneg (A 0)
  have hsupφ := supNormReal_nonneg (deriv (φ 0)); have hsupdA := supNormReal_nonneg (deriv (A 0))
  gcongr

/-- Sound single-component (`K = 1`) convergence theorem (`Theorem 1` specialized to `K = 1`,
`arxiv.tex:568-581`): for any window `g` satisfying `HasWindowDecay g G` and uniform signal
envelope bounds `M_A, M_φ1, M_φ2 > 0`, there exists `ε₀ > 0` depending only on
`(g, G, M_A, M_φ1, M_φ2)` such that every well-separated `ε`-ICT component with `ε ≤ ε₀`,
`√Δ = ε⁻¹`, and that envelope satisfies both the off-zone bound and the on-zone reassignment
convergence bounds with rate `ε^(1/6)`. -/
theorem maintheorem_single_component (g : 𝓢(ℝ, ℂ)) {G : Fin 3 → ℝ}
    (hG : HasWindowDecay g G) {M_A M_φ1 M_φ2 : ℝ}
    (hM_A : 0 < M_A) (hM_φ1 : 0 < M_φ1) (hM_φ2 : 0 < M_φ2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε Δ : ℝ} {A φ : Fin 1 → ℝ → ℝ}
        (hWS : IsWellSeparatedICTSuperposition ε Δ A φ),
        ε ≤ ε₀ → Real.sqrt Δ = ε⁻¹ →
        (∀ x : ℝ, |A 0 x| ≤ M_A ∧ |deriv (φ 0) x| ≤ M_φ1 ∧ |iteratedDeriv 2 (φ 0) x| ≤ M_φ2) →
        ∀ t ξ lam : ℝ,
          ((t, ξ, lam) ∉ resonantZone (φ 0) Δ →
            ‖chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam‖ ≤
              ε ^ (1 / 6 : ℝ)) ∧
          ((t, ξ, lam) ∈ resonantZone (φ 0) Δ →
            ε ^ (1 / 6 : ℝ) <
              ‖chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam‖ →
            ε ^ (1 / 6 : ℝ) <
              2 * Real.pi * ‖1 + deriv (fun s : ℝ ↦
                chirpletTransform (ictSuperpositionDistribution hWS) (mulXSchwartz 1 g) s ξ lam /
                  chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t‖ →
            |freqReassign (ictSuperpositionDistribution hWS) g t ξ lam - deriv (φ 0) t| ≤
                ε ^ (1 / 6 : ℝ) ∧
              |chirpRateReassign (ictSuperpositionDistribution hWS) g t ξ lam -
                  iteratedDeriv 2 (φ 0) t| ≤ ε ^ (1 / 6 : ℝ)) := by
  let C_E := M_φ1 * windowMoment g 1 + (G 0 + Real.pi / 3 * M_φ1 * windowMoment g 3) * M_A
  let C_B1 := M_φ1 * (windowMoment g 0 + Real.pi * M_A * windowMoment g 2)
  let C_B2 := M_φ1 * windowMoment g 0 + 2 * Real.pi * M_A * M_φ1 * windowMoment g 1 +
    2 * Real.pi * M_φ1 ^ 2 * windowMoment g 0 +
    Real.pi * M_φ1 * (M_φ1 + 2 * Real.pi * M_φ1 * M_A) * windowMoment g 2
  let C_T := M_A * windowMoment g 0; let C_Tx := M_A * windowMoment g 1
  let C_dT := (M_φ1 + 2 * Real.pi * M_φ1 * M_A) * windowMoment g 0
  let C_μ := C_B1 * C_dT + C_B2 * C_T; let C_ω := C_B1 / (2 * Real.pi) + C_μ * C_Tx
  let R := max C_E (max C_μ (max C_ω M_φ2))
  have hm0 := windowMoment_nonneg g 0; have hm1 := windowMoment_nonneg g 1
  have hm2 := windowMoment_nonneg g 2; have hm3 := windowMoment_nonneg g 3
  have hG0 := ((hasWindowDecay_iff g G).mp hG 0).1.le
  have hCE : 0 ≤ C_E := by dsimp only [C_E]; positivity
  have hCμ : 0 ≤ C_μ := by dsimp only [C_μ, C_B1, C_B2, C_T, C_dT]; positivity
  have hCω : 0 ≤ C_ω := by dsimp only [C_ω, C_B1, C_Tx]; positivity
  let ε₀ := 1 / (R + 1) ^ 6
  have hR_nn : 0 ≤ R := le_trans hCE (le_max_left _ _); have hR_pos : 0 < R + 1 := by linarith
  refine ⟨ε₀, by dsimp only [ε₀]; positivity, fun {ε Δ} {A φ} hWS hε_le hΔ h_env t ξ lam ↦ ?_⟩
  have hA_le : ∀ x, |A 0 x| ≤ M_A := fun x ↦ (h_env x).1; have hε := hWS.eps_pos
  have hφ1_le : ∀ x, |deriv (φ 0) x| ≤ M_φ1 := fun x ↦ (h_env x).2.1
  have hε1 : ε ≤ 1 := hε_le.trans (by
    dsimp only [ε₀]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
  have hε6_inv : ε ^ (1 / 6 : ℝ) ≤ (R + 1)⁻¹ :=
    (Real.rpow_le_rpow hε.le (by simpa [ε₀, inv_pow, one_div] using hε_le)
      (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans_eq (by
        rw [← inv_pow, ← Real.rpow_natCast _ 6, ← Real.rpow_mul (inv_nonneg.mpr hR_pos.le)]
        norm_num)
  have hmul_R : ∀ {X : ℝ}, 0 ≤ X → X ≤ R → ε ^ (1 / 6 : ℝ) * X ≤ 1 := fun {X} hX hXR ↦
    (mul_le_mul hε6_inv hXR hX (by positivity)).trans
      (by rw [← div_eq_inv_mul, div_le_one hR_pos]; linarith)
  refine ⟨fun hoff ↦ ?_, fun hin hT_gt hlog_gt ↦ ?_⟩
  · have hcomp := norm_chirpletTransform_ictComponent_off_zone (hWS.ict 0) hG hΔ 0 hoff
    simp only [Fin.val_zero, ictMulXSchwartz_zero_eq] at hcomp
    rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Fin.sum_univ_one]
    have hE := ictErrorE_single_le_envelope hWS hG hA_le hφ1_le t
    have hε56 := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num : (1 / 6 : ℝ) ≤ 5 / 6)
    have hprod : ε ^ (1 / 6 : ℝ) * ε ^ (5 / 6 : ℝ) = ε := by rw [← Real.rpow_add hε]; norm_num
    calc ‖chirpletTransform (ictComponentDistribution (hWS.ict 0)) g t ξ lam‖
        ≤ ε * ictErrorE g G (A 0) (φ 0) 0 t := hcomp
      _ ≤ (ε ^ (1 / 6 : ℝ) * ε ^ (5 / 6 : ℝ)) * C_E := by rw [hprod]; gcongr
      _ = ε ^ (1 / 6 : ℝ) * (ε ^ (5 / 6 : ℝ) * C_E) := by ring
      _ ≤ ε ^ (1 / 6 : ℝ) * 1 := by
          gcongr; exact (by gcongr : ε ^ (5 / 6 : ℝ) * C_E ≤
            ε ^ (1 / 6 : ℝ) * C_E).trans (hmul_R hCE (le_max_left _ _))
      _ = ε ^ (1 / 6 : ℝ) := mul_one _
  · have hT := norm_chirpletTransform_single_le_envelope hWS hA_le g t ξ lam
    have hTx : ‖chirpletTransform (ictSuperpositionDistribution hWS) (mulXSchwartz 1 g) t ξ lam‖ ≤
        C_Tx := by simpa [C_Tx, windowMoment_mulXSchwartz_one] using
          norm_chirpletTransform_single_le_envelope hWS hA_le (mulXSchwartz 1 g) t ξ lam
    have hdT := norm_deriv_t_chirpletTransform_single_le_envelope hWS hε1 hA_le hφ1_le g t ξ lam
    have hB1 := ictBoundB1_single_le_envelope g G hA_le hφ1_le t
    have hB2 := ictBoundB2_single_le_envelope hWS hε1 g G hA_le hφ1_le t
    have hμ_mid : ictBoundB1 g G A φ 0 t * ‖deriv (fun s : ℝ ↦
          chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t‖ +
          ictBoundB2 g G A φ 0 t *
          ‖chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam‖ ≤ C_μ := by
      dsimp only [C_μ]
      exact add_le_add (mul_le_mul hB1 hdT (norm_nonneg _) (by dsimp only [C_B1]; positivity))
        (mul_le_mul hB2 hT (norm_nonneg _) (by dsimp only [C_B2]; positivity))
    have hμ_bnd := norm_chirpRateReassign_sub_iteratedDeriv_two_le hWS hG hΔ hin hT_gt hlog_gt
    have hω_bnd := norm_freqReassign_sub_deriv_le hWS hG hΔ hin hT_gt hlog_gt
    have hε13 := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3)
    have hε23 := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num : (1 / 6 : ℝ) ≤ 2 / 3)
    have hrp (a b c : ℝ) (h : a + b = c) : ε ^ a * ε ^ b = ε ^ c := by
      rw [← Real.rpow_add hε, h]
    have hCB1 : 0 ≤ C_B1 := by dsimp only [C_B1]; positivity
    refine ⟨?_, ?_⟩
    · calc |freqReassign (ictSuperpositionDistribution hWS) g t ξ lam - deriv (φ 0) t|
          ≤ ε ^ (5 / 6 : ℝ) * (C_B1 / (2 * Real.pi)) + ε ^ (1 / 3 : ℝ) * (C_μ * C_Tx) :=
            hω_bnd.trans (add_le_add (by rw [mul_div_assoc]; gcongr) (by
              rw [mul_assoc (ε ^ (1 / 3 : ℝ))]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hμ_mid hTx (norm_nonneg _) hCμ)
                (by positivity)))
        _ = ε ^ (1 / 6 : ℝ) * (ε ^ (2 / 3 : ℝ) * (C_B1 / (2 * Real.pi)) +
              ε ^ (1 / 6 : ℝ) * (C_μ * C_Tx)) := by
            rw [← hrp (1 / 6) (2 / 3) (5 / 6) (by norm_num),
              ← hrp (1 / 6) (1 / 6) (1 / 3) (by norm_num)]; ring
        _ ≤ ε ^ (1 / 6 : ℝ) * (ε ^ (1 / 6 : ℝ) * C_ω) := by
            gcongr; dsimp only [C_ω]; rw [mul_add]; gcongr
        _ ≤ ε ^ (1 / 6 : ℝ) * 1 := by
            gcongr; exact hmul_R hCω (((le_max_left _ _).trans (le_max_right _ _)).trans
              (le_max_right _ _))
        _ = ε ^ (1 / 6 : ℝ) := mul_one _
    · calc |chirpRateReassign (ictSuperpositionDistribution hWS) g t ξ lam -
              iteratedDeriv 2 (φ 0) t|
          ≤ ε ^ (1 / 2 : ℝ) * C_μ := hμ_bnd.trans (mul_le_mul_of_nonneg_left hμ_mid (by positivity))
        _ = ε ^ (1 / 6 : ℝ) * (ε ^ (1 / 3 : ℝ) * C_μ) := by
            rw [← hrp (1 / 6) (1 / 3) (1 / 2) (by norm_num)]; ring
        _ ≤ ε ^ (1 / 6 : ℝ) * 1 := by
            gcongr; exact (by gcongr : ε ^ (1 / 3 : ℝ) * C_μ ≤ ε ^ (1 / 6 : ℝ) * C_μ).trans
              (hmul_R hCμ ((le_max_left _ _).trans (le_max_right _ _)))
        _ = ε ^ (1 / 6 : ℝ) := mul_one _

/-- Non-vacuity witness for `maintheorem_single_component`: for every `ε > 0`, the constant
amplitude `A 0 _ := 1` and linear phase `φ 0 x := x` with `Δ = ε⁻²` belong to
`IsWellSeparatedICTSuperposition ε Δ A φ` and satisfy the uniform envelope `(1, 1, 1)`. -/
theorem exists_single_component_ict_nonvacuous {ε : ℝ} (hε : 0 < ε) :
    ∃ (Δ : ℝ) (A φ : Fin 1 → ℝ → ℝ),
      0 < Δ ∧ Real.sqrt Δ = ε⁻¹ ∧
      IsWellSeparatedICTSuperposition ε Δ A φ ∧
      (∀ x : ℝ, |A 0 x| ≤ 1 ∧ |deriv (φ 0) x| ≤ 1 ∧ |iteratedDeriv 2 (φ 0) x| ≤ 1) := by
  let A : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1; let φ : Fin 1 → ℝ → ℝ := fun _ x ↦ x; let Δ := ε⁻¹ ^ 2
  have hdφ : ∀ x : ℝ, deriv (φ 0) x = 1 := fun x ↦ by change deriv id x = 1; exact deriv_id x
  have hd2φ : ∀ x : ℝ, iteratedDeriv 2 (φ 0) x = 0 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdφ, deriv_const]
  have hICT : IsEpsICT ε (A 0) (φ 0) := (isEpsICT_iff _ _ _).mpr
    ⟨hε, contDiff_const, ⟨1, fun _ ↦ by norm_num⟩, contDiff_id,
      ⟨1, zero_lt_one, fun x ↦ by rw [hdφ]⟩, ⟨1, fun x ↦ by rw [hdφ]⟩, fun _ ↦ zero_lt_one,
      fun x ↦ by change |deriv (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ _; rw [deriv_const, abs_zero, hdφ,
        mul_one]; exact hε.le,
      fun x ↦ by change |iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ _
                 rw [iteratedDeriv_const]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, abs_zero,
                   hdφ, mul_one]; exact hε.le,
      fun x ↦ by rw [iteratedDeriv_succ', funext hdφ, iteratedDeriv_const]; norm_num; exact hε.le⟩
  exact ⟨Δ, A, φ, by dsimp only [Δ]; positivity, Real.sqrt_sq (inv_nonneg.mpr hε.le),
    (isWellSeparatedICTSuperposition_iff _ _ _ _).mpr ⟨hε, by dsimp only [Δ]; positivity,
      fun k ↦ by rw [Fin.eq_zero k]; exact hICT, fun k l hkl ↦ absurd (Subsingleton.elim k l) hkl⟩,
    fun x ↦ ⟨by simp [A], by rw [hdφ]; norm_num, by rw [hd2φ]; norm_num⟩⟩

/-! ### Crossover non-vacuity and multi-component literal disproof of Theorem 1 -/

private theorem deriv_mul_add_sin (M c x : ℝ) :
    deriv (fun y : ℝ ↦ M * y + c * Real.sin y) x = M + c * Real.cos x := by
  have h : HasDerivAt (fun y : ℝ ↦ M * y + c * Real.sin y) (M * 1 + c * Real.cos x) x :=
    ((hasDerivAt_id x).const_mul M).add ((Real.hasDerivAt_sin x).const_mul c)
  simpa using h.deriv

private theorem iteratedDeriv_two_mul_add_sin (M c x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ M * y + c * Real.sin y) x = -c * Real.sin x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y : ℝ ↦ M * y + c * Real.sin y) = fun y ↦ M + c * Real.cos y from
      funext (deriv_mul_add_sin M c)]
  have h : HasDerivAt (fun y : ℝ ↦ M + c * Real.cos y) (-(c * Real.sin x)) x := by
    convert (hasDerivAt_const x M).add ((Real.hasDerivAt_cos x).const_mul c) using 1; ring
  simp [h.deriv, neg_mul]

private theorem iteratedDeriv_three_mul_add_sin (M c x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ M * y + c * Real.sin y) x = -c * Real.cos x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (deriv (fun y : ℝ ↦ M * y + c * Real.sin y)) = fun y ↦ -c * Real.sin y from
      funext fun y ↦ by have h := iteratedDeriv_two_mul_add_sin M c y; rwa [iteratedDeriv_succ,
        iteratedDeriv_one] at h,
    ((Real.hasDerivAt_sin x).const_mul (-c)).deriv]

private theorem isEpsICT_of_sin_phase {ε Δ M c c_min : ℝ} {A : ℝ → ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ) (hc_abs : |c| ≤ Δ) (hc_min : 0 < c_min)
    (hM_lo : c_min ≤ M - Δ) (hΔ_le : Δ ≤ ε * c_min) (hA_cd : ContDiff ℝ 2 A)
    (hA_bdd : ∃ M_A : ℝ, ∀ x : ℝ, |A x| ≤ M_A) (hA_pos : ∀ x : ℝ, 0 < A x)
    (hA1 : ∀ x : ℝ, |deriv A x| ≤ ε * c_min)
    (hA2 : ∀ x : ℝ, |iteratedDeriv 2 A x| ≤ ε * c_min) :
    IsEpsICT ε A (fun x : ℝ ↦ M * x + c * Real.sin x) := by
  rw [isEpsICT_iff]
  have hcos_bd : ∀ x : ℝ, |c * Real.cos x| ≤ Δ := fun x ↦ by
    rw [abs_mul]
    exact (mul_le_mul hc_abs (Real.abs_cos_le_one x) (abs_nonneg _) hΔ.le).trans_eq (mul_one Δ)
  have hd_bnd : ∀ x : ℝ, c_min ≤ deriv (fun y : ℝ ↦ M * y + c * Real.sin y) x := fun x ↦ by
    rw [deriv_mul_add_sin]; linarith [(abs_le.mp (hcos_bd x)).1]
  have hd_ub : ∀ x : ℝ, deriv (fun y : ℝ ↦ M * y + c * Real.sin y) x ≤ M + Δ := fun x ↦ by
    rw [deriv_mul_add_sin]; linarith [(abs_le.mp (hcos_bd x)).2]
  have hle : ∀ x : ℝ, ε * c_min ≤ ε * deriv (fun y : ℝ ↦ M * y + c * Real.sin y) x :=
    fun x ↦ mul_le_mul_of_nonneg_left (hd_bnd x) hε.le
  refine ⟨hε, hA_cd, hA_bdd, (contDiff_const.mul contDiff_id).add
      (contDiff_const.mul Real.contDiff_sin), ⟨c_min, hc_min, hd_bnd⟩, ⟨M + Δ, hd_ub⟩, hA_pos,
    fun x ↦ (hA1 x).trans (hle x), fun x ↦ (hA2 x).trans (hle x), fun x ↦ ?_⟩
  rw [iteratedDeriv_three_mul_add_sin, abs_mul, abs_neg]
  exact ((mul_le_mul hc_abs (Real.abs_cos_le_one x) (abs_nonneg _) hΔ.le).trans_eq
    (mul_one Δ)).trans (hΔ_le.trans (hle x))

private theorem wellSeparated_sin_pair {ε Δ M : ℝ} {A : Fin 2 → ℝ → ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ)
    (hICT : ∀ k : Fin 2,
      IsEpsICT ε (A k) (fun x : ℝ ↦ M * x + (if k = 0 then Δ else -Δ) * Real.sin x)) :
    IsWellSeparatedICTSuperposition ε Δ A
      (fun k : Fin 2 ↦ fun x : ℝ ↦ M * x + (if k = 0 then Δ else -Δ) * Real.sin x) := by
  rw [isWellSeparatedICTSuperposition_iff]; refine ⟨hε, hΔ, hICT, ?_⟩
  have htrig : ∀ t : ℝ, 1 ≤ |Real.cos t| + |Real.sin t| := fun t ↦ by
    by_contra h; push Not at h
    have h1 : (|Real.cos t| + |Real.sin t|) ^ 2 < 1 := by
      nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]
    have h2 : 1 ≤ (|Real.cos t| + |Real.sin t|) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq t, sq_abs (Real.cos t), sq_abs (Real.sin t),
        abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]
    linarith
  have hpair : ∀ (s t : ℝ), |s| = 1 →
      2 * Δ ≤ |2 * Δ * s * Real.cos t| + |-(2 * Δ * s * Real.sin t)| := fun s t hs ↦ by
    rw [show |2 * Δ * s * Real.cos t| + |-(2 * Δ * s * Real.sin t)| =
        2 * Δ * (|Real.cos t| + |Real.sin t|) by
      simp only [abs_neg, abs_mul, abs_of_pos hΔ, abs_two, hs, mul_one]; ring]
    exact le_mul_of_one_le_right (by positivity) (htrig t)
  have h0f : (fun x : ℝ ↦ M * x + (if (0 : Fin 2) = 0 then Δ else -Δ) * Real.sin x) =
      fun x ↦ M * x + Δ * Real.sin x := by simp
  have h1f : (fun x : ℝ ↦ M * x + (if (1 : Fin 2) = 0 then Δ else -Δ) * Real.sin x) =
      fun x ↦ M * x + (-Δ) * Real.sin x := by ext x; simp [neg_mul]
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h ↦ absurd rfl h, fun _ t ↦ ?_⟩,
    Fin.forall_fin_two.2 ⟨fun _ t ↦ ?_, fun h ↦ absurd rfl h⟩⟩ <;>
    rw [h0f, h1f, deriv_mul_add_sin, deriv_mul_add_sin, iteratedDeriv_two_mul_add_sin,
      iteratedDeriv_two_mul_add_sin]
  · convert hpair 1 t abs_one using 2 <;> ring_nf
  · convert hpair (-1) t (by norm_num) using 2 <;> ring_nf

/-- Non-vacuity for multi-component crossover instantaneous frequencies (`arxiv.tex:568-581`):
for every `0 < ε ≤ 1`, there exist `A, φ : Fin 2 → ℝ → ℝ` with `Δ = ε⁻²` in
`IsWellSeparatedICTSuperposition ε Δ A φ` whose instantaneous frequencies cross at `π / 2`,
paired with the standard Gaussian window `gaussianWindow one_pos`. -/
theorem exists_crossover_wellSeparatedICTSuperposition_and_window {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ (Δ : ℝ) (A φ : Fin 2 → ℝ → ℝ) (G : Fin 3 → ℝ),
      0 < Δ ∧ Real.sqrt Δ = ε⁻¹ ∧
      IsWellSeparatedICTSuperposition ε Δ A φ ∧
      deriv (φ 0) (Real.pi / 2) = deriv (φ 1) (Real.pi / 2) ∧
      HasWindowDecay (gaussianWindow one_pos) G := by
  obtain ⟨G, hG⟩ := exists_hasWindowDecay_gaussianWindow
  let Δ := ε⁻¹ ^ 2; let M := 2 * ε⁻¹ ^ 3; let c_min := ε⁻¹ ^ 3
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  have hεinv : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε_le
  have hΔ_le : Δ ≤ ε * c_min := by
    dsimp only [Δ, c_min]
    rw [show ε⁻¹ ^ 3 = ε⁻¹ * ε⁻¹ ^ 2 by ring, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  let A : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  let φ : Fin 2 → ℝ → ℝ := fun k x ↦ M * x + (if k = 0 then Δ else -Δ) * Real.sin x
  have hICT : ∀ k : Fin 2, IsEpsICT ε (A k) (φ k) := fun k ↦
    isEpsICT_of_sin_phase hε hΔ (by split_ifs <;> simp [abs_of_pos hΔ])
      (by dsimp only [c_min]; positivity)
      (by have : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 3 := by nlinarith
          dsimp only [M, c_min, Δ]; linarith)
      hΔ_le contDiff_const ⟨1, fun _ ↦ by norm_num⟩ (fun _ ↦ zero_lt_one)
      (fun _ ↦ by dsimp only [A]; rw [deriv_const, abs_zero]; positivity)
      (fun _ ↦ by dsimp only [A]; rw [iteratedDeriv_const]; simp only [OfNat.ofNat_ne_zero,
        ↓reduceIte, abs_zero]; positivity)
  have hcross : deriv (φ 0) (Real.pi / 2) = deriv (φ 1) (Real.pi / 2) := by
    have h0 : φ 0 = fun x ↦ M * x + Δ * Real.sin x := by ext x; dsimp only [φ]; rw [ite_eq_left rfl]
    have h1 : φ 1 = fun x ↦ M * x + (-Δ) * Real.sin x := by
      ext x; dsimp only [φ]; rw [ite_eq_right (by decide)]
    rw [h0, h1, deriv_mul_add_sin, deriv_mul_add_sin, Real.cos_pi_div_two, mul_zero, mul_zero]
  exact ⟨Δ, A, φ, G, hΔ, Real.sqrt_sq (inv_nonneg.mpr hε.le),
    wellSeparated_sin_pair hε hΔ hICT, hcross, hG⟩

/-- Any well-separated `K`-component `ε`-ICT superposition with `K ≥ 2` forces at least one
component's instantaneous frequency to reach `supNormReal (deriv (φ k)) ≥ 2 Δ`. -/
theorem max_supNorm_deriv_phi_ge_of_wellSeparated {K : ℕ} (hK : 2 ≤ K) {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) :
    ∃ k : Fin K, 2 * Δ ≤ supNormReal (deriv (φ k)) := by
  by_contra h; push Not at h
  let k₀ : Fin K := ⟨0, by omega⟩; let k₁ : Fin K := ⟨1, by omega⟩
  have hkne : k₀ ≠ k₁ := by intro heq; simp [k₀, k₁] at heq
  let M := max (supNormReal (deriv (φ k₀))) (supNormReal (deriv (φ k₁))); let d := 2 * Δ - M
  have hd : 0 < d := sub_pos.mpr (max_lt (h k₀) (h k₁))
  let g : ℝ → ℝ := fun t ↦ deriv (φ k₀) t - deriv (φ k₁) t
  let g' : ℝ → ℝ := fun t ↦ iteratedDeriv 2 (φ k₀) t - iteratedDeriv 2 (φ k₁) t
  have hg_bnd : ∀ t : ℝ, |g t| ≤ M := fun t ↦ by
    have := (hWS.ict k₀).deriv_phi_pos t; have := (hWS.ict k₁).deriv_phi_pos t
    have h0 : deriv (φ k₀) t ≤ M :=
      ((le_abs_self _).trans (abs_le_supNormReal (hWS.ict k₀).bdd_deriv_phi t)).trans
        (le_max_left _ _)
    have h1 : deriv (φ k₁) t ≤ M :=
      ((le_abs_self _).trans (abs_le_supNormReal (hWS.ict k₁).bdd_deriv_phi t)).trans
        (le_max_right _ _)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hg'_bnd : ∀ t : ℝ, d ≤ |g' t| := fun t ↦ by
    have := hWS.sep hkne t; have := hg_bnd t; dsimp only [d, g, g']; linarith
  have hd_cd : ∀ k : Fin K, ContDiff ℝ 2 (deriv (φ k)) := fun k ↦
    (contDiff_succ_iff_deriv.mp ((hWS.ict k).contDiff_phi : ContDiff ℝ (2 + 1 : ℕ) (φ k))).2.2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    convert (((hd_cd k₀).differentiable (by norm_num) t).hasDerivAt.sub
      ((hd_cd k₁).differentiable (by norm_num) t).hasDerivAt) using 1
    simp only [g', iteratedDeriv_succ, iteratedDeriv_zero]
  have hg'_cont : Continuous g' :=
    ((hd_cd k₀).continuous_deriv (by norm_num) |>.congr fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]).sub
    ((hd_cd k₁).continuous_deriv (by norm_num) |>.congr fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one])
  let T := (2 * M + 1) / d
  have hM_nn : 0 ≤ M := le_trans (supNormReal_nonneg _) (le_max_left _ _)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hftc : g T - g 0 = ∫ t in (0 : ℝ)..T, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      (hg'_cont.intervalIntegrable 0 T)).symm
  have hdiff : |g T - g 0| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hg_bnd T, hg_bnd 0])
  have h0_ne : g' 0 ≠ 0 := fun h0 ↦ by have := hg'_bnd 0; rw [h0, abs_zero] at this; linarith
  have hdT : d * T = 2 * M + 1 := mul_div_cancel₀ _ hd.ne'
  rcases lt_or_gt_of_ne h0_ne with h0 | h0
  · have hneg : ∀ t ∈ Set.Icc 0 T, g' t ≤ -d := fun t ht ↦ by
      have ht_neg : g' t < 0 := by
        by_contra hge; push Not at hge
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc ht.1 (hg'_cont.continuousOn.mono
          (Set.Icc_subset_Icc_right ht.2)) ⟨h0.le, hge⟩
        have := hg'_bnd c; rw [hc, abs_zero] at this; linarith
      linarith [hg'_bnd t, abs_of_neg ht_neg]
    have : g T - g 0 ≤ -(d * T) := by
      rw [hftc, show -(d * T) = ∫ _ in (0 : ℝ)..T, (-d) by simp [mul_comm]]
      exact intervalIntegral.integral_mono_on hT.le (hg'_cont.intervalIntegrable 0 T)
        (continuous_const.intervalIntegrable 0 T) hneg
    linarith [(abs_le.mp hdiff).1]
  · have hpos : ∀ t ∈ Set.Icc 0 T, d ≤ g' t := fun t ht ↦ by
      have ht_pos : 0 < g' t := by
        by_contra hle; push Not at hle
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc' ht.1 (hg'_cont.continuousOn.mono
          (Set.Icc_subset_Icc_right ht.2)) ⟨hle, h0.le⟩
        have := hg'_bnd c; rw [hc, abs_zero] at this; linarith
      linarith [hg'_bnd t, abs_of_pos ht_pos]
    have : d * T ≤ g T - g 0 := by
      rw [hftc, show d * T = ∫ _ in (0 : ℝ)..T, d by simp [mul_comm]]
      exact intervalIntegral.integral_mono_on hT.le (continuous_const.intervalIntegrable 0 T)
        (hg'_cont.intervalIntegrable 0 T) hpos
    linarith [(abs_le.mp hdiff).2]

/-- Failure of the `ε` smallness condition in `arxiv.tex:1273` for every `K ≥ 2` well-separated
`ε`-ICT superposition whenever `√Δ = ε⁻¹` and `ε < (2 * windowMoment g 1) ^ (6 / 7)`. -/
theorem not_exists_small_eps_of_two_comp {K : ℕ} (hK : 2 ≤ K) {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G)
    (hΔ : Real.sqrt Δ = ε⁻¹) (hm1 : 0 < windowMoment g 1)
    (hε_lt : ε < (2 * windowMoment g 1) ^ (6 / 7 : ℝ)) (t : ℝ) :
    ¬ (ε ≤ (∑ k : Fin K, ictErrorE g G (A k) (φ k) 0 t) ^ (-(6 / 5 : ℝ))) := by
  intro hle
  obtain ⟨k₀, hk₀⟩ := max_supNorm_deriv_phi_ge_of_wellSeparated hK hWS
  have hε := hWS.eps_pos; have hΔ_eq : Δ = ε⁻¹ ^ 2 := by rw [← hΔ, Real.sq_sqrt hWS.delta_pos.le]
  let S := ∑ k : Fin K, ictErrorE g G (A k) (φ k) 0 t
  have hk₀_le : 2 * windowMoment g 1 * ε⁻¹ ^ 2 ≤ ictErrorE g G (A k₀) (φ k₀) 0 t := by
    rw [ictErrorE_def]; simp only [Fin.val_zero, zero_add]
    have hG0 := ((hasWindowDecay_iff g G).mp hG 0).1.le; have hm3 := windowMoment_nonneg g 3
    have hsup := supNormReal_nonneg (deriv (φ k₀)); have hApos := ((hWS.ict k₀).A_pos t).le
    calc 2 * windowMoment g 1 * ε⁻¹ ^ 2 = (2 * Δ) * windowMoment g 1 := by rw [hΔ_eq]; ring
      _ ≤ supNormReal (deriv (φ k₀)) * windowMoment g 1 := mul_le_mul_of_nonneg_right hk₀ hm1.le
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hS_ge : 2 * windowMoment g 1 * ε⁻¹ ^ 2 ≤ S :=
    hk₀_le.trans (Finset.single_le_sum (fun k _ ↦ ictErrorE_nonneg (hWS.ict k) hG 0 t)
      (Finset.mem_univ k₀))
  have hb : 0 < 2 * windowMoment g 1 * ε⁻¹ ^ 2 := by positivity
  have hmul : ε ≤ (2 * windowMoment g 1) ^ (-(6 / 5 : ℝ)) * ε ^ (12 / 5 : ℝ) := by
    refine hle.trans ((by
      rw [Real.rpow_neg (hb.trans_le hS_ge).le, Real.rpow_neg hb.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hb _) (Real.rpow_le_rpow hb.le hS_ge (by norm_num)) :
      S ^ (-(6 / 5 : ℝ)) ≤ (2 * windowMoment g 1 * ε⁻¹ ^ 2) ^ (-(6 / 5 : ℝ))).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), show ε⁻¹ ^ 2 = ε ^ (-2 : ℝ) by
      rw [Real.rpow_neg hε.le, inv_pow, ← Real.rpow_natCast]; norm_num, ← Real.rpow_mul hε.le]
    norm_num
  have hpow_ge : (2 * windowMoment g 1) ^ (6 / 5 : ℝ) ≤ ε ^ (7 / 5 : ℝ) := by
    have hstep := mul_le_mul_of_nonneg_left hmul
      (Real.rpow_pos_of_pos (by positivity : 0 < 2 * windowMoment g 1) (6 / 5 : ℝ)).le
    have hcan : (2 * windowMoment g 1) ^ (6 / 5 : ℝ) * (2 * windowMoment g 1) ^ (-(6 / 5 : ℝ)) =
        1 := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hsp : ε * ε ^ (7 / 5 : ℝ) = ε ^ (12 / 5 : ℝ) := by
      nth_rw 1 [← Real.rpow_one ε]; rw [← Real.rpow_add hε]; norm_num
    rw [← mul_assoc, hcan, one_mul, ← hsp, mul_comm _ ε] at hstep
    exact le_of_mul_le_mul_left hstep hε
  have hpow_lt : ε ^ (7 / 5 : ℝ) < (2 * windowMoment g 1) ^ (6 / 5 : ℝ) :=
    (Real.rpow_lt_rpow hε.le hε_lt (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul (by positivity)]; norm_num); linarith

private theorem integrable_gaussian_mul_cexp_sin (ω : ℝ) :
    Integrable (fun y : ℝ ↦ (Real.exp (-Real.pi * y ^ 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ω * Real.sin y)) volume := by
  refine (integrable_exp_neg_mul_sq Real.pi_pos).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp Real.continuous_sin)))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show (2 * Real.pi * Complex.I * (ω : ℂ) * (Real.sin y : ℂ) : ℂ) =
        2 * Real.pi * Complex.I * ((ω * Real.sin y : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul_real, mul_one]

private theorem gaussian_tail_Ioi_bound :
    ∫ y in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * y ^ 2) ≤ 1 / 100 := by
  let F : ℝ → ℝ := fun y ↦ -(1 / (2 * Real.pi)) * Real.exp (-Real.pi * y ^ 2)
  have hFd : ∀ y ∈ Set.Ici (1 : ℝ), HasDerivAt F (y * Real.exp (-Real.pi * y ^ 2)) y := fun y _ ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ -Real.pi * u ^ 2) (-2 * Real.pi * y) y := by
      convert ((hasDerivAt_pow 2 y).const_mul (-Real.pi)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    convert (ha.exp.const_mul (-(1 / (2 * Real.pi)))) using 1; field_simp [Real.pi_ne_zero]
  have hFn : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ y * Real.exp (-Real.pi * y ^ 2) := fun y hy ↦
    mul_nonneg (by linarith [Set.mem_Ioi.mp hy]) (Real.exp_pos _).le
  have hFt : Tendsto F atTop (𝓝 0) := by
    have hbot := (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg
      (neg_lt_zero.mpr Real.pi_pos)
    simpa [F] using (Real.tendsto_exp_atBot.comp hbot).const_mul (-(1 / (2 * Real.pi)))
  have hmono : ∫ y in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * y ^ 2) ≤
      Real.exp (-Real.pi) / (2 * Real.pi) := by
    rw [show Real.exp (-Real.pi) / (2 * Real.pi) =
        ∫ y in Set.Ioi (1 : ℝ), y * Real.exp (-Real.pi * y ^ 2) by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hFd hFn hFt]
      dsimp only [F]; simp only [one_pow, mul_one]; ring]
    exact setIntegral_mono_on (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
      (integrableOn_Ioi_deriv_of_nonneg' hFd hFn hFt) measurableSet_Ioi fun y hy ↦
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (Set.mem_Ioi.mp hy).le
        (Real.exp_pos _).le)
  have hexp3 : (92 / 5 : ℝ) ≤ Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; exact hsum
  have hexp_pi : Real.exp (-Real.pi) ≤ 5 / 92 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by positivity) (hexp3.trans (Real.exp_le_exp.mpr Real.pi_gt_three.le))).trans
      (by norm_num)
  have hdiv : Real.exp (-Real.pi) / (2 * Real.pi) ≤ (5 / 92) / (2 * 3) :=
    div_le_div₀ (by positivity) hexp_pi (by norm_num)
      (mul_le_mul_of_nonneg_left Real.pi_gt_three.le (by norm_num))
  linarith

private theorem oscillatory_gaussian_sin_le {ω : ℝ} (hω : 10 ^ 12 ≤ |ω|) :
    ‖∫ y : ℝ, (Real.exp (-Real.pi * y ^ 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ω * Real.sin y)‖ ≤ 1 / 20 := by
  let H : ℝ → ℂ := fun y ↦ (Real.exp (-Real.pi * y ^ 2) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ω * Real.sin y)
  have hH_norm : ∀ y : ℝ, ‖H y‖ = Real.exp (-Real.pi * y ^ 2) := fun y ↦ by
    dsimp only [H]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show (2 * Real.pi * Complex.I * (ω : ℂ) * (Real.sin y : ℂ) : ℂ) =
        2 * Real.pi * Complex.I * ((ω * Real.sin y : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul_real, mul_one]
  have hsplit := (integral_add_compl (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
    (integrable_gaussian_mul_cexp_sin ω)).symm
  have htail : ‖∫ y in (Set.Icc (-1 : ℝ) 1)ᶜ, H y‖ ≤ 1 / 50 := by
    have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1) ∪ Set.Ioi 1 := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and_or, not_le]
    have hdisj : Disjoint (Set.Iio (-1 : ℝ)) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2]
    have hint : ∀ s : Set ℝ, IntegrableOn (fun y : ℝ ↦ Real.exp (-Real.pi * y ^ 2)) s :=
      fun _ ↦ (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
    have htail_eq : ∫ y in (Set.Icc (-1 : ℝ) 1)ᶜ, Real.exp (-Real.pi * y ^ 2) =
        2 * ∫ y in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * y ^ 2) := by
      rw [hcompl, setIntegral_union hdisj measurableSet_Ioi (hint _) (hint _),
        show ∫ y in Set.Iio (-1 : ℝ), Real.exp (-Real.pi * y ^ 2) =
            ∫ y in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * y ^ 2) by
          conv_lhs => rw [← integral_Iic_eq_integral_Iio,
            show (fun y : ℝ ↦ Real.exp (-Real.pi * y ^ 2)) =
              fun y : ℝ ↦ Real.exp (-Real.pi * (-y) ^ 2) by ext y; ring_nf,
            integral_comp_neg_Iic (-1) (fun y : ℝ ↦ Real.exp (-Real.pi * y ^ 2)), neg_neg]]
      ring
    calc ‖∫ y in (Set.Icc (-1 : ℝ) 1)ᶜ, H y‖
        ≤ ∫ y in (Set.Icc (-1 : ℝ) 1)ᶜ, Real.exp (-Real.pi * y ^ 2) :=
          (norm_integral_le_integral_norm _).trans_eq
            (setIntegral_congr_fun measurableSet_Icc.compl fun y _ ↦ hH_norm y)
      _ ≤ 1 / 50 := by rw [htail_eq]; linarith [gaussian_tail_Ioi_bound]
  have hcos_gt : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, 1 / 2 < Real.cos y := fun y hy ↦ by
    have hy_abs : |y| ≤ 1 := abs_le.mpr (Set.mem_Icc.mp (by simpa [Set.uIcc_of_le] using hy))
    rw [← Real.cos_abs y, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨abs_nonneg y, hy_abs.trans (by linarith [Real.pi_gt_three])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (hy_abs.trans_lt (by linarith [Real.pi_gt_three]))
  let φ₀ : ℝ → ℂ := fun y ↦ ((Real.exp (-Real.pi * y ^ 2) / Real.cos y : ℝ) : ℂ)
  let φ₀' : ℝ → ℂ := fun y ↦ ((Real.exp (-Real.pi * y ^ 2) *
    (-2 * Real.pi * y * Real.cos y + Real.sin y) / Real.cos y ^ 2 : ℝ) : ℂ)
  let E : ℝ → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * ω * Real.sin y)
  have hP_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ φ₀ u * E u) (φ₀' y * E y + (2 * Real.pi * Complex.I * ω) * H y) y :=
    fun y hy ↦ by
      have hcos_ne : Real.cos y ≠ 0 := (by linarith [hcos_gt y hy] : 0 < Real.cos y).ne'
      have hnum : HasDerivAt (fun u : ℝ ↦ Real.exp (-Real.pi * u ^ 2))
          ((-2 * Real.pi * y) * Real.exp (-Real.pi * y ^ 2)) y := by
        convert ((hasDerivAt_pow 2 y).const_mul (-Real.pi)).exp using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      have hφ_r : HasDerivAt (fun u : ℝ ↦ Real.exp (-Real.pi * u ^ 2) / Real.cos u)
          (Real.exp (-Real.pi * y ^ 2) *
            (-2 * Real.pi * y * Real.cos y + Real.sin y) / Real.cos y ^ 2) y := by
        convert hnum.div (Real.hasDerivAt_cos y) hcos_ne using 1; ring
      have hE_c : HasDerivAt E (2 * Real.pi * Complex.I * ω * (Real.cos y : ℂ) * E y) y := by
        convert (((Real.hasDerivAt_sin y).ofReal_comp).const_mul
          (2 * Real.pi * Complex.I * ω)).cexp using 1; ring
      rw [show (2 * Real.pi * Complex.I * ω) * H y =
          φ₀ y * (2 * Real.pi * Complex.I * ω * (Real.cos y : ℂ) * E y) by
        dsimp only [φ₀, H, E]
        rw [Complex.ofReal_div, show (2 * Real.pi * Complex.I * (ω : ℂ)) *
              ((Real.exp (-Real.pi * y ^ 2) : ℂ) * E y) = (Real.exp (-Real.pi * y ^ 2) : ℂ) *
              ((2 * Real.pi * Complex.I * ω * (Real.cos y : ℂ)) / (Real.cos y : ℂ)) * E y by
            rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hcos_ne)]; ring]
        dsimp only [E]; ring]; exact hφ_r.ofReal_comp.mul hE_c
  have hφ'_cont : ContinuousOn (fun y : ℝ ↦ φ₀' y * E y) (Set.uIcc (-1 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop)
      (Real.continuous_cos.pow 2).continuousOn fun y hy ↦ pow_ne_zero 2
        (by linarith [hcos_gt y hy] : 0 < Real.cos y).ne')).mul
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp Real.continuous_sin))).continuousOn)
  have hH_cont : ContinuousOn (fun y : ℝ ↦ (2 * Real.pi * Complex.I * ω) * H y)
      (Set.uIcc (-1 : ℝ) 1) :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp (by fun_prop)))).continuousOn
  have hden_ne : (2 * Real.pi * Complex.I * (ω : ℂ)) ≠ 0 := by
    have : ω ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hω; norm_num at hω
    simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
  have hint_eq : ∫ y in (-1 : ℝ)..1, H y =
      (φ₀ 1 * E 1 - φ₀ (-1) * E (-1) - ∫ y in (-1 : ℝ)..1, φ₀' y * E y) /
        (2 * Real.pi * Complex.I * ω) := by
    have hftc : φ₀ 1 * E 1 - φ₀ (-1) * E (-1) = (∫ y in (-1 : ℝ)..1, φ₀' y * E y) +
        (2 * Real.pi * Complex.I * ω) * ∫ y in (-1 : ℝ)..1, H y := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hφ'_cont.intervalIntegrable hH_cont.intervalIntegrable]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
        (hφ'_cont.add hH_cont).intervalIntegrable).symm
    rw [eq_div_iff hden_ne]; linear_combination -hftc
  have hE_norm : ∀ y : ℝ, ‖E y‖ = 1 := fun y ↦ by
    dsimp only [E]; rw [show (2 * Real.pi * Complex.I * (ω : ℂ) * (Real.sin y : ℂ) : ℂ) =
      2 * Real.pi * Complex.I * ((ω * Real.sin y : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul_real]
  have hexp1 : ∀ y : ℝ, |Real.exp (-Real.pi * y ^ 2)| ≤ 1 := fun y ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [Real.pi_pos, sq_nonneg y]
  have hφ_bd : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, ‖φ₀ y * E y‖ ≤ 2 := fun y hy ↦ by
    rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hcos : 1 / 2 ≤ |Real.cos y| := by
      have := (hcos_gt y hy).le; rwa [abs_of_nonneg (by linarith)]
    exact (div_le_div₀ zero_le_one (hexp1 y) (by norm_num) hcos).trans_eq (by norm_num)
  have hφ'_bd : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, ‖φ₀' y * E y‖ ≤ 36 := fun y hy ↦ by
    have hy_abs : |y| ≤ 1 := abs_le.mpr (Set.mem_Icc.mp (by simpa [Set.uIcc_of_le] using hy))
    rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
    have hprod : 2 * Real.pi * |y| * |Real.cos y| ≤ 2 * 4 * 1 * 1 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_lt_four.le zero_le_two) hy_abs
        (abs_nonneg y) (by norm_num)) (Real.abs_cos_le_one y) (abs_nonneg _) (by positivity)
    have hnum_le : |-2 * Real.pi * y * Real.cos y + Real.sin y| ≤ 9 := by
      have h1 := abs_add_le (-2 * Real.pi * y * Real.cos y) (Real.sin y)
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos] at h1
      linarith [Real.abs_sin_le_one y]
    have hden_ge : 1 / 4 ≤ |Real.cos y ^ 2| := by
      rw [abs_pow, abs_of_nonneg (by linarith [hcos_gt y hy])]; nlinarith [hcos_gt y hy]
    exact (div_le_div₀ (by norm_num) (mul_le_mul (hexp1 y) hnum_le (abs_nonneg _) zero_le_one)
      (by norm_num) hden_ge).trans_eq (by norm_num)
  have hcore : ‖∫ y in Set.Icc (-1 : ℝ) 1, H y‖ ≤ 1 / 1000 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hint_eq, norm_div]
    have h3 : ‖∫ y in (-1 : ℝ)..1, φ₀' y * E y‖ ≤ 72 :=
      (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
        hφ'_bd y (Set.uIoc_subset_uIcc hy)).trans (by norm_num)
    have hnum : ‖φ₀ 1 * E 1 - φ₀ (-1) * E (-1) - ∫ y in (-1 : ℝ)..1, φ₀' y * E y‖ ≤ 76 := by
      have h1 := hφ_bd 1 Set.right_mem_uIcc; have h2 := hφ_bd (-1) Set.left_mem_uIcc
      linarith [norm_sub_le (φ₀ 1 * E 1 - φ₀ (-1) * E (-1)) (∫ y in (-1 : ℝ)..1, φ₀' y * E y),
        norm_sub_le (φ₀ 1 * E 1) (φ₀ (-1) * E (-1))]
    have hden : 6 * 10 ^ 12 ≤ ‖(2 * Real.pi * Complex.I * (ω : ℂ))‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]; nlinarith [Real.pi_gt_three]
    exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)
  calc ‖∫ y : ℝ, H y‖ = ‖(∫ y in Set.Icc (-1 : ℝ) 1, H y) + ∫ y in (Set.Icc (-1 : ℝ) 1)ᶜ, H y‖ :=
        by rw [hsplit]
    _ ≤ ‖∫ y in Set.Icc (-1 : ℝ) 1, H y‖ + ‖∫ y in (Set.Icc (-1 : ℝ) 1)ᶜ, H y‖ := norm_add_le _ _
    _ ≤ 1 / 20 := by linarith

/-- Constructive multi-component (`K ≥ 2`) disproof of literal `Theorem 1` (`\label{maintheorem}`,
`arxiv.tex:568-581`) under standard Lean axioms: for `K = 2` and the Gaussian window
`g₀(x) = exp(-π x²)`, arbitrarily small `ε > 0` admit well-separated crossover `ε`-ICT
superpositions with `√Δ = ε⁻¹` and amplitudes in `[1 / 100, 3]` such that `‖T_f^{(g₀)}‖`
exceeds `ε^(1/6)` outside both resonant zones. -/
theorem maintheorem_disproof :
    ∃ (K : ℕ) (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ),
      ∃ (hK : 2 ≤ K), HasWindowDecay g G ∧
        ∀ ε₀ : ℝ, 0 < ε₀ →
          ∃ (ε Δ : ℝ) (A φ : Fin K → ℝ → ℝ)
            (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
            (t₀ t ξ lam : ℝ),
            ε ≤ ε₀ ∧ Real.sqrt Δ = ε⁻¹ ∧
            deriv (φ ⟨0, by omega⟩) t₀ = deriv (φ ⟨1, by omega⟩) t₀ ∧
            (∀ k x, 1 / 100 ≤ A k x ∧ A k x ≤ 3) ∧
            (∀ k : Fin K, (t, ξ, lam) ∉ resonantZone (φ k) Δ) ∧
            ε ^ (1 / 6 : ℝ) <
              ‖chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam‖ := by
  obtain ⟨G, hG⟩ := exists_hasWindowDecay_gaussianWindow
  refine ⟨2, gaussianWindow one_pos, G, le_rfl, hG, fun ε₀ hε₀ ↦ ?_⟩
  let ε := min (ε₀ / 2) (1 / 10 ^ 6); have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (by linarith)
  have hε6 : ε ≤ (1 / 10 : ℝ) ^ 6 := (min_le_right _ _).trans (by norm_num)
  have hεinv : 10 ^ 6 ≤ ε⁻¹ := (le_inv_comm₀ (by positivity) hε).mpr (hε6.trans_eq (by norm_num))
  let Δ := ε⁻¹ ^ 2; let M := 300 * ε⁻¹ ^ 5; let c_min := 299 * ε⁻¹ ^ 5
  have hΔ : 0 < Δ := pow_pos (inv_pos.mpr hε) 2; have h1_εinv : 1 ≤ ε⁻¹ := by linarith
  have hΔ_ge : 10 ^ 12 ≤ Δ := by dsimp only [Δ]; nlinarith
  have hε_cmin : ε * c_min = 299 * ε⁻¹ ^ 4 := by
    dsimp only [c_min]
    rw [show ε * (299 * ε⁻¹ ^ 5) = 299 * (ε * ε⁻¹) * ε⁻¹ ^ 4 by ring,
      mul_inv_cancel₀ hε.ne', mul_one]
  have hpow : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 4 := pow_le_pow_right₀ h1_εinv (by norm_num)
  have hΔ_εc : Δ ≤ ε * c_min := by rw [hε_cmin]; dsimp only [Δ]; linarith
  let u : ℝ → ℝ := fun x ↦ 2 * Real.pi * Δ * Real.sin x
  let A₀ : ℝ → ℝ := fun x ↦ 2 + Real.cos (u x)
  let A : Fin 2 → ℝ → ℝ := fun k x ↦ if k = 0 then A₀ x else 1 / 100
  let φ : Fin 2 → ℝ → ℝ := fun k x ↦ M * x + (if k = 0 then Δ else -Δ) * Real.sin x
  have hA₀_d1 : ∀ x : ℝ, deriv A₀ x = -Real.sin (u x) * (2 * Real.pi * Δ * Real.cos x) := fun x ↦ by
    have hu := (Real.hasDerivAt_sin x).const_mul (2 * Real.pi * Δ)
    exact (by convert (hasDerivAt_const x (2 : ℝ)).add hu.cos using 1; ring :
      HasDerivAt A₀ (-Real.sin (u x) * (2 * Real.pi * Δ * Real.cos x)) x).deriv
  have hA₀_d2 : ∀ x : ℝ, iteratedDeriv 2 A₀ x =
      -Real.cos (u x) * (2 * Real.pi * Δ * Real.cos x) ^ 2 +
        Real.sin (u x) * (2 * Real.pi * Δ * Real.sin x) := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hA₀_d1]
    have h1 : HasDerivAt (fun y : ℝ ↦ -Real.sin (u y))
        (-(Real.cos (u x) * (2 * Real.pi * Δ * Real.cos x))) x :=
      (((Real.hasDerivAt_sin x).const_mul (2 * Real.pi * Δ)).sin).neg
    convert (h1.mul ((Real.hasDerivAt_cos x).const_mul (2 * Real.pi * Δ))).deriv using 1; ring
  have hA_0 : A 0 = A₀ := funext fun x ↦ by dsimp only [A]; rw [ite_eq_left rfl]
  have hA_1 : A 1 = fun _ ↦ (1 / 100 : ℝ) := funext fun x ↦ by
    dsimp only [A]; rw [ite_eq_right (by decide)]
  have hA_bnds : ∀ k x, 1 / 100 ≤ A k x ∧ A k x ≤ 3 := Fin.forall_fin_two.2 ⟨fun x ↦ by
    rw [hA_0]; dsimp only [A₀]
    constructor <;> linarith [Real.cos_le_one (u x), Real.neg_one_le_cos (u x)],
    fun x ↦ by rw [hA_1]; constructor <;> norm_num⟩
  have hM_lo : c_min ≤ M - Δ := by
    have : Δ ≤ ε⁻¹ ^ 5 := pow_le_pow_right₀ h1_εinv (by norm_num); dsimp only [M, c_min]; linarith
  have hICT : ∀ k : Fin 2, IsEpsICT ε (A k) (φ k) := Fin.forall_fin_two.2 ⟨by
    have hA₀_bnds : ∀ x : ℝ, 1 / 100 ≤ A₀ x ∧ A₀ x ≤ 3 := fun x ↦ by simpa [hA_0] using hA_bnds 0 x
    rw [hA_0]; refine isEpsICT_of_sin_phase hε hΔ (by simp [abs_of_pos hΔ])
      (by dsimp only [c_min]; positivity) hM_lo hΔ_εc
      (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul Real.contDiff_sin)))
      ⟨3, fun x ↦ abs_le.mpr ⟨by linarith [(hA₀_bnds x).1], (hA₀_bnds x).2⟩⟩
      (fun x ↦ by linarith [(hA₀_bnds x).1]) (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [hA₀_d1, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * Δ)]
      have hb1 : |Real.sin (u x)| * (2 * Real.pi * Δ * |Real.cos x|) ≤ 2 * Real.pi * Δ :=
        (mul_le_mul (Real.abs_sin_le_one (u x))
          (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one x)) (by positivity)
          zero_le_one).trans_eq (one_mul _)
      rw [hε_cmin]; dsimp only [Δ] at hb1 ⊢; nlinarith [Real.pi_lt_four, hpow]
    · rw [hA₀_d2]
      have ht1 : |-Real.cos (u x) * (2 * Real.pi * Δ * Real.cos x) ^ 2| ≤
          (2 * Real.pi * Δ) ^ 2 := by
        rw [abs_mul, abs_neg, abs_pow, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * Δ)]
        exact (mul_le_mul (Real.abs_cos_le_one _) (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (by positivity)) 2) (sq_nonneg _)
          zero_le_one).trans_eq (by ring)
      have ht2 : |Real.sin (u x) * (2 * Real.pi * Δ * Real.sin x)| ≤ 2 * Real.pi * Δ := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * Δ)]
        exact (mul_le_mul (Real.abs_sin_le_one _) (mul_le_mul_of_nonneg_left
          (Real.abs_sin_le_one x) (by positivity)) (by positivity) zero_le_one).trans_eq (by ring)
      have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      rw [hε_cmin]; dsimp only [Δ] at hsum
      rw [show (2 * Real.pi * ε⁻¹ ^ 2) ^ 2 = 4 * Real.pi ^ 2 * ε⁻¹ ^ 4 by ring] at hsum
      nlinarith [Real.pi_lt_four, Real.pi_pos, hpow],
    by rw [hA_1]; exact isEpsICT_of_sin_phase hε hΔ (by simp [abs_of_pos hΔ])
        (by dsimp only [c_min]; positivity) hM_lo hΔ_εc contDiff_const ⟨3, fun _ ↦ by norm_num⟩
        (fun _ ↦ by norm_num) (fun _ ↦ by rw [deriv_const, abs_zero]; positivity)
        (fun _ ↦ by rw [iteratedDeriv_const]; norm_num; positivity)⟩
  have hWS := wellSeparated_sin_pair hε hΔ hICT
  have hφ0 : φ 0 = fun x ↦ M * x + Δ * Real.sin x :=
    funext fun x ↦ by dsimp only [φ]; rw [ite_eq_left rfl]
  have hφ1 : φ 1 = fun x ↦ M * x + (-Δ) * Real.sin x :=
    funext fun x ↦ by dsimp only [φ]; rw [ite_eq_right (by decide)]
  refine ⟨ε, Δ, A, φ, hWS, Real.pi / 2, Real.pi, M, 0, hε_le_ε₀,
    Real.sqrt_sq (inv_nonneg.mpr hε.le), ?_, hA_bnds, ?_, ?_⟩
  · change deriv (φ 0) (Real.pi / 2) = deriv (φ 1) (Real.pi / 2)
    rw [hφ0, hφ1, deriv_mul_add_sin, deriv_mul_add_sin, Real.cos_pi_div_two, mul_zero, mul_zero]
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [mem_resonantZone_iff]
    · rw [hφ0, deriv_mul_add_sin, iteratedDeriv_two_mul_add_sin, Real.cos_pi, Real.sin_pi]
      simp [abs_of_pos hΔ]
    · rw [hφ1, deriv_mul_add_sin, iteratedDeriv_two_mul_add_sin, Real.cos_pi, Real.sin_pi]
      simp [abs_of_pos hΔ]
  · have hmom : windowMoment (gaussianWindow one_pos) 0 = 1 := by
      rw [windowMoment_apply, show (fun x : ℝ ↦ |x| ^ 0 * ‖gaussianWindow one_pos x‖) =
          fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) by
        ext x; rw [pow_zero, one_mul, gaussianWindow_apply,
          show (-Real.pi * (1 : ℝ) * (x : ℂ) ^ 2 : ℂ) = ((-Real.pi * x ^ 2 : ℝ) : ℂ) by
            push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le], integral_gaussian Real.pi,
        div_self Real.pi_ne_zero, Real.sqrt_one]
    have hT1 : ‖chirpletTransform (ictComponentDistribution (hWS.ict 1))
        (gaussianWindow one_pos) Real.pi M 0‖ ≤ 1 / 100 := by
      rw [chirpletTransform_ictComponentDistribution_apply]
      have hb := norm_integral_mul_chirpWindow_le (continuous_ictComponent (hWS.ict 1)) Real.pi
        (fun x ↦ by
          rw [norm_ictComponent_of_pos ((hWS.ict 1).A_pos x), pow_zero, mul_one, hA_1])
        (gaussianWindow one_pos) 0 M 0
      rw [ictMulXSchwartz_zero_eq, Nat.zero_add, hmom, mul_one] at hb; exact hb
    let gJ : ℝ → ℝ → ℂ := fun ω y ↦ (Real.exp (-Real.pi * y ^ 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ω * Real.sin y)
    let J : ℝ → ℂ := fun ω ↦ ∫ y : ℝ, gJ ω y
    have hJ0 : J 0 = 1 := by
      dsimp only [J, gJ]
      rw [show (fun y : ℝ ↦ (Real.exp (-Real.pi * y ^ 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ) * Real.sin y)) =
          fun y : ℝ ↦ ((Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) by ext y; simp,
        integral_complex_ofReal, integral_gaussian Real.pi, div_self Real.pi_ne_zero,
        Real.sqrt_one, Complex.ofReal_one]
    have hJ1 : ‖J (-Δ)‖ ≤ 1 / 20 :=
      oscillatory_gaussian_sin_le (by rw [abs_neg, abs_of_pos hΔ]; exact hΔ_ge)
    have hJ2 : ‖J (-(2 * Δ))‖ ≤ 1 / 20 :=
      oscillatory_gaussian_sin_le (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    have hT0_eq : chirpletTransform (ictComponentDistribution (hWS.ict 0))
        (gaussianWindow one_pos) Real.pi M 0 =
        Complex.exp (2 * Real.pi * Complex.I * M * Real.pi) *
          ((1 / 2 : ℂ) * J 0 + 2 * J (-Δ) + (1 / 2 : ℂ) * J (-(2 * Δ))) := by
      rw [chirpletTransform_ictComponentDistribution_apply,
        ← MeasureTheory.integral_sub_right_eq_self _ (-Real.pi)]
      trans ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * M * Real.pi) *
          ((1 / 2 : ℂ) * gJ 0 y + 2 * gJ (-Δ) y + (1 / 2 : ℂ) * gJ (-(2 * Δ)) y)
      · refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        beta_reduce
        simp only [sub_neg_eq_add, add_sub_cancel_right, Complex.ofReal_zero, mul_zero, zero_mul,
          sub_zero, ictComponent_apply, ite_true]
        rw [show ((y + Real.pi : ℝ) : ℂ) - (Real.pi : ℂ) = (y : ℂ) by push_cast; ring]
        let θ := 2 * Real.pi * Δ * Real.sin (y + Real.pi); have hsin := Real.sin_add_pi y
        let Eθ := Complex.exp ((θ : ℂ) * Complex.I); let Em := Complex.exp (-(θ : ℂ) * Complex.I)
        let Emul := Complex.exp (2 * Real.pi * Complex.I * M * Real.pi)
        have hcos : (A 0 (y + Real.pi) : ℂ) = 2 + (Eθ + Em) / 2 := by
          rw [hA_0]; dsimp only [A₀, u, θ, Eθ, Em]
          rw [Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_cos]; rfl
        have hstar : star (gaussianWindow one_pos y) = (Real.exp (-Real.pi * y ^ 2) : ℂ) := by
          rw [gaussianWindow_apply, show (-Real.pi * (1 : ℝ) * (y : ℂ) ^ 2 : ℂ) =
              ((-Real.pi * y ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
            Complex.star_def, Complex.conj_ofReal]
        have hphase : Complex.exp (2 * Real.pi * Complex.I *
              ((M * (y + Real.pi) + Δ * Real.sin (y + Real.pi) : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * M * (y : ℂ)) = Emul * Eθ := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring
        have he1 : Eθ = Complex.exp (2 * Real.pi * Complex.I * ((-Δ : ℝ) : ℂ) * Real.sin y) := by
          dsimp only [Eθ]; congr 1; simp only [θ, hsin]; push_cast; ring
        have he2 : Eθ * Eθ =
            Complex.exp (2 * Real.pi * Complex.I * ((-(2 * Δ) : ℝ) : ℂ) * Real.sin y) := by
          dsimp only [Eθ]; rw [← Complex.exp_add]; congr 1; simp only [θ, hsin]; push_cast; ring
        have he0 : Em * Eθ = 1 := by
          dsimp only [Em, Eθ]
          rw [← Complex.exp_add, show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero]
        rw [hstar, show (A 0 (y + Real.pi) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
                ((M * (y + Real.pi) + Δ * Real.sin (y + Real.pi) : ℝ) : ℂ)) *
              (Real.exp (-Real.pi * y ^ 2) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * M * (y : ℂ)) =
            (Real.exp (-Real.pi * y ^ 2) : ℂ) * ((A 0 (y + Real.pi) : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I *
                ((M * (y + Real.pi) + Δ * Real.sin (y + Real.pi) : ℝ) : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * M * (y : ℂ)))) by ring,
          hphase, hcos, show (2 + (Eθ + Em) / 2) * (Emul * Eθ) =
            Emul * ((1 / 2 : ℂ) * (Em * Eθ) + 2 * Eθ + (1 / 2 : ℂ) * (Eθ * Eθ)) by ring,
          he0, he2, he1]
        dsimp only [gJ, Emul]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]; ring
      have h0i : Integrable (fun y ↦ (1 / 2 : ℂ) * gJ 0 y) volume :=
        (integrable_gaussian_mul_cexp_sin 0).const_mul (1 / 2 : ℂ)
      have h1i : Integrable (fun y ↦ (2 : ℂ) * gJ (-Δ) y) volume :=
        (integrable_gaussian_mul_cexp_sin (-Δ)).const_mul (2 : ℂ)
      have h2i : Integrable (fun y ↦ (1 / 2 : ℂ) * gJ (-(2 * Δ)) y) volume :=
        (integrable_gaussian_mul_cexp_sin (-(2 * Δ))).const_mul (1 / 2 : ℂ)
      have h01i : Integrable (fun y ↦ (1 / 2 : ℂ) * gJ 0 y + 2 * gJ (-Δ) y) volume :=
        h0i.add h1i
      rw [integral_const_mul, integral_add h01i h2i, integral_add h0i h1i]
      dsimp only [J]; rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hT0 : 3 / 8 ≤ ‖chirpletTransform (ictComponentDistribution (hWS.ict 0))
        (gaussianWindow one_pos) Real.pi M 0‖ := by
      rw [hT0_eq, norm_mul, show (2 * Real.pi * Complex.I * (M : ℂ) * (Real.pi : ℂ) : ℂ) =
          2 * Real.pi * Complex.I * ((M * Real.pi : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul_real, one_mul, hJ0, mul_one]
      have hrem : ‖2 * J (-Δ) + (1 / 2 : ℂ) * J (-(2 * Δ))‖ ≤ 1 / 8 :=
        (norm_add_le _ _).trans (by
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
            show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith)
      have htri := norm_sub_le ((1 / 2 : ℂ) + 2 * J (-Δ) + (1 / 2 : ℂ) * J (-(2 * Δ)))
        (2 * J (-Δ) + (1 / 2 : ℂ) * J (-(2 * Δ)))
      rw [show (1 / 2 : ℂ) + 2 * J (-Δ) + (1 / 2 : ℂ) * J (-(2 * Δ)) -
          (2 * J (-Δ) + (1 / 2 : ℂ) * J (-(2 * Δ))) = (1 / 2 : ℂ) by ring,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri; linarith
    have hε_bnd : ε ^ (1 / 6 : ℝ) ≤ 1 / 10 :=
      (Real.rpow_le_rpow hε.le hε6 (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]; norm_num)
    have hsum : chirpletTransform (ictSuperpositionDistribution hWS) (gaussianWindow one_pos)
          Real.pi M 0 =
        chirpletTransform (ictComponentDistribution (hWS.ict 0))
          (gaussianWindow one_pos) Real.pi M 0 +
        chirpletTransform (ictComponentDistribution (hWS.ict 1))
          (gaussianWindow one_pos) Real.pi M 0 := by
      rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Fin.sum_univ_two]
    have hnorm := norm_le_add_norm_add
      (chirpletTransform (ictComponentDistribution (hWS.ict 0))
        (gaussianWindow one_pos) Real.pi M 0)
      (chirpletTransform (ictComponentDistribution (hWS.ict 1))
        (gaussianWindow one_pos) Real.pi M 0); rw [← hsum] at hnorm; linarith

end Papers.arxiv_2112_01857
