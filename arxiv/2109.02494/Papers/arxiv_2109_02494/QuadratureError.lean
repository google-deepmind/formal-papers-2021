module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.QuadratureTrefethen
public import Papers.arxiv_2109_02494.JacobiTheta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2109_02494.ExplicitDecay
import Papers.arxiv_2109_02494.ThetaReciprocal
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Quadrature Error Analysis and Explicit Reconstruction Error Bounds

Formalization of Lemma 4.5 (`lma:error_bound`, `ineq:22`, Appendix E) and the explicit
quantitative constant bounds of Section 4.2 (`prop_explicit_error_constants`) for Grohs–Liehr
(*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`).

## Main declarations
- `gaussian_tail_integral_le`: Classical tail bound $\int_q^\infty e^{-pt^2}\,dt \le
  \sqrt{\pi/(4p)} e^{-pq^2}$ for $p > 0, q \ge 0$.
- `norm_trapezoidalRuleInf_spectrogram_sub_integral_le`: Infinite trapezoidal quadrature error
  bound via `thm_spectrogram_factorization` and `thm_trefethen_w`.
- `norm_trapezoidalRuleInf_spectrogram_sub_trapezoidalRule_le`: Finite truncation error bound
  $|I_h^\infty(W) - I_h^H(W)|$.
- `norm_integral_spectrogram_sub_trapezoidalRule_le`: Combined quadrature and truncation error
  bound $|\int_\mathbb{R} W - I_h^H(W)|$.
- `fourierTransform_norm_sq_gaborTransform_eq`: Fourier identity $\mathcal{F}|\mathcal{G}_\sigma
  f(x, \cdot)|^2(\omega) = \langle f_\omega, T_x \varphi^\sigma_\omega \rangle$ for
  $f \in V_\beta^\infty(\varphi^\sigma)$.
- `inShiftSpace_tensorProd_gaussianPhi`: Invariance $f \in V_\beta^\infty(\varphi^\sigma) \implies
  f_\omega \in V_{\beta/2}^\infty(\varphi^\sigma_\omega)$.
- `lma_error_bound`: Four-term error estimate (**Lemma 4.5**, Eq. (45)) for
  $|f_\omega(p + \omega) - S_{N,H,h}(p, \omega)|$.
- `prop_explicit_error_constants`: Explicit quantitative constants $\mathcal{D}, a, b$ under
  $\beta/4 \le \sigma \le \beta/2 \le 1$ and $0 < r \le 2\sigma$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-! ### 1. Gaussian Lattice Helpers and Spectrogram Quadrature Error (Appendix E, Steps 1–2) -/

private lemma exp_neg_div_lt_one_qe {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-a / b) < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hb)

private lemma tsum_exp_neg_div_le_qe {s : ℝ} (hs : 0 < s) :
    ∑' j : ℤ, Real.exp (-(j : ℝ) ^ 2 / (2 * s ^ 2)) ≤ 1 + s * Real.sqrt (2 * Real.pi) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(1 / (2 * s ^ 2)) * t ^ 2)
  have hg_sum : Summable fun j : ℤ ↦ g j := (Real.summable_pow_mul_exp_neg_sub_sq 0 0
    (s := s) hs.ne').congr fun j ↦ by dsimp only [g]; simp [pow_zero]; ring
  have hanti : AntitoneOn g (Ici 0) := fun x hx _ _ hxy ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by rw [sq, sq]; exact mul_self_le_mul_self (mem_Ici.mp hx) hxy)
      (neg_nonpos.mpr (by positivity)))
  have hle := hanti.tsum_add_one_le_integral
    (integrable_exp_neg_mul_sq (by positivity)).integrableOn fun _ _ ↦ (Real.exp_pos _).le
  have hint : ∫ t in Ioi (0 : ℝ), g t = s * Real.sqrt (2 * Real.pi) / 2 := by
    rw [integral_gaussian_Ioi, div_div_eq_mul_div, div_one, show Real.pi * (2 * s ^ 2) =
      s ^ 2 * (2 * Real.pi) by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hsplit : ∑' j : ℤ, g j = 1 + 2 * ∑' n : ℕ, g (n + 1 : ℕ) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun _ ↦ by simp [g]) hg_sum,
      tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ g ((n : ℤ) : ℝ))]; simp [g, nsmul_eq_mul]
  rw [show (fun j : ℤ ↦ Real.exp (-(j : ℝ) ^ 2 / (2 * s ^ 2))) = fun j : ℤ ↦ g j from
    funext fun j ↦ by simp only [g]; congr 1; ring, hsplit]; linarith

private lemma gaussianLatticeSum_shift_bound {s : ℝ} (hs : 0 < s) (c₀ : ℝ) :
    ∑' j : ℤ, Real.exp (-((j : ℝ) - c₀) ^ 2 / (2 * s ^ 2)) ≤
      1 + s * Real.sqrt (2 * Real.pi) := by
  have hle0 : Real.gaussianLatticeSum c₀ s ≤ Real.gaussianLatticeSum 0 s := by
    rw [Real.gaussianLatticeSum_eq_fourier, Real.gaussianLatticeSum_eq_fourier]
    refine mul_le_mul_of_nonneg_left ((Real.summable_gaussianLatticeFourier _ hs.ne').tsum_le_tsum
      (fun n ↦ by simpa using mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))
      (Real.summable_gaussianLatticeFourier 0 hs.ne')) (by positivity)
  rw [← Real.gaussianLatticeSum_def]
  exact hle0.trans (by rw [Real.gaussianLatticeSum_def]; simpa using tsum_exp_neg_div_le_qe hs)

private lemma norm_spectrogramFactorSeries_le {σ β C₀ : ℝ} {c : ℤ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀) (x t y : ℝ) :
    ‖spectrogramFactorSeries σ β c x ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
        Real.exp (2 * σ ^ 2 * Real.pi ^ 2 * y ^ 2) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (c 0)).trans (hc 0)
  let K₁ : ℝ := C₀ ^ 2 * (1 + σ / β * Real.sqrt (2 * Real.pi)) *
    Real.exp (2 * σ ^ 2 * Real.pi ^ 2 * y ^ 2)
  have hK₁ : 0 ≤ K₁ := by positivity
  let w : ℤ → ℝ := fun l ↦
    K₁ * Real.exp (-((l : ℝ) - (-4 * σ ^ 2 * Real.pi * y / β)) ^ 2 / (2 * (2 * σ / β) ^ 2))
  have hw_sum : Summable w := ((Real.summable_pow_mul_exp_neg_sub_sq 0
    (-4 * σ ^ 2 * Real.pi * y / β) (s := 2 * σ / β) (by positivity)).mul_left K₁).congr
    fun l ↦ by dsimp only [w]; simp only [pow_zero, one_mul]
  have hterm : ∀ l : ℤ, ‖spectrogramFactorCoeff σ β c l x *
      Complex.exp (Real.pi * Complex.I * (β : ℂ) * (l : ℂ) *
        ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤ w l := fun l ↦ by
    have hre : (Real.pi * Complex.I * (β : ℂ) * (l : ℂ) *
        ((t : ℂ) + (y : ℂ) * Complex.I)).re = -Real.pi * β * (l : ℝ) * y := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im]; ring
    rw [norm_mul, Complex.norm_exp, hre]
    refine (mul_le_mul_of_nonneg_right (norm_spectrogramFactorCoeff_le hσ hβ hc l x)
      (Real.exp_pos _).le).trans_eq ?_
    dsimp only [w, K₁]
    rw [mul_assoc (C₀ ^ 2 * _), mul_assoc (C₀ ^ 2 * _), ← Real.exp_add, ← Real.exp_add]
    congr 2; field_simp [hσ.ne', hβ.ne']; ring
  have hnorm_sum := hw_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [spectrogramFactorSeries_def]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum hterm hw_sum).trans ?_)
  dsimp only [w]; rw [tsum_mul_left]
  have hlat := mul_le_mul_of_nonneg_left
    (gaussianLatticeSum_shift_bound (by positivity : 0 < 2 * σ / β)
      (-4 * σ ^ 2 * Real.pi * y / β)) hK₁
  refine hlat.trans ?_
  dsimp only [K₁]
  have h1 : 1 + σ / β * Real.sqrt (2 * Real.pi) ≤
      1 + σ / β * (2 * Real.sqrt (2 * Real.pi)) := by
    have : 0 ≤ σ / β * Real.sqrt (2 * Real.pi) := by positivity
    linarith
  have h2 : 1 + 2 * σ / β * Real.sqrt (2 * Real.pi) =
      1 + σ / β * (2 * Real.sqrt (2 * Real.pi)) := by ring
  rw [h2]
  calc C₀ ^ 2 * (1 + σ / β * Real.sqrt (2 * Real.pi)) *
        Real.exp (2 * σ ^ 2 * Real.pi ^ 2 * y ^ 2) *
        (1 + σ / β * (2 * Real.sqrt (2 * Real.pi)))
      ≤ C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) *
          Real.exp (2 * σ ^ 2 * Real.pi ^ 2 * y ^ 2) *
          (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) := by gcongr
    _ = C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
          Real.exp (2 * σ ^ 2 * Real.pi ^ 2 * y ^ 2) := by ring

private lemma two_mul_sqrt_pi_div_two : 2 * Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
  have h2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
  nth_rw 1 [h2]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1; ring

private lemma pi_sq_mul_sqrt_gaussian_eq {σ : ℝ} (hσ : 0 < σ) :
    Real.pi * σ ^ 2 * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2)) =
      Real.sqrt (Real.pi / 2) * σ := by
  have hsq : Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2)) =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
    rw [show Real.pi / (2 * Real.pi ^ 2 * σ ^ 2) = ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ 2 by
      rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, hσ.ne'], Real.sqrt_sq (by positivity)]
  have hpi_div : Real.pi / Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.sqrt_mul (by positivity),
      show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
  rw [hsq]
  calc Real.pi * σ ^ 2 * (Real.sqrt (2 * Real.pi) * σ)⁻¹
      = (Real.pi / Real.sqrt (2 * Real.pi)) * σ := by
        field_simp [Real.pi_ne_zero, hσ.ne', (Real.sqrt_pos.mpr (by positivity)).ne']
    _ = Real.sqrt (Real.pi / 2) * σ := by rw [hpi_div]

private lemma norm_spectrogram_entire_strip_le {σ β C₀ : ℝ} {c : ℤ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀) (x ω t y : ℝ) :
    ‖((Real.pi * σ ^ 2 : ℂ) *
        Complex.exp (-(2 * Real.pi ^ 2 * σ ^ 2 : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) *
        spectrogramFactorSeries σ β c x ((t : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp
        (-2 * Real.pi * Complex.I * (ω : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (Real.pi * σ ^ 2 * C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
        Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 + 2 * Real.pi * ω * y)) *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2) := by
  have hre1 : (-(2 * Real.pi ^ 2 * σ ^ 2 : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2).re =
      -2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2 + 2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 := by
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]; ring
  have hre2 : (-2 * Real.pi * Complex.I * (ω : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)).re =
      2 * Real.pi * ω * y := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]; ring
  rw [norm_mul, norm_mul, norm_mul, show (Real.pi * σ ^ 2 : ℂ) = ((Real.pi * σ ^ 2 : ℝ) : ℂ) by
    push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp, hre1, Complex.norm_exp, hre2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_spectrogramFactorSeries_le hσ hβ hc x t y) (by positivity)) (by positivity)).trans_eq ?_
  calc Real.pi * σ ^ 2 * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2 +
          2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2) *
        (C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
          Real.exp (2 * σ ^ 2 * Real.pi ^ 2 * y ^ 2)) * Real.exp (2 * Real.pi * ω * y)
      = Real.pi * σ ^ 2 * C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
          (Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2 + 2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2) *
            Real.exp (2 * σ ^ 2 * Real.pi ^ 2 * y ^ 2) *
            Real.exp (2 * Real.pi * ω * y)) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, mul_assoc (_ * C₀ ^ 2 * _), ← Real.exp_add]
        congr 2; ring

/-- Infinite trapezoidal quadrature error bound for the modulated Gaussian spectrogram. -/
theorem norm_trapezoidalRuleInf_spectrogram_sub_integral_le {σ β h C₀ : ℝ} {c : ℤ → ℂ}
    {f : ℝ → ℂ} (hσ : 0 < σ) (hβ : 0 < β) (hh : 0 < h)
    (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀) (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f) (x ω : ℝ) :
    ‖trapezoidalRuleInf (fun t : ℝ ↦
        ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) h -
      ∫ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤
      Real.sqrt (2 * Real.pi) * σ * C₀ ^ 2 *
        (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
        Real.exp (|ω| / σ + 1) * (1 / (Real.exp (1 / (σ * h)) - 1)) := by
  let a : ℝ := 1 / (2 * Real.pi * σ)
  have ha : 0 < a := by positivity
  let W : ℂ → ℂ := fun z ↦ ((Real.pi * σ ^ 2 : ℂ) *
    Complex.exp (-(2 * Real.pi ^ 2 * σ ^ 2 : ℂ) * z ^ 2) *
    spectrogramFactorSeries σ β c x z) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * z)
  obtain ⟨_, hfact_c, hfact_diff⟩ := thm_spectrogram_factorization hσ hβ hf x
  have hW_real : ∀ t : ℝ, W t = ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := fun t ↦ by
    dsimp only [W]; rw [← hfact_c t]
  let K_strip : ℝ := Real.pi * σ ^ 2 * C₀ ^ 2 *
    (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * Real.exp (|ω| / σ + 1)
  have hK_nn : 0 ≤ K_strip := by positivity
  have hW_strip : ∀ (t y : ℝ), |y| < a →
      ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        K_strip * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2) := fun t y hy ↦ by
    refine (norm_spectrogram_entire_strip_le hσ hβ hc x ω t y).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity)) (Real.exp_pos _).le
    have hy_le : |y| ≤ a := hy.le
    have hy_sq : 4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 ≤ 1 := by
      have h1 : y ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_pos ha])
      calc 4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2
          ≤ 4 * Real.pi ^ 2 * σ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := by dsimp only [a]; field_simp [Real.pi_ne_zero, hσ.ne']; norm_num
    have hy_lin : 2 * Real.pi * ω * y ≤ |ω| / σ := by
      calc 2 * Real.pi * ω * y ≤ |2 * Real.pi * ω * y| := le_abs_self _
        _ = 2 * Real.pi * |ω| * |y| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        _ ≤ 2 * Real.pi * |ω| * a := mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = |ω| / σ := by dsimp only [a]; field_simp [Real.pi_ne_zero, hσ.ne']
    linarith
  have hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a} :=
    (hfact_diff.mul (by fun_prop)).differentiableOn
  have hW_decay : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, |z.im| < a → R ≤ |z.re| → ‖W z‖ < ε := by
    intro ε hε
    let B : ℝ := (K_strip + ε + 1) / ε
    have hB : 1 < B := by dsimp only [B]; rw [one_lt_div hε]; linarith
    refine ⟨Real.sqrt (Real.log B / (2 * Real.pi ^ 2 * σ ^ 2)) + 1, fun z hz hR ↦ ?_⟩
    have hz_eq : z = ((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hR0 : 0 ≤ Real.sqrt (Real.log B / (2 * Real.pi ^ 2 * σ ^ 2)) := Real.sqrt_nonneg _
    have hsq_ge : Real.log B / (2 * Real.pi ^ 2 * σ ^ 2) ≤ z.re ^ 2 := by
      have h1 : Real.sqrt (Real.log B / (2 * Real.pi ^ 2 * σ ^ 2)) ≤ |z.re| := by linarith
      have h2 := pow_le_pow_left₀ hR0 h1 2
      rwa [Real.sq_sqrt (div_nonneg (Real.log_nonneg hB.le) (by positivity)), sq_abs] at h2
    have hexp_le : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * z.re ^ 2) ≤ B⁻¹ := by
      rw [← Real.exp_log (zero_lt_one.trans hB), ← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ 2 * Real.pi ^ 2 * σ ^ 2)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    calc ‖W z‖ = ‖W (((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)‖ := by rw [← hz_eq]
      _ ≤ K_strip * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * z.re ^ 2) := hW_strip z.re z.im hz
      _ ≤ K_strip * B⁻¹ := mul_le_mul_of_nonneg_left hexp_le hK_nn
      _ < (K_strip + ε + 1) * B⁻¹ :=
          mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr (zero_lt_one.trans hB))
      _ = ε := by dsimp only [B]; field_simp [hε.ne']
  let M : ℝ := Real.sqrt (Real.pi / 2) * σ * C₀ ^ 2 *
    (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * Real.exp (|ω| / σ + 1)
  have hM_eq : K_strip * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2)) = M := by
    dsimp only [K_strip, M]
    calc Real.pi * σ ^ 2 * C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
          Real.exp (|ω| / σ + 1) * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2))
        = (Real.pi * σ ^ 2 * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2))) * C₀ ^ 2 *
            (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * Real.exp (|ω| / σ + 1) := by ring
      _ = _ := by rw [pi_sq_mul_sqrt_gaussian_eq hσ]
  have hW_int : ∀ y ∈ Set.Ioo (-a) a,
      Integrable (fun t : ℝ ↦ W (t + y * Complex.I)) ∧
        (∫ t : ℝ, ‖W (t + y * Complex.I)‖) ≤ M := fun y hy ↦ by
    have hy_abs : |y| < a := abs_lt.mpr hy
    have hdom : Integrable (fun t : ℝ ↦ K_strip *
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * t ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi ^ 2 * σ ^ 2)).const_mul K_strip
    have hdom' : Integrable (fun t : ℝ ↦ K_strip *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2)) volume :=
      hdom.congr (Eventually.of_forall fun t ↦ by dsimp only; congr 2; ring)
    have hcont : Continuous fun t : ℝ ↦ W ((t : ℂ) + (y : ℂ) * Complex.I) :=
      hW_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        simpa [Complex.add_im, Complex.mul_im] using hy_abs
    have hint_y : Integrable (fun t : ℝ ↦ W ((t : ℂ) + (y : ℂ) * Complex.I)) volume :=
      hdom'.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ hW_strip t y hy_abs)
    refine ⟨hint_y, (integral_mono hint_y.norm hdom' fun t ↦ hW_strip t y hy_abs).trans_eq ?_⟩
    rw [show (fun t : ℝ ↦ K_strip * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2)) =
      fun t : ℝ ↦ K_strip * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * t ^ 2) from
      funext fun t ↦ by congr 2; ring,
      integral_const_mul, integral_gaussian (2 * Real.pi ^ 2 * σ ^ 2), hM_eq]
  have htw := (thm_trefethen_w ha hh hW_diff hW_decay hW_int).2.2
  simp_rw [hW_real] at htw
  refine htw.trans_eq ?_
  have hden : 2 * Real.pi * a / h = 1 / (σ * h) := by
    dsimp only [a]; field_simp [Real.pi_ne_zero, hσ.ne', hh.ne']
  dsimp only [M]; rw [hden]
  calc 2 * (Real.sqrt (Real.pi / 2) * σ * C₀ ^ 2 *
        (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * Real.exp (|ω| / σ + 1)) /
      (Real.exp (1 / (σ * h)) - 1)
      = (2 * Real.sqrt (Real.pi / 2)) * σ * C₀ ^ 2 *
          (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
          Real.exp (|ω| / σ + 1) * (1 / (Real.exp (1 / (σ * h)) - 1)) := by ring
    _ = _ := by rw [two_mul_sqrt_pi_div_two]

/-- Classical Gaussian tail bound:
$\int_q^\infty e^{-pt^2}\,dt \le \sqrt{\frac{\pi}{4p}} e^{-pq^2}$ for $p > 0, q \ge 0$. -/
theorem gaussian_tail_integral_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∫ t in Set.Ioi q, Real.exp (-p * t ^ 2) ≤
      Real.sqrt (Real.pi / (4 * p)) * Real.exp (-p * q ^ 2) := by
  have heq_shift : ∫ t in Set.Ioi q, Real.exp (-p * t ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-p * (u + q) ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ q]
    congr 1; ext u; by_cases hu : 0 < u
    · rw [indicator_of_mem (by simpa using hu : u + q ∈ Ioi q), indicator_of_mem hu]
    · rw [indicator_of_notMem (by simpa using hu : u + q ∉ Ioi q), indicator_of_notMem hu]
  have hle_pt : ∀ u ∈ Set.Ioi (0 : ℝ),
      Real.exp (-p * (u + q) ^ 2) ≤ Real.exp (-p * q ^ 2) * Real.exp (-p * u ^ 2) := fun u hu ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
    nlinarith [mul_nonneg (mul_nonneg hp.le hu0) hq]
  have hint0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-p * u ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq hp).integrableOn
  rw [heq_shift]
  refine (setIntegral_mono_on (hint0.const_mul (Real.exp (-p * q ^ 2)) |>.mono'
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-p * (u + q) ^ 2)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle_pt u hu))
    (hint0.const_mul _) measurableSet_Ioi hle_pt).trans_eq ?_
  rw [integral_const_mul, integral_gaussian_Ioi, mul_comm (Real.exp _)]
  congr 1
  rw [show Real.pi / (4 * p) = (Real.pi / p) / (2 ^ 2) by ring,
    Real.sqrt_div (div_nonneg Real.pi_pos.le hp.le), Real.sqrt_sq zero_le_two]

private lemma finset_sum_range_add_neg_eq_Icc (g : ℤ → ℂ) (L : ℕ) :
    (∑ m ∈ Finset.range (L + 1), g (m : ℤ)) + ∑ m ∈ Finset.range L, g (-(m + 1 : ℤ)) =
      ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g n := by
  induction L with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ))
          (insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ← ih,
      Finset.sum_range_succ (fun m : ℕ ↦ g (m : ℤ)) (k + 1),
      Finset.sum_range_succ (fun m : ℕ ↦ g (-(m + 1 : ℤ))) k,
      show (-((k + 1 : ℕ) : ℤ)) = -((k : ℤ) + 1) by push_cast; ring]
    ring

private lemma tsum_int_split_Icc_qe {g : ℤ → ℂ} (hg : Summable g) (L : ℕ) :
    ∑' n : ℤ, g n = (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g n) +
      ((∑' m : ℕ, g ((L : ℤ) + 1 + m)) + ∑' m : ℕ, g (-(L : ℤ) - 1 - m)) := by
  have hnat : Summable fun m : ℕ ↦ g (m : ℤ) := hg.comp_injective Nat.cast_injective
  have hneg : Summable fun m : ℕ ↦ g (-(m + 1 : ℤ)) := hg.comp_injective fun _ _ h ↦ by omega
  rw [tsum_of_nat_of_neg_add_one hnat hneg, (hnat.sum_add_tsum_nat_add (L + 1)).symm,
    (hneg.sum_add_tsum_nat_add L).symm,
    show (∑' i : ℕ, g (((i + (L + 1) : ℕ) : ℤ))) = ∑' m : ℕ, g ((L : ℤ) + 1 + m) from
      tsum_congr fun m ↦ by congr 1; push_cast; ring,
    show (∑' i : ℕ, g (-(((i + L : ℕ) : ℤ) + 1))) = ∑' m : ℕ, g (-(L : ℤ) - 1 - m) from
      tsum_congr fun m ↦ by congr 1; push_cast; ring,
    ← finset_sum_range_add_neg_eq_Icc g L]
  ring

/-- Finite truncation error bound for the trapezoidal rule applied to the modulated Gaussian
spectrogram. -/
theorem norm_trapezoidalRuleInf_spectrogram_sub_trapezoidalRule_le {σ β h C₀ : ℝ} {c : ℤ → ℂ}
    {f : ℝ → ℂ} (hσ : 0 < σ) (hβ : 0 < β) (hh : 0 < h)
    (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀) (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (x ω : ℝ) (H : ℕ) :
    ‖trapezoidalRuleInf (fun t : ℝ ↦
        ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) h -
      trapezoidalRule (fun t : ℝ ↦
        ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) h H‖ ≤
      Real.sqrt (Real.pi / 2) * σ * C₀ ^ 2 *
        (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
        Real.exp (-2 * (Real.pi * σ * H * h) ^ 2) := by
  let W_R : ℝ → ℂ := fun t ↦ ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))
  let K₀ : ℝ := Real.pi * σ ^ 2 * C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2
  have hK₀ : 0 ≤ K₀ := by positivity
  obtain ⟨_, hfact_c, _⟩ := thm_spectrogram_factorization hσ hβ hf x
  have hW_bd : ∀ t : ℝ, ‖W_R t‖ ≤ K₀ * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2) := fun t ↦ by
    dsimp only [W_R]; rw [hfact_c t]
    simpa [K₀] using norm_spectrogram_entire_strip_le hσ hβ hc x ω t 0
  let p : ℝ := 2 * Real.pi ^ 2 * σ ^ 2
  have hp : 0 < p := by positivity
  let g_tail : ℝ → ℝ := fun u ↦ Real.exp (-p * (h * ((H : ℝ) + u)) ^ 2)
  have hg_anti : AntitoneOn g_tail (Ici 0) := fun u hu v hv huv ↦
    Real.exp_le_exp.mpr <| mul_le_mul_of_nonpos_left (sq_le_sq.mpr (by
      rw [abs_of_nonneg (by have := mem_Ici.mp hu; positivity),
        abs_of_nonneg (by have := mem_Ici.mp hv; positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hh.le)) (neg_nonpos.mpr hp.le)
  have hg_int : IntegrableOn g_tail (Ioi 0) := by
    rw [show g_tail = fun u : ℝ ↦ Real.exp (-(p * h ^ 2) * (u + H) ^ 2) from
      funext fun u ↦ by dsimp only [g_tail]; congr 1; ring]
    exact ((integrable_exp_neg_mul_sq (by positivity)).comp_add_right (H : ℝ)).integrableOn
  have htail_sum : Summable (fun m : ℕ ↦ g_tail (m + 1 : ℕ)) ∧
      (∑' m : ℕ, g_tail (m + 1 : ℕ)) ≤ ∫ u in Ioi (0 : ℝ), g_tail u := by
    have hcomp := hg_anti.tsum_add_one_le_integral hg_int fun _ _ ↦ (Real.exp_pos _).le
    have h0_int : Summable fun k : ℤ ↦ Real.exp
        (-((k : ℝ) - (-(H : ℝ))) ^ 2 / (2 * (1 / (Real.sqrt (2 * p) * h)) ^ 2)) := by
      simpa only [pow_zero, one_mul] using Real.summable_pow_mul_exp_neg_sub_sq 0 (-(H : ℝ))
        (s := 1 / (Real.sqrt (2 * p) * h)) (by positivity)
    have h0 : Summable fun m : ℕ ↦ g_tail (m : ℝ) :=
      (h0_int.comp_injective Nat.cast_injective).congr fun m ↦ by
        change Real.exp (-(((m : ℤ) : ℝ) - -(H : ℝ)) ^ 2 /
          (2 * (1 / (Real.sqrt (2 * p) * h)) ^ 2)) = Real.exp (-p * (h * ((H : ℝ) + (m : ℝ))) ^ 2)
        congr 1; rw [Int.cast_natCast, sub_neg_eq_add, div_pow, one_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        field_simp [hp.ne', hh.ne']; ring
    exact ⟨(summable_nat_add_iff 1).mpr h0, hcomp⟩
  have hmaj_Z : Summable fun k : ℤ ↦ K₀ * Real.exp (-p * (h * k) ^ 2) :=
    ((Real.summable_pow_mul_exp_neg_sub_sq 0 0 (s := 1 / (2 * Real.pi * σ * h))
      (by positivity)).mul_left K₀).congr fun k ↦ by
        dsimp only [p]; simp only [pow_zero, one_mul, sub_zero]; congr 2
        field_simp [Real.pi_ne_zero, hσ.ne', hh.ne']
  have hW_sum : Summable fun k : ℤ ↦ W_R (h * k) := hmaj_Z.of_norm_bounded fun k ↦
    (hW_bd (h * k)).trans_eq (show _ = K₀ * Real.exp (-p * (h * k) ^ 2) by
      dsimp only [p]; congr 2; ring)
  have hbranch : ∀ (s : ℕ → ℤ) (hs : ∀ m : ℕ, ((s m : ℝ)) ^ 2 = ((H + (m + 1 : ℕ) : ℝ)) ^ 2),
      ‖∑' m : ℕ, W_R (h * s m)‖ ≤ K₀ * ∫ u in Ioi (0 : ℝ), g_tail u := fun s hs ↦ by
    have hle : ∀ m : ℕ, ‖W_R (h * s m)‖ ≤ K₀ * g_tail (m + 1 : ℕ) := fun m ↦
      (hW_bd (h * s m)).trans_eq (by
        dsimp only [g_tail, p]; congr 2; rw [mul_pow, hs m, mul_pow]; ring)
    have hs1 := (htail_sum.1.mul_left K₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    exact (norm_tsum_le_tsum_norm hs1).trans
      (((hs1.tsum_le_tsum hle (htail_sum.1.mul_left K₀)).trans_eq tsum_mul_left).trans
        (mul_le_mul_of_nonneg_left htail_sum.2 hK₀))
  have hint_cov : h * ∫ u in Ioi (0 : ℝ), g_tail u =
      ∫ t in Ioi (H * h), Real.exp (-p * t ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hcov := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ (Ioi (H * h)).indicator (fun y : ℝ ↦ Real.exp (-p * y ^ 2)) (t + H * h)) h
    rw [abs_of_pos (inv_pos.mpr hh), smul_eq_mul, integral_add_right_eq_self] at hcov
    have hmul : h * ∫ x : ℝ, (Ioi ((H : ℝ) * h)).indicator
          (fun y : ℝ ↦ Real.exp (-p * y ^ 2)) (h * x + (H : ℝ) * h) =
        ∫ x : ℝ, (Ioi ((H : ℝ) * h)).indicator (fun y : ℝ ↦ Real.exp (-p * y ^ 2)) x := by
      have hm := congrArg (fun x : ℝ ↦ h * x) hcov
      rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hm
    rw [← hmul]; congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    by_cases hu : 0 < u
    · rw [indicator_of_mem hu, indicator_of_mem (by nlinarith : (H : ℝ) * h < h * u + H * h)]
      dsimp only [g_tail]; congr 1; ring
    · rw [indicator_of_notMem hu,
        indicator_of_notMem (by nlinarith : ¬(H : ℝ) * h < h * u + H * h)]
  change ‖trapezoidalRuleInf W_R h - trapezoidalRule W_R h H‖ ≤ _
  rw [trapezoidalRuleInf_def, trapezoidalRule_def, ← mul_sub, tsum_int_split_Icc_qe hW_sum H,
    add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hpos_b := hbranch (fun m : ℕ ↦ (H : ℤ) + 1 + m) fun m ↦ by push_cast; ring
  have hneg_b := hbranch (fun m : ℕ ↦ -(H : ℤ) - 1 - m) fun m ↦ by push_cast; ring
  have hadd_b : ‖(∑' m : ℕ, W_R (h * (((H : ℤ) + 1 + (m : ℤ) : ℤ) : ℝ))) +
      ∑' m : ℕ, W_R (h * ((-(H : ℤ) - 1 - (m : ℤ) : ℤ) : ℝ))‖ ≤
      2 * (K₀ * ∫ u in Ioi (0 : ℝ), g_tail u) :=
    (norm_add_le _ _).trans ((add_le_add hpos_b hneg_b).trans_eq (by ring))
  calc h * ‖(∑' m : ℕ, W_R (h * (((H : ℤ) + 1 + (m : ℤ) : ℤ) : ℝ))) +
          ∑' m : ℕ, W_R (h * ((-(H : ℤ) - 1 - (m : ℤ) : ℤ) : ℝ))‖
      ≤ h * (2 * (K₀ * ∫ u in Ioi (0 : ℝ), g_tail u)) := mul_le_mul_of_nonneg_left hadd_b hh.le
    _ = 2 * K₀ * (h * ∫ u in Ioi (0 : ℝ), g_tail u) := by ring
    _ ≤ 2 * K₀ * (Real.sqrt (Real.pi / (4 * p)) * Real.exp (-p * (H * h) ^ 2)) := by
        rw [hint_cov]; exact mul_le_mul_of_nonneg_left
          (gaussian_tail_integral_le hp (by positivity : 0 ≤ (H : ℝ) * h)) (by positivity)
    _ = _ := by
        have hsq : Real.sqrt (Real.pi / (4 * p)) =
            Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2)) / 2 := by
          dsimp only [p]; rw [show Real.pi / (4 * (2 * Real.pi ^ 2 * σ ^ 2)) =
            (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2)) / (2 ^ 2) by ring,
            Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
        have hexp_eq : Real.exp (-p * ((H : ℝ) * h) ^ 2) =
            Real.exp (-2 * (Real.pi * σ * (H : ℝ) * h) ^ 2) := by
          dsimp only [p]; congr 1; ring
        dsimp only [K₀]; rw [hsq, hexp_eq, ← pi_sq_mul_sqrt_gaussian_eq hσ]; ring

/-- Combined quadrature and truncation error bound for the modulated Gaussian spectrogram. -/
theorem norm_integral_spectrogram_sub_trapezoidalRule_le {σ β h C₀ : ℝ} {c : ℤ → ℂ}
    {f : ℝ → ℂ} (hσ : 0 < σ) (hβ : 0 < β) (hh : 0 < h)
    (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀) (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (x ω : ℝ) (H : ℕ) :
    ‖(∫ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) -
      trapezoidalRule (fun t : ℝ ↦
        ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) h H‖ ≤
      Real.sqrt (Real.pi / 2) * σ * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 *
        (2 * Real.exp (|ω| / σ + 1) / (Real.exp (1 / (σ * h)) - 1) +
          Real.exp (-2 * (Real.pi * H * h * σ) ^ 2)) := by
  let W_R : ℝ → ℂ := fun t ↦ ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))
  have h1 := norm_trapezoidalRuleInf_spectrogram_sub_integral_le hσ hβ hh hc hf x ω
  have h2 := norm_trapezoidalRuleInf_spectrogram_sub_trapezoidalRule_le hσ hβ hh hc hf x ω H
  rw [norm_sub_rev] at h1
  change ‖(∫ t : ℝ, W_R t) - trapezoidalRule W_R h H‖ ≤ _
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (trapezoidalRuleInf W_R h) _).trans
    (add_le_add h1 h2)).trans_eq ?_
  rw [← two_mul_sqrt_pi_div_two,
    show -2 * (Real.pi * σ * (H : ℝ) * h) ^ 2 = -2 * (Real.pi * (H : ℝ) * h * σ) ^ 2 by ring]
  ring

/-! ### 2. Fourier Identity, Tensor-Product Invariance, and Error Lemma (Appendix E, Step 3) -/

private lemma exists_bound_of_hasShiftExpansion {σ β C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f) :
    AEStronglyMeasurable f volume ∧ ∃ Bf : ℝ, 0 ≤ Bf ∧ ∀ u : ℝ, ‖f u‖ ≤ Bf := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (c 0)).trans (hc 0)
  let Mφ : ℝ := 1 + σ / β * Real.sqrt (2 * Real.pi)
  have hlat : ∀ u : ℝ, Summable (fun k : ℤ ↦ C₀ * Real.exp (-(u - β * k) ^ 2 / (2 * σ ^ 2))) ∧
      (∑' k : ℤ, C₀ * Real.exp (-(u - β * k) ^ 2 / (2 * σ ^ 2))) ≤ C₀ * Mφ := fun u ↦ by
    have hs : Summable fun k : ℤ ↦ C₀ * Real.exp (-(u - β * k) ^ 2 / (2 * σ ^ 2)) :=
      ((Real.summable_pow_mul_exp_neg_sub_sq 0 (u / β) (s := σ / β)
        (by positivity)).mul_left C₀).congr fun k ↦ by
          simp only [pow_zero, one_mul]; congr 2; field_simp [hσ.ne', hβ.ne']; ring
    refine ⟨hs, ?_⟩
    rw [tsum_mul_left, show (fun k : ℤ ↦ Real.exp (-(u - β * k) ^ 2 / (2 * σ ^ 2))) =
      fun k : ℤ ↦ Real.exp (-((k : ℝ) - u / β) ^ 2 / (2 * (σ / β) ^ 2)) from
      funext fun k ↦ by congr 1; field_simp [hσ.ne', hβ.ne']; ring]
    exact mul_le_mul_of_nonneg_left (gaussianLatticeSum_shift_bound (by positivity) (u / β)) hC₀
  let gM : ℕ → ℝ → ℂ := fun M u ↦
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k * gaussianPhi σ (u - β * k)
  have hlim : ∀ u : ℝ, Tendsto (fun M : ℕ ↦ gM M u) atTop (𝓝 (f u)) := fun u ↦ by
    let term : ℤ → ℂ := fun k ↦ c k * gaussianPhi σ (u - β * k)
    have hsum_u : Summable term := (hf.2 u).summable
    have hnat : Summable fun m : ℕ ↦ term (m : ℤ) := hsum_u.comp_injective Nat.cast_injective
    have hneg : Summable fun m : ℕ ↦ term (-(m + 1 : ℤ)) :=
      hsum_u.comp_injective fun _ _ h ↦ by omega
    rw [← (hf.2 u).tsum_eq, show (∑' k : ℤ, c k * gaussianPhi σ (u - β * k)) = ∑' k : ℤ, term k
      from rfl, tsum_of_nat_of_neg_add_one hnat hneg]
    exact (((hnat.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).add
      hneg.hasSum.tendsto_sum_nat).congr fun M ↦ finset_sum_range_add_neg_eq_Icc term M
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun M ↦ by
      dsimp only [gM, gaussianPhi_apply]; fun_prop) (Eventually.of_forall hlim),
    C₀ * Mφ, by positivity, fun u ↦ ?_⟩
  rw [← (hf.2 u).tsum_eq]
  refine (norm_tsum_le_tsum_norm (hf.2 u).summable.norm).trans ?_
  have hle : ∀ k : ℤ, ‖c k * gaussianPhi σ (u - β * k)‖ ≤
      C₀ * Real.exp (-(u - β * k) ^ 2 / (2 * σ ^ 2)) := fun k ↦ by
    rw [norm_mul, norm_gaussianPhi]; exact mul_le_mul_of_nonneg_right (hc k) (Real.exp_pos _).le
  exact ((hf.2 u).summable.norm.tsum_le_tsum hle (hlat u).1).trans (hlat u).2

/-- Spectrogram Fourier identity for $f \in V_\beta^\infty(\varphi^\sigma)$. -/
theorem fourierTransform_norm_sq_gaborTransform_eq {σ β C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f) (x ω : ℝ) :
    ∫ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) =
      ∫ u : ℝ, tensorProd f ω u *
        star (Gabor.translateFun x (tensorProd (gaussianPhi σ) ω) u) := by
  obtain ⟨hf_meas, Bf, hBf, hf_bd⟩ := exists_bound_of_hasShiftExpansion hσ hβ hc hf
  let Φ : ℝ → ℂ := fun u ↦ f u * star (gaussianPhi σ (u - x))
  let Ψ : ℝ → ℂ := fun u ↦ Φ (u + ω)
  have hΦ_meas : AEStronglyMeasurable Φ volume :=
    hf_meas.mul (continuous_star.comp ((continuous_gaussianPhi σ).comp
      (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hΦ_bd : ∀ u : ℝ, ‖Φ u‖ ≤ Bf * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2)) := fun u ↦ by
    dsimp only [Φ]; rw [norm_mul, norm_star, norm_gaussianPhi]
    exact mul_le_mul_of_nonneg_right (hf_bd u) (Real.exp_pos _).le
  have hΦ1 : Integrable Φ volume :=
    (((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ ^ 2))).comp_sub_right x).const_mul
      Bf).mono' hΦ_meas (Eventually.of_forall fun u ↦ (hΦ_bd u).trans_eq (by congr 2; ring))
  have hΦ2 : MemLp Φ 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hΦ_meas).2 ?_
    refine (((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).comp_sub_right
      x).const_mul (Bf ^ 2)).mono' (hΦ_meas.norm.pow 2) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hΦ_bd u) 2).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
  have hΨ1 : Integrable Ψ volume := hΦ1.comp_add_right ω
  have hΨ2 : MemLp Ψ 2 volume :=
    hΦ2.comp_measurePreserving (measurePreserving_add_right volume ω)
  have hft_Φ : ∀ t : ℝ, 𝓕 Φ t = gaborTransform σ f x t := fun t ↦ by
    rw [Real.fourier_eq', gaborTransform_apply]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [Φ]; simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show Complex.exp (((-2 * Real.pi * (t * u) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) from by
      congr 1; push_cast; ring]
    ring
  have hft_Ψ : ∀ t : ℝ, 𝓕 Ψ t =
      Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) * gaborTransform σ f x t :=
    fun t ↦ by
      rw [Real.fourier_eq', ← integral_sub_right_eq_self _ ω, gaborTransform_apply,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only [Ψ, Φ]; simp only [sub_add_cancel, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [show Complex.exp (((-2 * Real.pi * (t * (u - ω)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) from by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
  have hplanch := (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map (hΨ2.toLp Ψ) (hΦ2.toLp Φ)
  rw [L2.inner_def, L2.inner_def] at hplanch
  have hlhs : (∫ t : ℝ, ⟪((Lp.fourierTransformₗᵢ ℝ ℂ (hΨ2.toLp Ψ) : ℝ → ℂ) t),
      ((Lp.fourierTransformₗᵢ ℝ ℂ (hΦ2.toLp Φ) : ℝ → ℂ) t)⟫_ℂ) =
      ∫ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hΨ1.coeFn_fourier_toLp hΨ2, hΦ1.coeFn_fourier_toLp hΦ2] with t h1 h2
    change ⟪((𝓕 (hΨ2.toLp Ψ) : Lp ℂ 2 volume) : ℝ → ℂ) t,
      ((𝓕 (hΦ2.toLp Φ) : Lp ℂ 2 volume) : ℝ → ℂ) t⟫_ℂ = _
    rw [h1, h2, hft_Ψ t, hft_Φ t, RCLike.inner_apply, starRingEnd_apply, star_mul',
      show star (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) from by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (t : ℂ) =
          ((2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.star_def, ← Complex.exp_conj]
        congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring]
    calc gaborTransform σ f x t *
          (Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) *
            star (gaborTransform σ f x t))
        = (gaborTransform σ f x t * (starRingEnd ℂ) (gaborTransform σ f x t)) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
          rw [Complex.star_def]; ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrhs : (∫ u : ℝ, ⟪((hΨ2.toLp Ψ : ℝ → ℂ) u), ((hΦ2.toLp Φ : ℝ → ℂ) u)⟫_ℂ) =
      ∫ u : ℝ, tensorProd f ω u *
        star (Gabor.translateFun x (tensorProd (gaussianPhi σ) ω) u) := by
    have hae : (∫ u : ℝ, ⟪((hΨ2.toLp Ψ : ℝ → ℂ) u), ((hΦ2.toLp Φ : ℝ → ℂ) u)⟫_ℂ) =
        ∫ u : ℝ, Φ u * star (Ψ u) := by
      refine integral_congr_ae ?_
      filter_upwards [hΨ2.coeFn_toLp, hΦ2.coeFn_toLp] with u h1 h2
      rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]
    rw [hae, ← integral_sub_right_eq_self _ ω]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [Ψ, Φ]; rw [sub_add_cancel, tensorProd_apply, Gabor.translateFun_apply,
      tensorProd_apply, star_mul', star_mul', star_star, show u - ω - x = u - x - ω by ring]
    ring
  rw [← hlhs, ← hrhs, hplanch]

/-- Invariance of Gaussian shift-invariant spaces under tensor products. -/
theorem inShiftSpace_tensorProd_gaussianPhi {σ β C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f) (ω : ℝ) :
    InShiftSpace ⊤ (β / 2) (tensorProd (gaussianPhi σ) ω) (tensorProd f ω) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (c 0)).trans (hc 0)
  let A : ℤ → ℤ → ℂ := fun n k ↦
    ((Real.exp (-(β * (n - k : ℝ) + ω) ^ 2 / (4 * σ ^ 2) + ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)
  let d : ℤ → ℂ := fun l ↦ ∑' k : ℤ, c (l - k) * star (c k) * A (l - k) k
  let Cd : ℝ := C₀ ^ 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (1 + σ / β * Real.sqrt Real.pi)
  have hlat_bd : ∀ l : ℤ, Summable (fun k : ℤ ↦
        C₀ ^ 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(β * ((l - k : ℤ) - (k : ℝ)) + ω) ^ 2 / (4 * σ ^ 2))) ∧
      (∑' k : ℤ, C₀ ^ 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(β * ((l - k : ℤ) - (k : ℝ)) + ω) ^ 2 / (4 * σ ^ 2))) ≤ Cd := fun l ↦ by
    let s₀ : ℝ := σ / (Real.sqrt 2 * β)
    have hs₀ : 0 < s₀ := by positivity
    let c₀ : ℝ := (l : ℝ) / 2 + ω / (2 * β)
    have hrew : ∀ k : ℤ, Real.exp (-(β * ((l - k : ℤ) - (k : ℝ)) + ω) ^ 2 / (4 * σ ^ 2)) =
        Real.exp (-((k : ℝ) - c₀) ^ 2 / (2 * s₀ ^ 2)) := fun k ↦ by
      congr 1; dsimp only [s₀, c₀]
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; push_cast; field_simp [hσ.ne', hβ.ne']; ring
    refine ⟨((Real.summable_pow_mul_exp_neg_sub_sq 0 c₀ (s := s₀) hs₀.ne').mul_left
      (C₀ ^ 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)))).congr
      (fun k ↦ by simp only [pow_zero, one_mul, hrew k]), ?_⟩
    rw [tsum_mul_left]; simp_rw [hrew]
    refine (mul_le_mul_of_nonneg_left (gaussianLatticeSum_shift_bound hs₀ c₀)
      (by positivity)).trans_eq ?_
    dsimp only [Cd, s₀]
    rw [show σ / (Real.sqrt 2 * β) * Real.sqrt (2 * Real.pi) = σ / β * Real.sqrt Real.pi by
      rw [Real.sqrt_mul zero_le_two]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']]
  have hd_bd : ∀ l : ℤ, ‖d l‖ ≤ Cd := fun l ↦ by
    have hterm_d : ∀ k : ℤ, ‖c (l - k) * star (c k) * A (l - k) k‖ ≤
        C₀ ^ 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(β * ((l - k : ℤ) - (k : ℝ)) + ω) ^ 2 / (4 * σ ^ 2)) := fun k ↦ by
      dsimp only [A]
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add]
      have hcc : ‖c (l - k)‖ * ‖c k‖ ≤ C₀ ^ 2 := by
        rw [sq]; exact mul_le_mul (hc _) (hc _) (norm_nonneg _) hC₀
      exact (mul_le_mul_of_nonneg_right hcc (by positivity)).trans_eq (by ring)
    have hsum_d := (hlat_bd l).1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_d
    exact (norm_tsum_le_tsum_norm hsum_d).trans
      ((hsum_d.tsum_le_tsum hterm_d (hlat_bd l).1).trans (hlat_bd l).2)
  refine ⟨d, ⟨Cd, by rintro _ ⟨l, rfl⟩; exact hd_bd l⟩, fun u ↦ ?_⟩
  let a : ℤ → ℂ := fun n ↦ c n * gaussianPhi σ (u - ω - β * n)
  let b : ℤ → ℂ := fun k ↦ star (c k) * star (gaussianPhi σ (u - β * k))
  have ha_sum : Summable fun n : ℤ ↦ ‖a n‖ :=
    ((Real.summable_pow_mul_exp_neg_sub_sq 0 ((u - ω) / β) (s := σ / β)
      (by positivity)).mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        dsimp only [a]; rw [norm_mul, norm_gaussianPhi]
        refine (mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le).trans_eq ?_
        simp only [pow_zero, one_mul]; congr 2; field_simp [hσ.ne', hβ.ne']; ring
  have hb_sum : Summable fun k : ℤ ↦ ‖b k‖ :=
    ((Real.summable_pow_mul_exp_neg_sub_sq 0 (u / β) (s := σ / β)
      (by positivity)).mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        dsimp only [b]; rw [norm_mul, norm_star, norm_star, norm_gaussianPhi]
        refine (mul_le_mul_of_nonneg_right (hc k) (Real.exp_pos _).le).trans_eq ?_
        simp only [pow_zero, one_mul]; congr 2; field_simp [hσ.ne', hβ.ne']; ring
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun q ↦ (q.1 - q.2, q.2),
      left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp }
  have hprod_sum : Summable fun q : ℤ × ℤ ↦ a (q.1 - q.2) * b q.2 :=
    e.symm.summable_iff.mpr (summable_mul_of_summable_norm ha_sum hb_sum)
  have hpair : ∀ (n k : ℤ), a n * b k =
      (c n * star (c k) * A n k) *
        Gabor.translateFun (β / 2 * (n + k : ℤ)) (tensorProd (gaussianPhi σ) ω) u := fun n k ↦ by
    dsimp only [a, b, A]
    rw [star_gaussianPhi, show u - ω - β * n = u - (ω + β * n) by ring,
      show c n * gaussianPhi σ (u - (ω + β * n)) * (star (c k) * gaussianPhi σ (u - β * k)) =
        c n * star (c k) * (gaussianPhi σ (u - (ω + β * n)) * gaussianPhi σ (u - β * k)) by ring,
      gaussianPhi_mul_shift hσ.ne' (ω + β * n) (β * k) u, Gabor.translateFun_apply,
      tensorProd_gaussianPhi hσ.ne' ω, Gabor.translateFun_apply,
      show ((Real.exp (-((ω + β * n) - β * k) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) =
        ((Real.exp (-(β * (n - k : ℝ) + ω) ^ 2 / (4 * σ ^ 2) + ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) from by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring,
      show u - β / 2 * ((n + k : ℤ) : ℝ) - ω / 2 = u - (ω + β * n + β * k) / 2 by push_cast; ring]
    ring
  have heq_f : tensorProd f ω u = ∑' l : ℤ,
      d l * Gabor.translateFun (β / 2 * l) (tensorProd (gaussianPhi σ) ω) u := by
    rw [tensorProd_apply, ← (hf.2 (u - ω)).tsum_eq, ← (hf.2 u).tsum_eq,
      show star (∑' k : ℤ, c k * gaussianPhi σ (u - β * k)) = ∑' k : ℤ, b k from by
        rw [Complex.star_def, Complex.conj_tsum]
        exact tsum_congr fun k ↦ by dsimp only [b]; rw [← Complex.star_def, star_mul'],
      tsum_mul_tsum_of_summable_norm ha_sum hb_sum, ← e.symm.tsum_eq]
    change (∑' q : ℤ × ℤ, a (q.1 - q.2) * b q.2) = _
    rw [hprod_sum.tsum_prod' fun l ↦ hprod_sum.prod_factor l]
    refine tsum_congr fun l ↦ ?_
    dsimp only [d]; rw [← tsum_mul_right]; refine tsum_congr fun k ↦ ?_
    rw [hpair (l - k) k, show (l - k + k : ℤ) = l by ring]
  have hsum_out : Summable fun l : ℤ ↦
      d l * Gabor.translateFun (β / 2 * l) (tensorProd (gaussianPhi σ) ω) u := by
    have hmaj : Summable fun l : ℤ ↦ Cd * Real.exp (-ω ^ 2 / (4 * σ ^ 2)) *
        Real.exp (-(u - β / 2 * l - ω / 2) ^ 2 / (2 * (σ / Real.sqrt 2) ^ 2)) :=
      ((Real.summable_pow_mul_exp_neg_sub_sq 0 ((u - ω / 2) / (β / 2))
        (s := (σ / Real.sqrt 2) / (β / 2)) (by positivity)).mul_left _).congr fun l ↦ by
          simp only [pow_zero, one_mul]; congr 2
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hσ.ne', hβ.ne']; ring
    refine hmaj.of_norm_bounded fun l ↦ ?_
    rw [norm_mul, Gabor.translateFun_apply, tensorProd_gaussianPhi hσ.ne' ω,
      Gabor.translateFun_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_gaussianPhi]
    exact (mul_le_mul_of_nonneg_right (hd_bd l) (by positivity)).trans_eq (by ring)
  rw [heq_f]; exact hsum_out.hasSum.congr_fun fun l ↦ by rw [Gabor.translateFun_apply]

private lemma norm_fourier_gaborTransform_sq_le {σ β C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C₀)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f) (x ω : ℝ) :
    ‖∫ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤
      Real.sqrt (Real.pi / 2) * σ * C₀ ^ 2 *
        (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 := by
  let K₀ : ℝ := Real.pi * σ ^ 2 * C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2
  obtain ⟨_, hfact_c, _⟩ := thm_spectrogram_factorization hσ hβ hf x
  have hbd : ∀ t : ℝ, ‖((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤
      K₀ * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2) := fun t ↦ by
    rw [hfact_c t]; simpa [K₀] using norm_spectrogram_entire_strip_le hσ hβ hc x ω t 0
  have hdom' : Integrable (fun t : ℝ ↦ K₀ *
      Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi ^ 2 * σ ^ 2)).const_mul K₀).congr
      (Eventually.of_forall fun t ↦ by dsimp only; congr 2; ring)
  have hcont : Continuous fun t : ℝ ↦ ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
    simp_rw [hfact_c]
    exact ((thm_spectrogram_factorization hσ hβ hf x).2.2.continuous.comp
      Complex.continuous_ofReal).mul (by fun_prop)
  have hint_g : Integrable (fun t : ℝ ↦ ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) volume :=
    hdom'.mono' hcont.aestronglyMeasurable (Eventually.of_forall hbd)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint_g.norm hdom' hbd).trans_eq ?_)
  rw [show (fun t : ℝ ↦ K₀ * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2)) =
      fun t : ℝ ↦ K₀ * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * t ^ 2) from
      funext fun t ↦ by congr 2; ring,
    integral_const_mul, integral_gaussian (2 * Real.pi ^ 2 * σ ^ 2)]
  dsimp only [K₀]
  calc Real.pi * σ ^ 2 * C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
        Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2))
      = (Real.pi * σ ^ 2 * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2))) * C₀ ^ 2 *
          (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 := by ring
    _ = _ := by rw [pi_sq_mul_sqrt_gaussian_eq hσ]

private lemma norm_translateFun_dualTensorGaussian_le {σ β K ν : ℝ}
    (hdecay : ∀ t : ℝ, ‖𝓕⁻ (tensorDualLambda σ β) t‖ ≤ K * Real.exp (-ν * |t|))
    (n : ℤ) (p ω : ℝ) :
    ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)‖ ≤
      Real.sqrt 2 * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
        Real.exp (-ν * |p + ω / 2 - β / 2 * n|) := by
  rw [Gabor.translateFun_apply, dualTensorGaussian_def, Gabor.translateFun_apply, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_left (hdecay _) (by positivity)).trans_eq ?_
  rw [show p + ω - β / 2 * (n : ℝ) - ω / 2 = p + ω / 2 - β / 2 * (n : ℝ) by ring]; ring

private lemma tsum_full_exp_neg_mul_le {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (p ω : ℝ) :
    Summable (fun n : ℤ ↦ Real.exp (-ν * |p + ω / 2 - β / 2 * n|)) ∧
      ∑' n : ℤ, Real.exp (-ν * |p + ω / 2 - β / 2 * n|) ≤ 2 + 4 / (ν * β) := by
  let a : ℝ := ν * β / 2
  have ha : 0 < a := by positivity
  let u : ℝ := (2 * p + ω) / β
  have hrew : ∀ n : ℤ, Real.exp (-ν * |p + ω / 2 - β / 2 * n|) = Real.exp (-a * |u - n|) :=
    fun n ↦ by
      congr 1; dsimp only [a, u]
      have hsub : p + ω / 2 - β / 2 * (n : ℝ) = (β / 2) * ((2 * p + ω) / β - (n : ℝ)) := by
        field_simp [hβ.ne']
      rw [hsub, abs_mul, abs_of_pos (half_pos hβ)]; ring
  have hr0 : 0 < Real.exp (-a) := Real.exp_pos _
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hgeom_eq : (fun m : ℕ ↦ Real.exp (-a * (m : ℝ))) = fun m ↦ (Real.exp (-a)) ^ m :=
    funext fun m ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
  have hgeom_sum : Summable fun m : ℕ ↦ Real.exp (-a * (m : ℝ)) :=
    hgeom_eq ▸ summable_geometric_of_lt_one hr0.le hr1
  have hgeom_val : (∑' m : ℕ, Real.exp (-a * (m : ℝ))) ≤ 1 + 1 / a := by
    rw [hgeom_eq, tsum_geometric_of_lt_one hr0.le hr1, ← one_div,
      show 1 + 1 / a = (a + 1) / a by field_simp [ha.ne'], div_le_div_iff₀ (sub_pos.mpr hr1) ha]
    linarith [show (a + 1) * Real.exp (-a) ≤ 1 by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one a.exp_pos]; exact Real.add_one_le_exp a]
  let k0 : ℤ := ⌊u⌋
  have hpos_le (m : ℕ) :
      Real.exp (-a * |u - ((k0 + 1 + m : ℤ) : ℝ)|) ≤ Real.exp (-a * (m : ℝ)) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine Real.exp_le_exp.mpr <| mul_le_mul_of_nonpos_left (by
      rw [abs_of_neg (by push_cast; linarith [Int.lt_floor_add_one u])]
      push_cast; linarith [Int.lt_floor_add_one u]) (neg_nonpos.mpr ha.le)
  have hneg_le (m : ℕ) :
      Real.exp (-a * |u - ((k0 - m : ℤ) : ℝ)|) ≤ Real.exp (-a * (m : ℝ)) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine Real.exp_le_exp.mpr <| mul_le_mul_of_nonpos_left (by
      rw [abs_of_nonneg (by push_cast; linarith [Int.floor_le u])]
      push_cast; linarith [Int.floor_le u]) (neg_nonpos.mpr ha.le)
  have hs_pos := hgeom_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpos_le
  have hs_neg := hgeom_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hneg_le
  have hidx_neg : ∀ m : ℕ, (k0 - (m : ℤ) : ℤ) = k0 + 1 + -(m + 1 : ℤ) := fun _ ↦ by omega
  have hsum_all : Summable fun n : ℤ ↦ Real.exp (-a * |u - (n : ℝ)|) :=
    (Equiv.addLeft (k0 + 1)).summable_iff.mp (Summable.of_nat_of_neg_add_one
      (f := fun k : ℤ ↦ Real.exp (-a * |u - ((k0 + 1 + k : ℤ) : ℝ)|))
      hs_pos (hs_neg.congr fun m ↦ by rw [hidx_neg m]))
  refine ⟨hsum_all.congr fun n ↦ (hrew n).symm, ?_⟩
  simp_rw [hrew]
  have hs_shift : Summable fun k : ℤ ↦ Real.exp (-a * |u - ((k0 + 1 + k : ℤ) : ℝ)|) :=
    (Equiv.addLeft (k0 + 1)).summable_iff.mpr hsum_all
  have hsplit_real : (∑' n : ℤ, Real.exp (-a * |u - (n : ℝ)|)) =
      (∑' m : ℕ, Real.exp (-a * |u - ((k0 + 1 + m : ℤ) : ℝ)|)) +
        ∑' m : ℕ, Real.exp (-a * |u - ((k0 - m : ℤ) : ℝ)|) := by
    have heq_shift : (∑' n : ℤ, Real.exp (-a * |u - (n : ℝ)|)) =
        ∑' k : ℤ, Real.exp (-a * |u - ((k0 + 1 + k : ℤ) : ℝ)|) :=
      ((Equiv.addLeft (k0 + 1)).tsum_eq (fun n : ℤ ↦ Real.exp (-a * |u - (n : ℝ)|))).symm
    rw [heq_shift, tsum_of_nat_of_neg_add_one
      (f := fun k : ℤ ↦ Real.exp (-a * |u - ((k0 + 1 + k : ℤ) : ℝ)|))
      (hs_shift.comp_injective Nat.cast_injective)
      (hs_shift.comp_injective fun _ _ h ↦ by omega)]
    congr 1; exact tsum_congr fun m ↦ by rw [← hidx_neg m]
  rw [hsplit_real]
  refine ((add_le_add ((hs_pos.tsum_le_tsum hpos_le hgeom_sum).trans hgeom_val)
    ((hs_neg.tsum_le_tsum hneg_le hgeom_sum).trans hgeom_val)).trans_eq ?_)
  dsimp only [a]; field_simp [hν.ne', hβ.ne']; ring

private lemma tsum_tail_exp_neg_mul_le {β r s ν : ℝ} (hβ : 0 < β) (hr : 0 < r) (hs : 0 < s)
    (hν : 0 < ν) {m N : ℕ} (hN : N = Nat.ceil (2 / β * (s + r / 2)) + m)
    {p ω : ℝ} (hp : p ∈ Set.Icc (-s) s) (hω : ω ∈ Set.Icc 0 r) :
    Summable (fun n : ℤ ↦ Real.exp (-ν * |p + ω / 2 - β / 2 * n|)) ∧
    (∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * ((N : ℤ) + 1 + k)|)) +
      (∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * (-(N : ℤ) - 1 - k)|)) ≤
      (4 / (ν * β)) * Real.exp (-(ν * β / 2) * m) := by
  let N₀ : ℕ := Nat.ceil (2 / β * (s + r / 2))
  have hN_eq : (N : ℝ) = (N₀ : ℝ) + (m : ℝ) := by exact_mod_cast hN
  have hcenter : |p + ω / 2| ≤ β / 2 * (N₀ : ℝ) :=
    (abs_le.mpr ⟨by linarith [hp.1, hω.1], by linarith [hp.2, hω.2]⟩).trans
      ((by field_simp [hβ.ne'] : s + r / 2 = (β / 2) * (2 / β * (s + r / 2))).trans_le
        (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)))
  let a : ℝ := ν * β / 2
  have ha : 0 < a := by positivity
  let g_exp : ℝ → ℝ := fun u ↦ Real.exp (-a * u)
  have hg_anti : AntitoneOn g_exp (Ici 0) := fun u _ v _ huv ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left huv (neg_nonpos.mpr ha.le))
  have hint_R : ∀ R : ℝ, ∫ x in (0 : ℝ)..R, g_exp x = (1 - Real.exp (-a * R)) / a := fun R ↦ by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun y : ℝ ↦ (-a)⁻¹ * Real.exp (-a * y)) (Real.exp (-a * x)) x := fun x _ ↦ by
      convert (((hasDerivAt_id' x).const_mul (-a)).exp).const_mul (-a)⁻¹ using 1
      field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]; field_simp [ha.ne']; ring
  have hlim_R : Tendsto (fun R : ℝ ↦ (1 - Real.exp (-a * R)) / a) atTop (𝓝 (2 / (ν * β))) := by
    have he0 : Tendsto (fun R : ℝ ↦ Real.exp (-a * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    rw [show 2 / (ν * β) = (1 - (0 : ℝ)) / a by dsimp only [a]; field_simp [hν.ne', hβ.ne']; ring]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub he0).div_const a
  have hg_int : IntegrableOn g_exp (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (2 / (ν * β)) 0
      (fun _ : ℕ ↦ Continuous.integrableOn_Ioc (by fun_prop)) tendsto_natCast_atTop_atTop
      ((hlim_R.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
        simp_rw [Function.comp_apply, ← hint_R (n : ℝ), g_exp,
          Real.norm_of_nonneg (Real.exp_pos _).le])
  have hcomp := hg_anti.tsum_add_one_le_integral hg_int fun _ _ ↦ (Real.exp_pos _).le
  have hgeom := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  have hsum_g : Summable fun k : ℕ ↦ g_exp (k + 1 : ℕ) := (summable_nat_add_iff 1).mpr
    (show Summable fun k : ℕ ↦ g_exp (k : ℝ) from
      hgeom.congr fun k ↦ by dsimp only [g_exp]; rw [← Real.exp_nat_mul, mul_comm])
  have hsum_g_le : (∑' k : ℕ, g_exp (k + 1 : ℕ)) ≤ 2 / (ν * β) :=
    hcomp.trans_eq (tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id)
      (hlim_R.congr fun R ↦ (hint_R R).symm))
  have hbranch : ∀ (s_idx : ℕ → ℤ)
      (hs_idx : ∀ k : ℕ, ((N₀ : ℝ) + (m : ℝ) + (k + 1 : ℕ)) ≤ |(s_idx k : ℝ)|),
      ∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * (s_idx k : ℝ)|) ≤
        (2 / (ν * β)) * Real.exp (-(ν * β / 2) * m) := fun s_idx hs_idx ↦ by
    have hle : ∀ k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * (s_idx k : ℝ)|) ≤
        Real.exp (-(ν * β / 2) * m) * g_exp (k + 1 : ℕ) := fun k ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have htri : β / 2 * |(s_idx k : ℝ)| ≤ |p + ω / 2 - β / 2 * (s_idx k : ℝ)| + |p + ω / 2| := by
        have h0 := abs_add_le (β / 2 * (s_idx k : ℝ) - (p + ω / 2)) (p + ω / 2)
        rwa [sub_add_cancel, abs_mul, abs_of_pos (half_pos hβ), abs_sub_comm] at h0
      have hgap : β / 2 * ((m : ℝ) + (k + 1 : ℕ)) ≤ |p + ω / 2 - β / 2 * (s_idx k : ℝ)| := by
        linarith [mul_le_mul_of_nonneg_left (hs_idx k) (half_pos hβ).le]
      change -ν * |p + ω / 2 - β / 2 * (s_idx k : ℝ)| ≤
        -(ν * β / 2) * (m : ℝ) + -(ν * β / 2) * ((k + 1 : ℕ) : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left hgap hν.le]
    have hs1 := (hsum_g.mul_left (Real.exp (-(ν * β / 2) * m))).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) hle
    exact ((hs1.tsum_le_tsum hle (hsum_g.mul_left _)).trans_eq tsum_mul_left).trans
      ((mul_le_mul_of_nonneg_left hsum_g_le (Real.exp_pos _).le).trans_eq (mul_comm _ _))
  refine ⟨(tsum_full_exp_neg_mul_le hβ hν p ω).1, ?_⟩
  have hb1 := hbranch (fun k : ℕ ↦ (N : ℤ) + 1 + k) fun k ↦ by
    rw [abs_of_nonneg (by positivity)]; push_cast; linarith
  have hb2 := hbranch (fun k : ℕ ↦ -(N : ℤ) - 1 - k) fun k ↦ by
    rw [abs_of_neg (by push_cast; linarith)]; push_cast; linarith
  simp only [Int.cast_natCast] at hb1 hb2 ⊢
  have h1' : (∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * ((N : ℝ) + 1 + (k : ℝ))|)) ≤
      (2 / (ν * β)) * Real.exp (-(ν * β / 2) * m) := by simpa only [Int.cast_add,
        Int.cast_natCast, Int.cast_one] using hb1
  have h2' : (∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * (-(N : ℝ) - 1 - (k : ℝ))|)) ≤
      (2 / (ν * β)) * Real.exp (-(ν * β / 2) * m) := by simpa only [Int.cast_sub, Int.cast_neg,
        Int.cast_natCast, Int.cast_one] using hb2
  exact (add_le_add h1' h2').trans_eq (by ring)

private lemma dualApproxSum_noisy_eq (σ β h : ℝ) (N H : ℕ) (f : ℝ → ℂ)
    (η : ℤ → ℤ → ℝ) (p ω : ℝ) :
    dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (trapezoidalRule (fun t : ℝ ↦
          ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) h H +
          (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ((η n k : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ))) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω) := by
  rw [dualApproxSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [trapezoidalRule_def]
  have hsum_k : (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      ((noisySpectrogram σ β h f η n k : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ))) =
      (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ((‖gaborTransform σ f (β / 2 * n) (h * k)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((h * k : ℝ) : ℂ))) +
      (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ((η n k : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [noisySpectrogram_def, Complex.ofReal_add, add_mul,
      show ((h * (k : ℝ) : ℝ) : ℂ) = (h : ℂ) * (k : ℂ) by push_cast; rfl,
      ← mul_assoc (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) (h : ℂ) (k : ℂ)]
  rw [hsum_k]; ring

/-- **Quadrature and Truncation Error Bound**: for $f \in V_\beta^\infty(\varphi^\sigma)$,
$N = \lceil \frac{2}{\beta}(s + \frac{r}{2}) \rceil + m$, $p \in [-s, s]$, and
$\omega \in [0, r]$, bounds $|f_\omega(p + \omega) - S_{N,H,h}(p, \omega)|$. -/
theorem lma_error_bound {σ β r s h K ν C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {η : ℤ → ℤ → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hν : 0 < ν)
    (hc : ∀ n : ℤ, ‖c n‖ ≤ C₀) (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (hdecay : ∀ t : ℝ, ‖𝓕⁻ (tensorDualLambda σ β) t‖ ≤ K * Real.exp (-ν * |t|))
    {m N : ℕ} (H : ℕ) (hN : N = Nat.ceil (2 / β * (s + r / 2)) + m)
    {p ω : ℝ} (hp : p ∈ Set.Icc (-s) s) (hω : ω ∈ Set.Icc 0 r) :
    ‖tensorProd f ω (p + ω) -
        dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω‖ ≤
      4 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (σ / (ν * β)) *
        (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 *
        Real.exp (-(ν * β / 2) * m) +
      2 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) * σ *
        (2 + 4 / (ν * β)) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 *
        (1 / (Real.exp (1 / (σ * h)) - 1)) +
      Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
        (2 + 4 / (ν * β)) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 *
        Real.exp (-2 * (Real.pi * H * h * σ) ^ 2) +
      Real.sqrt 2 * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
        (2 + 4 / (ν * β)) * h * noiseOpNorm N H η := by
  let f_coeff : ℤ → ℂ := fun n ↦
    ∫ t : ℝ, ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))
  let dual_n : ℤ → ℂ := fun n ↦
    Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)
  have hbio := hasSum_biorthogonal_tensorProd_gaussianPhi hσ hβ ω
    (inShiftSpace_tensorProd_gaussianPhi hσ hβ hc hf ω) (p + ω)
  have hbio_eq : tensorProd f ω (p + ω) = ∑' n : ℤ, f_coeff n * dual_n n := by
    rw [← hbio.tsum_eq]; refine tsum_congr fun n ↦ ?_
    dsimp only [f_coeff, dual_n]
    rw [fourierTransform_norm_sq_gaborTransform_eq hσ hβ hc hf (β / 2 * n) ω]
  let g_conj : ℤ → ℂ := fun n ↦
    trapezoidalRule (fun t : ℝ ↦
      ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) h H +
    (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      ((η n k : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ))
  have happrox_eq : dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g_conj n * dual_n n :=
    dualApproxSum_noisy_eq σ β h N H f η p ω
  let Cf : ℝ := Real.sqrt (Real.pi / 2) * σ * C₀ ^ 2 *
    (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2
  let Cd : ℝ := Real.sqrt 2 * K * Real.exp (ω ^ 2 / (4 * σ ^ 2))
  have htail_prep := tsum_tail_exp_neg_mul_le hβ hr hs hν hN hp hω
  have hsum_series : Summable fun n : ℤ ↦ f_coeff n * dual_n n :=
    (htail_prep.1.mul_left (Cf * Cd)).of_norm_bounded fun n ↦ by
      rw [norm_mul]
      exact (mul_le_mul (norm_fourier_gaborTransform_sq_le hσ hβ hc hf (β / 2 * n) ω)
        (norm_translateFun_dualTensorGaussian_le hdecay n p ω) (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [Cf, Cd]; ring)
  rw [hbio_eq, happrox_eq, tsum_int_split_Icc_qe hsum_series N,
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hbranch_tail : ∀ (s_idx : ℕ → ℤ), Function.Injective s_idx →
      ‖∑' k : ℕ, f_coeff (s_idx k) * dual_n (s_idx k)‖ ≤
        Cf * Cd * ∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * (s_idx k : ℝ)|) :=
    fun s_idx hinj ↦ by
      have hle : ∀ k : ℕ, ‖f_coeff (s_idx k) * dual_n (s_idx k)‖ ≤
          (Cf * Cd) * Real.exp (-ν * |p + ω / 2 - β / 2 * (s_idx k : ℝ)|) := fun k ↦ by
        rw [norm_mul]
        exact (mul_le_mul (norm_fourier_gaborTransform_sq_le hσ hβ hc hf _ ω)
          (norm_translateFun_dualTensorGaussian_le hdecay (s_idx k) p ω)
          (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [Cf, Cd]; ring)
      have hsm := (htail_prep.1.comp_injective hinj).mul_left (Cf * Cd)
      have hnorm_s := hsm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
      exact (norm_tsum_le_tsum_norm hnorm_s).trans
        ((hnorm_s.tsum_le_tsum hle hsm).trans_eq tsum_mul_left)
  have hsqrt_pi : Cf * Cd = Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
      (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 := by
    have hpi : Real.sqrt (Real.pi / 2) * Real.sqrt 2 = Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ two_ne_zero]
    dsimp only [Cf, Cd]
    calc Real.sqrt (Real.pi / 2) * σ * C₀ ^ 2 * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 *
          (Real.sqrt 2 * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)))
        = (Real.sqrt (Real.pi / 2) * Real.sqrt 2) * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
            (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 := by ring
      _ = _ := by rw [hpi]
  have heps1 : ‖(∑' k : ℕ, f_coeff ((N : ℤ) + 1 + k) * dual_n ((N : ℤ) + 1 + k)) +
        ∑' k : ℕ, f_coeff (-(N : ℤ) - 1 - k) * dual_n (-(N : ℤ) - 1 - k)‖ ≤
      4 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (σ / (ν * β)) *
        (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 *
        Real.exp (-(ν * β / 2) * m) := by
    have hb1 := hbranch_tail (fun k : ℕ ↦ (N : ℤ) + 1 + k)
      (fun a b (h : (N : ℤ) + 1 + a = (N : ℤ) + 1 + b) ↦ by omega)
    have hb2 := hbranch_tail (fun k : ℕ ↦ -(N : ℤ) - 1 - k)
      (fun a b (h : -(N : ℤ) - 1 - a = -(N : ℤ) - 1 - b) ↦ by omega)
    have hb1' : ‖∑' k : ℕ, f_coeff ((N : ℤ) + 1 + k) * dual_n ((N : ℤ) + 1 + k)‖ ≤
        Cf * Cd * ∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * ((N : ℝ) + 1 + k)|) := by
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hb1
    have hb2' : ‖∑' k : ℕ, f_coeff (-(N : ℤ) - 1 - k) * dual_n (-(N : ℤ) - 1 - k)‖ ≤
        Cf * Cd * ∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * (-(N : ℝ) - 1 - k)|) := by
      simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] using hb2
    calc ‖(∑' k : ℕ, f_coeff ((N : ℤ) + 1 + k) * dual_n ((N : ℤ) + 1 + k)) +
          ∑' k : ℕ, f_coeff (-(N : ℤ) - 1 - k) * dual_n (-(N : ℤ) - 1 - k)‖
        ≤ Cf * Cd * ((∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * ((N : ℝ) + 1 + k)|)) +
            ∑' k : ℕ, Real.exp (-ν * |p + ω / 2 - β / 2 * (-(N : ℝ) - 1 - k)|)) :=
          (norm_add_le _ _).trans ((add_le_add hb1' hb2').trans_eq (mul_add _ _ _).symm)
      _ ≤ (Cf * Cd) * ((4 / (ν * β)) * Real.exp (-(ν * β / 2) * m)) :=
          mul_le_mul_of_nonneg_left htail_prep.2 (by positivity)
      _ = _ := by rw [hsqrt_pi]; ring
  let E_quad : ℝ := Cf * (2 * Real.exp (|ω| / σ + 1) / (Real.exp (1 / (σ * h)) - 1) +
    Real.exp (-2 * (Real.pi * H * h * σ) ^ 2))
  have hcoeff_diff : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ‖f_coeff n - g_conj n‖ ≤ E_quad + h * noiseOpNorm N H η := fun n hn ↦ by
    dsimp only [f_coeff, g_conj]; rw [sub_add_eq_sub_sub]
    have hq : ‖(∫ t : ℝ, ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) -
        trapezoidalRule (fun t : ℝ ↦ ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) h H‖ ≤ E_quad :=
      (norm_integral_spectrogram_sub_trapezoidalRule_le hσ hβ hh hc hf (β / 2 * n) ω H).trans_eq
        (by dsimp only [E_quad, Cf]; ring)
    have hη_sum : ‖(h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ((η n k : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ))‖ ≤
        h * noiseOpNorm N H η := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hh.le
      exact (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ) =
            ((-2 * Real.pi * ω * h * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]).trans (row_abs_sum_le_noiseOpNorm N H η hn)
    exact (norm_sub_le _ _).trans (add_le_add hq hη_sum)
  have heps2 : ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (f_coeff n * dual_n n - g_conj n * dual_n n)‖ ≤
      2 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) * σ *
        (2 + 4 / (ν * β)) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 *
        (1 / (Real.exp (1 / (σ * h)) - 1)) +
      Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
        (2 + 4 / (ν * β)) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 * C₀ ^ 2 *
        Real.exp (-2 * (Real.pi * H * h * σ) ^ 2) +
      Real.sqrt 2 * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
        (2 + 4 / (ν * β)) * h * noiseOpNorm N H η := by
    have hE_nn : 0 ≤ E_quad + h * noiseOpNorm N H η := by
      have hden_pos : 0 < Real.exp (1 / (σ * h)) - 1 := by
        linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 1 / (σ * h))]
      have hη_nn := noiseOpNorm_nonneg N H η
      dsimp only [E_quad]; positivity
    have hfin_le : ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (f_coeff n * dual_n n - g_conj n * dual_n n)‖ ≤
        (E_quad + h * noiseOpNorm N H η) * Cd *
          ∑' n : ℤ, Real.exp (-ν * |p + ω / 2 - β / 2 * n|) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_n : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖f_coeff n * dual_n n - g_conj n * dual_n n‖ ≤
            ((E_quad + h * noiseOpNorm N H η) * Cd) * Real.exp (-ν * |p + ω / 2 - β / 2 * n|) :=
        fun n hn ↦ by
          rw [← sub_mul, norm_mul]
          exact (mul_le_mul (hcoeff_diff n hn)
            (norm_translateFun_dualTensorGaussian_le hdecay n p ω)
            (norm_nonneg _) hE_nn).trans_eq (by ring)
      exact ((Finset.sum_le_sum hterm_n).trans
        ((htail_prep.1.mul_left _).sum_le_tsum _ fun _ _ ↦ by positivity)).trans_eq tsum_mul_left
    calc ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f_coeff n * dual_n n - g_conj n * dual_n n)‖
        ≤ (E_quad + h * noiseOpNorm N H η) * Cd *
            ∑' n : ℤ, Real.exp (-ν * |p + ω / 2 - β / 2 * n|) := hfin_le
      _ ≤ (E_quad + h * noiseOpNorm N H η) * Cd * (2 + 4 / (ν * β)) :=
          mul_le_mul_of_nonneg_left (tsum_full_exp_neg_mul_le hβ hν p ω).2 (by positivity)
      _ = _ := by
          have hexp_split : Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) =
              Real.exp (ω ^ 2 / (4 * σ ^ 2)) * Real.exp (|ω| / σ + 1) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]
          calc (E_quad + h * noiseOpNorm N H η) * Cd * (2 + 4 / (ν * β))
              = (Cf * Cd) * (2 * Real.exp (|ω| / σ + 1) / (Real.exp (1 / (σ * h)) - 1) +
                  Real.exp (-2 * (Real.pi * H * h * σ) ^ 2)) * (2 + 4 / (ν * β)) +
                h * noiseOpNorm N H η * Cd * (2 + 4 / (ν * β)) := by dsimp only [E_quad]; ring
            _ = _ := by rw [hsqrt_pi]; dsimp only [Cd]; ring
  refine (norm_add_le _ _).trans (by linarith [heps1, heps2])

/-! ### 3. Explicit Quantitative Constants (Section 4.2) -/

private lemma tsum_norm_translateFun_dualTensorGaussian_le_of_bounds {σ β r : ℝ}
    (hβ : 0 < β) (hσ_lo : β / 4 ≤ σ) (hσ_hi : σ ≤ β / 2)
    (hr_hi : r ≤ 2 * σ) {ω : ℝ} (hω : ω ∈ Set.Icc 0 r) (p : ℝ) :
    Summable (fun n : ℤ ↦
      ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)‖) ∧
    (∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)‖) ≤
      40000 * (2 + 16 / β) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 := by
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_div_lt_one_qe (sq_pos_of_pos hβ) (by positivity)
  have hc_lo : Real.exp (-2) ≤ c := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; nlinarith)
  have hc_hi : c ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by
    rw [neg_div, show (-1 / 2 : ℝ) = -(1 / 2) by ring, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith)
  have hexp_half : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_gt_d9,
        show Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 by rw [← Real.exp_nat_mul]; norm_num]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hxi_lo := thetaReciprocalXi_ge_one_fifth hc_lo hc_hi
  have hxi_inv : |thetaReciprocalXi c|⁻¹ ≤ 5 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hxi_lo)]
    exact (inv_anti₀ (by norm_num) hxi_lo).trans_eq (by norm_num)
  have hc_two_thirds : c ≤ 2 / 3 := hc_hi.trans hexp_half
  have hgeom := summable_geometric_of_lt_one hc0.le hc1
  have hgeom_le : (∑' m : ℕ, c ^ m) ≤ 3 :=
    (tsum_geometric_of_lt_one hc0.le hc1).le.trans
      ((inv_anti₀ (by linarith) (by linarith : 1 - 2 / 3 ≤ 1 - c)).trans_eq (by norm_num))
  have hhalf_sum : (∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2)) ≤ 3 := by
    have hle (m : ℕ) : c ^ (((m : ℝ) + 1 / 2) ^ 2) ≤ c ^ m := by
      rw [← Real.rpow_natCast c]; exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (by nlinarith)
    exact ((hgeom.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hc0.le _) hle).tsum_le_tsum hle
      hgeom).trans hgeom_le
  have ha_sum : Summable (fun k : ℤ ↦ ‖thetaReciprocalCoeff c k‖) ∧
      (∑' k : ℤ, ‖thetaReciprocalCoeff c k‖) ≤ 180 := by
    refine ⟨summable_norm_thetaReciprocalCoeff hc0 hc1, ?_⟩
    have hnatAbs_neg : ∀ m : ℕ, (-(m + 1 : ℤ)).natAbs = m + 1 := fun m ↦ by omega
    have hnat : Summable fun m : ℕ ↦ c ^ ((m : ℤ).natAbs : ℝ) :=
      hgeom.congr fun m ↦ by simp only [Int.natAbs_natCast, Real.rpow_natCast]
    have hneg : Summable fun m : ℕ ↦ c ^ ((-(m + 1 : ℤ)).natAbs : ℝ) :=
      (hgeom.comp_injective Nat.succ_injective).congr fun m ↦ by
        simp only [Function.comp_apply, Nat.succ_eq_add_one, hnatAbs_neg, Real.rpow_natCast]
    have hpow_sum : (∑' k : ℤ, c ^ (k.natAbs : ℝ)) ≤ 6 := by
      rw [tsum_of_nat_of_neg_add_one hnat hneg]
      have h1 : (∑' m : ℕ, c ^ ((m : ℤ).natAbs : ℝ)) ≤ 3 := by
        simpa only [Int.natAbs_natCast, Real.rpow_natCast] using hgeom_le
      have h2 : (∑' m : ℕ, c ^ ((-(m + 1 : ℤ)).natAbs : ℝ)) ≤ 3 :=
        (hneg.tsum_le_tsum (fun m ↦ by
          rw [hnatAbs_neg, Real.rpow_natCast]
          exact pow_le_pow_of_le_one hc0.le hc1.le (by omega)) hgeom).trans hgeom_le
      linarith
    have hcoeff_le (k : ℤ) : ‖thetaReciprocalCoeff c k‖ ≤ 30 * c ^ (k.natAbs : ℝ) := by
      rw [Real.norm_eq_abs]
      have hC : 2 / |thetaReciprocalXi c| * ∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2) ≤ 30 :=
        (mul_le_mul (show 2 / |thetaReciprocalXi c| ≤ 10 by rw [div_eq_mul_inv]; linarith)
          hhalf_sum (tsum_nonneg fun _ ↦ Real.rpow_nonneg hc0.le _) (by norm_num)).trans_eq
          (by norm_num)
      exact (thetaReciprocalCoeff_bound hc0 hc1 k).trans
        (((by ring : 2 / |thetaReciprocalXi c| * c ^ (k.natAbs : ℝ) *
            (∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2)) =
          (2 / |thetaReciprocalXi c| * ∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2)) *
            c ^ (k.natAbs : ℝ))).trans_le
          (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hc0.le _)))
    have hnat_z : Summable fun k : ℤ ↦ c ^ (k.natAbs : ℝ) :=
      Summable.of_nat_of_neg_add_one hnat hneg
    exact (((summable_norm_thetaReciprocalCoeff hc0 hc1).tsum_le_tsum hcoeff_le
      (hnat_z.mul_left 30)).trans_eq tsum_mul_left).trans
      ((mul_le_mul_of_nonneg_left hpow_sum (by norm_num)).trans_eq (by norm_num))
  let t₀ : ℝ := p + ω / 2
  have hm_sum : Summable (fun m : ℤ ↦ Real.exp (-(t₀ - β / 2 * (m : ℝ)) ^ 2 / σ ^ 2)) ∧
      (∑' m : ℤ, Real.exp (-(t₀ - β / 2 * (m : ℝ)) ^ 2 / σ ^ 2)) ≤ 3 := by
    let s₀ : ℝ := Real.sqrt 2 * σ / β
    have hs₀ : 0 < s₀ := by positivity
    let c₀ : ℝ := 2 * t₀ / β
    have hrew : ∀ m : ℤ, Real.exp (-(t₀ - β / 2 * (m : ℝ)) ^ 2 / σ ^ 2) =
        Real.exp (-((m : ℝ) - c₀) ^ 2 / (2 * s₀ ^ 2)) := fun m ↦ by
      congr 1; dsimp only [s₀, c₀]
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp [hσ.ne', hβ.ne']; ring
    refine ⟨(Real.summable_pow_mul_exp_neg_sub_sq 0 c₀ (s := s₀) hs₀.ne').congr
      (fun m ↦ by simp only [pow_zero, one_mul, hrew m]), ?_⟩
    simp_rw [hrew]; refine (gaussianLatticeSum_shift_bound hs₀ c₀).trans ?_
    have hpi_le : Real.sqrt Real.pi ≤ 2 := by
      nlinarith [Real.pi_lt_four, Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi]
    have hprod : s₀ * Real.sqrt (2 * Real.pi) ≤ 2 := by
      have heq : s₀ * Real.sqrt (2 * Real.pi) = (2 * σ / β) * Real.sqrt Real.pi := by
        dsimp only [s₀]
        calc Real.sqrt 2 * σ / β * Real.sqrt (2 * Real.pi)
            = (Real.sqrt 2 * Real.sqrt 2) * σ / β * Real.sqrt Real.pi := by
              rw [Real.sqrt_mul zero_le_two]; ring
          _ = (2 * σ / β) * Real.sqrt Real.pi := by rw [Real.mul_self_sqrt zero_le_two]
      rw [heq]
      nlinarith [show 2 * σ / β ≤ 1 by rw [div_le_one hβ]; linarith, Real.sqrt_nonneg Real.pi]
    linarith
  let ha_fn : ℤ → ℝ := fun k ↦ ‖thetaReciprocalCoeff c k‖
  let hm_fn : ℤ → ℝ := fun m ↦ Real.exp (-(t₀ - β / 2 * (m : ℝ)) ^ 2 / σ ^ 2)
  have ha_norm : Summable fun k : ℤ ↦ ‖ha_fn k‖ := ha_sum.1.norm
  have hm_norm : Summable fun m : ℤ ↦ ‖hm_fn m‖ := hm_sum.1.norm
  let g : ℤ × ℤ → ℝ := fun q ↦ ha_fn q.2 * hm_fn (q.1 - q.2)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q ↦ (q.1 + q.2, q.1), invFun := fun q ↦ (q.2, q.1 - q.2),
      left_inv := fun q ↦ Prod.ext rfl (add_sub_cancel_left q.1 q.2),
      right_inv := fun q ↦ Prod.ext (add_sub_cancel q.2 q.1) rfl }
  have hg_e : (fun q : ℤ × ℤ ↦ g (e q)) = fun q ↦ ha_fn q.1 * hm_fn q.2 :=
    funext fun q ↦ congrArg (ha_fn q.1 * hm_fn ·) (add_sub_cancel_left q.1 q.2)
  have hge_sum : Summable fun q : ℤ × ℤ ↦ g (e q) :=
    hg_e.symm ▸ summable_mul_of_summable_norm ha_norm hm_norm
  have hg_sum : Summable g := e.summable_iff.mp hge_sum
  let K_pre : ℝ := Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (σ * Real.sqrt Real.pi)⁻¹
  have hK_pre : 0 ≤ K_pre := by positivity
  have hpt_n : ∀ n : ℤ,
      ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)‖ ≤
        K_pre * ∑' k : ℤ, g (n, k) := fun n ↦ by
    rw [Gabor.translateFun_apply, dualTensorGaussian_def, Gabor.translateFun_apply,
      show p + ω - β / 2 * (n : ℝ) - ω / 2 = t₀ - β / 2 * (n : ℝ) by dsimp only [t₀]; ring,
      fourierInv_tensorDualLambda_eq hσ hβ, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK_pre
    have hterm_k : ∀ k : ℤ, ‖((thetaReciprocalCoeff c k : ℝ) : ℂ) *
        Complex.exp (-((t₀ - β / 2 * (n : ℝ)) + β / 2 * k) ^ 2 / σ ^ 2 : ℝ)‖ ≤ g (n, k) :=
      fun k ↦ le_of_eq (by
        rw [norm_mul, Complex.norm_real, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        dsimp only [g, ha_fn, hm_fn]; push_cast; congr 3; ring)
    have hs_k := (hg_sum.prod_factor n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_k
    exact (norm_tsum_le_tsum_norm hs_k).trans (hs_k.tsum_le_tsum hterm_k (hg_sum.prod_factor n))
  have hsum_row : Summable fun n : ℤ ↦ K_pre * ∑' k : ℤ, g (n, k) := (hg_sum.prod).mul_left K_pre
  have hsum_dual := hsum_row.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_n
  refine ⟨hsum_dual, ?_⟩
  have hdouble : (∑' n : ℤ, ∑' k : ℤ, g (n, k)) ≤ 540 := by
    rw [← hg_sum.tsum_prod' fun n ↦ hg_sum.prod_factor n, ← e.tsum_eq g, hg_e,
      ← tsum_mul_tsum_of_summable_norm ha_norm hm_norm]
    exact (mul_le_mul ha_sum.2 hm_sum.2
      (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) (by norm_num)).trans_eq (by norm_num)
  have hω_sq : ω ^ 2 / (4 * σ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [hω.1, hω.2, hr_hi]
  have hK_bd : K_pre ≤ 6 / σ := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    have hexp1 : Real.exp (ω ^ 2 / (4 * σ ^ 2)) ≤ 3 :=
      (Real.exp_le_exp.mpr hω_sq).trans Real.exp_one_lt_three.le
    have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi :=
      (Real.le_sqrt zero_le_one Real.pi_pos.le).mpr (by linarith [Real.pi_gt_three])
    have hinv_pi : (σ * Real.sqrt Real.pi)⁻¹ ≤ σ⁻¹ :=
      inv_anti₀ hσ (le_mul_of_one_le_right hσ.le hpi1)
    dsimp only [K_pre]
    exact (mul_le_mul (mul_le_mul hsqrt2 hexp1 (Real.exp_pos _).le (by norm_num))
      hinv_pi (by positivity) (by norm_num)).trans_eq (by rw [div_eq_mul_inv]; norm_num)
  have hfactor_ge : (1 : ℝ) ≤ (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 :=
    (by norm_num : (1 : ℝ) = 1 ^ 2).trans_le
      (pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right (by positivity)) 2)
  have hσ_inv : 1 / σ ≤ 2 + 16 / β :=
    ((div_le_div_iff₀ hσ hβ).mpr (by linarith [hσ_lo])).trans
      ((div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) hβ.le).trans
        (le_add_of_nonneg_left zero_le_two))
  calc ∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)‖
      ≤ ∑' n : ℤ, K_pre * ∑' k : ℤ, g (n, k) := hsum_dual.tsum_le_tsum hpt_n hsum_row
    _ = K_pre * ∑' n : ℤ, ∑' k : ℤ, g (n, k) := tsum_mul_left
    _ ≤ (6 / σ) * 540 := mul_le_mul hK_bd hdouble (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ by
        dsimp only [g, ha_fn, hm_fn]; positivity) (by positivity)
    _ = 3240 * (1 / σ) := by ring
    _ ≤ 40000 * (2 + 16 / β) * 1 := (mul_le_mul (by norm_num : (3240 : ℝ) ≤ 40000) hσ_inv
        (by positivity) (by norm_num)).trans_eq (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor_ge (by positivity)

/-- Quantitative error constants: under $\frac{\beta}{4} \le \sigma \le \frac{\beta}{2} \le 1$
and $0 < r \le 2\sigma$, the four-term error estimate holds with explicit constants
$\mathcal{D} = 40000 (2 + \frac{16}{\beta})(1 + \frac{\sigma}{\beta} 2\sqrt{2\pi})^2$,
$a = \frac{\beta}{8}$, and $b = 2\pi^2\sigma^2$. -/
theorem prop_explicit_error_constants {σ β r s h C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    {η : ℤ → ℤ → ℝ}
    (hβ : 0 < β) (hσ_lo : β / 4 ≤ σ) (hσ_hi : σ ≤ β / 2) (hβ_hi : β / 2 ≤ 1)
    (hr : 0 < r) (hr_hi : r ≤ 2 * σ) (hs : 0 < s) (hh : 0 < h)
    (hc : ∀ n : ℤ, ‖c n‖ ≤ C₀) (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    {m N : ℕ} (H : ℕ) (hN : N = Nat.ceil (2 / β * (s + r / 2)) + m)
    {p ω : ℝ} (hp : p ∈ Set.Icc (-s) s) (hω : ω ∈ Set.Icc 0 r) :
    let D : ℝ := 40000 * (2 + 16 / β) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2
    let a : ℝ := β / 8
    let b : ℝ := 2 * Real.pi ^ 2 * σ ^ 2
    ‖tensorProd f ω (p + ω) -
        dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω‖ ≤
      D * (C₀ ^ 2 * Real.exp (-a * m) +
        C₀ ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1)) +
        C₀ ^ 2 * Real.exp (-b * (H * h) ^ 2) +
        h * noiseOpNorm N H η) := by
  intro D a b
  have hD_def : D = 40000 * (2 + 16 / β) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2 := rfl
  have ⟨ha_def, hb_def⟩ : a = β / 8 ∧ b = 2 * Real.pi ^ 2 * σ ^ 2 := ⟨rfl, rfl⟩
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  have hω_sq : ω ^ 2 / (4 * σ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [hω.1, hω.2, hr_hi]
  have hω_lin : |ω| / σ ≤ 2 := by rw [abs_of_nonneg hω.1, div_le_iff₀ hσ]; linarith [hω.2, hr_hi]
  have hsqrt_pi : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_two, Real.pi_lt_four.le.trans (by norm_num)⟩
  have hexp1 : Real.exp (ω ^ 2 / (4 * σ ^ 2)) ≤ 3 :=
    (Real.exp_le_exp.mpr hω_sq).trans Real.exp_one_lt_three.le
  have hexp4 : Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) ≤ 546 / 10 := by
    have he1 : Real.exp 1 ≤ 27183 / 10000 := Real.exp_one_lt_d9.le.trans (by norm_num)
    refine (Real.exp_le_exp.mpr (by linarith : _ ≤ (4 : ℝ))).trans ?_
    rw [show Real.exp (4 : ℝ) = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 4).trans (by norm_num)
  have hsqrt_pi_d4 : Real.sqrt Real.pi ≤ 178 / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, Real.pi_lt_d4.le.trans (by norm_num)⟩
  let dual_n : ℤ → ℂ := fun n ↦ Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)
  let g_conj : ℤ → ℂ := fun n ↦
    trapezoidalRule (fun t : ℝ ↦ ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) h H +
    (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      ((η n k : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ))
  have hdual_sum := tsum_norm_translateFun_dualTensorGaussian_le_of_bounds
    hβ hσ_lo hσ_hi hr_hi hω p
  let h0 : ℤ → ℤ → ℝ := fun _ _ ↦ 0
  have h0_norm : noiseOpNorm N H h0 = 0 := by
    rw [noiseOpNorm_def]; simp only [h0, abs_zero, Finset.sum_const_zero]
    exact Finset.sup'_eq_of_forall _ _ fun _ _ ↦ rfl
  have hnoiseless := lma_error_bound hσ hβ hr hs hh (by positivity : 0 < 205 / σ)
    (by norm_num : (0 : ℝ) < 1 / 4) hc hf
    (norm_fourierInv_tensorDualLambda_le_of_bounds hβ hσ_lo hσ_hi hβ_hi) H hN hp hω (η := h0)
  rw [h0_norm, mul_zero, add_zero] at hnoiseless
  have hnoise_part : ‖dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω -
      dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) p ω‖ ≤
      D * (h * noiseOpNorm N H η) := by
    rw [dualApproxSum_noisy_eq σ β h N H f η p ω, dualApproxSum_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hdiff_n : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ‖g_conj n * dual_n n -
          (h : ℂ) * ((∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ((noisySpectrogram σ β h f h0 n k : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ))) *
            dual_n n)‖ ≤ (h * noiseOpNorm N H η) * ‖dual_n n‖ := fun n hn ↦ by
      rw [← mul_assoc (h : ℂ), ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [g_conj]; rw [trapezoidalRule_def]
      have hsum0 : (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ((noisySpectrogram σ β h f h0 n k : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ))) =
          ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ((‖gaborTransform σ f (β / 2 * n) (h * k)‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((h * k : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [noisySpectrogram_def]; dsimp only [h0]
          rw [add_zero, Complex.ofReal_mul, Complex.ofReal_intCast,
            ← mul_assoc (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) (h : ℂ) (k : ℂ)]
      rw [hsum0, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hh.le
      exact (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ) =
            ((-2 * Real.pi * ω * h * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]).trans (row_abs_sum_le_noiseOpNorm N H η hn)
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hdiff_n)).trans ?_
    calc ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (h * noiseOpNorm N H η) * ‖dual_n n‖
        ≤ ∑' n : ℤ, (h * noiseOpNorm N H η) * ‖dual_n n‖ :=
          (hdual_sum.1.mul_left _).sum_le_tsum _ fun _ _ ↦
            mul_nonneg (mul_nonneg hh.le (noiseOpNorm_nonneg N H η)) (norm_nonneg _)
      _ = (h * noiseOpNorm N H η) * ∑' n : ℤ, ‖dual_n n‖ := tsum_mul_left
      _ ≤ (h * noiseOpNorm N H η) * D :=
          mul_le_mul_of_nonneg_left hdual_sum.2 (mul_nonneg hh.le (noiseOpNorm_nonneg N H η))
      _ = D * (h * noiseOpNorm N H η) := by ring
  let Φ_β : ℝ := (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2
  have hΦ_nn : 0 ≤ Φ_β := by positivity
  have hB_nn : 0 ≤ 2 + 16 / β := by positivity
  have hD_eq : D = 40000 * (2 + 16 / β) * Φ_β := hD_def
  have ht1 : 4 * Real.sqrt Real.pi * (205 / σ) * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
        (σ / ((1 / 4 : ℝ) * β)) * Φ_β * C₀ ^ 2 * Real.exp (-((1 / 4 : ℝ) * β / 2) * m) ≤
      D * (C₀ ^ 2 * Real.exp (-a * m)) := by
    have hcoeff : 4 * Real.sqrt Real.pi * (205 / σ) * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
        (σ / ((1 / 4 : ℝ) * β)) ≤ 40000 * (2 + 16 / β) := by
      have hsimp : 4 * Real.sqrt Real.pi * (205 / σ) * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
          (σ / ((1 / 4 : ℝ) * β)) =
          (3280 * Real.sqrt Real.pi * Real.exp (ω ^ 2 / (4 * σ ^ 2))) * (1 / β) := by
        field_simp [hσ.ne', hβ.ne']; ring
      have h1 : 3280 * Real.sqrt Real.pi * Real.exp (ω ^ 2 / (4 * σ ^ 2)) ≤ 40000 :=
        (mul_le_mul (by linarith [hsqrt_pi] : 3280 * Real.sqrt Real.pi ≤ 6560) hexp1
          (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
      have h2 : 1 / β ≤ 2 + 16 / β := by
        linarith [div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 16) hβ.le]
      rw [hsimp]; exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    rw [show -((1 / 4 : ℝ) * β / 2) * (m : ℝ) = -a * m by rw [ha_def]; ring,
      mul_assoc (_ * Φ_β), hD_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hΦ_nn) (by positivity)
  have ht2 : 2 * Real.sqrt Real.pi * (205 / σ) *
        Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) * σ *
        (2 + 4 / ((1 / 4 : ℝ) * β)) * Φ_β * C₀ ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1)) ≤
      D * (C₀ ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1))) := by
    have hden_pos : 0 < Real.exp (1 / (σ * h)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hcoeff : 2 * Real.sqrt Real.pi * (205 / σ) *
        Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) * σ * (2 + 4 / ((1 / 4 : ℝ) * β)) ≤
        40000 * (2 + 16 / β) := by
      have hsimp : 2 * Real.sqrt Real.pi * (205 / σ) *
          Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) * σ * (2 + 4 / ((1 / 4 : ℝ) * β)) =
          (410 * Real.sqrt Real.pi * Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1)) *
            (2 + 16 / β) := by field_simp [hσ.ne', hβ.ne']; ring
      have h1 : 410 * Real.sqrt Real.pi * Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) ≤ 40000 :=
        (mul_le_mul (by linarith [hsqrt_pi_d4] : 410 * Real.sqrt Real.pi ≤ 7298 / 10)
          hexp4 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
      rw [hsimp]; exact mul_le_mul_of_nonneg_right h1 hB_nn
    rw [mul_assoc (_ * Φ_β), hD_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hΦ_nn) (by positivity)
  have ht3 : Real.sqrt Real.pi * (205 / σ) * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
        (2 + 4 / ((1 / 4 : ℝ) * β)) * Φ_β * C₀ ^ 2 *
        Real.exp (-2 * (Real.pi * H * h * σ) ^ 2) ≤
      D * (C₀ ^ 2 * Real.exp (-b * (H * h) ^ 2)) := by
    have hcoeff : Real.sqrt Real.pi * (205 / σ) * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
        (2 + 4 / ((1 / 4 : ℝ) * β)) ≤ 40000 * (2 + 16 / β) := by
      have hsimp : Real.sqrt Real.pi * (205 / σ) * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
          (2 + 4 / ((1 / 4 : ℝ) * β)) =
          (205 * Real.sqrt Real.pi * Real.exp (ω ^ 2 / (4 * σ ^ 2))) * (2 + 16 / β) := by
        field_simp [hσ.ne', hβ.ne']; ring
      have h1 : 205 * Real.sqrt Real.pi * Real.exp (ω ^ 2 / (4 * σ ^ 2)) ≤ 40000 :=
        (mul_le_mul (by linarith [hsqrt_pi] : 205 * Real.sqrt Real.pi ≤ 410) hexp1
          (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
      rw [hsimp]; exact mul_le_mul_of_nonneg_right h1 hB_nn
    rw [show -2 * (Real.pi * (H : ℝ) * h * σ) ^ 2 = -b * ((H : ℝ) * h) ^ 2 by rw [hb_def]; ring,
      mul_assoc (_ * Φ_β), hD_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hΦ_nn) (by positivity)
  have htri : ‖tensorProd f ω (p + ω) - dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω‖ ≤
      ‖tensorProd f ω (p + ω) - dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) p ω‖ +
        ‖dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω -
          dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) p ω‖ := by
    rw [norm_sub_rev (dualApproxSum _ _ _ _ _ _ _ _)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [htri, hnoiseless, hnoise_part, ht1, ht2, ht3]

end Papers.arxiv_2109_02494
end
