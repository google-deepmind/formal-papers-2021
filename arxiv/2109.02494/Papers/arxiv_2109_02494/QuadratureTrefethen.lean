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

public import Papers.arxiv_2109_02494.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Spectrogram Factorization and the Trefethen–Weideman Trapezoidal Rule

Formalization of the Gaussian spectrogram factorization and entire extension
(`lma:spectrogram_factorization`) and the Trefethen–Weideman exponential trapezoidal quadrature
error estimate (`thm:trefethen_w`) for Grohs–Liehr (`arXiv:2109.02494v4`).

## Main declarations

- `spectrogramFactorCoeff`, `spectrogramFactorSeries`: Trigonometric series $S_x(z) =
  \sum_\ell b_\ell(x) e^{\pi i \beta \ell z}$.
- `norm_spectrogramFactorCoeff_le`: Gaussian decay bound on `spectrogramFactorCoeff`.
- `thm_spectrogram_factorization`: Factorization of $|\mathcal{G}_\sigma f(x, t)|^2$ and its
  entire extension on $\mathbb{C}$.
- `thm_trefethen_w`: Trefethen–Weideman trapezoidal estimate on a horizontal strip
  $|\mathrm{Im}(z)| < a$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Filter Set Metric TopologicalSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology Interval

namespace Papers.arxiv_2109_02494

/-! ### 1. Spectrogram Factorization Coefficients and Gaussian Bound -/

/-- Trigonometric coefficient $b_\ell(x) = \sum_{j \in \mathbb{Z}} c_{j-\ell}\overline{c_j}
e^{-\beta^2\ell^2/(8\sigma^2)} \varphi^\sigma(x - \frac{\beta}{2}(2j-\ell))$ in the Gaussian
spectrogram factorization. -/
def spectrogramFactorCoeff (σ β : ℝ) (c : ℤ → ℂ) (l : ℤ) (x : ℝ) : ℂ :=
  ∑' j : ℤ, c (j - l) * star (c j) *
    ((Real.exp (-β ^ 2 * (l : ℝ) ^ 2 / (8 * σ ^ 2)) : ℝ) : ℂ) *
    gaussianPhi σ (x - β / 2 * (2 * j - l))

/-- Definitional unfolding of `spectrogramFactorCoeff`. -/
theorem spectrogramFactorCoeff_def (σ β : ℝ) (c : ℤ → ℂ) (l : ℤ) (x : ℝ) :
    spectrogramFactorCoeff σ β c l x = ∑' j : ℤ, c (j - l) * star (c j) *
      ((Real.exp (-β ^ 2 * (l : ℝ) ^ 2 / (8 * σ ^ 2)) : ℝ) : ℂ) *
      gaussianPhi σ (x - β / 2 * (2 * j - l)) := rfl

/-- Trigonometric series $S_x(z) = \sum_{\ell \in \mathbb{Z}} b_\ell(x) e^{\pi i \beta \ell z}$
in the Gaussian spectrogram factorization. -/
def spectrogramFactorSeries (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  ∑' l : ℤ, spectrogramFactorCoeff σ β c l x *
    Complex.exp (Real.pi * Complex.I * (β : ℂ) * (l : ℂ) * z)

/-- Definitional unfolding of `spectrogramFactorSeries`. -/
theorem spectrogramFactorSeries_def (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (z : ℂ) :
    spectrogramFactorSeries σ β c x z = ∑' l : ℤ, spectrogramFactorCoeff σ β c l x *
      Complex.exp (Real.pi * Complex.I * (β : ℂ) * (l : ℂ) * z) := rfl

private lemma tsum_exp_neg_div_le {s : ℝ} (hs : 0 < s) :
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

private lemma gaussianLatticeSum_bound {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (l : ℤ) (x : ℝ) :
    ∑' j : ℤ, Real.exp (-(x - β / 2 * (2 * j - l)) ^ 2 / (2 * σ ^ 2)) ≤
      1 + σ / β * Real.sqrt (2 * Real.pi) := by
  have hs : 0 < σ / β := div_pos hσ hβ
  have hle0 : Real.gaussianLatticeSum (x / β + (l : ℝ) / 2) (σ / β) ≤
      Real.gaussianLatticeSum 0 (σ / β) := by
    rw [Real.gaussianLatticeSum_eq_fourier, Real.gaussianLatticeSum_eq_fourier]
    refine mul_le_mul_of_nonneg_left ((Real.summable_gaussianLatticeFourier _ hs.ne').tsum_le_tsum
      (fun n ↦ by simpa using mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))
      (Real.summable_gaussianLatticeFourier 0 hs.ne')) (by positivity)
  rw [show (fun j : ℤ ↦ Real.exp (-(x - β / 2 * (2 * j - l)) ^ 2 / (2 * σ ^ 2))) =
      fun j : ℤ ↦ Real.exp (-((j : ℝ) - (x / β + (l : ℝ) / 2)) ^ 2 / (2 * (σ / β) ^ 2)) from
    funext fun j ↦ by congr 1; field_simp [hσ.ne', hβ.ne']; ring, ← Real.gaussianLatticeSum_def]
  exact hle0.trans (by rw [Real.gaussianLatticeSum_def]; simpa using tsum_exp_neg_div_le hs)

/-- Gaussian coefficient bound in the spectrogram factorization:
`‖spectrogramFactorCoeff σ β c l x‖ ≤ C ^ 2 * (1 + σ / β * √(2π)) * exp (-(β l / σ)² / 8)`. -/
theorem norm_spectrogramFactorCoeff_le {σ β C : ℝ} {c : ℤ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C) (l : ℤ) (x : ℝ) :
    ‖spectrogramFactorCoeff σ β c l x‖ ≤ C ^ 2 * (1 + σ / β * Real.sqrt (2 * Real.pi)) *
      Real.exp (-(1 / 8 : ℝ) * (β * (l : ℝ) / σ) ^ 2) := by
  have hC : 0 ≤ C := (norm_nonneg (c 0)).trans (hc 0)
  let A : ℝ := C ^ 2 * Real.exp (-β ^ 2 * (l : ℝ) ^ 2 / (8 * σ ^ 2))
  let w : ℤ → ℝ := fun j ↦ A * Real.exp (-(x - β / 2 * (2 * j - l)) ^ 2 / (2 * σ ^ 2))
  have hw_sum : Summable w := ((Real.summable_pow_mul_exp_neg_sub_sq 0 (x / β + (l : ℝ) / 2)
    (s := σ / β) (div_pos hσ hβ).ne').mul_left A).congr fun j ↦ by
      dsimp only [w]; simp only [pow_zero, one_mul]; congr 2; field_simp [hσ.ne', hβ.ne']; ring
  have hterm : ∀ j : ℤ, ‖c (j - l) * star (c j) * ((Real.exp (-β ^ 2 * (l : ℝ) ^ 2 /
      (8 * σ ^ 2)) : ℝ) : ℂ) * gaussianPhi σ (x - β / 2 * (2 * j - l))‖ ≤ w j := fun j ↦ by
    rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_gaussianPhi]
    have hcc : ‖c (j - l)‖ * ‖c j‖ ≤ C ^ 2 := by
      rw [sq]; exact mul_le_mul (hc _) (hc _) (norm_nonneg _) hC
    dsimp only [w, A]; gcongr
  have hnorm_sum := hw_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [spectrogramFactorCoeff_def]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum hterm hw_sum).trans ?_)
  dsimp only [w, A]; rw [tsum_mul_left, show -β ^ 2 * (l : ℝ) ^ 2 / (8 * σ ^ 2) =
    -(1 / 8 : ℝ) * (β * (l : ℝ) / σ) ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_left (gaussianLatticeSum_bound hσ hβ l x)
    (by positivity)).trans_eq (by ring)

/-! ### 2. Gabor Transform Factorization and Entire Extension -/

private lemma summable_exp_neg_quarter_shift {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (x : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-(x - β * k) ^ 2 / (4 * σ ^ 2)) :=
  (Real.summable_pow_mul_exp_neg_sub_sq 0 (x / β) (s := Real.sqrt 2 * σ / β)
    (by positivity)).congr fun k ↦ by
    simp only [pow_zero, one_mul]; congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp [hσ.ne', hβ.ne']; ring

private lemma gaborTransform_shift_gaussianPhi {σ : ℝ} (hσ : 0 < σ) (x t y : ℝ) :
    gaborTransform σ (fun u ↦ gaussianPhi σ (u - y)) x t =
      ((σ * Real.sqrt Real.pi : ℝ) : ℂ) * exp (-(Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2) *
        exp (-Real.pi * I * ((x + y : ℝ) : ℂ) * (t : ℂ)) *
        ((Real.exp (-(x - y) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) := by
  rw [gaborTransform_apply, ← integral_add_right_eq_self _ ((x + y) / 2)]
  have hrewrite : (fun u : ℝ ↦ gaussianPhi σ (u + (x + y) / 2 - y) *
        star (gaussianPhi σ (u + (x + y) / 2 - x)) *
        exp (-2 * Real.pi * I * ((u + (x + y) / 2 : ℝ) : ℂ) * (t : ℂ))) =
      fun u : ℝ ↦ (exp (-Real.pi * I * ((x + y : ℝ) : ℂ) * (t : ℂ)) *
          ((Real.exp (-(x - y) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)) *
        (exp (I * (-2 * Real.pi * (t : ℂ)) * (u : ℂ)) *
          exp (-((1 / σ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) := funext fun u ↦ by
    rw [star_gaussianPhi, gaussianPhi_apply, gaussianPhi_apply, ← Complex.ofReal_mul,
      ← Real.exp_add, show -(u + (x + y) / 2 - y) ^ 2 / (2 * σ ^ 2) + -(u + (x + y) / 2 - x) ^ 2 /
        (2 * σ ^ 2) = -(x - y) ^ 2 / (4 * σ ^ 2) + -(1 / σ ^ 2) * u ^ 2 from by
        field_simp [hσ.ne']; ring, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_exp, show exp (-2 * Real.pi * I * ((u + (x + y) / 2 : ℝ) : ℂ) * (t : ℂ)) =
        exp (-Real.pi * I * ((x + y : ℝ) : ℂ) * (t : ℂ)) * exp (I * (-2 * Real.pi * (t : ℂ)) *
          (u : ℂ)) from by rw [← Complex.exp_add]; congr 1; push_cast; ring]; push_cast; ring
  have hpow : ((Real.pi : ℂ) / ((1 / σ ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((σ * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, div_div_eq_mul_div, div_one,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le, mul_comm (Real.sqrt Real.pi) σ]
  have hfour := fourierIntegral_gaussian (by rw [Complex.ofReal_re]; positivity :
    0 < ((1 / σ ^ 2 : ℝ) : ℂ).re) (-2 * Real.pi * (t : ℂ))
  rw [hrewrite, integral_const_mul, hfour, hpow, show exp (-(-2 * Real.pi * (t : ℂ)) ^ 2 /
      (4 * ((1 / σ ^ 2 : ℝ) : ℂ))) = exp (-(Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2) from by
      congr 1; push_cast; field_simp [hσ.ne']; ring]; ring

private lemma gaborTransform_expansion {σ β C : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C)
    (hf_sum : ∀ u : ℝ, HasSum (fun k : ℤ ↦ c k * gaussianPhi σ (u - β * k)) (f u)) (x t : ℝ) :
    gaborTransform σ f x t = ((σ * Real.sqrt Real.pi : ℝ) : ℂ) *
      exp (-(Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2) * exp (-Real.pi * I * (x : ℂ) * (t : ℂ)) *
      ∑' k : ℤ, c k * ((Real.exp (-(x - β * k) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        exp (-Real.pi * I * (β : ℂ) * (k : ℂ) * (t : ℂ)) := by
  let F : ℤ → ℝ → ℂ := fun k u ↦ c k * gaussianPhi σ (u - β * k) *
    star (gaussianPhi σ (u - x)) * exp (-2 * Real.pi * I * (u : ℂ) * (t : ℂ))
  have hnorm_F : ∀ k : ℤ, (fun u : ℝ ↦ ‖F k u‖) = fun u : ℝ ↦ (‖c k‖ *
      Real.exp (-(x - β * k) ^ 2 / (4 * σ ^ 2))) * Real.exp (-(1 / σ ^ 2) *
      (u - (x + β * k) / 2) ^ 2) := fun k ↦ funext fun u ↦ by
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_gaussianPhi, norm_gaussianPhi,
      show -2 * Real.pi * I * (u : ℂ) * (t : ℂ) = ((-2 * Real.pi * u * t : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc (‖c k‖), ← Real.exp_add,
      mul_assoc]; congr 2; rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
  have hF_int : ∀ k : ℤ, Integrable (F k) volume := fun k ↦
    ⟨by simp only [F, gaussianPhi_apply]; fun_prop, by
      rw [← hasFiniteIntegral_norm_iff, hnorm_F k]
      exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).comp_sub_right
        ((x + β * k) / 2) |>.const_mul _).hasFiniteIntegral⟩
  have hF_sum : Summable fun k : ℤ ↦ ∫ u : ℝ, ‖F k u‖ := by
    simp_rw [hnorm_F, integral_const_mul, integral_sub_right_eq_self
      (fun u : ℝ ↦ Real.exp (-(1 / σ ^ 2) * u ^ 2)), integral_gaussian (1 / σ ^ 2),
      div_div_eq_mul_div, div_one, mul_comm Real.pi, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq
      hσ.le]
    refine ((summable_exp_neg_quarter_shift hσ hβ x).mul_left (C * (σ * Real.sqrt Real.pi))
      ).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), mul_assoc (‖c k‖),
      mul_comm _ (σ * Real.sqrt Real.pi), ← mul_assoc]; gcongr; exact hc k
  have hterm_eq : ∀ k : ℤ, ∫ u : ℝ, F k u = ((σ * Real.sqrt Real.pi : ℝ) : ℂ) *
      exp (-(Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2) * exp (-Real.pi * I * (x : ℂ) * (t : ℂ)) *
      (c k * ((Real.exp (-(x - β * k) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        exp (-Real.pi * I * (β : ℂ) * (k : ℂ) * (t : ℂ))) := fun k ↦ by
    rw [show (fun u : ℝ ↦ F k u) = fun u : ℝ ↦ c k * (gaussianPhi σ (u - β * k) *
        star (gaussianPhi σ (u - x)) * exp (-2 * Real.pi * I * (u : ℂ) * (t : ℂ))) from
      funext fun u ↦ by dsimp only [F]; ring, integral_const_mul, ← gaborTransform_apply,
      gaborTransform_shift_gaussianPhi hσ x t (β * k),
      show exp (-Real.pi * I * ((x + β * k : ℝ) : ℂ) * (t : ℂ)) =
        exp (-Real.pi * I * (x : ℂ) * (t : ℂ)) * exp (-Real.pi * I * (β : ℂ) * (k : ℂ) * (t : ℂ))
        from by rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  rw [gaborTransform_apply]; simp_rw [show ∀ u : ℝ, f u * star (gaussianPhi σ (u - x)) *
    exp (-2 * Real.pi * I * (u : ℂ) * (t : ℂ)) = ∑' k : ℤ, F k u from
    fun u ↦ by simpa only [F, mul_assoc] using ((hf_sum u).mul_right _).tsum_eq.symm]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]; simp_rw [hterm_eq, tsum_mul_left]

private lemma norm_sq_gaborSeries {σ β C : ℝ} {c : ℤ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C) (x t : ℝ) :
    (∑' k : ℤ, c k * ((Real.exp (-(x - β * k) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        exp (-Real.pi * I * (β : ℂ) * (k : ℂ) * (t : ℂ))) *
      star (∑' j : ℤ, c j * ((Real.exp (-(x - β * j) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        exp (-Real.pi * I * (β : ℂ) * (j : ℂ) * (t : ℂ))) =
      spectrogramFactorSeries σ β c x (t : ℂ) := by
  let a : ℤ → ℂ := fun k ↦ c k * ((Real.exp (-(x - β * k) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
    exp (-Real.pi * I * (β : ℂ) * (k : ℂ) * (t : ℂ))
  have ha_sum : Summable fun k : ℤ ↦ ‖a k‖ := ((summable_exp_neg_quarter_shift hσ hβ x).mul_left
    C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    dsimp only [a]; rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, show -Real.pi * I * (β : ℂ) * (k : ℂ) * (t : ℂ) =
        ((-Real.pi * β * (k : ℝ) * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_right (hc k) (Real.exp_pos _).le
  have hstar_sum : Summable fun j : ℤ ↦ ‖star (a j)‖ := by simpa only [norm_star] using ha_sum
  change (∑' k : ℤ, a k) * star (∑' j : ℤ, a j) = _
  rw [show star (∑' j : ℤ, a j) = ∑' j : ℤ, star (a j) from by
      simpa only [Complex.star_def] using Complex.conj_tsum a,
    tsum_mul_tsum_of_summable_norm ha_sum hstar_sum]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2 - p.1, p.2), invFun := fun p ↦ (p.2 - p.1, p.2),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  have hprod_sum : Summable fun p : ℤ × ℤ ↦ a (e p).1 * star (a (e p).2) :=
    e.summable_iff.mpr (summable_mul_of_summable_norm ha_sum hstar_sum)
  rw [← e.tsum_eq, hprod_sum.tsum_prod' (fun l ↦ hprod_sum.comp_injective fun _ _ h ↦
    (Prod.ext_iff.mp h).2), spectrogramFactorSeries_def]
  refine tsum_congr fun l ↦ ?_
  have hterm : ∀ j : ℤ, a (e (l, j)).1 * star (a (e (l, j)).2) = (c (j - l) * star (c j) *
      ((Real.exp (-β ^ 2 * (l : ℝ) ^ 2 / (8 * σ ^ 2)) : ℝ) : ℂ) *
      gaussianPhi σ (x - β / 2 * (2 * j - l))) * exp (Real.pi * I * (β : ℂ) * (l : ℂ) * (t : ℂ)) :=
    fun j ↦ by
      have hstar_exp : star (exp (-Real.pi * I * (β : ℂ) * (j : ℂ) * (t : ℂ))) =
          exp (Real.pi * I * (β : ℂ) * (j : ℂ) * (t : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
      have hexp_gauss : ((Real.exp (-(x - β * ↑(j - l)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
            star ((Real.exp (-(x - β * ↑j) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) =
          ((Real.exp (-β ^ 2 * (l : ℝ) ^ 2 / (8 * σ ^ 2)) : ℝ) : ℂ) *
            gaussianPhi σ (x - β / 2 * (2 * j - l)) := by
        rw [Complex.star_def, Complex.conj_ofReal, gaussianPhi_apply, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]; congr 2; push_cast
        field_simp [hσ.ne']; ring
      dsimp only [e, a, Equiv.coe_fn_mk]; rw [star_mul', star_mul', hstar_exp,
        show ∀ c₁ c₂ e₁ e₂ p₁ p₂ : ℂ, c₁ * e₁ * p₁ * (c₂ * e₂ * p₂) = (c₁ * c₂) * (e₁ * e₂) *
          (p₁ * p₂) from fun _ _ _ _ _ _ ↦ by ring, hexp_gauss,
        show exp (-Real.pi * I * (β : ℂ) * ↑(j - l) * (t : ℂ)) *
          exp (Real.pi * I * (β : ℂ) * (j : ℂ) * (t : ℂ)) =
          exp (Real.pi * I * (β : ℂ) * (l : ℂ) * (t : ℂ)) from by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  simp_rw [hterm, tsum_mul_right, spectrogramFactorCoeff_def]

private lemma differentiable_spectrogramFactorSeries {σ β C : ℝ} {c : ℤ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ k : ℤ, ‖c k‖ ≤ C) (x : ℝ) :
    Differentiable ℂ (spectrogramFactorSeries σ β c x) := fun z₀ ↦ by
  let R : ℝ := ‖z₀‖ + 1
  let F : ℤ → ℂ → ℂ := fun l z ↦
    spectrogramFactorCoeff σ β c l x * exp (Real.pi * I * (β : ℂ) * (l : ℂ) * z)
  let A : ℝ := C ^ 2 * (1 + σ / β * Real.sqrt (2 * Real.pi)) *
    Real.exp (4 * σ ^ 2 * Real.pi ^ 2 * R ^ 2)
  let u : ℤ → ℝ := fun l ↦ A * Real.exp (-(β ^ 2 / (16 * σ ^ 2)) * (l : ℝ) ^ 2)
  have hu_sum : Summable u := ((Real.summable_pow_mul_exp_neg_sub_sq 0 0
    (s := 2 * Real.sqrt 2 * σ / β) (by positivity)).mul_left A).congr fun l ↦ by
      dsimp only [u]; simp only [pow_zero, one_mul, sub_zero]; congr 2
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp [hσ.ne', hβ.ne']; ring
  have hbd : ∀ (l : ℤ) (w : ℂ), w ∈ ball (0 : ℂ) R → ‖F l w‖ ≤ u l := fun l w hw ↦ by
    have hre : (Real.pi * I * (β : ℂ) * (l : ℂ) * w).re = -Real.pi * β * (l : ℝ) * w.im := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]; ring
    have hexp_im : Real.exp (-Real.pi * β * (l : ℝ) * w.im) ≤
        Real.exp (Real.pi * β * |(l : ℝ)| * R) := Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm w).trans
        (mem_ball_zero_iff.mp hw).le) (by positivity)))
    have hquad : -(1 / 8 : ℝ) * (β * (l : ℝ) / σ) ^ 2 + Real.pi * β * |(l : ℝ)| * R ≤
        -(β ^ 2 / (16 * σ ^ 2)) * (l : ℝ) ^ 2 + 4 * σ ^ 2 * Real.pi ^ 2 * R ^ 2 := by
      rw [← sub_nonneg, show -(β ^ 2 / (16 * σ ^ 2)) * (l : ℝ) ^ 2 + 4 * σ ^ 2 * Real.pi ^ 2 *
          R ^ 2 - (-(1 / 8 : ℝ) * (β * (l : ℝ) / σ) ^ 2 + Real.pi * β * |(l : ℝ)| * R) =
          (β * |(l : ℝ)| - 8 * σ ^ 2 * Real.pi * R) ^ 2 / (16 * σ ^ 2) from by
          rw [sub_sq, mul_pow, sq_abs]; field_simp [hσ.ne']; ring]; positivity
    dsimp only [F]; rw [norm_mul, Complex.norm_exp, hre]
    refine (mul_le_mul (norm_spectrogramFactorCoeff_le hσ hβ hc l x) hexp_im
      (Real.exp_pos _).le (by positivity)).trans ?_
    dsimp only [u, A]; rw [mul_assoc (C ^ 2 * _), mul_assoc (C ^ 2 * _),
      ← Real.exp_add, ← Real.exp_add, add_comm (4 * σ ^ 2 * Real.pi ^ 2 * R ^ 2)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
  rw [show spectrogramFactorSeries σ β c x = fun w ↦ ∑' l : ℤ, F l w from
    funext fun w ↦ spectrogramFactorSeries_def σ β c x w]
  exact (Complex.differentiableOn_tsum_of_summable_norm hu_sum
    (fun l ↦ by dsimp only [F]; fun_prop) isOpen_ball hbd).differentiableAt
    (isOpen_ball.mem_nhds (by simp [R]))

/-- For $f \in V_\beta^\infty(\varphi^\sigma)$ with coefficient sequence
$c \in \ell^\infty(\mathbb{Z})$, the Gabor spectrogram factors as $|\mathcal{G}_\sigma f(x, t)|^2
= \pi \sigma^2 \varphi^{\sigma'}(t) S_x(t)$ with $\sigma' = (2\pi\sigma)^{-1}$, and extends to an
entire function on $\mathbb{C}$. -/
theorem thm_spectrogram_factorization {σ β : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f) (x : ℝ) :
    (∀ t : ℝ, ‖gaborTransform σ f x t‖ ^ 2 =
      Real.pi * σ ^ 2 * (gaussianPhi (1 / (2 * Real.pi * σ)) t).re *
        (spectrogramFactorSeries σ β c x (t : ℂ)).re) ∧
    (∀ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) =
      (Real.pi * σ ^ 2 : ℂ) * Complex.exp (-(2 * Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2) *
        spectrogramFactorSeries σ β c x (t : ℂ)) ∧
    Differentiable ℂ (fun z : ℂ ↦ (Real.pi * σ ^ 2 : ℂ) *
      Complex.exp (-(2 * Real.pi ^ 2 * σ ^ 2 : ℂ) * z ^ 2) *
        spectrogramFactorSeries σ β c x z) := by
  obtain ⟨C, hC_bdd⟩ := hf.1.bddAbove
  have hc : ∀ k : ℤ, ‖c k‖ ≤ C := fun k ↦ hC_bdd ⟨k, rfl⟩
  have hcomplex : ∀ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) =
      (Real.pi * σ ^ 2 : ℂ) * exp (-(2 * Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2) *
        spectrogramFactorSeries σ β c x (t : ℂ) := fun t ↦ by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      ← Complex.star_def, gaborTransform_expansion hσ hβ hc hf.2 x t]
    have hconst : ((σ * Real.sqrt Real.pi : ℝ) : ℂ) *
        star (((σ * Real.sqrt Real.pi : ℝ) : ℂ)) = (Real.pi * σ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]; congr 1
      rw [mul_mul_mul_comm, Real.mul_self_sqrt Real.pi_pos.le, ← sq, mul_comm]
    have hstar_exp (w : ℂ) : exp w * star (exp w) = exp (w + star w) := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hexp_t : exp (-(Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2) *
        star (exp (-(Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2)) =
        exp (-(2 * Real.pi ^ 2 * σ ^ 2 : ℂ) * (t : ℂ) ^ 2) :=
      (hstar_exp _).trans (by simp [Complex.conj_ofReal]; congr 1; ring)
    have hexp_x : exp (-Real.pi * I * (x : ℂ) * (t : ℂ)) *
        star (exp (-Real.pi * I * (x : ℂ) * (t : ℂ))) = 1 :=
      (hstar_exp _).trans (by simp [Complex.conj_ofReal, Complex.conj_I])
    simp only [star_mul']
    rw [show ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℂ, a₁ * b₁ * c₁ * d₁ * (a₂ * b₂ * c₂ * d₂) =
        (a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂) * (d₁ * d₂) from fun _ _ _ _ _ _ _ _ ↦ by ring,
      hconst, hexp_t, hexp_x, mul_one, norm_sq_gaborSeries hσ hβ hc x t]
    simp only [← Complex.ofReal_pow]
  refine ⟨fun t ↦ ?_, hcomplex,
    Differentiable.mul (by fun_prop) (differentiable_spectrogramFactorSeries hσ hβ hc x)⟩
  have hre := congrArg Complex.re (hcomplex t)
  rw [Complex.ofReal_re, show (Real.pi * σ ^ 2 : ℂ) * exp (-(2 * Real.pi ^ 2 * σ ^ 2 : ℂ) *
      (t : ℂ) ^ 2) = ((Real.pi * σ ^ 2 * (gaussianPhi (1 / (2 * Real.pi * σ)) t).re : ℝ) : ℂ)
      from by rw [gaussianPhi_re]; push_cast; congr 2
              field_simp [hσ.ne', Real.pi_ne_zero], Complex.re_ofReal_mul] at hre
  exact hre

/-! ### 3. Trefethen–Weideman Exponential Trapezoidal Rule -/

private lemma integrableOn_strip_norm {a r : ℝ} {W : ℂ → ℂ} (hra : r < a)
    (hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a}) (c₀ R₀ : ℝ) :
    IntegrableOn (fun v : ℝ ↦ ∫ u in Ioc (c₀ - R₀) (c₀ + R₀), ‖W (u + v * I)‖) (Ioo (-r) r) := by
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ ‖W (p.1 + p.2 * I)‖)
      (Ioc (c₀ - R₀) (c₀ + R₀) ×ˢ Ioo (-r) r) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine ((hW_diff.continuousOn.comp (by fun_prop) fun p hp ↦ by
      simpa [Complex.add_im, Complex.mul_im] using (abs_le.mpr hp.2).trans_lt hra
      ).norm.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint; exact hint.integral_prod_right

private lemma area_mean_value_norm_le {a r : ℝ} {W : ℂ → ℂ}
    (hr : 0 < r) (hra : r ≤ a / 2)
    (hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a}) (t : ℝ) :
    ‖W t‖ ≤ (Real.pi * r ^ 2)⁻¹ *
      ∫ v in Ioo (-r) r, ∫ u in Ioc (t - r) (t + r), ‖W (u + v * I)‖ := by
  have hcircle : ∀ ρ : ℝ, 0 < ρ → ρ < r → 2 * Real.pi * ‖W t‖ ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖W (circleMap (t : ℂ) ρ θ)‖ := fun ρ hρ0 hρr ↦ by
    have hsub : closedBall (t : ℂ) ρ ⊆ {z : ℂ | |z.im| < a} := fun z hz ↦
      ((by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - (t : ℂ)) :
        |z.im| ≤ ‖z - (t : ℂ)‖).trans (mem_closedBall_iff_norm.mp hz)).trans_lt
        (hρr.trans_le (hra.trans (by linarith)))
    have hdiff_cl : DiffContOnCl ℂ W (ball (t : ℂ) |ρ|) := by
      rw [abs_of_pos hρ0]; exact ⟨hW_diff.mono (ball_subset_closedBall.trans hsub),
        by rw [closure_ball (t : ℂ) hρ0.ne']; exact hW_diff.continuousOn.mono hsub⟩
    have hper : (fun θ : ℝ ↦ W (circleMap (t : ℂ) ρ θ)).Periodic (2 * Real.pi) := fun θ ↦ by
      dsimp only; congr 1
      simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have hshift : ∫ θ in (-Real.pi)..Real.pi, W (circleMap (t : ℂ) ρ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), W (circleMap (t : ℂ) ρ θ) := by
      simpa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using
        hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [← hdiff_cl.circleAverage, Real.circleAverage_def, ← hshift, norm_smul,
      Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
  let F : ℂ → ℝ := (ball (0 : ℂ) r).indicator (fun w ↦ ‖W ((t : ℂ) + w)‖)
  let Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
  have heq_Q : ∫ p in polarCoord.target, p.1 • F (Complex.polarCoord.symm p) =
      ∫ p in Q, p.1 * ‖W ((t : ℂ) + Complex.polarCoord.symm p)‖ := by
    rw [hvol, show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
      ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext p; by_cases hpQ : p ∈ Q
    · have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hpQ.1.1]; exact hpQ.1.2
      rw [indicator_of_mem (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl hpQ),
        indicator_of_mem hpQ]; dsimp only [F]; rw [indicator_of_mem hmem, smul_eq_mul]
    · rw [indicator_of_notMem hpQ]; by_cases hpT : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · have hnot : Complex.polarCoord.symm p ∉ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hpT.1]
          exact fun hlt ↦ hpQ ⟨⟨hpT.1, hlt⟩, hpT.2⟩
        rw [indicator_of_mem hpT]; dsimp only [F]; rw [indicator_of_notMem hnot, smul_zero]
      · rw [indicator_of_notMem hpT]
  have hint_Q : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * ‖W ((t : ℂ) + Complex.polarCoord.symm p)‖)
      Q := by
    have hpc : Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
      simp_rw [Complex.polarCoord_symm_apply]; fun_prop
    refine ((continuousOn_fst.mul (hW_diff.continuousOn.comp (continuousOn_const.add
      hpc.continuousOn) fun p hp ↦ ?_).norm).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have him : |((t : ℂ) + Complex.polarCoord.symm p).im| ≤ ‖Complex.polarCoord.symm p‖ := by
      simpa [Complex.add_im] using Complex.abs_im_le_norm (Complex.polarCoord.symm p)
    rw [Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1] at him
    exact him.trans_lt (hp.1.2.trans_lt (hra.trans_lt (by linarith)))
  have hmap_eq : ∀ ρ θ : ℝ,
      (t : ℂ) + Complex.polarCoord.symm (ρ, θ) = circleMap (t : ℂ) ρ θ :=
    fun ρ θ ↦ by rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; simp
  have harea_ball : Real.pi * r ^ 2 * ‖W t‖ ≤ ∫ w in ball (0 : ℂ) r, ‖W ((t : ℂ) + w)‖ := by
    have hlhs : Real.pi * r ^ 2 * ‖W t‖ = ∫ ρ in Ioo (0 : ℝ) r, ρ * (2 * Real.pi * ‖W t‖) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
        intervalIntegral.integral_mul_const, integral_id]; ring
    have hint_Q_prod : Integrable
        (fun p : ℝ × ℝ ↦ p.1 * ‖W ((t : ℂ) + Complex.polarCoord.symm p)‖)
        ((volume.restrict (Ioo 0 r)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← hvol]; exact hint_Q
    rw [← integral_indicator measurableSet_ball]; change _ ≤ ∫ w : ℂ, F w
    rw [← Complex.integral_comp_polarCoord_symm F, heq_Q, hvol,
      setIntegral_prod _ (by simpa [hvol] using hint_Q), hlhs]
    refine setIntegral_mono_on
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) hint_Q_prod.integral_prod_left measurableSet_Ioo fun ρ hρ ↦ ?_
    simp_rw [hmap_eq]; rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact mul_le_mul_of_nonneg_left (hcircle ρ hρ.1 hρ.2) hρ.1.le
  let S : Set ℂ := Icc (-r) r ×ℂ Icc (-r) r
  have hadd_eq : ∀ u v : ℝ, (t : ℂ) + Complex.measurableEquivRealProd.symm (u, v) =
      ((t + u : ℝ) : ℂ) + (v : ℂ) * I := fun u v ↦ by apply Complex.ext <;> simp
  have hS_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ ‖W ((t : ℂ) + Complex.measurableEquivRealProd.symm p)‖)
      (Icc (-r) r ×ˢ Icc (-r) r) (volume.prod volume) := by
    rw [← hvol]; simp_rw [show ∀ p : ℝ × ℝ, (t : ℂ) + Complex.measurableEquivRealProd.symm p =
      ((t + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I from fun p ↦ hadd_eq p.1 p.2]
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      ((hW_diff.continuousOn.comp (by fun_prop) fun p hp ↦ by
        simpa [Complex.add_im, Complex.mul_im] using (abs_le.mpr hp.2).trans_lt
          (hra.trans_lt (by linarith))).norm)
  have hball_le_S : ∫ w in ball (0 : ℂ) r, ‖W ((t : ℂ) + w)‖ ≤ ∫ w in S, ‖W ((t : ℂ) + w)‖ := by
    refine setIntegral_mono_set ?_ (.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun w hw ↦ by
        change w ∈ ball (0 : ℂ) r at hw; rw [mem_ball_zero_iff] at hw
        exact ⟨abs_le.mp ((Complex.abs_re_le_norm w).trans hw.le),
          abs_le.mp ((Complex.abs_im_le_norm w).trans hw.le)⟩)
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.symm.measurableEmbedding]; exact hS_prod
  have hS_eq : ∫ w in S, ‖W ((t : ℂ) + w)‖ =
      ∫ v in Ioo (-r) r, ∫ u in Ioc (t - r) (t + r), ‖W (u + v * I)‖ := by
    have h1 := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun w : ℂ ↦ ‖W ((t : ℂ) + w)‖) S
    change _ = ∫ w in S, ‖W ((t : ℂ) + w)‖ at h1
    rw [IntegrableOn, ← Measure.prod_restrict] at hS_prod
    rw [← h1, show Complex.measurableEquivRealProd.symm ⁻¹' S = Icc (-r) r ×ˢ Icc (-r) r from rfl,
      hvol, ← Measure.prod_restrict, integral_prod_symm _ hS_prod, integral_Icc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    simp_rw [hadd_eq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ ‖W ((u : ℂ) + (v : ℂ) * I)‖) t,
      intervalIntegral.integral_of_le (by linarith), sub_eq_add_neg, add_comm t (-r), add_comm t r]
  refine (show ‖W t‖ = (Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2 * ‖W t‖) by
    field_simp [Real.pi_ne_zero, hr.ne']).trans_le ?_
  exact mul_le_mul_of_nonneg_left ((harea_ball.trans hball_le_S).trans_eq hS_eq) (by positivity)

private lemma summable_strip_lattice_shift {a h M r : ℝ} (R₁ : ℝ) {W : ℂ → ℂ}
    (hh : 0 < h) (hr : 0 < r) (hra : r < a)
    (hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a})
    (hW_int : ∀ y ∈ Set.Ioo (-a) a,
      Integrable (fun x : ℝ ↦ W (x + y * I)) ∧ (∫ x : ℝ, ‖W (x + y * I)‖) ≤ M) :
    Summable fun k : ℤ ↦
      ∫ v in Ioo (-r) r, ∫ u in Ioc (h * k - R₁) (h * k + R₁), ‖W (u + v * I)‖ := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * R₁ / h)
  let m : ℕ := m₀ + 1; have hm0 : (0 : ℤ) < m := by positivity
  have hm_gt : 2 * R₁ < (m : ℝ) * h :=
    (div_lt_iff₀ hh).mp (hm₀.trans (by exact_mod_cast Nat.lt_succ_self m₀))
  let F : ℤ → ℝ :=
    fun k ↦ ∫ v in Ioo (-r) r, ∫ u in Ioc (h * k - R₁) (h * k + R₁), ‖W (u + v * I)‖
  let rfn : ℤ → ℕ := fun k ↦ (k % (m : ℤ)).toNat
  refine summable_of_sum_le (c := (m : ℝ) * (2 * r * M))
    (fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun u ↦ ?_
  have hrfn_mem : ∀ k : ℤ, rfn k ∈ Finset.range m := fun k ↦ Finset.mem_range.mpr (by
    have := Int.emod_nonneg k hm0.ne'; have := Int.emod_lt_of_pos k hm0
    dsimp only [rfn, m] at *; omega)
  rw [(Finset.sum_fiberwise_of_maps_to (fun k _ ↦ hrfn_mem k) F).symm]
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * r * M) fun j _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  let uj := u.filter fun k ↦ rfn k = j
  let s : ℤ → Set ℝ := fun k ↦ Ioc (h * k - R₁) (h * k + R₁)
  have hs_disj : Set.Pairwise (uj : Set ℤ) fun k₁ k₂ ↦ Disjoint (s k₁) (s k₂) := by
    intro k₁ hk₁ k₂ hk₂ hne; wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hk₂ hk₁ hne.symm (hne.lt_or_gt.resolve_left hlt)).symm
    have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
    have hmod_1 := Int.emod_nonneg k₁ hm0.ne'; have hmod_2 := Int.emod_nonneg k₂ hm0.ne'
    have hmod : k₁ % (m : ℤ) = k₂ % (m : ℤ) := by dsimp only [rfn] at h1 h2; omega
    have hd1 := Int.mul_ediv_add_emod k₁ m; have hd2 := Int.mul_ediv_add_emod k₂ m
    have hq_lt : k₁ / (m : ℤ) < k₂ / (m : ℤ) := by
      by_contra hle; have := Int.mul_le_mul_of_nonneg_left (not_lt.mp hle) hm0.le; linarith
    have hmul1 :=
      Int.mul_le_mul_of_nonneg_left (show k₁ / (m : ℤ) + 1 ≤ k₂ / (m : ℤ) by omega) hm0.le
    rw [mul_add_one] at hmul1
    have hstep : (k₁ : ℝ) + m ≤ k₂ := by exact_mod_cast (by linarith : k₁ + (m : ℤ) ≤ k₂)
    exact Set.Ioc_disjoint_Ioc_of_le (by linarith [mul_le_mul_of_nonneg_left hstep hh.le])
  have hsum_v : ∀ v ∈ Ioo (-r) r, ∑ k ∈ uj, ∫ x in s k, ‖W (x + v * I)‖ ≤ M := fun v hv ↦ by
    have hv_a : v ∈ Set.Ioo (-a) a := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hv_int := (hW_int v hv_a).1.norm
    rw [(integral_biUnion_finset uj (fun _ _ ↦ measurableSet_Ioc) hs_disj
      fun _ _ ↦ hv_int.integrableOn).symm]
    exact (setIntegral_le_integral hv_int
      (.of_forall fun _ ↦ norm_nonneg _)).trans (hW_int v hv_a).2
  have hq_int : ∀ k : ℤ, IntegrableOn (fun v : ℝ ↦ ∫ x in s k, ‖W (x + v * I)‖) (Ioo (-r) r) :=
    fun k ↦ integrableOn_strip_norm hra hW_diff (h * k) R₁
  calc ∑ k ∈ uj, F k
      = ∫ v in Ioo (-r) r, ∑ k ∈ uj, ∫ x in s k, ‖W (x + v * I)‖ :=
        (integral_finsetSum uj fun k _ ↦ hq_int k).symm
    _ ≤ ∫ _ in Ioo (-r) r, M := setIntegral_mono_on (integrable_finsetSum uj fun k _ ↦ hq_int k)
        (integrableOn_const (by simp)) measurableSet_Ioo hsum_v
    _ = 2 * r * M := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring

private lemma summable_fourier_prep {a h M : ℝ} {W : ℂ → ℂ}
    (ha : 0 < a) (hh : 0 < h) (hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a})
    (hW_int : ∀ y ∈ Set.Ioo (-a) a,
      Integrable (fun x : ℝ ↦ W (x + y * I)) ∧ (∫ x : ℝ, ‖W (x + y * I)‖) ≤ M) :
    Summable (fun k : ℤ ↦ W (h * k)) ∧
    ∀ K : Compacts ℝ, Summable fun n : ℤ ↦
      ‖((⟨fun x : ℝ ↦ W (h * x), hW_diff.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
        simp [ha]⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight n)).restrict K‖ := by
  let r : ℝ := min (h / 2) (a / 2)
  have hr : 0 < r := lt_min (half_pos hh) (half_pos ha)
  have hra : r ≤ a / 2 := min_le_right _ _; have hra_lt : r < a := hra.trans_lt (by linarith)
  refine ⟨((summable_strip_lattice_shift r hh hr hra_lt hW_diff hW_int).mul_left
    (Real.pi * r ^ 2)⁻¹).of_norm_bounded fun k ↦ by
      simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using
        area_mean_value_norm_le hr hra hW_diff (h * k), fun K ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R₁ : ℝ := h * max R₀ 0 + r
  refine ((summable_strip_lattice_shift R₁ hh hr hra_lt hW_diff hW_int).mul_left
    (Real.pi * r ^ 2)⁻¹).of_norm_bounded fun n ↦ ?_
  rw [norm_norm, ContinuousMap.norm_le _ (by positivity)]; rintro ⟨x, hx⟩
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight,
    ContinuousMap.coe_mk, Complex.ofReal_add, Complex.ofReal_intCast]
  have hx_bd : |x| ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left _ _)
  have hxn := abs_le.mp (show |h * x| ≤ h * max R₀ 0 by
    rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_left hx_bd hh.le)
  have hsub : Ioc (h * (x + n) - r) (h * (x + n) + r) ⊆ Ioc (h * n - R₁) (h * n + R₁) :=
    fun u hu ↦ ⟨by dsimp only [R₁]; linarith [hu.1, hxn.1],
      by dsimp only [R₁]; linarith [hu.2, hxn.2]⟩
  refine (by simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast] using
    area_mean_value_norm_le hr hra hW_diff (h * (x + n)) :
    ‖W ((h : ℂ) * ((x : ℂ) + (n : ℂ)))‖ ≤ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact setIntegral_mono_on (integrableOn_strip_norm hra_lt hW_diff (h * (x + n)) r)
    (integrableOn_strip_norm hra_lt hW_diff (h * n) R₁) measurableSet_Ioo fun v hv ↦
    setIntegral_mono_set (hW_int v ⟨by linarith [hv.1], by linarith [hv.2]⟩).1.norm.integrableOn
      (.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset

private lemma exp_fourier_re {h : ℝ} (hh : h ≠ 0) (n : ℤ) (u y : ℝ) :
    (-2 * Real.pi * I * (n : ℂ) * ((u : ℂ) + (y : ℂ) * I) / (h : ℂ)).re =
      2 * Real.pi * (n : ℝ) * y / h := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [show -2 * Real.pi * I * (n : ℂ) * ((u : ℂ) + (y : ℂ) * I) / (h : ℂ) =
      ((2 * Real.pi * (n : ℝ) * y / h : ℝ) : ℂ) + ((-2 * Real.pi * (n : ℝ) * u / h : ℝ) : ℂ) * I
      from by push_cast; field_simp [hh']; ring_nf; rw [Complex.I_sq]; ring]; simp

private lemma mul_integral_comp_mul_left {h : ℝ} (hh : 0 < h) (g : ℝ → ℂ) :
    (h : ℂ) * ∫ x : ℝ, g (h * x) = ∫ x : ℝ, g x := by
  have hcov := Measure.integral_comp_mul_left g h
  rw [abs_of_pos (inv_pos.mpr hh), Complex.real_smul, Complex.ofReal_inv] at hcov
  have hmul := congrArg (fun z : ℂ ↦ (h : ℂ) * z) hcov
  rwa [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'), one_mul] at hmul

private lemma integral_strip_shift_eq {a h M b y₁ y₂ : ℝ} {W : ℂ → ℂ} {n : ℤ}
    (hh : 0 < h) (hba : b < a) (hy₁₂ : y₁ ≤ y₂)
    (hy₁ : y₁ ∈ Icc (-b) b) (hy₂ : y₂ ∈ Icc (-b) b) (hny : ∀ y ∈ Icc y₁ y₂, (n : ℝ) * y ≤ 0)
    (hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a})
    (hW_decay : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, |z.im| < a → R ≤ |z.re| → ‖W z‖ < ε)
    (hW_int : ∀ y ∈ Set.Ioo (-a) a,
      Integrable (fun x : ℝ ↦ W (x + y * I)) ∧ (∫ x : ℝ, ‖W (x + y * I)‖) ≤ M) :
    ∫ u : ℝ, exp (-2 * Real.pi * I * (n : ℂ) * ((u : ℂ) + (y₁ : ℂ) * I) / (h : ℂ)) *
        W ((u : ℂ) + (y₁ : ℂ) * I) =
      ∫ u : ℝ, exp (-2 * Real.pi * I * (n : ℂ) * ((u : ℂ) + (y₂ : ℂ) * I) / (h : ℂ)) *
        W ((u : ℂ) + (y₂ : ℂ) * I) := by
  let G : ℂ → ℂ := fun z ↦ exp (-2 * Real.pi * I * (n : ℂ) * z / (h : ℂ)) * W z
  have hy_band : ∀ y ∈ Icc y₁ y₂, |y| < a := fun y hy ↦
    (abs_le.mpr ⟨hy₁.1.trans hy.1, hy.2.trans hy₂.2⟩).trans_lt hba
  have hG_int : ∀ y ∈ Icc y₁ y₂, Integrable (fun u : ℝ ↦ G (u + y * I)) volume := fun y hy ↦
    (hW_int y (abs_lt.mp (hy_band y hy))).1.bdd_mul (c := Real.exp (2 * Real.pi * (n : ℝ) * y / h))
      (by fun_prop) (.of_forall fun u ↦ by rw [Complex.norm_exp, exp_fourier_re hh.ne'])
  have hrect : ∀ R : ℝ, (∫ x in -R..R, G (x + y₁ * I)) - (∫ x in -R..R, G (x + y₂ * I)) +
      I * (∫ y in y₁..y₂, G (R + y * I)) - I * (∫ y in y₁..y₂, G (-R + y * I)) = 0 := fun R ↦ by
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((-R : ℂ) + y₁ * I) ((R : ℂ) + y₂ * I) ((DifferentiableOn.mul (by fun_prop) hW_diff).mono
        fun z hz ↦ hy_band z.im (by
          have hz2 := hz.2; rw [uIcc_of_le (by simpa using hy₁₂)] at hz2
          simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using hz2))
    simpa [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, smul_eq_mul] using h0
  have hvert : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ I * ∫ y in y₁..y₂, G (sgn * R + y * I)) atTop (𝓝 0) := fun sgn hsgn ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε; obtain ⟨R₀, hR₀⟩ := hW_decay (ε / (y₂ - y₁ + 1)) (by positivity)
    refine ⟨max R₀ 0, fun R hR ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_I, one_mul]
    have hbd : ∀ y ∈ [[y₁, y₂]], ‖G (sgn * R + y * I)‖ ≤ ε / (y₂ - y₁ + 1) := fun y hy ↦ by
      rw [uIcc_of_le hy₁₂] at hy
      have him : |(sgn * R + y * I : ℂ).im| < a := by
        simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_im] using hy_band y hy
      have hre : R₀ ≤ |(sgn * R + y * I : ℂ).re| := by
        rw [show (sgn * R + y * I : ℂ).re = sgn * R by simp, abs_mul, hsgn, one_mul,
          abs_of_nonneg ((le_max_right R₀ 0).trans hR)]; exact (le_max_left R₀ 0).trans hR
      have hexp_le : Real.exp (2 * Real.pi * (n : ℝ) * y / h) ≤ 1 := Real.exp_le_one_iff.mpr <| by
        rw [mul_assoc (2 * Real.pi)]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hny y hy)) hh.le
      dsimp only [G]; rw [norm_mul, Complex.norm_exp, show (sgn * R + y * I : ℂ) =
        ((sgn * R : ℝ) : ℂ) + (y : ℂ) * I by push_cast; ring, exp_fourier_re hh.ne']
      simpa only [Complex.ofReal_mul] using
        (mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans (hR₀ _ him hre).le
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
      hbd y (uIoc_subset_uIcc hy)
    rw [abs_of_nonneg (sub_nonneg.mpr hy₁₂)] at hint_bd
    refine hint_bd.trans_lt ?_; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  have ht1 :=
    intervalIntegral_tendsto_integral (hG_int y₁ ⟨le_rfl, hy₁₂⟩) tendsto_neg_atTop_atBot tendsto_id
  have ht2 :=
    intervalIntegral_tendsto_integral (hG_int y₂ ⟨hy₁₂, le_rfl⟩) tendsto_neg_atTop_atBot tendsto_id
  have hlim := tendsto_nhds_unique (((ht1.sub ht2).add (by simpa using hvert 1 (by simp))).sub
    (by simpa using hvert (-1) (by simp))) (tendsto_const_nhds.congr fun R ↦ (hrect R).symm)
  linear_combination hlim

private lemma contour_shift_fourier_bound {a h M b : ℝ} {W : ℂ → ℂ}
    (hh : 0 < h) (hb0 : 0 < b) (hba : b < a)
    (hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a})
    (hW_decay : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, |z.im| < a → R ≤ |z.re| → ‖W z‖ < ε)
    (hW_int : ∀ y ∈ Set.Ioo (-a) a,
      Integrable (fun x : ℝ ↦ W (x + y * I)) ∧ (∫ x : ℝ, ‖W (x + y * I)‖) ≤ M)
    {n : ℤ} (hn : n ≠ 0) :
    ‖(h : ℂ) * 𝓕 (fun x : ℝ ↦ W (h * x)) n‖ ≤ M * Real.exp (-2 * Real.pi * |(n : ℝ)| * b / h) := by
  let G : ℂ → ℂ := fun z ↦ exp (-2 * Real.pi * I * (n : ℂ) * z / (h : ℂ)) * W z
  have hfour_eq : (h : ℂ) * 𝓕 (fun x : ℝ ↦ W (h * x)) n = ∫ u : ℝ, G u := by
    rw [Real.fourier_eq', ← mul_integral_comp_mul_left hh (fun u : ℝ ↦ G u)]; congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [G]; simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
    congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  let y_shift : ℝ := if 0 < n then -b else b
  have hshift_eq : ∫ u : ℝ, G u = ∫ u : ℝ, G (u + y_shift * I) := by
    by_cases hpos : 0 < n
    · simpa [G, y_shift, hpos] using (integral_strip_shift_eq hh hba (by linarith : -b ≤ 0)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, hb0.le⟩ (fun y hy ↦ mul_nonpos_of_nonneg_of_nonpos
          (by exact_mod_cast hpos.le) hy.2) hW_diff hW_decay hW_int).symm
    · have hn_neg : (n : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (not_lt.mp hpos) hn
      simpa [G, y_shift, hpos] using integral_strip_shift_eq hh hba hb0.le ⟨by linarith, hb0.le⟩
        ⟨by linarith, le_rfl⟩ (fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg hn_neg.le hy.1)
        hW_diff hW_decay hW_int
  have hy_mem : y_shift ∈ Set.Ioo (-a) a := by
    dsimp only [y_shift]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hnorm_G_shift : ∀ u : ℝ, ‖G (u + y_shift * I)‖ =
      Real.exp (-2 * Real.pi * |(n : ℝ)| * b / h) * ‖W (u + y_shift * I)‖ := fun u ↦ by
    dsimp only [G]; rw [norm_mul, Complex.norm_exp, exp_fourier_re hh.ne']; congr 2
    dsimp only [y_shift]; split_ifs with hpos
    · rw [abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < n)]; ring
    · rw [abs_of_neg (by exact_mod_cast lt_of_le_of_ne (not_lt.mp hpos) hn : (n : ℝ) < 0)]; ring
  rw [hfour_eq, hshift_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [hnorm_G_shift, integral_const_mul]; rw [mul_comm]; gcongr
  exact (hW_int y_shift hy_mem).2

private lemma trefethen_bound_at_b {a h M b : ℝ} {W : ℂ → ℂ}
    (ha : 0 < a) (hh : 0 < h) (hb0 : 0 < b) (hba : b < a)
    (hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a})
    (hW_decay : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, |z.im| < a → R ≤ |z.re| → ‖W z‖ < ε)
    (hW_int : ∀ y ∈ Set.Ioo (-a) a,
      Integrable (fun x : ℝ ↦ W (x + y * I)) ∧ (∫ x : ℝ, ‖W (x + y * I)‖) ≤ M) :
    ‖trapezoidalRuleInf (fun x : ℝ ↦ W x) h - ∫ x : ℝ, W x‖ ≤
      2 * M / (Real.exp (2 * Real.pi * b / h) - 1) := by
  let f : C(ℝ, ℂ) := ⟨fun x : ℝ ↦ W (h * x),
    hW_diff.continuousOn.comp_continuous (by fun_prop) fun x ↦ by simp [ha]⟩
  let q : ℝ := Real.exp (-2 * Real.pi * b / h)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh)
  have hq_sum : Summable fun k : ℕ ↦ q ^ (k + 1) :=
    (summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective
  have hbound : ∀ n : ℤ, n ≠ 0 → ‖(h : ℂ) * 𝓕 (f : ℝ → ℂ) n‖ ≤ M * q ^ n.natAbs := fun n hn ↦ by
    have hbnd := contour_shift_fourier_bound hh hb0 hba hW_diff hW_decay hW_int hn
    refine (by simpa only [f, ContinuousMap.coe_mk] using hbnd :
      ‖(h : ℂ) * 𝓕 (f : ℝ → ℂ) n‖ ≤ M * Real.exp (-2 * Real.pi * |(n : ℝ)| * b / h)).trans_eq ?_
    congr 1; rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]; congr 1; ring
  have hsgn : ∀ s : ℕ → ℤ, (∀ k : ℕ, (s (k + 1)).natAbs = k + 1 ∧ s (k + 1) ≠ 0) →
      Summable (fun k : ℕ ↦ 𝓕 (f : ℝ → ℂ) (s k)) ∧
      ‖∑' n : ℕ+, (h : ℂ) * 𝓕 (f : ℝ → ℂ) (s n)‖ ≤ M * ∑' k : ℕ, q ^ (k + 1) := fun s hs ↦ by
    have hbd_k : ∀ k : ℕ, ‖(h : ℂ) * 𝓕 (f : ℝ → ℂ) (s (k + 1))‖ ≤ M * q ^ (k + 1) := fun k ↦ by
      have h1 := hbound (s (k + 1)) (hs k).2; rwa [(hs k).1] at h1
    have hs1 : Summable fun k : ℕ ↦ ‖(h : ℂ) * 𝓕 (f : ℝ → ℂ) (s (k + 1))‖ :=
      (hq_sum.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_k
    refine ⟨(summable_nat_add_iff 1).mp ((hs1.of_norm.mul_left (h : ℂ)⁻¹).congr fun k ↦ ?_), ?_⟩
    · simp [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hh.ne')]
    · rw [← (Equiv.pnatEquivNat.symm).tsum_eq]
      exact (norm_tsum_le_tsum_norm hs1).trans
        ((hs1.tsum_le_tsum hbd_k (hq_sum.mul_left M)).trans_eq tsum_mul_left)
  have hpos := hsgn (fun n : ℕ ↦ (n : ℤ)) fun k ↦ ⟨Int.natAbs_natCast (k + 1), by omega⟩
  have hneg := hsgn (fun n : ℕ ↦ -(n : ℤ))
    fun k ↦ ⟨by rw [Int.natAbs_neg, Int.natAbs_natCast], by omega⟩
  have hf_sum : Summable fun n : ℤ ↦ 𝓕 (f : ℝ → ℂ) n :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hpos.1, hneg.1⟩
  have hpoisson :=
    Real.tsum_eq_tsum_fourier (summable_fourier_prep ha hh hW_diff hW_int).2 hf_sum 0
  simp only [QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one, zero_add] at hpoisson
  have h0_eq : (h : ℂ) * 𝓕 (f : ℝ → ℂ) 0 = ∫ x : ℝ, W x := by
    rw [Real.fourier_eq']; simp only [f, ContinuousMap.coe_mk, inner_zero_right, mul_zero,
      zero_mul, Complex.ofReal_zero, Complex.exp_zero, smul_eq_mul, one_mul]
    simp_rw [← Complex.ofReal_mul]; exact mul_integral_comp_mul_left hh (fun x : ℝ ↦ W x)
  have hdiff_eq : trapezoidalRuleInf (fun x : ℝ ↦ W x) h - ∫ x : ℝ, W x =
      (∑' n : ℕ+, (h : ℂ) * 𝓕 (f : ℝ → ℂ) n) + (∑' n : ℕ+, (h : ℂ) * 𝓕 (f : ℝ → ℂ) (-n)) := by
    rw [trapezoidalRuleInf_def]; simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    change (h : ℂ) * ∑' n : ℤ, f n - ∫ x : ℝ, W x = _
    rw [hpoisson, tsum_int_eq_zero_add_tsum_pnat hf_sum, mul_add, mul_add]
    simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg]
    rw [h0_eq, tsum_mul_left, tsum_mul_left]; ring
  have hgeom : ∑' k : ℕ, q ^ (k + 1) = 1 / (Real.exp (2 * Real.pi * b / h) - 1) := by
    have hq_inv : q = (Real.exp (2 * Real.pi * b / h))⁻¹ := by
      dsimp only [q]; rw [← Real.exp_neg]; congr 1; ring
    simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, hq_inv]
    field_simp [(Real.exp_pos _).ne', show 1 - (Real.exp (2 * Real.pi * b / h))⁻¹ ≠ 0
      from by rw [← hq_inv]; exact sub_ne_zero.mpr hq1.ne']
  rw [hdiff_eq]
  exact (norm_add_le _ _).trans ((add_le_add (by simpa only [Int.cast_natCast] using hpos.2)
    (by simpa only [Int.cast_neg, Int.cast_natCast] using hneg.2)).trans_eq <| by
      rw [← two_mul, hgeom]; ring)

/-- Exponential trapezoidal quadrature bound: if $W$ is analytic on the horizontal strip
$|\mathrm{Im}(z)| < a$, tends to $0$ uniformly as $|\mathrm{Re}(z)| \to \infty$ inside the strip,
and has uniformly bounded horizontal $L^1$ norms $\le M$, then for every $h > 0$ the infinite
trapezoidal rule $I_h^\infty(W)$ converges and satisfies
$|I_h^\infty(W) - \int_\mathbb{R} W| \le \frac{2M}{e^{2\pi a/h} - 1}$. -/
theorem thm_trefethen_w {a h M : ℝ} {W : ℂ → ℂ}
    (ha : 0 < a) (hh : 0 < h)
    (hW_diff : DifferentiableOn ℂ W {z : ℂ | |z.im| < a})
    (hW_decay : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, |z.im| < a → R ≤ |z.re| → ‖W z‖ < ε)
    (hW_int : ∀ y ∈ Set.Ioo (-a) a,
      Integrable (fun x : ℝ ↦ W (x + y * Complex.I)) ∧ (∫ x : ℝ, ‖W (x + y * Complex.I)‖) ≤ M) :
    Integrable (fun x : ℝ ↦ W x) ∧
    Summable (fun k : ℤ ↦ W (h * k)) ∧
    ‖trapezoidalRuleInf (fun x : ℝ ↦ W x) h - ∫ x : ℝ, W x‖ ≤
      2 * M / (Real.exp (2 * Real.pi * a / h) - 1) := by
  refine ⟨by simpa using (hW_int 0 ⟨neg_lt_zero.mpr ha, ha⟩).1,
    (summable_fourier_prep ha hh hW_diff hW_int).1, ?_⟩
  have hcont : ContinuousAt (fun b : ℝ ↦ 2 * M / (Real.exp (2 * Real.pi * b / h) - 1)) a :=
    continuousAt_const.div ((Real.continuous_exp.comp (by fun_prop)).continuousAt.sub
      continuousAt_const)
      (by linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * a / h)])
  refine ge_of_tendsto (hcont.continuousWithinAt : Tendsto _ (𝓝[<] a) _) ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with b ⟨hb0, hba⟩
  exact trefethen_bound_at_b ha hh hb0 hba hW_diff hW_decay hW_int

end Papers.arxiv_2109_02494
