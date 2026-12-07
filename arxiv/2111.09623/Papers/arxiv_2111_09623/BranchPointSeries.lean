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
public import Papers.arxiv_2111_09623.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Small-$a$ Maclaurin-Beta Series Expansion of $H_\mu^-(a; \lambda)$

This module formalizes in Lean with standard axioms Euler's beta integral evaluation, the small-$a$
convergent Maclaurin-beta series expansion of $H_\mu^-(a; \lambda)$ (``) on the open
half-disk $a \in \Sigma_{\pi / 2}$, $\|a\| < 1$, and divergence counterexamples outside $\|a\| < 1$
and on the boundary circle $\|a\| = 1$.

## Main declarations

* `Papers.arxiv_2111_09623.integral_pow_two_mul_div_one_sub_sq_rpow`: Euler's beta integral
  $\int_0^1 t^{2k} (1 - t^2)^{-\mu}\,\mathrm{d}t =
  \frac{\Gamma(k + 1/2)\Gamma(1 - \mu)}{2\Gamma(k + 3/2 - \mu)}$ for $\mu < 1$.
* `Papers.arxiv_2111_09623.hasSum_branchIntegralMinus_small`:
  convergent small-$a$ series expansion (``) of $H_\mu^-(a; \lambda)$ for
  $\mu < 1$, $a \in \Sigma_{\pi / 2}$, and $\|a\| < 1$.
* `Papers.arxiv_2111_09623.not_summable_complex_sin_div_sinh_of_one_le_norm`,
  `Papers.arxiv_2111_09623.not_summable_branchIntegralMinus_series_of_one_lt_norm`,
  `Papers.arxiv_2111_09623.not_summable_branchIntegralMinus_series_one_two`,
  `Papers.arxiv_2111_09623.not_summable_branchIntegralMinus_series_I_of_nonneg`: divergence of the
  Maclaurin series of $\sin(\lambda z) / \sinh(\pi z)$ for $\|z\| \ge 1$ and of the series
  `` for $\|a\| > 1$ and on the boundary $a = i$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`):
  - Section 2.1, lines 209–220 (``): `integral_pow_two_mul_div_one_sub_sq_rpow`,
    `hasSum_branchIntegralMinus_small`, `not_summable_complex_sin_div_sinh_of_one_le_norm`,
    `not_summable_branchIntegralMinus_series_of_one_lt_norm`,
    `not_summable_branchIntegralMinus_series_one_two`,
    `not_summable_branchIntegralMinus_series_I_of_nonneg`.

## Formalization Notes

* Section 2.1, lines 209–220 (``): the Maclaurin expansion of
  $\sin(\lambda z) / \sinh(\pi z)$ has radius of convergence $1$ (diverging for $\|z\| \ge 1$),
  and consequently the series expansion of $H_\mu^-(a; \lambda)$ converges for $\|a\| < 1$ and
  diverges for $\|a\| > 1$ (`not_summable_complex_sin_div_sinh_of_one_le_norm`,
  `not_summable_branchIntegralMinus_series_of_one_lt_norm`,
  `not_summable_branchIntegralMinus_series_one_two`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### Euler's Beta Integral and Small-$a$ Expansion of $H_\mu^-(a; \lambda)$ -/

/-- Euler's beta integral $\int_0^1 t^{2k} (1 - t^2)^{-\mu}\,\mathrm{d}t =
\frac{\Gamma(k + 1/2)\Gamma(1 - \mu)}{2\Gamma(k + 3/2 - \mu)}$ for $\mu < 1$ and $k \in \mathbb{N}$.
-/
theorem integral_pow_two_mul_div_one_sub_sq_rpow {μ : ℝ} (hμ : μ < 1) (k : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (2 * k) / (1 - t ^ 2) ^ μ =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma (1 - μ) /
        (2 * Real.Gamma ((k : ℝ) + 3 / 2 - μ)) := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * t) (Set.Ioo 0 1) t := fun t _ ↦ by
    simpa [pow_one] using (hasDerivAt_pow 2 t).hasDerivWithinAt
  have hinj : Set.InjOn (fun s : ℝ ↦ s ^ 2) (Set.Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    nlinarith [hx.1, hy.1]
  have himg : (fun s : ℝ ↦ s ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hu0.le hu1
  let g : ℝ → ℝ := fun u ↦ u ^ ((k : ℝ) + 1 / 2 - 1) * (1 - u) ^ ((1 - μ) - 1)
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj g
  rw [himg] at hchange
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |2 * t| • g (t ^ 2) = 2 * (t ^ (2 * k) / (1 - t ^ 2) ^ μ) := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have h1t_rpow : (1 - t ^ 2) ^ (1 - μ - 1) = ((1 - t ^ 2) ^ μ)⁻¹ := by
      rw [show 1 - μ - 1 = -μ by ring, Real.rpow_neg h1t.le]
    have ht_rpow : (t ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) = t ^ (2 * k) / t := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, Nat.cast_ofNat,
        show (2 : ℝ) * ((k : ℝ) + 1 / 2 - 1) = ((2 * k : ℕ) : ℝ) - (1 : ℕ) by push_cast; ring,
        Real.rpow_sub ht0, Real.rpow_natCast, Real.rpow_natCast, pow_one]
    dsimp only [g]
    rw [smul_eq_mul, abs_of_pos (by positivity), ht_rpow, h1t_rpow, div_eq_mul_inv]
    field_simp [ht0.ne', (Real.rpow_pos_of_pos h1t μ).ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul] at hchange
  have hbeta : ∫ u in Set.Ioo (0 : ℝ) 1, g u =
      ProbabilityTheory.beta ((k : ℝ) + 1 / 2) (1 - μ) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by linarith)
  rw [hbeta, ProbabilityTheory.beta,
    show (k : ℝ) + 1 / 2 + (1 - μ) = (k : ℝ) + 3 / 2 - μ by ring] at hchange
  linear_combination hchange.symm / 2

private lemma integrableOn_pow_two_mul_div_one_sub_sq_rpow {μ : ℝ} (hμ : μ < 1) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * k) / (1 - t ^ 2) ^ μ) (Set.Ioo 0 1) := by
  have hint_sub : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-μ)) (Set.Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-μ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa using h1.symm.comp_sub_left 1
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (2 * k) / (1 - t ^ 2) ^ μ)
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (continuousOn_pow (2 * k)).div
      ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun t ht ↦ ?_)
      fun t ht ↦ (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) μ).ne'
    dsimp only [Pi.sub_apply]
    exact Or.inl (by nlinarith [ht.1, ht.2])
  set C : ℝ := max 1 (2 ^ (-μ))
  refine (hint_sub.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hadd_pos : 0 < 1 + t := by linarith [ht.1]
  have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hpow_le : t ^ (2 * k) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  have hfac : (1 - t ^ 2) ^ (-μ) = (1 + t) ^ (-μ) * (1 - t) ^ (-μ) := by
    rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.mul_rpow hadd_pos.le hsub_pos.le]
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg hsq_pos.le _)),
    div_eq_mul_inv, ← Real.rpow_neg hsq_pos.le, hfac, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsub_pos.le _)
  have h1p : (1 + t) ^ (-μ) ≤ C := by
    rcases le_or_gt 0 (-μ) with hneg | hneg
    · exact (Real.rpow_le_rpow hadd_pos.le (by linarith [ht.2]) hneg).trans (le_max_right _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hneg.le).trans_eq
        (Real.rpow_zero _)).trans (le_max_left _ _)
  nlinarith [Real.rpow_pos_of_pos hadd_pos (-μ)]

/-- Small-$a$ convergent series expansion (``) of $H_\mu^-(a; \lambda)$ on the open
half-disk $a \in \Sigma_{\pi / 2}$, $\|a\| < 1$ for $\mu < 1$:
$$H_\mu^-(a; \lambda) = \frac{\lambda a^{1 - 2\mu}}{2\pi}\Gamma(1 - \mu)
\sum_{k=0}^\infty \frac{(-1)^k A_k(\lambda)\Gamma(k + 1/2)}{\Gamma(k + 3/2 - \mu)}\,a^{2k}.$$
-/
theorem hasSum_branchIntegralMinus_small {μ : ℝ} {a : ℂ} (lam : ℝ)
    (hμ : μ < 1) (ha : a ∈ Complex.openSector (Real.pi / 2)) (ha1 : ‖a‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        ((lam : ℂ) * a ^ ((1 - 2 * μ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
          (Real.Gamma (1 - μ) : ℂ) *
          ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
            (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
            (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * a ^ (2 * k)))
      (branchIntegralMinus μ a lam) := by
  rcases eq_or_ne lam 0 with rfl | hlam0
  · simp [branchIntegralMinus_zero_right, hasSum_zero]
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  let f : ℕ → ℝ → ℂ := fun k t ↦
    ((lam / Real.pi : ℝ) : ℂ) *
      ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) * a ^ (2 * k)) *
      (((t ^ (2 * k) / (1 - t ^ 2) ^ μ : ℝ) : ℂ))
  have hf_int : ∀ k : ℕ, Integrable (f k) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun k ↦
    ((integrableOn_pow_two_mul_div_one_sub_sq_rpow hμ k).ofReal).const_mul _
  have hev_ball := (tendsto_sinSinhCoeff_atTop hlam0).eventually
    (Metric.ball_mem_nhds (2 * Real.sinh lam / lam) zero_lt_one)
  rw [Filter.eventually_atTop] at hev_ball
  obtain ⟨N₀, hN₀⟩ := hev_ball
  let B : ℝ := max (|2 * Real.sinh lam / lam| + 1)
    ((∑ j ∈ Finset.range N₀, |sinSinhCoeff lam j|) + 1)
  have hB_pos : 0 < B := by positivity
  have hcoeff_bd : ∀ k : ℕ, |sinSinhCoeff lam k| ≤ B := fun k ↦ by
    rcases le_or_gt N₀ k with hkN | hkN
    · have hd : |sinSinhCoeff lam k - 2 * Real.sinh lam / lam| < 1 := by
        simpa [Real.dist_eq] using hN₀ k hkN
      have htri : |sinSinhCoeff lam k| ≤
          |sinSinhCoeff lam k - 2 * Real.sinh lam / lam| + |2 * Real.sinh lam / lam| := by
        simpa using abs_add_le (sinSinhCoeff lam k - 2 * Real.sinh lam / lam)
          (2 * Real.sinh lam / lam)
      exact (by linarith : |sinSinhCoeff lam k| ≤ |2 * Real.sinh lam / lam| + 1).trans
        (le_max_left _ _)
    · have hmem : k ∈ Finset.range N₀ := Finset.mem_range.mpr hkN
      have hle_sum : |sinSinhCoeff lam k| ≤ ∑ j ∈ Finset.range N₀, |sinSinhCoeff lam j| :=
        Finset.single_le_sum (f := fun j ↦ |sinSinhCoeff lam j|) (fun j _ ↦ abs_nonneg _) hmem
      exact (by linarith [hle_sum] :
        |sinSinhCoeff lam k| ≤ (∑ j ∈ Finset.range N₀, |sinSinhCoeff lam j|) + 1).trans
        (le_max_right _ _)
  let I₀ : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, (1 : ℝ) / (1 - t ^ 2) ^ μ
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖f k t‖) := by
    have hgeom : Summable (fun k : ℕ ↦ (|lam| / Real.pi * B * I₀) * (‖a‖ ^ 2) ^ k) :=
      (summable_geometric_of_lt_one (sq_nonneg ‖a‖)
        (pow_lt_one₀ (norm_nonneg a) ha1 two_ne_zero)).mul_left _
    refine hgeom.of_nonneg_of_le (fun k ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      norm_nonneg _) fun k ↦ ?_
    have hfn_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖f k t‖ = (|lam| / Real.pi * |sinSinhCoeff lam k| * ‖a‖ ^ (2 * k)) *
          (t ^ (2 * k) / (1 - t ^ 2) ^ μ) := fun t ht ↦ by
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_nonneg Real.pi_pos.le,
        Real.norm_eq_abs,
        Real.norm_of_nonneg (div_nonneg (pow_nonneg ht.1.le _)
          (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _))]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hfn_eq, integral_const_mul]
    have hint_le : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (2 * k) / (1 - t ^ 2) ^ μ ≤ I₀ := by
      refine setIntegral_mono_on (integrableOn_pow_two_mul_div_one_sub_sq_rpow hμ k)
        (by simpa using integrableOn_pow_two_mul_div_one_sub_sq_rpow hμ 0)
        measurableSet_Ioo fun t ht ↦ ?_
      exact div_le_div_of_nonneg_right (pow_le_one₀ ht.1.le ht.2.le)
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    have hpre_le : |lam| / Real.pi * |sinSinhCoeff lam k| * ‖a‖ ^ (2 * k) ≤
        |lam| / Real.pi * B * (‖a‖ ^ 2) ^ k := by
      rw [← pow_mul]
      gcongr
      exact hcoeff_bd k
    calc (|lam| / Real.pi * |sinSinhCoeff lam k| * ‖a‖ ^ (2 * k)) *
            ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (2 * k) / (1 - t ^ 2) ^ μ
        ≤ (|lam| / Real.pi * B * (‖a‖ ^ 2) ^ k) * I₀ :=
          mul_le_mul hpre_le hint_le
            (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
              div_nonneg (pow_nonneg ht.1.le _)
                (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _))
            (by positivity)
      _ = (|lam| / Real.pi * B * I₀) * (‖a‖ ^ 2) ^ k := by ring
  have hdom := hasSum_integral_of_summable_integral_norm hf_int hsum_norm
  have hpoint : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∑' k : ℕ, f k t =
        (Complex.sin ((lam : ℂ) * a * (t : ℂ)) /
          Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
          (((1 - t ^ 2) ^ μ : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hat_norm : ‖a * (t : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_nonneg a, ht.2]
    have hat0 : a * (t : ℂ) ≠ 0 :=
      mul_ne_zero ha0 (Complex.ofReal_ne_zero.mpr ht.1.ne')
    have hs := (hasSum_complex_sin_div_sinh lam hat_norm hat0).div_const
      (((1 - t ^ 2) ^ μ : ℝ) : ℂ)
    rw [← mul_assoc ((lam : ℂ)), ← mul_assoc ((Real.pi : ℂ))] at hs
    refine (hs.congr_fun fun k ↦ ?_).tsum_eq
    dsimp only [f]
    rw [mul_pow, Complex.ofReal_div]
    push_cast
    ring
  rw [integral_congr_ae hpoint] at hdom
  have hmul := hdom.mul_left (a ^ ((1 - 2 * μ : ℝ) : ℂ))
  rw [← branchIntegralMinus_def] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  dsimp only [f]
  rw [integral_const_mul, integral_complex_ofReal,
    integral_pow_two_mul_div_one_sub_sq_rpow hμ k]
  have hgamma_ne : (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hgamma_ne, hpi_ne]

/-- Divergence of the complex Maclaurin series of $\sin(\lambda z) / \sinh(\pi z)$ outside the
open unit disk $\|z\| < 1$: for $\lambda > 0$ and $1 \le \|z\|$, the series
$\sum_{k=0}^\infty \frac{\lambda}{\pi}(-1)^k A_k(\lambda) z^{2k}$ is not summable. -/
theorem not_summable_complex_sin_div_sinh_of_one_le_norm {lam : ℝ} {z : ℂ}
    (hlam : 0 < lam) (hz : 1 ≤ ‖z‖) :
    ¬ Summable
      (fun k : ℕ ↦
        ((lam / Real.pi : ℝ) : ℂ) * (-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) * z ^ (2 * k)) := by
  intro hsum
  have hnorm_sum : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * sinSinhCoeff lam k * ‖z‖ ^ (2 * k)) := by
    have hc : (lam / Real.pi)⁻¹ ≠ 0 := inv_ne_zero (div_pos hlam Real.pi_pos).ne'
    have h1 := hsum.norm.mul_left (lam / Real.pi)⁻¹
    refine Summable.of_norm ?_
    refine h1.congr fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_pos hlam Real.pi_pos).le, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_norm]
    field_simp [(div_pos hlam Real.pi_pos).ne']
  exact not_summable_sinSinhCoeff_of_one_le_abs hlam
    (by rwa [abs_of_nonneg (norm_nonneg z)]) hnorm_sum

/-- Divergence of the series expansion `` outside the closed unit disk: for $\mu < 1$,
$\lambda > 0$, and $1 < \|a\|$, the terms of `` are unbounded and hence not summable.
-/
theorem not_summable_branchIntegralMinus_series_of_one_lt_norm {μ : ℝ} {a : ℂ} {lam : ℝ}
    (hμ : μ < 1) (hlam : 0 < lam) (ha : 1 < ‖a‖) :
    ¬ Summable
      (fun k : ℕ ↦
        ((lam : ℂ) * a ^ ((1 - 2 * μ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
          (Real.Gamma (1 - μ) : ℂ) *
          ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
            (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
            (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * a ^ (2 * k))) := by
  intro hsum
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  let C₀ : ℂ := ((lam : ℂ) * a ^ ((1 - 2 * μ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
    (Real.Gamma (1 - μ) : ℂ)
  have hC₀_ne : C₀ ≠ 0 := by
    dsimp [C₀]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') ?_)
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne')
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ ha0 h.1
  have htend0 : Tendsto
      (fun k : ℕ ↦
        ‖(-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
          (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
          (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * a ^ (2 * k)‖)
      atTop (𝓝 0) := by
    have h0 := (hsum.tendsto_atTop_zero.norm).const_mul ‖C₀‖⁻¹
    rw [norm_zero, mul_zero] at h0
    refine h0.congr fun k ↦ ?_
    change ‖C₀‖⁻¹ * ‖C₀ * _‖ = _
    rw [norm_mul C₀, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hC₀_ne)]
  obtain ⟨M, hM⟩ := exists_nat_ge (1 - μ)
  have hsinh_pos : 0 < Real.sinh lam := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (by linarith : -lam < lam)]
  have hlim_pos : 0 < 2 * Real.sinh lam / lam :=
    div_pos (mul_pos two_pos hsinh_pos) hlam
  have hA_lim : Tendsto (fun k : ℕ ↦ |sinSinhCoeff lam k|) atTop
      (𝓝 (2 * Real.sinh lam / lam)) := by
    simpa [abs_of_pos hlim_pos] using (tendsto_sinSinhCoeff_atTop hlam.ne').abs
  have hpow_lim : Tendsto (fun k : ℕ ↦ ‖a‖ ^ (2 * k) / ((k + M : ℕ) : ℝ) ^ M) atTop atTop := by
    have hlog : 0 < 2 * Real.log ‖a‖ := mul_pos two_pos (Real.log_pos ha)
    have hlo1 : (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) ^ M) =o[atTop]
        (fun k : ℕ ↦ ‖a‖ ^ (2 * (k + M))) := by
      have h1 := (isLittleO_pow_exp_pos_mul_atTop M hlog).comp_tendsto
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M))
      refine h1.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
      filter_upwards [eventually_ge_atTop 1] with k _
      dsimp only [Function.comp_apply]
      rw [show 2 * Real.log ‖a‖ * ((k + M : ℕ) : ℝ) =
        Real.log ‖a‖ * ((2 * (k + M) : ℕ) : ℝ) by push_cast; ring,
        ← Real.rpow_def_of_pos (by linarith : (0 : ℝ) < ‖a‖), Real.rpow_natCast]
    have hbo2 : (fun k : ℕ ↦ ‖a‖ ^ (2 * (k + M))) =O[atTop]
        (fun k : ℕ ↦ ‖a‖ ^ (2 * k)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨‖a‖ ^ (2 * M), Eventually.of_forall fun k ↦ ?_⟩
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg a) _),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg a) _),
        show 2 * (k + M) = 2 * k + 2 * M by omega, pow_add, mul_comm (‖a‖ ^ (2 * k))]
    have hlo := hlo1.trans_isBigO hbo2
    have hlo_gt : Tendsto (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) ^ M / ‖a‖ ^ (2 * k))
        atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hlo.tendsto_div_nhds_zero, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hkM : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
      exact div_pos (pow_pos hkM M) (pow_pos (by linarith : (0 : ℝ) < ‖a‖) (2 * k))
    exact (tendsto_inv_nhdsGT_zero.comp hlo_gt).congr'
      (Eventually.of_forall fun k ↦ inv_div _ _)
  have hhalf_lt : Real.sinh lam / lam < 2 * Real.sinh lam / lam :=
    div_lt_div_of_pos_right (by linarith) hlam
  have hev_ge : ∀ᶠ k : ℕ in atTop,
      (Real.sinh lam / lam) * (‖a‖ ^ (2 * k) / ((k + M : ℕ) : ℝ) ^ M) ≤
        ‖(-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
          (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
          (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * a ^ (2 * k)‖ := by
    filter_upwards [hA_lim.eventually (lt_mem_nhds hhalf_lt), eventually_ge_atTop 2] with k hAk hk2
    have hgk_pos : 0 < Real.Gamma ((k : ℝ) + 1 / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hgmu_pos : 0 < Real.Gamma ((k : ℝ) + 3 / 2 - μ) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hgamma_step : ∀ m : ℕ,
        Real.Gamma (((k + m : ℕ) : ℝ) + 1 / 2) =
          (∏ j ∈ Finset.range m, (((k + j : ℕ) : ℝ) + 1 / 2)) * Real.Gamma ((k : ℝ) + 1 / 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, mul_right_comm, ← ih,
          show (((k + (m + 1) : ℕ) : ℝ) + 1 / 2) = (((k + m : ℕ) : ℝ) + 1 / 2) + 1 by
            push_cast; ring,
          Real.Gamma_add_one (by positivity)]
        ring
    have hgamma_mono : Real.Gamma ((k : ℝ) + 3 / 2 - μ) ≤
        Real.Gamma (((k + M : ℕ) : ℝ) + 1 / 2) := by
      have h2le : (2 : ℝ) ≤ (k : ℝ) + 3 / 2 - μ := by
        have hk2' : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
        linarith
      have hle_arg : (k : ℝ) + 3 / 2 - μ ≤ ((k + M : ℕ) : ℝ) + 1 / 2 := by
        push_cast; linarith
      exact Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr h2le)
        (Set.mem_Ici.mpr (h2le.trans hle_arg)) hle_arg
    have hprod_le : ∏ j ∈ Finset.range M, (((k + j : ℕ) : ℝ) + 1 / 2) ≤
        ((k + M : ℕ) : ℝ) ^ M := by
      calc ∏ j ∈ Finset.range M, (((k + j : ℕ) : ℝ) + 1 / 2)
          ≤ ∏ _ ∈ Finset.range M, ((k + M : ℕ) : ℝ) := by
            gcongr with j hj
            have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
            have hcast : ((k + j + 1 : ℕ) : ℝ) ≤ ((k + M : ℕ) : ℝ) :=
              Nat.cast_le.mpr (by omega)
            push_cast at hcast ⊢; linarith
        _ = ((k + M : ℕ) : ℝ) ^ M := by simp
    have hgamma_ratio : 1 / ((k + M : ℕ) : ℝ) ^ M ≤
        Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ) := by
      rw [div_le_div_iff₀ (pow_pos (by positivity) M) hgmu_pos, one_mul]
      calc Real.Gamma ((k : ℝ) + 3 / 2 - μ)
          ≤ Real.Gamma (((k + M : ℕ) : ℝ) + 1 / 2) := hgamma_mono
        _ = (∏ j ∈ Finset.range M, (((k + j : ℕ) : ℝ) + 1 / 2)) *
              Real.Gamma ((k : ℝ) + 1 / 2) := hgamma_step M
        _ ≤ ((k + M : ℕ) : ℝ) ^ M * Real.Gamma ((k : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_right hprod_le hgk_pos.le
        _ = Real.Gamma ((k : ℝ) + 1 / 2) * ((k + M : ℕ) : ℝ) ^ M := by ring
    have hnorm_eq :
        ‖(-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
          (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
          (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * a ^ (2 * k)‖ =
        |sinSinhCoeff lam k| *
          (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ)) *
          ‖a‖ ^ (2 * k) := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hgk_pos.le, Real.norm_of_nonneg hgmu_pos.le]
      ring
    rw [hnorm_eq]
    calc (Real.sinh lam / lam) * (‖a‖ ^ (2 * k) / ((k + M : ℕ) : ℝ) ^ M)
        = (Real.sinh lam / lam) * (1 / ((k + M : ℕ) : ℝ) ^ M) * ‖a‖ ^ (2 * k) := by ring
      _ ≤ |sinSinhCoeff lam k| *
            (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ)) *
            ‖a‖ ^ (2 * k) := by
          gcongr
  have htend_atTop : Tendsto
      (fun k : ℕ ↦
        ‖(-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
          (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
          (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * a ^ (2 * k)‖)
      atTop atTop :=
    tendsto_atTop_mono' atTop hev_ge
      (hpow_lim.const_mul_atTop (div_pos hsinh_pos hlam))
  exact not_tendsto_atTop_of_tendsto_nhds htend0 htend_atTop

/-- Concrete counterexample at $\mu = 1 / 2$, $a = 2$, and $\lambda = 1$ showing that the small-$a$
expansion `` diverges outside $\|a\| < 1$. -/
theorem not_summable_branchIntegralMinus_series_one_two :
    ¬ Summable
      (fun k : ℕ ↦
        ((1 : ℂ) * (2 : ℂ) ^ ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
          (Real.Gamma (1 - (1 / 2 : ℝ)) : ℂ) *
          ((-1 : ℂ) ^ k * (sinSinhCoeff 1 k : ℂ) *
            (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
            (Real.Gamma ((k : ℝ) + 3 / 2 - (1 / 2 : ℝ)) : ℂ) * (2 : ℂ) ^ (2 * k))) :=
  not_summable_branchIntegralMinus_series_of_one_lt_norm (by norm_num) zero_lt_one (by norm_num)

/-- Divergence on the boundary $\|a\| = 1$ at $a = i$: for $0 \le \mu < 1$ and $\lambda > 0$,
since $i^{2k} = (-1)^k$ cancels $(-1)^k$, the terms of `` are asymptotically
proportional to $k^{\mu - 1}$ and hence not summable. -/
theorem not_summable_branchIntegralMinus_series_I_of_nonneg {μ lam : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hlam : 0 < lam) :
    ¬ Summable
      (fun k : ℕ ↦
        ((lam : ℂ) * Complex.I ^ ((1 - 2 * μ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
          (Real.Gamma (1 - μ) : ℂ) *
          ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
            (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
            (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * Complex.I ^ (2 * k))) := by
  intro hsum
  let C₀ : ℂ := ((lam : ℂ) * Complex.I ^ ((1 - 2 * μ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
    (Real.Gamma (1 - μ) : ℂ)
  have hC₀_ne : C₀ ≠ 0 := by
    dsimp [C₀]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') ?_)
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne')
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ Complex.I_ne_zero h.1
  have hsum_norm : Summable (fun k : ℕ ↦
      |sinSinhCoeff lam k| *
        (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ))) := by
    refine ((hsum.norm.mul_left ‖C₀‖⁻¹).congr fun k ↦ ?_)
    have hgk_pos : 0 < Real.Gamma ((k : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgmu_pos : 0 < Real.Gamma ((k : ℝ) + 3 / 2 - μ) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    change ‖C₀‖⁻¹ * ‖C₀ * _‖ = _
    rw [norm_mul C₀, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hC₀_ne), norm_mul, norm_div,
      norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_I, one_pow, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hgk_pos.le, Real.norm_of_nonneg hgmu_pos.le,
      mul_div_assoc]
  have hsinh_pos : 0 < Real.sinh lam := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (by linarith : -lam < lam)]
  have hlim_pos : 0 < 2 * Real.sinh lam / lam :=
    div_pos (mul_pos two_pos hsinh_pos) hlam
  have hA_lim : Tendsto (fun k : ℕ ↦ |sinSinhCoeff lam k|) atTop
      (𝓝 (2 * Real.sinh lam / lam)) := by
    simpa [abs_of_pos hlim_pos] using (tendsto_sinSinhCoeff_atTop hlam.ne').abs
  have hhalf_lt : Real.sinh lam / lam < 2 * Real.sinh lam / lam :=
    div_lt_div_of_pos_right (by linarith) hlam
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hA_lim.eventually (lt_mem_nhds hhalf_lt))
  have hharm : Summable (fun n : ℕ ↦
      (Real.sinh lam / lam) * (((n + max N₀ 2 : ℕ) : ℝ) + 3 / 2)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_nat_add_iff (max N₀ 2)).mpr hsum_norm)
    set k : ℕ := n + max N₀ 2
    have hkN : N₀ ≤ k := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have hk2 : 2 ≤ k := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
    have hgk_pos : 0 < Real.Gamma ((k : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgmu_pos : 0 < Real.Gamma ((k : ℝ) + 3 / 2 - μ) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h2le : (2 : ℝ) ≤ (k : ℝ) + 3 / 2 - μ := by
      have hk2' : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
      linarith
    have hle_arg : (k : ℝ) + 3 / 2 - μ ≤ (k : ℝ) + 3 / 2 := by linarith
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr h2le)
      (Set.mem_Ici.mpr (h2le.trans hle_arg)) hle_arg
    have hg_step : Real.Gamma ((k : ℝ) + 3 / 2) =
        ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
      rw [show (k : ℝ) + 3 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
    have hratio : ((k : ℝ) + 3 / 2)⁻¹ ≤
        Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hgmu_pos, one_mul]
      calc Real.Gamma ((k : ℝ) + 3 / 2 - μ) ≤ Real.Gamma ((k : ℝ) + 3 / 2) := hmono
        _ = ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := hg_step
        _ ≤ ((k : ℝ) + 3 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by gcongr; linarith
        _ = Real.Gamma ((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2) := by ring
    exact mul_le_mul (hN₀ k hkN).le hratio (by positivity) (abs_nonneg _)
  have hharm2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + (max N₀ 2 + 2) : ℕ) : ℝ)) := by
    refine ((hharm.mul_left (Real.sinh lam / lam)⁻¹).of_nonneg_of_le (fun _ ↦ by positivity)
      fun n ↦ ?_)
    rw [← mul_assoc, inv_mul_cancel₀ (div_pos hsinh_pos hlam).ne', one_mul,
      one_div]
    refine inv_anti₀ (by positivity) ?_
    push_cast; linarith
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (max N₀ 2 + 2)).mp hharm2)

end Papers.arxiv_2111_09623
