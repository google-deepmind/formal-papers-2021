module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On Fundamental Solutions
   of Higher-Order Space-Fractional Dirac equations", arXiv:2104.01500,
   https://arxiv.org/abs/2104.01500, DOI: https://doi.org/10.1002/mma.7714. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeberBessel
public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.MellinTransform.Inversion
public import Papers.arxiv_2104_01500.LevyKernel
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.RadonTransform.BesselZero
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Radial Fourier–Bessel and Mellin–Barnes Representations of the Lévy Kernel

This module formalizes Section 1.1 and the Mellin–Barnes contour reduction in Section 3 of
Nelson Faustino, *On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations*
(`arXiv:2104.01500v2`):

* `fourierInversion_radial_eq_besselJ`, `levyKernel_eq_sphericalBessel`,
  `levyKernel_one_eq_cos_integral`: Bochner's radial Fourier–Bessel inversion on $\mathbb{R}^n$,
  the one-dimensional spherical Bessel integral representation of $K_{\alpha,n}(x, \tau)$ for
  $x \neq 0$ and $\mathrm{Re}(\tau) > 0$, and the $n = 1$ cosine integral specialization.
* `mellinExpProfile`, `mellinBesselProfile`, `levyKernel_ofReal_eq_mellinMulConv`,
  `mellin_cpow_mul_comp_mul_rpow`, `mellin_mellinExpProfile`, `mellin_mellinBesselProfile`,
  `tendsto_intervalMellin_mellinBesselProfile`, `mellin_levyKernel_profile`: multiplicative Mellin
  convolution factorization of $K_{\alpha,n}(x, t)$, Mellin scaling, Euler and Weber–Schafheitlin
  Mellin evaluations, and the Mellin transform of the normalized radial kernel profile across
  $-n < \mathrm{Re}(s) < 0$.
* `levyMellinBarnesIntegrand`, `levyKernel_ofReal_eq_mellinBarnes`,
  `levyKernel_eq_mellinBarnes_of_half_le`, `levyKernel_eq_mellinBarnes`: vertical Stirling
  exponential bounds and the Mellin–Barnes contour integral representation of
  $K_{\alpha,n}(x, \tau)$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_01500

open MeasureTheory Filter Set
open scoped InnerProductSpace Real Topology

/-! ### 1. Radial Fourier–Bessel and Spherical Representation of $K_{\alpha,n}$ -/

/-- Radial Fourier inversion on $\mathbb{R}^n$ ($n \ge 1$) reducing the plane-wave integral of an
integrable radial profile $\xi \mapsto \phi(\|\xi\|)$ at $x \neq 0$ to a one-dimensional Hankel
integral against $J_{n/2 - 1}$. -/
theorem fourierInversion_radial_eq_besselJ {n : ℕ} (hn : 1 ≤ n) {ϕ : ℝ → ℂ}
    (hϕ : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ϕ ‖ξ‖) volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), ϕ ‖ξ‖ * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) / ‖x‖ ^ (((n : ℝ) - 2) / 2) : ℝ) : ℂ) *
        ∫ ρ in Set.Ioi (0 : ℝ),
          ϕ ρ * ((ρ ^ ((n : ℝ) / 2) * Real.besselJ ((n : ℝ) / 2 - 1) (ρ * ‖x‖) : ℝ) : ℂ) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h := MeasureTheory.fourierIntegral_radial_eq_besselJ (E := EuclideanSpace ℝ (Fin n))
    (by omega) hϕ hx
  rw [hfin, show (n : ℝ) / 2 - 1 = ((n : ℝ) - 2) / 2 by ring] at h
  rw [h, show ((n : ℝ) - 2) / 2 = (n : ℝ) / 2 - 1 by ring]

/-- Spherical Bessel integral representation of the fractional heat kernel $K_{\alpha,n}(x, \tau)$
for $\alpha > 0$, $n \ge 1$, $x \neq 0$, and $\mathrm{Re}(\tau) > 0$. -/
theorem levyKernel_eq_sphericalBessel {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {τ : ℂ} (hτ : 0 < τ.re) :
    levyKernel α n x τ =
      ((((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖x‖ ^ n)⁻¹ : ℝ) : ℂ) *
        ∫ ρ in Set.Ioi (0 : ℝ),
          Complex.exp (-τ * (((ρ / ‖x‖) ^ α : ℝ) : ℂ)) *
            ((ρ ^ ((n : ℝ) / 2) * Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℝ) : ℂ) := by
  let ϕ : ℝ → ℂ := fun r ↦ Complex.exp (-τ * ((r ^ α : ℝ) : ℂ))
  have hϕ : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ϕ ‖ξ‖) volume := by
    simpa only [levySymbol_def] using integrable_levySymbol hα n hτ
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hrad := MeasureTheory.fourierIntegral_radial_eq_besselJ_rescaled
    (E := EuclideanSpace ℝ (Fin n)) (by omega) hϕ hx
  rw [hfin] at hrad
  rw [levyKernel_apply, integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _), hrad,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have h2pi : (2 * Real.pi) ^ (-(n : ℤ)) * (2 * Real.pi) ^ ((n : ℝ) / 2) =
      ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_intCast, ← Real.rpow_add Real.two_pi_pos, ← Real.rpow_neg Real.two_pi_pos.le]
    congr 1; push_cast; ring
  rw [← mul_div_assoc, h2pi, div_eq_mul_inv, mul_inv]

/-- One-dimensional cosine integral representation of $K_{\alpha,1}(x, \tau)$ for $\alpha > 0$,
$x \neq 0$, and $\mathrm{Re}(\tau) > 0$. -/
theorem levyKernel_one_eq_cos_integral {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) {τ : ℂ} (hτ : 0 < τ.re) :
    levyKernel α 1 x τ =
      (((Real.pi * ‖x‖)⁻¹ : ℝ) : ℂ) *
        ∫ ρ in Set.Ioi (0 : ℝ),
          Complex.exp (-τ * (((ρ / ‖x‖) ^ α : ℝ) : ℂ)) * (Real.cos ρ : ℂ) := by
  rw [levyKernel_eq_sphericalBessel hα le_rfl hx hτ]
  have hcongr : EqOn
      (fun ρ : ℝ ↦ Complex.exp (-τ * (((ρ / ‖x‖) ^ α : ℝ) : ℂ)) *
        ((ρ ^ (((1 : ℕ) : ℝ) / 2) * Real.besselJ (((1 : ℕ) : ℝ) / 2 - 1) ρ : ℝ) : ℂ))
      (fun ρ : ℝ ↦ ((√(2 / Real.pi) : ℝ) : ℂ) *
        (Complex.exp (-τ * (((ρ / ‖x‖) ^ α : ℝ) : ℂ)) * (Real.cos ρ : ℂ)))
      (Set.Ioi 0) := fun ρ hρ ↦ by
    have hb : ρ ^ (((1 : ℕ) : ℝ) / 2) * Real.besselJ (((1 : ℕ) : ℝ) / 2 - 1) ρ =
        √(2 / Real.pi) * Real.cos ρ := by
      rw [Nat.cast_one, ← Real.sqrt_eq_rpow, show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring,
        Real.sqrt_mul_besselJ_neg_one_half hρ]
    dsimp only; rw [hb]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  rw [Nat.cast_one, pow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two,
    Real.sqrt_mul zero_le_two]
  have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  calc (√2 * √Real.pi * ‖x‖)⁻¹ * (√2 / √Real.pi)
      = (√Real.pi * √Real.pi * ‖x‖)⁻¹ := by field_simp [hs2, hspi, hx0]
    _ = (Real.pi * ‖x‖)⁻¹ := by rw [Real.mul_self_sqrt Real.pi_pos.le]

/-! ### 2. Mellin Convolution, Mellin Transforms, and Mellin–Barnes Representation -/

/-- Exponential Mellin profile $f_\alpha(\rho) = e^{-\rho^{-\alpha}}$ on $(0, \infty)$, extended
by $0$ on $(-\infty, 0]$. -/
noncomputable def mellinExpProfile (α : ℝ) (ρ : ℝ) : ℂ :=
  if 0 < ρ then (Real.exp (-(ρ ^ (-α))) : ℂ) else 0

theorem mellinExpProfile_def (α : ℝ) :
    mellinExpProfile α = fun ρ : ℝ ↦ if 0 < ρ then (Real.exp (-(ρ ^ (-α))) : ℂ) else 0 := by rfl

@[simp] theorem mellinExpProfile_apply (α : ℝ) (ρ : ℝ) :
    mellinExpProfile α ρ = if 0 < ρ then (Real.exp (-(ρ ^ (-α))) : ℂ) else 0 := by rfl

theorem mellinExpProfile_of_pos (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    mellinExpProfile α ρ = (Real.exp (-(ρ ^ (-α))) : ℂ) := by
  rw [mellinExpProfile_apply, ite_eq_left_iff.mpr fun h ↦ absurd hρ h]

theorem mellinExpProfile_of_nonpos (α : ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    mellinExpProfile α ρ = 0 := by
  rw [mellinExpProfile_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hρ)]

/-- Weighted Bessel Mellin profile $g_n(\rho) = \rho^{n/2 + 1} J_{n/2 - 1}(\rho)$ on $(0, \infty)$,
extended by $0$ on $(-\infty, 0]$. -/
noncomputable def mellinBesselProfile (n : ℕ) (ρ : ℝ) : ℂ :=
  if 0 < ρ then ((ρ ^ ((n : ℝ) / 2 + 1) * Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℝ) : ℂ) else 0

theorem mellinBesselProfile_def (n : ℕ) :
    mellinBesselProfile n = fun ρ : ℝ ↦
      if 0 < ρ then ((ρ ^ ((n : ℝ) / 2 + 1) * Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℝ) : ℂ) else 0 :=
  by rfl

@[simp] theorem mellinBesselProfile_apply (n : ℕ) (ρ : ℝ) :
    mellinBesselProfile n ρ =
      if 0 < ρ then ((ρ ^ ((n : ℝ) / 2 + 1) * Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℝ) : ℂ) else 0 :=
  by rfl

theorem mellinBesselProfile_of_pos (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    mellinBesselProfile n ρ =
      ((ρ ^ ((n : ℝ) / 2 + 1) * Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℝ) : ℂ) := by
  rw [mellinBesselProfile_apply, ite_eq_left_iff.mpr fun h ↦ absurd hρ h]

theorem mellinBesselProfile_of_nonpos (n : ℕ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    mellinBesselProfile n ρ = 0 := by
  rw [mellinBesselProfile_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hρ)]

/-- Multiplicative Mellin convolution representation of $K_{\alpha,n}(x, t)$ for $\alpha > 0$,
$n \ge 1$, $x \neq 0$, and real time $t > 0$ at argument $r = \|x\| t^{-1/\alpha}$. -/
theorem levyKernel_ofReal_eq_mellinMulConv {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    levyKernel α n x (t : ℂ) =
      ((((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖x‖ ^ n)⁻¹ : ℝ) : ℂ) *
        MeasureTheory.mellinMulConv (mellinExpProfile α) (mellinBesselProfile n)
          (‖x‖ * t ^ (-α⁻¹)) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_pos : 0 < ‖x‖ * t ^ (-α⁻¹) := mul_pos hx_pos (Real.rpow_pos_of_pos ht _)
  rw [levyKernel_eq_sphericalBessel hα hn hx (by simpa using ht : 0 < (t : ℂ).re),
    MeasureTheory.mellinMulConv_eq_integral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := hρ
  have hq_pos : 0 < ‖x‖ * t ^ (-α⁻¹) / ρ := div_pos hr_pos hρ_pos
  rw [mellinExpProfile_of_pos α hq_pos, mellinBesselProfile_of_pos n hρ_pos, Complex.real_smul]
  have hexp_arg : (‖x‖ * t ^ (-α⁻¹) / ρ) ^ (-α) = t * (ρ / ‖x‖) ^ α := by
    rw [Real.rpow_neg hq_pos.le, ← Real.inv_rpow hq_pos.le, inv_div,
      show ρ / (‖x‖ * t ^ (-α⁻¹)) = (ρ / ‖x‖) * (t ^ (-α⁻¹))⁻¹ by ring,
      Real.mul_rpow (div_nonneg hρ_pos.le hx_pos.le) (inv_nonneg.mpr (Real.rpow_nonneg ht.le _)),
      ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le, neg_neg, inv_mul_cancel₀ hα.ne',
      Real.rpow_one, mul_comm]
  have hbessel_pow : ρ⁻¹ * ρ ^ ((n : ℝ) / 2 + 1) = ρ ^ ((n : ℝ) / 2) := by
    rw [Real.rpow_add_one hρ_pos.ne']; field_simp [hρ_pos.ne']
  have hcast : (((ρ : ℂ)⁻¹ : ℂ) * ((ρ ^ ((n : ℝ) / 2 + 1) : ℝ) : ℂ)) =
      ((ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hbessel_pow]
  rw [hexp_arg, show -(t : ℂ) * (((ρ / ‖x‖) ^ α : ℝ) : ℂ) =
      ((-(t * (ρ / ‖x‖) ^ α) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  calc (Real.exp (-(t * (ρ / ‖x‖) ^ α)) : ℂ) *
        (((ρ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℂ))
      = (((ρ : ℂ)⁻¹ : ℂ) * ((ρ ^ ((n : ℝ) / 2 + 1) : ℝ) : ℂ)) *
          ((Real.exp (-(t * (ρ / ‖x‖) ^ α)) : ℂ) *
            (Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℂ)) := by rw [hcast]; ring
    _ = ((ρ : ℂ)⁻¹) *
          ((Real.exp (-(t * (ρ / ‖x‖) ^ α)) : ℂ) *
            (((ρ ^ ((n : ℝ) / 2 + 1) : ℝ) : ℂ) * (Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℂ))) := by
          ring

/-- Combined Mellin scaling identity $\mathcal{M}\{\rho^\beta \phi(\kappa \rho^\gamma)\}(s) =
|\gamma|^{-1} \kappa^{-(s + \beta)/\gamma} \mathcal{M}\{\phi\}((s + \beta)/\gamma)$ for $\kappa > 0$
and $\gamma \neq 0$. -/
theorem mellin_cpow_mul_comp_mul_rpow (ϕ : ℝ → ℂ) (β : ℂ) {κ : ℝ} (hκ : 0 < κ) {γ : ℝ}
    (hγ : γ ≠ 0) (s : ℂ) :
    mellin (fun ρ : ℝ ↦ (ρ : ℂ) ^ β * ϕ (κ * ρ ^ γ)) s =
      (|γ|⁻¹ : ℝ) * (κ : ℂ) ^ (-(s + β) / (γ : ℂ)) * mellin ϕ ((s + β) / (γ : ℂ)) := by
  let a : ℝ := κ ^ γ⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hκ _
  have hcongr : EqOn
      (fun ρ : ℝ ↦ (ρ : ℂ) ^ (s - 1) • ((ρ : ℂ) ^ β * ϕ (κ * ρ ^ γ)))
      (fun ρ : ℝ ↦ (ρ : ℂ) ^ (s - 1) • ((ρ : ℂ) ^ β • ϕ ((a * ρ) ^ γ)))
      (Set.Ioi 0) := fun ρ hρ ↦ by
    dsimp only [smul_eq_mul, a]; congr 3
    rw [Real.mul_rpow (Real.rpow_nonneg hκ.le _) (mem_Ioi.mp hρ).le, ← Real.rpow_mul hκ.le,
      inv_mul_cancel₀ hγ, Real.rpow_one]
  change ∫ ρ in Set.Ioi (0 : ℝ), (ρ : ℂ) ^ (s - 1) • ((ρ : ℂ) ^ β * ϕ (κ * ρ ^ γ)) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  change mellin (fun ρ : ℝ ↦ (ρ : ℂ) ^ β • ϕ ((a * ρ) ^ γ)) s = _
  rw [mellin_cpow_smul, mellin_comp_mul_left (fun u : ℝ ↦ ϕ (u ^ γ)) (s + β) ha,
    mellin_comp_rpow ϕ (s + β) γ, Complex.real_smul, smul_eq_mul]
  have hapow : (a : ℂ) ^ (-(s + β)) = (κ : ℂ) ^ (-(s + β) / (γ : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne'),
      ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hκ.le]
    congr 1; dsimp [a]; rw [Real.log_rpow hκ, Complex.ofReal_mul, Complex.ofReal_inv]; ring
  rw [hapow]; ring

/-- Mellin convergence of the Euler exponential profile $\rho \mapsto e^{-\rho}$ for
$\mathrm{Re}(s) > 0$. -/
theorem mellinConvergent_exp_neg {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun ρ : ℝ ↦ (Real.exp (-ρ) : ℂ)) s :=
  (Complex.GammaIntegral_convergent hs).congr_fun
    (fun ρ _ ↦ by dsimp only [smul_eq_mul]; ring) measurableSet_Ioi

/-- Euler's Gamma integral expressed as the Mellin transform $\mathcal{M}\{e^{-\rho}\}(s) =
\Gamma(s)$ for $\mathrm{Re}(s) > 0$. -/
theorem mellin_exp_neg {s : ℂ} (hs : 0 < s.re) :
    mellin (fun ρ : ℝ ↦ (Real.exp (-ρ) : ℂ)) s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by dsimp only [smul_eq_mul]; ring

/-- Mellin convergence of `mellinExpProfile α` across the left half-plane $\mathrm{Re}(s) < 0$ for
$\alpha > 0$. -/
theorem mellinConvergent_mellinExpProfile {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : s.re < 0) :
    MellinConvergent (mellinExpProfile α) s := by
  have hre : 0 < (s / ((-α : ℝ) : ℂ)).re := by
    rw [show s / ((-α : ℝ) : ℂ) = ((-α⁻¹ : ℝ) : ℂ) * s by
      push_cast; field_simp [hα.ne'], Complex.re_ofReal_mul]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hα)) hs
  exact ((MellinConvergent.comp_rpow (neg_ne_zero.mpr hα.ne')).mpr
    (mellinConvergent_exp_neg hre)).congr_fun
    (fun ρ hρ ↦ (congrArg _ (mellinExpProfile_of_pos α hρ)).symm) measurableSet_Ioi

/-- Explicit Mellin transform $\mathcal{M}\{e^{-\rho^{-\alpha}}\}(s) = \frac{1}{\alpha}
\Gamma(-s / \alpha)$ for $\alpha > 0$ and $\mathrm{Re}(s) < 0$. -/
theorem mellin_mellinExpProfile {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : s.re < 0) :
    mellin (mellinExpProfile α) s = (1 / (α : ℂ)) * Complex.Gamma (-s / (α : ℂ)) := by
  have hcongr : mellin (mellinExpProfile α) s =
      mellin (fun ρ : ℝ ↦ (Real.exp (-(ρ ^ (-α))) : ℂ)) s :=
    setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ by rw [mellinExpProfile_of_pos α hρ]
  have hs' : s / ((-α : ℝ) : ℂ) = -s / (α : ℂ) := by push_cast; ring
  have hre : 0 < (-s / (α : ℂ)).re := by
    rw [show -s / (α : ℂ) = ((-α⁻¹ : ℝ) : ℂ) * s by
      push_cast; field_simp [hα.ne'], Complex.re_ofReal_mul]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hα)) hs
  rw [hcongr, mellin_comp_rpow (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s (-α),
    abs_neg, abs_of_pos hα, Complex.real_smul, hs', mellin_exp_neg hre]
  push_cast; ring

private theorem besselProfile_integrand_eq {n : ℕ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ : ℂ) ^ (s - 1) • mellinBesselProfile n ρ =
      (ρ : ℂ) ^ ((n : ℂ) / 2 + s) * (Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℂ) := by
  rw [mellinBesselProfile_of_pos n hρ, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow hρ.le, ← mul_assoc,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hρ.ne')]
  congr 2; push_cast; ring

/-- Lebesgue Mellin convergence of `mellinBesselProfile n` ($n \ge 2$) on the open strip
$-n < \mathrm{Re}(s) < -(n + 1)/2$. -/
theorem mellinConvergent_mellinBesselProfile {n : ℕ} (_hn : 2 ≤ n) {s : ℂ}
    (hlo : -(n : ℝ) < s.re) (hhi : s.re < -(((n : ℝ) + 1) / 2)) :
    MellinConvergent (mellinBesselProfile n) s := by
  have hlo' : -((n : ℝ) / 2 - 1) - 1 < ((n : ℂ) / 2 + s).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]; linarith
  have hhi' : ((n : ℂ) / 2 + s).re < -(1 / 2 : ℝ) := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]; linarith
  exact (Complex.integrableOn_cpow_mul_besselJ_Ioi hlo' hhi').congr_fun
    (fun ρ hρ ↦ (besselProfile_integrand_eq hρ).symm) measurableSet_Ioi

/-- Explicit Lebesgue Mellin transform of `mellinBesselProfile n` ($n \ge 2$) on the strip
$-n < \mathrm{Re}(s) < -(n + 1)/2$. -/
theorem mellin_mellinBesselProfile {n : ℕ} (_hn : 2 ≤ n) {s : ℂ}
    (hlo : -(n : ℝ) < s.re) (hhi : s.re < -(((n : ℝ) + 1) / 2)) :
    mellin (mellinBesselProfile n) s =
      (2 : ℂ) ^ (((n : ℂ) / 2) + s) * Complex.Gamma (((n : ℂ) + s) / 2) /
        Complex.Gamma (-s / 2) := by
  have hν : -1 < (n : ℝ) / 2 - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr _hn]
  have hlo' : -((n : ℝ) / 2 - 1) - 1 < ((n : ℂ) / 2 + s).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]; linarith
  have hhi' : ((n : ℂ) / 2 + s).re < -(1 / 2 : ℝ) := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]; linarith
  change ∫ ρ in Set.Ioi (0 : ℝ), (ρ : ℂ) ^ (s - 1) • mellinBesselProfile n ρ = _
  rw [setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ besselProfile_integrand_eq hρ,
    Complex.setIntegral_cpow_mul_besselJ_Ioi hν hlo' hhi']
  congr 2 <;> (congr 1; push_cast; ring)

/-- Improper Mellin transform of `mellinBesselProfile n` across all $n \ge 1$ and the full
Weber–Schafheitlin strip $-n < \mathrm{Re}(s) < (1 - n)/2$. -/
theorem tendsto_intervalMellin_mellinBesselProfile {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hlo : -(n : ℝ) < s.re) (hhi : s.re < (1 - (n : ℝ)) / 2) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) ^ (s - 1) • mellinBesselProfile n ρ)
      Filter.atTop
      (𝓝 ((2 : ℂ) ^ (((n : ℂ) / 2) + s) * Complex.Gamma (((n : ℂ) + s) / 2) /
        Complex.Gamma (-s / 2))) := by
  have hν : -1 < (n : ℝ) / 2 - 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  have hlo' : -((n : ℝ) / 2 - 1) - 1 < ((n : ℂ) / 2 + s).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]; linarith
  have hhi' : ((n : ℂ) / 2 + s).re < 1 / 2 := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]; linarith
  have hlim := Complex.tendsto_intervalIntegral_cpow_mul_besselJ hν hlo' hhi'
  have htarget : (2 : ℂ) ^ ((n : ℂ) / 2 + s) *
      Complex.Gamma ((((n : ℝ) / 2 - 1 : ℝ) + ((n : ℂ) / 2 + s) + 1) / 2) /
      Complex.Gamma ((((n : ℝ) / 2 - 1 : ℝ) - ((n : ℂ) / 2 + s) + 1) / 2) =
      (2 : ℂ) ^ (((n : ℂ) / 2) + s) * Complex.Gamma (((n : ℂ) + s) / 2) /
        Complex.Gamma (-s / 2) := by
    congr 2 <;> (congr 1; push_cast; ring)
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
  exact setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ (besselProfile_integrand_eq hρ.1).symm

/-- Normalized Gamma ratio $\frac{\Gamma((n + s)/2)\,\Gamma(-s/\alpha)}{\Gamma(-s/2)}$ governing
the Mellin–Barnes contour integral of $K_{\alpha,n}(x, \tau)$. -/
noncomputable def levyMellinBarnesIntegrand (α : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma (((n : ℂ) + s) / 2) * Complex.Gamma (-s / (α : ℂ)) / Complex.Gamma (-s / 2)

theorem levyMellinBarnesIntegrand_def (α : ℝ) (n : ℕ) :
    levyMellinBarnesIntegrand α n = fun s : ℂ ↦
      Complex.Gamma (((n : ℂ) + s) / 2) * Complex.Gamma (-s / (α : ℂ)) /
        Complex.Gamma (-s / 2) := by rfl

@[simp] theorem levyMellinBarnesIntegrand_apply (α : ℝ) (n : ℕ) (s : ℂ) :
    levyMellinBarnesIntegrand α n s =
      Complex.Gamma (((n : ℂ) + s) / 2) * Complex.Gamma (-s / (α : ℂ)) /
        Complex.Gamma (-s / 2) := by rfl

private theorem levyKernel_profile_eq_mellinMulConv {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    levyKernel α n x (((‖x‖ / r) ^ α : ℝ) : ℂ) =
      ((((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖x‖ ^ n)⁻¹ : ℝ) : ℂ) *
        MeasureTheory.mellinMulConv (mellinExpProfile α) (mellinBesselProfile n) r := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [levyKernel_ofReal_eq_mellinMulConv hα hn hx (Real.rpow_pos_of_pos (div_pos hx_pos hr) _)]
  congr 2
  rw [← Real.rpow_mul (div_nonneg hx_pos.le hr.le), mul_neg, mul_inv_cancel₀ hα.ne',
    Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hx_pos.ne']

/-- Mellin transform of the normalized radial kernel profile for $n \ge 2$ on the multiplicative
Mellin convolution strip $-n < \mathrm{Re}(s) < -(n + 1)/2$. -/
theorem mellin_levyKernel_profile_of_two_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {s : ℂ}
    (hlo : -(n : ℝ) < s.re) (hhi : s.re < -(((n : ℝ) + 1) / 2)) :
    mellin (fun r : ℝ ↦ if 0 < r then levyKernel α n x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0) s =
      ((2 : ℂ) ^ s / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        (Complex.Gamma (((n : ℂ) + s) / 2) * Complex.Gamma (-s / (α : ℂ)) /
          Complex.Gamma (-s / 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hs_neg : s.re < 0 := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hn]
  have hcongr : mellin
      (fun r : ℝ ↦ if 0 < r then levyKernel α n x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0) s =
      mellin (fun r : ℝ ↦ ((((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖x‖ ^ n)⁻¹ : ℝ) : ℂ) •
        MeasureTheory.mellinMulConv (mellinExpProfile α) (mellinBesselProfile n) r) s :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      simp only [smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hr) h,
        levyKernel_profile_eq_mellinMulConv hα hn1 hx hr]
  rw [hcongr, mellin_const_smul,
    MeasureTheory.mellin_mellinMulConv (mellinConvergent_mellinExpProfile hα hs_neg)
      (mellinConvergent_mellinBesselProfile hn hlo hhi),
    mellin_mellinExpProfile hα hs_neg, mellin_mellinBesselProfile hn hlo hhi, smul_eq_mul]
  have h2pi_split : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
      (2 : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) := by
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le, Complex.ofReal_mul,
      Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have h2_ne : (2 : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hpi_ne : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have hx_ne : (‖x‖ : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [Complex.ofReal_inv, Complex.ofReal_mul, h2pi_split, Complex.ofReal_pow,
    Complex.cpow_add _ _ two_ne_zero]
  field_simp [h2_ne, hpi_ne, hx_ne, hα_ne]

private theorem abs_pi_div_two_mul_abs_im_sub_im_mul_arg_le {z : ℂ} (hz : 0 < z.re) :
    |Real.pi / 2 * |z.im| - z.im * z.arg| ≤ Real.pi / 2 * z.re := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg_lt : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have him_arg : z.im * z.arg = |z.im| * |z.arg| := by
    rcases lt_or_ge z.im 0 with him | him
    · rw [abs_of_neg him, abs_of_neg (Complex.arg_neg_iff.mpr him), neg_mul_neg]
    · rw [abs_of_nonneg him, abs_of_nonneg (Complex.arg_nonneg_iff.mpr him)]
  rw [him_arg, show Real.pi / 2 * |z.im| - |z.im| * |z.arg| =
      |z.im| * (Real.pi / 2 - |z.arg|) by ring,
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (by linarith))]
  by_cases him0 : z.im = 0
  · simp [him0, mul_nonneg (half_pos Real.pi_pos).le hz.le]
  · have him_pos : 0 < |z.im| := abs_pos.mpr him0
    let φ : ℝ := Real.pi / 2 - |z.arg|
    have hjordan := Real.mul_le_sin (x := φ) (by dsimp [φ]; linarith)
      (by dsimp [φ]; linarith [abs_nonneg z.arg])
    rw [show Real.sin φ = z.re / ‖z‖ by
      dsimp [φ]; rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hz_ne]] at hjordan
    have hle : 2 / Real.pi * φ ≤ z.re / |z.im| :=
      hjordan.trans (div_le_div_of_nonneg_left hz.le him_pos (Complex.abs_im_le_norm z))
    calc |z.im| * φ
        = (Real.pi / 2 * |z.im|) * (2 / Real.pi * φ) := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2 * |z.im|) * (z.re / |z.im|) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (half_pos Real.pi_pos).le him_pos.le)
      _ = Real.pi / 2 * z.re := by field_simp [him_pos.ne']

private theorem abs_log_norm_Gamma_sub_im_stirling_le {z : ℂ} {U : ℝ}
    (hz_pos : 0 < z.re) (hz_hi : z.re ≤ U) (him : 1 ≤ |z.im|) :
    |Real.log ‖Complex.Gamma z‖ -
        ((z.re - 1 / 2) * Real.log |z.im| - Real.pi / 2 * |z.im|)| ≤
      2 + (U + 1 / 2) * Real.log (1 + U) + Real.pi / 2 * U + U + |Real.log (2 * Real.pi) / 2| := by
  have hU_pos : 0 < U := hz_pos.trans_le hz_hi
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := z) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg hz_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hnorm_ge : 1 ≤ ‖z‖ := him.trans (Complex.abs_im_le_norm z)
  have herr : 2 / ‖z‖ ≤ 2 :=
    div_le_of_le_mul₀ (zero_lt_one.trans_le hnorm_ge).le zero_le_two (by linarith)
  have hnorm_upper : ‖z‖ ≤ (1 + U) * |z.im| := by
    have h := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
    rw [Complex.re_add_im, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h
    nlinarith
  have hlog_ge : 0 ≤ Real.log ‖z‖ - Real.log |z.im| :=
    sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le him) (Complex.abs_im_le_norm z))
  have hlog_le : Real.log ‖z‖ - Real.log |z.im| ≤ Real.log (1 + U) := by
    have hlog_prod := Real.log_le_log (zero_lt_one.trans_le hnorm_ge) hnorm_upper
    rw [Real.log_mul (by positivity) (zero_lt_one.trans_le him).ne'] at hlog_prod; linarith
  have hprod_abs : |(z.re - 1 / 2) * (Real.log ‖z‖ - Real.log (|z.im|))| ≤
      (U + 1 / 2) * Real.log (1 + U) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + U)], hlog_le⟩)
      (abs_nonneg _) (by positivity)
  have harg_err := (abs_pi_div_two_mul_abs_im_sub_im_mul_arg_le hz_pos).trans
    (mul_le_mul_of_nonneg_left hz_hi (by positivity))
  have hre_err : |-z.re| ≤ U := by rw [abs_neg, abs_of_pos hz_pos]; exact hz_hi
  rw [show Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log |z.im| - Real.pi / 2 * |z.im|) =
      (Real.log ‖Complex.Gamma z‖ -
        ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)) +
      (z.re - 1 / 2) * (Real.log ‖z‖ - Real.log |z.im|) +
      (Real.pi / 2 * |z.im| - z.im * z.arg) + (-z.re) + Real.log (2 * Real.pi) / 2 by ring]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hst.trans herr) hprod_abs))
        harg_err))
      hre_err))
    le_rfl)

private theorem differentiableOn_levyMellinBarnesIntegrand (α : ℝ) (hα : 0 < α) (n : ℕ) :
    DifferentiableOn ℂ (levyMellinBarnesIntegrand α n) {s : ℂ | -(n : ℝ) < s.re ∧ s.re < 0} := by
  rw [levyMellinBarnesIntegrand_def]
  intro s ⟨hlo, hhi⟩
  have hre1 : 0 < (((n : ℂ) + s) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]; linarith
  have hre2 : 0 < (-s / (α : ℂ)).re := by
    rw [show -s / (α : ℂ) = ((-α⁻¹ : ℝ) : ℂ) * s by push_cast; field_simp [hα.ne'],
      Complex.re_ofReal_mul]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hα)) hhi
  have hre3 : 0 < (-s / 2).re := by simp only [Complex.div_ofNat_re, Complex.neg_re]; linarith
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (((n : ℂ) + z) / 2)) s :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      rw [hm] at hre1; simp at hre1; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      ((differentiableAt_id.const_add (n : ℂ)).div_const 2)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (-z / (α : ℂ))) s :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      rw [hm] at hre2; simp at hre2; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      (differentiableAt_id.neg.div_const (α : ℂ))
  have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (-z / 2)) s :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      rw [hm] at hre3; simp at hre3; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      (differentiableAt_id.neg.div_const 2)
  exact ((hd1.mul hd2).div hd3 (Complex.Gamma_ne_zero_of_re_pos hre3)).differentiableWithinAt

private theorem exists_norm_levyMellinBarnesIntegrand_le_exp {α : ℝ} (hα : 0 < α) {n : ℕ}
    {σ₁ σ₂ θ₀ : ℝ} (hσ₁ : -(n : ℝ) < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < 0)
    (hθ₀ : θ₀ < Real.pi / (2 * α)) :
    ∃ M : ℝ, 0 < M ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ γ : ℝ,
      ‖levyMellinBarnesIntegrand α n ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-θ₀ * |γ|) := by
  set U : ℝ := max ((n : ℝ) + |σ₂|) (max (|σ₁| / α) |σ₁|) + 1 with hU_def
  set Cg : ℝ :=
    2 + (U + 1 / 2) * Real.log (1 + U) + Real.pi / 2 * U + U + |Real.log (2 * Real.pi) / 2|
    with hCg_def
  set B : ℝ := (n : ℝ) + |σ₁| + |σ₂| + |σ₁| / α + 2 with hB_def
  have hB_pos : 0 < B := by positivity
  set η : ℝ := Real.pi / (2 * α) - θ₀ with hη_def
  have hη_pos : 0 < η := sub_pos.mpr hθ₀
  set T : ℝ := max (max 2 (2 * α)) (2 * B / η + 1)
  have hT_ge2 : 2 ≤ T := le_trans (le_max_left 2 (2 * α)) (le_max_left _ _)
  have hT_ge2α : 2 * α ≤ T := le_trans (le_max_right 2 (2 * α)) (le_max_left _ _)
  have hcont_box : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖levyMellinBarnesIntegrand α n ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
        Real.exp (θ₀ * |p.2|))
      (Icc σ₁ σ₂ ×ˢ Icc (-T) T) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
        (Icc σ₁ σ₂ ×ˢ Icc (-T) T) {s : ℂ | -(n : ℝ) < s.re ∧ s.re < 0} := by
      rintro ⟨σ, γ⟩ ⟨⟨h1, h2⟩, _⟩
      exact ⟨by simpa using hσ₁.trans_le h1, by simpa using h2.trans_lt hσ₂⟩
    exact (((differentiableOn_levyMellinBarnesIntegrand α hα n).continuousOn.comp
      hmap.continuousOn hmaps).norm).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_abs.comp continuous_snd))).continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_box
  set C_const : ℝ :=
    3 * Cg + B * (|Real.log 2| + |Real.log α|) + B * Real.log (B / η + 1) with hC_def
  set M : ℝ := max (max M₁ 1) (Real.exp C_const)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right M₁ 1) (le_max_left _ _))
  refine ⟨M, hM_pos, fun σ hσ γ ↦ ?_⟩
  have habs_σ₁ : |σ₁| = -σ₁ := abs_of_neg (hσ₁₂.trans_lt hσ₂)
  by_cases hγT : |γ| ≤ T
  · have hb := hM₁ (σ, γ) ⟨hσ, abs_le.mp hγT⟩
    dsimp only at hb
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] at hb
    calc ‖levyMellinBarnesIntegrand α n ((σ : ℂ) + (γ : ℂ) * Complex.I)‖
        = (‖levyMellinBarnesIntegrand α n ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ *
            Real.exp (θ₀ * |γ|)) * Real.exp (-θ₀ * |γ|) := by
          rw [mul_assoc, ← Real.exp_add, show θ₀ * |γ| + -θ₀ * |γ| = 0 by ring, Real.exp_zero,
            mul_one]
      _ ≤ M * Real.exp (-θ₀ * |γ|) :=
          mul_le_mul_of_nonneg_right
            (hb.trans (le_trans (le_max_left M₁ 1) (le_max_left _ _))) (Real.exp_nonneg _)
  · push Not at hγT
    have hγ_ge2 : 2 ≤ |γ| := hT_ge2.trans hγT.le
    have hγ_pos : 0 < |γ| := by linarith
    set s : ℂ := (σ : ℂ) + (γ : ℂ) * Complex.I
    set z₁ : ℂ := ((n : ℂ) + s) / 2
    set z₂ : ℂ := -s / (α : ℂ)
    set z₃ : ℂ := -s / 2
    have hz₁_re : z₁.re = ((n : ℝ) + σ) / 2 := by simp [z₁, s]
    have hz₁_im : z₁.im = γ / 2 := by simp [z₁, s]
    have hz₂_eq : z₂ = ((-α⁻¹ : ℝ) : ℂ) * s := by dsimp [z₂]; push_cast; field_simp [hα.ne']
    have hz₂_re : z₂.re = -σ / α := by rw [hz₂_eq, Complex.re_ofReal_mul]; simp [s]; ring
    have hz₂_im : z₂.im = -γ / α := by rw [hz₂_eq, Complex.im_ofReal_mul]; simp [s]; ring
    have hz₃_re : z₃.re = -σ / 2 := by simp [z₃, s]
    have hz₃_im : z₃.im = -γ / 2 := by simp [z₃, s]
    have hz₁_pos : 0 < z₁.re := by rw [hz₁_re]; linarith [hσ.1]
    have hz₂_pos : 0 < z₂.re := by rw [hz₂_re]; exact div_pos (by linarith [hσ.2]) hα
    have hz₃_pos : 0 < z₃.re := by rw [hz₃_re]; linarith [hσ.2]
    have hz₁_U : z₁.re ≤ U := by
      rw [hz₁_re, hU_def]
      linarith [hσ.2, le_abs_self σ₂,
        le_max_left ((n : ℝ) + |σ₂|) (max (|σ₁| / α) |σ₁|)]
    have hz₂_U : z₂.re ≤ U := by
      rw [hz₂_re, hU_def]
      have hle : -σ / α ≤ |σ₁| / α :=
        div_le_div_of_nonneg_right (by linarith [hσ.1, habs_σ₁]) hα.le
      linarith [hle, le_trans (le_max_left (|σ₁| / α) |σ₁|)
        (le_max_right ((n : ℝ) + |σ₂|) (max (|σ₁| / α) |σ₁|))]
    have hz₃_U : z₃.re ≤ U := by
      rw [hz₃_re, hU_def]
      linarith [hσ.1, habs_σ₁, le_trans (le_max_right (|σ₁| / α) |σ₁|)
        (le_max_right ((n : ℝ) + |σ₂|) (max (|σ₁| / α) |σ₁|))]
    have him1 : 1 ≤ |z₁.im| := by rw [hz₁_im, abs_div, abs_two]; linarith
    have him2 : 1 ≤ |z₂.im| := by
      rw [hz₂_im, abs_div, abs_neg, abs_of_pos hα]
      exact (le_div_iff₀ hα).mpr (by linarith [hT_ge2α.trans hγT.le])
    have him3 : 1 ≤ |z₃.im| := by rw [hz₃_im, abs_div, abs_neg, abs_two]; linarith
    have hst1 := abs_log_norm_Gamma_sub_im_stirling_le hz₁_pos hz₁_U him1
    have hst2 := abs_log_norm_Gamma_sub_im_stirling_le hz₂_pos hz₂_U him2
    have hst3 := abs_log_norm_Gamma_sub_im_stirling_le hz₃_pos hz₃_U him3
    rw [← hCg_def] at hst1 hst2 hst3
    have hG1_pos : 0 < ‖Complex.Gamma z₁‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz₁_pos)
    have hG2_pos : 0 < ‖Complex.Gamma z₂‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz₂_pos)
    have hG3_pos : 0 < ‖Complex.Gamma z₃‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz₃_pos)
    have hnorm_eq : ‖levyMellinBarnesIntegrand α n s‖ =
        ‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ / ‖Complex.Gamma z₃‖ := by
      rw [levyMellinBarnesIntegrand_apply, norm_div, norm_mul]
    have hlog_tot : Real.log ‖levyMellinBarnesIntegrand α n s‖ =
        Real.log ‖Complex.Gamma z₁‖ + Real.log ‖Complex.Gamma z₂‖ -
          Real.log ‖Complex.Gamma z₃‖ := by
      rw [hnorm_eq, Real.log_div (mul_pos hG1_pos hG2_pos).ne' hG3_pos.ne',
        Real.log_mul hG1_pos.ne' hG2_pos.ne']
    have habs_z1 : |z₁.im| = |γ| / 2 := by rw [hz₁_im, abs_div, abs_two]
    have habs_z2 : |z₂.im| = |γ| / α := by rw [hz₂_im, abs_div, abs_neg, abs_of_pos hα]
    have habs_z3 : |z₃.im| = |γ| / 2 := by rw [hz₃_im, abs_div, abs_neg, abs_two]
    have hcomb_st : Real.log ‖levyMellinBarnesIntegrand α n s‖ ≤
        ((z₁.re - 1 / 2) * Real.log |z₁.im| + (z₂.re - 1 / 2) * Real.log |z₂.im| -
          (z₃.re - 1 / 2) * Real.log |z₃.im|) -
        Real.pi / 2 * |z₁.im| - Real.pi / 2 * |z₂.im| + Real.pi / 2 * |z₃.im| + 3 * Cg := by
      linarith [hlog_tot, (abs_le.mp hst1).2, (abs_le.mp hst2).2, (abs_le.mp hst3).1]
    have hcoef_le : |z₁.re - 1 / 2| + |z₂.re - 1 / 2| + |z₃.re - 1 / 2| ≤ B := by
      rw [hz₁_re, hz₂_re, hz₃_re, hB_def]
      have h1 : |((n : ℝ) + σ) / 2 - 1 / 2| ≤ (n : ℝ) / 2 + |σ| / 2 + 1 / 2 := by
        rw [show ((n : ℝ) + σ) / 2 - 1 / 2 = ((n : ℝ) / 2 + σ / 2) - 1 / 2 by ring]
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
        · rw [abs_of_nonneg (a := (n : ℝ) / 2) (by positivity), abs_div, abs_two]
        · rw [abs_of_nonneg (a := (1 / 2 : ℝ)) (by norm_num)]
      have h2 : |-σ / α - 1 / 2| ≤ |σ₁| / α + 1 / 2 := by
        have hle : -σ / α ≤ |σ₁| / α :=
          div_le_div_of_nonneg_right (by linarith [hσ.1, habs_σ₁]) hα.le
        exact abs_le.mpr ⟨by linarith [div_pos (by linarith [hσ.2] : 0 < -σ) hα], by linarith⟩
      have h3 : |-σ / 2 - 1 / 2| ≤ |σ| / 2 + 1 / 2 := (abs_sub _ _).trans_eq (by
        rw [abs_div, abs_neg, abs_two, abs_of_nonneg (a := (1 / 2 : ℝ)) (by norm_num)])
      have hσ_abs : |σ| ≤ |σ₁| + |σ₂| :=
        abs_le.mpr ⟨by linarith [hσ.1, neg_abs_le σ₁, abs_nonneg σ₂],
          by linarith [hσ.2, le_abs_self σ₂, abs_nonneg σ₁]⟩
      linarith
    have hpoly_part :
        (z₁.re - 1 / 2) * Real.log |z₁.im| + (z₂.re - 1 / 2) * Real.log |z₂.im| -
          (z₃.re - 1 / 2) * Real.log |z₃.im| ≤
        B * Real.log |γ| + B * (|Real.log 2| + |Real.log α|) := by
      rw [habs_z1, habs_z2, habs_z3, Real.log_div hγ_pos.ne' two_ne_zero,
        Real.log_div hγ_pos.ne' hα.ne',
        show (z₁.re - 1 / 2) * (Real.log |γ| - Real.log 2) +
            (z₂.re - 1 / 2) * (Real.log |γ| - Real.log α) -
            (z₃.re - 1 / 2) * (Real.log |γ| - Real.log 2) =
            (z₁.re - 1 / 2 + (z₂.re - 1 / 2) - (z₃.re - 1 / 2)) * Real.log |γ| +
              (-(z₁.re - 1 / 2) + (z₃.re - 1 / 2)) * Real.log 2 -
              (z₂.re - 1 / 2) * Real.log α by ring]
      have ht1 : (z₁.re - 1 / 2 + (z₂.re - 1 / 2) - (z₃.re - 1 / 2)) * Real.log |γ| ≤
          B * Real.log |γ| := mul_le_mul_of_nonneg_right (by
            linarith [le_abs_self (z₁.re - 1 / 2), le_abs_self (z₂.re - 1 / 2),
              neg_le_abs (z₃.re - 1 / 2), hcoef_le]) (Real.log_nonneg (by linarith))
      have hb13 : |z₁.re - 1 / 2| + |z₃.re - 1 / 2| ≤ B := by
        linarith [abs_nonneg (z₂.re - 1 / 2), hcoef_le]
      have hb2 : |z₂.re - 1 / 2| ≤ B := by
        linarith [abs_nonneg (z₁.re - 1 / 2), abs_nonneg (z₃.re - 1 / 2), hcoef_le]
      have ht2 : (-(z₁.re - 1 / 2) + (z₃.re - 1 / 2)) * Real.log 2 -
          (z₂.re - 1 / 2) * Real.log α ≤ B * (|Real.log 2| + |Real.log α|) := by
        calc (-(z₁.re - 1 / 2) + (z₃.re - 1 / 2)) * Real.log 2 - (z₂.re - 1 / 2) * Real.log α
            ≤ |(-(z₁.re - 1 / 2) + (z₃.re - 1 / 2)) * Real.log 2| +
                |(z₂.re - 1 / 2) * Real.log α| := (le_abs_self _).trans (abs_sub _ _)
          _ = |-(z₁.re - 1 / 2) + (z₃.re - 1 / 2)| * |Real.log 2| +
                |z₂.re - 1 / 2| * |Real.log α| := by rw [abs_mul, abs_mul]
          _ ≤ B * |Real.log 2| + B * |Real.log α| := add_le_add
                (mul_le_mul_of_nonneg_right
                  (((abs_add_le _ _).trans_eq (by rw [abs_neg])).trans hb13) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hb2 (abs_nonneg _))
          _ = B * (|Real.log 2| + |Real.log α|) := by ring
      linarith
    have hlog_gamma_le : B * Real.log |γ| - η * |γ| ≤ B * Real.log (B / η + 1) := by
      have hc_pos : 0 < B / η + 1 := by positivity
      have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hγ_pos hc_pos)
      rw [Real.log_div hγ_pos.ne' hc_pos.ne'] at hlog_sub
      have hmul := mul_le_mul_of_nonneg_left hlog_sub hB_pos.le
      have hB_le : B / (B / η + 1) ≤ η := (div_le_iff₀ hc_pos).mpr (by
        have : η * (B / η + 1) = B + η := by field_simp [hη_pos.ne']
        linarith)
      have hterm : B * (|γ| / (B / η + 1) - 1) ≤ η * |γ| := by
        calc B * (|γ| / (B / η + 1) - 1) ≤ B * (|γ| / (B / η + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) hB_pos.le
          _ = (B / (B / η + 1)) * |γ| := by ring
          _ ≤ η * |γ| := mul_le_mul_of_nonneg_right hB_le hγ_pos.le
      linarith
    have hlog_bound : Real.log ‖levyMellinBarnesIntegrand α n s‖ ≤ C_const - θ₀ * |γ| := by
      rw [habs_z1, habs_z2, habs_z3] at hcomb_st
      have hexp_cancel :
          -(Real.pi / 2 * (|γ| / 2)) - Real.pi / 2 * (|γ| / α) +
            Real.pi / 2 * (|γ| / 2) = -η * |γ| - θ₀ * |γ| := by rw [hη_def]; ring
      rw [hC_def]
      calc Real.log ‖levyMellinBarnesIntegrand α n s‖
          ≤ ((z₁.re - 1 / 2) * Real.log (|γ| / 2) + (z₂.re - 1 / 2) * Real.log (|γ| / α) -
              (z₃.re - 1 / 2) * Real.log (|γ| / 2)) +
              (-(Real.pi / 2 * (|γ| / 2)) - Real.pi / 2 * (|γ| / α) +
                Real.pi / 2 * (|γ| / 2)) + 3 * Cg := by linarith [hcomb_st]
        _ ≤ (B * Real.log |γ| + B * (|Real.log 2| + |Real.log α|)) +
              (-η * |γ| - θ₀ * |γ|) + 3 * Cg := by
              rw [hexp_cancel, ← habs_z1, ← habs_z2, ← habs_z3] at *; linarith [hpoly_part]
        _ = (B * Real.log |γ| - η * |γ|) + 3 * Cg + B * (|Real.log 2| + |Real.log α|) -
              θ₀ * |γ| := by ring
        _ ≤ 3 * Cg + B * (|Real.log 2| + |Real.log α|) + B * Real.log (B / η + 1) -
              θ₀ * |γ| := by linarith [hlog_gamma_le]
    have hnorm_pos : 0 < ‖levyMellinBarnesIntegrand α n s‖ := by
      rw [hnorm_eq]; exact div_pos (mul_pos hG1_pos hG2_pos) hG3_pos
    calc ‖levyMellinBarnesIntegrand α n s‖
        = Real.exp (Real.log ‖levyMellinBarnesIntegrand α n s‖) := (Real.exp_log hnorm_pos).symm
      _ ≤ Real.exp (C_const - θ₀ * |γ|) := Real.exp_le_exp.mpr hlog_bound
      _ = Real.exp C_const * Real.exp (-θ₀ * |γ|) := by
          rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      _ ≤ M * Real.exp (-θ₀ * |γ|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

private theorem integrableOn_Ioi_rpow_mul_exp_neg_rpow_pos {p q b : ℝ}
    (hp : 0 < p) (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ q * Real.exp (-b * ρ ^ p)) (Ioi 0) volume := by
  by_contra hnot
  have hz : ∫ ρ in Ioi (0 : ℝ), ρ ^ q * Real.exp (-b * ρ ^ p) = 0 := integral_undef hnot
  rw [integral_rpow_mul_exp_neg_mul_rpow hp hq hb] at hz
  exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hb _) (one_div_pos.mpr hp))
    (Real.Gamma_pos_of_pos (div_pos (by linarith) hp))).ne' hz

private theorem cos_integral_eq_sin_ibp {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫ ρ in Ioi (0 : ℝ), Real.exp (-((ρ / r) ^ α)) * Real.cos ρ =
      ∫ ρ in Ioi (0 : ℝ),
        α * r ^ (-α) * ρ ^ (α - 1) * Real.exp (-((ρ / r) ^ α)) * Real.sin ρ := by
  let b : ℝ := r ^ (-α)
  have hb : 0 < b := Real.rpow_pos_of_pos hr _
  let u : ℝ → ℝ := fun ρ ↦ Real.exp (-((ρ / r) ^ α))
  let u' : ℝ → ℝ := fun ρ ↦ -(α * b * ρ ^ (α - 1) * Real.exp (-((ρ / r) ^ α)))
  have hexp_eq : ∀ {ρ : ℝ}, 0 < ρ → -((ρ / r) ^ α) = -b * ρ ^ α := fun {ρ} hρ ↦ by
    dsimp [b]
    rw [div_eq_mul_inv, Real.mul_rpow hρ.le (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le,
      Real.rpow_neg hr.le]; ring
  have hu : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivAt u (u' ρ) ρ := fun ρ hρ ↦ by
    have hd_lin : HasDerivAt (fun y : ℝ ↦ y / r) r⁻¹ ρ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id ρ).mul_const r⁻¹
    have hd_pow : HasDerivAt (fun y : ℝ ↦ (y / r) ^ α) (α * (ρ / r) ^ (α - 1) * r⁻¹) ρ := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        hd_lin.rpow_const (p := α) (Or.inl (div_pos (mem_Ioi.mp hρ) hr).ne')
    refine (hd_pow.neg.exp).congr_deriv ?_
    dsimp [u', b]
    have hpow : (ρ / r) ^ (α - 1) * r⁻¹ = r ^ (-α) * ρ ^ (α - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow (mem_Ioi.mp hρ).le (inv_nonneg.mpr hr.le),
        Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
        show ρ ^ (α - 1) * r ^ (-(α - 1)) * r⁻¹ =
          (r ^ (-(α - 1)) * r ^ (-1 : ℝ)) * ρ ^ (α - 1) by rw [Real.rpow_neg_one]; ring,
        ← Real.rpow_add hr]
      congr 2; ring
    have hmul : Real.exp (-((ρ / r) ^ α)) * -(α * (ρ / r) ^ (α - 1) * r⁻¹) =
        -(α * ((ρ / r) ^ (α - 1) * r⁻¹) * Real.exp (-((ρ / r) ^ α))) := by ring
    rw [hmul, hpow]; ring
  have huv' : IntegrableOn (u * Real.cos) (Ioi 0) := by
    have hdom := integrableOn_Ioi_rpow_mul_exp_neg_rpow_pos hα (q := 0) (by norm_num) hb
    have hmeas : AEStronglyMeasurable (u * Real.cos) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_exp.comp ((continuous_id.div_const r).rpow_const
        (fun _ ↦ Or.inr hα.le)).neg).mul Real.continuous_cos).aestronglyMeasurable
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun ρ hρ ↦ ?_))
    change ‖Real.exp (-((ρ / r) ^ α)) * Real.cos ρ‖ ≤ ρ ^ (0 : ℝ) * Real.exp (-b * ρ ^ α)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hexp_eq hρ, Real.rpow_zero,
      one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one ρ)
  have hu'v : IntegrableOn (u' * Real.sin) (Ioi 0) := by
    have hdom := (integrableOn_Ioi_rpow_mul_exp_neg_rpow_pos hα (q := α - 1)
      (by linarith) hb).const_mul (α * b)
    have hcont_u' : ContinuousOn u' (Ioi 0) := fun ρ hρ ↦
      ((((continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id
        (Or.inl (mem_Ioi.mp hρ).ne'))).mul
        (Real.continuous_exp.continuousAt.comp
          ((ContinuousAt.rpow_const (continuousAt_id.div_const r)
            (Or.inr hα.le)).neg))).neg)).continuousWithinAt
    refine hdom.mono'
      ((hcont_u'.mul Real.continuous_sin.continuousOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ρ hρ ↦ ?_))
    change ‖-(α * b * ρ ^ (α - 1) * Real.exp (-((ρ / r) ^ α))) * Real.sin ρ‖ ≤
      α * b * (ρ ^ (α - 1) * Real.exp (-b * ρ ^ α))
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul,
      abs_of_pos (mul_pos hα hb), abs_of_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hρ) _),
      abs_of_pos (Real.exp_pos _), hexp_eq hρ, mul_assoc (α * b)]
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hα.le hb.le)
        (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hρ).le _) (Real.exp_pos _).le))
      (Real.abs_sin_le_one ρ)
  have h_zero : Tendsto (u * Real.sin) (𝓝[>] 0) (𝓝 0) := by
    have hsin0 : Tendsto (fun ρ : ℝ ↦ ‖Real.sin ρ‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sin.norm.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hsin0
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    change ‖Real.exp (-((ρ / r) ^ α)) * Real.sin ρ‖ ≤ ‖Real.sin ρ‖
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr
        (by linarith [Real.rpow_nonneg (div_nonneg (mem_Ioi.mp hρ).le hr.le) α]))
  have h_infty : Tendsto (u * Real.sin) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun ρ : ℝ ↦ Real.exp (-b * ρ ^ α)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by
        have hlim : Tendsto (fun ρ : ℝ ↦ -(b * ρ ^ α)) atTop atBot :=
          Filter.tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hα).const_mul_atTop hb)
        simpa only [neg_mul] using hlim)
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    change ‖Real.exp (-((ρ / r) ^ α)) * Real.sin ρ‖ ≤ Real.exp (-b * ρ ^ α)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_eq hρ, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one ρ)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu (fun ρ _ ↦ Real.hasDerivAt_sin ρ)
    huv' hu'v h_zero h_infty
  rw [sub_zero, zero_sub, ← integral_neg] at hibp
  exact hibp.trans (setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by dsimp [u', b]; ring)

private theorem hasMellin_levyKernel_profile_one {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) {s : ℂ} (hlo : -1 < s.re) (hhi : s.re < 0) :
    HasMellin (fun r : ℝ ↦ if 0 < r then levyKernel α 1 x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0) s
      (((2 : ℂ) ^ s / ((α : ℂ) * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * (‖x‖ : ℂ) ^ 1)) *
        levyMellinBarnesIntegrand α 1 s) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let H : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ (s - 1) *
      ((α * p.1 ^ (-α) * p.2 ^ (α - 1) * Real.exp (-((p.2 / p.1) ^ α)) * Real.sin p.2 : ℝ) : ℂ)
  have hH_meas : AEStronglyMeasurable H (μ₀.prod μ₀) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    rintro ⟨r, ρ⟩ ⟨hr, hρ⟩
    exact (((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).cpow
      continuousAt_const (Complex.ofReal_mem_slitPlane.mpr (mem_Ioi.mp hr))).mul
      (Complex.continuous_ofReal.continuousAt.comp
        ((((continuousAt_const.mul
          (ContinuousAt.rpow_const continuousAt_fst (Or.inl (mem_Ioi.mp hr).ne'))).mul
          (ContinuousAt.rpow_const continuousAt_snd (Or.inl (mem_Ioi.mp hρ).ne'))).mul
          (Real.continuous_exp.continuousAt.comp
            ((ContinuousAt.rpow_const (continuousAt_snd.div continuousAt_fst (mem_Ioi.mp hr).ne')
              (Or.inr hα.le)).neg))).mul
          (Real.continuous_sin.continuousAt.comp continuousAt_snd)))).continuousWithinAt
  have hsin_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (s.re - 1) * |Real.sin ρ|) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hdom : IntegrableOn (fun ρ : ℝ ↦ ρ ^ s.re) (Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' hlo)
      have hmeas : AEStronglyMeasurable (fun ρ : ℝ ↦ ρ ^ (s.re - 1) * |Real.sin ρ|)
          (volume.restrict (Ioc 0 1)) :=
        ((ContinuousOn.rpow_const continuousOn_id
          fun ρ (hρ : ρ ∈ Ioc 0 1) ↦ Or.inl hρ.1.ne').mul
          (continuous_abs.comp Real.continuous_sin).continuousOn).aestronglyMeasurable
          measurableSet_Ioc
      refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun ρ hρ ↦ ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hρ.1.le _) (abs_nonneg _))]
      calc ρ ^ (s.re - 1) * |Real.sin ρ|
          ≤ ρ ^ (s.re - 1) * |ρ| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.rpow_nonneg hρ.1.le _)
        _ = ρ ^ s.re := by rw [abs_of_pos hρ.1, ← Real.rpow_add_one hρ.1.ne', sub_add_cancel]
    · have hdom : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (s.re - 1)) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      have hmeas : AEStronglyMeasurable (fun ρ : ℝ ↦ ρ ^ (s.re - 1) * |Real.sin ρ|)
          (volume.restrict (Ioi 1)) :=
        ((ContinuousOn.rpow_const continuousOn_id
          fun ρ (hρ : ρ ∈ Ioi 1) ↦ Or.inl (zero_lt_one.trans hρ).ne').mul
          (continuous_abs.comp Real.continuous_sin).continuousOn).aestronglyMeasurable
          measurableSet_Ioi
      refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun ρ hρ ↦ ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hρ).le _)
        (abs_nonneg _))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_lt_one.trans hρ).le _)
        (Real.abs_sin_le_one ρ)
  have hH_norm : ∀ {r ρ : ℝ}, 0 < r → 0 < ρ →
      ‖H (r, ρ)‖ = (α * ρ ^ (s.re - 2) * |Real.sin ρ|) *
        ((ρ⁻¹ * r) ^ (s.re - α - 1) * Real.exp (-((ρ⁻¹ * r) ^ (-α)))) := fun {r ρ} hr hρ ↦ by
    have hq_pos : 0 < ρ⁻¹ * r := mul_pos (inv_pos.mpr hρ) hr
    dsimp [H]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos hr _),
      abs_of_pos (Real.rpow_pos_of_pos hρ _), abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (inv_nonneg.mpr hρ.le) hr.le, Real.inv_rpow hρ.le,
      show (ρ⁻¹ * r) ^ (-α) = (ρ / r) ^ α by
        rw [Real.rpow_neg hq_pos.le, ← Real.inv_rpow hq_pos.le, mul_inv, inv_inv,
          div_eq_mul_inv, mul_comm]]
    have hpow_ρ : ρ ^ (s.re - 2) * (ρ ^ (s.re - α - 1))⁻¹ = ρ ^ (α - 1) := by
      rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]; congr 1; ring
    have hpow_r : r ^ (s.re - 1) * r ^ (-α) = r ^ (s.re - α - 1) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    calc r ^ (s.re - 1) * (α * r ^ (-α) * ρ ^ (α - 1) * Real.exp (-((ρ / r) ^ α)) * |Real.sin ρ|)
        = α * (ρ ^ (s.re - 2) * (ρ ^ (s.re - α - 1))⁻¹) * (r ^ (s.re - 1) * r ^ (-α)) *
            Real.exp (-((ρ / r) ^ α)) * |Real.sin ρ| := by rw [hpow_ρ]; ring
      _ = (α * ρ ^ (s.re - 2) * |Real.sin ρ|) *
            (((ρ ^ (s.re - α - 1))⁻¹ * r ^ (s.re - α - 1)) * Real.exp (-((ρ / r) ^ α))) := by
            rw [hpow_r]; ring
  have hH_int : Integrable H (μ₀.prod μ₀) := by
    rw [integrable_prod_iff' hH_meas]
    have hbase_int : IntegrableOn (fun w : ℝ ↦ w ^ (s.re - α - 1) * Real.exp (-(w ^ (-α))))
        (Ioi 0) volume := by
      have hre_neg : ((s.re - α : ℝ) : ℂ).re < 0 := by simp; linarith
      refine IntegrableOn.congr_fun
        (mellinConvergent_mellinExpProfile hα hre_neg).norm (fun w hw ↦ ?_) measurableSet_Ioi
      dsimp only [smul_eq_mul]
      rw [mellinExpProfile_of_pos α hw, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re,
        Complex.ofReal_re, Complex.one_re]
    refine ⟨?_, ?_⟩
    · filter_upwards [hH_meas.prodMk_right, ae_restrict_mem measurableSet_Ioi] with ρ hmeas_ρ hρ
      have hρ_pos : 0 < ρ := hρ
      have hdil := ((integrableOn_Ioi_comp_mul_left_iff
        (fun w : ℝ ↦ w ^ (s.re - α - 1) * Real.exp (-(w ^ (-α)))) 0 (inv_pos.mpr hρ_pos)).mpr
        (by simpa using hbase_int)).const_mul (α * ρ ^ (s.re - 2) * |Real.sin ρ|)
      exact (integrable_norm_iff hmeas_ρ).mp
        (IntegrableOn.congr_fun hdil (fun r hr ↦ (hH_norm hr hρ_pos).symm) measurableSet_Ioi)
    · let C₀ : ℝ := ∫ w in Ioi (0 : ℝ), w ^ (s.re - α - 1) * Real.exp (-(w ^ (-α)))
      refine IntegrableOn.congr_fun (hsin_int.const_mul (α * C₀)) (fun ρ hρ ↦ ?_)
        measurableSet_Ioi
      have hρ_pos : 0 < ρ := hρ
      dsimp only [μ₀]
      have hcomp := integral_comp_mul_left_Ioi
        (fun w : ℝ ↦ w ^ (s.re - α - 1) * Real.exp (-(w ^ (-α)))) 0 (inv_pos.mpr hρ_pos)
      rw [mul_zero, inv_inv, smul_eq_mul] at hcomp
      symm
      rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hH_norm hr hρ_pos,
        integral_const_mul, hcomp]
      change (α * ρ ^ (s.re - 2) * |Real.sin ρ|) * (ρ * C₀) =
        α * C₀ * (ρ ^ (s.re - 1) * |Real.sin ρ|)
      have hp1 : ρ ^ (s.re - 2) * ρ = ρ ^ (s.re - 1) := by
        rw [← Real.rpow_add_one hρ_pos.ne']; congr 1; ring
      calc (α * ρ ^ (s.re - 2) * |Real.sin ρ|) * (ρ * C₀)
          = α * C₀ * ((ρ ^ (s.re - 2) * ρ) * |Real.sin ρ|) := by ring
        _ = α * C₀ * (ρ ^ (s.re - 1) * |Real.sin ρ|) := by rw [hp1]
  have hK_eq_H : EqOn
      (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) •
        (if 0 < r then levyKernel α 1 x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0))
      (fun r : ℝ ↦ (((Real.pi * ‖x‖)⁻¹ : ℝ) : ℂ) * ∫ ρ in Ioi (0 : ℝ), H (r, ρ)) (Ioi 0) :=
    fun r hr ↦ by
      have hr_pos : 0 < r := hr
      have ht_pos : 0 < (‖x‖ / r) ^ α := Real.rpow_pos_of_pos (div_pos hx_pos hr_pos) _
      dsimp only [smul_eq_mul]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_pos h,
        levyKernel_one_eq_cos_integral hα hx
          (by simpa using ht_pos : 0 < (((‖x‖ / r) ^ α : ℝ) : ℂ).re)]
      have hcos_real : (∫ ρ in Ioi (0 : ℝ),
          Complex.exp (-(((‖x‖ / r) ^ α : ℝ) : ℂ) * (((ρ / ‖x‖) ^ α : ℝ) : ℂ)) *
            (Real.cos ρ : ℂ)) =
          ((∫ ρ in Ioi (0 : ℝ), Real.exp (-((ρ / r) ^ α)) * Real.cos ρ : ℝ) : ℂ) := by
        have heq_int : (∫ ρ in Ioi (0 : ℝ),
            Complex.exp (-(((‖x‖ / r) ^ α : ℝ) : ℂ) * (((ρ / ‖x‖) ^ α : ℝ) : ℂ)) *
              (Real.cos ρ : ℂ)) =
            ∫ ρ in Ioi (0 : ℝ), ((Real.exp (-((ρ / r) ^ α)) * Real.cos ρ : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
          have harg : (‖x‖ / r) ^ α * (ρ / ‖x‖) ^ α = (ρ / r) ^ α := by
            rw [← Real.mul_rpow (div_nonneg hx_pos.le hr_pos.le)
              (div_nonneg (mem_Ioi.mp hρ).le hx_pos.le)]
            congr 1; field_simp [hx_pos.ne', hr_pos.ne']
          rw [show -(((‖x‖ / r) ^ α : ℝ) : ℂ) * (((ρ / ‖x‖) ^ α : ℝ) : ℂ) =
              ((-( (‖x‖ / r) ^ α * (ρ / ‖x‖) ^ α ) : ℝ) : ℂ) by push_cast; ring,
            harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
        rw [heq_int]
        exact _root_.integral_ofReal
      rw [hcos_real, cos_integral_eq_sin_ibp hα hr_pos]
      have hsin_real : ((∫ ρ in Ioi (0 : ℝ),
          α * r ^ (-α) * ρ ^ (α - 1) * Real.exp (-((ρ / r) ^ α)) * Real.sin ρ : ℝ) : ℂ) =
          ∫ ρ in Ioi (0 : ℝ),
            ((α * r ^ (-α) * ρ ^ (α - 1) * Real.exp (-((ρ / r) ^ α)) * Real.sin ρ : ℝ) : ℂ) :=
        (_root_.integral_ofReal (μ := volume.restrict (Ioi 0))
          (f := fun ρ : ℝ ↦
            α * r ^ (-α) * ρ ^ (α - 1) * Real.exp (-((ρ / r) ^ α)) * Real.sin ρ)).symm
      rw [hsin_real, ← mul_assoc, mul_comm ((r : ℂ) ^ (s - 1)), mul_assoc, ← integral_const_mul]
  have hconv : MellinConvergent
      (fun r : ℝ ↦ if 0 < r then levyKernel α 1 x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0) s :=
    IntegrableOn.congr_fun
      (hH_int.integral_prod_left.const_mul (((Real.pi * ‖x‖)⁻¹ : ℝ) : ℂ))
      (fun r hr ↦ (hK_eq_H hr).symm) measurableSet_Ioi
  refine ⟨hconv, ?_⟩
  change ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) •
      (if 0 < r then levyKernel α 1 x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hK_eq_H, integral_const_mul]
  change (((Real.pi * ‖x‖)⁻¹ : ℝ) : ℂ) * ∫ r, (∫ ρ, H (r, ρ) ∂μ₀) ∂μ₀ = _
  rw [integral_integral_swap hH_int]
  have hinner_r : EqOn (fun ρ : ℝ ↦ ∫ r, H (r, ρ) ∂μ₀)
      (fun ρ : ℝ ↦ Complex.Gamma (1 - s / (α : ℂ)) *
        ((ρ : ℂ) ^ (s - 1) * (Real.sin ρ : ℂ))) (Ioi 0) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := hρ
    have hr_congr : EqOn (fun r : ℝ ↦ H (r, ρ))
        (fun r : ℝ ↦ ((α : ℂ) * (ρ : ℂ) ^ ((α - 1 : ℝ) : ℂ) * (Real.sin ρ : ℂ)) *
          ((r : ℂ) ^ ((s - (α : ℂ)) - 1) • mellinExpProfile α (r * ρ⁻¹))) (Ioi 0) :=
      fun r hr ↦ by
        have hr_pos : 0 < r := hr
        have hq_pos : 0 < r * ρ⁻¹ := mul_pos hr_pos (inv_pos.mpr hρ_pos)
        dsimp [H, smul_eq_mul]
        have hq_eq : (r * ρ⁻¹) ^ (-α) = (ρ / r) ^ α := by
          rw [Real.rpow_neg hq_pos.le, ← Real.inv_rpow hq_pos.le, mul_inv, inv_inv,
            div_eq_mul_inv, mul_comm]
        rw [mellinExpProfile_of_pos α hq_pos, hq_eq,
          Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_cpow hr_pos.le, Complex.ofReal_cpow hρ_pos.le]
        have hr_pow : (r : ℂ) ^ (s - 1) * (r : ℂ) ^ ((-α : ℝ) : ℂ) =
            (r : ℂ) ^ ((s - (α : ℂ)) - 1) := by
          rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
          congr 1; push_cast; ring
        calc (r : ℂ) ^ (s - 1) * ((α : ℂ) * (r : ℂ) ^ ((-α : ℝ) : ℂ) *
              (ρ : ℂ) ^ ((α - 1 : ℝ) : ℂ) * (Real.exp (-((ρ / r) ^ α)) : ℂ) * (Real.sin ρ : ℂ))
            = ((α : ℂ) * (ρ : ℂ) ^ ((α - 1 : ℝ) : ℂ) * (Real.sin ρ : ℂ)) *
                (((r : ℂ) ^ (s - 1) * (r : ℂ) ^ ((-α : ℝ) : ℂ)) *
                  (Real.exp (-((ρ / r) ^ α)) : ℂ)) := by ring
          _ = _ := by rw [hr_pow]
    dsimp only [μ₀]
    rw [setIntegral_congr_fun measurableSet_Ioi hr_congr, integral_const_mul]
    change ((α : ℂ) * (ρ : ℂ) ^ ((α - 1 : ℝ) : ℂ) * (Real.sin ρ : ℂ)) *
        mellin (fun r : ℝ ↦ mellinExpProfile α (r * ρ⁻¹)) (s - (α : ℂ)) = _
    have hsα_neg : (s - (α : ℂ)).re < 0 := by simp; linarith
    rw [mellin_comp_mul_right (mellinExpProfile α) (s - (α : ℂ)) (inv_pos.mpr hρ_pos),
      mellin_mellinExpProfile hα hsα_neg, smul_eq_mul]
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    have hinv_pow : ((ρ⁻¹ : ℝ) : ℂ) ^ (-(s - (α : ℂ))) = (ρ : ℂ) ^ (s - (α : ℂ)) := by
      have h1 : ((ρ⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hρ_pos).ne'
      rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero hρ_ne,
        ← Complex.ofReal_log (inv_nonneg.mpr hρ_pos.le), Real.log_inv,
        ← Complex.ofReal_log hρ_pos.le, Complex.ofReal_neg]
      congr 1; ring
    have hcomb_pow : (ρ : ℂ) ^ ((α - 1 : ℝ) : ℂ) * (ρ : ℂ) ^ (s - (α : ℂ)) =
        (ρ : ℂ) ^ (s - 1) := by
      rw [← Complex.cpow_add _ _ hρ_ne]; congr 1; push_cast; ring
    have hG_arg : -(s - (α : ℂ)) / (α : ℂ) = 1 - s / (α : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr hα.ne']; ring
    rw [hinv_pow, hG_arg]
    calc ((α : ℂ) * (ρ : ℂ) ^ ((α - 1 : ℝ) : ℂ) * (Real.sin ρ : ℂ)) *
          ((ρ : ℂ) ^ (s - (α : ℂ)) * (1 / (α : ℂ) * Complex.Gamma (1 - s / (α : ℂ))))
        = ((α : ℂ) * (1 / (α : ℂ))) * Complex.Gamma (1 - s / (α : ℂ)) *
            (((ρ : ℂ) ^ ((α - 1 : ℝ) : ℂ) * (ρ : ℂ) ^ (s - (α : ℂ))) * (Real.sin ρ : ℂ)) := by
          ring
      _ = Complex.Gamma (1 - s / (α : ℂ)) * ((ρ : ℂ) ^ (s - 1) * (Real.sin ρ : ℂ)) := by
          rw [mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hα.ne'), one_mul, hcomb_pow]
  dsimp only [μ₀]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_r, integral_const_mul]
  have hsin_bessel : EqOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ (s - 1) * (Real.sin ρ : ℂ))
      (fun ρ : ℝ ↦ ((√(Real.pi / 2) : ℝ) : ℂ) *
        ((ρ : ℂ) ^ (s - 1 / 2) * (Real.besselJ (1 / 2) ρ : ℂ))) (Ioi 0) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := hρ
    have hsin_eq : Real.sin ρ = √(Real.pi / 2) * (ρ ^ (1 / 2 : ℝ) * Real.besselJ (1 / 2) ρ) := by
      have hb := Real.sqrt_mul_besselJ_one_half hρ_pos
      rw [Real.sqrt_eq_rpow] at hb
      have hprod : √(Real.pi / 2) * √(2 / Real.pi) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le zero_le_two),
          div_mul_div_cancel₀ two_ne_zero, div_self Real.pi_pos.ne', Real.sqrt_one]
      calc Real.sin ρ = √(Real.pi / 2) * (√(2 / Real.pi) * Real.sin ρ) := by
            rw [← mul_assoc, hprod, one_mul]
        _ = √(Real.pi / 2) * (ρ ^ (1 / 2 : ℝ) * Real.besselJ (1 / 2) ρ) := by rw [← hb]
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    dsimp only
    rw [hsin_eq, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hρ_pos.le]
    have hpow : (ρ : ℂ) ^ (s - 1) * (ρ : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (ρ : ℂ) ^ (s - 1 / 2) := by
      rw [← Complex.cpow_add _ _ hρ_ne]; congr 1; push_cast; ring
    calc (ρ : ℂ) ^ (s - 1) *
          (((√(Real.pi / 2) : ℝ) : ℂ) * ((ρ : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
            (Real.besselJ (1 / 2) ρ : ℂ)))
        = ((√(Real.pi / 2) : ℝ) : ℂ) *
            (((ρ : ℂ) ^ (s - 1) * (ρ : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) *
              (Real.besselJ (1 / 2) ρ : ℂ)) := by ring
      _ = _ := by rw [hpow]
  have hlo_b : -(1 / 2 : ℝ) - 1 < (s - 1 / 2).re := by simp; linarith
  have hhi_b : (s - 1 / 2).re < -(1 / 2 : ℝ) := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hsin_bessel, integral_const_mul,
    Complex.setIntegral_cpow_mul_besselJ_Ioi (by norm_num : (-1 : ℝ) < 1 / 2) hlo_b hhi_b]
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hhi
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hG1 : Complex.Gamma (1 - s / (α : ℂ)) = (-s / (α : ℂ)) * Complex.Gamma (-s / (α : ℂ)) := by
    rw [show 1 - s / (α : ℂ) = (-s / (α : ℂ)) + 1 by ring,
      Complex.Gamma_add_one _ (div_ne_zero (neg_ne_zero.mpr hs_ne) hα_ne)]
  have hG2 : Complex.Gamma ((((1 / 2 : ℝ) : ℂ) - (s - 1 / 2) + 1) / 2) =
      (-s / 2) * Complex.Gamma (-s / 2) := by
    rw [show ((((1 / 2 : ℝ) : ℂ) - (s - 1 / 2) + 1) / 2) = (-s / 2) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (div_ne_zero (neg_ne_zero.mpr hs_ne) two_ne_zero)]
  have hG3 : Complex.Gamma ((((1 / 2 : ℝ) : ℂ) + (s - 1 / 2) + 1) / 2) =
      Complex.Gamma (((1 : ℂ) + s) / 2) := by congr 1; push_cast; ring
  have hsqrt_pi2 : ((√(Real.pi / 2) : ℝ) : ℂ) =
      (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * (2 : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Complex.ofReal_div, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow zero_le_two,
      div_eq_mul_inv, ← Complex.cpow_neg]
    push_cast; rfl
  have h2pow : (2 : ℂ) ^ (-(1 / 2 : ℂ)) * (2 : ℂ) ^ (s - 1 / 2) = (2 : ℂ) ^ s * 2⁻¹ := by
    rw [← Complex.cpow_add _ _ two_ne_zero, show -(1 / 2 : ℂ) + (s - 1 / 2) = s - 1 by ring,
      Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one, div_eq_mul_inv]
  have hpi_split : (Real.pi : ℂ) =
      (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      show (1 : ℂ) / 2 + (1 : ℂ) / 2 = 1 by ring, Complex.cpow_one]
  have hpi_half_ne : (Real.pi : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have hx_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hG2_ne : Complex.Gamma (-s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [levyMellinBarnesIntegrand_apply, Nat.cast_one, pow_one, hG1, hG2, hG3, hsqrt_pi2,
    Complex.ofReal_inv, Complex.ofReal_mul]
  calc ((Real.pi : ℂ) * (‖x‖ : ℂ))⁻¹ *
        ((-s / (α : ℂ) * Complex.Gamma (-s / (α : ℂ))) *
          (((Real.pi : ℂ) ^ ((1 : ℂ) / 2) * (2 : ℂ) ^ (-(1 / 2 : ℂ))) *
            ((2 : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((1 + s) / 2) /
              (-s / 2 * Complex.Gamma (-s / 2)))))
      = ((Real.pi : ℂ) ^ ((1 : ℂ) / 2) * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * (‖x‖ : ℂ))⁻¹ *
          (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * ((2 : ℂ) ^ (-(1 / 2 : ℂ)) * (2 : ℂ) ^ (s - 1 / 2)) *
          ((-s / (α : ℂ)) * Complex.Gamma ((1 + s) / 2) * Complex.Gamma (-s / (α : ℂ)) /
            ((-s / 2) * Complex.Gamma (-s / 2))) := by rw [← hpi_split]; ring
    _ = (2 : ℂ) ^ s / ((α : ℂ) * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * (‖x‖ : ℂ)) *
          (Complex.Gamma ((1 + s) / 2) * Complex.Gamma (-s / (α : ℂ)) /
            Complex.Gamma (-s / 2)) := by
          rw [h2pow]
          field_simp [hpi_half_ne, hx_ne, hs_ne, hα_ne, hG2_ne]

private theorem strip_props_scaledMellinBarnes {α : ℝ} (hα : 0 < α) {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    let Φ : ℂ → ℂ := fun s ↦
      ((2 : ℂ) ^ s / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        levyMellinBarnesIntegrand α n s
    DifferentiableOn ℂ Φ {s : ℂ | -(n : ℝ) < s.re ∧ s.re < 0} ∧
      (∀ σ ∈ Ioo (-(n : ℝ)) 0, Complex.VerticalIntegrable Φ σ) ∧
      (∀ σ₁ σ₂, -(n : ℝ) < σ₁ → σ₂ < 0 → ∀ ε > 0, ∃ T₀ : ℝ,
        ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂, ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε) := by
  intro Φ
  have hdiff : DifferentiableOn ℂ Φ {s : ℂ | -(n : ℝ) < s.re ∧ s.re < 0} :=
    ((Differentiable.differentiableOn fun s : ℂ ↦
      differentiableAt_id.const_cpow (Or.inl two_ne_zero)).div_const _).mul
      (differentiableOn_levyMellinBarnesIntegrand α hα n)
  let θ₀ : ℝ := Real.pi / (4 * α)
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_lt : θ₀ < Real.pi / (2 * α) := by
    dsimp [θ₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  let C_pre : ℝ := ‖(((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)⁻¹ : ℂ)‖
  have hC_nonneg : 0 ≤ C_pre := norm_nonneg _
  have h2pow_norm : ∀ σ γ : ℝ, ‖(2 : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ = (2 : ℝ) ^ σ :=
    fun σ γ ↦ by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos two_pos]
      simp
  refine ⟨hdiff, fun σ hσ ↦ ?_, fun σ₁ σ₂ hσ₁ hσ₂ ε hε ↦ ?_⟩
  · obtain ⟨M, _, hM⟩ := exists_norm_levyMellinBarnesIntegrand_le_exp hα hσ.1 le_rfl hσ.2 hθ₀_lt
    have hcont : Continuous (fun γ : ℝ ↦ Φ ((σ : ℂ) + (γ : ℂ) * Complex.I)) :=
      hdiff.continuousOn.comp_continuous (by fun_prop) fun γ ↦ by simp [hσ.1, hσ.2]
    have hexp_int : Integrable (fun γ : ℝ ↦ Real.exp (-θ₀ * |γ|)) volume := by
      have hIoi : IntegrableOn (fun γ : ℝ ↦ Real.exp (-θ₀ * |γ|)) (Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (a := -θ₀) (neg_lt_zero.mpr hθ₀_pos) 0).congr_fun
          (fun γ hγ ↦ by simp [abs_of_pos hγ]) measurableSet_Ioi
      have hIic : IntegrableOn (fun γ : ℝ ↦ Real.exp (-θ₀ * |γ|)) (Iic 0) volume :=
        (integrableOn_exp_mul_Iic hθ₀_pos 0).congr_fun
          (fun γ hγ ↦ by rw [abs_of_nonpos hγ, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi
    refine (hexp_int.const_mul (2 ^ σ * C_pre * M)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun γ ↦ ?_)
    dsimp [Φ, C_pre]
    rw [norm_mul, div_eq_mul_inv, norm_mul, h2pow_norm,
      show (2 : ℝ) ^ σ * ‖(((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)⁻¹ : ℂ)‖ *
        M * Real.exp (-θ₀ * |γ|) =
        (2 : ℝ) ^ σ * (‖(((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)⁻¹ : ℂ)‖ *
          (M * Real.exp (-θ₀ * |γ|))) by ring, mul_assoc ((2 : ℝ) ^ σ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hM σ ⟨le_rfl, le_rfl⟩ γ)
        (norm_nonneg (((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)⁻¹)))
      (Real.rpow_nonneg zero_le_two σ)
  · by_cases h12 : σ₁ ≤ σ₂
    · obtain ⟨M, hM_pos, hM⟩ :=
        exists_norm_levyMellinBarnesIntegrand_le_exp hα hσ₁ h12 hσ₂ hθ₀_lt
      let K : ℝ := ((2 : ℝ) ^ σ₂ * C_pre + 1) * M
      have hK_pos : 0 < K := by positivity
      refine ⟨max 0 (-Real.log (ε / K) / θ₀), fun γ hγ σ hσ ↦ ?_⟩
      have h2le : (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ σ₂ := Real.rpow_le_rpow_of_exponent_le one_le_two hσ.2
      have hbd1 : ‖Φ ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ K * Real.exp (-θ₀ * |γ|) := by
        dsimp [Φ, C_pre, K]
        rw [norm_mul, div_eq_mul_inv, norm_mul, h2pow_norm]
        calc (2 : ℝ) ^ σ * C_pre * ‖levyMellinBarnesIntegrand α n ((σ : ℂ) + (γ : ℂ) * Complex.I)‖
            ≤ ((2 : ℝ) ^ σ₂ * C_pre + 1) * (M * Real.exp (-θ₀ * |γ|)) := by
              refine mul_le_mul ?_ (hM σ hσ γ) (norm_nonneg _) (by positivity)
              linarith [mul_le_mul_of_nonneg_right h2le hC_nonneg]
          _ = ((2 : ℝ) ^ σ₂ * C_pre + 1) * M * Real.exp (-θ₀ * |γ|) := by ring
      have hlog_le : -θ₀ * |γ| ≤ Real.log (ε / K) := by
        have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hγ) hθ₀_pos.le
        rw [mul_div_cancel₀ _ hθ₀_pos.ne'] at hmul; linarith
      calc ‖Φ ((σ : ℂ) + (γ : ℂ) * Complex.I)‖
          ≤ K * Real.exp (Real.log (ε / K)) :=
            hbd1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_le) hK_pos.le)
        _ = ε := by rw [Real.exp_log (div_pos hε hK_pos), mul_div_cancel₀ _ hK_pos.ne']
    · exact ⟨0, fun _ _ σ hσ ↦ False.elim (h12 (hσ.1.trans hσ.2))⟩

private theorem mellinInv_scaled_eq_levyKernel_profile {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {c r : ℝ}
    (hc_lo : -(n : ℝ) < c) (hc_hi : c < 0) (hr : 0 < r) :
    mellinInv c
      (fun s : ℂ ↦ ((2 : ℂ) ^ s / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        levyMellinBarnesIntegrand α n s) r =
      levyKernel α n x (((‖x‖ / r) ^ α : ℝ) : ℂ) := by
  let K_prof : ℝ → ℂ := fun u ↦ if 0 < u then levyKernel α n x (((‖x‖ / u) ^ α : ℝ) : ℂ) else 0
  let Φ : ℂ → ℂ := fun s ↦
    ((2 : ℂ) ^ s / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
      levyMellinBarnesIntegrand α n s
  obtain ⟨hdiff, hint, hdecay⟩ := strip_props_scaledMellinBarnes hα (n := n) (x := x)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hK_cont : ContinuousAt K_prof r := by
    have ht_pos : 0 < (‖x‖ / r) ^ α := Real.rpow_pos_of_pos (div_pos hx_pos hr) _
    have h1 : ContinuousAt (fun s : ℝ ↦ levyKernel α n x (s : ℂ)) ((‖x‖ / r) ^ α) :=
      (hasDerivAt_levyKernel_time hα n x ht_pos).continuousAt
    have h2 : ContinuousAt (fun u : ℝ ↦ (‖x‖ / u) ^ α) r :=
      ContinuousAt.rpow_const (continuousAt_const.div continuousAt_id hr.ne') (Or.inr hα.le)
    refine (ContinuousAt.comp (g := fun s : ℝ ↦ levyKernel α n x (s : ℂ))
      (f := fun u : ℝ ↦ (‖x‖ / u) ^ α) h1 h2).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hu) h).symm
  have hex_c₀ : ∃ c₀ ∈ Ioo (-(n : ℝ)) 0,
      MellinConvergent K_prof (c₀ : ℂ) ∧
      ∀ γ : ℝ, mellin K_prof ((c₀ : ℂ) + (γ : ℂ) * Complex.I) =
        Φ ((c₀ : ℂ) + (γ : ℂ) * Complex.I) := by
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨-1 / 2, ⟨by norm_num, by norm_num⟩,
        (hasMellin_levyKernel_profile_one hα hx (s := ((-1 / 2 : ℝ) : ℂ))
          (by simp; norm_num) (by simp; norm_num)).1, fun γ ↦ ?_⟩
      simpa only [Φ, Nat.cast_one, pow_one] using (hasMellin_levyKernel_profile_one hα hx
        (s := ((-1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) (by simp; norm_num) (by simp; norm_num)).2
    · have hn2 : 2 ≤ n := by omega
      have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
      let c₀ : ℝ := -((3 * (n : ℝ) + 1) / 4)
      have hc₀_lo : -(n : ℝ) < c₀ := by dsimp [c₀]; linarith
      have hc₀_hi_conv : c₀ < -(((n : ℝ) + 1) / 2) := by dsimp [c₀]; linarith
      have hc₀_hi : c₀ < 0 := by dsimp [c₀]; linarith
      refine ⟨c₀, ⟨hc₀_lo, hc₀_hi⟩, ?_, fun γ ↦ ?_⟩
      · exact ((MellinConvergent.mellinMulConv
          (mellinConvergent_mellinExpProfile hα (s := (c₀ : ℂ)) (by simp [hc₀_hi]))
          (mellinConvergent_mellinBesselProfile hn2 (s := (c₀ : ℂ))
            (by simp [hc₀_lo]) (by simp [hc₀_hi_conv]))).const_smul
          ((((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖x‖ ^ n)⁻¹ : ℝ) : ℂ)).congr_fun
          (fun u hu ↦ by
            dsimp only [K_prof]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hu) h,
              levyKernel_profile_eq_mellinMulConv hα hn hx hu]; rfl) measurableSet_Ioi
      · exact mellin_levyKernel_profile_of_two_le hα hn2 hx
          (by simp [hc₀_lo]) (by simp [hc₀_hi_conv])
  obtain ⟨c₀, hc₀, hconv₀, hmellin_eq⟩ := hex_c₀
  have hshift := MeasureTheory.mellinInv_eq_of_differentiableOn_strip
    ⟨hc_lo, hc_hi⟩ hc₀ hr hdiff (hint c ⟨hc_lo, hc_hi⟩) (hint c₀ hc₀)
    (fun ε hε ↦ hdecay (min c c₀) (max c c₀) (lt_min hc_lo hc₀.1) (max_lt hc_hi hc₀.2) ε hε)
  have hvi_mellin : Complex.VerticalIntegrable (mellin K_prof) c₀ := by
    change Integrable (fun γ : ℝ ↦ mellin K_prof ((c₀ : ℂ) + (γ : ℂ) * Complex.I)) volume
    simp_rw [hmellin_eq]; exact hint c₀ hc₀
  rw [hshift, show mellinInv c₀ Φ r = mellinInv c₀ (mellin K_prof) r by
      simp only [mellinInv, hmellin_eq],
    mellinInv_mellin_eq c₀ K_prof hr hconv₀ hvi_mellin hK_cont]
  dsimp [K_prof]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Mellin convergence of the normalized radial kernel profile
$r \mapsto K_{\alpha,n}(x, (\|x\|/r)^\alpha)$ across the full strip $-n < \mathrm{Re}(s) < 0$ for
all $n \ge 1$, $\alpha > 0$, and $x \neq 0$. -/
theorem mellinConvergent_levyKernel_profile {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {s : ℂ}
    (hlo : -(n : ℝ) < s.re) (hhi : s.re < 0) :
    MellinConvergent
      (fun r : ℝ ↦ if 0 < r then levyKernel α n x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0) s := by
  obtain ⟨hdiff, hint, hdecay⟩ := strip_props_scaledMellinBarnes hα (n := n) (x := x)
  have hc : (-1 / 2 : ℝ) ∈ Ioo (-(n : ℝ)) 0 :=
    ⟨by linarith [Nat.one_le_cast (α := ℝ).mpr hn], by norm_num⟩
  refine (MeasureTheory.mellinConvergent_mellinInv_of_strip hc hlo hhi hdiff hint hdecay).congr_fun
    (fun r hr ↦ by dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hr) h,
      mellinInv_scaled_eq_levyKernel_profile hα hn hx hc.1 hc.2 hr]) measurableSet_Ioi

/-- Explicit Mellin transform of the normalized radial kernel profile
$r \mapsto K_{\alpha,n}(x, (\|x\|/r)^\alpha)$ across the full strip $-n < \mathrm{Re}(s) < 0$ for
all $n \ge 1$, $\alpha > 0$, and $x \neq 0$. -/
theorem mellin_levyKernel_profile {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {s : ℂ}
    (hlo : -(n : ℝ) < s.re) (hhi : s.re < 0) :
    mellin (fun r : ℝ ↦ if 0 < r then levyKernel α n x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0) s =
      ((2 : ℂ) ^ s / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        (Complex.Gamma (((n : ℂ) + s) / 2) * Complex.Gamma (-s / (α : ℂ)) /
          Complex.Gamma (-s / 2)) := by
  obtain ⟨hdiff, hint, hdecay⟩ := strip_props_scaledMellinBarnes hα (n := n) (x := x)
  have hc : (-1 / 2 : ℝ) ∈ Ioo (-(n : ℝ)) 0 :=
    ⟨by linarith [Nat.one_le_cast (α := ℝ).mpr hn], by norm_num⟩
  have hcongr : mellin
      (fun r : ℝ ↦ if 0 < r then levyKernel α n x (((‖x‖ / r) ^ α : ℝ) : ℂ) else 0) s =
      mellin (mellinInv (-1 / 2) (fun z : ℂ ↦
        ((2 : ℂ) ^ z / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
          levyMellinBarnesIntegrand α n z)) s :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hr) h,
        mellinInv_scaled_eq_levyKernel_profile hα hn hx hc.1 hc.2 hr]
  rw [hcongr, MeasureTheory.mellin_mellinInv_eq_of_strip hc hlo hhi hdiff hint hdecay,
    levyMellinBarnesIntegrand_apply]

/-- Mellin–Barnes contour integral representation of $K_{\alpha,n}(x, t)$ for all $\alpha > 0$,
$n \ge 1$, $x \neq 0$, real time $t > 0$, and vertical abscissa $-n < c < 0$. -/
theorem levyKernel_ofReal_eq_mellinBarnes {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) {c : ℝ}
    (hc_lo : -(n : ℝ) < c) (hc_hi : c < 0) :
    levyKernel α n x (t : ℂ) =
      (1 / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        ((2 * Real.pi : ℂ)⁻¹ *
          ∫ γ : ℝ,
            levyMellinBarnesIntegrand α n ((c : ℂ) + (γ : ℂ) * Complex.I) *
              ((‖x‖ : ℂ) * (t : ℂ) ^ (-(1 / (α : ℂ))) / 2) ^
                (-((c : ℂ) + (γ : ℂ) * Complex.I))) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let r : ℝ := ‖x‖ * t ^ (-α⁻¹)
  have hr_pos : 0 < r := mul_pos hx_pos (Real.rpow_pos_of_pos ht _)
  have ht_eq : (‖x‖ / r) ^ α = t := by
    dsimp [r]; rw [div_mul_eq_div_div, div_self hx_pos.ne', one_div, ← Real.rpow_neg ht.le,
      neg_neg, ← Real.rpow_mul ht.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hinv := mellinInv_scaled_eq_levyKernel_profile hα hn hx hc_lo hc_hi hr_pos
  rw [ht_eq] at hinv
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpi_ne : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have hx_ne : (‖x‖ : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hx_pos.ne')
  have hpre_ne : (α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα_ne hpi_ne) hx_ne
  rw [← hinv, mellinInv, Complex.real_smul, show (((1 / (2 * Real.pi) : ℝ) : ℂ)) =
      (1 / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        (2 * (Real.pi : ℂ))⁻¹ *
        ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n) by
      push_cast; field_simp [hα_ne, hpi_ne, hx_ne], mul_assoc, mul_assoc]
  congr 2
  have hr_div_two : ((r / 2 : ℝ) : ℂ) = (‖x‖ : ℂ) * (t : ℂ) ^ (-(1 / (α : ℂ))) / 2 := by
    dsimp [r]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow ht.le,
      Complex.ofReal_ofNat]
    congr 2; rw [one_div, Complex.ofReal_neg, Complex.ofReal_inv]
  have harg_pow : ∀ s : ℂ, (r : ℂ) ^ (-s) * (2 : ℂ) ^ s =
      ((‖x‖ : ℂ) * (t : ℂ) ^ (-(1 / (α : ℂ))) / 2) ^ (-s) := fun s ↦ by
    rw [← hr_div_two, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      Complex.cpow_def_of_ne_zero two_ne_zero,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hr_pos).ne'),
      ← Complex.exp_add, ← Complex.ofReal_log hr_pos.le,
      ← Complex.ofReal_log (half_pos hr_pos).le,
      show Complex.log (2 : ℂ) = (Real.log 2 : ℂ) from (Complex.ofReal_log zero_le_two).symm,
      Real.log_div hr_pos.ne' two_ne_zero]
    congr 1; push_cast; ring
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  set s : ℂ := (c : ℂ) + (γ : ℂ) * Complex.I
  dsimp only [smul_eq_mul]
  calc ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n) * ((r : ℂ) ^ (-s) *
          (((2 : ℂ) ^ s / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
            levyMellinBarnesIntegrand α n s))
      = levyMellinBarnesIntegrand α n s * ((r : ℂ) ^ (-s) * (2 : ℂ) ^ s) *
          (((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n) /
            ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) := by ring
    _ = levyMellinBarnesIntegrand α n s *
          ((‖x‖ : ℂ) * (t : ℂ) ^ (-(1 / (α : ℂ))) / 2) ^ (-s) := by
          rw [div_self hpre_ne, mul_one, harg_pow s]

private theorem eqOn_rightHalfPlane_of_ofReal {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {τ : ℂ | 0 < τ.re})
    (hg : AnalyticOnNhd ℂ g {τ : ℂ | 0 < τ.re})
    (hreal : ∀ t : ℝ, 0 < t → f (t : ℂ) = g (t : ℂ)) :
    EqOn f g {τ : ℂ | 0 < τ.re} := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    let seq : ℕ → ℂ := fun k ↦ ((1 + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hlim : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.add h0)
      · intro heq
        have hre := Complex.ofReal_injective heq
        have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ :=
          inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
        linarith
    exact hlim.frequently ((Eventually.of_forall fun k : ℕ ↦
      hreal (1 + ((k : ℝ) + 1)⁻¹)
        (add_pos zero_lt_one (inv_pos.mpr (by positivity)))).frequently)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) hfreq

/-- Mellin–Barnes contour integral representation of $K_{\alpha,n}(x, \tau)$ across the open right
half-plane $\mathrm{Re}(\tau) > 0$ for $\alpha \ge 1/2$, $n \ge 1$, $x \neq 0$, and
$-n < c < 0$. -/
theorem levyKernel_eq_mellinBarnes_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {τ : ℂ} (hτ : 0 < τ.re) {c : ℝ}
    (hc_lo : -(n : ℝ) < c) (hc_hi : c < 0) :
    levyKernel α n x τ =
      (1 / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        ((2 * Real.pi : ℂ)⁻¹ *
          ∫ γ : ℝ,
            levyMellinBarnesIntegrand α n ((c : ℂ) + (γ : ℂ) * Complex.I) *
              ((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2) ^ (-((c : ℂ) + (γ : ℂ) * Complex.I))) := by
  have hα_pos : 0 < α := by linarith
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let z_map : ℂ → ℂ := fun w ↦ (‖x‖ : ℂ) * w ^ (-(1 / (α : ℂ))) / 2
  let pre : ℂ := 1 / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)
  let RHS : ℂ → ℂ := fun w ↦
    pre * ((2 * Real.pi : ℂ)⁻¹ *
      ∫ γ : ℝ, levyMellinBarnesIntegrand α n ((c : ℂ) + (γ : ℂ) * Complex.I) *
        (z_map w) ^ (-((c : ℂ) + (γ : ℂ) * Complex.I)))
  have hz_props : ∀ w : ℂ, 0 < w.re →
      z_map w ≠ 0 ∧ |(z_map w).arg| < min (Real.pi / (2 * α)) Real.pi := fun w hw ↦ by
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hw_arg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    have hφ_abs : |-α⁻¹ * w.arg| < min (Real.pi / (2 * α)) Real.pi := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hα_pos), lt_min_iff]
      refine ⟨?_, ?_⟩
      · calc α⁻¹ * |w.arg| < α⁻¹ * (Real.pi / 2) :=
              mul_lt_mul_of_pos_left hw_arg (inv_pos.mpr hα_pos)
          _ = Real.pi / (2 * α) := by ring
      · have hinv_le : α⁻¹ ≤ 2 := (inv_le_comm₀ hα_pos two_pos).mpr (by linarith)
        calc α⁻¹ * |w.arg| ≤ 2 * |w.arg| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
          _ < 2 * (Real.pi / 2) := mul_lt_mul_of_pos_left hw_arg two_pos
          _ = Real.pi := by ring
    have hφ_pi : |-α⁻¹ * w.arg| < Real.pi := hφ_abs.trans_le (min_le_right _ _)
    let R : ℝ := ‖x‖ / 2 * Real.exp (-α⁻¹ * Real.log ‖w‖)
    have hR_pos : 0 < R := by positivity
    have hz_eq : z_map w = (R : ℂ) * Complex.exp (((-α⁻¹ * w.arg : ℝ) : ℂ) * Complex.I) := by
      dsimp [z_map, R]
      rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.log_re,
        show Complex.log w * -(1 / (α : ℂ)) =
          ((-α⁻¹ * (Complex.log w).re : ℝ) : ℂ) + ((-α⁻¹ * w.arg : ℝ) : ℂ) * Complex.I by
          conv_lhs => rw [← Complex.re_add_im (Complex.log w), Complex.log_im]
          push_cast; field_simp [hα_pos.ne']; ring,
        Complex.exp_add, ← Complex.ofReal_exp]
      push_cast; ring
    have hz_ne : z_map w ≠ 0 := by
      rw [hz_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne') (Complex.exp_ne_zero _)
    have hz_arg : (z_map w).arg = -α⁻¹ * w.arg := by
      rw [hz_eq, Complex.arg_real_mul _ hR_pos, Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [(abs_lt.mp hφ_pi).1], by linarith [(abs_lt.mp hφ_pi).2]⟩
    exact ⟨hz_ne, hz_arg ▸ hφ_abs⟩
  have hRHS_eq_holo : ∀ w : ℂ, 0 < w.re →
      RHS w = pre * MeasureTheory.holomorphicMellinInv c (levyMellinBarnesIntegrand α n)
        (z_map w) := fun w hw ↦ by
    obtain ⟨hz_ne, _⟩ := hz_props w hw
    dsimp [RHS]
    rw [MeasureTheory.holomorphicMellinInv_apply, smul_eq_mul]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [Complex.cpow_def_of_ne_zero hz_ne, mul_comm (Complex.log (z_map w)), mul_comm]
  have hRHS_ana : AnalyticOnNhd ℂ RHS {w : ℂ | 0 < w.re} := by
    intro w₀ hw₀
    obtain ⟨hz₀_ne, hz₀_arg⟩ := hz_props w₀ hw₀
    let θ₀ : ℝ := (|(z_map w₀).arg| + min (Real.pi / (2 * α)) Real.pi) / 2
    have hθ₀_gt : |(z_map w₀).arg| < θ₀ := by dsimp [θ₀]; linarith
    have hθ₀_lt_min : θ₀ < min (Real.pi / (2 * α)) Real.pi := by dsimp [θ₀]; linarith
    obtain ⟨M, _, hM⟩ := exists_norm_levyMellinBarnesIntegrand_le_exp hα_pos hc_lo le_rfl hc_hi
      (hθ₀_lt_min.trans_le (min_le_left _ _))
    have hmeas : AEStronglyMeasurable
        (fun γ : ℝ ↦ levyMellinBarnesIntegrand α n ((c : ℂ) + (γ : ℂ) * Complex.I)) volume :=
      (((differentiableOn_levyMellinBarnesIntegrand α hα_pos n).continuousOn.comp_continuous
        (by fun_prop) fun γ ↦ by simp [hc_lo, hc_hi]).aestronglyMeasurable)
    have hholo_ana := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay_of_le_pi
      (hθ₀_lt_min.le.trans (min_le_right _ _)) hmeas (fun γ ↦ hM c ⟨le_rfl, le_rfl⟩ γ)
      (z_map w₀) ⟨hz₀_ne, hθ₀_gt⟩
    have hz_ana : AnalyticAt ℂ z_map w₀ :=
      (DifferentiableOn.analyticOnNhd (fun w hw ↦
        (((differentiableAt_id.cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).const_mul (‖x‖ : ℂ)).div_const
          2).differentiableWithinAt)
        (isOpen_lt continuous_const Complex.continuous_re)) w₀ hw₀
    refine ((analyticAt_const (v := pre)).mul (hholo_ana.comp hz_ana)).congr ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw₀] with w hw
    exact (hRHS_eq_holo w hw).symm
  exact eqOn_rightHalfPlane_of_ofReal (analyticOnNhd_levyKernel_tau hα_pos n x) hRHS_ana
    (fun t ht ↦ levyKernel_ofReal_eq_mellinBarnes hα_pos hn hx ht hc_lo hc_hi) hτ

/-- Mellin–Barnes contour integral representation of $K_{\alpha,n}(x, \tau)$ for $\alpha > 1$,
$n \ge 1$, $x \neq 0$, $\mathrm{Re}(\tau) > 0$, and vertical abscissa $-n < c < 0$. -/
theorem levyKernel_eq_mellinBarnes {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {τ : ℂ} (hτ : 0 < τ.re) {c : ℝ}
    (hc_lo : -(n : ℝ) < c) (hc_hi : c < 0) :
    levyKernel α n x τ =
      (1 / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        ((2 * Real.pi : ℂ)⁻¹ *
          ∫ γ : ℝ,
            levyMellinBarnesIntegrand α n ((c : ℂ) + (γ : ℂ) * Complex.I) *
              ((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2) ^ (-((c : ℂ) + (γ : ℂ) * Complex.I))) :=
  levyKernel_eq_mellinBarnes_of_half_le (by linarith) hn hx hτ hc_lo hc_hi

end Papers.arxiv_2104_01500
