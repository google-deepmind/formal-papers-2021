module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Hitting distribution of a correlated planar Brownian motion in a disk", arXiv:2109.00144
   (v1), https://arxiv.org/abs/2109.00144, DOI: https://doi.org/10.3390/math10040536. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00144.GhizzettiMap
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Complex.Poisson.Series

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Ghizzetti-Poisson Kernel and Series of Image Poisson Kernels on the Annulus

This module formalizes the second half of Section 3 (Theorem 2 and Equation 20) of Manfred Marvin
Marchione and Enzo Orsingher, *Hitting distribution of a correlated planar Brownian motion in a
disk* (`arXiv:2109.00144v3`), under standard Lean axioms.

Solving the transformed Dirichlet problem on the circular annulus
$\{(r, \theta) : q < r < 1,\; 0 \le \theta \le 2\pi\}$ with inner radius
$q = \sqrt{(a - b) / (a + b)}$, boundary condition $f(1, \theta) = h(\theta)$, even trace
$f(q, -\theta) = f(q, \theta)$, and odd radial slope
$\partial_r f(q, -\theta) = -\partial_r f(q, \theta)$ by separation of variables yields the
Ghizzetti-Poisson kernel
$$K_q(r, \theta, \tau) = \frac{1}{2\pi} + \frac{1}{\pi} \sum_{k=1}^{\infty} r^k \left(
  \frac{1 + (q/r)^{2k}}{1 + q^{2k}} \cos(k\theta)\cos(k\tau) +
  \frac{1 - (q/r)^{2k}}{1 - q^{2k}} \sin(k\theta)\sin(k\tau)\right).$$
Expanding the rational factors in powers of $q^{4k}$ expresses $K_q(r, \theta, \tau)$ as an
alternating series of classical planar Poisson kernels at reflected image points inside the disk
of radius $q$, and proves that integrating $h(\tau)$ against $K_q(r, \theta, \tau)$ solves the
annulus Dirichlet problem with continuous boundary extension up to $r = 1$.

## Main declarations

* `Papers.arxiv_2109_00144.classicalPoissonKernel`,
  `Papers.arxiv_2109_00144.classicalPoissonKernel_pos`,
  `Papers.arxiv_2109_00144.classicalPoissonKernel_eq_poissonKernel`,
  `Papers.arxiv_2109_00144.hasSum_classicalPoissonKernel`: normalized planar Poisson kernel,
  positivity, identification with `poissonKernel`, and Fourier cosine expansion.
* `Papers.arxiv_2109_00144.angular_ode_solution`,
  `Papers.arxiv_2109_00144.radial_ode_solution`,
  `Papers.arxiv_2109_00144.ghizzettiCosMode`, `Papers.arxiv_2109_00144.ghizzettiSinMode`:
  separation-of-variables ODE solutions and polar-harmonic annulus modes.
* `Papers.arxiv_2109_00144.ghizzettiKernel`,
  `Papers.arxiv_2109_00144.ghizzettiPoissonIntegral`,
  `Papers.arxiv_2109_00144.ghizzettiPoissonExt`, `Papers.arxiv_2109_00144.ghizzettiFourierA`,
  `Papers.arxiv_2109_00144.ghizzettiFourierB`,
  `Papers.arxiv_2109_00144.ghizzettiPoissonIntegral_eq_fourier_series`: Ghizzetti-Poisson series
  kernel, annulus Poisson integral, outer extension, and Fourier-mode expansion.
* `Papers.arxiv_2109_00144.ghizzettiKernel_eq_classicalPoissonKernel_series`: image-kernel
  series identity expressing `ghizzettiKernel` as a superposition of classical Poisson kernels.
* `Papers.arxiv_2109_00144.polarLaplacian_ghizzettiPoissonIntegral`,
  `Papers.arxiv_2109_00144.ghizzettiPoissonIntegral_q_neg_angle`,
  `Papers.arxiv_2109_00144.deriv_r_ghizzettiPoissonIntegral_q_neg_angle`,
  `Papers.arxiv_2109_00144.continuousOn_ghizzettiPoissonExt`,
  `Papers.arxiv_2109_00144.ghizzetti_dirichlet_solution`: polar harmonicity, inner focal
  symmetry, and continuous boundary convergence on $[q, 1] \times \mathbb{R}$.

## Source correspondence

Section 3 (Theorem 2 and Equation 20) of `MarchioneOrsingherManuscript.tex` (`arXiv:2109.00144v3`):
* Classical Poisson kernel (``): `classicalPoissonKernel` (`_pos`,
  `_zero`, `_neg_angle`, `_add_two_pi`, `_eq_poissonKernel`), `hasSum_classicalPoissonKernel`.
* Separation of variables and modes (``, ``, ``):
  `angular_ode_solution`, `radial_ode_solution`, `ghizzettiCosMode`, `ghizzettiSinMode`, and their
  `polarLaplacian_*`, `*_q*`, and `deriv_r_*_q*` boundary lemmas.
* Ghizzetti-Poisson kernel and image series (``, ``,
  ``): `ghizzettiKernelTerm` (`summable_*`, `*_one`), `ghizzettiKernel`
  (`_periodic_theta`, `_periodic_tau`, `_q_neg_angle`, `_eq_classicalPoissonKernel_series`),
  `ghizzettiFourierA`, `ghizzettiFourierB`, `ghizzettiPoissonIntegral_eq_fourier_series`.
* Annulus Dirichlet solution (``, ``,
  ``, ``, ``):
  `ghizzettiPoissonIntegral` (`_q_neg_angle`, `deriv_r_*`, `polarLaplacian_*`),
  `ghizzettiPoissonExt` (`_one`, `_periodic_theta`, `continuousOn_*`),
  `ghizzetti_dirichlet_solution`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2109_00144

/-! ### Classical Planar Poisson Kernel and Fourier Cosine Series -/

/-- Normalized classical planar Poisson kernel on the unit disk:
$P(r, \psi) = \frac{1}{2\pi} \frac{1 - r^2}{1 - 2 r \cos \psi + r^2}$. -/
noncomputable def classicalPoissonKernel (r ψ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos ψ + r ^ 2))

/-- Definitional unfolding of `classicalPoissonKernel`. -/
theorem classicalPoissonKernel_def (r ψ : ℝ) :
    classicalPoissonKernel r ψ =
      (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos ψ + r ^ 2)) := rfl

/-- At the origin $r = 0$, `classicalPoissonKernel` equals the uniform density $1 / (2\pi)$. -/
@[simp, grind =] theorem classicalPoissonKernel_zero (ψ : ℝ) :
    classicalPoissonKernel 0 ψ = 1 / (2 * Real.pi) := by simp [classicalPoissonKernel_def]

/-- Evenness of `classicalPoissonKernel` in the angular difference $\psi$. -/
@[simp, grind =] theorem classicalPoissonKernel_neg_angle (r ψ : ℝ) :
    classicalPoissonKernel r (-ψ) = classicalPoissonKernel r ψ := by
  simp [classicalPoissonKernel_def]

/-- Periodicity of `classicalPoissonKernel` by $2\pi$ in the angular variable. -/
@[simp] theorem classicalPoissonKernel_add_two_pi (r ψ : ℝ) :
    classicalPoissonKernel r (ψ + 2 * Real.pi) = classicalPoissonKernel r ψ := by
  simp [classicalPoissonKernel_def]

private lemma one_sub_two_mul_cos_add_sq_pos {r : ℝ} (hr : |r| < 1) (ψ : ℝ) :
    0 < 1 - 2 * r * Real.cos ψ + r ^ 2 := by
  have hcos : r * Real.cos ψ ≤ |r| := (le_abs_self _).trans
    ((abs_mul r (Real.cos ψ)).le.trans (mul_le_of_le_one_right (abs_nonneg r)
      (Real.abs_cos_le_one ψ)))
  nlinarith [sub_pos.mpr hr, sq_abs r]

/-- Strict positivity of `classicalPoissonKernel` inside the open unit disk $|r| < 1$. -/
theorem classicalPoissonKernel_pos {r : ℝ} (hr : |r| < 1) (ψ : ℝ) :
    0 < classicalPoissonKernel r ψ := by
  rw [classicalPoissonKernel_def]
  exact mul_pos (one_div_pos.mpr (mul_pos two_pos Real.pi_pos))
    (div_pos (by nlinarith [sq_abs r, abs_nonneg r]) (one_sub_two_mul_cos_add_sq_pos hr ψ))

/-- Identification of `classicalPoissonKernel r (θ - τ)` with `(2 * π)⁻¹ * poissonKernel`
evaluated at interior point $r e^{i\theta}$ and unit-circle point $e^{i\tau}$. -/
theorem classicalPoissonKernel_eq_poissonKernel (r θ τ : ℝ) :
    classicalPoissonKernel r (θ - τ) =
      (1 / (2 * Real.pi)) *
        poissonKernel 0 ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((τ : ℂ) * Complex.I)) := by
  rw [classicalPoissonKernel_def, poissonKernel_def]; congr 1
  have hnorm_z : ‖Complex.exp ((τ : ℂ) * Complex.I) - 0‖ ^ 2 = 1 := by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hnorm_w : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0‖ ^ 2 = r ^ 2 := by
    simp [Complex.norm_exp_ofReal_mul_I, sq_abs]
  have hden : ‖(Complex.exp ((τ : ℂ) * Complex.I) - 0) -
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0)‖ ^ 2 =
      1 - 2 * r * Real.cos (θ - τ) + r ^ 2 := by
    simp only [sub_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination Real.cos_sq_add_sin_sq τ + r ^ 2 * Real.cos_sq_add_sin_sq θ +
      2 * r * Real.cos_sub θ τ
  rw [hnorm_z, hnorm_w, hden]

/-- Fourier cosine series of `classicalPoissonKernel` for $|r| < 1$:
$P(r, \psi) - \frac{1}{2\pi} = \frac{1}{\pi} \sum_{n=0}^{\infty} r^{n+1} \cos((n+1)\psi)$. -/
theorem hasSum_classicalPoissonKernel {r : ℝ} (hr : |r| < 1) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ (1 / Real.pi) * (r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * ψ)))
      (classicalPoissonKernel r ψ - 1 / (2 * Real.pi)) := by
  let w : ℂ := (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
  have hw : ‖w - 0‖ < ‖(1 : ℂ) - 0‖ := by simpa [w, Complex.norm_exp_ofReal_mul_I] using hr
  have hs := (TauCeti.hasSum_poissonKernel hw).mul_left (1 / (2 * Real.pi))
  have hker : (1 / (2 * Real.pi)) * (poissonKernel 0 w 1 - 1) =
      classicalPoissonKernel r ψ - 1 / (2 * Real.pi) := by
    have hpk := classicalPoissonKernel_eq_poissonKernel r ψ 0
    simp only [sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hpk
    dsimp only [w]; linarith [hpk]
  rw [hker] at hs; refine hs.congr_fun fun n ↦ ?_
  have hpow : ((w - 0) / ((1 : ℂ) - 0)) ^ (n + 1) =
      ((r ^ (n + 1) : ℝ) : ℂ) * Complex.exp ((((n + 1 : ℕ) * ψ : ℝ) : ℂ) * Complex.I) := by
    simp only [sub_zero, div_one, w, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring

/-! ### Separation-of-Variables ODE Solutions and Polar Harmonic Annulus Modes -/

/-- Separation-of-variables angular ODE:
$\Theta(\theta) = A \cos(\gamma \theta) + B \sin(\gamma \theta)$ solves
$\Theta''(\theta) + \gamma^2 \Theta(\theta) = 0$. -/
theorem angular_ode_solution (A B γ θ : ℝ) :
    let Θ : ℝ → ℝ := fun φ ↦ A * Real.cos (γ * φ) + B * Real.sin (γ * φ)
    deriv (deriv Θ) θ + γ ^ 2 * Θ θ = 0 := by
  intro Θ
  have hlin := fun φ : ℝ ↦ by simpa using (hasDerivAt_id φ).const_mul γ
  have hd1 : ∀ φ : ℝ,
      HasDerivAt Θ (-A * γ * Real.sin (γ * φ) + B * γ * Real.cos (γ * φ)) φ := fun φ ↦ by
    convert ((hlin φ).cos.const_mul A).add ((hlin φ).sin.const_mul B) using 1; ring
  have hd2 : HasDerivAt (fun φ ↦ -A * γ * Real.sin (γ * φ) + B * γ * Real.cos (γ * φ))
      (-A * γ ^ 2 * Real.cos (γ * θ) - B * γ ^ 2 * Real.sin (γ * θ)) θ := by
    convert ((hlin θ).sin.const_mul (-A * γ)).add ((hlin θ).cos.const_mul (B * γ)) using 1; ring
  rw [show deriv Θ = _ from funext fun φ ↦ (hd1 φ).deriv, hd2.deriv]; dsimp [Θ]; ring

/-- Separation-of-variables Euler-Cauchy radial ODE: $R(r) = C r^{\gamma} + D r^{-\gamma}$ solves
$r^2 R''(r) + r R'(r) - \gamma^2 R(r) = 0$ for all $r > 0$. -/
theorem radial_ode_solution (C D γ : ℝ) {r : ℝ} (hr : 0 < r) :
    let R : ℝ → ℝ := fun s ↦ C * s ^ γ + D * s ^ (-γ)
    r ^ 2 * deriv (deriv R) r + r * deriv R r - γ ^ 2 * R r = 0 := by
  intro R
  have hd1 : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt R (C * (γ * s ^ (γ - 1)) + D * ((-γ) * s ^ (-γ - 1))) s := fun s (hs : 0 < s) ↦
    ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hs.ne')).const_mul C).add
      ((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hs.ne')).const_mul D)
  have hev : deriv R =ᶠ[𝓝 r] fun s ↦ C * (γ * s ^ (γ - 1)) + D * ((-γ) * s ^ (-γ - 1)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using (hd1 s hs).deriv
  have hd2 : HasDerivAt (fun s ↦ C * (γ * s ^ (γ - 1)) + D * ((-γ) * s ^ (-γ - 1)))
      (C * (γ * ((γ - 1) * r ^ (γ - 1 - 1))) +
        D * ((-γ) * ((-γ - 1) * r ^ (-γ - 1 - 1)))) r :=
    (((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hr.ne')).const_mul γ).const_mul C).add
      (((Real.hasDerivAt_rpow_const (p := -γ - 1) (Or.inl hr.ne')).const_mul (-γ)).const_mul D)
  rw [hev.deriv_eq, hd2.deriv, (hd1 r hr).deriv]; dsimp [R]
  have hrp : ∀ p : ℝ, r ^ 2 * r ^ (p - 1 - 1) = r ^ p ∧ r * r ^ (p - 1) = r ^ p := fun p ↦
    ⟨by rw [← Real.rpow_two r, ← Real.rpow_add hr]; ring_nf,
      by nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr]; ring_nf⟩
  linear_combination C * γ * (γ - 1) * (hrp γ).1 + C * γ * (hrp γ).2 +
    D * (-γ) * (-γ - 1) * (hrp (-γ)).1 + D * (-γ) * (hrp (-γ)).2

/-- Cosine polar-harmonic annulus mode $(r^k + q^{2k} / r^k) \cos(k\theta)$ satisfying even trace
and zero radial derivative on $r = q$. -/
noncomputable def ghizzettiCosMode (q : ℝ) (k : ℕ) (r θ : ℝ) : ℝ :=
  (r ^ k + q ^ (2 * k) / r ^ k) * Real.cos (k * θ)

/-- Definitional unfolding of `ghizzettiCosMode`. -/
theorem ghizzettiCosMode_def (q : ℝ) (k : ℕ) (r θ : ℝ) :
    ghizzettiCosMode q k r θ = (r ^ k + q ^ (2 * k) / r ^ k) * Real.cos (k * θ) := rfl

/-- Sine polar-harmonic annulus mode $(r^k - q^{2k} / r^k) \sin(k\theta)$ vanishing on $r = q$
with odd radial derivative. -/
noncomputable def ghizzettiSinMode (q : ℝ) (k : ℕ) (r θ : ℝ) : ℝ :=
  (r ^ k - q ^ (2 * k) / r ^ k) * Real.sin (k * θ)

/-- Definitional unfolding of `ghizzettiSinMode`. -/
theorem ghizzettiSinMode_def (q : ℝ) (k : ℕ) (r θ : ℝ) :
    ghizzettiSinMode q k r θ = (r ^ k - q ^ (2 * k) / r ^ k) * Real.sin (k * θ) := rfl

private noncomputable def laurentR (B : ℝ) (k : ℕ) (s : ℝ) : ℝ := s ^ k + B / s ^ k

private noncomputable def laurentR1 (B : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (k : ℝ) * s ^ (k - 1) - B * ((k : ℝ) / s ^ (k + 1))

private noncomputable def laurentR2 (B : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (k : ℝ) * (k - 1 : ℕ) * s ^ (k - 1 - 1) + B * ((k : ℝ) * (k + 1 : ℕ) / s ^ (k + 1 + 1))

private lemma hasDerivAt_laurentR (B : ℝ) (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (laurentR B k) (laurentR1 B k r) r := by
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ k) ((k : ℝ) * r ^ (k - 1)) r := by
    simpa using hasDerivAt_pow k r
  have hdiv : HasDerivAt (fun s : ℝ ↦ B / s ^ k) (-B * ((k : ℝ) / r ^ (k + 1))) r := by
    convert (hp.inv (pow_ne_zero k hr)).const_mul B using 1
    · ext s; exact div_eq_mul_inv B (s ^ k)
    · rcases k with _ | m; · simp
      simp only [Nat.add_sub_cancel]; have := pow_ne_zero (m + 1) hr
      rw [show (r ^ (m + 1)) ^ 2 = r ^ m * r ^ (m + 2) by rw [pow_succ, pow_succ r (m + 1)]; ring]
      field_simp
  convert hp.add hdiv using 1; · rfl
  simp only [laurentR1]; ring

private lemma hasDerivAt_laurentR1 (B : ℝ) (k : ℕ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (laurentR1 B k) (laurentR2 B k s) s := by
  have h1 := (hasDerivAt_pow (k - 1) s).const_mul (k : ℝ)
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * s ^ k) s := by
    simpa using hasDerivAt_pow (k + 1) s
  have h2 : HasDerivAt (fun t : ℝ ↦ B * ((k : ℝ) / t ^ (k + 1)))
      (-(B * ((k : ℝ) * (k + 1 : ℕ) / s ^ (k + 1 + 1)))) s := by
    convert (hp.inv (pow_ne_zero (k + 1) hs)).const_mul (B * (k : ℝ)) using 1
    · ext t; dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv, mul_assoc]
    · have := pow_ne_zero (k + 1) hs
      rw [show (s ^ (k + 1)) ^ 2 = s ^ k * s ^ (k + 1 + 1) by rw [pow_succ s (k + 1)]; ring]
      field_simp
  convert h1.sub h2 using 1; · rfl
  simp only [laurentR2]; ring

private lemma laurentR2_add_div_laurentR1 (B : ℝ) (k : ℕ) {s : ℝ} (hs : s ≠ 0) :
    laurentR2 B k s + (1 / s) * laurentR1 B k s = ((k : ℝ) ^ 2 / s ^ 2) * laurentR B k s := by
  dsimp only [laurentR, laurentR1, laurentR2]; rcases k with _ | _ | m; · simp
  · simp only [Nat.zero_add, Nat.sub_self, pow_zero, Nat.cast_one, mul_one,
      Nat.cast_zero, pow_one, one_pow]; field_simp; ring
  · simp only [Nat.add_sub_cancel]; have := pow_ne_zero m hs
    rw [show s ^ (m + 2) = s ^ 2 * s ^ m by ring, show s ^ (m + 1) = s * s ^ m by ring,
      show s ^ (m + 2 + 1) = s ^ 3 * s ^ m by ring,
      show s ^ (m + 2 + 1 + 1) = s ^ 4 * s ^ m by ring]
    push_cast; field_simp; ring

private lemma polarLaplacian_radial_angular (B C D γ : ℝ) (k : ℕ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarLaplacian
      (fun s φ ↦ laurentR B k s * (C * Real.cos (γ * φ) + D * Real.sin (γ * φ))) r θ =
      ((k : ℝ) ^ 2 - γ ^ 2) / r ^ 2 *
        laurentR B k r * (C * Real.cos (γ * θ) + D * Real.sin (γ * θ)) := by
  let Θ : ℝ → ℝ := fun φ ↦ C * Real.cos (γ * φ) + D * Real.sin (γ * φ)
  have hevR : deriv (laurentR B k) =ᶠ[𝓝 r] laurentR1 B k := by
    filter_upwards [eventually_ne_nhds hr] with s hs using (hasDerivAt_laurentR B k hs).deriv
  have hd_rr : deriv (fun s ↦ deriv (fun t ↦ laurentR B k t * Θ θ) s) r =
      laurentR2 B k r * Θ θ := by
    rw [show deriv (fun t ↦ laurentR B k t * Θ θ) = fun t ↦ deriv (laurentR B k) t * Θ θ from
      funext fun _ ↦ deriv_mul_const_field (Θ θ),
      deriv_mul_const_field (Θ θ), hevR.deriv_eq, (hasDerivAt_laurentR1 B k hr).deriv]
  have hd_r : deriv (fun t ↦ laurentR B k t * Θ θ) r = laurentR1 B k r * Θ θ := by
    rw [deriv_mul_const_field (Θ θ), (hasDerivAt_laurentR B k hr).deriv]
  have hd_θθ : deriv (fun ψ ↦ deriv (fun φ ↦ laurentR B k r * Θ φ) ψ) θ =
      laurentR B k r * (-γ ^ 2 * Θ θ) := by
    rw [show deriv (fun φ ↦ laurentR B k r * Θ φ) = fun φ ↦ laurentR B k r * deriv Θ φ from
      funext fun _ ↦ deriv_const_mul_field (laurentR B k r), deriv_const_mul_field (laurentR B k r)]
    have hode := angular_ode_solution C D γ θ; dsimp only at hode
    rw [show deriv (deriv Θ) θ = -γ ^ 2 * Θ θ by linarith]
  rw [polarLaplacian_def]
  change deriv (fun s ↦ deriv (fun t ↦ laurentR B k t * Θ θ) s) r +
      (1 / r) * deriv (fun t ↦ laurentR B k t * Θ θ) r +
      (1 / r ^ 2) * deriv (fun ψ ↦ deriv (fun φ ↦ laurentR B k r * Θ φ) ψ) θ = _
  rw [hd_rr, hd_r, hd_θθ]
  linear_combination Θ θ * laurentR2_add_div_laurentR1 B k hr

/-- Every cosine mode `ghizzettiCosMode q k` is polar-harmonic for $r > 0$. -/
theorem polarLaplacian_ghizzettiCosMode (q : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarLaplacian (ghizzettiCosMode q k) r θ = 0 := by
  have h := polarLaplacian_radial_angular (q ^ (2 * k)) 1 0 (k : ℝ) k hr.ne' θ
  rw [show (fun s φ ↦ laurentR (q ^ (2 * k)) k s *
    (1 * Real.cos ((k : ℝ) * φ) + 0 * Real.sin ((k : ℝ) * φ))) = ghizzettiCosMode q k by
    ext; simp [ghizzettiCosMode, laurentR]] at h
  simpa using h

/-- Every sine mode `ghizzettiSinMode q k` is polar-harmonic for $r > 0$. -/
theorem polarLaplacian_ghizzettiSinMode (q : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarLaplacian (ghizzettiSinMode q k) r θ = 0 := by
  have h := polarLaplacian_radial_angular (-q ^ (2 * k)) 0 1 (k : ℝ) k hr.ne' θ
  rw [show (fun s φ ↦ laurentR (-q ^ (2 * k)) k s *
    (0 * Real.cos ((k : ℝ) * φ) + 1 * Real.sin ((k : ℝ) * φ))) = ghizzettiSinMode q k by
    ext; simp [ghizzettiSinMode, laurentR, sub_eq_add_neg, neg_div]] at h
  simpa using h

/-- Evenness of `ghizzettiCosMode` along the inner circle $r = q$. -/
@[simp, grind =] theorem ghizzettiCosMode_q_neg_angle (q : ℝ) (k : ℕ) (θ : ℝ) :
    ghizzettiCosMode q k q (-θ) = ghizzettiCosMode q k q θ := by simp [ghizzettiCosMode]

/-- Vanishing of `ghizzettiSinMode` along the inner circle $r = q$. -/
@[simp, grind =] theorem ghizzettiSinMode_q (q : ℝ) (k : ℕ) (θ : ℝ) :
    ghizzettiSinMode q k q θ = 0 := by
  rw [ghizzettiSinMode]; by_cases hq : q = 0
  · subst hq; rcases k with _ | k <;> simp
  · rw [two_mul, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero k hq), sub_self, zero_mul]

/-- Evenness (trivial vanishing) of `ghizzettiSinMode` along the inner circle $r = q$. -/
theorem ghizzettiSinMode_q_neg_angle (q : ℝ) (k : ℕ) (θ : ℝ) :
    ghizzettiSinMode q k q (-θ) = ghizzettiSinMode q k q θ := by simp

/-- Vanishing of the radial derivative of `ghizzettiCosMode` along $r = q$ for $q \neq 0$. -/
theorem deriv_r_ghizzettiCosMode_q {q : ℝ} (hq : q ≠ 0) (k : ℕ) (θ : ℝ) :
    deriv (fun r ↦ ghizzettiCosMode q k r θ) q = 0 := by
  have hd : HasDerivAt (fun r ↦ ghizzettiCosMode q k r θ) _ q :=
    (hasDerivAt_laurentR (q ^ (2 * k)) k hq).mul_const (Real.cos (k * θ))
  rw [hd.deriv]; dsimp only [laurentR1]
  rcases k with _ | m; · simp
  simp only [Nat.add_sub_cancel]; have := pow_ne_zero (m + 1 + 1) hq
  rw [show q ^ (2 * (m + 1)) = q ^ m * q ^ (m + 1 + 1) by rw [pow_succ q (m + 1)]; ring]
  field_simp; ring

/-- Oddness of the radial derivative of `ghizzettiCosMode` along $r = q$ for $q \neq 0$. -/
theorem deriv_r_ghizzettiCosMode_q_neg_angle {q : ℝ} (hq : q ≠ 0) (k : ℕ) (θ : ℝ) :
    deriv (fun r ↦ ghizzettiCosMode q k r (-θ)) q =
      -deriv (fun r ↦ ghizzettiCosMode q k r θ) q := by
  rw [deriv_r_ghizzettiCosMode_q hq k (-θ), deriv_r_ghizzettiCosMode_q hq k θ, neg_zero]

/-- Oddness of the radial derivative of `ghizzettiSinMode` along $r = q$. -/
theorem deriv_r_ghizzettiSinMode_q_neg_angle (q : ℝ) (k : ℕ) (θ : ℝ) :
    deriv (fun r ↦ ghizzettiSinMode q k r (-θ)) q =
      -deriv (fun r ↦ ghizzettiSinMode q k r θ) q := by
  rw [show (fun r ↦ ghizzettiSinMode q k r (-θ)) = -fun r ↦ ghizzettiSinMode q k r θ by
    ext r; simp [ghizzettiSinMode, mul_neg, Real.sin_neg], deriv.neg]

/-! ### Ghizzetti-Poisson Kernel and Image-Kernel Series Expansion -/

/-- Individual $n$-th Fourier-Bessel summand (mode $k = n + 1$) of `ghizzettiKernel`. -/
noncomputable def ghizzettiKernelTerm (q r θ τ : ℝ) (n : ℕ) : ℝ :=
  let k := n + 1
  r ^ k * ((1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k)) * Real.cos (k * θ) * Real.cos (k * τ) +
    (1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k)) * Real.sin (k * θ) * Real.sin (k * τ))

/-- Definitional unfolding of `ghizzettiKernelTerm`. -/
theorem ghizzettiKernelTerm_def (q r θ τ : ℝ) (n : ℕ) :
    ghizzettiKernelTerm q r θ τ n = let k := n + 1
      r ^ k * ((1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k)) * Real.cos (k * θ) * Real.cos (k * τ) +
        (1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k)) * Real.sin (k * θ) * Real.sin (k * τ)) := rfl

/-- Ghizzetti-Poisson kernel on the circular annulus of inner radius $q$ and outer radius $1$:
$$K_q(r, \theta, \tau) = \frac{1}{2\pi} + \frac{1}{\pi} \sum_{k=1}^{\infty} r^k \left(
  \frac{1 + (q/r)^{2k}}{1 + q^{2k}} \cos(k\theta)\cos(k\tau) +
  \frac{1 - (q/r)^{2k}}{1 - q^{2k}} \sin(k\theta)\sin(k\tau)\right).$$ -/
noncomputable def ghizzettiKernel (q r θ τ : ℝ) : ℝ :=
  1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n : ℕ, ghizzettiKernelTerm q r θ τ n

/-- Definitional unfolding of `ghizzettiKernel`. -/
theorem ghizzettiKernel_def (q r θ τ : ℝ) :
    ghizzettiKernel q r θ τ =
      1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n : ℕ, ghizzettiKernelTerm q r θ τ n := rfl

/-- Periodicity of `ghizzettiKernel` by $2\pi$ in the interior angle $\theta$. -/
@[simp] theorem ghizzettiKernel_periodic_theta (q r θ τ : ℝ) :
    ghizzettiKernel q r (θ + 2 * Real.pi) τ = ghizzettiKernel q r θ τ := by
  rw [ghizzettiKernel_def, ghizzettiKernel_def]; congr 2; refine tsum_congr fun n ↦ ?_
  dsimp only [ghizzettiKernelTerm]; rw [show ((n + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi) =
    (n + 1 : ℕ) * θ + (n + 1 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Periodicity of `ghizzettiKernel` by $2\pi$ in the boundary integration angle $\tau$. -/
@[simp] theorem ghizzettiKernel_periodic_tau (q r θ τ : ℝ) :
    ghizzettiKernel q r θ (τ + 2 * Real.pi) = ghizzettiKernel q r θ τ := by
  rw [ghizzettiKernel_def, ghizzettiKernel_def]; congr 2; refine tsum_congr fun n ↦ ?_
  dsimp only [ghizzettiKernelTerm]; rw [show ((n + 1 : ℕ) : ℝ) * (τ + 2 * Real.pi) =
    (n + 1 : ℕ) * τ + (n + 1 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Evenness of `ghizzettiKernel` in $\theta$ along the inner circle $r = q$. -/
@[simp, grind =] theorem ghizzettiKernel_q_neg_angle (q θ τ : ℝ) :
    ghizzettiKernel q q (-θ) τ = ghizzettiKernel q q θ τ := by
  rw [ghizzettiKernel_def, ghizzettiKernel_def]; congr 2; refine tsum_congr fun n ↦ ?_
  dsimp only [ghizzettiKernelTerm]; by_cases hq : q = 0 <;> simp [hq]

/-- Ghizzetti-Poisson integral operator with boundary data $h$ on $r = 1$:
$f(r, \theta) = \int_0^{2\pi} h(\tau)\, K_q(r, \theta, \tau)\, d\tau$ where
$q = \sqrt{(a - b) / (a + b)}$. -/
noncomputable def ghizzettiPoissonIntegral (a b : ℝ) (h : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ghizzettiKernel (annulusRadiusQ a b) r θ τ

/-- Definitional unfolding of `ghizzettiPoissonIntegral`. -/
theorem ghizzettiPoissonIntegral_def (a b : ℝ) (h : ℝ → ℝ) (r θ : ℝ) :
    ghizzettiPoissonIntegral a b h r θ =
      ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ghizzettiKernel (annulusRadiusQ a b) r θ τ := rfl

/-- Evenness of `ghizzettiPoissonIntegral` in $\theta$ along the inner focal circle $r = q$. -/
@[simp, grind =] theorem ghizzettiPoissonIntegral_q_neg_angle (a b : ℝ) (h : ℝ → ℝ) (θ : ℝ) :
    ghizzettiPoissonIntegral a b h (annulusRadiusQ a b) (-θ) =
      ghizzettiPoissonIntegral a b h (annulusRadiusQ a b) θ := by
  simp_rw [ghizzettiPoissonIntegral_def, ghizzettiKernel_q_neg_angle]

/-- Extension of `ghizzettiPoissonIntegral` to the outer circle $r = 1$ by the boundary data $h$. -/
noncomputable def ghizzettiPoissonExt (a b : ℝ) (h : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  if r = 1 then h θ else ghizzettiPoissonIntegral a b h r θ

/-- Definitional unfolding of `ghizzettiPoissonExt`. -/
theorem ghizzettiPoissonExt_def (a b : ℝ) (h : ℝ → ℝ) (r θ : ℝ) :
    ghizzettiPoissonExt a b h r θ =
      if r = 1 then h θ else ghizzettiPoissonIntegral a b h r θ := rfl

/-- On $r = 1$, `ghizzettiPoissonExt` recovers the prescribed boundary data $h$. -/
@[simp, grind =] theorem ghizzettiPoissonExt_one (a b : ℝ) (h : ℝ → ℝ) (θ : ℝ) :
    ghizzettiPoissonExt a b h 1 θ = h θ := by simp [ghizzettiPoissonExt_def]

/-- Angular $2\pi$-periodicity of `ghizzettiPoissonExt` for $2\pi$-periodic boundary data $h$. -/
theorem ghizzettiPoissonExt_periodic_theta (a b : ℝ) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (r θ : ℝ) :
    ghizzettiPoissonExt a b h r (θ + 2 * Real.pi) = ghizzettiPoissonExt a b h r θ := by
  by_cases hr : r = 1 <;> simp [ghizzettiPoissonExt_def, hr, hper θ, ghizzettiPoissonIntegral_def]

private lemma ghizzettiKernelTerm_eq_modes {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : r ≠ 0)
    (θ τ : ℝ) (n : ℕ) :
    ghizzettiKernelTerm q r θ τ n =
      (1 / (1 + q ^ (2 * (n + 1)))) * ghizzettiCosMode q (n + 1) r θ *
          Real.cos ((n + 1 : ℕ) * τ) +
        (1 / (1 - q ^ (2 * (n + 1)))) * ghizzettiSinMode q (n + 1) r θ *
          Real.sin ((n + 1 : ℕ) * τ) := by
  dsimp only [ghizzettiKernelTerm, ghizzettiCosMode, ghizzettiSinMode]
  set k := n + 1
  have hq2k_nn : 0 ≤ q ^ (2 * k) := pow_nonneg hq0 _
  have hq2k_lt1 : q ^ (2 * k) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hd1 : 1 + q ^ (2 * k) ≠ 0 := by linarith
  have hd2 : 1 - q ^ (2 * k) ≠ 0 := by linarith
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr
  rw [div_pow, show r ^ (2 * k) = (r ^ k) ^ 2 by ring]; field_simp

private lemma abs_ghizzettiKernelTerm_le_sq_lt {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hs : s ∈ Set.Ioo (q ^ 2) 1) (θ τ : ℝ) (n : ℕ) :
    let ρ := max s (q ^ 2 / s)
    0 < ρ ∧ ρ < 1 ∧
      |ghizzettiKernelTerm q s θ τ n| ≤ 2 * (1 + 1 / (1 - q ^ 2)) * ρ ^ (n + 1) := by
  dsimp only; set ρ := max s (q ^ 2 / s); set k := n + 1
  have hs0 : 0 < s := (sq_nonneg q).trans_lt hs.1
  refine ⟨hs0.trans_le (le_max_left _ _), max_lt hs.2 ((div_lt_one hs0).mpr hs.1), ?_⟩
  rw [ghizzettiKernelTerm_eq_modes hq0 hq1 hs0.ne' θ τ n]
  have hsk : s ^ k ≤ ρ ^ k := pow_le_pow_left₀ hs0.le (le_max_left _ _) k
  have hqsk : q ^ (2 * k) / s ^ k ≤ ρ ^ k := by
    rw [pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (sq_nonneg q) hs0.le) (le_max_right _ _) k
  have hs_nn := pow_nonneg hs0.le k; have hqs_nn := div_nonneg (pow_nonneg hq0 (2 * k)) hs_nn
  have hcos_mode : |ghizzettiCosMode q k s θ| ≤ 2 * ρ ^ k := by
    rw [ghizzettiCosMode_def, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      ((abs_add_le (s ^ k) (q ^ (2 * k) / s ^ k)).trans ?_)
    rw [abs_of_nonneg hs_nn, abs_of_nonneg hqs_nn]; linarith
  have hsin_mode : |ghizzettiSinMode q k s θ| ≤ 2 * ρ ^ k := by
    rw [ghizzettiSinMode_def, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      ((abs_sub (s ^ k) (q ^ (2 * k) / s ^ k)).trans ?_)
    rw [abs_of_nonneg hs_nn, abs_of_nonneg hqs_nn]; linarith
  have hq2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have hq2k_le : q ^ (2 * k) ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1.le (by omega)
  have hc1 : |1 / (1 + q ^ (2 * k))| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.mpr (by positivity))]
    exact div_le_one_of_le₀ (by linarith [pow_nonneg hq0 (2 * k)]) (by positivity)
  have hc2 : |1 / (1 - q ^ (2 * k))| ≤ 1 / (1 - q ^ 2) := by
    rw [abs_of_pos (one_div_pos.mpr (by linarith))]
    exact div_le_div₀ zero_le_one le_rfl hq2_pos (by linarith)
  refine (abs_add_le _ _).trans ?_; simp only [abs_mul, mul_assoc]
  exact (add_le_add (mul_le_mul hc1 (mul_le_of_le_one_right (abs_nonneg _)
    (Real.abs_cos_le_one _) |>.trans hcos_mode) (by positivity) zero_le_one)
    (mul_le_mul hc2 (mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_sin_le_one _) |>.trans hsin_mode) (by positivity) (by positivity))).trans_eq
    (by ring)

/-- Exponential summability of `ghizzettiKernelTerm` on the annulus $q \le r < 1$ for
$0 \le q < 1$ and $r > 0$. -/
theorem summable_ghizzettiKernelTerm {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hqr : q ≤ r) (hr0 : 0 < r) (hr1 : r < 1) (θ τ : ℝ) :
    Summable (ghizzettiKernelTerm q r θ τ) := by
  have hq2_lt : q ^ 2 < r := by
    rcases eq_or_lt_of_le hq0 with rfl | hqp; · simpa using hr0
    nlinarith
  have hbnd := fun n ↦ abs_ghizzettiKernelTerm_le_sq_lt hq0 hq1 ⟨hq2_lt, hr1⟩ θ τ n
  set ρ := max r (q ^ 2 / r); set C := 2 * (1 + 1 / (1 - q ^ 2))
  have hgeom : Summable (fun n : ℕ ↦ C * ρ ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (hbnd 0).1.le (hbnd 0).2.1).mul_left (C * ρ)).congr fun _ ↦
      by ring
  exact Summable.of_norm_bounded hgeom fun n ↦ Real.norm_eq_abs _ ▸ (hbnd n).2.2

/-- At the outer boundary $r = 1$ (for $0 \le q < 1$), the $q$-dependent denominators cancel and
each mode simplifies to $\cos((n + 1)(\theta - \tau))$. -/
theorem ghizzettiKernelTerm_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (θ τ : ℝ) (n : ℕ) :
    ghizzettiKernelTerm q 1 θ τ n = Real.cos ((n + 1 : ℕ) * (θ - τ)) := by
  dsimp only [ghizzettiKernelTerm]; set k := n + 1
  have hq2k_nn : 0 ≤ q ^ (2 * k) := pow_nonneg hq0 _
  have hq2k_lt1 : q ^ (2 * k) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  simp only [one_pow, div_one, one_mul, div_self (by linarith : 1 + q ^ (2 * k) ≠ 0),
    div_self (by linarith : 1 - q ^ (2 * k) ≠ 0)]
  rw [show (k : ℝ) * (θ - τ) = (k : ℝ) * θ - (k : ℝ) * τ by ring, Real.cos_sub]

private lemma image_radius_div_bounds {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqr : q ≤ r)
    {m : ℕ} (hm : 2 ≤ m) :
    0 < q ^ m / r ∧ q ^ m / r ≤ q ^ (m - 1) ∧ q ^ m / r < 1 := by
  have hr0 : 0 < r := hq0.trans_le hqr
  have hqm_le : q ^ m ≤ q ^ (m - 1) * q := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
  have h1 : q ^ m / r ≤ q ^ (m - 1) :=
    (div_le_iff₀ hr0).mpr (hqm_le.trans (mul_le_mul_of_nonneg_left hqr (pow_nonneg hq0.le _)))
  exact ⟨div_pos (pow_pos hq0 m) hr0, h1, h1.trans_lt (pow_lt_one₀ hq0.le hq1 (by omega))⟩

private lemma image_radius_mul_bounds {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqr : q ≤ r)
    (hr1 : r ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < r * q ^ m ∧ r * q ^ m ≤ q ^ m ∧ r * q ^ m < 1 := by
  have hr0 : 0 < r := hq0.trans_le hqr
  have h1 : r * q ^ m ≤ q ^ m := mul_le_of_le_one_left (pow_nonneg hq0.le m) hr1
  exact ⟨mul_pos hr0 (pow_pos hq0 m), h1, h1.trans_lt (pow_lt_one₀ hq0.le hq1 (by omega))⟩

private noncomputable def imageKernelTerm (q r θ τ : ℝ) (j : ℕ) : ℝ :=
  classicalPoissonKernel (q ^ (2 * (2 * j + 1)) / r) (θ + τ) -
    classicalPoissonKernel (r * q ^ (2 * (2 * j + 1))) (θ + τ) -
    classicalPoissonKernel (q ^ (4 * (j + 1)) / r) (θ - τ) +
    classicalPoissonKernel (r * q ^ (4 * (j + 1))) (θ - τ)

private lemma ghizzetti_double_sum_term_bound {q r : ℝ} (hq0 : 0 < q) (hqr : q ≤ r) (hr1 : r < 1)
    (θ τ : ℝ) (p : ℕ × ℕ) :
    ‖(q ^ (2 * (2 * p.1 + 1)) / r) ^ (p.2 + 1) * Real.cos ((p.2 + 1 : ℕ) * (θ + τ)) -
      (r * q ^ (2 * (2 * p.1 + 1))) ^ (p.2 + 1) * Real.cos ((p.2 + 1 : ℕ) * (θ + τ)) -
      (q ^ (4 * (p.1 + 1)) / r) ^ (p.2 + 1) * Real.cos ((p.2 + 1 : ℕ) * (θ - τ)) +
      (r * q ^ (4 * (p.1 + 1))) ^ (p.2 + 1) * Real.cos ((p.2 + 1 : ℕ) * (θ - τ))‖ ≤
    4 * (q ^ 4) ^ p.1 * q ^ (p.2 + 1) := by
  have hq1 : q < 1 := hqr.trans_lt hr1; set j := p.1; set k := p.2 + 1
  have b1 := image_radius_div_bounds hq0 hq1 hqr (m := 2 * (2 * j + 1)) (by omega)
  have b2 := image_radius_mul_bounds hq0 hq1 hqr hr1.le (m := 2 * (2 * j + 1)) (by omega)
  have b3 := image_radius_div_bounds hq0 hq1 hqr (m := 4 * (j + 1)) (by omega)
  have b4 := image_radius_mul_bounds hq0 hq1 hqr hr1.le (m := 4 * (j + 1)) (by omega)
  have hdom : ∀ ρ ψ : ℝ, 0 ≤ ρ → ρ ≤ q ^ (4 * j + 1) →
      |ρ ^ k * Real.cos (k * ψ)| ≤ (q ^ 4) ^ j * q ^ k := fun ρ ψ hρ0 hρle ↦ by
    have hpow2 : (q ^ (4 * j + 1)) ^ k = ((q ^ 4) ^ j) ^ k * q ^ k := by
      simp only [← pow_mul, ← pow_add]; congr 1; ring
    have hj_le : ((q ^ 4) ^ j) ^ k ≤ (q ^ 4) ^ j :=
      pow_le_of_le_one (pow_nonneg (pow_nonneg hq0.le 4) j)
        (pow_le_one₀ (pow_nonneg hq0.le 4) (pow_le_one₀ hq0.le hq1.le)) (Nat.succ_ne_zero p.2)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0 k)]
    exact (mul_le_of_le_one_right (pow_nonneg hρ0 k) (Real.abs_cos_le_one _)).trans
      ((hpow2 ▸ pow_le_pow_left₀ hρ0 hρle k).trans
        (mul_le_mul_of_nonneg_right hj_le (pow_nonneg hq0.le k)))
  have htri : ∀ a b c d : ℝ, |a - b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_add_le (a - b - c) d, abs_sub (a - b) c, abs_sub a b]
  rw [Real.norm_eq_abs]; refine (htri _ _ _ _).trans ?_
  have h1 := hdom _ (θ + τ) b1.1.le (by convert b1.2.1 using 2; omega)
  have h2 := hdom _ (θ + τ) b2.1.le (b2.2.1.trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)))
  have h3 := hdom _ (θ - τ) b3.1.le (b3.2.1.trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)))
  have h4 := hdom _ (θ - τ) b4.1.le (b4.2.1.trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)))
  linarith

/-- For $0 < q \le r < 1$, the Ghizzetti-Poisson kernel equals the classical planar Poisson kernel
plus an alternating series of reflected image Poisson kernels inside the circle of radius $q$. -/
theorem ghizzettiKernel_eq_classicalPoissonKernel_series {q r : ℝ}
    (hq0 : 0 < q) (hqr : q ≤ r) (hr1 : r < 1) (θ τ : ℝ) :
    ghizzettiKernel q r θ τ =
      classicalPoissonKernel r (θ - τ) + ∑' j : ℕ,
        (classicalPoissonKernel (q ^ (2 * (2 * j + 1)) / r) (θ + τ) -
          classicalPoissonKernel (r * q ^ (2 * (2 * j + 1))) (θ + τ) -
          classicalPoissonKernel (q ^ (4 * (j + 1)) / r) (θ - τ) +
          classicalPoissonKernel (r * q ^ (4 * (j + 1))) (θ - τ)) := by
  have hr0 : 0 < r := hq0.trans_le hqr; have hq1 : q < 1 := hqr.trans_lt hr1
  let F : ℕ × ℕ → ℝ := fun p ↦
    (q ^ (2 * (2 * p.1 + 1)) / r) ^ (p.2 + 1) * Real.cos ((p.2 + 1 : ℕ) * (θ + τ)) -
      (r * q ^ (2 * (2 * p.1 + 1))) ^ (p.2 + 1) * Real.cos ((p.2 + 1 : ℕ) * (θ + τ)) -
      (q ^ (4 * (p.1 + 1)) / r) ^ (p.2 + 1) * Real.cos ((p.2 + 1 : ℕ) * (θ - τ)) +
      (r * q ^ (4 * (p.1 + 1))) ^ (p.2 + 1) * Real.cos ((p.2 + 1 : ℕ) * (θ - τ))
  have hF_sum : Summable F := by
    have hq4 : Summable (fun j : ℕ ↦ 4 * (q ^ 4) ^ j) :=
      (summable_geometric_of_lt_one (pow_nonneg hq0.le 4)
        (pow_lt_one₀ hq0.le hq1 (by norm_num))).mul_left 4
    have hqk : Summable (fun n : ℕ ↦ q ^ (n + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one hq0.le hq1).mul_left q
    exact Summable.of_norm_bounded
      (hq4.mul_of_nonneg hqk (fun _ ↦ by positivity) (fun _ ↦ pow_nonneg hq0.le _)) fun p ↦
      (ghizzetti_double_sum_term_bound hq0 hqr hr1 θ τ p).trans_eq (by ring)
  have hj_term : ∀ j : ℕ, imageKernelTerm q r θ τ j = (1 / Real.pi) * ∑' n : ℕ, F (j, n) := by
    intro j
    have b1 := image_radius_div_bounds hq0 hq1 hqr (m := 2 * (2 * j + 1)) (by omega)
    have b2 := image_radius_mul_bounds hq0 hq1 hqr hr1.le (m := 2 * (2 * j + 1)) (by omega)
    have b3 := image_radius_div_bounds hq0 hq1 hqr (m := 4 * (j + 1)) (by omega)
    have b4 := image_radius_mul_bounds hq0 hq1 hqr hr1.le (m := 4 * (j + 1)) (by omega)
    have hs_comb :=
      (((hasSum_classicalPoissonKernel (abs_lt.mpr ⟨by linarith, b1.2.2⟩) (θ + τ)).sub
        (hasSum_classicalPoissonKernel (abs_lt.mpr ⟨by linarith, b2.2.2⟩) (θ + τ))).sub
        (hasSum_classicalPoissonKernel (abs_lt.mpr ⟨by linarith, b3.2.2⟩) (θ - τ))).add
        (hasSum_classicalPoissonKernel (abs_lt.mpr ⟨by linarith, b4.2.2⟩) (θ - τ))
    have hs' : HasSum (fun n ↦ (1 / Real.pi) * F (j, n)) (imageKernelTerm q r θ τ j) := by
      convert hs_comb using 1; · ext n; dsimp only [F]; ring
      dsimp [imageKernelTerm]; ring
    rw [← hs'.tsum_eq, tsum_mul_left]
  change ghizzettiKernel q r θ τ =
    classicalPoissonKernel r (θ - τ) + ∑' j : ℕ, imageKernelTerm q r θ τ j
  simp_rw [hj_term, tsum_mul_left]
  rw [← (hF_sum.congr fun ⟨_, _⟩ ↦ rfl : Summable (Function.uncurry fun j n ↦ F (j, n))).tsum_comm]
  have hn_sum : ∀ n : ℕ, (∑' j : ℕ, F (j, n)) =
      (1 / r ^ (n + 1) - r ^ (n + 1)) *
        (q ^ (2 * (n + 1)) * Real.cos ((n + 1 : ℕ) * (θ + τ)) -
          q ^ (4 * (n + 1)) * Real.cos ((n + 1 : ℕ) * (θ - τ))) /
        (1 - q ^ (4 * (n + 1))) := fun n ↦ by
    set k := n + 1
    set C := (1 / r ^ k - r ^ k) *
      (q ^ (2 * k) * Real.cos (k * (θ + τ)) - q ^ (4 * k) * Real.cos (k * (θ - τ)))
    have hj_eq : ∀ j : ℕ, F (j, n) = C * (q ^ (4 * k)) ^ j := fun j ↦ by
      dsimp only [F, C]; simp only [div_pow, mul_pow, ← pow_mul]
      rw [show 2 * (2 * j + 1) * k = 2 * k + 4 * k * j by ring,
        show 4 * (j + 1) * k = 4 * k + 4 * k * j by ring]; simp only [pow_add]; ring
    simp_rw [hj_eq, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (pow_nonneg hq0.le _) (pow_lt_one₀ hq0.le hq1 (by omega))]; ring
  have hsum_b : Summable (fun n : ℕ ↦ ∑' j : ℕ, F (j, n)) :=
    (hF_sum.prod_symm.hasSum.prod_fiberwise
      fun n ↦ (hF_sum.prod_symm.prod_factor n).hasSum).summable
  have hts0 := (hasSum_classicalPoissonKernel (abs_lt.mpr ⟨by linarith, hr1⟩) (θ - τ)).tsum_eq
  rw [tsum_mul_left] at hts0
  have hbase : classicalPoissonKernel r (θ - τ) = 1 / (2 * Real.pi) +
      (1 / Real.pi) * ∑' n : ℕ, r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * (θ - τ)) := by linarith
  rw [hbase, ghizzettiKernel]
  have hsum_a : Summable (fun n : ℕ ↦ r ^ (n + 1) * Real.cos ((n + 1 : ℕ) * (θ - τ))) := by
    have hs : Summable (fun n : ℕ ↦ r ^ (n + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one hr0.le hr1).mul_left r
    refine Summable.of_norm_bounded hs fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 _)]
    exact mul_le_of_le_one_right (pow_nonneg hr0.le _) (Real.abs_cos_le_one _)
  rw [add_assoc, ← mul_add, ← hsum_a.tsum_add hsum_b]
  congr 2; refine tsum_congr fun n ↦ ?_
  rw [hn_sum n]; dsimp only [ghizzettiKernelTerm]; set k := n + 1
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0.ne'
  have hq2k_lt1 : q ^ (2 * k) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hq2k_nn : 0 ≤ q ^ (2 * k) := pow_nonneg hq0.le _
  have hd1 : 1 + q ^ (2 * k) ≠ 0 := by linarith
  have hd2 : 1 - q ^ (2 * k) ≠ 0 := by linarith
  rw [show 1 - q ^ (4 * k) = (1 + q ^ (2 * k)) * (1 - q ^ (2 * k)) by ring,
    show q ^ (4 * k) = (q ^ (2 * k)) ^ 2 by ring,
    show (k : ℝ) * (θ + τ) = k * θ + k * τ by ring, Real.cos_add,
    show (k : ℝ) * (θ - τ) = k * θ - k * τ by ring, Real.cos_sub, div_pow]
  field_simp; ring

/-! ### Solution of the Annulus Dirichlet Problem -/

private lemma geometric_series_coeffs_summable {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (C : ℝ) :
    Summable (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ^ (n + 1)) := by
  have hρ_norm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0]
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hρ_norm
  simpa [mul_assoc] using ((summable_nat_add_iff 1).mpr hs0).mul_left C

/-- Cosine Fourier-annulus coefficient
$A_k = \frac{1}{\pi (1 + q^{2k})} \int_0^{2\pi} h(\tau) \cos(k\tau)\, d\tau$ on $r = 1$. -/
noncomputable def ghizzettiFourierA (q : ℝ) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / (Real.pi * (1 + q ^ (2 * k)))) * ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * Real.cos (k * τ)

/-- Definitional unfolding of `ghizzettiFourierA`. -/
theorem ghizzettiFourierA_def (q : ℝ) (h : ℝ → ℝ) (k : ℕ) :
    ghizzettiFourierA q h k = (1 / (Real.pi * (1 + q ^ (2 * k)))) *
      ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * Real.cos (k * τ) := rfl

/-- Sine Fourier-annulus coefficient
$B_k = \frac{1}{\pi (1 - q^{2k})} \int_0^{2\pi} h(\tau) \sin(k\tau)\, d\tau$ on $r = 1$. -/
noncomputable def ghizzettiFourierB (q : ℝ) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / (Real.pi * (1 - q ^ (2 * k)))) * ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * Real.sin (k * τ)

/-- Definitional unfolding of `ghizzettiFourierB`. -/
theorem ghizzettiFourierB_def (q : ℝ) (h : ℝ → ℝ) (k : ℕ) :
    ghizzettiFourierB q h k = (1 / (Real.pi * (1 - q ^ (2 * k)))) *
      ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * Real.sin (k * τ) := rfl

private lemma ghizzettiPoissonIntegral_eq_fourier_series_Ioo {a b s : ℝ} (hb : 0 < b) (hba : b < a)
    (hs : s ∈ Set.Ioo (annulusRadiusQ a b ^ 2) 1) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (θ : ℝ) :
    let q := annulusRadiusQ a b
    ghizzettiPoissonIntegral a b h s θ =
      (1 / (2 * Real.pi)) * (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ) +
        ∑' n : ℕ, (ghizzettiFourierA q h (n + 1) * ghizzettiCosMode q (n + 1) s θ +
          ghizzettiFourierB q h (n + 1) * ghizzettiSinMode q (n + 1) s θ) := by
  dsimp only; set q := annulusRadiusQ a b
  have hq0 : 0 < q := annulusRadiusQ_pos hb hba; have hq1 : q < 1 := annulusRadiusQ_lt_one hb hba
  have hs0 := (sq_nonneg q).trans_lt hs.1; have hpi2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set ρ := max s (q ^ 2 / s); set C₀ := 2 * (1 + 1 / (1 - q ^ 2))
  have hbnd := fun τ n ↦ abs_ghizzettiKernelTerm_le_sq_lt hq0.le hq1 hs θ τ n
  have hu : Summable (fun n : ℕ ↦ C₀ * ρ ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (hbnd 0 0).1.le (hbnd 0 0).2.1).mul_left (C₀ * ρ)).congr
      fun _ ↦ by ring
  have hterm_cont : ∀ n : ℕ, Continuous (fun τ ↦ ghizzettiKernelTerm q s θ τ n) := fun n ↦ by
    dsimp only [ghizzettiKernelTerm]; fun_prop
  have hS_cont : Continuous (fun τ ↦ ∑' n : ℕ, ghizzettiKernelTerm q s θ τ n) :=
    continuous_tsum hterm_cont hu fun n τ ↦ Real.norm_eq_abs _ ▸ (hbnd τ n).2.2
  rw [ghizzettiPoissonIntegral_def, show (fun τ ↦ h τ * ghizzettiKernel q s θ τ) =
      fun τ ↦ (1 / (2 * Real.pi)) * h τ +
        (1 / Real.pi) * (h τ * ∑' n : ℕ, ghizzettiKernelTerm q s θ τ n) by
      ext τ; rw [ghizzettiKernel_def]; ring,
    intervalIntegral.integral_add (hh.const_mul _)
      ((hh.mul_continuousOn hS_cont.continuousOn).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hdom : HasSum (fun n : ℕ ↦ ∫ τ, h τ * ghizzettiKernelTerm q s θ τ n ∂μ)
      (∫ τ, h τ * (∑' n : ℕ, ghizzettiKernelTerm q s θ τ n) ∂μ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n τ ↦ |h τ| * (C₀ * ρ ^ (n + 1)))
      (fun n ↦ (hh.mul_continuousOn (hterm_cont n).continuousOn).1.aestronglyMeasurable)
      (fun n ↦ Filter.Eventually.of_forall fun τ ↦ ?_)
      (Filter.Eventually.of_forall fun τ ↦ hu.mul_left |h τ|)
      (by simp_rw [tsum_mul_left]; exact hh.1.norm.mul_const _)
      (Filter.Eventually.of_forall fun τ ↦
        (Summable.of_norm_bounded hu fun n ↦
          Real.norm_eq_abs _ ▸ (hbnd τ n).2.2).hasSum.mul_left (h τ))
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hbnd τ n).2.2 (abs_nonneg _)
  have hdom' := hdom.mul_left (1 / Real.pi)
  simp only [← intervalIntegral.integral_of_le hpi2, μ] at hdom'
  rw [← hdom'.tsum_eq]; refine tsum_congr fun n ↦ ?_
  set k := n + 1
  rw [show (fun τ ↦ h τ * ghizzettiKernelTerm q s θ τ n) =
      fun τ ↦ ((1 / (1 + q ^ (2 * k))) * ghizzettiCosMode q k s θ) * (h τ * Real.cos (k * τ)) +
        ((1 / (1 - q ^ (2 * k))) * ghizzettiSinMode q k s θ) * (h τ * Real.sin (k * τ)) by
      ext τ; rw [ghizzettiKernelTerm_eq_modes hq0.le hq1 hs0.ne' θ τ n]; ring,
    intervalIntegral.integral_add ((hh.mul_continuousOn (by fun_prop)).const_mul _)
      ((hh.mul_continuousOn (by fun_prop)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ghizzettiFourierA_def, ghizzettiFourierB_def]
  simp only [one_div, mul_inv_rev]; ring

/-- Fourier-mode expansion of `ghizzettiPoissonIntegral` on $q \le r < 1$ in terms of
`ghizzettiFourierA`, `ghizzettiFourierB`, `ghizzettiCosMode`, and `ghizzettiSinMode`. -/
theorem ghizzettiPoissonIntegral_eq_fourier_series {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : r ∈ Set.Ico (annulusRadiusQ a b) 1) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (θ : ℝ) :
    let q := annulusRadiusQ a b
    ghizzettiPoissonIntegral a b h r θ =
      (1 / (2 * Real.pi)) * (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ) +
        ∑' n : ℕ, (ghizzettiFourierA q h (n + 1) * ghizzettiCosMode q (n + 1) r θ +
          ghizzettiFourierB q h (n + 1) * ghizzettiSinMode q (n + 1) r θ) := by
  have hq0 := annulusRadiusQ_pos hb hba; have hq1 := annulusRadiusQ_lt_one hb hba
  exact ghizzettiPoissonIntegral_eq_fourier_series_Ioo hb hba ⟨by nlinarith [hr.1], hr.2⟩ hh θ

private noncomputable def fourierCoeffMaj (q : ℝ) (h : ℝ → ℝ) : ℝ :=
  (1 / (Real.pi * (1 - q ^ 2))) * ∫ τ in (0 : ℝ)..(2 * Real.pi), |h τ|

private lemma abs_ghizzettiFourier_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (n : ℕ) :
    0 ≤ fourierCoeffMaj q h ∧ |ghizzettiFourierA q h (n + 1)| ≤ fourierCoeffMaj q h ∧
      |ghizzettiFourierB q h (n + 1)| ≤ fourierCoeffMaj q h := by
  set k := n + 1; have hpi2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hq2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have hq2k_le : q ^ (2 * k) ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1.le (by omega)
  have hh_abs : IntervalIntegrable (fun τ ↦ |h τ|) volume 0 (2 * Real.pi) := by
    simpa only [Real.norm_eq_abs] using hh.norm
  have hint_le : ∀ g : ℝ → ℝ, (∀ τ, |g τ| ≤ 1) →
      |∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * g τ| ≤ ∫ τ in (0 : ℝ)..(2 * Real.pi), |h τ| :=
    fun g hg ↦ Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le hpi2
      (Filter.Eventually.of_forall fun τ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg τ)) hh_abs
  have hc1 : |1 / (Real.pi * (1 + q ^ (2 * k)))| ≤ 1 / (Real.pi * (1 - q ^ 2)) := by
    rw [abs_of_pos (one_div_pos.mpr (by positivity))]
    exact div_le_div₀ zero_le_one le_rfl (mul_pos Real.pi_pos hq2_pos)
      (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hq0 (2 * k)]) Real.pi_pos.le)
  have hc2 : |1 / (Real.pi * (1 - q ^ (2 * k)))| ≤ 1 / (Real.pi * (1 - q ^ 2)) := by
    rw [abs_of_pos (one_div_pos.mpr (mul_pos Real.pi_pos (by linarith)))]
    exact div_le_div₀ zero_le_one le_rfl (mul_pos Real.pi_pos hq2_pos)
      (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
  have hden_nn := (one_div_pos.mpr (mul_pos Real.pi_pos hq2_pos)).le
  refine ⟨mul_nonneg hden_nn (intervalIntegral.integral_nonneg hpi2 fun _ _ ↦ abs_nonneg _),
    ?_, ?_⟩
  · rw [ghizzettiFourierA_def, abs_mul, fourierCoeffMaj]
    exact mul_le_mul hc1 (hint_le _ fun _ ↦ Real.abs_cos_le_one _) (abs_nonneg _) hden_nn
  · rw [ghizzettiFourierB_def, abs_mul, fourierCoeffMaj]
    exact mul_le_mul hc2 (hint_le _ fun _ ↦ Real.abs_sin_le_one _) (abs_nonneg _) hden_nn

private lemma laurentR_raw_bounds {q r₀ r₁ s B : ℝ} (hr0_pos : 0 < r₀)
    (hs : s ∈ Set.Ioo r₀ r₁) (n : ℕ) (hB : |B| = q ^ (2 * (n + 1))) :
    let ρ := max r₁ (q ^ 2 / r₀)
    let k := n + 1
    |laurentR B k s| ≤ 2 * ρ ^ k ∧
      |laurentR1 B k s| ≤ (2 / r₀) * (k : ℝ) * ρ ^ k ∧
      |laurentR2 B k s| ≤ (3 / r₀ ^ 2) * (k : ℝ) ^ 2 * ρ ^ k := by
  dsimp only; set ρ := max r₁ (q ^ 2 / r₀); set k := n + 1
  have hs_pos : 0 < s := hr0_pos.trans hs.1
  have hsk : s ^ (n + 1) ≤ ρ ^ k :=
    pow_le_pow_left₀ hs_pos.le (hs.2.le.trans (le_max_left _ _)) (n + 1)
  have hBk : |B| / s ^ k ≤ ρ ^ k := by
    rw [hB, pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (sq_nonneg q) hs_pos.le)
      ((div_le_div_of_nonneg_left (sq_nonneg q) hr0_pos hs.1.le).trans (le_max_right _ _)) k
  refine ⟨?_, ?_, ?_⟩
  · refine (abs_add_le (s ^ k) (B / s ^ k)).trans ?_
    rw [abs_of_pos (pow_pos hs_pos k), abs_div, abs_of_pos (pow_pos hs_pos k)]; linarith
  · have hsn : s ^ (k - 1) ≤ ρ ^ k / r₀ := (le_div_iff₀ hr0_pos).mpr
      ((show s ^ n * r₀ ≤ s ^ (n + 1) by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left hs.1.le (pow_nonneg hs_pos.le n)).trans hsk)
    have hB1 : |B * ((k : ℝ) / s ^ (k + 1))| ≤ (k : ℝ) * (ρ ^ k / r₀) := by
      simp only [abs_mul, abs_div, Nat.abs_cast, abs_of_pos (pow_pos hs_pos (k + 1))]
      rw [show |B| * ((k : ℝ) / s ^ (k + 1)) = (k : ℝ) * ((|B| / s ^ k) / s) by
        rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left (div_nonneg (abs_nonneg B) (pow_nonneg hs_pos.le k))
          hr0_pos hs.1.le).trans (div_le_div_of_nonneg_right hBk hr0_pos.le)) (Nat.cast_nonneg k)
    refine (abs_sub ((k : ℝ) * s ^ (k - 1)) (B * ((k : ℝ) / s ^ (k + 1)))).trans ?_
    rw [abs_mul, Nat.abs_cast, abs_of_pos (pow_pos hs_pos _)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hsn (Nat.cast_nonneg k)) hB1).trans_eq (by ring)
  · have hterm1 : |(k : ℝ) * (k - 1 : ℕ) * s ^ (k - 1 - 1)| ≤
        (1 / r₀ ^ 2) * (k : ℝ) ^ 2 * ρ ^ k := by
      rcases n with _ | m
      · simp only [k, zero_add, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, abs_zero]
        have : 0 < ρ := (hs_pos.trans hs.2).trans_le (le_max_left _ _); positivity
      · simp only [k, Nat.add_sub_cancel, abs_mul, Nat.abs_cast, abs_of_pos (pow_pos hs_pos m)]
        have hsm : s ^ m ≤ ρ ^ (m + 2) / r₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hr0_pos)).mpr
          ((show s ^ m * r₀ ^ 2 ≤ s ^ (m + 2) by
            rw [show s ^ (m + 2) = s ^ m * s ^ 2 by ring]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0_pos.le hs.1.le 2)
              (pow_nonneg hs_pos.le m)).trans hsk)
        exact (mul_le_mul (show ((m + 1 + 1 : ℕ) : ℝ) * (m + 1 : ℕ) ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ 2 by
          push_cast; nlinarith) hsm (pow_nonneg hs_pos.le m) (by positivity)).trans_eq (by ring)
    have hterm2 : |B * ((k : ℝ) * (k + 1 : ℕ) / s ^ (k + 1 + 1))| ≤
        (2 / r₀ ^ 2) * (k : ℝ) ^ 2 * ρ ^ k := by
      simp only [abs_mul, abs_div, Nat.abs_cast, abs_of_pos (pow_pos hs_pos (k + 1 + 1))]
      rw [show |B| * ((k : ℝ) * (k + 1 : ℕ) / s ^ (k + 1 + 1)) =
        (k : ℝ) * (k + 1 : ℕ) * ((|B| / s ^ k) / s ^ 2) by
        rw [show s ^ (k + 1 + 1) = s ^ k * s ^ 2 by ring]; ring]
      have hkk : (k : ℝ) * (k + 1 : ℕ) ≤ 2 * (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n); push_cast; nlinarith
      have hbs2 : (|B| / s ^ k) / s ^ 2 ≤ ρ ^ k / r₀ ^ 2 :=
        (div_le_div_of_nonneg_left (div_nonneg (abs_nonneg B) (pow_nonneg hs_pos.le k))
          (sq_pos_of_pos hr0_pos) (pow_le_pow_left₀ hr0_pos.le hs.1.le 2)).trans
          (div_le_div_of_nonneg_right hBk (sq_nonneg r₀))
      exact (mul_le_mul hkk hbs2 (by positivity) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private noncomputable def fourierModeTerm (q : ℝ) (h : ℝ → ℝ) (n : ℕ) (s θ : ℝ) : ℝ :=
  ghizzettiFourierA q h (n + 1) * ghizzettiCosMode q (n + 1) s θ +
    ghizzettiFourierB q h (n + 1) * ghizzettiSinMode q (n + 1) s θ

private noncomputable def fourierModeR1 (q : ℝ) (h : ℝ → ℝ) (n : ℕ) (s θ : ℝ) : ℝ :=
  let k := n + 1; ghizzettiFourierA q h k * laurentR1 (q ^ (2 * k)) k s * Real.cos (k * θ) +
    ghizzettiFourierB q h k * laurentR1 (-q ^ (2 * k)) k s * Real.sin (k * θ)

private noncomputable def fourierModeR2 (q : ℝ) (h : ℝ → ℝ) (n : ℕ) (s θ : ℝ) : ℝ :=
  let k := n + 1; ghizzettiFourierA q h k * laurentR2 (q ^ (2 * k)) k s * Real.cos (k * θ) +
    ghizzettiFourierB q h k * laurentR2 (-q ^ (2 * k)) k s * Real.sin (k * θ)

private noncomputable def fourierModeTheta1 (q : ℝ) (h : ℝ → ℝ) (n : ℕ) (s θ : ℝ) : ℝ :=
  let k := n + 1;
  -ghizzettiFourierA q h k * laurentR (q ^ (2 * k)) k s * ((k : ℝ) * Real.sin (k * θ)) +
    ghizzettiFourierB q h k * laurentR (-q ^ (2 * k)) k s * ((k : ℝ) * Real.cos (k * θ))

private noncomputable def fourierModeTheta2 (q : ℝ) (h : ℝ → ℝ) (n : ℕ) (s θ : ℝ) : ℝ :=
  -((n + 1 : ℕ) : ℝ) ^ 2 * fourierModeTerm q h n s θ

private noncomputable def fourierModeMaj (q r₀ r₁ : ℝ) (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  2 * fourierCoeffMaj q h * (2 + 2 / r₀ + 3 / r₀ ^ 2) *
    ((n + 1 : ℕ) : ℝ) ^ 2 * (max r₁ (q ^ 2 / r₀)) ^ (n + 1)

private lemma summable_fourierModeMaj {q r₀ r₁ : ℝ} (hr0_pos : 0 < r₀)
    (hq2_lt : q ^ 2 < r₀) (hr01 : r₀ < r₁) (hr1_lt : r₁ < 1) (h : ℝ → ℝ) :
    Summable (fourierModeMaj q r₀ r₁ h) :=
  geometric_series_coeffs_summable (le_trans hr0_pos.le (hr01.le.trans (le_max_left _ _)))
    (max_lt hr1_lt ((div_lt_one hr0_pos).mpr hq2_lt)) _

private lemma fourierMode_majorant_bounds {q r₀ r₁ s : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr0_pos : 0 < r₀) (hs : s ∈ Set.Ioo r₀ r₁) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (θ : ℝ) (n : ℕ) :
    let u := fourierModeMaj q r₀ r₁ h n
    |fourierModeTerm q h n s θ| ≤ u ∧ |fourierModeR1 q h n s θ| ≤ u ∧
      |fourierModeR2 q h n s θ| ≤ u ∧ |fourierModeTheta1 q h n s θ| ≤ u ∧
      |fourierModeTheta2 q h n s θ| ≤ u := by
  dsimp only [fourierModeMaj]; set k := n + 1; set ρ := max r₁ (q ^ 2 / r₀)
  set C := 2 + 2 / r₀ + 3 / r₀ ^ 2; set M := fourierCoeffMaj q h
  have hM := abs_ghizzettiFourier_le hq0 hq1 hh n
  have hb_pos := laurentR_raw_bounds hr0_pos hs n (B := q ^ (2 * k))
    (abs_of_nonneg (pow_nonneg hq0 _))
  have hb_neg := laurentR_raw_bounds hr0_pos hs n (B := -q ^ (2 * k))
    (by rw [abs_neg, abs_of_nonneg (pow_nonneg hq0 _)])
  have hρ_pos : 0 < ρ := ((hr0_pos.trans hs.1).trans hs.2).trans_le (le_max_left _ _)
  have hρk_nn : 0 ≤ ρ ^ k := pow_nonneg hρ_pos.le k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hr1_pos : 0 < 2 / r₀ := by positivity
  have hr2_pos : 0 < 3 / r₀ ^ 2 := by positivity
  have hpair : ∀ (L₁ L₂ T₁ T₂ : ℝ),
      |L₁| ≤ C * (k : ℝ) ^ 2 * ρ ^ k → |L₂| ≤ C * (k : ℝ) ^ 2 * ρ ^ k → |T₁| ≤ 1 → |T₂| ≤ 1 →
      |ghizzettiFourierA q h k * L₁ * T₁ + ghizzettiFourierB q h k * L₂ * T₂| ≤
        2 * M * C * (k : ℝ) ^ 2 * ρ ^ k := fun L₁ L₂ T₁ T₂ hL1 hL2 hT1 hT2 ↦ by
    refine (abs_add_le _ _).trans ?_; simp only [abs_mul, mul_assoc]
    exact (add_le_add
      (mul_le_mul hM.2.1 ((mul_le_of_le_one_right (abs_nonneg _) hT1).trans hL1)
        (by positivity) hM.1)
      (mul_le_mul hM.2.2 ((mul_le_of_le_one_right (abs_nonneg _) hT2) |>.trans hL2)
        (by positivity) hM.1)).trans_eq (by ring)
  have hup0 : 2 * ρ ^ k ≤ C * (k : ℝ) ^ 2 * ρ ^ k :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith) hρk_nn
  have hup1 : (2 / r₀) * (k : ℝ) * ρ ^ k ≤ C * (k : ℝ) ^ 2 * ρ ^ k :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith) hρk_nn
  have hup2 : (3 / r₀ ^ 2) * (k : ℝ) ^ 2 * ρ ^ k ≤ C * (k : ℝ) ^ 2 * ρ ^ k :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith) hρk_nn
  have hupk : 2 * ρ ^ k * (k : ℝ) ≤ C * (k : ℝ) ^ 2 * ρ ^ k := by
    linarith [mul_le_mul_of_nonneg_right (show 2 * (k : ℝ) ≤ C * (k : ℝ) ^ 2 by
      dsimp [C]; nlinarith) hρk_nn]
  have hupk2 : (k : ℝ) ^ 2 * (2 * ρ ^ k) ≤ C * (k : ℝ) ^ 2 * ρ ^ k := by
    linarith [mul_le_mul_of_nonneg_right (show 2 * (k : ℝ) ^ 2 ≤ C * (k : ℝ) ^ 2 by
      dsimp [C]; nlinarith) hρk_nn]
  have hterm_eq : fourierModeTerm q h n s θ =
      ghizzettiFourierA q h k * laurentR (q ^ (2 * k)) k s * Real.cos (k * θ) +
        ghizzettiFourierB q h k * laurentR (-q ^ (2 * k)) k s * Real.sin (k * θ) := by
    dsimp only [fourierModeTerm, ghizzettiCosMode, ghizzettiSinMode, laurentR]
    simp only [sub_eq_add_neg, neg_div]; ring
  refine ⟨?_, hpair _ _ _ _ (hb_pos.2.1.trans hup1) (hb_neg.2.1.trans hup1)
      (Real.abs_cos_le_one _) (Real.abs_sin_le_one _),
    hpair _ _ _ _ (hb_pos.2.2.trans hup2) (hb_neg.2.2.trans hup2)
      (Real.abs_cos_le_one _) (Real.abs_sin_le_one _), ?_, ?_⟩
  · rw [hterm_eq]; exact hpair _ _ _ _ (hb_pos.1.trans hup0) (hb_neg.1.trans hup0)
      (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  · rw [show fourierModeTheta1 q h n s θ =
        ghizzettiFourierA q h k * (-laurentR (q ^ (2 * k)) k s * (k : ℝ)) * Real.sin (k * θ) +
          ghizzettiFourierB q h k * (laurentR (-q ^ (2 * k)) k s * (k : ℝ)) * Real.cos (k * θ) by
      dsimp only [fourierModeTheta1]; ring]
    refine hpair _ _ _ _ ?_ ?_ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) <;>
      simp only [abs_mul, abs_neg, Nat.abs_cast]
    · exact (mul_le_mul_of_nonneg_right hb_pos.1 (Nat.cast_nonneg k)).trans hupk
    · exact (mul_le_mul_of_nonneg_right hb_neg.1 (Nat.cast_nonneg k)).trans hupk
  · rw [show fourierModeTheta2 q h n s θ =
        ghizzettiFourierA q h k * (-(k : ℝ) ^ 2 * laurentR (q ^ (2 * k)) k s) * Real.cos (k * θ) +
          ghizzettiFourierB q h k * (-(k : ℝ) ^ 2 * laurentR (-q ^ (2 * k)) k s) *
            Real.sin (k * θ) by
      dsimp only [fourierModeTheta2]; rw [hterm_eq]; ring]
    refine hpair _ _ _ _ ?_ ?_ (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) <;>
      simp only [abs_mul, abs_neg, abs_pow, Nat.abs_cast]
    · exact (mul_le_mul_of_nonneg_left hb_pos.1 (sq_nonneg _)).trans hupk2
    · exact (mul_le_mul_of_nonneg_left hb_neg.1 (sq_nonneg _)).trans hupk2

private lemma fourierMode_hasDerivAt_r (q : ℝ) (h : ℝ → ℝ) (n : ℕ) {s : ℝ} (hs : s ≠ 0)
    (θ : ℝ) :
    HasDerivAt (fun y ↦ fourierModeTerm q h n y θ) (fourierModeR1 q h n s θ) s ∧
      HasDerivAt (fun y ↦ fourierModeR1 q h n y θ) (fourierModeR2 q h n s θ) s := by
  set k := n + 1; refine ⟨?_, ?_⟩
  · convert (((hasDerivAt_laurentR (q ^ (2 * k)) k hs).const_mul
        (ghizzettiFourierA q h k)).mul_const (Real.cos (k * θ))).add
      (((hasDerivAt_laurentR (-q ^ (2 * k)) k hs).const_mul
        (ghizzettiFourierB q h k)).mul_const (Real.sin (k * θ))) using 1
    · ext y; simp only [fourierModeTerm, ghizzettiCosMode, ghizzettiSinMode, laurentR,
        Pi.add_apply, sub_eq_add_neg, neg_div]; ring
    · rfl
  · convert (((hasDerivAt_laurentR1 (q ^ (2 * k)) k hs).const_mul
        (ghizzettiFourierA q h k)).mul_const (Real.cos (k * θ))).add
      (((hasDerivAt_laurentR1 (-q ^ (2 * k)) k hs).const_mul
        (ghizzettiFourierB q h k)).mul_const (Real.sin (k * θ))) using 1 <;> rfl

private lemma fourierMode_hasDerivAt_theta (q : ℝ) (h : ℝ → ℝ) (n : ℕ) (s θ : ℝ) :
    HasDerivAt (fun φ ↦ fourierModeTerm q h n s φ) (fourierModeTheta1 q h n s θ) θ ∧
      HasDerivAt (fun φ ↦ fourierModeTheta1 q h n s φ) (fourierModeTheta2 q h n s θ) θ := by
  set k := n + 1
  have hlin : HasDerivAt (fun φ : ℝ ↦ (k : ℝ) * φ) (k : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
  refine ⟨?_, ?_⟩
  · convert (hlin.cos.const_mul (ghizzettiFourierA q h k * laurentR (q ^ (2 * k)) k s)).add
      (hlin.sin.const_mul (ghizzettiFourierB q h k * laurentR (-q ^ (2 * k)) k s)) using 1
    · ext φ; simp only [fourierModeTerm, ghizzettiCosMode, ghizzettiSinMode, laurentR,
        Pi.add_apply, sub_eq_add_neg, neg_div]; ring
    · dsimp only [fourierModeTheta1]; ring
  · convert ((hlin.sin.const_mul (k : ℝ)).const_mul
        (-ghizzettiFourierA q h k * laurentR (q ^ (2 * k)) k s)).add
      ((hlin.cos.const_mul (k : ℝ)).const_mul
        (ghizzettiFourierB q h k * laurentR (-q ^ (2 * k)) k s)) using 1
    · ext φ; simp only [fourierModeTheta1, Pi.add_apply]; ring
    · dsimp only [fourierModeTheta2, fourierModeTerm, ghizzettiCosMode, ghizzettiSinMode,
        laurentR]; simp only [sub_eq_add_neg, neg_div]; ring

private lemma hasDerivAt_tsum_on {U : Set ℝ} (hU_open : IsOpen U) (hU_pre : IsPreconnected U)
    {x : ℝ} (hx : x ∈ U) {g g' : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hg_bound : ∀ n y, y ∈ U → |g n y| ≤ u n) (hg'_bound : ∀ n y, y ∈ U → |g' n y| ≤ u n)
    (hg_deriv : ∀ n y, y ∈ U → HasDerivAt (g n) (g' n y) y) :
    HasDerivAt (fun y ↦ ∑' n : ℕ, g n y) (∑' n : ℕ, g' n x) x :=
  hasDerivAt_tsum_of_isPreconnected hu hU_open hU_pre hg_deriv
    (fun n y hy ↦ Real.norm_eq_abs _ ▸ hg'_bound n y hy) hx
    (Summable.of_norm_bounded hu fun n ↦ Real.norm_eq_abs _ ▸ hg_bound n x hx) hx

private lemma hasDerivAt_r_ghizzettiPoissonIntegral {a b r₀ r₁ s : ℝ} (hb : 0 < b) (hba : b < a)
    (hr0_pos : 0 < r₀) (hq2_lt : annulusRadiusQ a b ^ 2 < r₀) (hr1_lt : r₁ < 1)
    (hs : s ∈ Set.Ioo r₀ r₁) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (φ : ℝ) :
    HasDerivAt (fun t ↦ ghizzettiPoissonIntegral a b h t φ)
      (∑' n : ℕ, fourierModeR1 (annulusRadiusQ a b) h n s φ) s := by
  set q := annulusRadiusQ a b
  have hq0 : 0 < q := annulusRadiusQ_pos hb hba; have hq1 : q < 1 := annulusRadiusQ_lt_one hb hba
  have hu := summable_fourierModeMaj hr0_pos hq2_lt (hs.1.trans hs.2) hr1_lt h
  have hev : (fun t ↦ ghizzettiPoissonIntegral a b h t φ) =ᶠ[𝓝 s]
      fun t ↦ (1 / (2 * Real.pi)) * (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ) +
        ∑' n : ℕ, fourierModeTerm q h n t φ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact ghizzettiPoissonIntegral_eq_fourier_series_Ioo hb hba
      ⟨hq2_lt.trans ht.1, ht.2.trans hr1_lt⟩ hh φ
  have hd := hasDerivAt_tsum_on isOpen_Ioo isPreconnected_Ioo hs hu
    (fun n _ hy ↦ (fourierMode_majorant_bounds hq0.le hq1 hr0_pos hy hh φ n).1)
    (fun n _ hy ↦ (fourierMode_majorant_bounds hq0.le hq1 hr0_pos hy hh φ n).2.1)
    (fun n _ hy ↦ (fourierMode_hasDerivAt_r q h n (hr0_pos.trans hy.1).ne' φ).1)
  exact (hd.const_add _).congr_of_eventuallyEq hev

/-- Oddness of the radial derivative of `ghizzettiPoissonIntegral` along the inner focal circle
$r = q$ for $0 < b < a$ and interval-integrable boundary data $h$. -/
theorem deriv_r_ghizzettiPoissonIntegral_q_neg_angle {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (θ : ℝ) :
    deriv (fun r ↦ ghizzettiPoissonIntegral a b h r (-θ)) (annulusRadiusQ a b) =
      -deriv (fun r ↦ ghizzettiPoissonIntegral a b h r θ) (annulusRadiusQ a b) := by
  set q := annulusRadiusQ a b
  have hq0 : 0 < q := annulusRadiusQ_pos hb hba; have hq1 : q < 1 := annulusRadiusQ_lt_one hb hba
  have hq2_lt_q : q ^ 2 < q := by nlinarith
  set r₀ := (q ^ 2 + q) / 2; set r₁ := (q + 1) / 2
  have hq_mem : q ∈ Set.Ioo r₀ r₁ := ⟨by dsimp [r₀]; linarith, by dsimp [r₁]; linarith⟩
  have hderiv_q : ∀ φ : ℝ, deriv (fun s ↦ ghizzettiPoissonIntegral a b h s φ) q =
      ∑' n : ℕ, fourierModeR1 q h n q φ := fun φ ↦
    (hasDerivAt_r_ghizzettiPoissonIntegral hb hba (by dsimp [r₀]; positivity)
      (by dsimp [r₀]; linarith) (by dsimp [r₁]; linarith) hq_mem hh φ).deriv
  rw [hderiv_q (-θ), hderiv_q θ, ← tsum_neg]; refine tsum_congr fun n ↦ ?_
  set k := n + 1
  have hcos_zero : ∀ φ : ℝ, laurentR1 (q ^ (2 * k)) k q * Real.cos (k * φ) = 0 := fun φ ↦ by
    have hd : HasDerivAt (fun r ↦ ghizzettiCosMode q k r φ)
        (laurentR1 (q ^ (2 * k)) k q * Real.cos (k * φ)) q :=
      (hasDerivAt_laurentR (q ^ (2 * k)) k hq0.ne').mul_const _
    exact hd.deriv ▸ deriv_r_ghizzettiCosMode_q hq0.ne' k φ
  dsimp only [fourierModeR1]
  rw [mul_assoc (ghizzettiFourierA q h k), hcos_zero (-θ), mul_zero, zero_add,
    mul_assoc (ghizzettiFourierA q h k), hcos_zero θ, mul_zero, zero_add, mul_neg, Real.sin_neg,
    mul_neg]

/-- Interior polar harmonicity of `ghizzettiPoissonIntegral` on the open annulus $q < r < 1$ for
$0 < b < a$ and interval-integrable boundary data $h$. -/
theorem polarLaplacian_ghizzettiPoissonIntegral {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : r ∈ Set.Ioo (annulusRadiusQ a b) 1) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (θ : ℝ) :
    polarLaplacian (ghizzettiPoissonIntegral a b h) r θ = 0 := by
  set q := annulusRadiusQ a b
  have hq0 : 0 < q := annulusRadiusQ_pos hb hba; have hq1 : q < 1 := annulusRadiusQ_lt_one hb hba
  have hq2_lt_q : q ^ 2 < q := by nlinarith
  set r₀ := (q ^ 2 + q) / 2; set r₁ := (r + 1) / 2
  have hr0_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hq2_lt : q ^ 2 < r₀ := by dsimp [r₀]; linarith
  have hr1_lt : r₁ < 1 := by dsimp [r₁]; linarith [hr.2]
  have hr_mem : r ∈ Set.Ioo r₀ r₁ :=
    ⟨by dsimp [r₀]; linarith [hr.1], by dsimp [r₁]; linarith [hr.2]⟩
  have hr_pos : 0 < r := hr0_pos.trans hr_mem.1
  have hu := summable_fourierModeMaj hr0_pos hq2_lt (hr_mem.1.trans hr_mem.2) hr1_lt h
  have hd_r_all : ∀ s ∈ Set.Ioo r₀ r₁,
      HasDerivAt (fun t ↦ ghizzettiPoissonIntegral a b h t θ)
        (∑' n : ℕ, fourierModeR1 q h n s θ) s := fun s hs ↦
    hasDerivAt_r_ghizzettiPoissonIntegral hb hba hr0_pos hq2_lt hr1_lt hs hh θ
  have hd_rr : HasDerivAt (fun s ↦ deriv (fun t ↦ ghizzettiPoissonIntegral a b h t θ) s)
      (∑' n : ℕ, fourierModeR2 q h n r θ) r := by
    have hev : (fun s ↦ deriv (fun t ↦ ghizzettiPoissonIntegral a b h t θ) s) =ᶠ[𝓝 r]
        fun s ↦ ∑' n : ℕ, fourierModeR1 q h n s θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hr_mem] with s hs using (hd_r_all s hs).deriv
    have hd := hasDerivAt_tsum_on isOpen_Ioo isPreconnected_Ioo hr_mem hu
      (fun n _ hy ↦ (fourierMode_majorant_bounds hq0.le hq1 hr0_pos hy hh θ n).2.1)
      (fun n _ hy ↦ (fourierMode_majorant_bounds hq0.le hq1 hr0_pos hy hh θ n).2.2.1)
      (fun n _ hy ↦ (fourierMode_hasDerivAt_r q h n (hr0_pos.trans hy.1).ne' θ).2)
    exact hd.congr_of_eventuallyEq hev
  have hd_θ_all : ∀ φ : ℝ, HasDerivAt (fun ψ ↦ ghizzettiPoissonIntegral a b h r ψ)
      (∑' n : ℕ, fourierModeTheta1 q h n r φ) φ := fun φ ↦ by
    rw [show (fun ψ ↦ ghizzettiPoissonIntegral a b h r ψ) =
        fun ψ ↦ (1 / (2 * Real.pi)) * (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ) +
          ∑' n : ℕ, fourierModeTerm q h n r ψ from
      funext fun ψ ↦ ghizzettiPoissonIntegral_eq_fourier_series_Ioo hb hba
        ⟨hq2_lt.trans hr_mem.1, hr_mem.2.trans hr1_lt⟩ hh ψ]
    exact (hasDerivAt_tsum_on isOpen_univ isPreconnected_univ (Set.mem_univ φ) hu
      (fun n y _ ↦ (fourierMode_majorant_bounds hq0.le hq1 hr0_pos hr_mem hh y n).1)
      (fun n y _ ↦ (fourierMode_majorant_bounds hq0.le hq1 hr0_pos hr_mem hh y n).2.2.2.1)
      (fun n y _ ↦ (fourierMode_hasDerivAt_theta q h n r y).1)).const_add _
  have hd_θθ : HasDerivAt (fun φ ↦ deriv (fun ψ ↦ ghizzettiPoissonIntegral a b h r ψ) φ)
      (∑' n : ℕ, fourierModeTheta2 q h n r θ) θ := by
    rw [show (fun φ ↦ deriv (fun ψ ↦ ghizzettiPoissonIntegral a b h r ψ) φ) =
        fun φ ↦ ∑' n : ℕ, fourierModeTheta1 q h n r φ from funext fun φ ↦ (hd_θ_all φ).deriv]
    exact hasDerivAt_tsum_on isOpen_univ isPreconnected_univ (Set.mem_univ θ) hu
      (fun n y _ ↦ (fourierMode_majorant_bounds hq0.le hq1 hr0_pos hr_mem hh y n).2.2.2.1)
      (fun n y _ ↦ (fourierMode_majorant_bounds hq0.le hq1 hr0_pos hr_mem hh y n).2.2.2.2)
      (fun n y _ ↦ (fourierMode_hasDerivAt_theta q h n r y).2)
  rw [polarLaplacian_def, hd_rr.deriv, (hd_r_all r hr_mem).deriv, hd_θθ.deriv]
  have hb_θ := fourierMode_majorant_bounds hq0.le hq1 hr0_pos hr_mem hh θ
  have hs1 : Summable (fun n : ℕ ↦ fourierModeR2 q h n r θ) :=
    Summable.of_norm_bounded hu fun n ↦ Real.norm_eq_abs _ ▸ (hb_θ n).2.2.1
  have hs2 : Summable (fun n : ℕ ↦ fourierModeR1 q h n r θ) :=
    Summable.of_norm_bounded hu fun n ↦ Real.norm_eq_abs _ ▸ (hb_θ n).2.1
  have hs3 : Summable (fun n : ℕ ↦ fourierModeTheta2 q h n r θ) :=
    Summable.of_norm_bounded hu fun n ↦ Real.norm_eq_abs _ ▸ (hb_θ n).2.2.2.2
  have hm2 : (1 / r) * (∑' n : ℕ, fourierModeR1 q h n r θ) =
      ∑' n : ℕ, (1 / r) * fourierModeR1 q h n r θ := tsum_mul_left.symm
  have hm3 : (1 / r ^ 2) * (∑' n : ℕ, fourierModeTheta2 q h n r θ) =
      ∑' n : ℕ, (1 / r ^ 2) * fourierModeTheta2 q h n r θ := tsum_mul_left.symm
  rw [hm2, hm3, ← hs1.tsum_add (hs2.mul_left _),
    ← (hs1.add (hs2.mul_left _)).tsum_add (hs3.mul_left _)]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  set k := n + 1
  have hid1 := laurentR2_add_div_laurentR1 (q ^ (2 * k)) k hr_pos.ne'
  have hid2 := laurentR2_add_div_laurentR1 (-q ^ (2 * k)) k hr_pos.ne'
  dsimp only [fourierModeR2, fourierModeR1, fourierModeTheta2, fourierModeTerm,
    ghizzettiCosMode, ghizzettiSinMode, laurentR] at hid1 hid2 ⊢
  rw [neg_div] at hid2
  linear_combination (ghizzettiFourierA q h k * Real.cos (k * θ)) * hid1 +
    (ghizzettiFourierB q h k * Real.sin (k * θ)) * hid2

private lemma continuous_classicalPoissonKernel_comp {X : Type*} [TopologicalSpace X]
    {ρ ψ : X → ℝ} (hρ : Continuous ρ) (hψ : Continuous ψ) (hρ1 : ∀ x, |ρ x| < 1) :
    Continuous (fun x ↦ classicalPoissonKernel (ρ x) (ψ x)) := by
  simp only [classicalPoissonKernel_def]
  refine continuous_const.mul ((continuous_const.sub (hρ.pow 2)).div ?_
    fun x ↦ (one_sub_two_mul_cos_add_sq_pos (hρ1 x) (ψ x)).ne')
  exact (continuous_const.sub ((continuous_const.mul hρ).mul (Real.continuous_cos.comp hψ))).add
    (hρ.pow 2)

private lemma integral_classicalPoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ u in (-Real.pi)..Real.pi, classicalPoissonKernel r u) = 1 := by
  have hw : (r : ℂ) ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by simp [abs_of_nonneg hr0, hr1]
  have hca := TauCeti.circleAverage_poissonKernel hw
  rw [Real.circleAverage_def, smul_eq_mul] at hca
  have hker : ∀ θ : ℝ, classicalPoissonKernel r θ =
      (2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (circleMap 0 1 θ) := fun θ ↦ by
    have h0 := classicalPoissonKernel_eq_poissonKernel r 0 θ
    simp only [zero_sub, classicalPoissonKernel_neg_angle, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, one_div] at h0
    simpa [circleMap_zero] using h0
  have hint0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), classicalPoissonKernel r θ) = 1 := by
    simp_rw [hker, intervalIntegral.integral_const_mul]; exact hca
  have hsh :=
    Function.Periodic.intervalIntegral_add_eq (classicalPoissonKernel_add_two_pi r) (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hsh
  exact hsh.trans hint0

private lemma integral_classicalPoissonKernel_shift {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (r θ : ℝ) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * classicalPoissonKernel r (θ - τ)) =
      ∫ u in (-Real.pi)..Real.pi, h (θ + u) * classicalPoissonKernel r u := by
  let g : ℝ → ℝ := fun τ ↦ h τ * classicalPoissonKernel r (θ - τ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun τ ↦ by
    dsimp only [g]
    rw [hper τ, show θ - τ = θ - (τ + 2 * Real.pi) + 2 * Real.pi by ring,
      classicalPoissonKernel_add_two_pi]
  have hsh := hg_per.intervalIntegral_add_eq 0 (θ - Real.pi)
  rw [zero_add, show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring,
    show θ - Real.pi = θ + -Real.pi by ring, ← intervalIntegral.integral_comp_add_left g θ] at hsh
  refine hsh.trans (intervalIntegral.integral_congr fun u _ ↦ ?_)
  dsimp only [g]; rw [show θ - (θ + u) = -u by ring, classicalPoissonKernel_neg_angle]

private noncomputable def classicalPoissonExt (h : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  if r = 1 then h θ else ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * classicalPoissonKernel r (θ - τ)

private lemma continuousOn_classicalPoissonExt {q : ℝ} (hq0 : 0 < q) {h : ℝ → ℝ}
    (hh : Continuous h) (hper : Function.Periodic h (2 * Real.pi)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ classicalPoissonExt h p.1 p.2) (Set.Icc q 1 ×ˢ Set.univ) := by
  rintro ⟨r₀, θ₀⟩ hp₀
  have hqr₀ : q ≤ r₀ := hp₀.1.1; have hr₀_le1 : r₀ ≤ 1 := hp₀.1.2
  rcases lt_or_eq_of_le hr₀_le1 with hr₀_lt | rfl
  · set R₁ := (r₀ + 1) / 2
    have hr₀_pos : 0 < r₀ := hq0.trans_le hqr₀; have hR₁_lt : R₁ < 1 := by dsimp [R₁]; linarith
    let rc : ℝ → ℝ := fun s ↦ max 0 (min R₁ s)
    have hrc_cont : Continuous rc := continuous_const.max (continuous_const.min continuous_id)
    have hrc_lt : ∀ s, |rc s| < 1 := fun s ↦ abs_lt.mpr
      ⟨by dsimp [rc]; linarith [le_max_left 0 (min R₁ s)],
        (max_le (by dsimp [R₁]; positivity) (min_le_left R₁ s)).trans_lt hR₁_lt⟩
    let F : ℝ × ℝ → ℝ := fun p ↦
      ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * classicalPoissonKernel (rc p.1) (p.2 - τ)
    have hF_cont : Continuous F :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hh.comp continuous_snd).mul (continuous_classicalPoissonKernel_comp
          (hrc_cont.comp (continuous_fst.comp continuous_fst))
          ((continuous_snd.comp continuous_fst).sub continuous_snd) fun x ↦ hrc_lt x.1.1)) _ _
    have heq : ∀ p : ℝ × ℝ, q ≤ p.1 → p.1 < R₁ → classicalPoissonExt h p.1 p.2 = F p :=
      fun p hqp hpR ↦ by
        have hrc_eq : rc p.1 = p.1 := by
          dsimp [rc]; rw [min_eq_right hpR.le, max_eq_right (hq0.le.trans hqp)]
        simp only [classicalPoissonExt, (hpR.trans hR₁_lt).ne, ↓reduceIte, F, hrc_eq]
    refine hF_cont.continuousWithinAt.congr_of_eventuallyEq ?_
      (heq (r₀, θ₀) hqr₀ (by dsimp [R₁]; linarith))
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.prod isOpen_univ).mem_nhds
      ⟨show r₀ < R₁ by dsimp [R₁]; linarith, trivial⟩), self_mem_nhdsWithin] with p hp_open hp_mem
      using heq p hp_mem.1.1 hp_open.1
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hθ_close⟩ := Metric.continuousAt_iff.mp hh.continuousAt (ε / 2) (half_pos hε)
    set δ := min (δ₁ / 2) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos Real.pi_pos)
    have hδ_lt_pi : δ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
    have hsin2_pos : 0 < Real.sin δ ^ 2 := sq_pos_of_pos hsin_pos
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_Icc (a := θ₀ - 2 * Real.pi) (b := θ₀ + 2 * Real.pi)).exists_bound_of_continuousOn
        (hh.sub continuous_const).continuousOn
    set M := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    set η := min δ (ε * Real.sin δ ^ 2 / (8 * M))
    refine ⟨η, lt_min hδ_pos (by positivity), fun ⟨r, θ⟩ hp hdist ↦ ?_⟩
    have hqr : q ≤ r := hp.1.1; have hr_le1 : r ≤ 1 := hp.1.2; rw [Prod.dist_eq] at hdist
    have hr_dist : |r - 1| < η := Real.dist_eq r 1 ▸ (le_max_left _ _).trans_lt hdist
    have hθ_dist : |θ - θ₀| < η := Real.dist_eq θ θ₀ ▸ (le_max_right _ _).trans_lt hdist
    have hη_le_δ : η ≤ δ := min_le_left _ _; simp only [classicalPoissonExt, ↓reduceIte]
    have hδ_le_δ₁ : 2 * δ ≤ δ₁ := by linarith [min_le_left (δ₁ / 2) (Real.pi / 2)]
    rcases eq_or_lt_of_le hr_le1 with rfl | hr1
    · simp only [↓reduceIte]
      exact (hθ_close (by rw [Real.dist_eq]; linarith)).trans (half_lt_self hε)
    · simp only [hr1.ne, ↓reduceIte, Real.dist_eq]; have hr0 : 0 < r := hq0.trans_le hqr
      have hpk_cont : Continuous (classicalPoissonKernel r) :=
        continuous_classicalPoissonKernel_comp continuous_const continuous_id
          fun _ ↦ abs_lt.mpr ⟨by linarith, hr1⟩
      have hc_int1 : Continuous (fun u ↦ h (θ + u) * classicalPoissonKernel r u) :=
        (hh.comp (continuous_const.add continuous_id)).mul hpk_cont
      have hint2 := (hpk_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi).const_mul (h θ₀)
      have hdiff_eq : (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * classicalPoissonKernel r (θ - τ)) -
          h θ₀ = ∫ u in (-Real.pi)..Real.pi, (h (θ + u) - h θ₀) * classicalPoissonKernel r u := by
        rw [integral_classicalPoissonKernel_shift hper r θ]
        conv_lhs => rhs; rw [← mul_one (h θ₀), ← integral_classicalPoissonKernel hr0.le hr1,
          ← intervalIntegral.integral_const_mul]
        rw [← intervalIntegral.integral_sub (hc_int1.intervalIntegrable _ _) hint2]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hdiff_eq, ← Real.norm_eq_abs]; set C_tail := M * (1 - r) / (Real.pi * Real.sin δ ^ 2)
      have hbnd : ∀ u ∈ Set.Ioc (-Real.pi) Real.pi,
          ‖(h (θ + u) - h θ₀) * classicalPoissonKernel r u‖ ≤
            (ε / 2) * classicalPoissonKernel r u + C_tail := fun u hu ↦ by
        have hpk_pos := classicalPoissonKernel_pos (abs_lt.mpr ⟨by linarith, hr1⟩) u
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpk_pos]
        have hC_nn : 0 ≤ C_tail := by dsimp [C_tail]; positivity
        rcases lt_or_ge |u| δ with hu_lt | hu_ge
        · have hd : dist (θ + u) θ₀ < δ₁ := by
            rw [Real.dist_eq, show θ + u - θ₀ = (θ - θ₀) + u by ring]
            linarith [abs_add_le (θ - θ₀) u]
          linarith [mul_le_mul_of_nonneg_right (Real.dist_eq _ _ ▸ hθ_close hd).le hpk_pos.le]
        · obtain ⟨h1, h2⟩ := abs_lt.mp (hθ_dist.trans_le (hη_le_δ.trans hδ_lt_pi.le))
          have hM_le : |h (θ + u) - h θ₀| ≤ M := (Real.norm_eq_abs _ ▸
            hM₀ (θ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans (le_max_left _ _)
          have hcos_le : Real.cos u ≤ Real.cos δ := Real.cos_abs u ▸
            Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le (abs_le.mpr ⟨hu.1.le, hu.2⟩) hu_ge
          have hden_ge : Real.sin δ ^ 2 ≤ 1 - 2 * r * Real.cos u + r ^ 2 := by
            have hid : 1 - 2 * r * Real.cos δ + r ^ 2 = (r - Real.cos δ) ^ 2 + Real.sin δ ^ 2 := by
              linear_combination -(Real.cos_sq_add_sin_sq δ)
            nlinarith [sq_nonneg (r - Real.cos δ)]
          have hpk_le : classicalPoissonKernel r u ≤ (1 - r) / (Real.pi * Real.sin δ ^ 2) := by
            rw [classicalPoissonKernel_def]
            refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (show 1 - r ^ 2 ≤ 2 * (1 - r) by nlinarith) hsin2_pos hden_ge)
              (by positivity)).trans_eq ?_
            have := Real.pi_pos.ne'; have := hsin_pos.ne'; field_simp
          have hprod : |h (θ + u) - h θ₀| * classicalPoissonKernel r u ≤ C_tail :=
            (mul_le_mul hM_le hpk_le hpk_pos.le hM_pos.le).trans_eq (by dsimp [C_tail]; ring)
          linarith [mul_nonneg (half_pos hε).le hpk_pos.le]
      have hg1_int :=
        (hpk_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi).const_mul (ε / 2)
      have hg2_int := (continuous_const (y := C_tail)).intervalIntegrable (μ := volume)
        (-Real.pi) Real.pi
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
        (Filter.Eventually.of_forall hbnd) (hg1_int.add hg2_int)
      rw [intervalIntegral.integral_add hg1_int hg2_int, intervalIntegral.integral_const_mul,
        integral_classicalPoissonKernel hr0.le hr1, intervalIntegral.integral_const,
        smul_eq_mul] at hint_le
      have h1r : 1 - r < ε * Real.sin δ ^ 2 / (8 * M) := by
        linarith [abs_sub_comm r 1 ▸ hr_dist, abs_of_pos (sub_pos.mpr hr1),
          min_le_right δ (ε * Real.sin δ ^ 2 / (8 * M))]
      have hpi_ne := Real.pi_pos.ne'; have hsin_ne := hsin_pos.ne'; have hM_ne := hM_pos.ne'
      have heq_c : (Real.pi - -Real.pi) * C_tail = (2 * M / Real.sin δ ^ 2) * (1 - r) := by
        dsimp [C_tail]; field_simp; ring
      have hlt := mul_lt_mul_of_pos_left h1r (show 0 < 2 * M / Real.sin δ ^ 2 by positivity)
      have hrhs : (2 * M / Real.sin δ ^ 2) * (ε * Real.sin δ ^ 2 / (8 * M)) = ε / 4 := by
        field_simp; ring
      linarith

private lemma abs_classicalPoissonKernel_sub_le {q ρ : ℝ} (hq1 : q < 1) (hρ0 : 0 ≤ ρ)
    (hρq : ρ ≤ q) (ψ : ℝ) :
    |classicalPoissonKernel ρ ψ - 1 / (2 * Real.pi)| ≤
      (2 / (Real.pi * (1 - q) ^ 2)) * ρ := by
  have hρ1 : ρ < 1 := hρq.trans_lt hq1
  have hden_pos := one_sub_two_mul_cos_add_sq_pos (abs_lt.mpr ⟨by linarith, hρ1⟩) ψ
  have hden_ge : (1 - q) ^ 2 ≤ 1 - 2 * ρ * Real.cos ψ + ρ ^ 2 := by
    have := mul_le_of_le_one_right hρ0 (Real.cos_le_one ψ)
    nlinarith [sq_le_sq' (by linarith : -(1 - ρ) ≤ 1 - q) (by linarith)]
  have hdiff : classicalPoissonKernel ρ ψ - 1 / (2 * Real.pi) =
      (2 * ρ * Real.cos ψ - 2 * ρ ^ 2) / (2 * Real.pi * (1 - 2 * ρ * Real.cos ψ + ρ ^ 2)) := by
    rw [classicalPoissonKernel_def]
    have := Real.pi_pos.ne'; have := hden_pos.ne'; field_simp; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hden_pos)]
  have hnum : |2 * ρ * Real.cos ψ - 2 * ρ ^ 2| ≤ 4 * ρ := by
    refine (abs_sub (2 * ρ * Real.cos ψ) (2 * ρ ^ 2)).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ρ),
      abs_of_nonneg (by positivity : 0 ≤ 2 * ρ ^ 2)]
    nlinarith [Real.abs_cos_le_one ψ]
  refine (div_le_div₀ (by positivity) hnum
    (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos (sub_pos.mpr hq1)))
    (mul_le_mul_of_nonneg_left hden_ge (by positivity))).trans_eq (by field_simp; ring)

private lemma abs_imageKernelTerm_le {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqr : q ≤ r)
    (hr1 : r ≤ 1) (θ τ : ℝ) (j : ℕ) :
    |imageKernelTerm q r θ τ j| ≤ (8 / (Real.pi * (1 - q) ^ 2)) * (q ^ 4) ^ j := by
  have b1 := image_radius_div_bounds hq0 hq1 hqr (m := 2 * (2 * j + 1)) (by omega)
  have b2 := image_radius_mul_bounds hq0 hq1 hqr hr1 (m := 2 * (2 * j + 1)) (by omega)
  have b3 := image_radius_div_bounds hq0 hq1 hqr (m := 4 * (j + 1)) (by omega)
  have b4 := image_radius_mul_bounds hq0 hq1 hqr hr1 (m := 4 * (j + 1)) (by omega)
  set B := (2 / (Real.pi * (1 - q) ^ 2)) * (q ^ 4) ^ j
  have hdom : ∀ ρ ψ : ℝ, 0 ≤ ρ → ρ ≤ q ^ (4 * j + 1) →
      |classicalPoissonKernel ρ ψ - 1 / (2 * Real.pi)| ≤ B := fun ρ ψ hρ0 hρle ↦ by
    have hq4j : q ^ (4 * j + 1) ≤ (q ^ 4) ^ j := by
      rw [pow_add, pow_mul, pow_one]
      exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hq0.le 4) j) hq1.le
    have hρq : ρ ≤ q := hρle.trans
      (by simpa using pow_le_pow_of_le_one hq0.le hq1.le (by omega : 1 ≤ 4 * j + 1))
    exact (abs_classicalPoissonKernel_sub_le hq1 hρ0 hρq ψ).trans
      (mul_le_mul_of_nonneg_left (hρle.trans hq4j) (by positivity))
  have h1 := hdom _ (θ + τ) b1.1.le (by convert b1.2.1 using 2; omega)
  have h2 := hdom _ (θ + τ) b2.1.le (b2.2.1.trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)))
  have h3 := hdom _ (θ - τ) b3.1.le (b3.2.1.trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)))
  have h4 := hdom _ (θ - τ) b4.1.le (b4.2.1.trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)))
  set P1 := classicalPoissonKernel (q ^ (2 * (2 * j + 1)) / r) (θ + τ) - 1 / (2 * Real.pi)
  set P2 := classicalPoissonKernel (r * q ^ (2 * (2 * j + 1))) (θ + τ) - 1 / (2 * Real.pi)
  set P3 := classicalPoissonKernel (q ^ (4 * (j + 1)) / r) (θ - τ) - 1 / (2 * Real.pi)
  set P4 := classicalPoissonKernel (r * q ^ (4 * (j + 1))) (θ - τ) - 1 / (2 * Real.pi)
  rw [show imageKernelTerm q r θ τ j = P1 - P2 - P3 + P4 by
      dsimp [imageKernelTerm, P1, P2, P3, P4]; ring,
    show (8 / (Real.pi * (1 - q) ^ 2)) * (q ^ 4) ^ j = 4 * B by dsimp [B]; ring]
  linarith [abs_add_le (P1 - P2 - P3) P4, abs_sub (P1 - P2) P3, abs_sub P1 P2]

/-- Continuity of `ghizzettiPoissonExt` on the closed strip $[q, 1] \times \mathbb{R}$ for
$0 < b < a$ and continuous $2\pi$-periodic boundary data $h$. -/
theorem continuousOn_ghizzettiPoissonExt {a b : ℝ} (hb : 0 < b) (hba : b < a) {h : ℝ → ℝ}
    (hh : Continuous h) (hper : Function.Periodic h (2 * Real.pi)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ghizzettiPoissonExt a b h p.1 p.2)
      (Set.Icc (annulusRadiusQ a b) 1 ×ˢ Set.univ) := by
  set q := annulusRadiusQ a b
  have hq0 : 0 < q := annulusRadiusQ_pos hb hba; have hq1 : q < 1 := annulusRadiusQ_lt_one hb hba
  let rc : ℝ → ℝ := fun s ↦ max q (min 1 s)
  have hrc_cont : Continuous rc := continuous_const.max (continuous_const.min continuous_id)
  have hrc_q : ∀ s, q ≤ rc s := fun s ↦ le_max_left _ _
  have hrc_1 : ∀ s, rc s ≤ 1 := fun s ↦ max_le hq1.le (min_le_left _ _)
  have hrc_pos : ∀ s, 0 < rc s := fun s ↦ hq0.trans_le (hrc_q s)
  let T : ℕ → (ℝ × ℝ) × ℝ → ℝ := fun j x ↦ imageKernelTerm q (rc x.1.1) x.1.2 x.2 j
  have hT_cont : ∀ j : ℕ, Continuous (T j) := fun j ↦ by
    have hr_c : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ rc x.1.1) :=
      hrc_cont.comp (continuous_fst.comp continuous_fst)
    have hdiv := fun (m : ℕ) (hm : 2 ≤ m) (ψ : (ℝ × ℝ) × ℝ → ℝ) (hψ : Continuous ψ) ↦ by
      have hr_m : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ q ^ m / rc x.1.1) :=
        continuous_const.div hr_c fun x ↦ (hrc_pos x.1.1).ne'
      refine continuous_classicalPoissonKernel_comp hr_m hψ fun x ↦ ?_
      have b := image_radius_div_bounds hq0 hq1 (hrc_q x.1.1) hm
      exact abs_lt.mpr ⟨by linarith [b.1], b.2.2⟩
    have hmul := fun (m : ℕ) (hm : 1 ≤ m) (ψ : (ℝ × ℝ) × ℝ → ℝ) (hψ : Continuous ψ) ↦ by
      have hr_m : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ rc x.1.1 * q ^ m) := hr_c.mul continuous_const
      refine continuous_classicalPoissonKernel_comp hr_m hψ fun x ↦ ?_
      have b := image_radius_mul_bounds hq0 hq1 (hrc_q x.1.1) (hrc_1 x.1.1) hm
      exact abs_lt.mpr ⟨by linarith [b.1], b.2.2⟩
    have hθ_p : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ x.1.2 + x.2) :=
      (continuous_snd.comp continuous_fst).add continuous_snd
    have hθ_m : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ x.1.2 - x.2) :=
      (continuous_snd.comp continuous_fst).sub continuous_snd
    exact Continuous.add (Continuous.sub (Continuous.sub (hdiv _ (by omega) _ hθ_p)
      (hmul _ (by omega) _ hθ_p)) (hdiv _ (by omega) _ hθ_m)) (hmul _ (by omega) _ hθ_m)
  have hu : Summable (fun j : ℕ ↦ (8 / (Real.pi * (1 - q) ^ 2)) * (q ^ 4) ^ j) :=
    (summable_geometric_of_lt_one (pow_nonneg hq0.le 4)
      (pow_lt_one₀ hq0.le hq1 (by norm_num))).mul_left _
  have hS_cont : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ ∑' j : ℕ, T j x) :=
    continuous_tsum hT_cont hu fun j x ↦
      Real.norm_eq_abs _ ▸ abs_imageKernelTerm_le hq0 hq1 (hrc_q x.1.1) (hrc_1 x.1.1) x.1.2 x.2 j
  let imgInt : ℝ × ℝ → ℝ := fun p ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ∑' j : ℕ, T j (p, τ)
  have himg_cont : Continuous imgInt :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hh.comp continuous_snd).mul hS_cont) _ _
  refine ((continuousOn_classicalPoissonExt hq0 hh hper).add himg_cont.continuousOn).congr ?_
  rintro ⟨r, θ⟩ hp; have hqr : q ≤ r := hp.1.1; have hr_le1 : r ≤ 1 := hp.1.2
  have hrc_eq : rc r = r := by dsimp [rc]; rw [min_eq_right hr_le1, max_eq_right hqr]
  simp only [Pi.add_apply, imgInt, T, hrc_eq]
  rcases eq_or_lt_of_le hr_le1 with rfl | hr1
  · have hzero : ∀ τ j, imageKernelTerm q 1 θ τ j = 0 := fun _ _ ↦ by simp [imageKernelTerm]
    simp [ghizzettiPoissonExt, classicalPoissonExt, hzero]
  · simp only [ghizzettiPoissonExt, classicalPoissonExt, hr1.ne, ↓reduceIte,
      ghizzettiPoissonIntegral]
    change (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ghizzettiKernel q r θ τ) = _
    have hker : ∀ τ, h τ * ghizzettiKernel q r θ τ =
        h τ * classicalPoissonKernel r (θ - τ) + h τ * ∑' j : ℕ, imageKernelTerm q r θ τ j :=
      fun τ ↦ by
        rw [ghizzettiKernel_eq_classicalPoissonKernel_series hq0 hqr hr1 θ τ]
        dsimp only [imageKernelTerm]; ring
    have hc1 : Continuous (fun τ ↦ h τ * classicalPoissonKernel r (θ - τ)) :=
      hh.mul (continuous_classicalPoissonKernel_comp continuous_const
        (continuous_const.sub continuous_id) fun _ ↦
          abs_lt.mpr ⟨by linarith [hq0.trans_le hqr], hr1⟩)
    have hc2 : Continuous (fun τ ↦ h τ * ∑' j : ℕ, T j ((r, θ), τ)) :=
      hh.mul (hS_cont.comp (continuous_const.prodMk continuous_id))
    have hint2 : IntervalIntegrable (fun τ ↦ h τ * ∑' j : ℕ, imageKernelTerm q r θ τ j)
        volume 0 (2 * Real.pi) := by
      simpa only [T, hrc_eq] using hc2.intervalIntegrable 0 (2 * Real.pi)
    simp_rw [hker]; exact intervalIntegral.integral_add (hc1.intervalIntegrable _ _) hint2

/-- Complete solution of the transformed Dirichlet problem on the annulus
$\{(r, \theta) : q < r < 1\}$ for $0 < b < a$ and continuous $2\pi$-periodic boundary data $h$:
`ghizzettiPoissonIntegral` is polar-harmonic on $q < r < 1$, extends continuously to
$[q, 1] \times \mathbb{R}$ with outer trace $h$ on $r = 1$, and satisfies even trace and odd radial
derivative along the inner focal circle $r = q$. -/
theorem ghizzetti_dirichlet_solution {a b : ℝ} (hb : 0 < b) (hba : b < a) {h : ℝ → ℝ}
    (hh : Continuous h) (hper : Function.Periodic h (2 * Real.pi)) :
    (∀ r ∈ Set.Ioo (annulusRadiusQ a b) 1, ∀ θ,
        polarLaplacian (ghizzettiPoissonIntegral a b h) r θ = 0) ∧
      (ContinuousOn (fun p : ℝ × ℝ ↦ ghizzettiPoissonExt a b h p.1 p.2)
          (Set.Icc (annulusRadiusQ a b) 1 ×ˢ Set.univ) ∧
        ∀ θ, ghizzettiPoissonExt a b h 1 θ = h θ) ∧
      (∀ θ, ghizzettiPoissonIntegral a b h (annulusRadiusQ a b) (-θ) =
        ghizzettiPoissonIntegral a b h (annulusRadiusQ a b) θ) ∧
      ∀ θ, deriv (fun r ↦ ghizzettiPoissonIntegral a b h r (-θ)) (annulusRadiusQ a b) =
        -deriv (fun r ↦ ghizzettiPoissonIntegral a b h r θ) (annulusRadiusQ a b) :=
  ⟨fun _ hr θ ↦ polarLaplacian_ghizzettiPoissonIntegral hb hba hr (hh.intervalIntegrable _ _) θ,
    ⟨continuousOn_ghizzettiPoissonExt hb hba hh hper, ghizzettiPoissonExt_one a b h⟩,
    ghizzettiPoissonIntegral_q_neg_angle a b h,
    deriv_r_ghizzettiPoissonIntegral_q_neg_angle hb hba (hh.intervalIntegrable _ _)⟩

end Papers.arxiv_2109_00144
