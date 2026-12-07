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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2109_00144.CholeskyTransform
public import Papers.arxiv_2109_00144.EllipticCoordinates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.NhdsWithin
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Poisson.Series

/-!
# Elliptic-Coordinate Poisson Kernel, Dirichlet Solution, and Annulus Equivalence

This module formalizes the elliptic-coordinate Fourier–Poisson kernel, the complete solution of
the elliptic-coordinate Dirichlet problem, the equivalence with the Ghizzetti circular-annulus
solution, and the formalization errata for Section 4 (`Solution in elliptic coordinates`) and
Section 5 (``) of Manfred Marvin Marchione and Enzo Orsingher, *Hitting
distribution of a correlated planar Brownian motion in a disk* (`arXiv:2109.00144v3`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_00144.ellipticFourierA`, `Papers.arxiv_2109_00144.ellipticFourierD`:
  elliptic cosine and sine Fourier coefficients $A_k$ and $D_k$.
* `Papers.arxiv_2109_00144.ellipticKernel`, `Papers.arxiv_2109_00144.ellipticPoissonIntegral`,
  `Papers.arxiv_2109_00144.ellipticPoissonExt`,
  `Papers.arxiv_2109_00144.ellipticPoissonIntegral_eq_fourier_series`: elliptic Dirichlet
  kernel, Poisson integral, boundary extension to $\eta = \hat{\eta}$, and Fourier series identity.
* `Papers.arxiv_2109_00144.ellipticKernel_zero_even`,
  `Papers.arxiv_2109_00144.ellipticKernel_deriv_zero_odd`,
  `Papers.arxiv_2109_00144.ellipticKernel_pde`,
  `Papers.arxiv_2109_00144.ellipticPoissonIntegral_zero_even`,
  `Papers.arxiv_2109_00144.ellipticPoissonIntegral_deriv_zero_odd`,
  `Papers.arxiv_2109_00144.ellipticPoissonIntegral_pde`,
  `Papers.arxiv_2109_00144.continuousOn_ellipticPoissonExt`,
  `Papers.arxiv_2109_00144.elliptic_dirichlet_solution`: PDE, interfocal symmetries, boundary
  continuity, and full verification of the elliptic-coordinate Dirichlet problem.
* `Papers.arxiv_2109_00144.cosh_ratio_eq_ghizzetti_coeff`,
  `Papers.arxiv_2109_00144.sinh_ratio_eq_ghizzetti_coeff`,
  `Papers.arxiv_2109_00144.ellipticKernel_eq_ghizzetti_series`,
  `Papers.arxiv_2109_00144.ellipticPoissonIntegral_eq_ghizzetti_integral`: equivalence with the
  Ghizzetti circular-annulus Fourier series and integral under $r = q e^\eta$.
* `Papers.arxiv_2109_00144.manuscriptEq21Kernel`,
  `Papers.arxiv_2109_00144.erratum_ellipticthm_counterexample`,
  `Papers.arxiv_2109_00144.erratum_ellipticthm_counterexample_correlated`: formalization
  counterexamples to the swapped/unscaled kernel display in ``.

## Source correspondence

Corresponds to Section 4 and Section 5 (``, line 353) of
`MarchioneOrsingherManuscript.tex` (`arXiv:2109.00144v3`):
* Elliptic Fourier coefficients and series (``, ``,
  lines 295–300): `ellipticFourierA`, `ellipticFourierD`,
  `ellipticPoissonIntegral_eq_fourier_series`.
* Elliptic-coordinate Dirichlet problem (``, ``,
  ``, ``, ``,
  ``): `ellipticKernel`, `ellipticPoissonIntegral`, `ellipticPoissonExt`,
  `ellipticPoissonIntegral_pde`, `ellipticPoissonIntegral_zero_even`,
  `ellipticPoissonIntegral_deriv_zero_odd`, `continuousOn_ellipticPoissonExt`,
  `elliptic_dirichlet_solution`.
* Annulus–elliptic equivalence (``, line 353):
  `cosh_ratio_eq_ghizzetti_coeff`, `sinh_ratio_eq_ghizzetti_coeff`,
  `ellipticKernel_eq_ghizzetti_series`, `ellipticPoissonIntegral_eq_ghizzetti_integral`.

## Formalization Notes

* **Hyperbolic coefficient swap and omitted mode index $k$ in ``
  (`arXiv:2109.00144v3`, Section 4, lines 280–283)**: The displayed kernel writes
  $\frac{\sinh \eta}{\sinh \hat{\eta}} \cos k\varphi \cos k\tau +
  \frac{\cosh \eta}{\cosh \hat{\eta}} \sin k\varphi \sin k\tau$, swapping $\cosh$ and $\sinh$
  and omitting $k$ inside the hyperbolic arguments relative to `` and
  `` (lines 295–300). On $R = 1$, $\rho = 3/5$ with $h(\tau) = \cos(2\tau)$,
  modewise integration yields $g_{\mathrm{ms}}(\eta, \varphi) =
  \frac{\sinh \eta}{\sinh \hat{\eta}} \cos(2\varphi)$, which fails `` and
  `` while the pointwise series fails to be summable at $(0, 0)$
  (`erratum_ellipticthm_counterexample_correlated`, `erratum_ellipticthm_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2109_00144

/-! ### Elliptic Fourier Coefficients, Kernel, and Poisson Integral -/

/-- Elliptic cosine Fourier coefficient
$A_k = \frac{1}{\pi \cosh(k \hat{\eta})} \int_0^{2\pi} h(\tau) \cos(k\tau)\,d\tau$. -/
noncomputable def ellipticFourierA (hatEta : ℝ) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / (Real.pi * Real.cosh (k * hatEta))) *
    ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * Real.cos (k * τ)

/-- Definitional unfolding of `ellipticFourierA`. -/
theorem ellipticFourierA_def (hatEta : ℝ) (h : ℝ → ℝ) (k : ℕ) :
    ellipticFourierA hatEta h k =
      (1 / (Real.pi * Real.cosh (k * hatEta))) *
        ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * Real.cos (k * τ) := rfl

/-- Elliptic sine Fourier coefficient
$D_k = \frac{1}{\pi \sinh(k \hat{\eta})} \int_0^{2\pi} h(\tau) \sin(k\tau)\,d\tau$. -/
noncomputable def ellipticFourierD (hatEta : ℝ) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / (Real.pi * Real.sinh (k * hatEta))) *
    ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * Real.sin (k * τ)

/-- Definitional unfolding of `ellipticFourierD`. -/
theorem ellipticFourierD_def (hatEta : ℝ) (h : ℝ → ℝ) (k : ℕ) :
    ellipticFourierD hatEta h k =
      (1 / (Real.pi * Real.sinh (k * hatEta))) *
        ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * Real.sin (k * τ) := rfl

/-- Elliptic-coordinate Dirichlet kernel
$\frac{1}{2\pi} + \frac{1}{\pi} \sum_{k=1}^{\infty} \left(
\frac{\cosh(k \eta)}{\cosh(k \hat{\eta})} \cos(k \varphi) \cos(k \tau) +
\frac{\sinh(k \eta)}{\sinh(k \hat{\eta})} \sin(k \varphi) \sin(k \tau)\right)$. -/
noncomputable def ellipticKernel (hatEta η φ τ : ℝ) : ℝ :=
  1 / (2 * Real.pi) +
    (1 / Real.pi) * ∑' n : ℕ,
      let k := n + 1
      ((Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.cos (k * φ) * Real.cos (k * τ) +
        (Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * φ) * Real.sin (k * τ))

/-- Definitional unfolding of `ellipticKernel`. -/
theorem ellipticKernel_def (hatEta η φ τ : ℝ) :
    ellipticKernel hatEta η φ τ =
      1 / (2 * Real.pi) +
        (1 / Real.pi) * ∑' n : ℕ,
          let k := n + 1
          ((Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.cos (k * φ) * Real.cos (k * τ) +
            (Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * φ) * Real.sin (k * τ)) :=
  rfl

/-- Elliptic-coordinate Poisson integral $\int_0^{2\pi} h(\tau) K_{\mathrm{ellip}}(\hat{\eta};
\eta, \varphi, \tau)\,d\tau$ on the ellipse of semi-axes $a > b > 0$. -/
noncomputable def ellipticPoissonIntegral (a b : ℝ) (h : ℝ → ℝ) (η φ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ellipticKernel (ellipticHatEta a b) η φ τ

/-- Definitional unfolding of `ellipticPoissonIntegral`. -/
theorem ellipticPoissonIntegral_def (a b : ℝ) (h : ℝ → ℝ) (η φ : ℝ) :
    ellipticPoissonIntegral a b h η φ =
      ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ellipticKernel (ellipticHatEta a b) η φ τ := rfl

/-- Boundary extension of `ellipticPoissonIntegral` to $\eta = \hat{\eta}$ by the boundary data
$h(\varphi)$. -/
noncomputable def ellipticPoissonExt (a b : ℝ) (h : ℝ → ℝ) (η φ : ℝ) : ℝ :=
  if η = ellipticHatEta a b then h φ else ellipticPoissonIntegral a b h η φ

/-- Definitional unfolding of `ellipticPoissonExt`. -/
theorem ellipticPoissonExt_def (a b : ℝ) (h : ℝ → ℝ) (η φ : ℝ) :
    ellipticPoissonExt a b h η φ =
      if η = ellipticHatEta a b then h φ else ellipticPoissonIntegral a b h η φ := rfl

/-- Evaluation of `ellipticPoissonExt` at the outer boundary $\eta = \hat{\eta}$. -/
@[simp, grind =]
theorem ellipticPoissonExt_hatEta (a b : ℝ) (h : ℝ → ℝ) (φ : ℝ) :
    ellipticPoissonExt a b h (ellipticHatEta a b) φ = h φ := by
  simp [ellipticPoissonExt_def]

/-- Evaluation of `ellipticPoissonExt` away from $\eta = \hat{\eta}$. -/
theorem ellipticPoissonExt_of_ne {a b η : ℝ} (h : ℝ → ℝ) (hη : η ≠ ellipticHatEta a b) (φ : ℝ) :
    ellipticPoissonExt a b h η φ = ellipticPoissonIntegral a b h η φ := by
  simp [ellipticPoissonExt_def, hη]

/-! ### Exponential Majorants and Termwise Differentiability of the Kernel -/

private noncomputable def kernelDerivTerm (m : Fin 5) (hatEta η φ τ : ℝ) (n : ℕ) : ℝ :=
  let k : ℝ := ((n + 1 : ℕ) : ℝ);
  match m with
  | 0 => (Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.cos (k * φ) * Real.cos (k * τ) +
      (Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * φ) * Real.sin (k * τ)
  | 1 => (k * Real.sinh (k * η) / Real.cosh (k * hatEta)) * Real.cos (k * φ) * Real.cos (k * τ) +
      (k * Real.cosh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * φ) * Real.sin (k * τ)
  | 2 => (k ^ 2 * Real.cosh (k * η) / Real.cosh (k * hatEta)) *
        Real.cos (k * φ) * Real.cos (k * τ) +
      (k ^ 2 * Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * φ) * Real.sin (k * τ)
  | 3 => -((k * Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.sin (k * φ) * Real.cos (k * τ)) +
      (k * Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.cos (k * φ) * Real.sin (k * τ)
  | 4 => -((k ^ 2 * Real.cosh (k * η) / Real.cosh (k * hatEta)) *
        Real.cos (k * φ) * Real.cos (k * τ)) -
      (k ^ 2 * Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * φ) * Real.sin (k * τ)

private lemma ellipticKernel_eq_tsum_kernelDerivTerm (hatEta η φ τ : ℝ) :
    ellipticKernel hatEta η φ τ =
      1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 0 hatEta η φ τ n := rfl

private lemma hyperbolic_ratio_bounds {hatEta r₀ t : ℝ} (hhat : 0 < hatEta)
    (ht : |t| ≤ r₀) (n : ℕ) :
    let k : ℝ := ((n + 1 : ℕ) : ℝ); let ρ : ℝ := Real.exp (-(hatEta - r₀))
    |Real.cosh (k * t) / Real.cosh (k * hatEta)| ≤ 2 * ρ ^ (n + 1) ∧
      |Real.sinh (k * t) / Real.cosh (k * hatEta)| ≤ 2 * ρ ^ (n + 1) ∧
      |Real.cosh (k * t) / Real.sinh (k * hatEta)| ≤ (2 / (1 - Real.exp (-hatEta))) * ρ ^ (n + 1) ∧
      |Real.sinh (k * t) / Real.sinh (k * hatEta)| ≤
        (2 / (1 - Real.exp (-hatEta))) * ρ ^ (n + 1) := by
  dsimp only
  set k : ℝ := ((n + 1 : ℕ) : ℝ); set ρ : ℝ := Real.exp (-(hatEta - r₀))
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.succ_pos n)
  have htr : -r₀ ≤ t ∧ t ≤ r₀ := abs_le.mp ht
  have hcosh_num : Real.cosh (k * t) ≤ Real.exp (k * r₀) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htr.2 hk_pos.le),
      Real.exp_le_exp.mpr (by nlinarith [htr.1, hk_pos] : -(k * t) ≤ k * r₀)]
  have hsinh_num : |Real.sinh (k * t)| ≤ Real.exp (k * r₀) := by
    rw [abs_le]
    have h2 : -Real.cosh (k * t) ≤ Real.sinh (k * t) := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (k * t)]
    exact ⟨by linarith, (Real.sinh_lt_cosh _).le.trans hcosh_num⟩
  have hcosh_den : Real.exp (k * hatEta) / 2 ≤ Real.cosh (k * hatEta) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(k * hatEta))]
  have hc_pos : 0 < 1 - Real.exp (-hatEta) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hhat))
  have hsinh_den : ((1 - Real.exp (-hatEta)) / 2) * Real.exp (k * hatEta) ≤
      Real.sinh (k * hatEta) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(k * hatEta)) ≤ Real.exp (-hatEta) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.one_le_cast (α := ℝ).mpr (Nat.succ_pos n)])
    linarith [le_mul_of_one_le_right (Real.exp_pos (-hatEta)).le
      (Real.one_le_exp (mul_nonneg hk_pos.le hhat.le))]
  have hexp_ratio : Real.exp (k * r₀) / Real.exp (k * hatEta) = ρ ^ (n + 1) := by
    rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 1; dsimp only [k]; ring
  have hdiv1 : ∀ x ≤ Real.exp (k * r₀), x / Real.cosh (k * hatEta) ≤ 2 * ρ ^ (n + 1) :=
    fun x hx ↦ (div_le_div₀ (Real.exp_pos _).le hx (by positivity) hcosh_den).trans_eq
      (by rw [← hexp_ratio]; ring)
  have hdiv2 : ∀ x ≤ Real.exp (k * r₀),
      x / Real.sinh (k * hatEta) ≤ (2 / (1 - Real.exp (-hatEta))) * ρ ^ (n + 1) :=
    fun x hx ↦ (div_le_div₀ (Real.exp_pos _).le hx (by positivity) hsinh_den).trans_eq
      (by rw [← hexp_ratio]; field_simp)
  have hs_pos : 0 < Real.sinh (k * hatEta) := Real.sinh_pos_iff.mpr (mul_pos hk_pos hhat)
  exact ⟨by rw [abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]; exact hdiv1 _ hcosh_num,
    by rw [abs_div, abs_of_pos (Real.cosh_pos _)]; exact hdiv1 _ hsinh_num,
    by rw [abs_of_pos (div_pos (Real.cosh_pos _) hs_pos)]; exact hdiv2 _ hcosh_num,
    by rw [abs_div, abs_of_pos hs_pos]; exact hdiv2 _ hsinh_num⟩

private lemma summable_majorant {hatEta r₀ : ℝ} (hr0 : r₀ < hatEta) :
    let M := 2 + 2 / (1 - Real.exp (-hatEta)); let ρ := Real.exp (-(hatEta - r₀))
    Summable (fun n : ℕ ↦ M * (((n + 1 : ℕ) : ℝ) ^ 2) * ρ ^ (n + 1)) := by
  dsimp only; set ρ := Real.exp (-(hatEta - r₀))
  have hρ_norm : ‖ρ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hρ_norm
  have hs1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr hs0).congr fun n ↦ by push_cast; rfl
  exact (hs1.mul_left (2 + 2 / (1 - Real.exp (-hatEta)))).congr fun n ↦ by ring

private lemma abs_trig_mul_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg a) hb).trans ha

private lemma kernelDerivTerm_majorant_bound {hatEta r₀ t φ τ : ℝ} (hhat : 0 < hatEta)
    (ht : |t| ≤ r₀) (m : Fin 5) (n : ℕ) :
    ‖kernelDerivTerm m hatEta t φ τ n‖ ≤
      (2 + 2 / (1 - Real.exp (-hatEta))) * (((n + 1 : ℕ) : ℝ) ^ 2) *
        (Real.exp (-(hatEta - r₀))) ^ (n + 1) := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hyperbolic_ratio_bounds hhat ht n
  set k : ℝ := ((n + 1 : ℕ) : ℝ); set ρ : ℝ := Real.exp (-(hatEta - r₀))
  set C : ℝ := 2 / (1 - Real.exp (-hatEta))
  have hc_pos : 0 < 1 - Real.exp (-hatEta) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hhat))
  have hC_pos : 0 < C := div_pos two_pos hc_pos
  have hM_nn : 0 ≤ 2 + C := by positivity
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hk_ge_one : 1 ≤ k := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hk_le_sq : k ≤ k ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ k ^ 2 := by nlinarith
  have hρ_nn : 0 ≤ ρ ^ (n + 1) := pow_nonneg (Real.exp_pos _).le _
  have hcc := abs_trig_mul_le_one _ _ (Real.abs_cos_le_one (k * φ)) (Real.abs_cos_le_one (k * τ))
  have hss := abs_trig_mul_le_one _ _ (Real.abs_sin_le_one (k * φ)) (Real.abs_sin_le_one (k * τ))
  have hsc := abs_trig_mul_le_one _ _ (Real.abs_sin_le_one (k * φ)) (Real.abs_cos_le_one (k * τ))
  have hcs := abs_trig_mul_le_one _ _ (Real.abs_cos_le_one (k * φ)) (Real.abs_sin_le_one (k * τ))
  have hpair : ∀ (p u v a b : ℝ), 0 ≤ p → p ≤ k ^ 2 →
      |u| ≤ 2 * ρ ^ (n + 1) → |v| ≤ C * ρ ^ (n + 1) → |a| ≤ 1 → |b| ≤ 1 →
      |(p * u) * a + (p * v) * b| ≤ (2 + C) * k ^ 2 * ρ ^ (n + 1) := by
    intro p u v a b hp hpk hu hv ha hb
    have ht1 : |(p * u) * a| ≤ p * (2 * ρ ^ (n + 1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp]
      exact (mul_le_of_le_one_right (by positivity) ha).trans (mul_le_mul_of_nonneg_left hu hp)
    have ht2 : |(p * v) * b| ≤ p * (C * ρ ^ (n + 1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp]
      exact (mul_le_of_le_one_right (by positivity) hb).trans (mul_le_mul_of_nonneg_left hv hp)
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans
      ((by ring : p * (2 * ρ ^ (n + 1)) + p * (C * ρ ^ (n + 1)) = (2 + C) * p * ρ ^ (n + 1)) ▸
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk hM_nn) hρ_nn))
  rw [Real.norm_eq_abs]; fin_cases m <;> dsimp only [kernelDerivTerm]
  · convert hpair 1 _ _ _ _ zero_le_one h1_le_sq hb1 hb4 hcc hss using 2; ring
  · convert hpair k _ _ _ _ hk_pos.le hk_le_sq hb2 hb3 hcc hss using 2; ring
  · convert hpair (k ^ 2) _ _ _ _ (sq_nonneg k) le_rfl hb1 hb4 hcc hss using 2; ring
  · convert hpair k _ _ (-(Real.sin (k * φ) * Real.cos (k * τ))) _
      hk_pos.le hk_le_sq hb1 hb4 (by simpa using hsc) hcs using 2; ring
  · convert hpair (k ^ 2) _ _ (-(Real.cos (k * φ) * Real.cos (k * τ)))
      (-(Real.sin (k * φ) * Real.sin (k * τ)))
      (sq_nonneg k) le_rfl hb1 hb4 (by simpa using hcc) (by simpa using hss) using 2; ring

private lemma kernelDerivTerm_continuous (m : Fin 5) (hatEta η φ : ℝ) (n : ℕ) :
    Continuous (fun τ ↦ kernelDerivTerm m hatEta η φ τ n) := by
  fin_cases m <;> dsimp only [kernelDerivTerm] <;> fun_prop

private lemma hasDerivAt_cosh_sinh_lin (A B k t : ℝ) :
    HasDerivAt (fun s ↦ A * Real.cosh (k * s) + B * Real.sinh (k * s))
      ((A * k) * Real.sinh (k * t) + (B * k) * Real.cosh (k * t)) t := by
  have hmul : HasDerivAt (fun s ↦ k * s) k t := by simpa using (hasDerivAt_id t).const_mul k
  exact ((hmul.cosh.const_mul A).add (hmul.sinh.const_mul B)).congr_deriv (by ring)

private lemma hasDerivAt_cos_sin_lin (A B k s : ℝ) :
    HasDerivAt (fun ψ ↦ A * Real.cos (k * ψ) + B * Real.sin (k * ψ))
      (-(A * k) * Real.sin (k * s) + (B * k) * Real.cos (k * s)) s := by
  have hmul : HasDerivAt (fun ψ ↦ k * ψ) k s := by simpa using (hasDerivAt_id s).const_mul k
  exact ((hmul.cos.const_mul A).add (hmul.sin.const_mul B)).congr_deriv (by ring)

private lemma kernelDerivTerm_hasDerivAt_eta (hatEta t φ τ : ℝ) (n : ℕ) :
    HasDerivAt (fun s ↦ kernelDerivTerm 0 hatEta s φ τ n) (kernelDerivTerm 1 hatEta t φ τ n) t ∧
    HasDerivAt (fun s ↦ kernelDerivTerm 1 hatEta s φ τ n) (kernelDerivTerm 2 hatEta t φ τ n) t := by
  set k : ℝ := ((n + 1 : ℕ) : ℝ); refine ⟨?_, ?_⟩
  · convert hasDerivAt_cosh_sinh_lin (Real.cos (k * φ) * Real.cos (k * τ) / Real.cosh (k * hatEta))
      (Real.sin (k * φ) * Real.sin (k * τ) / Real.sinh (k * hatEta)) k t using 1 <;>
      [ext s; skip] <;> dsimp only [kernelDerivTerm, k] <;> ring
  · convert hasDerivAt_cosh_sinh_lin
      (k * Real.sin (k * φ) * Real.sin (k * τ) / Real.sinh (k * hatEta))
      (k * Real.cos (k * φ) * Real.cos (k * τ) / Real.cosh (k * hatEta)) k t using 1 <;>
      [ext s; skip] <;> dsimp only [kernelDerivTerm, k] <;> ring

private lemma kernelDerivTerm_hasDerivAt_phi (hatEta η s τ : ℝ) (n : ℕ) :
    HasDerivAt (fun ψ ↦ kernelDerivTerm 0 hatEta η ψ τ n) (kernelDerivTerm 3 hatEta η s τ n) s ∧
    HasDerivAt (fun ψ ↦ kernelDerivTerm 3 hatEta η ψ τ n) (kernelDerivTerm 4 hatEta η s τ n) s := by
  set k : ℝ := ((n + 1 : ℕ) : ℝ); refine ⟨?_, ?_⟩
  · convert hasDerivAt_cos_sin_lin ((Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.cos (k * τ))
      ((Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * τ)) k s using 1 <;>
      [ext ψ; skip] <;> dsimp only [kernelDerivTerm, k] <;> ring
  · convert hasDerivAt_cos_sin_lin
      ((k * Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * τ))
      (-((k * Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.cos (k * τ))) k s using 1 <;>
      [ext ψ; skip] <;> dsimp only [kernelDerivTerm, k] <;> ring

private lemma ellipticKernel_eta_derivs {hatEta r₀ η : ℝ} (hhat : 0 < hatEta)
    (hr0 : r₀ < hatEta) (hη : η ∈ Set.Ioo (-r₀) r₀) (φ τ : ℝ) :
    HasDerivAt (fun t ↦ ellipticKernel hatEta t φ τ)
      ((1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 1 hatEta η φ τ n) η ∧
    HasDerivAt (fun t ↦ deriv (fun s ↦ ellipticKernel hatEta s φ τ) t)
      ((1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 2 hatEta η φ τ n) η := by
  have hr0_pos : 0 < r₀ := by linarith [hη.1, hη.2]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀ := ⟨by linarith, hr0_pos⟩
  have hu := summable_majorant hr0
  have hsum0 : Summable (fun n : ℕ ↦ kernelDerivTerm 0 hatEta 0 φ τ n) :=
    .of_norm_bounded hu (kernelDerivTerm_majorant_bound hhat (by simp [hr0_pos.le]) 0)
  have hsum1_0 : Summable (fun n : ℕ ↦ kernelDerivTerm 1 hatEta 0 φ τ n) :=
    .of_norm_bounded hu (kernelDerivTerm_majorant_bound hhat (by simp [hr0_pos.le]) 1)
  have hd1_all : ∀ t ∈ Set.Ioo (-r₀) r₀, HasDerivAt (fun s ↦ ellipticKernel hatEta s φ τ)
      ((1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 1 hatEta t φ τ n) t := fun t ht ↦ by
    have hts := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ (kernelDerivTerm_hasDerivAt_eta hatEta y φ τ n).1)
      (fun n y hy ↦ kernelDerivTerm_majorant_bound hhat (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) 1 n)
      h0_mem hsum0 ht
    simp_rw [ellipticKernel_eq_tsum_kernelDerivTerm]
    exact (hts.const_mul (1 / Real.pi)).const_add (1 / (2 * Real.pi))
  refine ⟨hd1_all η hη, ?_⟩
  have hts2 := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ (kernelDerivTerm_hasDerivAt_eta hatEta y φ τ n).2)
    (fun n y hy ↦ kernelDerivTerm_majorant_bound hhat (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) 2 n)
    h0_mem hsum1_0 hη
  have hev : (fun t ↦ deriv (fun s ↦ ellipticKernel hatEta s φ τ) t) =ᶠ[𝓝 η]
      fun t ↦ (1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 1 hatEta t φ τ n := by
    filter_upwards [isOpen_Ioo.mem_nhds hη] with t ht using (hd1_all t ht).deriv
  exact (hts2.const_mul (1 / Real.pi)).congr_of_eventuallyEq hev

private lemma ellipticKernel_phi_derivs {hatEta η : ℝ} (hhat : 0 < hatEta)
    (hη : |η| < hatEta) (φ τ : ℝ) :
    HasDerivAt (fun s ↦ ellipticKernel hatEta η s τ)
      ((1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 3 hatEta η φ τ n) φ ∧
    HasDerivAt (fun s ↦ deriv (fun ψ ↦ ellipticKernel hatEta η ψ τ) s)
      ((1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 4 hatEta η φ τ n) φ := by
  have hu := summable_majorant hη
  have hsum0 : Summable (fun n : ℕ ↦ kernelDerivTerm 0 hatEta η 0 τ n) :=
    .of_norm_bounded hu (kernelDerivTerm_majorant_bound hhat le_rfl 0)
  have hsum1_0 : Summable (fun n : ℕ ↦ kernelDerivTerm 3 hatEta η 0 τ n) :=
    .of_norm_bounded hu (kernelDerivTerm_majorant_bound hhat le_rfl 3)
  have hd1_all : ∀ s : ℝ, HasDerivAt (fun ψ ↦ ellipticKernel hatEta η ψ τ)
      ((1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 3 hatEta η s τ n) s := fun s ↦ by
    have hts := hasDerivAt_tsum hu (fun n y ↦ (kernelDerivTerm_hasDerivAt_phi hatEta η y τ n).1)
      (fun n y ↦ kernelDerivTerm_majorant_bound hhat le_rfl 3 n) hsum0 s
    simp_rw [ellipticKernel_eq_tsum_kernelDerivTerm]
    exact (hts.const_mul (1 / Real.pi)).const_add (1 / (2 * Real.pi))
  refine ⟨hd1_all φ, ?_⟩
  have hts2 := hasDerivAt_tsum hu (fun n y ↦ (kernelDerivTerm_hasDerivAt_phi hatEta η y τ n).2)
    (fun n y ↦ kernelDerivTerm_majorant_bound hhat le_rfl 4 n) hsum1_0 φ
  rw [show (fun s ↦ deriv (fun ψ ↦ ellipticKernel hatEta η ψ τ) s) =
      fun s ↦ (1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm 3 hatEta η s τ n from
    funext fun s ↦ (hd1_all s).deriv]
  exact hts2.const_mul (1 / Real.pi)

/-! ### Fourier Series Identity, Focal Symmetries, and Elliptic PDE -/

/-- For $0 < b < a$, $|\eta| < \hat{\eta}$, and interval-integrable boundary data $h$ on
$[0, 2\pi]$, substituting the Fourier coefficients `ellipticFourierA` and `ellipticFourierD` into
the separated harmonic series recovers `ellipticPoissonIntegral a b h η φ`. -/
theorem ellipticPoissonIntegral_eq_fourier_series {a b η : ℝ} (hb : 0 < b) (hba : b < a)
    (hη : |η| < ellipticHatEta a b)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (φ : ℝ) :
    ellipticPoissonIntegral a b h η φ =
      ellipticFourierA (ellipticHatEta a b) h 0 / 2 +
        ∑' n : ℕ,
          let k := n + 1
          (ellipticFourierA (ellipticHatEta a b) h k * Real.cosh (k * η) * Real.cos (k * φ) +
            ellipticFourierD (ellipticHatEta a b) h k * Real.sinh (k * η) * Real.sin (k * φ)) := by
  set hatEta := ellipticHatEta a b
  have hhat : 0 < hatEta := ellipticHatEta_pos hb hba
  set u : ℕ → ℝ := fun n ↦
    (2 + 2 / (1 - Real.exp (-hatEta))) * (((n + 1 : ℕ) : ℝ) ^ 2) *
      (Real.exp (-(hatEta - |η|))) ^ (n + 1)
  have hu : Summable u := summable_majorant hη
  have hterm_cont : ∀ n : ℕ, Continuous (fun τ ↦ kernelDerivTerm 0 hatEta η φ τ n) :=
    kernelDerivTerm_continuous 0 hatEta η φ
  have hsum_cont : Continuous (fun τ ↦ ∑' n : ℕ, kernelDerivTerm 0 hatEta η φ τ n) :=
    continuous_tsum hterm_cont hu fun n _ ↦ kernelDerivTerm_majorant_bound hhat le_rfl 0 n
  have h0_eq :
      ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * (1 / (2 * Real.pi)) =
        ellipticFourierA hatEta h 0 / 2 := by
    rw [ellipticFourierA_def]
    simp only [Nat.cast_zero, zero_mul, Real.cosh_zero, mul_one, Real.cos_zero,
      intervalIntegral.integral_mul_const]
    ring
  have hsplit :
      ellipticPoissonIntegral a b h η φ =
        (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * (1 / (2 * Real.pi))) +
          (1 / Real.pi) * ∫ τ in (0 : ℝ)..(2 * Real.pi),
            h τ * ∑' n : ℕ, kernelDerivTerm 0 hatEta η φ τ n := by
    rw [ellipticPoissonIntegral_def]
    simp_rw [ellipticKernel_eq_tsum_kernelDerivTerm, mul_add, ← mul_assoc (h _),
      mul_comm _ (1 / Real.pi), mul_assoc (1 / Real.pi)]
    rw [intervalIntegral.integral_add (hh.mul_continuousOn continuousOn_const)
      ((hh.mul_continuousOn hsum_cont.continuousOn).const_mul (1 / Real.pi)),
      intervalIntegral.integral_const_mul]
  rw [hsplit, h0_eq]; congr 1
  have hhasSum :
      HasSum (fun n : ℕ ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * kernelDerivTerm 0 hatEta η φ τ n)
        (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ∑' n : ℕ, kernelDerivTerm 0 hatEta η φ τ n) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n τ ↦ ‖h τ‖ * u n)
      (fun n ↦ (intervalIntegrable_iff.mp
        (hh.mul_continuousOn (hterm_cont n).continuousOn)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun τ _ ↦ ?_)
      (ae_of_all _ fun τ _ ↦ hu.mul_left ‖h τ‖)
      (by simp_rw [tsum_mul_left]; exact hh.norm.mul_const (∑' n, u n))
      (ae_of_all _ fun τ _ ↦ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (kernelDerivTerm_majorant_bound hhat le_rfl 0 n) (norm_nonneg _)
    · exact (Summable.of_norm_bounded hu
        (kernelDerivTerm_majorant_bound hhat le_rfl 0)).hasSum.mul_left (h τ)
  rw [← hhasSum.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  set k : ℕ := n + 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcosh_ne : Real.cosh ((k : ℝ) * hatEta) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh_ne : Real.sinh ((k : ℝ) * hatEta) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hk_pos hhat)).ne'
  have hc_int : IntervalIntegrable (fun τ ↦ h τ * Real.cos ((k : ℝ) * τ))
      volume 0 (2 * Real.pi) := hh.mul_continuousOn (by fun_prop)
  have hs_int : IntervalIntegrable (fun τ ↦ h τ * Real.sin ((k : ℝ) * τ))
      volume 0 (2 * Real.pi) := hh.mul_continuousOn (by fun_prop)
  have hfun :
      (fun τ ↦ h τ * kernelDerivTerm 0 hatEta η φ τ n) = fun τ ↦
        ((Real.cosh ((k : ℝ) * η) / Real.cosh ((k : ℝ) * hatEta)) * Real.cos ((k : ℝ) * φ)) *
          (h τ * Real.cos ((k : ℝ) * τ)) +
        ((Real.sinh ((k : ℝ) * η) / Real.sinh ((k : ℝ) * hatEta)) * Real.sin ((k : ℝ) * φ)) *
          (h τ * Real.sin ((k : ℝ) * τ)) := by
    ext τ; dsimp only [kernelDerivTerm, k]; ring
  rw [hfun, intervalIntegral.integral_add (hc_int.const_mul _) (hs_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp only [k]; rw [ellipticFourierA_def, ellipticFourierD_def]; field_simp

/-- Evenness of `ellipticKernel` along the interfocal segment $\eta = 0$:
$K_{\mathrm{ellip}}(\hat{\eta}; 0, -\varphi, \tau) =
K_{\mathrm{ellip}}(\hat{\eta}; 0, \varphi, \tau)$. -/
theorem ellipticKernel_zero_even (hatEta φ τ : ℝ) :
    ellipticKernel hatEta 0 (-φ) τ = ellipticKernel hatEta 0 φ τ := by
  simp [ellipticKernel_def]

/-- Oddness of $\partial_\eta K_{\mathrm{ellip}}(\hat{\eta}; \eta, \varphi, \tau)|_{\eta = 0}$ in
$\varphi$ for $\hat{\eta} > 0$. -/
theorem ellipticKernel_deriv_zero_odd {hatEta : ℝ} (hhat : 0 < hatEta) (φ τ : ℝ) :
    deriv (fun t ↦ ellipticKernel hatEta t (-φ) τ) 0 =
      -deriv (fun t ↦ ellipticKernel hatEta t φ τ) 0 := by
  have hr0 : hatEta / 2 < hatEta := half_lt_self hhat
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(hatEta / 2)) (hatEta / 2) := ⟨by linarith, half_pos hhat⟩
  rw [(ellipticKernel_eta_derivs hhat hr0 h0 (-φ) τ).1.deriv,
    (ellipticKernel_eta_derivs hhat hr0 h0 φ τ).1.deriv]
  have hneg : (∑' n : ℕ, kernelDerivTerm 1 hatEta 0 (-φ) τ n) =
      -∑' n : ℕ, kernelDerivTerm 1 hatEta 0 φ τ n := by
    rw [← tsum_neg]; exact tsum_congr fun n ↦ by simp [kernelDerivTerm]
  rw [hneg]; ring

/-- For $\hat{\eta} > 0$ and $|\eta| < \hat{\eta}$, `ellipticKernel hatEta η φ τ` satisfies the
elliptic Laplace equation $\partial_\eta^2 K + \partial_\varphi^2 K = 0$. -/
theorem ellipticKernel_pde {hatEta η : ℝ} (hhat : 0 < hatEta)
    (hη : |η| < hatEta) (φ τ : ℝ) :
    deriv (fun η' ↦ deriv (fun t ↦ ellipticKernel hatEta t φ τ) η') η +
      deriv (fun φ' ↦ deriv (fun s ↦ ellipticKernel hatEta η s τ) φ') φ = 0 := by
  set r₀ := (|η| + hatEta) / 2
  have hr0 : r₀ < hatEta := by dsimp only [r₀]; linarith
  have hη_mem : η ∈ Set.Ioo (-r₀) r₀ := by
    dsimp only [r₀]; exact ⟨by linarith [neg_abs_le η, hη], by linarith [le_abs_self η, hη]⟩
  rw [(ellipticKernel_eta_derivs hhat hr0 hη_mem φ τ).2.deriv,
    (ellipticKernel_phi_derivs hhat hη φ τ).2.deriv]
  have hs1 : Summable (fun n : ℕ ↦ kernelDerivTerm 2 hatEta η φ τ n) :=
    .of_norm_bounded (summable_majorant hr0)
      (kernelDerivTerm_majorant_bound hhat (abs_le.mpr ⟨hη_mem.1.le, hη_mem.2.le⟩) 2)
  have hs2 : Summable (fun n : ℕ ↦ kernelDerivTerm 4 hatEta η φ τ n) :=
    .of_norm_bounded (summable_majorant hη) (kernelDerivTerm_majorant_bound hhat le_rfl 4)
  rw [← mul_add, ← hs1.tsum_add hs2]
  have hzero : ∀ n : ℕ, kernelDerivTerm 2 hatEta η φ τ n + kernelDerivTerm 4 hatEta η φ τ n = 0 :=
    fun n ↦ by dsimp only [kernelDerivTerm]; ring
  simp_rw [hzero, tsum_zero, mul_zero]

/-- Interfocal evenness of `ellipticPoissonIntegral`: $g(0, -\varphi) = g(0, \varphi)$. -/
theorem ellipticPoissonIntegral_zero_even (a b : ℝ) (h : ℝ → ℝ) (φ : ℝ) :
    ellipticPoissonIntegral a b h 0 (-φ) = ellipticPoissonIntegral a b h 0 φ := by
  simp_rw [ellipticPoissonIntegral_def, ellipticKernel_zero_even]

private lemma ellipticKernel_uniform_bound {hatEta r₀ : ℝ} (hhat : 0 < hatEta)
    (hr0 : r₀ < hatEta) :
    ∃ B : ℝ, ∀ t ∈ Set.Ioo (-r₀) r₀, ∀ φ τ : ℝ,
      |ellipticKernel hatEta t φ τ| ≤ B ∧
      |deriv (fun s ↦ ellipticKernel hatEta s φ τ) t| ≤ B ∧
      |deriv (fun s ↦ deriv (fun u ↦ ellipticKernel hatEta u φ τ) s) t| ≤ B ∧
      |deriv (fun ψ ↦ ellipticKernel hatEta t ψ τ) φ| ≤ B ∧
      |deriv (fun ψ ↦ deriv (fun ω ↦ ellipticKernel hatEta t ω τ) ψ) φ| ≤ B := by
  set u : ℕ → ℝ := fun n ↦
    (2 + 2 / (1 - Real.exp (-hatEta))) * (((n + 1 : ℕ) : ℝ) ^ 2) *
      (Real.exp (-(hatEta - r₀))) ^ (n + 1)
  have hu : Summable u := summable_majorant hr0
  refine ⟨1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n, u n, fun t ht φ τ ↦ ?_⟩
  have ht_abs : |t| ≤ r₀ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have ht_lt : |t| < hatEta := ht_abs.trans_lt hr0
  have hb_sum : ∀ (c : ℝ) (f : ℕ → ℝ), 0 ≤ c → c ≤ 1 / (2 * Real.pi) → (∀ n, ‖f n‖ ≤ u n) →
      |c + (1 / Real.pi) * ∑' n, f n| ≤ 1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n, u n := by
    intro c f hc0 hcle hf
    have hsf : Summable f := .of_norm_bounded hu hf
    have hts : |∑' n, f n| ≤ ∑' n, u n := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hsf.norm).trans (Summable.tsum_le_tsum hf hsf.norm hu)
    calc |c + (1 / Real.pi) * ∑' n, f n| ≤ |c| + |(1 / Real.pi) * ∑' n, f n| := abs_add_le _ _
      _ = c + (1 / Real.pi) * |∑' n, f n| := by
          rw [abs_of_nonneg hc0, abs_mul, abs_of_pos (by positivity)]
      _ ≤ 1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n, u n :=
          add_le_add hcle (mul_le_mul_of_nonneg_left hts (by positivity))
  have hb0 : ∀ m : Fin 5, ∀ f : ℕ → ℝ, (∀ n, f n = kernelDerivTerm m hatEta t φ τ n) →
      |(1 / Real.pi) * ∑' n, f n| ≤ 1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n, u n :=
    fun m f hf ↦ by
      rw [← zero_add ((1 / Real.pi) * _)]
      exact hb_sum 0 f le_rfl (by positivity) fun n ↦
        (hf n) ▸ kernelDerivTerm_majorant_bound hhat ht_abs m n
  exact ⟨by rw [ellipticKernel_eq_tsum_kernelDerivTerm]; exact
      hb_sum _ _ (by positivity) le_rfl (kernelDerivTerm_majorant_bound hhat ht_abs 0),
    by rw [(ellipticKernel_eta_derivs hhat hr0 ht φ τ).1.deriv]; exact hb0 1 _ fun _ ↦ rfl,
    by rw [(ellipticKernel_eta_derivs hhat hr0 ht φ τ).2.deriv]; exact hb0 2 _ fun _ ↦ rfl,
    by rw [(ellipticKernel_phi_derivs hhat ht_lt φ τ).1.deriv]; exact hb0 3 _ fun _ ↦ rfl,
    by rw [(ellipticKernel_phi_derivs hhat ht_lt φ τ).2.deriv]; exact hb0 4 _ fun _ ↦ rfl⟩

private lemma ellipticKernel_continuous {hatEta r₀ : ℝ} (hhat : 0 < hatEta) (hr0 : r₀ < hatEta) :
    (∀ t ∈ Set.Ioo (-r₀) r₀, ∀ φ : ℝ, Continuous (fun τ ↦ ellipticKernel hatEta t φ τ)) ∧
    (∀ t ∈ Set.Ioo (-r₀) r₀, ∀ φ : ℝ,
      Continuous (fun τ ↦ deriv (fun s ↦ ellipticKernel hatEta s φ τ) t)) ∧
    (∀ t ∈ Set.Ioo (-r₀) r₀, ∀ φ : ℝ,
      Continuous (fun τ ↦ deriv (fun s ↦ deriv (fun u ↦ ellipticKernel hatEta u φ τ) s) t)) ∧
    (∀ t ∈ Set.Ioo (-r₀) r₀, ∀ φ : ℝ,
      Continuous (fun τ ↦ deriv (fun ψ ↦ ellipticKernel hatEta t ψ τ) φ)) ∧
    (∀ t ∈ Set.Ioo (-r₀) r₀, ∀ φ : ℝ,
      Continuous (fun τ ↦ deriv (fun ψ ↦ deriv (fun ω ↦ ellipticKernel hatEta t ω τ) ψ) φ)) := by
  have hu := summable_majorant hr0
  have hsum_c : ∀ m : Fin 5, ∀ t ∈ Set.Ioo (-r₀) r₀, ∀ φ : ℝ,
      Continuous (fun τ ↦ (1 / Real.pi) * ∑' n : ℕ, kernelDerivTerm m hatEta t φ τ n) :=
    fun m t ht φ ↦ continuous_const.mul
      (continuous_tsum (kernelDerivTerm_continuous m hatEta t φ) hu
        fun n _ ↦ kernelDerivTerm_majorant_bound hhat (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) m n)
  refine ⟨fun t ht φ ↦ ?_, fun t ht φ ↦ ?_, fun t ht φ ↦ ?_, fun t ht φ ↦ ?_, fun t ht φ ↦ ?_⟩
  · simp_rw [ellipticKernel_eq_tsum_kernelDerivTerm]; exact continuous_const.add (hsum_c 0 t ht φ)
  · simp_rw [fun τ ↦ (ellipticKernel_eta_derivs hhat hr0 ht φ τ).1.deriv]; exact hsum_c 1 t ht φ
  · simp_rw [fun τ ↦ (ellipticKernel_eta_derivs hhat hr0 ht φ τ).2.deriv]; exact hsum_c 2 t ht φ
  · have ht_lt : |t| < hatEta := (abs_le.mpr ⟨ht.1.le, ht.2.le⟩).trans_lt hr0
    simp_rw [fun τ ↦ (ellipticKernel_phi_derivs hhat ht_lt φ τ).1.deriv]; exact hsum_c 3 t ht φ
  · have ht_lt : |t| < hatEta := (abs_le.mpr ⟨ht.1.le, ht.2.le⟩).trans_lt hr0
    simp_rw [fun τ ↦ (ellipticKernel_phi_derivs hhat ht_lt φ τ).2.deriv]; exact hsum_c 4 t ht φ

private lemma hasDerivAt_integral_mul {s : Set ℝ} {x₀ B : ℝ} (hs : s ∈ 𝓝 x₀) (hx₀ : x₀ ∈ s)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (K : ℝ → ℝ → ℝ)
    (hK_cont : ∀ x ∈ s, Continuous (K x))
    (hK'_cont : Continuous (fun τ ↦ deriv (fun y ↦ K y τ) x₀))
    (hK'_bound : ∀ x ∈ s, ∀ τ : ℝ, |deriv (fun y ↦ K y τ) x| ≤ B)
    (hK_diff : ∀ x ∈ s, ∀ τ : ℝ, DifferentiableAt ℝ (fun y ↦ K y τ) x) :
    HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * K x τ)
      (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * deriv (fun y ↦ K y τ) x₀) x₀ := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x τ ↦ h τ * K x τ) (F' := fun x τ ↦ h τ * deriv (fun y ↦ K y τ) x) hs
    (by filter_upwards [hs] with x hx; exact (intervalIntegrable_iff.mp
          (hh.mul_continuousOn (hK_cont x hx).continuousOn)).aestronglyMeasurable)
    (hh.mul_continuousOn (hK_cont x₀ hx₀).continuousOn)
    (intervalIntegrable_iff.mp (hh.mul_continuousOn hK'_cont.continuousOn)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ _ x hx ↦ ?_) (hh.norm.const_mul B)
    (Filter.Eventually.of_forall fun τ _ x hx ↦ ((hK_diff x hx τ).hasDerivAt).const_mul (h τ))).2
  rw [Real.norm_eq_abs, abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hK'_bound x hx τ) (abs_nonneg _)

private lemma ellipticPoissonIntegral_eta_derivs {a b r₀ η : ℝ} (hb : 0 < b) (hba : b < a)
    (hr0 : r₀ < ellipticHatEta a b) (hη : η ∈ Set.Ioo (-r₀) r₀)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (φ : ℝ) :
    HasDerivAt (fun t ↦ ellipticPoissonIntegral a b h t φ)
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        h τ * deriv (fun s ↦ ellipticKernel (ellipticHatEta a b) s φ τ) η) η ∧
    HasDerivAt (fun t ↦ deriv (fun s ↦ ellipticPoissonIntegral a b h s φ) t)
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        h τ * deriv (fun s ↦ deriv (fun u ↦ ellipticKernel (ellipticHatEta a b) u φ τ) s) η)
      η := by
  have hhat : 0 < ellipticHatEta a b := ellipticHatEta_pos hb hba
  obtain ⟨B, hB⟩ := ellipticKernel_uniform_bound hhat hr0
  obtain ⟨hc0, hc1, hc2, _, _⟩ := ellipticKernel_continuous hhat hr0
  have hd1_all : ∀ t ∈ Set.Ioo (-r₀) r₀, HasDerivAt (fun s ↦ ellipticPoissonIntegral a b h s φ)
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        h τ * deriv (fun s ↦ ellipticKernel (ellipticHatEta a b) s φ τ) t) t := fun t ht ↦
    hasDerivAt_integral_mul (isOpen_Ioo.mem_nhds ht) ht hh
      (fun s τ ↦ ellipticKernel (ellipticHatEta a b) s φ τ)
      (fun s hs ↦ hc0 s hs φ) (hc1 t ht φ) (fun s hs τ ↦ (hB s hs φ τ).2.1)
      (fun s hs τ ↦ (ellipticKernel_eta_derivs hhat hr0 hs φ τ).1.differentiableAt)
  refine ⟨hd1_all η hη, ?_⟩
  have hev : (fun t ↦ deriv (fun s ↦ ellipticPoissonIntegral a b h s φ) t) =ᶠ[𝓝 η]
      fun t ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi),
        h τ * deriv (fun s ↦ ellipticKernel (ellipticHatEta a b) s φ τ) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hη] with t ht using (hd1_all t ht).deriv
  exact (hasDerivAt_integral_mul (isOpen_Ioo.mem_nhds hη) hη hh
    (fun s τ ↦ deriv (fun u ↦ ellipticKernel (ellipticHatEta a b) u φ τ) s)
    (fun s hs ↦ hc1 s hs φ) (hc2 η hη φ) (fun s hs τ ↦ (hB s hs φ τ).2.2.1)
    (fun s hs τ ↦
      (ellipticKernel_eta_derivs hhat hr0 hs φ τ).2.differentiableAt)).congr_of_eventuallyEq hev

/-- Interfocal oddness of the $\eta$-derivative of `ellipticPoissonIntegral`: for $0 < b < a$ and
interval-integrable $h$ on $[0, 2\pi]$,
$\partial_\eta g(\eta, -\varphi)|_{\eta = 0} = -\partial_\eta g(\eta, \varphi)|_{\eta = 0}$. -/
theorem ellipticPoissonIntegral_deriv_zero_odd {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (φ : ℝ) :
    deriv (fun t ↦ ellipticPoissonIntegral a b h t (-φ)) 0 =
      -deriv (fun t ↦ ellipticPoissonIntegral a b h t φ) 0 := by
  have hhat : 0 < ellipticHatEta a b := ellipticHatEta_pos hb hba
  have hr0 : ellipticHatEta a b / 2 < ellipticHatEta a b := half_lt_self hhat
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(ellipticHatEta a b / 2)) (ellipticHatEta a b / 2) :=
    ⟨by linarith, half_pos hhat⟩
  rw [(ellipticPoissonIntegral_eta_derivs hb hba hr0 h0 hh (-φ)).1.deriv,
    (ellipticPoissonIntegral_eta_derivs hb hba hr0 h0 hh φ).1.deriv]
  simp_rw [ellipticKernel_deriv_zero_odd hhat φ _, mul_neg, intervalIntegral.integral_neg]

/-- For $0 < b < a$, interval-integrable boundary data $h$ on $[0, 2\pi]$, and
$\eta \in (0, \hat{\eta})$, the elliptic Poisson integral satisfies
$\partial_\eta^2 g + \partial_\varphi^2 g = 0$. -/
theorem ellipticPoissonIntegral_pde {a b η : ℝ} (hb : 0 < b) (hba : b < a)
    (hη : η ∈ Set.Ioo 0 (ellipticHatEta a b))
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (φ : ℝ) :
    deriv (fun η' ↦ deriv (fun t ↦ ellipticPoissonIntegral a b h t φ) η') η +
      deriv (fun φ' ↦ deriv (fun s ↦ ellipticPoissonIntegral a b h η s) φ') φ = 0 := by
  have hhat : 0 < ellipticHatEta a b := ellipticHatEta_pos hb hba
  set r₀ := (η + ellipticHatEta a b) / 2
  have hr0 : r₀ < ellipticHatEta a b := by dsimp only [r₀]; linarith [hη.2]
  have hη_mem : η ∈ Set.Ioo (-r₀) r₀ := by
    dsimp only [r₀]; exact ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hη_abs : |η| < ellipticHatEta a b := (abs_of_pos hη.1).symm ▸ hη.2
  obtain ⟨B, hB⟩ := ellipticKernel_uniform_bound hhat hr0
  obtain ⟨hc0, _, hc2, hc3, hc4⟩ := ellipticKernel_continuous hhat hr0
  have hd_phi1 : ∀ s : ℝ, HasDerivAt (fun ψ ↦ ellipticPoissonIntegral a b h η ψ)
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        h τ * deriv (fun ψ ↦ ellipticKernel (ellipticHatEta a b) η ψ τ) s) s := fun s ↦
    hasDerivAt_integral_mul Filter.univ_mem trivial hh
      (fun ψ τ ↦ ellipticKernel (ellipticHatEta a b) η ψ τ)
      (fun ψ _ ↦ hc0 η hη_mem ψ) (hc3 η hη_mem s) (fun ψ _ τ ↦ (hB η hη_mem ψ τ).2.2.2.1)
      (fun ψ _ τ ↦ (ellipticKernel_phi_derivs hhat hη_abs ψ τ).1.differentiableAt)
  have hd_phi2 : HasDerivAt (fun ψ ↦ deriv (fun ω ↦ ellipticPoissonIntegral a b h η ω) ψ)
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        h τ * deriv (fun ψ ↦ deriv (fun ω ↦ ellipticKernel (ellipticHatEta a b) η ω τ) ψ) φ)
      φ := by
    rw [show (fun ψ ↦ deriv (fun ω ↦ ellipticPoissonIntegral a b h η ω) ψ) =
        fun ψ ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi),
          h τ * deriv (fun ω ↦ ellipticKernel (ellipticHatEta a b) η ω τ) ψ from
      funext fun ψ ↦ (hd_phi1 ψ).deriv]
    exact hasDerivAt_integral_mul Filter.univ_mem trivial hh
      (fun ψ τ ↦ deriv (fun ω ↦ ellipticKernel (ellipticHatEta a b) η ω τ) ψ)
      (fun ψ _ ↦ hc3 η hη_mem ψ) (hc4 η hη_mem φ) (fun ψ _ τ ↦ (hB η hη_mem ψ τ).2.2.2.2)
      (fun ψ _ τ ↦ (ellipticKernel_phi_derivs hhat hη_abs ψ τ).2.differentiableAt)
  rw [(ellipticPoissonIntegral_eta_derivs hb hba hr0 hη_mem hh φ).2.deriv, hd_phi2.deriv,
    ← intervalIntegral.integral_add (hh.mul_continuousOn (hc2 η hη_mem φ).continuousOn)
      (hh.mul_continuousOn (hc4 η hη_mem φ).continuousOn)]
  simp_rw [← mul_add, ellipticKernel_pde hhat hη_abs φ _, mul_zero, intervalIntegral.integral_zero]

/-! ### Boundary Continuity and Complete Solution of the Elliptic Dirichlet Problem -/

private noncomputable def remainderTerm (hatEta η φ τ : ℝ) (n : ℕ) : ℝ :=
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  Real.exp (-(k * hatEta)) * Real.sinh (k * (hatEta - η)) *
    ((Real.cos (k * φ) * Real.cos (k * τ)) / Real.cosh (k * hatEta) -
      (Real.sin (k * φ) * Real.sin (k * τ)) / Real.sinh (k * hatEta))

private noncomputable def ellipticRemainderKernel (hatEta η φ τ : ℝ) : ℝ :=
  (1 / Real.pi) * ∑' n : ℕ, remainderTerm hatEta η φ τ n

private lemma remainderTerm_eq_diff {hatEta : ℝ} (hhat : 0 < hatEta) (η φ τ : ℝ) (n : ℕ) :
    kernelDerivTerm 0 hatEta η φ τ n -
        Real.exp (((n + 1 : ℕ) : ℝ) * (η - hatEta)) * Real.cos (((n + 1 : ℕ) : ℝ) * (φ - τ)) =
      remainderTerm hatEta η φ τ n := by
  set k : ℝ := ((n + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcosh_ne : Real.cosh (k * hatEta) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh_ne : Real.sinh (k * hatEta) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hk_pos hhat)).ne'
  have e1 : Real.exp (k * (η - hatEta)) * Real.exp (k * hatEta) = Real.exp (k * η) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (k * (η - hatEta)) * Real.exp (-(k * hatEta)) =
      Real.exp (k * η - 2 * k * hatEta) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(k * hatEta)) * Real.exp (k * (hatEta - η)) = Real.exp (-(k * η)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (-(k * hatEta)) * Real.exp (-(k * (hatEta - η))) =
      Real.exp (k * η - 2 * k * hatEta) := by rw [← Real.exp_add]; congr 1; ring
  have hc_num : Real.cosh (k * η) - Real.exp (k * (η - hatEta)) * Real.cosh (k * hatEta) =
      Real.exp (-(k * hatEta)) * Real.sinh (k * (hatEta - η)) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, mul_div_assoc', mul_div_assoc',
      mul_add (Real.exp _), mul_sub (Real.exp _), e1, e2, e3, e4]; ring
  have hs_num : Real.sinh (k * η) - Real.exp (k * (η - hatEta)) * Real.sinh (k * hatEta) =
      -(Real.exp (-(k * hatEta)) * Real.sinh (k * (hatEta - η))) := by
    rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, mul_div_assoc', mul_div_assoc',
      mul_sub (Real.exp _), mul_sub (Real.exp _), e1, e2, e3, e4]; ring
  have hc_id : Real.cosh (k * η) / Real.cosh (k * hatEta) - Real.exp (k * (η - hatEta)) =
      Real.exp (-(k * hatEta)) * Real.sinh (k * (hatEta - η)) / Real.cosh (k * hatEta) := by
    field_simp; linear_combination hc_num
  have hs_id : Real.sinh (k * η) / Real.sinh (k * hatEta) - Real.exp (k * (η - hatEta)) =
      -(Real.exp (-(k * hatEta)) * Real.sinh (k * (hatEta - η)) / Real.sinh (k * hatEta)) := by
    field_simp; linear_combination hs_num
  dsimp only [kernelDerivTerm, remainderTerm, k]
  rw [show k * (φ - τ) = k * φ - k * τ by ring, Real.cos_sub]
  linear_combination (Real.cos (k * φ) * Real.cos (k * τ)) * hc_id +
    (Real.sin (k * φ) * Real.sin (k * τ)) * hs_id

private lemma norm_remainderTerm_le {hatEta η : ℝ} (hhat : 0 < hatEta)
    (hη : η ∈ Set.Icc 0 hatEta) (φ τ : ℝ) (n : ℕ) :
    ‖remainderTerm hatEta η φ τ n‖ ≤ 2 * (Real.exp (-hatEta)) ^ (n + 1) := by
  set k : ℝ := ((n + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsinh_nn : 0 ≤ Real.sinh (k * (hatEta - η)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hk_pos.le (sub_nonneg.mpr hη.2))
  have hsinh_le_sinh : Real.sinh (k * (hatEta - η)) ≤ Real.sinh (k * hatEta) :=
    Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith [hη.1]) hk_pos.le)
  have hsinh_pos : 0 < Real.sinh (k * hatEta) := Real.sinh_pos_iff.mpr (mul_pos hk_pos hhat)
  have hcosh_pos : 0 < Real.cosh (k * hatEta) := Real.cosh_pos _
  have hr1 : Real.sinh (k * (hatEta - η)) / Real.cosh (k * hatEta) ≤ 1 :=
    (div_le_one hcosh_pos).mpr (hsinh_le_sinh.trans (Real.sinh_lt_cosh _).le)
  have hr2 : Real.sinh (k * (hatEta - η)) / Real.sinh (k * hatEta) ≤ 1 :=
    (div_le_one hsinh_pos).mpr hsinh_le_sinh
  have hcc := abs_trig_mul_le_one _ _ (Real.abs_cos_le_one (k * φ)) (Real.abs_cos_le_one (k * τ))
  have hss := abs_trig_mul_le_one _ _ (Real.abs_sin_le_one (k * φ)) (Real.abs_sin_le_one (k * τ))
  have hexp_eq : Real.exp (-(k * hatEta)) = (Real.exp (-hatEta)) ^ (n + 1) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [k]; ring
  rw [Real.norm_eq_abs]; dsimp only [remainderTerm, k]
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hsinh_nn, hexp_eq, mul_assoc]
  have hinner : Real.sinh (k * (hatEta - η)) *
      |(Real.cos (k * φ) * Real.cos (k * τ)) / Real.cosh (k * hatEta) -
        (Real.sin (k * φ) * Real.sin (k * τ)) / Real.sinh (k * hatEta)| ≤ 2 := by
    calc _ ≤ Real.sinh (k * (hatEta - η)) *
          (|Real.cos (k * φ) * Real.cos (k * τ)| / Real.cosh (k * hatEta) +
            |Real.sin (k * φ) * Real.sin (k * τ)| / Real.sinh (k * hatEta)) := by
          gcongr; exact (abs_sub _ _).trans_eq (by
            rw [abs_div, abs_div, abs_of_pos hcosh_pos, abs_of_pos hsinh_pos])
      _ = (Real.sinh (k * (hatEta - η)) / Real.cosh (k * hatEta)) *
            |Real.cos (k * φ) * Real.cos (k * τ)| +
          (Real.sinh (k * (hatEta - η)) / Real.sinh (k * hatEta)) *
            |Real.sin (k * φ) * Real.sin (k * τ)| := by ring
      _ ≤ 1 * 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  exact (mul_le_mul_of_nonneg_left hinner (pow_nonneg (Real.exp_pos _).le _)).trans_eq (by ring)

private lemma summable_two_mul_exp_neg {hatEta : ℝ} (hhat : 0 < hatEta) :
    Summable (fun n : ℕ ↦ 2 * (Real.exp (-hatEta)) ^ (n + 1)) := by
  have hq_lt : Real.exp (-hatEta) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left
    (2 * Real.exp (-hatEta))).congr fun n ↦ by ring

private lemma ellipticKernel_eq_poissonKernel_add_remainder {hatEta η : ℝ}
    (hhat : 0 < hatEta) (hη0 : 0 ≤ η) (hη1 : η < hatEta) (φ τ : ℝ) :
    let w : ℂ := (Real.exp (η - hatEta) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    let z : ℂ := Complex.exp ((τ : ℂ) * Complex.I)
    ellipticKernel hatEta η φ τ =
      (1 / (2 * Real.pi)) * poissonKernel 0 w z + ellipticRemainderKernel hatEta η φ τ := by
  dsimp only
  set w : ℂ := (Real.exp (η - hatEta) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  set z : ℂ := Complex.exp ((τ : ℂ) * Complex.I)
  have hr_lt : Real.exp (η - hatEta) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hwz : ‖w - 0‖ < ‖z - 0‖ := by
    simp only [sub_zero, w, z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp_ofReal_mul_I, mul_one, hr_lt]
  have hs_pk' : HasSum (fun n : ℕ ↦ (1 / Real.pi) *
      (Real.exp (((n + 1 : ℕ) : ℝ) * (η - hatEta)) * Real.cos (((n + 1 : ℕ) : ℝ) * (φ - τ))))
      ((1 / (2 * Real.pi)) * (poissonKernel 0 w z - 1)) := by
    refine ((TauCeti.hasSum_poissonKernel hwz).mul_left (1 / (2 * Real.pi))).congr_fun fun n ↦ ?_
    have hdiv : (w - 0) / (z - 0) =
        (Real.exp (η - hatEta) : ℂ) * Complex.exp (((φ - τ : ℝ) : ℂ) * Complex.I) := by
      simp only [sub_zero, w, z, mul_div_assoc, ← Complex.exp_sub]; congr 2; push_cast; ring
    have hpow : ((w - 0) / (z - 0)) ^ (n + 1) =
        (Real.exp (((n + 1 : ℕ) : ℝ) * (η - hatEta)) : ℂ) *
          Complex.exp (((((n + 1 : ℕ) : ℝ) * (φ - τ) : ℝ) : ℂ) * Complex.I) := by
      rw [hdiv, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  have hs_cos : Summable (fun n : ℕ ↦
      Real.exp (((n + 1 : ℕ) : ℝ) * (η - hatEta)) * Real.cos (((n + 1 : ℕ) : ℝ) * (φ - τ))) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left
      (Real.exp (η - hatEta))) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_nat_mul, pow_succ']
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hs_rem : Summable (fun n : ℕ ↦ remainderTerm hatEta η φ τ n) :=
    .of_norm_bounded (summable_two_mul_exp_neg hhat)
      (norm_remainderTerm_le hhat ⟨hη0, hη1.le⟩ φ τ)
  have hterm_eq : ∀ n : ℕ, kernelDerivTerm 0 hatEta η φ τ n =
      Real.exp (((n + 1 : ℕ) : ℝ) * (η - hatEta)) * Real.cos (((n + 1 : ℕ) : ℝ) * (φ - τ)) +
        remainderTerm hatEta η φ τ n := fun n ↦ by linarith [remainderTerm_eq_diff hhat η φ τ n]
  have hpk_val : (1 / (2 * Real.pi)) * poissonKernel 0 w z = 1 / (2 * Real.pi) + (1 / Real.pi) *
      ∑' n : ℕ, Real.exp (((n + 1 : ℕ) : ℝ) * (η - hatEta)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * (φ - τ)) := by
    have hts := hs_pk'.tsum_eq; rw [tsum_mul_left] at hts; linarith
  rw [ellipticKernel_eq_tsum_kernelDerivTerm, ellipticRemainderKernel, hpk_val]
  simp_rw [hterm_eq]; rw [hs_cos.tsum_add hs_rem]; ring

private lemma continuousOn_ellipticRemainderKernel {hatEta : ℝ} (hhat : 0 < hatEta) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ ellipticRemainderKernel hatEta x.1 x.2.1 x.2.2)
      (Set.Icc 0 hatEta ×ˢ Set.univ ×ˢ Set.univ) := by
  refine continuousOn_const.mul (continuousOn_tsum (fun n ↦ ?_) (summable_two_mul_exp_neg hhat)
    fun n x hx ↦ norm_remainderTerm_le hhat hx.1 x.2.1 x.2.2 n)
  dsimp only [remainderTerm]; exact Continuous.continuousOn (by fun_prop)

private lemma ellipticRemainderKernel_hatEta (hatEta φ τ : ℝ) :
    ellipticRemainderKernel hatEta hatEta φ τ = 0 := by
  simp [ellipticRemainderKernel, remainderTerm]

private lemma norm_ellipticRemainderKernel_le {hatEta η : ℝ} (hhat : 0 < hatEta)
    (hη : η ∈ Set.Icc 0 hatEta) (φ τ : ℝ) :
    ‖ellipticRemainderKernel hatEta η φ τ‖ ≤
      (1 / Real.pi) * ∑' n : ℕ, 2 * (Real.exp (-hatEta)) ^ (n + 1) := by
  have hgeom := summable_two_mul_exp_neg hhat
  have hs_rem : Summable (fun n : ℕ ↦ remainderTerm hatEta η φ τ n) :=
    .of_norm_bounded hgeom (norm_remainderTerm_le hhat hη φ τ)
  rw [ellipticRemainderKernel, norm_mul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (norm_tsum_le_tsum_norm hs_rem.norm).trans
    (Summable.tsum_le_tsum (norm_remainderTerm_le hhat hη φ τ) hs_rem.norm hgeom)

private lemma continuousAt_integral_mul_prod {U : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {B : ℝ}
    (hU : U ∈ 𝓝 p₀) {h : ℝ → ℝ} (hh_int : IntervalIntegrable h volume 0 (2 * Real.pi))
    (K : ℝ → ℝ → ℝ → ℝ) (hK_tau : ∀ p ∈ U, Continuous (K p.1 p.2))
    (hK_p : ∀ τ : ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 τ) U)
    (hK_bd : ∀ p ∈ U, ∀ τ : ℝ, ‖K p.1 p.2 τ‖ ≤ B) :
    ContinuousAt (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * K p.1 p.2 τ) p₀ := by
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun (p : ℝ × ℝ) τ ↦ h τ * K p.1 p.2 τ) (bound := fun τ ↦ ‖h τ‖ * B)
    (a := 0) (b := 2 * Real.pi) ?_ ?_ (hh_int.norm.mul_const B)
    (ae_of_all _ fun τ _ ↦ continuousAt_const.mul ((hK_p τ).continuousAt hU))
  · filter_upwards [hU] with p hp
    exact (intervalIntegrable_iff.mp
      (hh_int.mul_continuousOn (hK_tau p hp).continuousOn)).aestronglyMeasurable
  · filter_upwards [hU] with p hp
    exact ae_of_all _ fun τ _ ↦
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hK_bd p hp τ) (norm_nonneg _))

private lemma continuousWithinAt_integral_mul_slab {I : Set ℝ} {η₀ φ₀ B : ℝ}
    (hη₀ : η₀ ∈ I) {h : ℝ → ℝ} (hh_int : IntervalIntegrable h volume 0 (2 * Real.pi))
    (K : ℝ → ℝ → ℝ → ℝ)
    (hK_cont : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ K x.1 x.2.1 x.2.2) (I ×ˢ Set.univ ×ˢ Set.univ))
    (hK_bd : ∀ η ∈ I, ∀ φ τ : ℝ, ‖K η φ τ‖ ≤ B) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * K p.1 p.2 τ)
      (I ×ˢ Set.univ) (η₀, φ₀) := by
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (F := fun (p : ℝ × ℝ) τ ↦ h τ * K p.1 p.2 τ) (bound := fun τ ↦ ‖h τ‖ * B)
    (a := 0) (b := 2 * Real.pi) ?_ ?_ (hh_int.norm.mul_const B) (ae_of_all _ fun τ _ ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hτ : Continuous (fun τ ↦ K p.1 p.2 τ) :=
      hK_cont.comp_continuous (f := fun τ : ℝ ↦ (p.1, p.2, τ)) (by fun_prop)
        fun τ ↦ ⟨hp.1, trivial, trivial⟩
    exact (intervalIntegrable_iff.mp
      (hh_int.mul_continuousOn hτ.continuousOn)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact ae_of_all _ fun τ _ ↦
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hK_bd p.1 hp.1 p.2 τ) (norm_nonneg _))
  · exact continuousWithinAt_const.mul
      ((hK_cont.comp (s := I ×ˢ Set.univ) (f := fun p : ℝ × ℝ ↦ (p.1, p.2, τ))
        (Continuous.continuousOn (by fun_prop))
        fun p hp ↦ ⟨hp.1, trivial, trivial⟩) (η₀, φ₀) ⟨hη₀, trivial⟩)

private lemma continuousAt_ellipticPoissonExt_of_lt {a b η₀ φ₀ : ℝ} (hb : 0 < b) (hba : b < a)
    (hη0 : 0 ≤ η₀) (hη_lt : η₀ < ellipticHatEta a b)
    {h : ℝ → ℝ} (hh_int : IntervalIntegrable h volume 0 (2 * Real.pi)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ ellipticPoissonExt a b h p.1 p.2) (η₀, φ₀) := by
  set hatEta := ellipticHatEta a b
  have hhat : 0 < hatEta := ellipticHatEta_pos hb hba
  set r₀ := (η₀ + hatEta) / 2
  have hr0 : r₀ < hatEta := by dsimp only [r₀]; linarith
  have hη_mem : η₀ ∈ Set.Ioo (-r₀) r₀ := by dsimp only [r₀]; exact ⟨by linarith, by linarith⟩
  let U : Set (ℝ × ℝ) := Set.Ioo (-r₀) r₀ ×ˢ Set.univ
  have hU_nhds : U ∈ 𝓝 (η₀, φ₀) := (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hη_mem, trivial⟩
  obtain ⟨B, hB⟩ := ellipticKernel_uniform_bound hhat hr0
  obtain ⟨hc0, _, _, _, _⟩ := ellipticKernel_continuous hhat hr0
  have hK_cont_tau : ∀ τ : ℝ, ContinuousOn
      (fun p : ℝ × ℝ ↦ ellipticKernel hatEta p.1 p.2 τ) U := fun τ ↦ by
    simp_rw [ellipticKernel_eq_tsum_kernelDerivTerm]
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_tsum
      (fun n ↦ Continuous.continuousOn (by dsimp only [kernelDerivTerm]; fun_prop))
      (summable_majorant hr0) fun n p hp ↦
        kernelDerivTerm_majorant_bound hhat (abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩) 0 n))
  have hInt_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ellipticPoissonIntegral a b h p.1 p.2)
      (η₀, φ₀) := by
    simp_rw [ellipticPoissonIntegral_def]
    exact continuousAt_integral_mul_prod hU_nhds hh_int (ellipticKernel hatEta)
      (fun p hp ↦ hc0 p.1 hp.1 p.2) hK_cont_tau
      fun p hp τ ↦ (Real.norm_eq_abs _).trans_le (hB p.1 hp.1 p.2 τ).1
  refine hInt_cont.congr_of_eventuallyEq ?_
  filter_upwards [hU_nhds] with p hp
  exact ellipticPoissonExt_of_ne h (hp.1.2.trans hr0).ne p.2

private lemma tendsto_ellipticPoissonExt_interior_bdry {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {h : ℝ → ℝ} (hh : Continuous h) (hPer : Function.Periodic h (2 * Real.pi)) (φ₀ : ℝ) :
    let hatEta := ellipticHatEta a b; let S : Set (ℝ × ℝ) := Set.Icc 0 hatEta ×ˢ Set.univ
    Tendsto (fun p : ℝ × ℝ ↦ ellipticPoissonExt a b h p.1 p.2)
      (𝓝[{p ∈ S | p.1 < hatEta}] (hatEta, φ₀)) (𝓝 (h φ₀)) := by
  dsimp only; set hatEta := ellipticHatEta a b
  have hhat : 0 < hatEta := ellipticHatEta_pos hb hba
  set S : Set (ℝ × ℝ) := Set.Icc 0 hatEta ×ˢ Set.univ
  set S₁ : Set (ℝ × ℝ) := {p ∈ S | p.1 < hatEta}
  have hh_int : IntervalIntegrable h volume 0 (2 * Real.pi) := hh.intervalIntegrable 0 (2 * Real.pi)
  let g : ℂ → ℝ := fun z ↦ hPer.lift (Complex.arg z : Real.Angle)
  have hlift_cont : Continuous hPer.lift := continuous_coinduced_dom.mpr hh
  have hg_cont : ContinuousOn g (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := fun z hz ↦ by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact (hlift_cont.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz0)).continuousWithinAt
  have hg_circleMap : ∀ τ : ℝ, g (circleMap 0 1 τ) = h τ := fun τ ↦ by
    have hcm : circleMap 0 1 τ = (((τ : Real.Angle).toCircle : Circle) : ℂ) := by
      simp [circleMap, Circle.coe_exp, Real.Angle.toCircle_coe]
    dsimp only [g]; rw [hcm, Real.Angle.arg_toCircle]; exact hPer.lift_coe τ
  let w : ℝ × ℝ → ℂ := fun p ↦
    (Real.exp (p.1 - hatEta) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hw_cont : Continuous w := by dsimp only [w]; fun_prop
  have hw_bdry : w (hatEta, φ₀) = circleMap 0 1 φ₀ := by simp [w, circleMap]
  have hz_mem : circleMap 0 1 φ₀ ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
    simp [circleMap, Complex.norm_exp_ofReal_mul_I]
  have hw_tendsto :
      Tendsto w (𝓝[S₁] (hatEta, φ₀)) (𝓝[Metric.ball (0 : ℂ) |(1 : ℝ)|] (circleMap 0 1 φ₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w
      (hw_bdry ▸ hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [Metric.mem_ball, dist_zero_right, abs_one, w, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Real.exp_lt_one_iff.mpr (by linarith [hp.2])
  have h_pk_lim : Tendsto (fun p ↦ TauCeti.planarPoissonIntegral g 0 1 (w p))
      (𝓝[S₁] (hatEta, φ₀)) (𝓝 (h φ₀)) := by
    rw [← hg_circleMap φ₀]
    exact (TauCeti.tendsto_planarPoissonIntegral hg_cont hz_mem).comp hw_tendsto
  have hR_cont_all := continuousOn_ellipticRemainderKernel hhat
  have h_rem_cont := continuousWithinAt_integral_mul_slab (I := Set.Icc 0 hatEta) (φ₀ := φ₀)
    ⟨hhat.le, le_rfl⟩ hh_int (ellipticRemainderKernel hatEta) hR_cont_all
    (fun _ hη φ τ ↦ norm_ellipticRemainderKernel_le hhat hη φ τ)
  have h_rem_lim : Tendsto
      (fun p : ℝ × ℝ ↦
        ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ellipticRemainderKernel hatEta p.1 p.2 τ)
      (𝓝[S₁] (hatEta, φ₀)) (𝓝 0) := by
    have h0 : (∫ τ in (0 : ℝ)..(2 * Real.pi),
        h τ * ellipticRemainderKernel hatEta hatEta φ₀ τ) = 0 := by
      simp [ellipticRemainderKernel_hatEta]
    simpa only [h0] using
      h_rem_cont.tendsto.mono_left (nhdsWithin_mono _ (fun _ hp ↦ hp.1 : S₁ ⊆ S))
  have h_sum_lim : Tendsto
      (fun p : ℝ × ℝ ↦ TauCeti.planarPoissonIntegral g 0 1 (w p) +
        ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ellipticRemainderKernel hatEta p.1 p.2 τ)
      (𝓝[S₁] (hatEta, φ₀)) (𝓝 (h φ₀)) := by simpa using h_pk_lim.add h_rem_lim
  refine h_sum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [ellipticPoissonExt_of_ne h hp.2.ne, ellipticPoissonIntegral_def]
  have hker_split :
      (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ellipticKernel hatEta p.1 p.2 τ) =
      ∫ τ in (0 : ℝ)..(2 * Real.pi),
        (h τ * ((1 / (2 * Real.pi)) *
            poissonKernel 0 (w p) (Complex.exp ((τ : ℂ) * Complex.I))) +
          h τ * ellipticRemainderKernel hatEta p.1 p.2 τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      rw [ellipticKernel_eq_poissonKernel_add_remainder hhat hp.1.1.1 hp.2 p.2 τ, mul_add]
  change _ = ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ellipticKernel hatEta p.1 p.2 τ
  rw [hker_split]
  have hpk_c : Continuous (fun τ : ℝ ↦
      poissonKernel 0 (w p) (Complex.exp ((τ : ℂ) * Complex.I))) := by
    have hw_not_sphere : w p ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
      simp only [Metric.mem_sphere, dist_zero_right, abs_one, w, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (Real.exp_lt_one_iff.mpr (by linarith [hp.2])).ne
    exact (TauCeti.continuousOn_poissonKernel (c := 0) hw_not_sphere).comp_continuous
      (f := fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * Complex.I))
      (by fun_prop) fun τ ↦ by simp [Complex.norm_exp_ofReal_mul_I]
  have hrem_c : Continuous (fun τ : ℝ ↦ ellipticRemainderKernel hatEta p.1 p.2 τ) :=
    hR_cont_all.comp_continuous (f := fun τ : ℝ ↦ (p.1, p.2, τ)) (by fun_prop)
      fun τ ↦ ⟨hp.1.1, trivial, trivial⟩
  rw [intervalIntegral.integral_add
    (hh_int.mul_continuousOn (hpk_c.const_mul (1 / (2 * Real.pi))).continuousOn)
    (hh_int.mul_continuousOn hrem_c.continuousOn)]
  congr 1
  rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (poissonKernel 0 (w p) • g) (circleMap 0 1 θ)) =
      ∫ τ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (w p) (Complex.exp ((τ : ℂ) * Complex.I)) * h τ :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      change poissonKernel 0 (w p) (circleMap 0 1 τ) * g (circleMap 0 1 τ) = _
      rw [hg_circleMap τ]; simp [circleMap]
  rw [hint_eq, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun τ _ ↦ by ring

/-- For $0 < b < a$ and continuous $2\pi$-periodic boundary data $h : \mathbb{R} \to \mathbb{R}$,
the boundary-extended elliptic Poisson integral `ellipticPoissonExt a b h` is jointly continuous on
$[0, \hat{\eta}] \times \mathbb{R}$. -/
theorem continuousOn_ellipticPoissonExt {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {h : ℝ → ℝ} (hh : Continuous h) (hPer : Function.Periodic h (2 * Real.pi)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ellipticPoissonExt a b h p.1 p.2)
      (Set.Icc 0 (ellipticHatEta a b) ×ˢ Set.univ) := by
  set hatEta := ellipticHatEta a b
  set S : Set (ℝ × ℝ) := Set.Icc 0 hatEta ×ˢ Set.univ
  intro ⟨η₀, φ₀⟩ hp₀
  rcases lt_or_eq_of_le hp₀.1.2 with hη_lt | hη_eq
  · exact (continuousAt_ellipticPoissonExt_of_lt hb hba hp₀.1.1 hη_lt
      (hh.intervalIntegrable 0 (2 * Real.pi))).continuousWithinAt
  · subst hη_eq
    have hS_union : S = {p ∈ S | p.1 < hatEta} ∪ {p ∈ S | p.1 = hatEta} := by
      ext p
      exact ⟨fun hp ↦ (lt_or_eq_of_le hp.1.2).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    rw [ContinuousWithinAt, ellipticPoissonExt_hatEta, hS_union, nhdsWithin_union, tendsto_sup]
    refine ⟨tendsto_ellipticPoissonExt_interior_bdry hb hba hh hPer φ₀, ?_⟩
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ h p.2)
        (𝓝[{p ∈ S | p.1 = hatEta}] (hatEta, φ₀)) (𝓝 (h φ₀)) :=
      ((hh.comp continuous_snd).continuousAt).continuousWithinAt
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [hp.2, ellipticPoissonExt_hatEta]

/-- Complete solution of the elliptic-coordinate Dirichlet problem: for $0 < b < a$ and continuous
$2\pi$-periodic boundary data $h : \mathbb{R} \to \mathbb{R}$, `ellipticPoissonExt a b h` is
continuous on $[0, \hat{\eta}] \times \mathbb{R}$, satisfies $\partial_\eta^2 g + \partial_\varphi^2
g = 0$ on $(0, \hat{\eta}) \times \mathbb{R}$, matches $h$ along $\eta = \hat{\eta}$, is even along
$\eta = 0$, and has odd radial derivative along $\eta = 0$. -/
theorem elliptic_dirichlet_solution {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {h : ℝ → ℝ} (hh : Continuous h) (hPer : Function.Periodic h (2 * Real.pi)) :
    let g := ellipticPoissonExt a b h; let hatEta := ellipticHatEta a b
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 hatEta ×ˢ Set.univ) ∧
      (∀ η ∈ Set.Ioo 0 hatEta, ∀ φ : ℝ,
        deriv (fun η' ↦ deriv (fun t ↦ g t φ) η') η +
          deriv (fun φ' ↦ deriv (fun s ↦ g η s) φ') φ = 0) ∧
      (∀ φ : ℝ, g hatEta φ = h φ) ∧ (∀ φ : ℝ, g 0 (-φ) = g 0 φ) ∧
      (∀ φ : ℝ, deriv (fun t ↦ g t (-φ)) 0 = -deriv (fun t ↦ g t φ) 0) := by
  dsimp only; set hatEta := ellipticHatEta a b
  have hhat : 0 < hatEta := ellipticHatEta_pos hb hba
  have hh_int : IntervalIntegrable h volume 0 (2 * Real.pi) := hh.intervalIntegrable 0 (2 * Real.pi)
  refine ⟨continuousOn_ellipticPoissonExt hb hba hh hPer, ?_,
    fun φ ↦ ellipticPoissonExt_hatEta a b h φ, ?_, ?_⟩
  · intro η hη φ
    have hev_inner : ∀ᶠ η' in 𝓝 η, deriv (fun t ↦ ellipticPoissonExt a b h t φ) η' =
        deriv (fun t ↦ ellipticPoissonIntegral a b h t φ) η' := by
      filter_upwards [isOpen_Iio.mem_nhds hη.2] with η' hη'
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_Iio.mem_nhds hη'] with t ht
      exact ellipticPoissonExt_of_ne h (ne_of_lt ht) φ
    rw [Filter.EventuallyEq.deriv_eq hev_inner,
      show (fun s ↦ ellipticPoissonExt a b h η s) = fun s ↦ ellipticPoissonIntegral a b h η s from
        funext fun s ↦ ellipticPoissonExt_of_ne h hη.2.ne s]
    exact ellipticPoissonIntegral_pde hb hba hη hh_int φ
  · intro φ
    rw [ellipticPoissonExt_of_ne h hhat.ne (-φ), ellipticPoissonExt_of_ne h hhat.ne φ]
    exact ellipticPoissonIntegral_zero_even a b h φ
  · intro φ
    have hev : ∀ ψ : ℝ, (fun t ↦ ellipticPoissonExt a b h t ψ) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ ellipticPoissonIntegral a b h t ψ := fun ψ ↦ by
      filter_upwards [isOpen_Iio.mem_nhds hhat] with t ht
      exact ellipticPoissonExt_of_ne h (ne_of_lt ht) ψ
    rw [Filter.EventuallyEq.deriv_eq (hev (-φ)), Filter.EventuallyEq.deriv_eq (hev φ)]
    exact ellipticPoissonIntegral_deriv_zero_odd hb hba hh_int φ

/-! ### Term-by-Term, Kernel, and Integral Equivalence with the Ghizzetti Annulus Solution -/

private lemma ghizzetti_exp_identities {a b : ℝ} (hb : 0 < b) (hba : b < a) (η : ℝ) (k : ℕ) :
    let q := annulusRadiusQ a b; let hatEta := ellipticHatEta a b; let r := q * Real.exp η
    (r ^ k * (1 + (q / r) ^ (2 * k)) =
      2 * Real.cosh ((k : ℝ) * η) * Real.exp (-((k : ℝ) * hatEta))) ∧
    (1 + q ^ (2 * k) = 2 * Real.cosh ((k : ℝ) * hatEta) * Real.exp (-((k : ℝ) * hatEta))) ∧
    (r ^ k * (1 - (q / r) ^ (2 * k)) =
      2 * Real.sinh ((k : ℝ) * η) * Real.exp (-((k : ℝ) * hatEta))) ∧
    (1 - q ^ (2 * k) = 2 * Real.sinh ((k : ℝ) * hatEta) * Real.exp (-((k : ℝ) * hatEta))) := by
  dsimp only
  set q := annulusRadiusQ a b; set hatEta := ellipticHatEta a b; set r := q * Real.exp η
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hexp_hat : Real.exp (-hatEta) = q := exp_neg_ellipticHatEta hb hba
  have hqr : q / r = Real.exp (-η) := by
    dsimp only [r]; rw [Real.exp_neg, div_mul_eq_div_div, div_self hq_pos.ne', one_div]
  have hr_pow : r ^ k = Real.exp ((k : ℝ) * η - (k : ℝ) * hatEta) := by
    dsimp only [r]; rw [mul_pow, ← hexp_hat, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have e1 : Real.exp ((k : ℝ) * η - (k : ℝ) * hatEta) * 1 =
      Real.exp ((k : ℝ) * η) * Real.exp (-((k : ℝ) * hatEta)) := by
    rw [mul_one, ← Real.exp_add, ← sub_eq_add_neg]
  have e2 : Real.exp ((k : ℝ) * η - (k : ℝ) * hatEta) * Real.exp ((2 * k : ℕ) * -η) =
      Real.exp (-((k : ℝ) * η)) * Real.exp (-((k : ℝ) * hatEta)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have d1 : Real.exp ((k : ℝ) * hatEta) * Real.exp (-((k : ℝ) * hatEta)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have d2 : Real.exp (-((k : ℝ) * hatEta)) * Real.exp (-((k : ℝ) * hatEta)) =
      Real.exp (((2 * k : ℕ) : ℝ) * -hatEta) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  exact ⟨by rw [hr_pow, hqr, ← Real.exp_nat_mul, Real.cosh_eq]; linear_combination e1 + e2,
    by rw [← hexp_hat, ← Real.exp_nat_mul, Real.cosh_eq]; linear_combination -d1 - d2,
    by rw [hr_pow, hqr, ← Real.exp_nat_mul, Real.sinh_eq]; linear_combination e1 - e2,
    by rw [← hexp_hat, ← Real.exp_nat_mul, Real.sinh_eq]; linear_combination -d1 + d2⟩

/-- Exact identity between the hyperbolic cosine mode ratio $\cosh(k\eta) / \cosh(k\hat{\eta})$
and the radial cosine coefficient $r^k \frac{1 + (q/r)^{2k}}{1 + q^{2k}}$ under
$r = q e^\eta$, $\hat{\eta} = -\log q$. -/
theorem cosh_ratio_eq_ghizzetti_coeff {a b : ℝ} (hb : 0 < b) (hba : b < a) (η : ℝ) (k : ℕ) :
    let q := annulusRadiusQ a b; let hatEta := ellipticHatEta a b; let r := q * Real.exp η
    Real.cosh (k * η) / Real.cosh (k * hatEta) =
      r ^ k * ((1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k))) := by
  obtain ⟨hnum, hden, _, _⟩ := ghizzetti_exp_identities hb hba η k
  dsimp only at hnum hden ⊢; rw [← mul_div_assoc, hnum, hden]
  have hc_ne : Real.cosh ((k : ℝ) * ellipticHatEta a b) ≠ 0 := (Real.cosh_pos _).ne'
  have he_ne : Real.exp (-((k : ℝ) * ellipticHatEta a b)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Exact identity between the hyperbolic sine mode ratio $\sinh(k\eta) / \sinh(k\hat{\eta})$ and
the radial sine coefficient $r^k \frac{1 - (q/r)^{2k}}{1 - q^{2k}}$ for $k \ge 1$ under
$r = q e^\eta$, $\hat{\eta} = -\log q$. -/
theorem sinh_ratio_eq_ghizzetti_coeff {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (η : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let q := annulusRadiusQ a b; let hatEta := ellipticHatEta a b; let r := q * Real.exp η
    Real.sinh (k * η) / Real.sinh (k * hatEta) =
      r ^ k * ((1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k))) := by
  obtain ⟨_, _, hnum, hden⟩ := ghizzetti_exp_identities hb hba η k
  dsimp only at hnum hden ⊢; rw [← mul_div_assoc, hnum, hden]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hs_ne : Real.sinh ((k : ℝ) * ellipticHatEta a b) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hk_pos (ellipticHatEta_pos hb hba))).ne'
  have he_ne : Real.exp (-((k : ℝ) * ellipticHatEta a b)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- For $0 < b < a$, the elliptic Dirichlet kernel at $(\eta, \varphi)$ equals the circular-annulus
Fourier series kernel evaluated at $r = q e^\eta$ and $\theta = \varphi$. -/
theorem ellipticKernel_eq_ghizzetti_series {a b : ℝ} (hb : 0 < b) (hba : b < a) (η φ τ : ℝ) :
    let q := annulusRadiusQ a b; let r := q * Real.exp η
    ellipticKernel (ellipticHatEta a b) η φ τ = 1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n : ℕ,
      let k := n + 1
      r ^ k * (((1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k))) * Real.cos (k * φ) * Real.cos (k * τ) +
        ((1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k))) * Real.sin (k * φ) * Real.sin (k * τ)) := by
  dsimp only; rw [ellipticKernel_def]; refine congr_arg _ (congr_arg _ (tsum_congr fun n ↦ ?_))
  have hc := cosh_ratio_eq_ghizzetti_coeff hb hba η (n + 1)
  have hs := sinh_ratio_eq_ghizzetti_coeff (k := n + 1) hb hba η (by omega)
  dsimp only at hc hs ⊢; rw [hc, hs]; ring

/-- For $0 < b < a$, `ellipticPoissonIntegral a b h η φ` equals the circular-annulus Poisson
integral evaluated at $r = q e^\eta$ and $\theta = \varphi$. -/
theorem ellipticPoissonIntegral_eq_ghizzetti_integral {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (h : ℝ → ℝ) (η φ : ℝ) :
    let q := annulusRadiusQ a b; let r := q * Real.exp η
    ellipticPoissonIntegral a b h η φ = ∫ τ in (0 : ℝ)..(2 * Real.pi),
      h τ * (1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n : ℕ,
        let k := n + 1
        r ^ k *
          (((1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k))) * Real.cos (k * φ) * Real.cos (k * τ) +
            ((1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k))) *
              Real.sin (k * φ) * Real.sin (k * τ))) := by
  dsimp only; rw [ellipticPoissonIntegral_def]
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    simpa using congrArg (h τ * ·) (ellipticKernel_eq_ghizzetti_series hb hba η φ τ)

/-! ### Formalization Errata Counterexamples for the Swapped/Unscaled Kernel Display -/

/-- Unscaled/swapped trigonometric series expression printed in the elliptic kernel display of the
source manuscript, where $\sinh \eta / \sinh \hat{\eta}$ multiplies the cosine modes and
$\cosh \eta / \cosh \hat{\eta}$ multiplies the sine modes without the mode index $k$. -/
noncomputable def manuscriptEq21Kernel (hatEta η φ τ : ℝ) : ℝ :=
  1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n : ℕ,
    let k := n + 1
    ((Real.sinh η / Real.sinh hatEta) * Real.cos (k * φ) * Real.cos (k * τ) +
      (Real.cosh η / Real.cosh hatEta) * Real.sin (k * φ) * Real.sin (k * τ))

/-- Definitional unfolding of `manuscriptEq21Kernel`. -/
theorem manuscriptEq21Kernel_def (hatEta η φ τ : ℝ) :
    manuscriptEq21Kernel hatEta η φ τ = 1 / (2 * Real.pi) + (1 / Real.pi) * ∑' n : ℕ,
      let k := n + 1
      ((Real.sinh η / Real.sinh hatEta) * Real.cos (k * φ) * Real.cos (k * τ) +
        (Real.cosh η / Real.cosh hatEta) * Real.sin (k * φ) * Real.sin (k * τ)) := rfl

private lemma manuscript_cos2_mode_laplacian (hatEta η : ℝ) :
    deriv (fun η' ↦ deriv (fun t ↦ (Real.sinh t / Real.sinh hatEta) * Real.cos (2 * (0 : ℝ))) η')
        η +
      deriv (fun φ' ↦ deriv (fun s ↦ (Real.sinh η / Real.sinh hatEta) * Real.cos (2 * s)) φ') 0 =
      -3 * (Real.sinh η / Real.sinh hatEta) := by
  have heta_eq : deriv (fun η' ↦
      deriv (fun t ↦ (Real.sinh t / Real.sinh hatEta) * Real.cos (2 * (0 : ℝ))) η') η =
      Real.sinh η / Real.sinh hatEta := by
    have h1 : (fun t ↦ (Real.sinh t / Real.sinh hatEta) * Real.cos (2 * (0 : ℝ))) =
        fun t ↦ 0 * Real.cosh (1 * t) + (1 / Real.sinh hatEta) * Real.sinh (1 * t) := by
      ext t; simp; ring
    have hode := ellipticRadial_ode_solution 0 (1 / Real.sinh hatEta) 1 η
    have hs : (1 : ℝ) ^ 2 * (0 * Real.cosh (1 * η) + (1 / Real.sinh hatEta) * Real.sinh (1 * η)) =
        Real.sinh η / Real.sinh hatEta := by simp only [one_mul]; ring
    rw [h1]; linarith
  have hphi_eq :
      deriv (fun φ' ↦ deriv (fun s ↦ (Real.sinh η / Real.sinh hatEta) * Real.cos (2 * s)) φ') 0 =
        -4 * (Real.sinh η / Real.sinh hatEta) := by
    have h1 : (fun s ↦ (Real.sinh η / Real.sinh hatEta) * Real.cos (2 * s)) =
        fun s ↦ (Real.sinh η / Real.sinh hatEta) * Real.cos (2 * s) + 0 * Real.sin (2 * s) := by
      ext s; ring
    have hode := ellipticAngular_ode_solution (Real.sinh η / Real.sinh hatEta) 0 2 0
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero] at hode
    rw [h1]; linarith
  rw [heta_eq, hphi_eq]; ring

private lemma lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn fun t _ ↦ Real.hasDerivAt_sinh t
  rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at hslope
  nlinarith [Real.one_lt_cosh.mpr hc.1.ne']

/-- Explicit counterexample at $\hat{\eta} = 1$, $\eta = 1/2 \in (0, \hat{\eta})$, $\varphi = 0$,
$\tau = 0$:
(1) the $k = 2$ cosine mode $(\sinh \eta / \sinh \hat{\eta}) \cos(2\varphi)$ has elliptic Laplacian
$-3 \sinh(1/2) / \sinh 1 \neq 0$;
(2) $\sinh(1/2)/\sinh 1$ disagrees with $\cosh(k\eta)/\cosh(k\hat{\eta})$ for both $k = 1$ and
$k = 2$; and
(3) the unscaled series in `manuscriptEq21Kernel` fails to be summable. -/
theorem erratum_ellipticthm_counterexample :
    let hatEta : ℝ := 1; let η : ℝ := 1 / 2; let φ : ℝ := 0; let τ : ℝ := 0
    (0 < η ∧ η < hatEta) ∧
      deriv (fun η' ↦ deriv (fun t ↦ (Real.sinh t / Real.sinh hatEta) * Real.cos (2 * φ)) η') η +
        deriv (fun φ' ↦ deriv (fun s ↦ (Real.sinh η / Real.sinh hatEta) * Real.cos (2 * s)) φ') φ =
        -3 * (Real.sinh (1 / 2) / Real.sinh 1) ∧
      deriv (fun η' ↦ deriv (fun t ↦ (Real.sinh t / Real.sinh hatEta) * Real.cos (2 * φ)) η') η +
        deriv (fun φ' ↦ deriv (fun s ↦ (Real.sinh η / Real.sinh hatEta) * Real.cos (2 * s)) φ') φ ≠
        0 ∧
      Real.sinh η / Real.sinh hatEta ≠ Real.cosh (1 * η) / Real.cosh (1 * hatEta) ∧
      Real.sinh η / Real.sinh hatEta ≠ Real.cosh (2 * η) / Real.cosh (2 * hatEta) ∧
      ¬ Summable (fun n : ℕ ↦
        let k := n + 1
        (Real.sinh η / Real.sinh hatEta) * Real.cos (k * φ) * Real.cos (k * τ) +
          (Real.cosh η / Real.cosh hatEta) * Real.sin (k * φ) * Real.sin (k * τ)) := by
  dsimp only
  have hsinh_half : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)
  have hsinh_one : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hpde_val := manuscript_cos2_mode_laplacian 1 (1 / 2)
  have hne1 : Real.sinh (1 / 2) / Real.sinh 1 ≠ Real.cosh (1 * (1 / 2)) / Real.cosh (1 * 1) := by
    rw [one_mul, one_mul, ne_eq, div_eq_div_iff hsinh_one.ne' (Real.cosh_pos 1).ne']
    have hsub := (Real.sinh_sub (1 / 2) 1).symm
    linarith [Real.sinh_neg_iff.mpr (by norm_num : (1 / 2 - 1 : ℝ) < 0)]
  have hne2 : Real.sinh (1 / 2) / Real.sinh 1 ≠ Real.cosh (2 * (1 / 2)) / Real.cosh (2 * 1) := by
    intro heq
    have heq' : Real.sinh (1 / 2) / Real.sinh 1 = Real.cosh 1 / Real.cosh 2 := by
      convert heq using 2 <;> norm_num
    rw [div_eq_div_iff hsinh_one.ne' (Real.cosh_pos 2).ne'] at heq'
    have hlt2 : 2 * Real.sinh 1 * Real.cosh 1 < Real.cosh 2 := by
      rw [← Real.sinh_two_mul, mul_one]; exact Real.sinh_lt_cosh 2
    nlinarith [lt_sinh_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.cosh_pos 2]
  have hnot_sum : ¬ Summable (fun n : ℕ ↦
      let k := n + 1
      (Real.sinh (1 / 2) / Real.sinh 1) * Real.cos (k * (0 : ℝ)) * Real.cos (k * (0 : ℝ)) +
        (Real.cosh (1 / 2) / Real.cosh 1) * Real.sin (k * (0 : ℝ)) * Real.sin (k * (0 : ℝ))) := by
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero]
    exact fun hs ↦ div_ne_zero hsinh_half.ne' hsinh_one.ne'
      (tendsto_const_nhds_iff.mp hs.tendsto_atTop_zero)
  refine ⟨⟨by norm_num, by norm_num⟩, hpde_val, ?_, hne1, hne2, hnot_sum⟩
  rw [hpde_val]; exact mul_ne_zero (by norm_num) (div_ne_zero hsinh_half.ne' hsinh_one.ne')

private lemma integral_cos_int_mul_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * τ) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * τ)) τ := fun τ _ ↦
    ((hasDerivAt_id τ |>.const_mul (m : ℝ)).sin.div_const (m : ℝ)).congr_deriv
      (by dsimp only [id]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hper : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_periodic.int_mul m 0
  simp [hper]

private lemma integral_sin_int_mul_zero (m : ℤ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * τ) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ -Real.cos ((m : ℝ) * t) / (m : ℝ)) (Real.sin ((m : ℝ) * τ)) τ :=
      fun τ _ ↦ ((hasDerivAt_id τ |>.const_mul (m : ℝ)).cos.neg.div_const (m : ℝ)).congr_deriv
        (by dsimp only [id]; field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
      simpa only [zero_add, Real.cos_zero] using Real.cos_periodic.int_mul m 0
    simp [hper]

private lemma integral_cos_two_mul_manuscript_term (hatEta t φ : ℝ) (n : ℕ) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * τ) * ((1 / Real.pi) *
      ((Real.sinh t / Real.sinh hatEta) * Real.cos (((n + 1 : ℕ) : ℝ) * φ) *
          Real.cos (((n + 1 : ℕ) : ℝ) * τ) +
        (Real.cosh t / Real.cosh hatEta) * Real.sin (((n + 1 : ℕ) : ℝ) * φ) *
          Real.sin (((n + 1 : ℕ) : ℝ) * τ)))) =
    if n = 1 then (Real.sinh t / Real.sinh hatEta) * Real.cos (2 * φ) else 0 := by
  set k : ℕ := n + 1
  have hsin_int : ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * τ) * Real.sin ((k : ℝ) * τ) = 0 := by
    have hid : (fun τ : ℝ ↦ Real.cos (2 * τ) * Real.sin ((k : ℝ) * τ)) = fun τ ↦
        (1 / 2 : ℝ) * (Real.sin ((((k : ℤ) + 2 : ℤ) : ℝ) * τ) +
          Real.sin ((((k : ℤ) - 2 : ℤ) : ℝ) * τ)) := by
      ext τ; rw [show (((k : ℤ) + 2 : ℤ) : ℝ) * τ = (k : ℝ) * τ + 2 * τ by push_cast; ring,
        show (((k : ℤ) - 2 : ℤ) : ℝ) * τ = (k : ℝ) * τ - 2 * τ by push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring
    rw [hid, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_sin_int_mul_zero, integral_sin_int_mul_zero]; ring
  have hcos_int : ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * τ) * Real.cos ((k : ℝ) * τ) =
      if n = 1 then Real.pi else 0 := by
    have hid : (fun τ : ℝ ↦ Real.cos (2 * τ) * Real.cos ((k : ℝ) * τ)) = fun τ ↦
        (1 / 2 : ℝ) * (Real.cos ((((k : ℤ) + 2 : ℤ) : ℝ) * τ) +
          Real.cos ((((k : ℤ) - 2 : ℤ) : ℝ) * τ)) := by
      ext τ; rw [show (((k : ℤ) + 2 : ℤ) : ℝ) * τ = (k : ℝ) * τ + 2 * τ by push_cast; ring,
        show (((k : ℤ) - 2 : ℤ) : ℝ) * τ = (k : ℝ) * τ - 2 * τ by push_cast; ring,
        Real.cos_add, Real.cos_sub]; ring
    rw [hid, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int_mul_zero (by omega)]
    split_ifs with hn1
    · subst hn1; dsimp only [k]; norm_num; ring
    · rw [integral_cos_int_mul_zero (by dsimp only [k]; omega)]; ring
  have hrewrite : (fun τ : ℝ ↦ Real.cos (2 * τ) * ((1 / Real.pi) *
      ((Real.sinh t / Real.sinh hatEta) * Real.cos ((k : ℝ) * φ) * Real.cos ((k : ℝ) * τ) +
        (Real.cosh t / Real.cosh hatEta) * Real.sin ((k : ℝ) * φ) * Real.sin ((k : ℝ) * τ)))) =
      fun τ ↦ ((1 / Real.pi) * (Real.sinh t / Real.sinh hatEta) * Real.cos ((k : ℝ) * φ)) *
          (Real.cos (2 * τ) * Real.cos ((k : ℝ) * τ)) +
        ((1 / Real.pi) * (Real.cosh t / Real.cosh hatEta) * Real.sin ((k : ℝ) * φ)) *
          (Real.cos (2 * τ) * Real.sin ((k : ℝ) * τ)) := by ext τ; ring
  rw [hrewrite, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hcos_int, hsin_int, mul_zero, add_zero]
  split_ifs with hn1
  · subst hn1; have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp only [k]; push_cast; field_simp
  · ring

/-- Counterexample on genuine correlated-disk parameters $R = 1 > 0$,
$\rho = 3/5 \in (-1, 1) \setminus \{0\}$ ($a = \mathrm{ellipseSemiMajor}(1, 3/5)$,
$b = \mathrm{ellipseSemiMinor}(1, 3/5)$, $\hat{\eta} = \mathrm{ellipticHatEta}(a, b) > 0$,
$\eta = \hat{\eta}/2 \in (0, \hat{\eta})$) with smooth $2\pi$-periodic boundary data
$h(\tau) = \cos(2\tau)$:
(1) integrating $h$ mode-by-mode against the manuscript's swapped/unscaled kernel terms converges to
$g_{\mathrm{ms}}(\tilde{\eta}, \varphi) = (\sinh \tilde{\eta} / \sinh \hat{\eta}) \cos(2\varphi)$;
(2) $g_{\mathrm{ms}}$ fails $\partial_\eta^2 g + \partial_\varphi^2 g = 0$ at $(\eta, 0)$;
(3) $\partial_{\tilde{\eta}} g_{\mathrm{ms}}|_{\tilde{\eta} = 0}$ fails to be odd at $\varphi = 0$;
and (4) the pointwise series in `manuscriptEq21Kernel hatEta η 0 0` is not summable. -/
theorem erratum_ellipticthm_counterexample_correlated :
    let R : ℝ := 1; let ρ : ℝ := 3 / 5
    let a : ℝ := ellipseSemiMajor R ρ; let b : ℝ := ellipseSemiMinor R ρ
    let hatEta : ℝ := ellipticHatEta a b; let η : ℝ := hatEta / 2
    let h : ℝ → ℝ := fun τ ↦ Real.cos (2 * τ)
    let g_ms : ℝ → ℝ → ℝ := fun t φ ↦ (Real.sinh t / Real.sinh hatEta) * Real.cos (2 * φ)
    (0 < R ∧ ρ ∈ Set.Ioo (-1 : ℝ) 1 ∧ ρ ≠ 0 ∧ 0 < b ∧ b < a ∧ η ∈ Set.Ioo 0 hatEta ∧
        ContDiff ℝ ⊤ h ∧ Function.Periodic h (2 * Real.pi)) ∧
      (∀ t φ : ℝ,
        (1 / (2 * Real.pi)) * (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ) = 0 ∧
        HasSum (fun n : ℕ ↦
            let k := n + 1
            ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * ((1 / Real.pi) *
              ((Real.sinh t / Real.sinh hatEta) * Real.cos (k * φ) * Real.cos (k * τ) +
                (Real.cosh t / Real.cosh hatEta) * Real.sin (k * φ) * Real.sin (k * τ))))
          (g_ms t φ)) ∧
      deriv (fun η' ↦ deriv (fun t ↦ g_ms t 0) η') η +
        deriv (fun φ' ↦ deriv (fun s ↦ g_ms η s) φ') 0 ≠ 0 ∧
      deriv (fun t ↦ g_ms t (-(0 : ℝ))) 0 ≠ -deriv (fun t ↦ g_ms t 0) 0 ∧
      ¬ Summable (fun n : ℕ ↦
        let k := n + 1
        (Real.sinh η / Real.sinh hatEta) * Real.cos (k * (0 : ℝ)) * Real.cos (k * (0 : ℝ)) +
          (Real.cosh η / Real.cosh hatEta) * Real.sin (k * (0 : ℝ)) * Real.sin (k * (0 : ℝ))) := by
  dsimp only
  set a := ellipseSemiMajor 1 (3 / 5); set b := ellipseSemiMinor 1 (3 / 5)
  set hatEta := ellipticHatEta a b; set η := hatEta / 2
  have hρ_mem : (3 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ_ne : (3 / 5 : ℝ) ≠ 0 := by norm_num
  have hb : 0 < b := ellipseSemiMinor_pos zero_lt_one
  have hba : b < a := ellipseSemiMinor_lt_ellipseSemiMajor zero_lt_one hρ_mem hρ_ne
  have hhat : 0 < hatEta := ellipticHatEta_pos hb hba
  have hη_mem : η ∈ Set.Ioo 0 hatEta := ⟨half_pos hhat, half_lt_self hhat⟩
  have hh_per : Function.Periodic (fun τ : ℝ ↦ Real.cos (2 * τ)) (2 * Real.pi) := fun τ ↦ by
    change Real.cos (2 * (τ + 2 * Real.pi)) = Real.cos (2 * τ)
    rw [show 2 * (τ + 2 * Real.pi) = 2 * τ + (2 : ℤ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_periodic.int_mul 2 (2 * τ)
  have hsinh_hat : 0 < Real.sinh hatEta := Real.sinh_pos_iff.mpr hhat
  have hsinh_eta : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη_mem.1
  refine ⟨⟨zero_lt_one, hρ_mem, hρ_ne, hb, hba, hη_mem, by fun_prop, hh_per⟩, ?_, ?_, ?_, ?_⟩
  · intro t φ
    have h0_int : (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * τ)) = 0 := by
      simpa using integral_cos_int_mul_zero (m := 2) (by norm_num)
    refine ⟨by rw [h0_int, mul_zero], ?_⟩
    simp_rw [integral_cos_two_mul_manuscript_term hatEta t φ]
    simpa using (hasSum_ite_eq (1 : ℕ) ((Real.sinh t / Real.sinh hatEta) * Real.cos (2 * φ)))
  · rw [manuscript_cos2_mode_laplacian hatEta η]
    exact mul_ne_zero (by norm_num) (div_ne_zero hsinh_eta.ne' hsinh_hat.ne')
  · rw [neg_zero]
    have hd : HasDerivAt (fun t : ℝ ↦ (Real.sinh t / Real.sinh hatEta) * Real.cos (2 * (0 : ℝ)))
        (1 / Real.sinh hatEta) 0 := by
      simpa using (Real.hasDerivAt_sinh 0).div_const (Real.sinh hatEta)
    rw [hd.deriv]; linarith [one_div_pos.mpr hsinh_hat]
  · simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero]
    exact fun hs ↦ div_ne_zero hsinh_eta.ne' hsinh_hat.ne'
      (tendsto_const_nhds_iff.mp hs.tendsto_atTop_zero)

end Papers.arxiv_2109_00144
