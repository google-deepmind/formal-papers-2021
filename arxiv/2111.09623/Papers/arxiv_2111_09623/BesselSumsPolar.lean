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

public import Papers.arxiv_2111_09623.BesselSums

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polar Modified Bessel Sums and Counterexamples

This module formalizes in Lean with standard axioms the polar modified Bessel sums
`besselSumMinusPolar` (``) and `besselSumPlusPolar` (``), the Schwarz
reflection principle `besselKSlit_conj` on `Complex.slitPlane`, the agreement between the polar
sums and the holomorphic two-branch sums `besselSumMinusHol` and `besselSumPlusHol` for real
$a > 0$ (`0 < \mu < 1`), the non-real counterexample at $a = 1 + i, \lambda = 1, \mu = 1 / 2$,
and the quantitative sign and norm bounds at $a = 3, \lambda = 1, \mu = 1 / 2$.

## Main declarations

* `Papers.arxiv_2111_09623.besselPhaseMinus`, `Papers.arxiv_2111_09623.besselSumMinusPolarTerm`,
  `Papers.arxiv_2111_09623.besselSumMinusPolar`:
  phase angle $\theta_k$ and polar modified Bessel series $T_\mu(a; \lambda)$ (``),
  with unfolding formulas (`*_def`).
* `Papers.arxiv_2111_09623.besselPhasePlus`, `Papers.arxiv_2111_09623.besselSumPlusPolarTerm`,
  `Papers.arxiv_2111_09623.besselSumPlusPolar`:
  phase angle $\hat{\theta}_k$ and polar modified Bessel series $\hat{T}_\mu(a; \lambda)$
  (``), with unfolding formulas (`*_def`).
* `Papers.arxiv_2111_09623.besselKSlit_conj`:
  Schwarz reflection $K_\nu(\overline{z}) = \overline{K_\nu(z)}$ on `Complex.slitPlane`.
* `Papers.arxiv_2111_09623.besselSumMinusHol_ofReal_eq_polar`,
  `Papers.arxiv_2111_09623.besselSumPlusHol_ofReal_eq_polar`:
  equality of the holomorphic two-branch sums and the polar sums for real $a > 0$ and
  $0 < \mu < 1$.
* `Papers.arxiv_2111_09623.besselSumMinusPolar_one_half_one_add_I_im`,
  `Papers.arxiv_2111_09623.besselSumMinusHol_one_half_one_add_I_im_pos`,
  `Papers.arxiv_2111_09623.besselSumMinusPolar_one_half_one_add_I_ne_hol`,
  `Papers.arxiv_2111_09623.exists_besselSumMinusPolar_ne_hol`:
  failure of the polar formula `` for non-real $a \in \Sigma_{\pi / 2}$ at
  $a = 1 + i, \lambda = 1, \mu = 1 / 2$.
* `Papers.arxiv_2111_09623.besselSumMinusPolar_one_half_three_one_bounds`:
  realness, strict negativity, and norm bound $< 1 / 2$ at $a = 3, \lambda = 1, \mu = 1 / 2$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`):
  - Section 2.2 (``, lines 266–270): `besselPhaseMinus`, `besselSumMinusPolarTerm`,
    `besselSumMinusPolar`, `besselSumMinusHol_ofReal_eq_polar`.
  - Section 3 (``, lines 346–353): `besselPhasePlus`, `besselSumPlusPolarTerm`,
    `besselSumPlusPolar`, `besselSumPlusHol_ofReal_eq_polar`.
  - Section 4 (line 368): `besselSumMinusPolar_one_half_three_one_bounds`.

## Formalization Notes

* Sections 2.2 and 3 (lines 267–280 and 345–356): the polar representations `` and
  `` hold for real $a > 0$, $\lambda > 0$, $0 < \mu < 1$, but fail for non-real $a$ in
  $|\arg a| < \pi / 2$ (witnessed at $a = 1 + i$, $\lambda = 1$, $\mu = 1 / 2$ in
  `besselSumMinusPolar_one_half_one_add_I_ne_hol` and `exists_besselSumMinusPolar_ne_hol`).
* Section 4 (line 368): prints $10^5$ instead of $10^{-5}$ at $a = 3, \lambda = 1, \mu = 1 / 2$;
  `besselSumMinusPolar_one_half_three_one_bounds` establishes that `besselSumMinusPolar (1 / 2) 3 1`
  is real, strictly negative, and has norm strictly less than $1 / 2$.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 1. Polar Bessel Sums (``, ``) -/

/-- Phase angle $\theta_k = \arg\bigl(X_k^{\mu - 1/2} K_{1/2 - \mu}(X_k)\bigr)$ in ``. -/
noncomputable def besselPhaseMinus (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) : ℝ :=
  ((besselArgMinusPlus a lam k) ^ ((μ - 1 / 2 : ℝ) : ℂ) *
    besselKSlit (1 / 2 - μ) (besselArgMinusPlus a lam k)).arg

/-- Unfolding formula for `besselPhaseMinus`. -/
theorem besselPhaseMinus_def (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselPhaseMinus μ a lam k =
      ((besselArgMinusPlus a lam k) ^ ((μ - 1 / 2 : ℝ) : ℂ) *
        besselKSlit (1 / 2 - μ) (besselArgMinusPlus a lam k)).arg := by rfl

/-- $k$-th summand of the polar modified Bessel series ``. -/
noncomputable def besselSumMinusPolarTerm (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  ((Real.sin (Real.pi * μ - besselPhaseMinus μ a lam k) / Real.sin (Real.pi * μ) *
    ‖besselKSlit (1 / 2 - μ) (besselArgMinusPlus a lam k) /
      (besselArgMinusPlus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ : ℝ) : ℂ)

/-- Unfolding formula for `besselSumMinusPolarTerm`. -/
theorem besselSumMinusPolarTerm_def (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselSumMinusPolarTerm μ a lam k =
      ((Real.sin (Real.pi * μ - besselPhaseMinus μ a lam k) / Real.sin (Real.pi * μ) *
        ‖besselKSlit (1 / 2 - μ) (besselArgMinusPlus a lam k) /
          (besselArgMinusPlus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ : ℝ) : ℂ) := by rfl

/-- Polar modified Bessel sum $T_\mu(a; \lambda)$ defined in ``. -/
noncomputable def besselSumMinusPolar (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
    (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) *
    ∑' k : ℕ, besselSumMinusPolarTerm μ a lam k

/-- Unfolding formula for `besselSumMinusPolar`. -/
theorem besselSumMinusPolar_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    besselSumMinusPolar μ a lam =
      (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
        (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) *
        ∑' k : ℕ, besselSumMinusPolarTerm μ a lam k := by rfl

/-- Phase angle $\hat{\theta}_k = \arg\bigl(\hat{X}_k^{\mu - 1/2} K_{1/2 - \mu}(\hat{X}_k)\bigr)$
in ``. -/
noncomputable def besselPhasePlus (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) : ℝ :=
  ((besselArgPlusPlus a lam k) ^ ((μ - 1 / 2 : ℝ) : ℂ) *
    besselKSlit (1 / 2 - μ) (besselArgPlusPlus a lam k)).arg

/-- Unfolding formula for `besselPhasePlus`. -/
theorem besselPhasePlus_def (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselPhasePlus μ a lam k =
      ((besselArgPlusPlus a lam k) ^ ((μ - 1 / 2 : ℝ) : ℂ) *
        besselKSlit (1 / 2 - μ) (besselArgPlusPlus a lam k)).arg := by rfl

/-- $k$-th summand of the polar modified Bessel series ``. -/
noncomputable def besselSumPlusPolarTerm (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  ((Real.sin (Real.pi * μ - besselPhasePlus μ a lam k) / Real.sin (Real.pi * μ) *
    ‖besselKSlit (1 / 2 - μ) (besselArgPlusPlus a lam k) /
      (besselArgPlusPlus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ : ℝ) : ℂ)

/-- Unfolding formula for `besselSumPlusPolarTerm`. -/
theorem besselSumPlusPolarTerm_def (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselSumPlusPolarTerm μ a lam k =
      ((Real.sin (Real.pi * μ - besselPhasePlus μ a lam k) / Real.sin (Real.pi * μ) *
        ‖besselKSlit (1 / 2 - μ) (besselArgPlusPlus a lam k) /
          (besselArgPlusPlus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ : ℝ) : ℂ) := by rfl

/-- Polar modified Bessel sum $\hat{T}_\mu(a; \lambda)$ defined in ``. -/
noncomputable def besselSumPlusPolar (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
    (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) *
    ∑' k : ℕ, besselSumPlusPolarTerm μ a lam k

/-- Unfolding formula for `besselSumPlusPolar`. -/
theorem besselSumPlusPolar_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    besselSumPlusPolar μ a lam =
      (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
        (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) *
        ∑' k : ℕ, besselSumPlusPolarTerm μ a lam k := by rfl

/-! ### 2. Schwarz Reflection and Real-$a > 0$ Equivalence -/

private lemma hasDerivAt_star_comp_star {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (star z)) :
    HasDerivAt (fun w : ℂ ↦ star (f (star w))) (star f') z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h1 : Tendsto (fun t : ℂ ↦ star (t⁻¹ • (f (star z + t) - f (star z)))) (𝓝[≠] 0)
      (𝓝 (star f')) :=
    (continuous_star.tendsto f').comp hf
  have hstar0 : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using continuous_star.tendsto (0 : ℂ)
  have hstar_tend : Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hstar0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [eventually_mem_nhdsWithin] with t ht; exact star_ne_zero.mpr ht)
  refine (h1.comp hstar_tend).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [star_smul, star_inv₀, star_star, star_sub, ← star_add]

/-- Schwarz reflection principle for `besselKSlit` on `Complex.slitPlane`:
$K_\nu(\overline{z}) = \overline{K_\nu(z)}$ for all $\nu \in \mathbb{R}$ and
$z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem besselKSlit_conj (ν : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselKSlit ν (star z) = star (besselKSlit ν z) := by
  have hz_open : z ∈ Complex.openSector Real.pi := by
    refine Complex.mem_openSector_iff.mpr ⟨Complex.slitPlane_ne_zero hz, ?_⟩
    rw [abs_lt]
    exact ⟨Complex.neg_pi_lt_arg z,
      lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)⟩
  let f : ℂ → ℂ := besselKSlit ν
  let g : ℂ → ℂ := fun w ↦ star (besselKSlit ν (star w))
  have hf_ana : AnalyticOnNhd ℂ f (Complex.openSector Real.pi) :=
    fun w hw ↦ analyticOnNhd_besselKSlit ν w (Complex.openSector_subset_slitPlane le_rfl hw)
  have hg_diff : DifferentiableOn ℂ g (Complex.openSector Real.pi) := fun w hw ↦ by
    have hw_star : star w ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane le_rfl (Complex.conj_mem_openSector_iff.mpr hw)
    exact (hasDerivAt_star_comp_star
      (analyticOnNhd_besselKSlit ν (star w) hw_star).differentiableAt.hasDerivAt)
      |>.differentiableAt.differentiableWithinAt
  have hg_ana := hg_diff.analyticOnNhd (Complex.isOpen_openSector Real.pi)
  let seq : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
  have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
      exact (Complex.continuous_ofReal.tendsto 1).comp (by simpa using tendsto_const_nhds.add hinv)
    · filter_upwards with n h1
      have hr : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := Complex.ofReal_inj.mp (by simpa [seq] using h1)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), f w = g w := by
    refine htend.frequently (Frequently.of_forall fun n ↦ ?_)
    have hx : 0 < 1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hre : 0 < (((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; exact hx
    dsimp [f, g, seq]
    simp only [Complex.conj_ofReal]
    rw [besselKSlit_eq_besselK ν hre, Complex.besselK_ofReal, Complex.conj_ofReal]
  have heq := hf_ana.eqOn_of_preconnected_of_frequently_eq hg_ana
    (Complex.isPreconnected_openSector Real.pi)
    (Complex.ofReal_mem_openSector zero_lt_one Real.pi_pos) hfreq hz_open
  exact (star_eq_iff_star_eq.mp heq.symm).symm

private lemma olvers_prefactor_real_eq {μ a : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        (a : ℂ) ^ ((1 - 2 * μ : ℝ) : ℂ) * (2 * (Real.sin (Real.pi * μ) : ℂ)) =
      (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
        ((a : ℂ) ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by
  have hsin_pos : 0 < Real.sin (Real.pi * μ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hμ0) (by nlinarith [Real.pi_pos])
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ0).ne'
  have href := Real.Gamma_mul_Gamma_one_sub μ
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h2pow : (2 : ℝ) ^ (3 / 2 - μ) = 2 * ((2 : ℝ) ^ (μ - 1 / 2))⁻¹ := by
    rw [show (3 / 2 - μ : ℝ) = 1 + (1 / 2 - μ) by ring, Real.rpow_add two_pos, Real.rpow_one,
      show 1 / 2 - μ = -(μ - 1 / 2) by ring, Real.rpow_neg zero_le_two]
  have hreal : Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
      (2 * Real.sin (Real.pi * μ)) =
      (2 : ℝ) ^ (3 / 2 - μ) * Real.sqrt Real.pi / Real.Gamma μ := by
    have hG1 : Real.Gamma (1 - μ) * Real.sin (Real.pi * μ) = Real.pi / Real.Gamma μ := by
      rw [eq_div_iff hGμ]
      calc Real.Gamma (1 - μ) * Real.sin (Real.pi * μ) * Real.Gamma μ
          = (Real.Gamma μ * Real.Gamma (1 - μ)) * Real.sin (Real.pi * μ) := by ring
        _ = Real.pi := by rw [href, div_mul_cancel₀ _ hsin_pos.ne']
    rw [h2pow]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2mu_ne : (2 : ℝ) ^ (μ - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    calc Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
          (2 * Real.sin (Real.pi * μ))
        = (Real.Gamma (1 - μ) * Real.sin (Real.pi * μ)) * 2 /
            (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) := by ring
      _ = (Real.pi / Real.Gamma μ) * 2 / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) := by
          rw [hG1]
      _ = (Real.sqrt Real.pi * Real.sqrt Real.pi / Real.Gamma μ) * 2 /
            (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) := by rw [hpi_sq]
      _ = 2 * ((2 : ℝ) ^ (μ - 1 / 2))⁻¹ * Real.sqrt Real.pi / Real.Gamma μ := by
          field_simp [hGμ, hsqrt_ne, h2mu_ne]
  have hc := congrArg Complex.ofReal hreal
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two,
    ← Complex.ofReal_cpow zero_le_two]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at hc
  rw [show ((1 - 2 * μ : ℝ) : ℂ) = -((2 * μ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_neg]
  calc (Real.Gamma (1 - μ) : ℂ) /
          ((Real.sqrt Real.pi : ℂ) * (((2 : ℝ) ^ (μ - 1 / 2) : ℝ) : ℂ)) *
          ((a : ℂ) ^ ((2 * μ - 1 : ℝ) : ℂ))⁻¹ * (2 * (Real.sin (Real.pi * μ) : ℂ))
      = ((Real.Gamma (1 - μ) : ℂ) /
          ((Real.sqrt Real.pi : ℂ) * (((2 : ℝ) ^ (μ - 1 / 2) : ℝ) : ℂ)) *
          (2 * (Real.sin (Real.pi * μ) : ℂ))) * ((a : ℂ) ^ ((2 * μ - 1 : ℝ) : ℂ))⁻¹ := by ring
    _ = (((2 : ℝ) ^ (3 / 2 - μ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) / (Real.Gamma μ : ℂ) *
          ((a : ℂ) ^ ((2 * μ - 1 : ℝ) : ℂ))⁻¹ := by rw [hc]
    _ = (((2 : ℝ) ^ (3 / 2 - μ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          ((a : ℂ) ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by ring

private lemma two_branch_conj_polar_div_sin {μ : ℝ} (hsin : Real.sin (Real.pi * μ) ≠ 0)
    {X : ℂ} (hX : X ∈ Complex.slitPlane) :
    Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (star X) / (star X) ^ ((1 / 2 - μ : ℝ) : ℂ)) =
      (2 * (Real.sin (Real.pi * μ) : ℂ)) *
        ((Real.sin (Real.pi * μ -
            (X ^ ((μ - 1 / 2 : ℝ) : ℂ) * besselKSlit (1 / 2 - μ) X).arg) /
          Real.sin (Real.pi * μ) *
          ‖besselKSlit (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)‖ : ℝ) : ℂ) := by
  set W : ℂ := besselKSlit (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)
  have hW_eq : W = X ^ ((μ - 1 / 2 : ℝ) : ℂ) * besselKSlit (1 / 2 - μ) X := by
    dsimp [W]
    rw [show ((μ - 1 / 2 : ℝ) : ℂ) = -((1 / 2 - μ : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, div_eq_inv_mul]
  have hstar_W :
      besselKSlit (1 / 2 - μ) (star X) / (star X) ^ ((1 / 2 - μ : ℝ) : ℂ) = star W := by
    have hconj := besselKSlit_conj (1 / 2 - μ) hX
    have hcp := Complex.conj_cpow X ((1 / 2 - μ : ℝ) : ℂ) (Complex.slitPlane_arg_ne_pi hX)
    simp only [Complex.star_def, Complex.conj_ofReal] at hconj hcp ⊢
    dsimp [W]; rw [hconj, hcp, map_div₀]
  rw [hstar_W]
  set Z : ℂ := Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) * W
  have hsub_eq_star :
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) * star W = -star Z := by
    dsimp [Z]; simp [← Complex.exp_conj]
  rw [hsub_eq_star, sub_neg_eq_add, Complex.star_def, Complex.add_conj]
  set θ : ℝ := W.arg - Real.pi * μ
  have hZ_eq : Z = (‖W‖ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
    dsimp [Z, θ]
    calc Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) * W
        = Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
            ((‖W‖ : ℂ) * Complex.exp ((W.arg : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖W‖ : ℂ) * (Complex.I *
            (Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              Complex.exp ((W.arg : ℂ) * Complex.I))) := by ring
      _ = (‖W‖ : ℂ) * (Complex.I *
            Complex.exp (((W.arg - Real.pi * μ : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 3; push_cast; ring
  have hZ_re : Z.re = Real.sin (Real.pi * μ - W.arg) * ‖W‖ := by
    have hIexp : (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)).re =
        Real.sin (Real.pi * μ - W.arg) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, one_mul, zero_add,
        sub_zero]
      dsimp only [θ]
      rw [Real.sin_sub, Real.sin_sub]; ring
    rw [hZ_eq, Complex.re_ofReal_mul, hIexp, mul_comm]
  rw [hZ_re]
  set r : ℝ := Real.sin (Real.pi * μ -
    (X ^ ((μ - 1 / 2 : ℝ) : ℂ) * besselKSlit (1 / 2 - μ) X).arg)
  have hr : Real.sin (Real.pi * μ - W.arg) = r := by rw [hW_eq]
  rw [hr]
  have hreal : 2 * (r * ‖W‖) =
      2 * Real.sin (Real.pi * μ) * (r / Real.sin (Real.pi * μ) * ‖W‖) := by
    field_simp [hsin]
  have hc := congrArg Complex.ofReal hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hc

private lemma besselSumHol_ofReal_eq_polar_aux {μ a : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {Xp Xm : ℕ → ℂ} {holTerm polTerm : ℕ → ℂ}
    (hXp : ∀ k : ℕ, Xp k ∈ Complex.slitPlane)
    (hconj : ∀ k : ℕ, Xm k = star (Xp k))
    (hhol : ∀ k : ℕ, holTerm k =
      Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (Xp k) / (Xp k) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (Xm k) / (Xm k) ^ ((1 / 2 - μ : ℝ) : ℂ)))
    (hpol : ∀ k : ℕ, polTerm k =
      ((Real.sin (Real.pi * μ -
          ((Xp k) ^ ((μ - 1 / 2 : ℝ) : ℂ) * besselKSlit (1 / 2 - μ) (Xp k)).arg) /
        Real.sin (Real.pi * μ) *
        ‖besselKSlit (1 / 2 - μ) (Xp k) / (Xp k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ : ℝ) : ℂ)) :
    (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        (a : ℂ) ^ ((1 - 2 * μ : ℝ) : ℂ) * ∑' k : ℕ, holTerm k =
      (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
        ((a : ℂ) ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) *
        ∑' k : ℕ, polTerm k := by
  have hsin_ne : Real.sin (Real.pi * μ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hμ0) (by nlinarith [Real.pi_pos])).ne'
  have hterm : holTerm = fun k : ℕ ↦ (2 * (Real.sin (Real.pi * μ) : ℂ)) * polTerm k := by
    ext k
    rw [hhol k, hconj k, two_branch_conj_polar_div_sin hsin_ne (hXp k), hpol k]
  rw [hterm, tsum_mul_left, ← mul_assoc, olvers_prefactor_real_eq hμ0 hμ1]

/-- For real $a > 0$, $\lambda \in \mathbb{R}$, and $0 < \mu < 1$, the holomorphic two-branch
Bessel sum `besselSumMinusHol` agrees with the polar sum `besselSumMinusPolar` (``). -/
theorem besselSumMinusHol_ofReal_eq_polar {μ a : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (lam : ℝ) :
    besselSumMinusHol μ (a : ℂ) lam = besselSumMinusPolar μ (a : ℂ) lam := by
  have ha_sec : (a : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector ha (by positivity)
  rw [besselSumMinusHol_def, besselSumMinusPolar_def]
  exact besselSumHol_ofReal_eq_polar_aux hμ0 hμ1
    (fun k ↦ besselArgMinusPlus_mem_slitPlane ha_sec lam k)
    (fun k ↦ by
      rw [besselArgMinusPlus_def, besselArgMinusMinus_def, Complex.star_def]
      simp only [map_add, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring)
    (besselSumMinusHolTerm_def μ (a : ℂ) lam)
    (fun k ↦ by rw [besselSumMinusPolarTerm_def, besselPhaseMinus_def])

/-- For real $a > 0$, $\lambda \in \mathbb{R}$, and $0 < \mu < 1$, the holomorphic two-branch
Bessel sum `besselSumPlusHol` agrees with the polar sum `besselSumPlusPolar` (``). -/
theorem besselSumPlusHol_ofReal_eq_polar {μ a : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (lam : ℝ) :
    besselSumPlusHol μ (a : ℂ) lam = besselSumPlusPolar μ (a : ℂ) lam := by
  have ha_sec : (a : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector ha (by positivity)
  rw [besselSumPlusHol_def, besselSumPlusPolar_def]
  exact besselSumHol_ofReal_eq_polar_aux hμ0 hμ1
    (fun k ↦ besselArgPlusPlus_mem_slitPlane ha_sec lam k)
    (fun k ↦ by
      rw [besselArgPlusPlus_def, besselArgPlusMinus_def, Complex.star_def]
      simp only [map_add, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring)
    (besselSumPlusHolTerm_def μ (a : ℂ) lam)
    (fun k ↦ by rw [besselSumPlusPolarTerm_def, besselPhasePlus_def])

/-! ### 3. Counterexamples: Non-Real $a \in \Sigma_{\pi / 2}$ and Section 4 Exponent Misprint -/

/-- At $\mu = 1 / 2$, $a = 1 + i$, and $\lambda = 1$, the polar expression `besselSumMinusPolar`
`` has vanishing imaginary part. -/
theorem besselSumMinusPolar_one_half_one_add_I_im :
    (besselSumMinusPolar (1 / 2) (1 + Complex.I) 1).im = 0 := by
  rw [besselSumMinusPolar_def]
  have hpref : (2 : ℂ) ^ ((3 / 2 - (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
      ((1 + Complex.I) ^ ((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ) * (Real.Gamma (1 / 2) : ℂ)) = 2 := by
    rw [show ((3 / 2 - (1 / 2 : ℝ) : ℝ) : ℂ) = 1 by norm_num,
      show ((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ) = 0 by norm_num,
      Complex.cpow_one, Complex.cpow_zero, one_mul, Real.Gamma_one_half_eq]
    have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt]
  rw [hpref]
  set r : ℕ → ℝ := fun k ↦
    Real.sin (Real.pi * (1 / 2) - besselPhaseMinus (1 / 2) (1 + Complex.I) 1 k) /
      Real.sin (Real.pi * (1 / 2)) *
    ‖besselKSlit (1 / 2 - (1 / 2 : ℝ)) (besselArgMinusPlus (1 + Complex.I) 1 k) /
      (besselArgMinusPlus (1 + Complex.I) 1 k) ^ ((1 / 2 - (1 / 2 : ℝ) : ℝ) : ℂ)‖
  have hfun : besselSumMinusPolarTerm (1 / 2) (1 + Complex.I) 1 = fun k : ℕ ↦ (r k : ℂ) :=
    funext fun k ↦ besselSumMinusPolarTerm_def (1 / 2) (1 + Complex.I) 1 k
  rw [hfun]
  dsimp only
  rw [← Complex.ofReal_tsum, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma besselK_zero_im_eq {z : ℂ} (hz : 0 < z.re) :
    (Complex.besselK 0 z).im = -∫ t in Ioi (0 : ℝ), Real.exp (-z.re * Real.cosh t) *
      Real.sin (z.im * Real.cosh t) := by
  rw [Complex.besselK_def 0 z]
  have him := Complex.imCLM.integral_comp_comm (Complex.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hz)
  change Complex.imCLM (∫ t in Ioi (0 : ℝ),
    Complex.exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (0 * t) : ℂ)) = _
  rw [← him, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [zero_mul, Real.cosh_zero, Complex.ofReal_one, mul_one, Complex.imCLM_apply,
    Complex.exp_im]
  have hre : (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t := by simp
  have him' : (-z * (Real.cosh t : ℂ)).im = -(z.im * Real.cosh t) := by simp
  rw [hre, him', Real.sin_neg]; ring

private lemma besselK_zero_re_eq {z : ℂ} (hz : 0 < z.re) :
    (Complex.besselK 0 z).re = ∫ t in Ioi (0 : ℝ), Real.exp (-z.re * Real.cosh t) *
      Real.cos (z.im * Real.cosh t) := by
  rw [Complex.besselK_def 0 z]
  have hre := Complex.reCLM.integral_comp_comm (Complex.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hz)
  change Complex.reCLM (∫ t in Ioi (0 : ℝ),
    Complex.exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (0 * t) : ℂ)) = _
  rw [← hre]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [zero_mul, Real.cosh_zero, Complex.ofReal_one, mul_one, Complex.reCLM_apply,
    Complex.exp_re]
  have hre' : (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t := by simp
  have him' : (-z * (Real.cosh t : ℂ)).im = -(z.im * Real.cosh t) := by simp
  rw [hre', him', Real.cos_neg]

private lemma besselK_zero_imag_lead_pos :
    (1 / 1000 : ℝ) < (Complex.besselK 0 (besselArgMinusPlus (1 + Complex.I) 1 0)).im +
      (Complex.besselK 0 (besselArgMinusMinus (1 + Complex.I) 1 0)).im := by
  set X₀ : ℂ := besselArgMinusPlus (1 + Complex.I) 1 0
  set Y₀ : ℂ := besselArgMinusMinus (1 + Complex.I) 1 0
  have hX₀_re : X₀.re = Real.pi - 1 := by simp [X₀, besselArgMinusPlus_def, sub_eq_add_neg]
  have hX₀_im : X₀.im = Real.pi + 1 := by simp [X₀, besselArgMinusPlus_def]
  have hY₀_re : Y₀.re = Real.pi + 1 := by simp [Y₀, besselArgMinusMinus_def]
  have hX₀_pos : 0 < X₀.re := by linarith [Real.pi_gt_d2]
  have hY₀_pos : 0 < Y₀.re := by linarith [Real.pi_gt_d2]
  have hY₀_bd : |(Complex.besselK 0 Y₀).im| ≤ 1 / 80 := by
    have he4 : (54 : ℝ) ≤ Real.exp 4 := by
      calc (54 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := by gcongr; exact Real.exp_one_gt_d9.le
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    calc |(Complex.besselK 0 Y₀).im|
        ≤ ‖Complex.besselK 0 Y₀‖ := Complex.abs_im_le_norm _
      _ ≤ Real.besselK 0 Y₀.re := Complex.norm_besselK_le 0 Y₀
      _ ≤ Real.sqrt (2 / Y₀.re) * Real.exp (-Y₀.re) :=
          Real.besselK_zero_le_sqrt_two_div_mul_exp_neg hY₀_pos
      _ ≤ (7 / 10 : ℝ) * (Real.exp (-4) * Real.exp (-0.14 : ℝ)) := by
          have h1 : Real.sqrt (2 / Y₀.re) ≤ 7 / 10 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10),
              show ((7 / 10 : ℝ) ^ 2) = 49 / 100 by norm_num]
            refine Real.sqrt_le_sqrt ?_
            rw [div_le_div_iff₀ hY₀_pos (by norm_num)]; linarith [Real.pi_gt_d4]
          have h2 : Real.exp (-Y₀.re) ≤ Real.exp (-4) * Real.exp (-0.14 : ℝ) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4])
          gcongr
      _ ≤ (7 / 10 : ℝ) * ((1 / 54 : ℝ) * (100 / 114 : ℝ)) := by
          have h4 : Real.exp (-4) ≤ 1 / 54 := by
            rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          have h014 : Real.exp (-0.14 : ℝ) ≤ 100 / 114 := by
            rw [Real.exp_neg]
            exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (0.14 : ℝ)])
          gcongr
      _ ≤ 1 / 80 := by norm_num
  rw [besselK_zero_im_eq hX₀_pos]
  let g : ℝ → ℝ := fun t ↦ Real.exp (-X₀.re * Real.cosh t) * (-Real.sin (X₀.im * Real.cosh t))
  have hdom0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-X₀.re * Real.cosh t)) (Ioi 0) := by
    simpa using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hX₀_pos
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine hdom0.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hneg_eq : -(∫ t in Ioi (0 : ℝ), Real.exp (-X₀.re * Real.cosh t) *
      Real.sin (X₀.im * Real.cosh t)) = ∫ t in Ioi (0 : ℝ), g t := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [g]; ring
  rw [hneg_eq,
    ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 19 / 20),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi (by norm_num))),
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 19 / 20),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg_int.mono_set Ioc_subset_Ioi_self)
      (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))]
  have hcosh_lo : ∀ t : ℝ, 1 ≤ Real.cosh t := fun t ↦ by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hcosh_ub : ∀ t ∈ Icc (0 : ℝ) (19 / 20), Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 16 := by
    intro t ht
    have hb := Real.exp_bound' ht.1 (by linarith [ht.2]) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_succ, pow_zero, pow_one] at hb
    norm_num at hb
    have hab := Real.exp_bound (x := -t) (n := 4)
      (by rw [abs_neg, abs_of_nonneg ht.1]; linarith [ht.2]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_succ, pow_zero, pow_one, abs_neg] at hab
    norm_num at hab
    rw [abs_of_nonneg ht.1] at hab
    have hb_neg := (abs_le.mp hab).2
    have hneg3 : (-t) ^ 3 = -t ^ 3 := by ring
    rw [hneg3] at hb_neg
    rw [Real.cosh_eq]; nlinarith [sq_nonneg (t ^ 2)]
  have hnonneg_b : 0 ≤ ∫ t in Ioc (1 / 2 : ℝ) (19 / 20), g t := by
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ mul_nonneg (Real.exp_pos _).le ?_
    have hc1 := hcosh_lo t
    have hc2 : Real.cosh t ≤ 15022 / 10000 := by
      have h1 := hcosh_ub t ⟨by linarith [ht.1], ht.2⟩
      have hsq : t ^ 2 ≤ (19 / 20 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
      have h4 : t ^ 4 ≤ (19 / 20 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
      linarith
    rw [← Real.sin_sub_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_gt_d4, Real.pi_lt_d4, hX₀_im])
      (by nlinarith [Real.pi_gt_d4, Real.pi_lt_d4, hX₀_im])
  have h_a : (5 / 136 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) (1 / 2), g t := by
    have hconst : ∫ _ in Ioc (0 : ℝ) (1 / 2), (5 / 68 : ℝ) = 5 / 136 := by simp; norm_num
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hg_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
    have hc1 := hcosh_lo t
    have hc2 : Real.cosh t ≤ 1129 / 1000 := by
      have h1 := hcosh_ub t ⟨ht.1.le, by linarith [ht.2]⟩
      have hsq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
      have h4 : t ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
      linarith
    have hexp_lo : (3 / 34 : ℝ) ≤ Real.exp (-X₀.re * Real.cosh t) := by
      have h1 : (Real.exp (242 / 100 : ℝ))⁻¹ ≤ Real.exp (-X₀.re * Real.cosh t) := by
        rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_lt_d4, hX₀_re])
      have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 42 / 100) (by norm_num) (n := 3)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_succ, pow_zero, pow_one] at hb
      norm_num at hb
      have he242 : Real.exp (242 / 100 : ℝ) ≤ 34 / 3 := by
        rw [show (242 / 100 : ℝ) = (2 : ℕ) • (1 : ℝ) + 42 / 100 by norm_num, Real.exp_add,
          Real.exp_nsmul]
        have he12 : (Real.exp 1) ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := by
          gcongr; exact Real.exp_one_lt_d9.le
        nlinarith [Real.exp_pos (42 / 100 : ℝ)]
      have hinv : (3 / 34 : ℝ) ≤ (Real.exp (242 / 100 : ℝ))⁻¹ := by
        rw [← one_div, show (3 / 34 : ℝ) = 1 / (34 / 3) by norm_num]
        exact one_div_le_one_div_of_le (Real.exp_pos _) he242
      linarith
    have hsin_lo : (5 / 6 : ℝ) ≤ -Real.sin (X₀.im * Real.cosh t) := by
      set u : ℝ := X₀.im * Real.cosh t - Real.pi
      have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith [Real.pi_gt_d4, hX₀_im]
      have hu2 : u ≤ Real.pi / 2 := by
        dsimp only [u]; nlinarith [Real.pi_gt_d4, Real.pi_lt_d4, hX₀_im]
      rw [show X₀.im * Real.cosh t = u + Real.pi by dsimp only [u]; ring,
        Real.sin_add_pi, neg_neg]
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu2 hu1
      linarith [Real.sin_gt_sub_cube zero_lt_one]
    calc (5 / 68 : ℝ) ≤ (3 / 34 : ℝ) * (5 / 6 : ℝ) := by norm_num
      _ ≤ Real.exp (-X₀.re * Real.cosh t) * (-Real.sin (X₀.im * Real.cosh t)) := by gcongr
  have h_tail : |∫ t in Ioi (19 / 20 : ℝ), g t| ≤ 23 / 1000 := by
    have hcosh_lin : ∀ t : ℝ, 19 / 20 ≤ t →
        1292 / 1000 + (1289 / 1000) * (t - 19 / 20) ≤ Real.cosh t := by
      intro t ht
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_succ, pow_zero, pow_one] at hsum
      norm_num at hsum
      have hexp_half : Real.exp t / 2 ≤ Real.cosh t := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
      set u : ℝ := t - 19 / 20
      have hu : 0 ≤ u := by dsimp only [u]; linarith
      have hpoly : 0 ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) / 2 -
          (1292 / 1000 + (1289 / 1000) * u) := by
        have hre : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) / 2 -
            (1292 / 1000 + (1289 / 1000) * u) =
            204199 / 768000000 + (107 / 2560000) * u + (122119 / 192000) * u ^ 2 +
              (1921 / 9600) * u ^ 3 + (13 / 320) * u ^ 4 + (1 / 240) * u ^ 5 := by
          dsimp only [u]; ring
        rw [hre]; positivity
      linarith
    have heq : (fun t : ℝ ↦
          Real.exp (-(21415 / 10000) * (1292 / 1000 + (1289 / 1000) * (t - 19 / 20)))) =
        fun t : ℝ ↦
          Real.exp (-(21415 / 10000) * (1292 / 1000 - (1289 / 1000) * (19 / 20))) *
            Real.exp (-(5520787 / 2000000) * t) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    have hdom_tail : IntegrableOn (fun t : ℝ ↦
          Real.exp (-(21415 / 10000) * (1292 / 1000 + (1289 / 1000) * (t - 19 / 20))))
        (Ioi (19 / 20)) := by
      rw [heq]
      exact (integrableOn_exp_mul_Ioi (by norm_num : -(5520787 / 2000000 : ℝ) < 0)
        (19 / 20)).const_mul _
    have hmono_tail : ∫ t in Ioi (19 / 20 : ℝ), ‖g t‖ ≤
        ∫ t in Ioi (19 / 20 : ℝ),
          Real.exp (-(21415 / 10000) * (1292 / 1000 + (1289 / 1000) * (t - 19 / 20))) := by
      refine setIntegral_mono_on (hg_int.mono_set (Ioi_subset_Ioi (by norm_num))).norm
        hdom_tail measurableSet_Ioi fun t (ht : 19 / 20 < t) ↦ ?_
      dsimp [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
      calc Real.exp (-X₀.re * Real.cosh t) * |Real.sin (X₀.im * Real.cosh t)|
          ≤ Real.exp (-X₀.re * Real.cosh t) :=
            mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
        _ ≤ Real.exp (-(21415 / 10000) * (1292 / 1000 + (1289 / 1000) * (t - 19 / 20))) := by
            refine Real.exp_le_exp.mpr ?_
            have hcl := hcosh_lin t ht.le
            have hx2 : 21415 / 10000 ≤ X₀.re := by linarith [Real.pi_gt_d4]
            nlinarith
    have hint_val : ∫ t in Ioi (19 / 20 : ℝ),
          Real.exp (-(21415 / 10000) * (1292 / 1000 + (1289 / 1000) * (t - 19 / 20))) =
        (2000000 / 5520787 : ℝ) * Real.exp (-(21415 / 10000) * (1292 / 1000)) := by
      rw [heq, integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : -(5520787 / 2000000 : ℝ) < 0) (19 / 20)]
      have hexp_comb :
          Real.exp (-(21415 / 10000) * (1292 / 1000 - (1289 / 1000) * (19 / 20))) *
            Real.exp (-(5520787 / 2000000) * (19 / 20)) =
          Real.exp (-(21415 / 10000) * (1292 / 1000)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(21415 / 10000) * (1292 / 1000 - (1289 / 1000) * (19 / 20))) *
              (-Real.exp (-(5520787 / 2000000) * (19 / 20)) / -(5520787 / 2000000))
          = (2000000 / 5520787 : ℝ) *
              (Real.exp (-(21415 / 10000) * (1292 / 1000 - (1289 / 1000) * (19 / 20))) *
                Real.exp (-(5520787 / 2000000) * (19 / 20))) := by ring
        _ = (2000000 / 5520787 : ℝ) * Real.exp (-(21415 / 10000) * (1292 / 1000)) := by
            rw [hexp_comb]
    have hnum_tail : (2000000 / 5520787 : ℝ) *
        Real.exp (-(21415 / 10000) * (1292 / 1000)) ≤ 23 / 1000 := by
      have he2766 : Real.exp (-(21415 / 10000) * (1292 / 1000)) ≤ Real.exp (-2.766 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      have he2 : (738 / 100 : ℝ) ≤ Real.exp 2 := by
        calc (738 / 100 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := by gcongr; exact Real.exp_one_gt_d9.le
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have he0766 : (215 / 100 : ℝ) ≤ Real.exp (383 / 500 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 383 / 500) 6
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
          Nat.factorial_succ, pow_zero, pow_one] at hsum
        norm_num at hsum; linarith
      have hinv2766 : Real.exp (-2.766 : ℝ) ≤ 100 / 1586 := by
        rw [Real.exp_neg, show (2.766 : ℝ) = 2 + 383 / 500 by norm_num, Real.exp_add]
        exact inv_le_of_inv_le₀ (by norm_num) (by nlinarith)
      linarith
    calc |∫ t in Ioi (19 / 20 : ℝ), g t|
        = ‖∫ t in Ioi (19 / 20 : ℝ), g t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioi (19 / 20 : ℝ), ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ (2000000 / 5520787 : ℝ) * Real.exp (-(21415 / 10000) * (1292 / 1000)) :=
          hmono_tail.trans_eq hint_val
      _ ≤ 23 / 1000 := hnum_tail
  linarith [abs_le.mp h_tail, abs_le.mp hY₀_bd]

private lemma norm_besselK_zero_tail_le {z : ℂ} {r : ℝ} (hr : 8 ≤ r) (hz : r ≤ z.re) :
    ‖Complex.besselK 0 z‖ ≤ (1 / 2 : ℝ) * Real.exp (-r) := by
  have hz_pos : 0 < z.re := by linarith
  calc ‖Complex.besselK 0 z‖
      ≤ Real.besselK 0 z.re := Complex.norm_besselK_le 0 z
    _ ≤ Real.sqrt (2 / z.re) * Real.exp (-z.re) :=
        Real.besselK_zero_le_sqrt_two_div_mul_exp_neg hz_pos
    _ ≤ (1 / 2 : ℝ) * Real.exp (-r) := by
        have hs : Real.sqrt (2 / z.re) ≤ 1 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
            show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
          refine Real.sqrt_le_sqrt ?_
          rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith
        have he : Real.exp (-z.re) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
        gcongr

/-- For $a = 1 + i$, $\lambda = 1$, and $\mu = 1 / 2$, `besselSumMinusHol` has strictly positive
imaginary part. -/
theorem besselSumMinusHol_one_half_one_add_I_im_pos :
    0 < (besselSumMinusHol (1 / 2) (1 + Complex.I) 1).im := by
  have ha_sec : (1 + Complex.I) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp)
  have hpref : (Real.Gamma (1 - (1 / 2 : ℝ)) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ)) *
      (1 + Complex.I) ^ ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num,
      show (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ) = 0 by norm_num,
      show ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 0 by norm_num,
      Real.Gamma_one_half_eq, Complex.cpow_zero, Complex.cpow_zero, mul_one, mul_one]
    exact div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  set f : ℕ → ℂ := fun k ↦
    Complex.besselK 0 (besselArgMinusPlus (1 + Complex.I) 1 k) +
      Complex.besselK 0 (besselArgMinusMinus (1 + Complex.I) 1 k)
  have hf_eq : f = besselSumMinusHolTerm (1 / 2) (1 + Complex.I) 1 := by
    ext k
    have hre1 : 0 < (besselArgMinusPlus (1 + Complex.I) 1 k).re := by
      have hre_eq : (besselArgMinusPlus (1 + Complex.I) 1 k).re =
          ((2 * k + 1 : ℕ) : ℝ) * Real.pi - 1 := by
        simp [besselArgMinusPlus_def, sub_eq_add_neg]
      have hk1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
      rw [hre_eq]; nlinarith [Real.pi_gt_three]
    have hre2 : 0 < (besselArgMinusMinus (1 + Complex.I) 1 k).re := by
      have hre_eq : (besselArgMinusMinus (1 + Complex.I) 1 k).re =
          ((2 * k + 1 : ℕ) : ℝ) * Real.pi + 1 := by simp [besselArgMinusMinus_def]
      rw [hre_eq]; positivity
    have he1 : Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
      simp
    have he2 : Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
      simp
    dsimp [f]
    rw [besselSumMinusHolTerm_def, show (1 / 2 - (1 / 2 : ℝ) : ℝ) = 0 by norm_num]
    simp only [Complex.ofReal_zero, Complex.cpow_zero, div_one]
    rw [besselKSlit_eq_besselK 0 hre1, besselKSlit_eq_besselK 0 hre2, he1, he2, one_mul]; ring
  have hsum_f : Summable f :=
    hf_eq ▸ Summable.of_norm (summable_besselSumMinusHol_term (1 / 2) ha_sec 1)
  have hsum_im : Summable (fun k : ℕ ↦ (f k).im) := Complex.imCLM.summable hsum_f
  rw [besselSumMinusHol_def, hpref, one_mul, ← tsum_congr (fun k ↦ congrFun hf_eq k),
    Complex.im_tsum hsum_f, ← hsum_im.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  have hlead : (1 / 1000 : ℝ) < (f 0).im := besselK_zero_imag_lead_pos
  have htail_bd : ∀ k : ℕ, |(f (k + 1)).im| ≤ Real.exp (-8) * (Real.exp (-2)) ^ k := by
    intro k
    have hre1 : 2 * (k : ℝ) + 8 ≤ (besselArgMinusPlus (1 + Complex.I) 1 (k + 1)).re := by
      have hre_eq : (besselArgMinusPlus (1 + Complex.I) 1 (k + 1)).re =
          ((2 * (k + 1) + 1 : ℕ) : ℝ) * Real.pi - 1 := by
        simp [besselArgMinusPlus_def, sub_eq_add_neg]
      rw [hre_eq]; push_cast; nlinarith [Real.pi_gt_d2, Nat.cast_nonneg (α := ℝ) k]
    have hre2 : 2 * (k : ℝ) + 8 ≤ (besselArgMinusMinus (1 + Complex.I) 1 (k + 1)).re := by
      have hre_eq : (besselArgMinusMinus (1 + Complex.I) 1 (k + 1)).re =
          ((2 * (k + 1) + 1 : ℕ) : ℝ) * Real.pi + 1 := by simp [besselArgMinusMinus_def]
      rw [hre_eq]; push_cast; nlinarith [Real.pi_gt_d2, Nat.cast_nonneg (α := ℝ) k]
    have hk8 : (8 : ℝ) ≤ 2 * (k : ℝ) + 8 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc |(f (k + 1)).im|
        ≤ ‖f (k + 1)‖ := Complex.abs_im_le_norm _
      _ ≤ ‖Complex.besselK 0 (besselArgMinusPlus (1 + Complex.I) 1 (k + 1))‖ +
            ‖Complex.besselK 0 (besselArgMinusMinus (1 + Complex.I) 1 (k + 1))‖ :=
          norm_add_le _ _
      _ ≤ Real.exp (-(2 * (k : ℝ) + 8)) := by
          linarith [norm_besselK_zero_tail_le hk8 hre1, norm_besselK_zero_tail_le hk8 hre2]
      _ = Real.exp (-8) * (Real.exp (-2)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hgeom : Summable (fun k : ℕ ↦ Real.exp (-8) * (Real.exp (-2)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hsum_abs : Summable (fun k : ℕ ↦ |(f (k + 1)).im|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) htail_bd hgeom
  have htail_sum : |∑' k : ℕ, (f (k + 1)).im| ≤ 1 / 1000 := by
    have hsum_norm : Summable (fun k : ℕ ↦ ‖(f (k + 1)).im‖) := by
      simpa [Real.norm_eq_abs] using hsum_abs
    calc |∑' k : ℕ, (f (k + 1)).im|
        = ‖∑' k : ℕ, (f (k + 1)).im‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(f (k + 1)).im‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' k : ℕ, |(f (k + 1)).im| := by simp [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, Real.exp (-8) * (Real.exp (-2)) ^ k := hsum_abs.tsum_le_tsum htail_bd hgeom
      _ = Real.exp (-8) * (1 - Real.exp (-2))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
            (Real.exp_lt_one_iff.mpr (by norm_num))]
      _ ≤ 1 / 1000 := by
          have he2 : (729 / 100 : ℝ) ≤ Real.exp 2 := by
            calc (729 / 100 : ℝ) = (27 / 10 : ℝ) ^ 2 := by norm_num
              _ ≤ (Real.exp 1) ^ 2 := by gcongr; linarith [Real.exp_one_gt_d9]
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          have he_neg2 : Real.exp (-2) ≤ 100 / 729 := by
            rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          have he8 : (2500 : ℝ) ≤ Real.exp 8 := by
            calc (2500 : ℝ) ≤ (729 / 100 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.exp 2) ^ 4 := by gcongr
              _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
          have he_neg8 : Real.exp (-8) ≤ 1 / 2500 := by
            rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          have hinv : (1 - Real.exp (-2))⁻¹ ≤ 729 / 629 :=
            inv_le_of_inv_le₀ (by norm_num) (by linarith)
          nlinarith [Real.exp_pos (-8)]
  linarith [abs_le.mp htail_sum]

/-- Concrete counterexample to the polar formula `` for non-real
$a \in \Sigma_{\pi / 2}$: at $a = 1 + i$, $\lambda = 1$, $\mu = 1 / 2$, `besselSumMinusPolar`
is purely real whereas `besselSumMinusHol` has strictly positive imaginary part. -/
theorem besselSumMinusPolar_one_half_one_add_I_ne_hol :
    besselSumMinusPolar (1 / 2) (1 + Complex.I) 1 ≠
      besselSumMinusHol (1 / 2) (1 + Complex.I) 1 := by
  intro heq
  have him := congrArg Complex.im heq
  rw [besselSumMinusPolar_one_half_one_add_I_im] at him
  linarith [besselSumMinusHol_one_half_one_add_I_im_pos]

/-- Existence of parameters $0 < \mu < 1$, $\lambda > 0$, and $a \in \Sigma_{\pi / 2}$ where the
polar Bessel sum `` differs from the holomorphic two-branch continuation. -/
theorem exists_besselSumMinusPolar_ne_hol :
    ∃ (μ : ℝ) (a : ℂ) (lam : ℝ),
      0 < μ ∧ μ < 1 ∧ 0 < lam ∧ a ∈ Complex.openSector (Real.pi / 2) ∧
        besselSumMinusPolar μ a lam ≠ besselSumMinusHol μ a lam :=
  ⟨1 / 2, 1 + Complex.I, 1, by norm_num, by norm_num, zero_lt_one,
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp),
    besselSumMinusPolar_one_half_one_add_I_ne_hol⟩

private lemma besselK_zero_three_lead_lt :
    (Complex.besselK 0 (besselArgMinusPlus 3 1 0)).re ≤ -(1 / 20 : ℝ) * Real.exp (-10) := by
  set X₀ : ℂ := besselArgMinusPlus 3 1 0
  have hX₀_re : X₀.re = 3 * Real.pi := by simp [X₀, besselArgMinusPlus_def]; ring
  have hX₀_im : X₀.im = 3 := by simp [X₀, besselArgMinusPlus_def]
  have hX₀_pos : 0 < X₀.re := by linarith [Real.pi_pos]
  rw [besselK_zero_re_eq hX₀_pos]
  let g : ℝ → ℝ := fun t ↦ Real.exp (-X₀.re * Real.cosh t) * Real.cos (X₀.im * Real.cosh t)
  have hdom0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-X₀.re * Real.cosh t)) (Ioi 0) := by
    simpa using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hX₀_pos
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine hdom0.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  change ∫ t in Ioi (0 : ℝ), g t ≤ -(1 / 20 : ℝ) * Real.exp (-10)
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 3 / 4),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi (by norm_num))),
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg_int.mono_set Ioc_subset_Ioi_self)
      (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))]
  have hcosh_lo : ∀ t : ℝ, 1 ≤ Real.cosh t := fun t ↦ by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hcosh_ub : ∀ t ∈ Icc (0 : ℝ) (3 / 4), Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 16 := by
    intro t ht
    have hb := Real.exp_bound' ht.1 (by linarith [ht.2]) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_succ, pow_zero, pow_one] at hb
    norm_num at hb
    have hab := Real.exp_bound (x := -t) (n := 4)
      (by rw [abs_neg, abs_of_nonneg ht.1]; linarith [ht.2]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_succ, pow_zero, pow_one, abs_neg] at hab
    norm_num at hab
    rw [abs_of_nonneg ht.1] at hab
    have hb_neg := (abs_le.mp hab).2
    have hneg3 : (-t) ^ 3 = -t ^ 3 := by ring
    rw [hneg3] at hb_neg
    rw [Real.cosh_eq]; nlinarith [sq_nonneg (t ^ 2)]
  have hcos_le : ∀ t ∈ Icc (0 : ℝ) (3 / 4), Real.cos (X₀.im * Real.cosh t) ≤ -(1 / 2 : ℝ) := by
    intro t ht
    have hc1 := hcosh_lo t
    have hc2 : Real.cosh t ≤ 131 / 100 := by
      have h1 := hcosh_ub t ht
      have hsq : t ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
      have h4 : t ^ 4 ≤ (3 / 4 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
      linarith
    set u : ℝ := X₀.im * Real.cosh t - Real.pi
    have hu_abs : |u| ≤ Real.pi / 3 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · dsimp only [u]; nlinarith [Real.pi_gt_d4, Real.pi_lt_d4, hX₀_im]
      · dsimp only [u]; nlinarith [Real.pi_gt_d4, Real.pi_lt_d4, hX₀_im]
    rw [show X₀.im * Real.cosh t = u + Real.pi by dsimp only [u]; ring, Real.cos_add_pi]
    have hcos_u : 1 / 2 ≤ Real.cos u := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs u]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
        (by linarith [Real.pi_pos]) hu_abs
    linarith
  have h_a : ∫ t in Ioc (0 : ℝ) (1 / 4), g t ≤ -(1 / 8 : ℝ) * Real.exp (-10) := by
    have hconst : ∫ _ in Ioc (0 : ℝ) (1 / 4), (-(1 / 2 : ℝ) * Real.exp (-10)) =
        -(1 / 8 : ℝ) * Real.exp (-10) := by simp; ring
    rw [← hconst]
    refine setIntegral_mono_on (hg_int.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (by simp)) measurableSet_Ioc fun t ht ↦ ?_
    have hc1 := hcosh_lo t
    have hc2 : Real.cosh t ≤ 104 / 100 := by
      have h1 := hcosh_ub t ⟨ht.1.le, by linarith [ht.2]⟩
      have hsq : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
      have h4 : t ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
      linarith
    have hexp_lo : Real.exp (-10) ≤ Real.exp (-X₀.re * Real.cosh t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_lt_d4, hX₀_re])
    have hcos_t := hcos_le t ⟨ht.1.le, by linarith [ht.2]⟩
    dsimp [g]
    nlinarith [Real.exp_pos (-10)]
  have h_b : ∫ t in Ioc (1 / 4 : ℝ) (3 / 4), g t ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun t ht ↦ ?_
    have hcos_t := hcos_le t ⟨by linarith [ht.1], ht.2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have h_tail : |∫ t in Ioi (3 / 4 : ℝ), g t| ≤ (1 / 14 : ℝ) * Real.exp (-10) := by
    have hcosh_lin : ∀ t : ℝ, 3 / 4 ≤ t →
        41 / 32 + (1 / 4) * (t - 3 / 4) ≤ Real.cosh t := by
      intro t ht
      rcases le_or_gt t 1 with ht1 | ht1
      · have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
          Nat.factorial_succ, pow_zero, pow_one] at hsum
        norm_num at hsum
        have hab := Real.exp_bound (x := -t) (n := 5)
          (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact ht1) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
          Nat.factorial_succ, pow_zero, pow_one, abs_neg] at hab
        norm_num at hab
        rw [abs_of_nonneg (by linarith : 0 ≤ t)] at hab
        have hb_neg := (abs_le.mp hab).1
        have hneg3 : (-t) ^ 3 = -t ^ 3 := by ring
        have hneg4 : (-t) ^ 4 = t ^ 4 := by ring
        rw [hneg3, hneg4] at hb_neg
        have ht5 : t ^ 5 ≤ t ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        have hcosh_lb : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
          rw [Real.cosh_eq]; linarith [pow_nonneg (by linarith : 0 ≤ t) 4]
        set u : ℝ := t - 3 / 4
        have hu : 0 ≤ u := by dsimp only [u]; linarith
        have hpoly : 0 ≤ (1 + t ^ 2 / 2) - (41 / 32 + (1 / 4) * u) := by
          have hre : (1 + t ^ 2 / 2) - (41 / 32 + (1 / 4) * u) =
              (1 / 2) * u + (1 / 2) * u ^ 2 := by
            dsimp only [u]; ring
          rw [hre]; positivity
        linarith
      · have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
          Nat.factorial_succ, pow_zero, pow_one] at hsum
        norm_num at hsum
        have hexp_half : Real.exp t / 2 ≤ Real.cosh t := by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
        set u : ℝ := t - 1
        have hu : 0 ≤ u := by dsimp only [u]; linarith
        have hpoly : 0 ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) / 2 -
            (41 / 32 + (1 / 4) * (t - 3 / 4)) := by
          have hre : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) / 2 -
              (41 / 32 + (1 / 4) * (t - 3 / 4)) =
              1 / 96 + (13 / 12) * u + (5 / 8) * u ^ 2 + (1 / 6) * u ^ 3 + (1 / 48) * u ^ 4 := by
            dsimp only [u]; ring
          rw [hre]; positivity
        linarith
    have heq : (fun t : ℝ ↦
          Real.exp (-(94245 / 10000) * (41 / 32 + (1 / 4) * (t - 3 / 4)))) =
        fun t : ℝ ↦
          Real.exp (-(94245 / 10000) * (41 / 32 - (1 / 4) * (3 / 4))) *
            Real.exp (-(18849 / 8000) * t) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    have hdom_tail : IntegrableOn (fun t : ℝ ↦
          Real.exp (-(94245 / 10000) * (41 / 32 + (1 / 4) * (t - 3 / 4))))
        (Ioi (3 / 4)) := by
      rw [heq]
      exact (integrableOn_exp_mul_Ioi (by norm_num : -(18849 / 8000 : ℝ) < 0)
        (3 / 4)).const_mul _
    have hmono_tail : ∫ t in Ioi (3 / 4 : ℝ), ‖g t‖ ≤
        ∫ t in Ioi (3 / 4 : ℝ),
          Real.exp (-(94245 / 10000) * (41 / 32 + (1 / 4) * (t - 3 / 4))) := by
      refine setIntegral_mono_on (hg_int.mono_set (Ioi_subset_Ioi (by norm_num))).norm
        hdom_tail measurableSet_Ioi fun t (ht : 3 / 4 < t) ↦ ?_
      dsimp [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-X₀.re * Real.cosh t) * |Real.cos (X₀.im * Real.cosh t)|
          ≤ Real.exp (-X₀.re * Real.cosh t) :=
            mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
        _ ≤ Real.exp (-(94245 / 10000) * (41 / 32 + (1 / 4) * (t - 3 / 4))) := by
            refine Real.exp_le_exp.mpr ?_
            have hcl := hcosh_lin t ht.le
            have hx2 : 94245 / 10000 ≤ X₀.re := by linarith [Real.pi_gt_d4]
            nlinarith
    have hint_val : ∫ t in Ioi (3 / 4 : ℝ),
          Real.exp (-(94245 / 10000) * (41 / 32 + (1 / 4) * (t - 3 / 4))) =
        (8000 / 18849 : ℝ) * Real.exp (-(94245 / 10000) * (41 / 32)) := by
      rw [heq, integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : -(18849 / 8000 : ℝ) < 0) (3 / 4)]
      have hexp_comb :
          Real.exp (-(94245 / 10000) * (41 / 32 - (1 / 4) * (3 / 4))) *
            Real.exp (-(18849 / 8000) * (3 / 4)) =
          Real.exp (-(94245 / 10000) * (41 / 32)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(94245 / 10000) * (41 / 32 - (1 / 4) * (3 / 4))) *
              (-Real.exp (-(18849 / 8000) * (3 / 4)) / -(18849 / 8000))
          = (8000 / 18849 : ℝ) *
              (Real.exp (-(94245 / 10000) * (41 / 32 - (1 / 4) * (3 / 4))) *
                Real.exp (-(18849 / 8000) * (3 / 4))) := by ring
        _ = (8000 / 18849 : ℝ) * Real.exp (-(94245 / 10000) * (41 / 32)) := by
            rw [hexp_comb]
    have hnum_tail : (8000 / 18849 : ℝ) *
        Real.exp (-(94245 / 10000) * (41 / 32)) ≤ (1 / 14 : ℝ) * Real.exp (-10) := by
      have he12 : Real.exp (-(94245 / 10000) * (41 / 32)) ≤ Real.exp (-12) :=
        Real.exp_le_exp.mpr (by norm_num)
      have he2 : (7 : ℝ) ≤ Real.exp 2 := by
        calc (7 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := by gcongr; exact Real.exp_one_gt_d9.le
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have he_neg12 : Real.exp (-12) ≤ (1 / 7 : ℝ) * Real.exp (-10) := by
        rw [show (-12 : ℝ) = -2 + -10 by norm_num, Real.exp_add, Real.exp_neg]
        have hinv : (Real.exp 2)⁻¹ ≤ 1 / 7 :=
          inv_le_of_inv_le₀ (by norm_num) (by linarith)
        exact mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _)
      have hcoef : (8000 / 18849 : ℝ) ≤ 1 / 2 := by norm_num
      calc (8000 / 18849 : ℝ) * Real.exp (-(94245 / 10000) * (41 / 32))
          ≤ (1 / 2 : ℝ) * Real.exp (-12) := by gcongr
        _ ≤ (1 / 2 : ℝ) * ((1 / 7 : ℝ) * Real.exp (-10)) := by gcongr
        _ = (1 / 14 : ℝ) * Real.exp (-10) := by ring
    calc |∫ t in Ioi (3 / 4 : ℝ), g t|
        = ‖∫ t in Ioi (3 / 4 : ℝ), g t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioi (3 / 4 : ℝ), ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ (8000 / 18849 : ℝ) * Real.exp (-(94245 / 10000) * (41 / 32)) :=
          hmono_tail.trans_eq hint_val
      _ ≤ (1 / 14 : ℝ) * Real.exp (-10) := hnum_tail
  have hexp10 : 0 < Real.exp (-10) := Real.exp_pos _
  linarith [abs_le.mp h_tail]

/-- At $a = 3$, $\lambda = 1$, and $\mu = 1 / 2$, the polar modified Bessel sum
`besselSumMinusPolar (1 / 2) 3 1` in Section 4 (line 368) is purely real, strictly negative, and
has norm strictly less than $1 / 2$ (refuting the $10^{+5}$ exponent misprint in
`-6.357838246954 × 10^{-5}`). -/
theorem besselSumMinusPolar_one_half_three_one_bounds :
    (besselSumMinusPolar (1 / 2) 3 1).im = 0 ∧
    (besselSumMinusPolar (1 / 2) 3 1).re < 0 ∧
    ‖besselSumMinusPolar (1 / 2) 3 1‖ < 1 / 2 := by
  have hthree : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  have hpol_eq : besselSumMinusPolar (1 / 2) 3 1 = besselSumMinusHol (1 / 2) 3 1 := by
    rw [hthree]
    exact (besselSumMinusHol_ofReal_eq_polar (by norm_num) (by norm_num) (by norm_num) 1).symm
  have ha_sec : (3 : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp)
  have hpref : (Real.Gamma (1 - (1 / 2 : ℝ)) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ)) *
      (3 : ℂ) ^ ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num,
      show (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ) = 0 by norm_num,
      show ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 0 by norm_num,
      Real.Gamma_one_half_eq, Complex.cpow_zero, Complex.cpow_zero, mul_one, mul_one]
    exact div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  set r : ℕ → ℝ := fun k ↦ 2 * (Complex.besselK 0 (besselArgMinusPlus 3 1 k)).re
  have hterm_eq : besselSumMinusHolTerm (1 / 2) 3 1 = fun k : ℕ ↦ (r k : ℂ) := by
    ext k
    have hre1 : 0 < (besselArgMinusPlus 3 1 k).re := by
      have hre_eq : (besselArgMinusPlus 3 1 k).re = ((2 * k + 1 : ℕ) : ℝ) * Real.pi * 3 := by
        simp [besselArgMinusPlus_def]
      rw [hre_eq]; positivity
    have hre2 : 0 < (besselArgMinusMinus 3 1 k).re := by
      have hre_eq : (besselArgMinusMinus 3 1 k).re = ((2 * k + 1 : ℕ) : ℝ) * Real.pi * 3 := by
        simp [besselArgMinusMinus_def]
      rw [hre_eq]; positivity
    have hconj_arg : besselArgMinusMinus 3 1 k = star (besselArgMinusPlus 3 1 k) := by
      rw [besselArgMinusPlus_def, besselArgMinusMinus_def, Complex.star_def, hthree]
      simp only [map_add, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
    have hconj_K : Complex.besselK 0 (besselArgMinusMinus 3 1 k) =
        star (Complex.besselK 0 (besselArgMinusPlus 3 1 k)) := by
      rw [← besselKSlit_eq_besselK 0 hre2, hconj_arg,
        besselKSlit_conj 0 (besselArgMinusPlus_mem_slitPlane ha_sec 1 k),
        besselKSlit_eq_besselK 0 hre1]
    have he1 : Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
      simp
    have he2 : Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
      simp
    rw [besselSumMinusHolTerm_def, show (1 / 2 - (1 / 2 : ℝ) : ℝ) = 0 by norm_num]
    simp only [Complex.ofReal_zero, Complex.cpow_zero, div_one]
    rw [besselKSlit_eq_besselK 0 hre1, besselKSlit_eq_besselK 0 hre2, he1, he2, one_mul, hconj_K,
      neg_one_mul, sub_neg_eq_add, Complex.star_def, Complex.add_conj]
  have hval : besselSumMinusPolar (1 / 2) 3 1 = ((∑' k : ℕ, r k : ℝ) : ℂ) := by
    rw [hpol_eq, besselSumMinusHol_def, hpref, one_mul, hterm_eq, ← Complex.ofReal_tsum]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hre_all : ∀ k : ℕ, 6 * (k : ℝ) + 9 ≤ (besselArgMinusPlus 3 1 k).re := fun k ↦ by
    have hre_eq : (besselArgMinusPlus 3 1 k).re = ((2 * k + 1 : ℕ) : ℝ) * Real.pi * 3 := by
      simp [besselArgMinusPlus_def]
    rw [hre_eq]; push_cast; nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]
  have hall_bd : ∀ k : ℕ, |r k| ≤ Real.exp (-9) * (Real.exp (-6)) ^ k := fun k ↦ by
    have hk9 : (8 : ℝ) ≤ 6 * (k : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc |r k| = 2 * |(Complex.besselK 0 (besselArgMinusPlus 3 1 k)).re| := by
          dsimp only [r]; rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * ‖Complex.besselK 0 (besselArgMinusPlus 3 1 k)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) two_pos.le
      _ ≤ Real.exp (-(6 * (k : ℝ) + 9)) := by
          linarith [norm_besselK_zero_tail_le hk9 (hre_all k)]
      _ = Real.exp (-9) * (Real.exp (-6)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hgeom_all : Summable (fun k : ℕ ↦ Real.exp (-9) * (Real.exp (-6)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hsum_r_abs : Summable (fun k : ℕ ↦ |r k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hall_bd hgeom_all
  have hsum_r : Summable r := Summable.of_abs hsum_r_abs
  have htsum_abs_lt : |∑' k : ℕ, r k| < 1 / 2 := by
    have hsum_norm : Summable (fun k : ℕ ↦ ‖r k‖) := by
      simpa [Real.norm_eq_abs] using hsum_r_abs
    calc |∑' k : ℕ, r k|
        = ‖∑' k : ℕ, r k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖r k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' k : ℕ, |r k| := by simp [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, Real.exp (-9) * (Real.exp (-6)) ^ k :=
          hsum_r_abs.tsum_le_tsum hall_bd hgeom_all
      _ = Real.exp (-9) * (1 - Real.exp (-6))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
            (Real.exp_lt_one_iff.mpr (by norm_num))]
      _ < 1 / 2 := by
          have he9 : (512 : ℝ) ≤ Real.exp 9 := by
            calc (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
              _ ≤ (Real.exp 1) ^ 9 := by gcongr
              _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
          have he6 : (64 : ℝ) ≤ Real.exp 6 := by
            calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
              _ ≤ (Real.exp 1) ^ 6 := by gcongr
              _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
          have h_neg9 : Real.exp (-9) ≤ 1 / 512 := by
            rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          have h_neg6 : Real.exp (-6) ≤ 1 / 64 := by
            rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          have hinv : (1 - Real.exp (-6))⁻¹ ≤ 64 / 63 :=
            inv_le_of_inv_le₀ (by norm_num) (by linarith)
          nlinarith [Real.exp_pos (-9)]
  have htsum_neg : ∑' k : ℕ, r k < 0 := by
    rw [← hsum_r.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one]
    have hlead0 : r 0 ≤ -(1 / 10 : ℝ) * Real.exp (-10) := by
      dsimp only [r]; linarith [besselK_zero_three_lead_lt]
    have htail_bd : ∀ k : ℕ, |r (k + 1)| ≤ Real.exp (-28) * (Real.exp (-18)) ^ k := fun k ↦ by
      have hre_k : 18 * (k : ℝ) + 28 ≤ (besselArgMinusPlus 3 1 (k + 1)).re := by
        have hre_eq : (besselArgMinusPlus 3 1 (k + 1)).re =
            ((2 * (k + 1) + 1 : ℕ) : ℝ) * Real.pi * 3 := by
          simp [besselArgMinusPlus_def]
        rw [hre_eq]; push_cast; nlinarith [Real.pi_gt_d4, Nat.cast_nonneg (α := ℝ) k]
      have hk8 : (8 : ℝ) ≤ 18 * (k : ℝ) + 28 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc |r (k + 1)|
          = 2 * |(Complex.besselK 0 (besselArgMinusPlus 3 1 (k + 1))).re| := by
            dsimp only [r]; rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * ‖Complex.besselK 0 (besselArgMinusPlus 3 1 (k + 1))‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) two_pos.le
        _ ≤ Real.exp (-(18 * (k : ℝ) + 28)) := by
            linarith [norm_besselK_zero_tail_le hk8 hre_k]
        _ = Real.exp (-28) * (Real.exp (-18)) ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hgeom_tail : Summable (fun k : ℕ ↦ Real.exp (-28) * (Real.exp (-18)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
    have hsum_tail_abs : Summable (fun k : ℕ ↦ |r (k + 1)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) htail_bd hgeom_tail
    have htail_sum : |∑' k : ℕ, r (k + 1)| ≤ (1 / 1000 : ℝ) * Real.exp (-10) := by
      have hsum_norm : Summable (fun k : ℕ ↦ ‖r (k + 1)‖) := by
        simpa [Real.norm_eq_abs] using hsum_tail_abs
      calc |∑' k : ℕ, r (k + 1)|
          = ‖∑' k : ℕ, r (k + 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖r (k + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
        _ = ∑' k : ℕ, |r (k + 1)| := by simp [Real.norm_eq_abs]
        _ ≤ ∑' k : ℕ, Real.exp (-28) * (Real.exp (-18)) ^ k :=
            hsum_tail_abs.tsum_le_tsum htail_bd hgeom_tail
        _ = Real.exp (-28) * (1 - Real.exp (-18))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
              (Real.exp_lt_one_iff.mpr (by norm_num))]
        _ ≤ (1 / 1000 : ℝ) * Real.exp (-10) := by
            have he18 : (2000 : ℝ) ≤ Real.exp 18 := by
              calc (2000 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
                _ ≤ (Real.exp 1) ^ 18 := by gcongr
                _ = Real.exp 18 := by rw [← Real.exp_nat_mul]; norm_num
            have h_neg18 : Real.exp (-18) ≤ 1 / 2000 := by
              rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
            have hinv : (1 - Real.exp (-18))⁻¹ ≤ 2 :=
              inv_le_of_inv_le₀ (by norm_num) (by linarith)
            have hexp28 : Real.exp (-28) = Real.exp (-18) * Real.exp (-10) := by
              rw [← Real.exp_add]; congr 1; norm_num
            rw [hexp28]
            have h18_2 : Real.exp (-18) * (1 - Real.exp (-18))⁻¹ ≤ 1 / 1000 := by
              nlinarith [Real.exp_pos (-18)]
            nlinarith [Real.exp_pos (-10)]
    have hexp10 : 0 < Real.exp (-10) := Real.exp_pos _
    linarith [abs_le.mp htail_sum]
  rw [hval, Complex.ofReal_im, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨rfl, htsum_neg, htsum_abs_lt⟩

end Papers.arxiv_2111_09623

end
