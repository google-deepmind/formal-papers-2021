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

public import Papers.arxiv_2112_01857.WindowConcentration
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Chirp-Rate Concentration at Crossovers (Odd Orders and Counterexamples)

This module formalizes the odd-order cases of Proposition 6 (`\label{vanishorder}`,
`arxiv.tex:624-734`) of Chen and Wu (`arXiv:2112.01857v2`), together with explicit
counterexamples refuting the unguarded literal statement of Proposition 6 (`arxiv.tex:624-633`)
for both even (`n = 0`) and odd (`n = 1`) Gaussian windows when only `|λ - λ₁| < |λ - λ₂|` is
assumed without a strict separation margin `η < 1`, as well as the exact `O(m)` order growth
factor in `crossoverWeight` at `λ₁ = 0`.

## Main declarations

* `vanishorder_counterexample`: refutes `|μ_f^{(g)}(0, 0, λ) - 0| ≤ c * r^{1/4}` for
  `g(x) = exp(-π α x²)` (`n = 0`, `α = 1/√3`, `λ₁ = 0`, `λ₂ = 2`, `λ = 1 - δ`).
* `vanishorder_odd_counterexample`: refutes `|μ_f^{(g)}(0, 0, λ) - 0| ≤ c * r^{3/4}` for
  `g(x) = x exp(-π α x²)` (`n = 1`, `α = 1/√3`, `λ₁ = 0`, `λ₂ = 2`, `λ = 1 - δ`).
* `norm_crossoverWeight_at_zero_chirpRate`: exhibits the `√(1 + 4m²)` factor in `crossoverWeight`
  when `λ₁ = 0`, `λ₂ = 1`, `λ = 0`.
* `oddCrossoverWeight`, `norm_oddCrossoverWeight`, `crossover_chirpRateReassign_oddPowGaussian`:
  exact crossover reassignment identity for odd-order Gaussian windows
  `g(x) = x^{2m+1} exp(-π α x²)`.
* `vanishorder_odd_repaired`, `vanishorder_odd_uniform_repaired`: repaired per-order and
  uniform-in-order bounds `O(r^{(2m+3)/4})` under `r ≤ η < 1` and `sctDenomM2 ≠ 0`.

## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Section 3.3, Proposition 6
  (`\label{vanishorder}`, `arxiv.tex:624-633`, `650`, `731`).

## Formalization notes

* See `Papers/arxiv-2112.01857/WindowConcentration.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex Filter MeasureTheory Polynomial SchwartzMap Topology
open scoped Real

/-! ### Odd-order crossover evaluation and reassignment identities -/

/-- At the instantaneous-frequency line `ξ̄ = ξ₀ + λ₀ t₀`, the chirplet transform of a pure linear
chirp with odd-order Gaussian window `g(x) = x^{2m+1} exp(-π α x²)` vanishes (`arxiv.tex:650`). -/
theorem chirpletTransform_linearChirp_oddPowGaussian_at_if {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₀ lam₀ t₀ lam : ℝ) :
    chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (powGaussianWindow (2 * m + 1) hα) t₀ (ξ₀ + lam₀ * t₀) lam = 0 := by
  rw [chirpletTransform_linearChirp_powGaussian_closed hα]
  have hzero : ((ξ₀ + lam₀ * t₀ - (ξ₀ + lam₀ * t₀) : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [hzero, ← Polynomial.coeff_zero_eq_eval_zero, hermiteExpPoly_odd_coeff_zero, mul_zero,
    zero_mul]

/-- Multiplying the odd-order Gaussian window `x^{2m+1} exp(-π α x²)` by `x` yields the
even-order Gaussian window `x^{2(m+1)} exp(-π α x²)`. -/
theorem mulXSchwartz_one_oddPowGaussian (m : ℕ) {α : ℝ} (hα : 0 < α) :
    mulXSchwartz 1 (powGaussianWindow (2 * m + 1) hα) = evenPowGaussianWindow (m + 1) hα := by
  ext x
  simp only [mulXSchwartz_apply, pow_one, powGaussianWindow_apply, evenPowGaussianWindow_apply]
  rw [← mul_assoc, ← pow_succ', show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

/-- At the instantaneous-frequency line `ξ̄ = ξ₀ + λ₀ t₀`, the `x g`-weighted chirplet transform
of a pure linear chirp with odd-order window equals `evenModeCoeff α (m + 1) ξ₀ λ₀ t₀ λ`. -/
theorem chirpletTransform_linearChirp_mulX_oddPowGaussian_at_if {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₀ lam₀ t₀ lam : ℝ) :
    chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (mulXSchwartz 1 (powGaussianWindow (2 * m + 1) hα)) t₀ (ξ₀ + lam₀ * t₀) lam =
      evenModeCoeff α (m + 1) ξ₀ lam₀ t₀ lam := by
  rw [mulXSchwartz_one_oddPowGaussian, chirpletTransform_linearChirp_evenPowGaussian_at_if hα]

/-- Exact time derivative at the instantaneous-frequency line for a pure linear chirp with
odd-order Gaussian window `g(x) = x^{2m+1} exp(-π α x²)`. -/
theorem deriv_t_chirpletTransform_linearChirp_oddPowGaussian_at_if {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₀ lam₀ t₀ lam : ℝ) :
    deriv (fun s : ℝ ↦
      chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (powGaussianWindow (2 * m + 1) hα) s (ξ₀ + lam₀ * t₀) lam) t₀ =
      2 * Real.pi * Complex.I * (lam₀ : ℂ) * evenModeCoeff α (m + 1) ξ₀ lam₀ t₀ lam := by
  rw [(hasDerivAt_chirpletTransform_linearChirp_t (powGaussianWindow (2 * m + 1) hα)
      ξ₀ lam₀ t₀ (ξ₀ + lam₀ * t₀) lam).deriv,
    chirpletTransform_linearChirp_oddPowGaussian_at_if hα,
    chirpletTransform_linearChirp_mulX_oddPowGaussian_at_if hα]
  ring

/-- Odd-order complex cross-term weight `w_odd = E₂ / E₁` governing the chirp-rate reassignment
deviation for `g(x) = x^{2m+1} exp(-π α x²)` at an instantaneous-frequency crossover. -/
def oddCrossoverWeight (α : ℝ) (m : ℕ) (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) : ℂ :=
  evenModeCoeff α (m + 1) ξ₂ lam₂ t₀ lam / evenModeCoeff α (m + 1) ξ₁ lam₁ t₀ lam

/-- Definitional equation for `oddCrossoverWeight`. -/
theorem oddCrossoverWeight_def (α : ℝ) (m : ℕ) (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) :
    oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam =
      evenModeCoeff α (m + 1) ξ₂ lam₂ t₀ lam / evenModeCoeff α (m + 1) ξ₁ lam₁ t₀ lam := by
  rw [oddCrossoverWeight]

/-- Exact modulus of `oddCrossoverWeight` (`((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²))^{(2m+3)/4}`,
without any `O(m)` prefactor). -/
theorem norm_oddCrossoverWeight {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) :
    ‖oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖ =
      ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) := by
  rw [oddCrossoverWeight_def, norm_div, norm_evenModeCoeff hα, norm_evenModeCoeff hα]
  set d₁ : ℝ := α ^ 2 + (lam - lam₁) ^ 2
  set d₂ : ℝ := α ^ 2 + (lam - lam₂) ^ 2
  have h1_pos : 0 < d₁ := by dsimp only [d₁]; positivity
  have h2_pos : 0 < d₂ := by dsimp only [d₂]; positivity
  have hprod_ne : (∏ k ∈ Finset.range (m + 1), (2 * ((2 * k + 1 : ℕ) : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hc_pos : 0 < (2 * Real.pi) ^ (-(2 * ((m + 1 : ℕ) : ℝ))) *
      ‖∏ k ∈ Finset.range (m + 1), (2 * ((2 * k + 1 : ℕ) : ℂ))‖ * Real.pi ^ (m + 1) := by
    have : 0 < ‖∏ k ∈ Finset.range (m + 1), (2 * ((2 * k + 1 : ℕ) : ℂ))‖ :=
      norm_pos_iff.mpr hprod_ne
    positivity
  have hexp : (2 * ((m + 1 : ℕ) : ℝ) + 1) / 4 = (2 * (m : ℝ) + 3) / 4 := by push_cast; ring
  rw [mul_div_mul_left _ _ hc_pos.ne', Real.rpow_neg h2_pos.le, Real.rpow_neg h1_pos.le,
    inv_div_inv, hexp, ← Real.div_rpow h1_pos.le h2_pos.le]

/-- Closed-form expressions for `T_f^{(g)}`, `sctDenomM2`, and the numerator of
`chirpRateReassign` at an instantaneous-frequency crossover `ξ₁ + λ₁ t₀ = ξ₂ + λ₂ t₀` for the
odd-order Gaussian window `g(x) = x^{2m+1} exp(-π α x²)`. -/
theorem two_chirp_odd_sctDenomM2_and_numer_eq {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀) :
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
    let g : 𝓢(ℝ, ℂ) := powGaussianWindow (2 * m + 1) hα
    let ξ_bar : ℝ := ξ₁ + lam₁ * t₀
    let E₁ : ℂ := evenModeCoeff α (m + 1) ξ₁ lam₁ t₀ lam
    let E₂ : ℂ := evenModeCoeff α (m + 1) ξ₂ lam₂ t₀ lam
    chirpletTransform f g t₀ ξ_bar lam = 0 ∧
      sctDenomM2 f g t₀ ξ_bar lam =
        -(2 * Real.pi * Complex.I) ^ 2 * (E₁ + E₂) * ((lam₁ : ℂ) * E₁ + (lam₂ : ℂ) * E₂) ∧
      (chirpletTransform f g t₀ ξ_bar lam *
          iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) t₀ -
        deriv (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) t₀ ^ 2) =
        -(2 * Real.pi * Complex.I) ^ 2 * ((lam₁ : ℂ) * E₁ + (lam₂ : ℂ) * E₂) ^ 2 := by
  intro f g ξ_bar E₁ E₂
  let f₁ := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution
  let f₂ := (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
  have hadd_fn : ∀ (w₀ : 𝓢(ℝ, ℂ)),
      (fun s : ℝ ↦ chirpletTransform f w₀ s ξ_bar lam) =
        (fun s : ℝ ↦ chirpletTransform f₁ w₀ s ξ_bar lam) +
          (fun s : ℝ ↦ chirpletTransform f₂ w₀ s ξ_bar lam) := fun w₀ ↦ by
    ext s; exact chirpletTransform_add f₁ f₂ w₀ s ξ_bar lam
  have hT_g : chirpletTransform f g t₀ ξ_bar lam = 0 := by
    dsimp only [f, g, ξ_bar]
    rw [chirpletTransform_add, chirpletTransform_linearChirp_oddPowGaussian_at_if hα, hξ,
      chirpletTransform_linearChirp_oddPowGaussian_at_if hα, add_zero]
  have hT_xg : chirpletTransform f (mulXSchwartz 1 g) t₀ ξ_bar lam = E₁ + E₂ := by
    dsimp only [f, g, ξ_bar, E₁, E₂]
    rw [chirpletTransform_add, chirpletTransform_linearChirp_mulX_oddPowGaussian_at_if hα, hξ,
      chirpletTransform_linearChirp_mulX_oddPowGaussian_at_if hα]
  have hdt_g : deriv (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) t₀ =
      2 * Real.pi * Complex.I * ((lam₁ : ℂ) * E₁ + (lam₂ : ℂ) * E₂) := by
    rw [hadd_fn g, deriv_add (hasDerivAt_chirpletTransform_t f₁ g t₀ ξ_bar lam).differentiableAt
      (hasDerivAt_chirpletTransform_t f₂ g t₀ ξ_bar lam).differentiableAt]
    dsimp only [f₁, f₂, g, ξ_bar, E₁, E₂]
    rw [deriv_t_chirpletTransform_linearChirp_oddPowGaussian_at_if hα, hξ,
      deriv_t_chirpletTransform_linearChirp_oddPowGaussian_at_if hα]
    ring
  refine ⟨hT_g, ?_, ?_⟩
  · rw [sctDenomM2_eq_deriv_denom, hT_g, hT_xg, hdt_g]
    ring
  · rw [hT_g, hdt_g]
    ring

/-- **Exact two-component crossover identity for odd-order Gaussian windows**: at a crossover time
`t₀` where `ξ̄ = ξ₁ + λ₁ t₀ = ξ₂ + λ₂ t₀` and `M₂(t₀, ξ̄, λ) ≠ 0`, the chirp-rate reassignment
deviation for `g(x) = x^{2m+1} exp(-π α x²)` satisfies
`μ_f^{(g)}(t₀, ξ̄, λ) - λ₁ = Re((λ₂ - λ₁) * w_odd / (1 + w_odd))`. -/
theorem crossover_chirpRateReassign_oddPowGaussian {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hM2 : sctDenomM2
      ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
        (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
      (powGaussianWindow (2 * m + 1) hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0) :
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
    let w : ℂ := oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
    1 + w ≠ 0 ∧
      chirpRateReassign f (powGaussianWindow (2 * m + 1) hα) t₀ (ξ₁ + lam₁ * t₀) lam - lam₁ =
        (((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re := by
  intro f w
  obtain ⟨_, hden, hnum⟩ :=
    two_chirp_odd_sctDenomM2_and_numer_eq hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam hξ
  set E₁ : ℂ := evenModeCoeff α (m + 1) ξ₁ lam₁ t₀ lam
  set E₂ : ℂ := evenModeCoeff α (m + 1) ξ₂ lam₂ t₀ lam
  rw [hden] at hM2
  have hEsum : E₁ + E₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hM2)
  have hLsum : (lam₁ : ℂ) * E₁ + (lam₂ : ℂ) * E₂ ≠ 0 := right_ne_zero_of_mul hM2
  have hE₁ : E₁ ≠ 0 := evenModeCoeff_ne_zero hα (m + 1) ξ₁ lam₁ t₀ lam
  have h1w : 1 + w ≠ 0 := by
    dsimp only [w]
    rw [oddCrossoverWeight_def, one_add_div hE₁]
    exact div_ne_zero hEsum hE₁
  refine ⟨h1w, ?_⟩
  have hdiff_c : (((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re =
      ((lam₁ : ℂ) + ((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re - lam₁ := by simp
  rw [hdiff_c, chirpRateReassign_def, ← sctDenomM2_eq_deriv_denom, hnum, hden]
  congr 2
  have h2piI2 : -(2 * Real.pi * Complex.I) ^ 2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 two_pi_I_ne_zero')
  dsimp only [w]
  rw [oddCrossoverWeight_def]
  have hident (a b : ℂ) (ha : a ≠ 0) (hab : a + b ≠ 0)
      (hlab : (lam₁ : ℂ) * a + (lam₂ : ℂ) * b ≠ 0) :
      -(2 * Real.pi * Complex.I) ^ 2 * ((lam₁ : ℂ) * a + (lam₂ : ℂ) * b) ^ 2 /
        (-(2 * Real.pi * Complex.I) ^ 2 * (a + b) * ((lam₁ : ℂ) * a + (lam₂ : ℂ) * b)) =
      (lam₁ : ℂ) + ((lam₂ - lam₁ : ℝ) : ℂ) * ((b / a) / (1 + b / a)) := by
    field_simp [h2piI2, hab, hlab, ha]
    push_cast
    ring
  exact hident E₁ E₂ hE₁ hEsum hLsum

/-! ### Repaired odd-order Proposition 6 under a strict separation margin -/

private lemma exists_odd_denom_lower_bound_fixed_order {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ η : ℝ) (hη1 : η < 1)
    (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hM2 : ∀ lam : ℝ, (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      sctDenomM2
        ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
          (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
        (powGaussianWindow (2 * m + 1) hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ,
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      δ ≤ ‖1 + oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖ := by
  let S : Set ℝ := {lam : ℝ | (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η}
  by_cases hS : S.Nonempty
  · obtain ⟨R, _, hR⟩ := exists_bound_of_ratio_le (lam₁ := lam₁) (lam₂ := lam₂) hα hη1
    have hratio_cont : Continuous (fun lam : ℝ ↦
        (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) :=
      (by fun_prop : Continuous fun lam : ℝ ↦ α ^ 2 + (lam - lam₁) ^ 2).div
        (by fun_prop : Continuous fun lam : ℝ ↦ α ^ 2 + (lam - lam₂) ^ 2)
        (fun lam ↦ by positivity)
    have hS_closed : IsClosed S := isClosed_le hratio_cont continuous_const
    have hS_sub : S ⊆ Set.Icc (-R) R := fun lam hlam ↦ abs_le.mp (hR lam hlam)
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
    have hw_cont :
        Continuous (fun lam : ℝ ↦ ‖1 + oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖) := by
      have hcw : Continuous (fun lam : ℝ ↦ oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam) := by
        have hfun : (fun lam : ℝ ↦ oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam) =
            fun lam : ℝ ↦ evenModeCoeff α (m + 1) ξ₂ lam₂ t₀ lam /
              evenModeCoeff α (m + 1) ξ₁ lam₁ t₀ lam := by
          ext lam; rw [oddCrossoverWeight_def]
        rw [hfun]
        exact (continuous_evenModeCoeff hα (m + 1) ξ₂ lam₂ t₀).div
          (continuous_evenModeCoeff hα (m + 1) ξ₁ lam₁ t₀)
          (fun lam ↦ evenModeCoeff_ne_zero hα (m + 1) ξ₁ lam₁ t₀ lam)
      exact (continuous_const.add hcw).norm
    obtain ⟨lam₀, hlam₀_mem, hlam₀_min⟩ := hS_comp.exists_isMinOn hS hw_cont.continuousOn
    obtain ⟨h1w, _⟩ := crossover_chirpRateReassign_oddPowGaussian hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam₀
      hξ (hM2 lam₀ hlam₀_mem)
    exact ⟨‖1 + oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam₀‖, norm_pos_iff.mpr h1w,
      fun lam hlam ↦ hlam₀_min hlam⟩
  · refine ⟨1, zero_lt_one, fun lam hlam ↦ absurd ⟨lam, hlam⟩ hS⟩

/-- **Repaired Proposition 6 (per odd order `n = 2m + 1`, `arxiv.tex:624-633`)**: for any fixed
odd order `2m + 1`, separation margin `η < 1`, and non-degenerate denominator `M₂ ≠ 0`, there
exists `c > 0` such that whenever `((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²)) ≤ η`,
`|μ_f^{(g)}(t₀, ξ̄, λ) - λ₁| ≤ c * ((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²))^{(2m + 3) / 4}`. -/
theorem vanishorder_odd_repaired {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ η : ℝ) (hη1 : η < 1)
    (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hM2 : ∀ lam : ℝ, (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      sctDenomM2
        ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
          (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
        (powGaussianWindow (2 * m + 1) hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0) :
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
    ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ,
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      |chirpRateReassign f (powGaussianWindow (2 * m + 1) hα) t₀ (ξ₁ + lam₁ * t₀) lam - lam₁| ≤
        c * ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) :=
  by
  intro f
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_odd_denom_lower_bound_fixed_order hα m ξ₁ lam₁ ξ₂ lam₂ t₀ η hη1 hξ hM2
  let c : ℝ := (|lam₂ - lam₁| + 1) / δ
  refine ⟨c, by positivity, fun lam hle ↦ ?_⟩
  obtain ⟨_, hdiff⟩ := crossover_chirpRateReassign_oddPowGaussian hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
    hξ (hM2 lam hle)
  rw [hdiff]
  set r : ℝ := (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)
  set w : ℂ := oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
  have hw_eq : ‖w‖ = r ^ ((2 * (m : ℝ) + 3) / 4) :=
    norm_oddCrossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
  have h1w_ge : δ ≤ ‖1 + w‖ := hδ lam hle
  calc |(((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re|
      ≤ ‖((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))‖ := Complex.abs_re_le_norm _
    _ = |lam₂ - lam₁| * (‖w‖ / ‖1 + w‖) := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (|lam₂ - lam₁| + 1) * (r ^ ((2 * (m : ℝ) + 3) / 4) / δ) := by
        have hq : ‖w‖ / ‖1 + w‖ ≤ r ^ ((2 * (m : ℝ) + 3) / 4) / δ := by
          rw [← hw_eq]
          exact div_le_div₀ (norm_nonneg w) le_rfl hδ_pos h1w_ge
        have h1 : |lam₂ - lam₁| ≤ |lam₂ - lam₁| + 1 := by linarith
        exact mul_le_mul h1 hq (by positivity) (by positivity)
    _ = c * r ^ ((2 * (m : ℝ) + 3) / 4) := by
        dsimp only [c]
        ring

/-- **Uniform-in-order odd-order Proposition 6 (`arxiv.tex:624-633`)**: under a strict separation
margin `0 ≤ η < 1` and non-degenerate denominator `M₂ ≠ 0`, there exists a single constant `c > 0`
independent of BOTH `m : ℕ` and `λ : ℝ` (with NO `(1 + m)` factor) such that
`|μ_f^{(g)}(t₀, ξ̄, λ) - λ₁| ≤ c * ((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²))^{(2m + 3) / 4}`.
-/
theorem vanishorder_odd_uniform_repaired {α : ℝ} (hα : 0 < α)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hM2 : ∀ (m : ℕ) (lam : ℝ), (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      sctDenomM2
        ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
          (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
        (powGaussianWindow (2 * m + 1) hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0) :
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (lam : ℝ),
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      |chirpRateReassign f (powGaussianWindow (2 * m + 1) hα) t₀ (ξ₁ + lam₁ * t₀) lam - lam₁| ≤
        c * ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) :=
  by
  intro f
  have hlim : Tendsto (fun m : ℕ ↦ (η ^ (1 / 2 : ℝ)) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hη0 _)
      (Real.rpow_lt_one hη0 hη1 (by norm_num))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num))
  have hfin_δ : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ,
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      δ ≤ ‖1 + oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖ := fun m ↦
    exists_odd_denom_lower_bound_fixed_order hα m ξ₁ lam₁ ξ₂ lam₂ t₀ η hη1 hξ (hM2 m)
  choose δ_fn hδ_pos hδ_le using hfin_δ
  have hne_range : (Finset.range (M₀ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let δ_min : ℝ := min (1 / 2) ((Finset.range (M₀ + 1)).inf' hne_range δ_fn)
  have hδ_min_pos : 0 < δ_min :=
    lt_min (by norm_num) ((Finset.lt_inf'_iff hne_range).mpr fun m _ ↦ hδ_pos m)
  let c : ℝ := (|lam₂ - lam₁| + 1) / δ_min
  refine ⟨c, by positivity, fun m lam hle ↦ ?_⟩
  obtain ⟨_, hdiff⟩ := crossover_chirpRateReassign_oddPowGaussian hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
    hξ (hM2 m lam hle)
  rw [hdiff]
  set r : ℝ := (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)
  set w : ℂ := oddCrossoverWeight α m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hw_eq : ‖w‖ = r ^ ((2 * (m : ℝ) + 3) / 4) :=
    norm_oddCrossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
  have h1w_ge : δ_min ≤ ‖1 + w‖ := by
    by_cases hm : m ≤ M₀
    · have hmem : m ∈ Finset.range (M₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
      calc δ_min ≤ δ_fn m := (min_le_right _ _).trans (Finset.inf'_le δ_fn hmem)
        _ ≤ ‖1 + w‖ := hδ_le m lam hle
    · push Not at hm
      have hm_ge : M₀ ≤ m := hm.le
      have hr_pow : r ^ ((2 * (m : ℝ) + 3) / 4) ≤ (η ^ (1 / 2 : ℝ)) ^ m := by
        have h1 : r ^ ((2 * (m : ℝ) + 3) / 4) ≤ η ^ ((2 * (m : ℝ) + 3) / 4) :=
          Real.rpow_le_rpow hr_pos.le hle (by positivity)
        have h2 : η ^ ((2 * (m : ℝ) + 3) / 4) ≤ η ^ ((m : ℝ) / 2) := by
          by_cases hη_eq0 : η = 0
          · subst hη_eq0
            rw [Real.zero_rpow (by positivity)]
            exact Real.rpow_nonneg le_rfl _
          · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hη0 (Ne.symm hη_eq0))
              hη1.le (by linarith)
        have h3 : η ^ ((m : ℝ) / 2) = (η ^ (1 / 2 : ℝ)) ^ m := by
          rw [← Real.rpow_natCast (η ^ (1 / 2 : ℝ)), ← Real.rpow_mul hη0]
          congr 1; ring
        linarith
      have hw_half : ‖w‖ ≤ 1 / 2 := by
        have hM := hM₀ m hm_ge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM
        calc ‖w‖ = r ^ ((2 * (m : ℝ) + 3) / 4) := hw_eq
          _ ≤ (η ^ (1 / 2 : ℝ)) ^ m := hr_pow
          _ ≤ 1 / 2 := hM.le
      have htri : 1 - ‖w‖ ≤ ‖1 + w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-w)
        simpa [sub_neg_eq_add] using this
      exact (min_le_left _ _).trans (by linarith)
  calc |(((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re|
      ≤ ‖((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))‖ := Complex.abs_re_le_norm _
    _ = |lam₂ - lam₁| * (‖w‖ / ‖1 + w‖) := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (|lam₂ - lam₁| + 1) * (r ^ ((2 * (m : ℝ) + 3) / 4) / δ_min) := by
        have hq : ‖w‖ / ‖1 + w‖ ≤ r ^ ((2 * (m : ℝ) + 3) / 4) / δ_min := by
          rw [← hw_eq]
          exact div_le_div₀ (norm_nonneg w) le_rfl hδ_min_pos h1w_ge
        have h1 : |lam₂ - lam₁| ≤ |lam₂ - lam₁| + 1 := by linarith
        exact mul_le_mul h1 hq (by positivity) (by positivity)
    _ = c * r ^ ((2 * (m : ℝ) + 3) / 4) := by
        dsimp only [c]
        ring

/-! ### Counterexamples to unguarded Proposition 6 (`arxiv.tex:624-633`, `731`) -/

private lemma crossoverWeight_zero_counterexample_estimate (c : ℝ) (hc : 0 < c) :
    let α : ℝ := 1 / Real.sqrt 3
    have hα : 0 < α := by positivity
    let δ : ℝ := min (1 / 4096) (1 / (512 * (c + 1)))
    let lam : ℝ := 1 - δ
    let w : ℂ := crossoverWeight hα 0 0 0 0 2 0 lam
    |lam - 0| < |lam - 2| ∧ 1 + w ≠ 0 ∧
      (α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2) < 1 ∧
      c < |(((2 - 0 : ℝ) : ℂ) * (w / (1 + w))).re| := by
  intro α hα δ lam w
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα_sq : α ^ 2 = 1 / 3 := by
    dsimp only [α]; rw [div_pow, one_pow, hsqrt3]
  have hα_lt : α < 2 / 3 := by nlinarith only [hα_sq, hα.le]
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4096 := min_le_left _ _
  have hδ_c : δ ≤ 1 / (512 * (c + 1)) := min_le_right _ _
  have hlt_dist : |lam - 0| < |lam - 2| := by
    rw [sub_zero, abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith
  set z₁ : ℂ := chirpParam α lam 0
  set z₂ : ℂ := chirpParam α lam 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz₁_ne : z₁ ≠ 0 := chirpParam_ne_zero hα lam 0
  have hz₂_ne : z₂ ≠ 0 := chirpParam_ne_zero hα lam 2
  have hw_eq : w = ((Real.pi / (Real.pi * z₂)) ^ (1 / 2 : ℂ) /
      (Real.pi / (Real.pi * z₁)) ^ (1 / 2 : ℂ)) * (z₁ / z₂) := by
    dsimp only [w]
    rw [crossoverWeight_def, evenModeCoeff_def, evenModeCoeff_def, chirpPrefactor_def,
      chirpPrefactor_def]
    simp only [pow_zero, hermiteExpPoly_zero, Polynomial.coeff_one, ↓reduceIte,
      one_mul, mul_one, Nat.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      zero_pow (by norm_num : 2 ≠ 0), Complex.exp_zero]
    have hz₁_eq : (α : ℂ) + Complex.I * (lam : ℂ) = z₁ := by
      dsimp only [z₁]; rw [chirpParam_def]; simp
    rw [hz₁_eq]
    change (((Real.pi / (Real.pi * z₂)) ^ (1 / 2 : ℂ) /
        (Real.pi / (Real.pi * z₁)) ^ (1 / 2 : ℂ)) * (z₁ / z₂) / (z₁ / z₁)) = _
    rw [div_self hz₁_ne, div_one]
  have hpi_cancel : ∀ z : ℂ, (Real.pi : ℂ) / (Real.pi * z) = z⁻¹ := fun z ↦ by
    rw [div_mul_eq_div_div, div_self hpi, one_div]
  have hw_sq : w ^ 2 = (z₁ / z₂) ^ 3 := by
    rw [hw_eq, mul_pow, div_pow, hpi_cancel, hpi_cancel,
      cpow_half_sq (inv_ne_zero hz₂_ne), cpow_half_sq (inv_ne_zero hz₁_ne)]
    field_simp [hz₁_ne, hz₂_ne]
  have hz₁_re : z₁.re = α := chirpParam_re α lam 0
  have hz₁_im : z₁.im = lam := by rw [chirpParam_im, sub_zero]
  have hz₂_re : z₂.re = α := chirpParam_re α lam 2
  have hz₂_im : z₂.im = lam - 2 := chirpParam_im α lam 2
  have hz₁_inv_re : 0 < (z₁⁻¹).re := by
    rw [Complex.inv_re, hz₁_re]; exact div_pos hα (Complex.normSq_pos.mpr hz₁_ne)
  have hz₂_inv_re : 0 < (z₂⁻¹).re := by
    rw [Complex.inv_re, hz₂_re]; exact div_pos hα (Complex.normSq_pos.mpr hz₂_ne)
  obtain ⟨hs₁_re, _, hs₁_im⟩ := cpow_half_pos_re_signs hz₁_inv_re
  obtain ⟨hs₂_re, hs₂_im, _⟩ := cpow_half_pos_re_signs hz₂_inv_re
  have hs₁_im_neg : ((z₁⁻¹) ^ (1 / 2 : ℂ)).im < 0 := hs₁_im (by
    rw [Complex.inv_im, hz₁_im]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hz₁_ne))
  have hs₂_im_pos : 0 < ((z₂⁻¹) ^ (1 / 2 : ℂ)).im := hs₂_im (by
    rw [Complex.inv_im, hz₂_im]; exact div_pos (by linarith) (Complex.normSq_pos.mpr hz₂_ne))
  have hw_re_neg : w.re < 0 := by
    set s₁ := (z₁⁻¹) ^ (1 / 2 : ℂ)
    set s₂ := (z₂⁻¹) ^ (1 / 2 : ℂ)
    set p₁ := s₁⁻¹
    have hs₁_ne : s₁ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs₁_re; linarith
    have hs₂_ne : s₂ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs₂_re; linarith
    have hp₁_re : 0 < p₁.re := by
      dsimp only [p₁]; rw [Complex.inv_re]; exact div_pos hs₁_re (Complex.normSq_pos.mpr hs₁_ne)
    have hp₁_im : 0 < p₁.im := by
      dsimp only [p₁]; rw [Complex.inv_im]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr hs₁_ne)
    have hp₁_sq : p₁ ^ 2 = z₁ := by
      dsimp only [p₁]; rw [inv_pow, cpow_half_sq (inv_ne_zero hz₁_ne), inv_inv]
    have hp₁_re_sq : p₁.re ^ 2 - p₁.im ^ 2 = α := by
      have h := congr_arg Complex.re hp₁_sq
      simpa [sq, Complex.mul_re, hz₁_re] using h
    have hp₁_im_prod : 2 * p₁.re * p₁.im = lam := by
      have h := congr_arg Complex.im hp₁_sq
      simp only [sq, Complex.mul_im, hz₁_im] at h
      linarith
    have hp₁_dom : 3 * p₁.im ^ 2 < p₁.re ^ 2 := by
      have hsq : (p₁.re ^ 2 + p₁.im ^ 2) ^ 2 = α ^ 2 + lam ^ 2 := by
        rw [← hp₁_re_sq, ← hp₁_im_prod]; ring
      have hlt : α ^ 2 + lam ^ 2 < (2 * α) ^ 2 := by
        rw [show (2 * α) ^ 2 = 4 * α ^ 2 by ring, hα_sq]
        dsimp only [lam]
        nlinarith only [hδ_pos, hδ_le]
      have hsum_lt : p₁.re ^ 2 + p₁.im ^ 2 < 2 * α := by
        nlinarith only [hsq, hlt, hα.le, sq_nonneg p₁.re, sq_nonneg p₁.im]
      linarith only [hsum_lt, hp₁_re_sq]
    have hp₁_3_re : 0 < (p₁ ^ 3).re := by
      have hre : (p₁ ^ 3).re = p₁.re * (p₁.re ^ 2 - 3 * p₁.im ^ 2) := by
        simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
      rw [hre]; exact mul_pos hp₁_re (by linarith)
    have hp₁_3_im : 0 < (p₁ ^ 3).im := by
      have him : (p₁ ^ 3).im = p₁.im * (3 * p₁.re ^ 2 - p₁.im ^ 2) := by
        simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
      rw [him]; exact mul_pos hp₁_im (by nlinarith only [hp₁_dom, sq_nonneg p₁.im])
    have hs₂_sq : s₂ ^ 2 = z₂⁻¹ := cpow_half_sq (inv_ne_zero hz₂_ne)
    have hs₂_re_sq : s₂.re ^ 2 - s₂.im ^ 2 = (z₂⁻¹).re := by
      have h := congr_arg Complex.re hs₂_sq
      simpa [sq, Complex.mul_re] using h
    have hs₂_im_prod : 2 * s₂.re * s₂.im = (z₂⁻¹).im := by
      have h := congr_arg Complex.im hs₂_sq
      simp only [sq, Complex.mul_im] at h
      linarith
    have hs₂_dom : s₂.re ^ 2 < 3 * s₂.im ^ 2 := by
      have hsq : (s₂.re ^ 2 + s₂.im ^ 2) ^ 2 = (z₂⁻¹).re ^ 2 + (z₂⁻¹).im ^ 2 := by
        rw [← hs₂_re_sq, ← hs₂_im_prod]; ring
      have hnorm_pos : 0 < Complex.normSq z₂ := Complex.normSq_pos.mpr hz₂_ne
      have hlt : 4 * (z₂⁻¹).re ^ 2 < (z₂⁻¹).re ^ 2 + (z₂⁻¹).im ^ 2 := by
        rw [Complex.inv_re, Complex.inv_im, hz₂_re, hz₂_im]
        rw [div_pow, div_pow, div_pow, ← add_div, mul_div_assoc',
          div_lt_div_iff_of_pos_right (pow_pos hnorm_pos 2)]
        have hgap : 3 * (1 ^ 2 / Real.sqrt 3 ^ 2) < (lam - 2) ^ 2 := by
          rw [hsqrt3]; dsimp only [lam]; nlinarith only [hδ_pos]
        nlinarith only [hgap]
      have hsum_gt : 2 * (z₂⁻¹).re < s₂.re ^ 2 + s₂.im ^ 2 := by
        nlinarith only [hsq, hlt, hz₂_inv_re.le, sq_nonneg s₂.re, sq_nonneg s₂.im]
      linarith only [hsum_gt, hs₂_re_sq]
    have hs₂_3_re : (s₂ ^ 3).re < 0 := by
      have hre : (s₂ ^ 3).re = s₂.re * (s₂.re ^ 2 - 3 * s₂.im ^ 2) := by
        simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
      rw [hre]; exact mul_neg_of_pos_of_neg hs₂_re (by linarith)
    have hs₂_3_im : 0 < (s₂ ^ 3).im := by
      have him : (s₂ ^ 3).im = s₂.im * (3 * s₂.re ^ 2 - s₂.im ^ 2) := by
        simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
      rw [him]
      exact mul_pos hs₂_im_pos (by linarith only [hs₂_re_sq, hz₂_inv_re, sq_nonneg s₂.re])
    have hw_cub : w = s₂ ^ 3 * p₁ ^ 3 := by
      calc w = (s₂ * p₁) * (z₁ / z₂) := by rw [hw_eq, div_eq_mul_inv, hpi_cancel, hpi_cancel]
        _ = (s₂ * p₁) * (p₁ ^ 2 * s₂ ^ 2) := by rw [div_eq_mul_inv, hp₁_sq, hs₂_sq]
        _ = s₂ ^ 3 * p₁ ^ 3 := by ring
    rw [hw_cub, Complex.mul_re]
    nlinarith only [hs₂_3_re, hs₂_3_im, hp₁_3_re, hp₁_3_im]
  have hz₁_cart : z₁ = (α : ℂ) + (lam : ℂ) * Complex.I := by
    dsimp only [z₁]; rw [chirpParam_def]; push_cast; ring
  have hz₂_cart : z₂ = (α : ℂ) + ((lam - 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [z₂]; rw [chirpParam_def]; push_cast; ring
  have hz₁_3_re : (z₁ ^ 3).re = α * (α ^ 2 - 3 * lam ^ 2) := by
    rw [hz₁_cart]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have hz₁_3_im : (z₁ ^ 3).im = lam * (3 * α ^ 2 - lam ^ 2) := by
    rw [hz₁_cart]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have hz₂_3_re : (z₂ ^ 3).re = α * (α ^ 2 - 3 * (lam - 2) ^ 2) := by
    rw [hz₂_cart]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have hz₂_3_im : (z₂ ^ 3).im = (lam - 2) * (3 * α ^ 2 - (lam - 2) ^ 2) := by
    rw [hz₂_cart]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have hw2_im_neg : (w ^ 2).im < 0 := by
    rw [hw_sq, div_pow, div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
    have hnum_eq : (z₁ ^ 3).re * (-(z₂ ^ 3).im) + (z₁ ^ 3).im * (z₂ ^ 3).re =
        -2 * α * δ ^ 2 * (4 - 3 * δ ^ 2) := by
      rw [hz₁_3_re, hz₁_3_im, hz₂_3_re, hz₂_3_im, hα_sq]
      dsimp only [lam]
      ring
    have hnum_neg : (z₁ ^ 3).re * (-(z₂ ^ 3).im) + (z₁ ^ 3).im * (z₂ ^ 3).re < 0 := by
      rw [hnum_eq]
      have h43 : 0 < 4 - 3 * δ ^ 2 := by nlinarith only [hδ_pos, hδ_le]
      have h2a : 0 < 2 * α * δ ^ 2 := by positivity
      nlinarith only [h43, h2a]
    have hcomb : (z₁ ^ 3).re * (-(z₂ ^ 3).im / Complex.normSq (z₂ ^ 3)) +
        (z₁ ^ 3).im * ((z₂ ^ 3).re / Complex.normSq (z₂ ^ 3)) =
        ((z₁ ^ 3).re * (-(z₂ ^ 3).im) + (z₁ ^ 3).im * (z₂ ^ 3).re) / Complex.normSq (z₂ ^ 3) := by
      ring
    rw [hcomb]
    exact div_neg_of_neg_of_pos hnum_neg (Complex.normSq_pos.mpr (pow_ne_zero 3 hz₂_ne))
  have hw_im_pos : 0 < w.im := by
    have him : (w ^ 2).im = 2 * w.re * w.im := by simp [sq, Complex.mul_im]; ring
    rw [him] at hw2_im_neg
    nlinarith only [hw_re_neg, hw2_im_neg]
  have h1w_ne : 1 + w ≠ 0 := by
    intro h; have hw_neg1 : w = -1 := eq_neg_of_add_eq_zero_right h
    rw [hw_neg1] at hw_im_pos; simp at hw_im_pos
  have h1w_le : ‖1 + w‖ ≤ 16 * δ := by
    have hw1_gt1 : 1 ≤ ‖w - 1‖ := by
      have : 1 - w.re ≤ ‖w - 1‖ := by
        have hre : (1 - w).re = 1 - w.re := by simp
        rw [← norm_neg, neg_sub, ← hre]; exact Complex.re_le_norm (1 - w)
      linarith only [this, hw_re_neg]
    have hz₂_ge1 : 1 ≤ ‖z₂‖ := by
      have : -(z₂.im) ≤ ‖z₂‖ := by
        have him : (-z₂).im = -z₂.im := by simp
        rw [← norm_neg, ← him]; exact Complex.im_le_norm (-z₂)
      rw [hz₂_im] at this
      linarith only [this, hδ_pos]
    have hfac : (w - 1) * (1 + w) = (z₁ ^ 3 - z₂ ^ 3) / z₂ ^ 3 := by
      calc (w - 1) * (1 + w) = w ^ 2 - 1 := by ring
        _ = (z₁ / z₂) ^ 3 - 1 := by rw [hw_sq]
        _ = (z₁ ^ 3 - z₂ ^ 3) / z₂ ^ 3 := by field_simp [hz₂_ne]
    have hnum_norm : ‖z₁ ^ 3 - z₂ ^ 3‖ ≤ 16 * δ := by
      have htri : ‖z₁ ^ 3 - z₂ ^ 3‖ ≤ |(z₁ ^ 3 - z₂ ^ 3).re| + |(z₁ ^ 3 - z₂ ^ 3).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      rw [Complex.sub_re, Complex.sub_im, hz₁_3_re, hz₂_3_re, hz₁_3_im, hz₂_3_im, hα_sq] at htri
      have hre_abs : |α * (1 / 3 - 3 * lam ^ 2) - α * (1 / 3 - 3 * (lam - 2) ^ 2)| ≤ 8 * δ := by
        have heq : α * (1 / 3 - 3 * lam ^ 2) - α * (1 / 3 - 3 * (lam - 2) ^ 2) = 12 * α * δ := by
          dsimp only [lam]; ring
        rw [heq, abs_of_pos (by positivity)]
        nlinarith only [hα_lt, hδ_pos]
      have him_abs : |lam * (3 * (1 / 3) - lam ^ 2) -
          (lam - 2) * (3 * (1 / 3) - (lam - 2) ^ 2)| ≤ 8 * δ := by
        have heq : lam * (3 * (1 / 3) - lam ^ 2) - (lam - 2) * (3 * (1 / 3) - (lam - 2) ^ 2) =
            -6 * δ ^ 2 := by dsimp only [lam]; ring
        rw [heq, abs_mul, abs_neg, Nat.abs_ofNat, abs_of_nonneg (sq_nonneg δ)]
        calc 6 * δ ^ 2 = (6 * δ) * δ := by ring
          _ ≤ (6 * (1 / 4096)) * δ := by gcongr
          _ ≤ 8 * δ := by linarith only [hδ_pos]
      linarith only [htri, hre_abs, him_abs]
    calc ‖1 + w‖ = 1 * ‖1 + w‖ := (one_mul _).symm
      _ ≤ ‖w - 1‖ * ‖1 + w‖ := mul_le_mul_of_nonneg_right hw1_gt1 (norm_nonneg _)
      _ = ‖(w - 1) * (1 + w)‖ := (norm_mul _ _).symm
      _ = ‖z₁ ^ 3 - z₂ ^ 3‖ / ‖z₂‖ ^ 3 := by rw [hfac, norm_div, norm_pow]
      _ ≤ (16 * δ) / 1 ^ 3 := div_le_div₀ (by positivity) hnum_norm (by norm_num)
            (pow_le_pow_left₀ (by norm_num) hz₂_ge1 3)
      _ = 16 * δ := by norm_num
  have hr_lt1 : (α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2) < 1 := by
    have hgap : α ^ 2 + (lam - 2) ^ 2 - (α ^ 2 + (lam - 0) ^ 2) = 4 * δ := by
      dsimp only [lam]; ring
    rw [div_lt_one (by positivity)]
    linarith only [hgap, hδ_pos]
  have hw_norm_le1 : ‖w‖ ≤ 1 := by
    have hn := norm_crossoverWeight_zero hα 0 0 0 2 0 lam
    change ‖w‖ = _ at hn; rw [hn]; exact Real.rpow_le_one (by positivity) hr_lt1.le (by norm_num)
  have h1_minus_wnorm : 2 * δ ≤ 1 - ‖w‖ ^ 2 := by
    have hw_norm_sq : ‖w‖ ^ 2 =
        ((α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2)) ^ (3 / 2 : ℝ) := by
      have hn := norm_crossoverWeight_zero hα 0 0 0 2 0 lam
      change ‖w‖ = _ at hn; rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    rw [hw_norm_sq]
    have hr_pow : ((α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2)) ^ (3 / 2 : ℝ) ≤
        ((α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hr_lt1.le (by norm_num)
    rw [Real.rpow_one] at hr_pow
    have h1r : 2 * δ ≤ 1 - (α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2) := by
      have hden_ne : α ^ 2 + (lam - 2) ^ 2 ≠ 0 := by positivity
      have heq : 1 - (α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2) =
          (4 * δ) / (α ^ 2 + (lam - 2) ^ 2) := by
        field_simp [hden_ne]; dsimp only [lam]; ring
      rw [heq, le_div_iff₀ (by positivity), hα_sq]
      dsimp only [lam]
      have hden_le : 1 / 3 + (1 - δ - 2) ^ 2 ≤ 2 := by nlinarith only [hδ_pos, hδ_le]
      nlinarith only [hδ_pos, hden_le]
    linarith only [hr_pow, h1r]
  have hw_re_upper : w.re ≤ -1 + 16 * δ := by
    have : 1 + w.re ≤ ‖1 + w‖ := by
      have hre : (1 + w).re = 1 + w.re := by simp
      rw [← hre]; exact Complex.re_le_norm (1 + w)
    linarith only [this, h1w_le]
  have hw_im_le : w.im ≤ 32 * δ := by
    have hw2_im_ge : -32 * δ ≤ (w ^ 2).im := by
      have h1 : ‖w ^ 2 - 1‖ = ‖w - 1‖ * ‖1 + w‖ := by rw [← norm_mul]; congr 1; ring
      have hw1_le2 : ‖w - 1‖ ≤ 2 := by
        calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by simp [hw_norm_le1]
          _ = 2 := by norm_num
      have h2 : ‖w ^ 2 - 1‖ ≤ 32 * δ := by
        nlinarith only [h1, hw1_le2, h1w_le, norm_nonneg (1 + w)]
      have him_abs : |(w ^ 2).im| ≤ ‖w ^ 2 - 1‖ := by
        have : (w ^ 2 - 1).im = (w ^ 2).im := by simp
        rw [← this]; exact Complex.abs_im_le_norm _
      linarith only [h2, him_abs, neg_abs_le (w ^ 2).im]
    have hw_re_half : w.re ≤ -(1 / 2) := by linarith only [hw_re_upper, hδ_le]
    have him : (w ^ 2).im = 2 * w.re * w.im := by simp [sq, Complex.mul_im]; ring
    rw [him] at hw2_im_ge
    nlinarith only [hw2_im_ge, hw_re_half, hw_im_pos]
  have hnum_neg : ‖w‖ ^ 2 + w.re ≤ -(1 / 2) * δ := by
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1_sub_wre : 3 / 2 ≤ 1 - w.re := by linarith only [hw_re_upper, hδ_le]
    have h1_add_wre_nn : 0 ≤ 1 + w.re := by
      have h := (Complex.abs_re_le_norm w).trans hw_norm_le1
      linarith only [(abs_le.mp h).1]
    have hid : (1 + w.re) * (1 - w.re) = (1 - ‖w‖ ^ 2) + w.im ^ 2 := by
      calc (1 + w.re) * (1 - w.re) = 1 - w.re ^ 2 := by ring
        _ = (1 - ‖w‖ ^ 2) + w.im ^ 2 := by linarith only [hsq]
    have h1_add_wre : (3 / 2) * (1 + w.re) ≤ (1 - ‖w‖ ^ 2) + w.im ^ 2 := by
      nlinarith only [hid, h1_sub_wre, h1_add_wre_nn]
    have hw_im_sq : w.im ^ 2 ≤ 1024 * δ ^ 2 := by nlinarith only [hw_im_le, hw_im_pos]
    have hδ_sq : 4096 * δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ_le]
    linarith only [h1_minus_wnorm, h1_add_wre, hw_im_sq, hδ_sq]
  have hre_formula : (((2 - 0 : ℝ) : ℂ) * (w / (1 + w))).re =
      2 * (‖w‖ ^ 2 + w.re) / ‖1 + w‖ ^ 2 := by
    have hconj : (1 + w) * star (1 + w) = ((‖1 + w‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (1 + w)
    have hden_c : ((‖1 + w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1w_ne))
    have hdiv : w / (1 + w) = (w * star (1 + w)) / ((‖1 + w‖ ^ 2 : ℝ) : ℂ) := by
      rw [div_eq_div_iff h1w_ne hden_c, ← hconj]
      ring
    rw [hdiv]
    have h2c : ((2 - 0 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [h2c, ← mul_div_assoc, Complex.div_ofReal_re]
    congr 1
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp [Complex.mul_re]; linarith only [hsq]
  have h1w_sq_pos : 0 < ‖1 + w‖ ^ 2 := pow_pos (norm_pos_iff.mpr h1w_ne) 2
  have h1w_sq_le : ‖1 + w‖ ^ 2 ≤ 256 * δ ^ 2 := by nlinarith only [h1w_le, norm_nonneg (1 + w)]
  have hbound : 1 / (256 * δ) ≤ -(2 * (‖w‖ ^ 2 + w.re) / ‖1 + w‖ ^ 2) := by
    rw [← neg_div, div_le_div_iff₀ (by positivity) h1w_sq_pos]
    nlinarith only [hnum_neg, h1w_sq_le, hδ_pos]
  have hc_lt : c < 1 / (256 * δ) := by
    have h1 : 512 * (c + 1) * δ ≤ 1 := (le_div_iff₀' (by positivity)).mp hδ_c
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [h1, hc, hδ_pos]
  have habs : |(((2 - 0 : ℝ) : ℂ) * (w / (1 + w))).re| =
      -(2 * (‖w‖ ^ 2 + w.re) / ‖1 + w‖ ^ 2) := by
    rw [hre_formula, abs_of_neg (div_neg_of_neg_of_pos (by nlinarith only [hnum_neg, hδ_pos])
      h1w_sq_pos)]
  refine ⟨hlt_dist, h1w_ne, hr_lt1, ?_⟩
  linarith only [habs, hbound, hc_lt]

/-- **Counterexample to unguarded Proposition 6 (`arxiv.tex:624-633`, even `n = 0`)**: for
`α = 1 / √3`, `t₀ = 0`, `ξ₁ = ξ₂ = 0`, `λ₁ = 0`, `λ₂ = 2`, and `g(x) = exp(-π α x²)`, the
condition `|λ - λ₁| < |λ - λ₂|` (`0 < λ < 1`) does NOT prevent `1 + w` from approaching `0` as
`λ → 1⁻`; consequently, for every `c > 0`, there exists `λ ∈ (0, 1)` violating the bound in
Proposition 6. -/
theorem vanishorder_counterexample :
    let α : ℝ := 1 / Real.sqrt 3
    have hα : 0 < α := by positivity
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp 0 0).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp 0 2).toTemperedDistribution
    ∀ c : ℝ, 0 < c → ∃ lam : ℝ, |lam - 0| < |lam - 2| ∧
      c * ((α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2)) ^ (1 / 4 : ℝ) <
        |chirpRateReassign f (evenPowGaussianWindow 0 hα) 0 0 lam - 0| := by
  intro α hα f c hc
  let δ : ℝ := min (1 / 4096) (1 / (512 * (c + 1)))
  let lam : ℝ := 1 - δ
  obtain ⟨hlt_dist, h1w_ne, hr_lt1, hc_gt⟩ := crossoverWeight_zero_counterexample_estimate c hc
  refine ⟨lam, hlt_dist, ?_⟩
  have hM2_ne : sctDenomM2 f (evenPowGaussianWindow 0 hα) 0 (0 + 0 * 0) lam ≠ 0 :=
    sctDenomM2_ne_zero_of_crossover hα 0 0 0 0 2 0 lam (by norm_num) hr_lt1.ne h1w_ne
  obtain ⟨_, hdiff⟩ := crossover_chirpRateReassign_evenPowGaussian hα 0 0 0 0 2 0 lam
    (by norm_num) hM2_ne
  simp only [zero_add, mul_zero] at hdiff
  rw [hdiff]
  have hr_pow_le1 : ((α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2)) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) hr_lt1.le (by norm_num)
  nlinarith only [hc, hr_pow_le1, hc_gt]

/-- **Counterexample to unguarded odd-order Proposition 6 (`arxiv.tex:624-633`, odd `n = 1`)**:
for `α = 1 / √3`, `t₀ = 0`, `ξ₁ = ξ₂ = 0`, `λ₁ = 0`, `λ₂ = 2`, and `g(x) = x exp(-π α x²)`,
the same `λ = 1 - δ` has `|λ - 0| < |λ - 2|` and `sctDenomM2 ≠ 0`, yet violates
`|μ_f^{(g)}(0, 0, λ) - 0| ≤ c * r^{3/4}` for every `c > 0`. -/
theorem vanishorder_odd_counterexample :
    let α : ℝ := 1 / Real.sqrt 3
    have hα : 0 < α := by positivity
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp 0 0).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp 0 2).toTemperedDistribution
    ∀ c : ℝ, 0 < c → ∃ lam : ℝ, |lam - 0| < |lam - 2| ∧
      c * ((α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2)) ^ (3 / 4 : ℝ) <
        |chirpRateReassign f (powGaussianWindow 1 hα) 0 0 lam - 0| := by
  intro α hα f c hc
  let δ : ℝ := min (1 / 4096) (1 / (512 * (c + 1)))
  let lam : ℝ := 1 - δ
  obtain ⟨hlt_dist, h1w_ne, hr_lt1, hc_gt⟩ := crossoverWeight_zero_counterexample_estimate c hc
  refine ⟨lam, hlt_dist, ?_⟩
  have hw_eq_odd : oddCrossoverWeight α 0 0 0 0 2 0 lam = crossoverWeight hα 0 0 0 0 2 0 lam := by
    rw [oddCrossoverWeight_def, crossoverWeight_def, evenModeCoeff_def, evenModeCoeff_def,
      evenModeCoeff_def, evenModeCoeff_def, hermiteExpPoly_even_coeff_zero,
      hermiteExpPoly_even_coeff_zero, hermiteExpPoly_even_coeff_zero,
      hermiteExpPoly_even_coeff_zero, chirpPrefactor_def, chirpPrefactor_def]
    simp only [Nat.zero_add, mul_one, mul_zero, pow_zero, pow_one, Finset.range_one,
      Finset.prod_singleton, Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero,
      Complex.ofReal_zero, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.exp_zero]
    have hz₁ : chirpParam α lam 0 ≠ 0 := chirpParam_ne_zero hα lam 0
    have hz₂ : chirpParam α lam 2 ≠ 0 := chirpParam_ne_zero hα lam 2
    have hpre₁ : (Real.pi / (Real.pi * chirpParam α lam 0)) ^ (1 / 2 : ℂ) ≠ 0 := by
      simpa [chirpPrefactor_def] using chirpPrefactor_ne_zero hα 0 0 0 lam
    have hpre₂ : (Real.pi / (Real.pi * chirpParam α lam 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
      simpa [chirpPrefactor_def] using chirpPrefactor_ne_zero hα 0 2 0 lam
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz₁_eq : (α : ℂ) + Complex.I * (lam : ℂ) = chirpParam α lam 0 := by
      rw [chirpParam_def]; simp
    rw [hz₁_eq, div_self hz₁, div_one]
    field_simp [hz₁, hz₂, hpre₁, hpre₂, h2piI, hpi]
  obtain ⟨_, hden, _⟩ := two_chirp_odd_sctDenomM2_and_numer_eq hα 0 0 0 0 2 0 lam (by norm_num)
  have hM2_ne : sctDenomM2 f (powGaussianWindow 1 hα) 0 (0 + 0 * 0) lam ≠ 0 := by
    change sctDenomM2 f (powGaussianWindow (2 * 0 + 1) hα) 0 (0 + 0 * 0) lam ≠ 0
    rw [hden]
    set E₁ := evenModeCoeff α 1 0 0 0 lam
    set E₂ := evenModeCoeff α 1 0 2 0 lam
    have hE₁ : E₁ ≠ 0 := evenModeCoeff_ne_zero hα 1 0 0 0 lam
    have hE₂ : E₂ ≠ 0 := evenModeCoeff_ne_zero hα 1 0 2 0 lam
    have hEsum : E₁ + E₂ ≠ 0 := by
      have hfac : E₁ + E₂ = E₁ * (1 + oddCrossoverWeight α 0 0 0 0 2 0 lam) := by
        rw [oddCrossoverWeight_def]
        change E₁ + E₂ = E₁ * (1 + E₂ / E₁)
        field_simp [hE₁]
      rw [hfac, hw_eq_odd]
      exact mul_ne_zero hE₁ h1w_ne
    have hLsum : ((0 : ℝ) : ℂ) * E₁ + ((2 : ℝ) : ℂ) * E₂ ≠ 0 := by
      simp only [Complex.ofReal_zero, zero_mul, zero_add]
      exact mul_ne_zero (by norm_num) hE₂
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 two_pi_I_ne_zero')) hEsum)
      hLsum
  obtain ⟨_, hdiff⟩ := crossover_chirpRateReassign_oddPowGaussian hα 0 0 0 0 2 0 lam
    (by norm_num) hM2_ne
  simp only [zero_add, mul_zero] at hdiff
  rw [hdiff, hw_eq_odd]
  have hr_pow_le1 : ((α ^ 2 + (lam - 0) ^ 2) / (α ^ 2 + (lam - 2) ^ 2)) ^ (3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) hr_lt1.le (by norm_num)
  nlinarith only [hc, hr_pow_le1, hc_gt]

/-- Exact modulus of `crossoverWeight` at `α = 1`, `t₀ = 0`, `ξ₁ = ξ₂ = 0`, `λ₁ = 0`, `λ₂ = 1`,
and `λ = 0`, exhibiting the `O(m)` order factor in `‖w‖` when `λ₁ = 0` and `λ₂ ≠ 0`
(`arxiv.tex:731`). -/
theorem norm_crossoverWeight_at_zero_chirpRate (m : ℕ) :
    let α : ℝ := 1
    have hα : 0 < α := zero_lt_one
    ‖crossoverWeight hα m 0 0 0 1 0 0‖ =
      (1 / 2 : ℝ) ^ ((2 * (m : ℝ) + 3) / 4) * Real.sqrt (1 + 4 * (m : ℝ) ^ 2) := by
  intro α hα
  rw [norm_crossoverWeight hα m 0 0 0 1 0 0]
  have hr : (α ^ 2 + (0 - 0) ^ 2) / (α ^ 2 + (0 - 1) ^ 2) = 1 / 2 := by
    dsimp only [α]; norm_num
  have hn1 : ‖(α : ℂ) + Complex.I * ((0 : ℝ) + 2 * (m : ℂ) * (0 : ℝ))‖ = 1 := by
    dsimp only [α]; simp
  have hn2 : ‖(α : ℂ) + Complex.I * ((0 : ℝ) + 2 * (m : ℂ) * (1 : ℝ))‖ =
      Real.sqrt (1 + 4 * (m : ℝ) ^ 2) := by
    have hval : (α : ℂ) + Complex.I * ((0 : ℝ) + 2 * (m : ℂ) * (1 : ℝ)) =
        ((1 : ℝ) : ℂ) + ((2 * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [α]; push_cast; ring
    rw [hval, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I]
    ring_nf
  rw [hr, hn1, hn2, div_one]

end Papers.arxiv_2112_01857
