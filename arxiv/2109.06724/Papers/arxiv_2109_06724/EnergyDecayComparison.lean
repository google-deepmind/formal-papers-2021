module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Guadalupe Romero, Bowen Yi, "Immersion
   and invariance orbital stabilization of underactuated mechanical systems with collocated
   pre-feedback", arXiv:2109.06724 (v2), https://arxiv.org/abs/2109.06724. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Decay and Comparison ODE Engines

This module establishes the analytical exponential decay and differential comparison results used in
the proof of Proposition 2 of Romero and Yi (`arXiv:2109.06724v2`):

1. **Exponential convergence of the off-manifold linear oscillator** (`\eqref{fsys}`): strict
   quadratic Lyapunov decay for `ż₁ = z₂`, `ż₂ = -γ₁ z₁ - γ₂ z₂` (`γ₁, γ₂ > 0`).
2. **Comparison ODE for perturbed conservative energy** (`\eqref{dot_Hx}`, `\eqref{dot_r}`):
   closed-form solution and uniform upper bound for `ṙ = a₁ e^{-k₁ t} r + a₂ e^{-k₂ t} √r`,
   together with the differential comparison theorem `H(t) ≤ r(t)`.

## Main declarations

- `dampedOscillatorLyapunov`: strict quadratic Lyapunov function for `(z₁, z₂)`.
- `dampedOscillatorBoundC`, `dampedOscillatorDecayRate`, `damped_oscillator_exp_decay_Icc`,
  `damped_oscillator_exp_decay`: exponential norm decay on `[0, T]` and `[0, ∞)` and
  `(z₁(t), z₂(t)) → 0` for `γ₁, γ₂ > 0`.
- `comparisonSqrtSol`, `comparisonSol`: explicit solution of `\eqref{dot_r}` (line 834).
- `comparisonSol_le_bound`, `energy_le_comparisonSol_Icc`, `energy_le_comparisonSol`: uniform
  bound and differential comparison inequality for `Ḣ ≤ a₁ e^{-k₁ t} H + a₂ e^{-k₂ t} √H` on
  `[0, T]` and `[0, ∞)`.

## Source correspondence

- Section 3, proof of Proposition 2, equations `\eqref{fsys}`,
  `\eqref{dot_Hx}`, and `\eqref{dot_r}` of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology

section DampedOscillator

/-- Strict quadratic Lyapunov function `V(z₁, z₂) = ½ ((γ₁ + γ₂²/2) z₁² + γ₂ z₁ z₂ + z₂²)` for
the damped linear oscillator `ż₁ = z₂`, `ż₂ = -γ₁ z₁ - γ₂ z₂` with `γ₁, γ₂ > 0`. -/
noncomputable def dampedOscillatorLyapunov (γ₁ γ₂ z₁ z₂ : ℝ) : ℝ :=
  ((γ₁ + γ₂ ^ 2 / 2) * z₁ ^ 2 + γ₂ * z₁ * z₂ + z₂ ^ 2) / 2

theorem dampedOscillatorLyapunov_def (γ₁ γ₂ z₁ z₂ : ℝ) :
    dampedOscillatorLyapunov γ₁ γ₂ z₁ z₂ =
      ((γ₁ + γ₂ ^ 2 / 2) * z₁ ^ 2 + γ₂ * z₁ * z₂ + z₂ ^ 2) / 2 := by rfl

/-- Lower quadratic bound `min(γ₁/2, 1/4) (z₁² + z₂²) ≤ V(z₁, z₂)`. -/
theorem dampedOscillatorLyapunov_lower (γ₁ γ₂ z₁ z₂ : ℝ) :
    min (γ₁ / 2) (1 / 4) * (z₁ ^ 2 + z₂ ^ 2) ≤ dampedOscillatorLyapunov γ₁ γ₂ z₁ z₂ := by
  have h1 : (γ₁ / 2) * z₁ ^ 2 + (1 / 4) * z₂ ^ 2 ≤ dampedOscillatorLyapunov γ₁ γ₂ z₁ z₂ := by
    rw [dampedOscillatorLyapunov_def]
    nlinarith [sq_nonneg z₁, sq_nonneg z₂, sq_nonneg (γ₂ * z₁ + z₂)]
  have hmin1 : min (γ₁ / 2) (1 / 4) ≤ γ₁ / 2 := min_le_left _ _
  have hmin2 : min (γ₁ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  nlinarith [sq_nonneg z₁, sq_nonneg z₂]

/-- Upper quadratic bound `V(z₁, z₂) ≤ ((γ₁ + γ₂² + 2)/2) (z₁² + z₂²)` for `0 ≤ γ₁`. -/
theorem dampedOscillatorLyapunov_upper {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (γ₂ z₁ z₂ : ℝ) :
    dampedOscillatorLyapunov γ₁ γ₂ z₁ z₂ ≤ ((γ₁ + γ₂ ^ 2 + 2) / 2) * (z₁ ^ 2 + z₂ ^ 2) := by
  have hid : ((γ₁ + γ₂ ^ 2 + 2) / 2) * (z₁ ^ 2 + z₂ ^ 2) -
      dampedOscillatorLyapunov γ₁ γ₂ z₁ z₂ =
      (γ₂ * z₁ - z₂) ^ 2 / 4 + z₁ ^ 2 + (γ₁ / 2 + γ₂ ^ 2 / 2 + 1 / 4) * z₂ ^ 2 := by
    rw [dampedOscillatorLyapunov_def]
    ring
  have hnonneg :
      0 ≤ (γ₂ * z₁ - z₂) ^ 2 / 4 + z₁ ^ 2 + (γ₁ / 2 + γ₂ ^ 2 / 2 + 1 / 4) * z₂ ^ 2 := by
    have h1 : 0 ≤ (γ₂ * z₁ - z₂) ^ 2 / 4 := by positivity
    have h2 : 0 ≤ z₁ ^ 2 := sq_nonneg z₁
    have h3 : 0 ≤ (γ₁ / 2 + γ₂ ^ 2 / 2 + 1 / 4) * z₂ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg z₂)
    linarith
  linarith

/-- Explicit Lyapunov overshoot constant `C(γ₁, γ₂) = ((γ₁ + γ₂² + 2)/2) / min(γ₁/2, 1/4)`. -/
noncomputable def dampedOscillatorBoundC (γ₁ γ₂ : ℝ) : ℝ :=
  ((γ₁ + γ₂ ^ 2 + 2) / 2) / min (γ₁ / 2) (1 / 4)

theorem dampedOscillatorBoundC_def (γ₁ γ₂ : ℝ) :
    dampedOscillatorBoundC γ₁ γ₂ =
      ((γ₁ + γ₂ ^ 2 + 2) / 2) / min (γ₁ / 2) (1 / 4) := by rfl

theorem dampedOscillatorBoundC_pos {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (γ₂ : ℝ) :
    0 < dampedOscillatorBoundC γ₁ γ₂ :=
  div_pos (by positivity) (lt_min (half_pos hγ₁) (by norm_num))

/-- Explicit exponential decay rate `λ(γ₁, γ₂) = min(γ₁ γ₂ / 2, γ₂ / 2) / ((γ₁ + γ₂² + 2)/2)`. -/
noncomputable def dampedOscillatorDecayRate (γ₁ γ₂ : ℝ) : ℝ :=
  min (γ₁ * γ₂ / 2) (γ₂ / 2) / ((γ₁ + γ₂ ^ 2 + 2) / 2)

theorem dampedOscillatorDecayRate_def (γ₁ γ₂ : ℝ) :
    dampedOscillatorDecayRate γ₁ γ₂ =
      min (γ₁ * γ₂ / 2) (γ₂ / 2) / ((γ₁ + γ₂ ^ 2 + 2) / 2) := by rfl

theorem dampedOscillatorDecayRate_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < dampedOscillatorDecayRate γ₁ γ₂ :=
  div_pos (lt_min (half_pos (mul_pos hγ₁ hγ₂)) (half_pos hγ₂)) (by positivity)

/-- Along trajectories of `ż₁ = z₂`, `ż₂ = -γ₁ z₁ - γ₂ z₂`, the Lyapunov derivative satisfies
`V̇ = -(γ₁ γ₂ / 2) z₁² - (γ₂ / 2) z₂²`. -/
theorem hasDerivAt_dampedOscillatorLyapunov {γ₁ γ₂ : ℝ} {z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (hz₁ : HasDerivAt z₁ (z₂ t) t)
    (hz₂ : HasDerivAt z₂ (-γ₁ * z₁ t - γ₂ * z₂ t) t) :
    HasDerivAt (fun s => dampedOscillatorLyapunov γ₁ γ₂ (z₁ s) (z₂ s))
      (-(γ₁ * γ₂ / 2) * (z₁ t) ^ 2 - (γ₂ / 2) * (z₂ t) ^ 2) t := by
  have hp1 : HasDerivAt (fun s => (z₁ s) ^ 2) (z₂ t * z₁ t + z₁ t * z₂ t) t := by
    simpa [sq] using hz₁.fun_mul hz₁
  have hp2 : HasDerivAt (fun s => (z₂ s) ^ 2)
      ((-γ₁ * z₁ t - γ₂ * z₂ t) * z₂ t + z₂ t * (-γ₁ * z₁ t - γ₂ * z₂ t)) t := by
    simpa [sq] using hz₂.fun_mul hz₂
  have hprod : HasDerivAt (fun s => z₁ s * z₂ s)
      (z₂ t * z₂ t + z₁ t * (-γ₁ * z₁ t - γ₂ * z₂ t)) t := hz₁.fun_mul hz₂
  have hcomb := (((hp1.const_mul (γ₁ + γ₂ ^ 2 / 2)).fun_add (hprod.const_mul γ₂)).fun_add
    hp2).div_const 2
  convert hcomb using 1
  · ext s
    rw [dampedOscillatorLyapunov_def]
    ring
  · ring

private lemma hasDerivAt_frequently_right_slope {f : ℝ → ℝ} {f' s r : ℝ}
    (hf : HasDerivAt f f' s) (hr : f' < r) :
    ∃ᶠ w in 𝓝[>] s, (w - s)⁻¹ * (f w - f s) < r := by
  have ht := hf.tendsto_slope_zero_right
  rw [Metric.tendsto_nhdsWithin_nhds] at ht
  obtain ⟨δ, hδ_pos, hδ⟩ := ht ((r - f') / 2) (by linarith)
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
  obtain ⟨V, hV_nhds, hV_sub⟩ := hU
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let w := s + min (ε / 2) (δ / 2)
  have hmin_pos : 0 < min (ε / 2) (δ / 2) := lt_min (half_pos hε_pos) (half_pos hδ_pos)
  have hsw : s < w := by dsimp [w]; linarith
  have hw_V : w ∈ V := by
    apply hε_ball
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : w - s ≤ ε / 2 := by dsimp [w]; linarith [min_le_left (ε / 2) (δ / 2)]
    rw [abs_of_pos (sub_pos.mpr hsw)]
    linarith
  refine ⟨w, hV_sub ⟨hw_V, hsw⟩, ?_⟩
  have hwd : w - s < δ := by
    have h1 : w - s ≤ δ / 2 := by dsimp [w]; linarith [min_le_right (ε / 2) (δ / 2)]
    linarith
  have hdist : dist (w - s) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hsw)]
    exact hwd
  have hval := hδ (sub_pos.mpr hsw) hdist
  rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, abs_lt] at hval
  linarith

/-- Finite-interval exponential bound for `\eqref{fsys}` on `[0, T]` with explicit constants
`dampedOscillatorBoundC γ₁ γ₂` and `dampedOscillatorDecayRate γ₁ γ₂`. -/
theorem damped_oscillator_exp_decay_Icc {γ₁ γ₂ T : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {z₁ z₂ : ℝ → ℝ}
    (hz₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt z₁ (z₂ t) t)
    (hz₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt z₂ (-γ₁ * z₁ t - γ₂ * z₂ t) t) :
    ∀ t ∈ Set.Icc 0 T,
      (z₁ t) ^ 2 + (z₂ t) ^ 2 ≤
        dampedOscillatorBoundC γ₁ γ₂ * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) *
          Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * t) := by
  intro t ht
  set cLow := min (γ₁ / 2) (1 / 4)
  set cHigh := (γ₁ + γ₂ ^ 2 + 2) / 2
  set cDiss := min (γ₁ * γ₂ / 2) (γ₂ / 2)
  have hcLow : 0 < cLow := lt_min (half_pos hγ₁) (by norm_num)
  have hcHigh : 0 < cHigh := by positivity
  have hcDiss : 0 < cDiss := lt_min (half_pos (mul_pos hγ₁ hγ₂)) (half_pos hγ₂)
  set lam := dampedOscillatorDecayRate γ₁ γ₂
  have hlam_eq : lam = cDiss / cHigh := rfl
  set V : ℝ → ℝ := fun s => dampedOscillatorLyapunov γ₁ γ₂ (z₁ s) (z₂ s)
  have hV_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt V (-(γ₁ * γ₂ / 2) * (z₁ s) ^ 2 - (γ₂ / 2) * (z₂ s) ^ 2) s :=
    fun s hs => hasDerivAt_dampedOscillatorLyapunov (hz₁ s hs) (hz₂ s hs)
  have hV_bound : V t ≤ V 0 * Real.exp (-lam * t) := by
    have hcont : ContinuousOn V (Set.Icc 0 t) := fun s hs =>
      (hV_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hliminf : ∀ s ∈ Set.Ico 0 t, ∀ r,
        (-(γ₁ * γ₂ / 2) * (z₁ s) ^ 2 - (γ₂ / 2) * (z₂ s) ^ 2) < r →
          ∃ᶠ w in 𝓝[>] s, (w - s)⁻¹ * (V w - V s) < r := fun s hs _ hr =>
      hasDerivAt_frequently_right_slope (hV_deriv s ⟨hs.1, hs.2.le.trans ht.2⟩) hr
    have hode : ∀ s ∈ Set.Ico 0 t,
        (-(γ₁ * γ₂ / 2) * (z₁ s) ^ 2 - (γ₂ / 2) * (z₂ s) ^ 2) ≤ (-lam) * V s + 0 := by
      intro s _
      have hd1 : cDiss * ((z₁ s) ^ 2 + (z₂ s) ^ 2) ≤
          (γ₁ * γ₂ / 2) * (z₁ s) ^ 2 + (γ₂ / 2) * (z₂ s) ^ 2 := by
        have hm1 : cDiss ≤ γ₁ * γ₂ / 2 := min_le_left _ _
        have hm2 : cDiss ≤ γ₂ / 2 := min_le_right _ _
        nlinarith [sq_nonneg (z₁ s), sq_nonneg (z₂ s)]
      have hd2 : V s ≤ cHigh * ((z₁ s) ^ 2 + (z₂ s) ^ 2) :=
        dampedOscillatorLyapunov_upper hγ₁.le γ₂ (z₁ s) (z₂ s)
      have hd3 : lam * V s ≤ cDiss * ((z₁ s) ^ 2 + (z₂ s) ^ 2) := by
        calc
          lam * V s = (cDiss / cHigh) * V s := by rw [hlam_eq]
          _ ≤ (cDiss / cHigh) * (cHigh * ((z₁ s) ^ 2 + (z₂ s) ^ 2)) :=
            mul_le_mul_of_nonneg_left hd2 (div_nonneg hcDiss.le hcHigh.le)
          _ = cDiss * ((z₁ s) ^ 2 + (z₂ s) ^ 2) := by field_simp [hcHigh.ne']
      linarith
    have hgron := le_gronwallBound_of_liminf_deriv_right_le hcont hliminf le_rfl hode t
      ⟨ht.1, le_rfl⟩
    simpa [gronwallBound_ε0, sub_zero] using hgron
  have hl : cLow * ((z₁ t) ^ 2 + (z₂ t) ^ 2) ≤ V t :=
    dampedOscillatorLyapunov_lower γ₁ γ₂ (z₁ t) (z₂ t)
  have hu : V 0 ≤ cHigh * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) :=
    dampedOscillatorLyapunov_upper hγ₁.le γ₂ (z₁ 0) (z₂ 0)
  have hcomb : cLow * ((z₁ t) ^ 2 + (z₂ t) ^ 2) ≤
      cHigh * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) * Real.exp (-lam * t) := by
    calc
      cLow * ((z₁ t) ^ 2 + (z₂ t) ^ 2) ≤ V t := hl
      _ ≤ V 0 * Real.exp (-lam * t) := hV_bound
      _ ≤ (cHigh * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2)) * Real.exp (-lam * t) :=
        mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)
  calc
    (z₁ t) ^ 2 + (z₂ t) ^ 2 ≤
        (cHigh * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) * Real.exp (-lam * t)) / cLow :=
      (le_div_iff₀' hcLow).mpr hcomb
    _ = dampedOscillatorBoundC γ₁ γ₂ * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) *
          Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * t) := by
        rw [dampedOscillatorBoundC_def]; ring

/-- Exponential convergence of the off-manifold linear oscillator (`\eqref{fsys}`): for
`γ₁, γ₂ > 0`, there exist `C > 0` and `λ > 0` such that
`z₁(t)² + z₂(t)² ≤ C (z₁(0)² + z₂(0)²) e^{-λ t}` for all `t ≥ 0`, and hence `(z₁(t), z₂(t)) → 0`. -/
theorem damped_oscillator_exp_decay {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {z₁ z₂ : ℝ → ℝ}
    (hz₁ : ∀ t ≥ 0, HasDerivAt z₁ (z₂ t) t)
    (hz₂ : ∀ t ≥ 0, HasDerivAt z₂ (-γ₁ * z₁ t - γ₂ * z₂ t) t) :
    ∃ (C lam : ℝ), 0 < C ∧ 0 < lam ∧
      (∀ t ≥ 0, (z₁ t) ^ 2 + (z₂ t) ^ 2 ≤ C * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) * Real.exp (-lam * t)) ∧
      Tendsto (fun t => (z₁ t, z₂ t)) atTop (𝓝 (0, 0)) := by
  set C := dampedOscillatorBoundC γ₁ γ₂
  set lam := dampedOscillatorDecayRate γ₁ γ₂
  have hC : 0 < C := dampedOscillatorBoundC_pos hγ₁ γ₂
  have hlam : 0 < lam := dampedOscillatorDecayRate_pos hγ₁ hγ₂
  have hnorm_bound : ∀ t ≥ 0, (z₁ t) ^ 2 + (z₂ t) ^ 2 ≤
      C * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) * Real.exp (-lam * t) := fun t ht =>
    damped_oscillator_exp_decay_Icc hγ₁ hγ₂
      (fun s hs => hz₁ s hs.1) (fun s hs => hz₂ s hs.1) t ⟨ht, le_rfl⟩
  refine ⟨C, lam, hC, hlam, hnorm_bound, ?_⟩
  set B := C * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2)
  have h_exp : Tendsto (fun t => B * Real.exp (-lam * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  have hsq_tendsto : Tendsto (fun t => (z₁ t) ^ 2 + (z₂ t) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hnorm_bound t ht
  have hz₁_sq : Tendsto (fun t => (z₁ t) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_tendsto
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun t => le_add_of_nonneg_right (sq_nonneg _))
  have hz₂_sq : Tendsto (fun t => (z₂ t) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_tendsto
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun t => le_add_of_nonneg_left (sq_nonneg _))
  have hz₁_lim : Tendsto z₁ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hz₁_sq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hcomp
  have hz₂_lim : Tendsto z₂ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hz₂_sq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hcomp
  exact hz₁_lim.prodMk_nhds hz₂_lim

end DampedOscillator

section ComparisonODE

/-- Square root `w(t) = √r(t)` of the explicit solution to the comparison ODE `\eqref{dot_r}`
(line 834): `ẇ = (a₁ / 2) e^{-k₁ t} w + (a₂ / 2) e^{-k₂ t}` with `w(0) = w₀`. -/
noncomputable def comparisonSqrtSol (a₁ a₂ k₁ k₂ w₀ t : ℝ) : ℝ :=
  ((∫ s in (0 : ℝ)..t,
      (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)) +
    w₀ * Real.exp (a₁ / (2 * k₁))) /
      Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * t))

theorem comparisonSqrtSol_def (a₁ a₂ k₁ k₂ w₀ t : ℝ) :
    comparisonSqrtSol a₁ a₂ k₁ k₂ w₀ t =
      ((∫ s in (0 : ℝ)..t,
          (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)) +
        w₀ * Real.exp (a₁ / (2 * k₁))) /
          Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * t)) := by rfl

/-- Explicit closed-form solution `r(t) = (w(t))²` to `\eqref{dot_r}` with `r(0) = r₀`. -/
noncomputable def comparisonSol (a₁ a₂ k₁ k₂ r₀ t : ℝ) : ℝ :=
  (comparisonSqrtSol a₁ a₂ k₁ k₂ (Real.sqrt r₀) t) ^ 2

theorem comparisonSol_def (a₁ a₂ k₁ k₂ r₀ t : ℝ) :
    comparisonSol a₁ a₂ k₁ k₂ r₀ t =
      (comparisonSqrtSol a₁ a₂ k₁ k₂ (Real.sqrt r₀) t) ^ 2 := by rfl

/-- Initial value `comparisonSqrtSol a₁ a₂ k₁ k₂ w₀ 0 = w₀`. -/
theorem comparisonSqrtSol_zero (a₁ a₂ k₁ k₂ w₀ : ℝ) :
    comparisonSqrtSol a₁ a₂ k₁ k₂ w₀ 0 = w₀ := by
  rw [comparisonSqrtSol_def, intervalIntegral.integral_same, zero_add]
  have h0 : (a₁ / (2 * k₁)) * Real.exp (-k₁ * 0) = a₁ / (2 * k₁) := by simp
  rw [h0]
  exact mul_div_cancel_right₀ w₀ (Real.exp_ne_zero _)

/-- Initial value `comparisonSol a₁ a₂ k₁ k₂ r₀ 0 = r₀` for `0 ≤ r₀`. -/
theorem comparisonSol_zero {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (a₁ a₂ k₁ k₂ : ℝ) :
    comparisonSol a₁ a₂ k₁ k₂ r₀ 0 = r₀ := by
  rw [comparisonSol_def, comparisonSqrtSol_zero, Real.sq_sqrt hr₀]

/-- Positivity of `comparisonSqrtSol` for `w₀ > 0`, `a₂ ≥ 0`, and `t ≥ 0`. -/
theorem comparisonSqrtSol_pos {a₁ a₂ k₁ k₂ w₀ t : ℝ}
    (ha₂ : 0 ≤ a₂) (hw₀ : 0 < w₀) (ht : 0 ≤ t) :
    0 < comparisonSqrtSol a₁ a₂ k₁ k₂ w₀ t := by
  rw [comparisonSqrtSol_def]
  apply div_pos _ (Real.exp_pos _)
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t,
      (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s) := by
    apply intervalIntegral.integral_nonneg ht
    intro s _
    positivity
  have h2 : 0 < w₀ * Real.exp (a₁ / (2 * k₁)) := mul_pos hw₀ (Real.exp_pos _)
  linarith

/-- Derivative of `comparisonSqrtSol`: `ẇ(t) = (a₁ / 2) e^{-k₁ t} w(t) + (a₂ / 2) e^{-k₂ t}`. -/
theorem hasDerivAt_comparisonSqrtSol {a₁ a₂ k₁ k₂ w₀ : ℝ} (hk₁ : k₁ ≠ 0) (t : ℝ) :
    HasDerivAt (comparisonSqrtSol a₁ a₂ k₁ k₂ w₀)
      ((a₁ / 2) * Real.exp (-k₁ * t) * comparisonSqrtSol a₁ a₂ k₁ k₂ w₀ t +
        (a₂ / 2) * Real.exp (-k₂ * t)) t := by
  let φ : ℝ → ℝ := fun τ => (a₁ / (2 * k₁)) * Real.exp (-k₁ * τ)
  let g : ℝ → ℝ := fun s => (a₂ / 2) * Real.exp (φ s) * Real.exp (-k₂ * s)
  let num : ℝ → ℝ := fun τ => (∫ s in (0 : ℝ)..τ, g s) + w₀ * Real.exp (a₁ / (2 * k₁))
  have hg_cont : Continuous g := by
    dsimp [g, φ]
    fun_prop
  have hint : HasDerivAt (fun τ => ∫ s in (0 : ℝ)..τ, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hnum : HasDerivAt num (g t) t := hint.add_const _
  have hφ : HasDerivAt φ ((a₁ / (2 * k₁)) * (Real.exp (-k₁ * t) * (-k₁))) t := by
    have hlin : HasDerivAt (fun τ => -k₁ * τ) (-k₁) t := by
      simpa using (hasDerivAt_id t).const_mul (-k₁)
    exact (hlin.exp).const_mul (a₁ / (2 * k₁))
  have hneg_exp : HasDerivAt (fun τ => Real.exp (-φ τ))
      (Real.exp (-φ t) * -((a₁ / (2 * k₁)) * (Real.exp (-k₁ * t) * (-k₁)))) t :=
    (hφ.fun_neg).exp
  have hprod := hnum.fun_mul hneg_exp
  have hfn_eq : (fun τ => num τ * Real.exp (-φ τ)) = comparisonSqrtSol a₁ a₂ k₁ k₂ w₀ := by
    ext τ
    rw [comparisonSqrtSol_def, Real.exp_neg, div_eq_mul_inv]
  rw [hfn_eq] at hprod
  convert hprod using 1
  have hgt_exp : g t * Real.exp (-φ t) = (a₂ / 2) * Real.exp (-k₂ * t) := by
    dsimp [g]
    rw [show (a₂ / 2 * Real.exp (φ t) * Real.exp (-k₂ * t)) * Real.exp (-φ t) =
        (a₂ / 2 * Real.exp (-k₂ * t)) * (Real.exp (φ t) * Real.exp (-φ t)) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hw_eq : comparisonSqrtSol a₁ a₂ k₁ k₂ w₀ t = num t * Real.exp (-φ t) := by
    rw [comparisonSqrtSol_def, Real.exp_neg, div_eq_mul_inv]
  have hfactor :
      -((a₁ / (2 * k₁)) * (Real.exp (-k₁ * t) * -k₁)) = (a₁ / 2) * Real.exp (-k₁ * t) := by
    field_simp [hk₁]
  rw [hw_eq, hfactor, hgt_exp]
  ring

/-- Derivative of `comparisonSol`: `ṙ(t) = a₁ e^{-k₁ t} r(t) + a₂ e^{-k₂ t} √r(t)`
(`\eqref{dot_r}`). -/
theorem hasDerivAt_comparisonSol {a₁ a₂ k₁ k₂ r₀ t : ℝ}
    (ha₂ : 0 ≤ a₂) (hk₁ : k₁ ≠ 0) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    HasDerivAt (comparisonSol a₁ a₂ k₁ k₂ r₀)
      (a₁ * Real.exp (-k₁ * t) * comparisonSol a₁ a₂ k₁ k₂ r₀ t +
        a₂ * Real.exp (-k₂ * t) * Real.sqrt (comparisonSol a₁ a₂ k₁ k₂ r₀ t)) t := by
  let w := comparisonSqrtSol a₁ a₂ k₁ k₂ (Real.sqrt r₀)
  let dw : ℝ := (a₁ / 2) * Real.exp (-k₁ * t) * w t + (a₂ / 2) * Real.exp (-k₂ * t)
  have hw_pos : 0 < w t := comparisonSqrtSol_pos ha₂ (Real.sqrt_pos.mpr hr₀) ht
  have hw_deriv : HasDerivAt w dw t :=
    hasDerivAt_comparisonSqrtSol (a₁ := a₁) (a₂ := a₂) (k₁ := k₁) (k₂ := k₂)
      (w₀ := Real.sqrt r₀) hk₁ t
  have hsq : HasDerivAt (fun τ => (w τ) ^ 2) (dw * w t + w t * dw) t := by
    simpa [sq] using hw_deriv.fun_mul hw_deriv
  convert hsq using 1
  · ext τ; rw [comparisonSol_def]
  · rw [comparisonSol_def, Real.sqrt_sq hw_pos.le]
    dsimp [w, dw]
    ring

/-- Uniform upper bound on `comparisonSol` for all `t ≥ 0` (lines 842–867). -/
theorem comparisonSol_le_bound {a₁ a₂ k₁ k₂ r₀ t : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (ht : 0 ≤ t) :
    comparisonSol a₁ a₂ k₁ k₂ r₀ t ≤
      ((Real.sqrt r₀ + a₂ / (2 * k₂)) * Real.exp (a₁ / (2 * k₁))) ^ 2 := by
  rw [comparisonSol_def, comparisonSqrtSol_def]
  have hden : 1 ≤ Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * t)) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg (div_nonneg ha₁ (by positivity)) (Real.exp_nonneg _)
  have hint_le :
      (∫ s in (0 : ℝ)..t,
        (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)) ≤
      (a₂ / (2 * k₂)) * Real.exp (a₁ / (2 * k₁)) := by
    have hdom : ∀ s ∈ Set.Icc (0 : ℝ) t,
        (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s) ≤
          ((a₂ / 2) * Real.exp (a₁ / (2 * k₁))) * Real.exp (-k₂ * s) := by
      intro s hs
      have hexp1 : Real.exp (-k₁ * s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [hs.1]
      have hexp2 : Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) ≤ Real.exp (a₁ / (2 * k₁)) := by
        rw [Real.exp_le_exp]
        nlinarith [div_nonneg ha₁ (by positivity : (0 : ℝ) ≤ 2 * k₁)]
      have hfactor : 0 ≤ (a₂ / 2) * Real.exp (-k₂ * s) :=
        mul_nonneg (div_nonneg ha₂ zero_le_two) (Real.exp_nonneg _)
      calc
        (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)
            = ((a₂ / 2) * Real.exp (-k₂ * s)) *
                Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) := by ring
        _ ≤ ((a₂ / 2) * Real.exp (-k₂ * s)) * Real.exp (a₁ / (2 * k₁)) :=
            mul_le_mul_of_nonneg_left hexp2 hfactor
        _ = ((a₂ / 2) * Real.exp (a₁ / (2 * k₁))) * Real.exp (-k₂ * s) := by ring
    have hi1 : IntervalIntegrable
        (fun s => (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s))
        MeasureTheory.volume 0 t := Continuous.intervalIntegrable (by fun_prop) 0 t
    have hi2 : IntervalIntegrable
        (fun s => ((a₂ / 2) * Real.exp (a₁ / (2 * k₁))) * Real.exp (-k₂ * s))
        MeasureTheory.volume 0 t := Continuous.intervalIntegrable (by fun_prop) 0 t
    have hint_mono := intervalIntegral.integral_mono_on ht hi1 hi2 hdom
    have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun τ => -(1 / k₂) * Real.exp (-k₂ * τ)) (Real.exp (-k₂ * s)) s := by
      intro s _
      have hlin : HasDerivAt (fun τ => -k₂ * τ) (-k₂) s := by
        simpa using (hasDerivAt_id s).const_mul (-k₂)
      convert (hlin.exp).const_mul (-(1 / k₂)) using 1
      field_simp [hk₂.ne']
    have heval : ∫ s in (0 : ℝ)..t, Real.exp (-k₂ * s) =
        (-(1 / k₂) * Real.exp (-k₂ * t)) - (-(1 / k₂) * Real.exp (-k₂ * 0)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have heval_le : ∫ s in (0 : ℝ)..t, Real.exp (-k₂ * s) ≤ 1 / k₂ := by
      rw [heval]
      have h0 : -(1 / k₂) * Real.exp (-k₂ * 0) = -(1 / k₂) := by simp
      rw [h0]
      have hnonneg : 0 ≤ (1 / k₂) * Real.exp (-k₂ * t) :=
        mul_nonneg (one_div_nonneg.mpr hk₂.le) (Real.exp_nonneg _)
      linarith
    calc
      (∫ s in (0 : ℝ)..t,
          (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s))
          ≤ ∫ s in (0 : ℝ)..t, ((a₂ / 2) * Real.exp (a₁ / (2 * k₁))) * Real.exp (-k₂ * s) :=
        hint_mono
      _ = ((a₂ / 2) * Real.exp (a₁ / (2 * k₁))) * ∫ s in (0 : ℝ)..t, Real.exp (-k₂ * s) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ ((a₂ / 2) * Real.exp (a₁ / (2 * k₁))) * (1 / k₂) :=
        mul_le_mul_of_nonneg_left heval_le (by positivity)
      _ = (a₂ / (2 * k₂)) * Real.exp (a₁ / (2 * k₁)) := by ring
  have hnum_nonneg : 0 ≤
      (∫ s in (0 : ℝ)..t,
        (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)) +
      Real.sqrt r₀ * Real.exp (a₁ / (2 * k₁)) := by
    have hi : 0 ≤ ∫ s in (0 : ℝ)..t,
        (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s) :=
      intervalIntegral.integral_nonneg ht (fun s _ => by positivity)
    positivity
  have hquot_le :
      ((∫ s in (0 : ℝ)..t,
          (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)) +
        Real.sqrt r₀ * Real.exp (a₁ / (2 * k₁))) /
          Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * t)) ≤
        (Real.sqrt r₀ + a₂ / (2 * k₂)) * Real.exp (a₁ / (2 * k₁)) := by
    calc
      ((∫ s in (0 : ℝ)..t,
            (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)) +
          Real.sqrt r₀ * Real.exp (a₁ / (2 * k₁))) /
            Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * t))
          ≤ ((∫ s in (0 : ℝ)..t,
              (a₂ / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)) +
            Real.sqrt r₀ * Real.exp (a₁ / (2 * k₁))) / 1 :=
        div_le_div_of_nonneg_left hnum_nonneg zero_lt_one hden
      _ ≤ (Real.sqrt r₀ + a₂ / (2 * k₂)) * Real.exp (a₁ / (2 * k₁)) := by
        rw [div_one]
        linarith
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (div_nonneg hnum_nonneg (Real.exp_pos _).le),
      abs_of_nonneg (by positivity)]
    exact hquot_le)

private lemma strict_ode_comparison_core {H H' r : ℝ → ℝ} {a₁ a₂ k₁ k₂ ε t : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hε : 0 < ε)
    (hr_pos : ∀ s ∈ Set.Icc 0 t, 0 < r s)
    (hr_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt r
      (a₁ * Real.exp (-k₁ * s) * r s + (a₂ + ε) * Real.exp (-k₂ * s) * Real.sqrt (r s)) s)
    (hH_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt H (H' s) s)
    (hH_ineq : ∀ s ∈ Set.Icc 0 t,
      H' s ≤ a₁ * Real.exp (-k₁ * s) * H s + a₂ * Real.exp (-k₂ * s) * Real.sqrt (H s))
    (h0 : H 0 < r 0) (ht : 0 ≤ t) :
    H t ≤ r t := by
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | r s ≤ H s}
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot.le⟩
  have hS_closed : IsClosed S := by
    have hcont_sub : ContinuousOn (fun s => r s - H s) (Set.Icc 0 t) := fun s hs =>
      ((hr_deriv s hs).continuousAt.sub (hH_deriv s hs).continuousAt).continuousWithinAt
    have heq : S = Set.Icc 0 t ∩ ((fun s => r s - H s) ⁻¹' Set.Iic 0) := by
      ext s
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        sub_nonpos]
    rw [heq]
    exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  let t₀ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 ?_
    intro h_eq
    have : r 0 ≤ H 0 := h_eq ▸ ht₀_mem.2
    linarith
  have ht₀_eq : H t₀ = r t₀ := by
    refine le_antisymm ?_ ht₀_mem.2
    by_contra hlt
    push Not at hlt
    have hcont_diff : ContinuousAt (fun s => r s - H s) t₀ :=
      (hr_deriv t₀ ht₀_mem.1).continuousAt.sub (hH_deriv t₀ ht₀_mem.1).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_diff (-(r t₀ - H t₀) / 2)
      (by linarith)
    let s₁ := max 0 (t₀ - δ / 2)
    have hs₁_lt : s₁ < t₀ := max_lt ht₀_pos (by linarith)
    have hs₁_dist : dist s₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : t₀ - δ / 2 ≤ s₁ := le_max_right _ _
      linarith
    have hs₁_in : s₁ ∈ S := by
      refine ⟨⟨le_max_left _ _, hs₁_lt.le.trans ht₀_mem.1.2⟩, ?_⟩
      have h1 := hδ hs₁_dist
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    exact not_lt_of_ge (csInf_le hS_bdd hs₁_in) hs₁_lt
  let r' : ℝ → ℝ := fun s =>
    a₁ * Real.exp (-k₁ * s) * r s + (a₂ + ε) * Real.exp (-k₂ * s) * Real.sqrt (r s)
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope (fun s => H s - r s)
    (fun s => H' s - r' s) ht₀_pos
    (fun s hs =>
      ((hH_deriv s ⟨hs.1, hs.2.trans ht₀_mem.1.2⟩).sub
        (hr_deriv s ⟨hs.1, hs.2.trans ht₀_mem.1.2⟩)).continuousAt.continuousWithinAt)
    (fun s hs =>
      (hH_deriv s ⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩).sub
        (hr_deriv s ⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩))
  have hc_lt : H c < r c := by
    by_contra hge
    push Not at hge
    have hc_in : c ∈ S := ⟨⟨hc_mem.1.le, hc_mem.2.le.trans ht₀_mem.1.2⟩, hge⟩
    exact not_lt_of_ge (csInf_le hS_bdd hc_in) hc_mem.2
  have hslope_pos : 0 < H' c - r' c := by
    rw [hc_slope, ht₀_eq, sub_self, zero_sub, sub_zero]
    have hpos : 0 < -(H 0 - r 0) := by linarith
    exact div_pos hpos ht₀_pos
  have hsqrt_le : Real.sqrt (H c) ≤ Real.sqrt (r c) := Real.sqrt_le_sqrt hc_lt.le
  have hc_Icc : c ∈ Set.Icc 0 t := ⟨hc_mem.1.le, hc_mem.2.le.trans ht₀_mem.1.2⟩
  have hineq_c := hH_ineq c hc_Icc
  have h1 : a₁ * Real.exp (-k₁ * c) * H c ≤ a₁ * Real.exp (-k₁ * c) * r c :=
    mul_le_mul_of_nonneg_left hc_lt.le (mul_nonneg ha₁ (Real.exp_nonneg _))
  have h2 : a₂ * Real.exp (-k₂ * c) * Real.sqrt (H c) ≤
      a₂ * Real.exp (-k₂ * c) * Real.sqrt (r c) :=
    mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg ha₂ (Real.exp_nonneg _))
  have h3 : 0 < ε * Real.exp (-k₂ * c) * Real.sqrt (r c) :=
    mul_pos (mul_pos hε (Real.exp_pos _)) (Real.sqrt_pos.mpr (hr_pos c hc_Icc))
  dsimp [r'] at hslope_pos
  linarith

private lemma continuous_comparisonSol_eps (a₂ r₀ J_int E_val D_val : ℝ) :
    Continuous (fun ε : ℝ =>
      (((a₂ + ε) / 2) * J_int + Real.sqrt (r₀ + ε) * E_val) ^ 2 / D_val) :=
  (((((continuous_const.add continuous_id).div_const 2).mul continuous_const).add
    (((continuous_const.add continuous_id).sqrt).mul continuous_const)).pow 2).div_const D_val

private lemma energy_le_comparisonSol_eps {H H' : ℝ → ℝ} {a₁ a₂ k₁ k₂ r₀ ε T : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hk₁ : 0 < k₁) (hr₀ : 0 < r₀) (hε : 0 < ε)
    (hH_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt H (H' s) s)
    (hH_ineq : ∀ s ∈ Set.Icc 0 T,
      H' s ≤ a₁ * Real.exp (-k₁ * s) * H s + a₂ * Real.exp (-k₂ * s) * Real.sqrt (H s))
    (hH0 : H 0 ≤ r₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    H t ≤ comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) t := by
  have hrε_zero : comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) 0 = r₀ + ε :=
    comparisonSol_zero (by linarith) a₁ (a₂ + ε) k₁ k₂
  have hr_pos : ∀ s ∈ Set.Icc 0 t, 0 < comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) s :=
    fun s hs =>
      sq_pos_of_pos (comparisonSqrtSol_pos (by linarith) (Real.sqrt_pos.mpr (by linarith)) hs.1)
  have hr_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt (comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε))
      (a₁ * Real.exp (-k₁ * s) * comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) s +
        (a₂ + ε) * Real.exp (-k₂ * s) *
          Real.sqrt (comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) s)) s := fun s hs =>
    hasDerivAt_comparisonSol (by linarith) hk₁.ne' (by linarith) hs.1
  exact strict_ode_comparison_core ha₁ ha₂ hε hr_pos hr_deriv
    (fun s hs => hH_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => hH_ineq s ⟨hs.1, hs.2.trans ht.2⟩)
    (by linarith [hrε_zero]) ht.1

private lemma continuous_comparisonSol_eps_fn (a₁ a₂ k₁ k₂ r₀ t : ℝ) :
    Continuous (fun ε : ℝ => comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) t) := by
  obtain ⟨J_int, hJ⟩ : ∃ J : ℝ, J = ∫ s in (0 : ℝ)..t,
      Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s) := ⟨_, rfl⟩
  obtain ⟨E_val, hE⟩ : ∃ E : ℝ, E = Real.exp (a₁ / (2 * k₁)) := ⟨_, rfl⟩
  obtain ⟨D_val, hD⟩ : ∃ D : ℝ,
      D = (Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * t))) ^ 2 := ⟨_, rfl⟩
  have hformula : ∀ ε : ℝ,
      comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) t =
        (((a₂ + ε) / 2) * J_int + Real.sqrt (r₀ + ε) * E_val) ^ 2 / D_val := by
    intro ε
    rw [comparisonSol_def, comparisonSqrtSol_def]
    have heq :
        (fun s => ((a₂ + ε) / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) *
          Real.exp (-k₂ * s)) =
        (fun s => ((a₂ + ε) / 2) *
          (Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s))) := by
      ext s; ring
    have hint_factor :
        (∫ s in (0 : ℝ)..t,
          ((a₂ + ε) / 2) * Real.exp ((a₁ / (2 * k₁)) * Real.exp (-k₁ * s)) * Real.exp (-k₂ * s)) =
        ((a₂ + ε) / 2) * J_int := by
      rw [heq, intervalIntegral.integral_const_mul, ← hJ]
    rw [hint_factor, ← hE, div_pow, ← hD]
  have hfun : (fun ε : ℝ => comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) t) =
      fun ε : ℝ => (((a₂ + ε) / 2) * J_int + Real.sqrt (r₀ + ε) * E_val) ^ 2 / D_val :=
    funext hformula
  rw [hfun]
  exact continuous_comparisonSol_eps a₂ r₀ J_int E_val D_val

/-- Finite-interval differential comparison theorem for `\eqref{dot_r}` on `[0, T]`. -/
theorem energy_le_comparisonSol_Icc {H H' : ℝ → ℝ} {a₁ a₂ k₁ k₂ r₀ T : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hk₁ : 0 < k₁) (hr₀ : 0 < r₀)
    (hH_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt H (H' s) s)
    (hH_ineq : ∀ s ∈ Set.Icc 0 T,
      H' s ≤ a₁ * Real.exp (-k₁ * s) * H s + a₂ * Real.exp (-k₂ * s) * Real.sqrt (H s))
    (hH0 : H 0 ≤ r₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    H t ≤ comparisonSol a₁ a₂ k₁ k₂ r₀ t := by
  have htend : Tendsto (fun ε : ℝ => comparisonSol a₁ (a₂ + ε) k₁ k₂ (r₀ + ε) t)
      (𝓝[>] 0) (𝓝 (comparisonSol a₁ a₂ k₁ k₂ r₀ t)) := by
    have h0 : comparisonSol a₁ (a₂ + 0) k₁ k₂ (r₀ + 0) t = comparisonSol a₁ a₂ k₁ k₂ r₀ t := by
      rw [add_zero, add_zero]
    rw [← h0]
    exact (continuous_comparisonSol_eps_fn a₁ a₂ k₁ k₂ r₀ t).continuousAt.continuousWithinAt
  exact ge_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) =>
      energy_le_comparisonSol_eps ha₁ ha₂ hk₁ hr₀ hε hH_deriv hH_ineq hH0 ht)

/-- Differential comparison theorem for `\eqref{dot_r}`: if `H(t)` satisfies
`Ḣ(t) ≤ a₁ e^{-k₁ t} H(t) + a₂ e^{-k₂ t} √(H(t))` for all `t ≥ 0` with `a₁, a₂ ≥ 0` and
`H(0) ≤ r₀` (`r₀ > 0`), then `H(t) ≤ comparisonSol a₁ a₂ k₁ k₂ r₀ t` for all `t ≥ 0`. -/
theorem energy_le_comparisonSol {H H' : ℝ → ℝ} {a₁ a₂ k₁ k₂ r₀ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hk₁ : 0 < k₁) (hr₀ : 0 < r₀)
    (hH_deriv : ∀ t ≥ 0, HasDerivAt H (H' t) t)
    (hH_ineq : ∀ t ≥ 0,
      H' t ≤ a₁ * Real.exp (-k₁ * t) * H t + a₂ * Real.exp (-k₂ * t) * Real.sqrt (H t))
    (hH0 : H 0 ≤ r₀) (t : ℝ) (ht : 0 ≤ t) :
    H t ≤ comparisonSol a₁ a₂ k₁ k₂ r₀ t :=
  energy_le_comparisonSol_Icc ha₁ ha₂ hk₁ hr₀
    (fun s hs => hH_deriv s hs.1) (fun s hs => hH_ineq s hs.1) hH0 ⟨ht, le_rfl⟩

end ComparisonODE

end Papers.arxiv_2109_06724
