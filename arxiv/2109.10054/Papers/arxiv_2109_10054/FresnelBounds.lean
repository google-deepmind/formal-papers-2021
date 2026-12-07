module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, "Near-Field
   Wideband Beamforming for Extremely Large Antenna Arrays", arXiv:2109.10054 (v4),
   https://arxiv.org/abs/2109.10054. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10054.EffectiveRayleighDistance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Fresnel Gain Analysis, Unconditional Effective Rayleigh Root, and Errata Counterexamples

This module establishes the analytical properties of the Fresnel integral function `fresnelGain`
($G(\beta) = \frac{1}{\beta} \left|\int_0^\beta e^{-j \frac{1}{2} \pi t^2}\,dt\right|$) under
standard Lean axioms: continuity on $[0, \infty)$, the $O(1/\beta)$ asymptotic decay bound via
integration by parts, unconditional existence of the largest threshold root $\beta_\Delta$ for
every $\Delta \in (0, 1)$, joint non-vacuity of Lemma 3 on the Table I THz ELAA configuration, a
Cornu-spiral counterexample showing that `fresnelGain` is not globally antitone (refuting Lemma 3
for arbitrary roots without the tail-dominance condition), and counterexamples to three additional
compiled formula and monotonicity discrepancies in `arXiv:2109.10054v4`.

## Main declarations

* `Papers.arxiv_2109_10054.continuousOn_fresnelGain`: Continuity of $G(\beta)$ on $[0, \infty)$.
* `Papers.arxiv_2109_10054.fresnelGain_le_of_one_le`,
  `Papers.arxiv_2109_10054.tendsto_fresnelGain_atTop`:
  Asymptotic decay bound $G(\beta) \le \frac{1 + 2 / \pi}{\beta}$ for $\beta \ge 1$ and
  $\lim_{\beta \to +\infty} G(\beta) = 0$.
* `Papers.arxiv_2109_10054.exists_effectiveRayleighRoot`,
  `Papers.arxiv_2109_10054.lemma3_effectiveRayleighDistance_exists`,
  `Papers.arxiv_2109_10054.lemma3_table1_joint_nonvacuity`:
  Unconditional existence of the largest root $\beta_\Delta > 0$ of $G(\beta_\Delta) = 1 - \Delta$
  satisfying $\forall \beta \ge \beta_\Delta,\, G(\beta) \le G(\beta_\Delta)$ for every
  $\Delta \in (0, 1)$, yielding the unconditional Lemma 3 effective Rayleigh distance guarantee and
  joint non-vacuity at $\Delta = 5\%$ on the Table I system.
* `Papers.arxiv_2109_10054.errata_lemma3_fresnelGain_not_antitone`,
  `Papers.arxiv_2109_10054.errata_lemma3_root_without_hmono_fails`:
  Counterexamples proving $G(2) < G(\sqrt{5})$ and that taking the root $\beta_\Delta = 2$ at
  $\Delta = 1 - G(2) \in (0, 1)$ violates $1 - G(\beta(r, \theta)) \ge \Delta$ on
  $(0, R_{\mathrm{eff}}]$.
* `Papers.arxiv_2109_10054.errata_relFreqOffset_factor_two`,
  `Papers.arxiv_2109_10054.errata_subarray_rayleigh_lambda_sq`,
  `Papers.arxiv_2109_10054.errata_geometryLoss_strictly_increasing_on_nonneg`:
  Counterexample theorems for the compiled discrepancies at lines 832, 1473, and 1495–1497 of
  `THz_NF_BF_maintext_single.tex` (`arXiv:2109.10054v4`).

## Source correspondence

* `THz_NF_BF_maintext_single.tex`, Section IV (lines 1335–1435,
  Lemma 3): `continuousOn_fresnelGain`, `tendsto_fresnelGain_atTop`,
  `exists_effectiveRayleighRoot`, `lemma3_effectiveRayleighDistance_exists`,
  `lemma3_table1_joint_nonvacuity`, `errata_lemma3_fresnelGain_not_antitone`,
  `errata_lemma3_root_without_hmono_fails`.
* `THz_NF_BF_maintext_single.tex`, Section III-B (line 832):
  `errata_relFreqOffset_factor_two`.
* `THz_NF_BF_maintext_single.tex`, Section IV-A (lines 1470–1473
  and 1495–1497): `errata_subarray_rayleigh_lambda_sq`,
  `errata_geometryLoss_strictly_increasing_on_nonneg`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of all compiled source
discrepancies verified by the counterexample theorems in this module.
-/

public section

namespace Papers.arxiv_2109_10054

open Filter MeasureTheory Set
open scoped Topology

/-! ### Continuity and Asymptotic Decay of `fresnelGain` -/

private noncomputable def fresnelIntegrand (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ))

private noncomputable def fresnelPrimitive (β : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..β, fresnelIntegrand t

private theorem continuous_fresnelIntegrand : Continuous fresnelIntegrand := by
  unfold fresnelIntegrand
  fun_prop

private theorem norm_fresnelIntegrand (t : ℝ) : ‖fresnelIntegrand t‖ = 1 := by
  unfold fresnelIntegrand
  have h :
      -Complex.I * (((1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ) =
        ((-(1 / 2 : ℝ) * Real.pi * t ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem hasDerivAt_fresnelPrimitive (x : ℝ) :
    HasDerivAt fresnelPrimitive (fresnelIntegrand x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_fresnelIntegrand.intervalIntegrable 0 x)
    (continuous_fresnelIntegrand.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_fresnelIntegrand.continuousAt

private theorem continuous_fresnelPrimitive : Continuous fresnelPrimitive :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_fresnelPrimitive x).continuousAt

private theorem fresnelPrimitive_zero : fresnelPrimitive 0 = 0 := by
  unfold fresnelPrimitive
  exact intervalIntegral.integral_same

private theorem fresnelIntegrand_zero : fresnelIntegrand 0 = 1 := by
  unfold fresnelIntegrand
  simp

private theorem fresnelGain_eq_norm_primitive_div {β : ℝ} (hβ : β ≠ 0) :
    fresnelGain β = ‖fresnelPrimitive β‖ / β :=
  fresnelGain_of_ne_zero hβ

/-- Continuity of the Fresnel integral function $G(\beta)$ on $[0, \infty)$. -/
theorem continuousOn_fresnelGain : ContinuousOn fresnelGain (Ici (0 : ℝ)) := by
  intro β hβ
  rcases eq_or_lt_of_le (mem_Ici.mp hβ) with rfl | hβ_pos
  · rw [ContinuousWithinAt, fresnelGain_zero]
    have hnorm :
        Tendsto (fun x : ℝ ↦ ‖x⁻¹ • fresnelPrimitive x‖) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_fresnelPrimitive 0)).norm
      have hcongr :
          ∀ x : ℝ, ‖slope fresnelPrimitive 0 x‖ = ‖x⁻¹ • fresnelPrimitive x‖ := by
        intro x
        rw [slope_def_module, sub_zero, fresnelPrimitive_zero, sub_zero]
      simp_rw [hcongr, fresnelIntegrand_zero, norm_one] at hd
      exact hd
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
    have hright : Tendsto fresnelGain (𝓝[>] 0) (𝓝 1) := by
      refine (hnorm.mono_left hnhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < x := hx
      rw [fresnelGain_eq_norm_primitive_div (ne_of_gt hx_pos), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hx_pos)), inv_mul_eq_div]
    have hzero : Tendsto fresnelGain (𝓝[{(0 : ℝ)}] 0) (𝓝 1) := by
      rw [nhdsWithin_singleton, tendsto_pure_left]
      intro s hs
      simpa [fresnelGain_zero] using mem_of_mem_nhds hs
    have hunion : Ici (0 : ℝ) = {0} ∪ Ioi (0 : ℝ) := by
      ext x
      simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [hunion, nhdsWithin_union, tendsto_sup]
    exact ⟨hzero, hright⟩
  · have hcont_at : ContinuousAt (fun x : ℝ ↦ ‖fresnelPrimitive x‖ / x) β :=
      (continuous_fresnelPrimitive.norm.continuousAt).div continuousAt_id (ne_of_gt hβ_pos)
    have heq : fresnelGain =ᶠ[𝓝 β] (fun x : ℝ ↦ ‖fresnelPrimitive x‖ / x) := by
      filter_upwards [Ioi_mem_nhds hβ_pos] with x hx
      exact fresnelGain_eq_norm_primitive_div (ne_of_gt hx)
    exact (hcont_at.congr heq.symm).continuousWithinAt

private theorem hasDerivAt_fresnel_ibp {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ (Complex.I / ((Real.pi * s : ℝ) : ℂ)) * fresnelIntegrand s)
      (fresnelIntegrand t -
        (Complex.I / ((Real.pi * t ^ 2 : ℝ) : ℂ)) * fresnelIntegrand t) t := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hpit_real_ne : Real.pi * t ≠ 0 := mul_ne_zero (ne_of_gt Real.pi_pos) ht
  have hdenom_real :
      HasDerivAt (fun s : ℝ ↦ (Real.pi * s)⁻¹) (-(Real.pi / (Real.pi * t) ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    exact (h1.inv hpit_real_ne).congr_deriv (neg_div _ _)
  have hu :
      HasDerivAt (fun s : ℝ ↦ Complex.I / ((Real.pi * s : ℝ) : ℂ))
        (Complex.I * ((-(Real.pi / (Real.pi * t) ^ 2) : ℝ) : ℂ)) t := by
    have h := hdenom_real.ofReal_comp.const_mul Complex.I
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [div_eq_mul_inv, Complex.ofReal_inv]
  have harg :
      HasDerivAt (fun s : ℝ ↦ -Complex.I * (((1 / 2 : ℝ) * Real.pi * s ^ 2 : ℝ) : ℂ))
        (-Complex.I * ((Real.pi * t : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.pi * s ^ 2) (Real.pi * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * Real.pi)
      refine hp.congr_deriv ?_
      ring
    exact h1.ofReal_comp.const_mul (-Complex.I)
  have hv :
      HasDerivAt fresnelIntegrand
        (fresnelIntegrand t * (-Complex.I * ((Real.pi * t : ℝ) : ℂ))) t := by
    change HasDerivAt
      (fun s : ℝ ↦ Complex.exp (-Complex.I * (((1 / 2 : ℝ) * Real.pi * s ^ 2 : ℝ) : ℂ))) _ t
    exact harg.cexp
  refine (hu.mul hv).congr_deriv ?_
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  field_simp [hpi_ne, ht_ne]
  linear_combination -(fresnelIntegrand t * (Real.pi : ℂ) * (t : ℂ) ^ 2) * hI2

/-- Asymptotic $O(1/\beta)$ decay bound for the Fresnel integral function: for every $\beta \ge 1$,
$G(\beta) \le \frac{1 + 2 / \pi}{\beta}$. -/
theorem fresnelGain_le_of_one_le {β : ℝ} (hβ : 1 ≤ β) :
    fresnelGain β ≤ (1 + 2 / Real.pi) / β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  rw [fresnelGain_eq_norm_primitive_div (ne_of_gt hβ_pos)]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hβ_pos)
  have hsplit :
      fresnelPrimitive β =
        (∫ t in (0 : ℝ)..(1 : ℝ), fresnelIntegrand t) +
          (∫ t in (1 : ℝ)..β, fresnelIntegrand t) := by
    unfold fresnelPrimitive
    exact (intervalIntegral.integral_add_adjacent_intervals
      (continuous_fresnelIntegrand.intervalIntegrable 0 1)
      (continuous_fresnelIntegrand.intervalIntegrable 1 β)).symm
  have h01 : ‖∫ t in (0 : ℝ)..(1 : ℝ), fresnelIntegrand t‖ ≤ 1 := by
    calc ‖∫ t in (0 : ℝ)..(1 : ℝ), fresnelIntegrand t‖
        ≤ ∫ t in (0 : ℝ)..(1 : ℝ), ‖fresnelIntegrand t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ _t in (0 : ℝ)..(1 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_congr fun t _ ↦ norm_fresnelIntegrand t
      _ = 1 := by simp
  have h1β : ‖∫ t in (1 : ℝ)..β, fresnelIntegrand t‖ ≤ 2 / Real.pi := by
    let F : ℝ → ℂ := fun s ↦ (Complex.I / ((Real.pi * s : ℝ) : ℂ)) * fresnelIntegrand s
    let R : ℝ → ℂ := fun s ↦ (Complex.I / ((Real.pi * s ^ 2 : ℝ) : ℂ)) * fresnelIntegrand s
    have hmem_pos : ∀ t ∈ uIcc (1 : ℝ) β, 0 < t := by
      intro t ht
      rw [uIcc_of_le hβ] at ht
      linarith [ht.1]
    have hR_cont : ContinuousOn R (uIcc (1 : ℝ) β) := by
      intro t ht
      have ht_ne : ((Real.pi * t ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by have := hmem_pos t ht; positivity)
      have h1 : ContinuousAt (fun s : ℝ ↦ ((Real.pi * s ^ 2 : ℝ) : ℂ)) t := by fun_prop
      exact (((continuousAt_const.div h1 ht_ne).mul
        continuous_fresnelIntegrand.continuousAt)).continuousWithinAt
    have hR_int : IntervalIntegrable R volume 1 β :=
      hR_cont.intervalIntegrable
    have hdiff_int : IntervalIntegrable (fun t ↦ fresnelIntegrand t - R t) volume 1 β :=
      (continuous_fresnelIntegrand.intervalIntegrable 1 β).sub hR_int
    have hftc :
        ∫ t in (1 : ℝ)..β, (fresnelIntegrand t - R t) = F β - F 1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_fresnel_ibp (ne_of_gt (hmem_pos t ht))) hdiff_int
    have hibp : ∫ t in (1 : ℝ)..β, fresnelIntegrand t = (F β - F 1) + ∫ t in (1 : ℝ)..β, R t := by
      have hsub := intervalIntegral.integral_sub
        (continuous_fresnelIntegrand.intervalIntegrable 1 β) hR_int
      rw [hftc] at hsub
      exact eq_add_of_sub_eq hsub.symm
    have hF_norm : ∀ s : ℝ, 0 < s → ‖F s‖ = 1 / (Real.pi * s) := by
      intro s hs
      dsimp [F]
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_fresnelIntegrand, mul_one]
    have hR_norm : ∀ t ∈ Icc (1 : ℝ) β, ‖R t‖ = 1 / (Real.pi * t ^ 2) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      dsimp [R]
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_fresnelIntegrand, mul_one]
    have hinv_int :
        ∫ t in (1 : ℝ)..β, (1 / (Real.pi * t ^ 2)) = (1 - 1 / β) / Real.pi := by
      have hderiv_inv :
          ∀ t ∈ uIcc (1 : ℝ) β,
            HasDerivAt (fun s : ℝ ↦ -(1 / (Real.pi * s))) (1 / (Real.pi * t ^ 2)) t := by
        intro t ht
        have ht_pos : 0 < t := hmem_pos t ht
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
          simpa using (hasDerivAt_id t).const_mul Real.pi
        have h2 := (hasDerivAt_const t (1 : ℝ)).div h1 (mul_ne_zero hpi_ne ht_ne)
        refine h2.neg.congr_deriv ?_
        field_simp [hpi_ne, ht_ne]
        ring
      have hcont_inv : ContinuousOn (fun s : ℝ ↦ 1 / (Real.pi * s ^ 2)) (uIcc (1 : ℝ) β) := by
        intro t ht
        have ht_pos : 0 < t := hmem_pos t ht
        exact (continuousAt_const.div (by fun_prop) (by positivity)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hcont_inv.intervalIntegrable]
      field_simp [hpi_ne, ne_of_gt hβ_pos]
      ring
    have hR_bound : ‖∫ t in (1 : ℝ)..β, R t‖ ≤ (1 - 1 / β) / Real.pi := by
      calc ‖∫ t in (1 : ℝ)..β, R t‖
          ≤ ∫ t in (1 : ℝ)..β, ‖R t‖ := intervalIntegral.norm_integral_le_integral_norm hβ
        _ = ∫ t in (1 : ℝ)..β, (1 / (Real.pi * t ^ 2)) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [uIcc_of_le hβ] at ht
            exact hR_norm t ht
        _ = (1 - 1 / β) / Real.pi := hinv_int
    rw [hibp]
    calc ‖(F β - F 1) + ∫ t in (1 : ℝ)..β, R t‖
        ≤ ‖F β - F 1‖ + ‖∫ t in (1 : ℝ)..β, R t‖ := norm_add_le _ _
      _ ≤ (‖F β‖ + ‖F 1‖) + (1 - 1 / β) / Real.pi :=
          add_le_add (norm_sub_le _ _) hR_bound
      _ = (1 / (Real.pi * β) + 1 / (Real.pi * 1)) + (1 - 1 / β) / Real.pi := by
          rw [hF_norm β hβ_pos, hF_norm 1 zero_lt_one]
      _ = 2 / Real.pi := by
          field_simp [hpi_ne, ne_of_gt hβ_pos]
          ring
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (add_le_add h01 h1β)

/-- Asymptotic vanishing of the Fresnel integral function:
$\lim_{\beta \to +\infty} G(\beta) = 0$. -/
theorem tendsto_fresnelGain_atTop : Tendsto fresnelGain atTop (𝓝 (0 : ℝ)) := by
  have hupper : Tendsto (fun β : ℝ ↦ (1 + 2 / Real.pi) / β) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_const_nhds (x := 1 + 2 / Real.pi)).mul tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    exact fresnelGain_nonneg hβ
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    exact fresnelGain_le_of_one_le hβ

/-! ### Unconditional Existence of the Largest Effective Rayleigh Root and Joint Non-Vacuity -/

/-- Unconditional existence of the largest threshold root for every $\Delta \in (0, 1)$: there
exists $\beta_\Delta > 0$ such that $G(\beta_\Delta) = 1 - \Delta$ and
$G(\beta) \le G(\beta_\Delta)$ for all $\beta \ge \beta_\Delta$. -/
theorem exists_effectiveRayleighRoot {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ β_Δ : ℝ,
      0 < β_Δ ∧
        fresnelGain β_Δ = 1 - Δ ∧
          ∀ β : ℝ, β_Δ ≤ β → fresnelGain β ≤ fresnelGain β_Δ := by
  set S : Set ℝ := {β : ℝ | 0 ≤ β ∧ 1 - Δ ≤ fresnelGain β}
  have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, by rw [fresnelGain_zero]; linarith⟩
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have h1sub_pos : 0 < 1 - Δ := by linarith
  have hS_bdd : BddAbove S := by
    have hev := (tendsto_order.mp tendsto_fresnelGain_atTop).2 (1 - Δ) h1sub_pos
    rcases eventually_atTop.mp hev with ⟨M, hM⟩
    refine ⟨max M 0, fun β hβ ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hlt := hM β (le_of_lt (lt_of_le_of_lt (le_max_left M 0) hgt))
    linarith [hβ.2]
  have hS_closed : IsClosed S := by
    have hpre :
        S = Ici (0 : ℝ) ∩ (fresnelGain ⁻¹' Ici (1 - Δ)) := by
      ext β
      simp [S, mem_Ici]
    rw [hpre]
    exact continuousOn_fresnelGain.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  set β_Δ : ℝ := sSup S
  have hβ_mem : β_Δ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hβ_pos : 0 < β_Δ := by
    have hcont0 : Tendsto fresnelGain (𝓝[Ici (0 : ℝ)] 0) (𝓝 1) := by
      have h := continuousOn_fresnelGain 0 (le_rfl : (0 : ℝ) ≤ 0)
      rwa [ContinuousWithinAt, fresnelGain_zero] at h
    have hev : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] (0 : ℝ), 1 - Δ < fresnelGain x :=
      (tendsto_order.mp hcont0).1 (1 - Δ) (by linarith)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε_pos, hε⟩
    have hhalf_pos : 0 < ε / 2 := half_pos hε_pos
    have hhalf_mem : ε / 2 ∈ S := by
      refine ⟨le_of_lt hhalf_pos, le_of_lt ?_⟩
      refine hε ?_ (le_of_lt hhalf_pos)
      rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
      linarith
    exact lt_of_lt_of_le hhalf_pos (le_csSup hS_bdd hhalf_mem)
  have hgt_lt : ∀ β : ℝ, β_Δ < β → fresnelGain β < 1 - Δ := by
    intro β hlt
    by_contra hge
    push Not at hge
    have hmem : β ∈ S := ⟨le_of_lt (lt_trans hβ_pos hlt), hge⟩
    exact not_le_of_gt hlt (le_csSup hS_bdd hmem)
  have hle_target : fresnelGain β_Δ ≤ 1 - Δ := by
    have hcont_β : Tendsto fresnelGain (𝓝[>] β_Δ) (𝓝 (fresnelGain β_Δ)) := by
      have hsub : 𝓝[>] β_Δ ≤ 𝓝[Ici (0 : ℝ)] β_Δ :=
        nhdsWithin_mono β_Δ fun _ hx ↦ le_of_lt (lt_trans hβ_pos hx)
      exact (continuousOn_fresnelGain β_Δ (le_of_lt hβ_pos)).mono_left hsub
    exact le_of_tendsto hcont_β (by
      filter_upwards [self_mem_nhdsWithin] with β hβ
      exact le_of_lt (hgt_lt β hβ))
  have hroot : fresnelGain β_Δ = 1 - Δ := le_antisymm hle_target hβ_mem.2
  refine ⟨β_Δ, hβ_pos, hroot, fun β hle ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · rw [hroot]
    exact le_of_lt (hgt_lt β hlt)

/-- Unconditional form of Lemma 3 without any external monotonicity assumption: for every gain-loss
threshold $\Delta \in (0, 1)$ and every physical configuration ($D > 0$, $\cos\theta > 0$,
$\lambda_c > 0$), there exists a positive threshold root $\beta_\Delta > 0$ solving
$G(\beta_\Delta) = 1 - \Delta$ such that the effective Rayleigh distance
$R_{\mathrm{eff}} = \frac{1}{4 \beta_\Delta^2} \cos^2\theta \frac{2 D^2}{\lambda_c}$ satisfies
$1 - G(\beta(R_{\mathrm{eff}}, \theta)) = \Delta$ at the boundary and
$1 - G(\beta(r, \theta)) \ge \Delta$ for all $0 < r \le R_{\mathrm{eff}}$. -/
theorem lemma3_effectiveRayleighDistance_exists {Δ θ D lam_c : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hD : 0 < D) (hcos : 0 < Real.cos θ) (hlam : 0 < lam_c) :
    ∃ β_Δ : ℝ,
      0 < β_Δ ∧
        fresnelGain β_Δ = 1 - Δ ∧
          (∀ β : ℝ, β_Δ ≤ β → fresnelGain β ≤ fresnelGain β_Δ) ∧
            1 - fresnelGain (fresnelBeta D θ lam_c (effectiveRayleighDistance β_Δ θ D lam_c)) =
              Δ ∧
              ∀ r : ℝ,
                0 < r →
                  r ≤ effectiveRayleighDistance β_Δ θ D lam_c →
                    Δ ≤ 1 - fresnelGain (fresnelBeta D θ lam_c r) := by
  rcases exists_effectiveRayleighRoot hΔ0 hΔ1 with ⟨β_Δ, hβ, hroot, hmono⟩
  have hL3 := lemma3_effectiveRayleighDistance hβ hD hcos hlam hroot hmono
  exact ⟨β_Δ, hβ, hroot, hmono, hL3.1, hL3.2⟩

/-- Joint non-vacuity of all hypotheses of `lemma3_effectiveRayleighDistance` on the paper's
Table I THz ELAA system ($N = 256$, $f_c = 100\text{ GHz}$, $\lambda_c = 3\text{ mm}$,
$D = 0.384\text{ m}$, $\theta = 0$, $\Delta = 5\% = 0.05$). -/
theorem lemma3_table1_joint_nonvacuity :
    let D : ℝ := approxAperture 256 (antennaSpacing (3e-3 : ℝ))
    let lam_c : ℝ := 3e-3
    let θ : ℝ := 0
    let Δ : ℝ := 5 / 100
    ∃ β_Δ : ℝ,
      0 < β_Δ ∧
        0 < D ∧
          0 < Real.cos θ ∧
            0 < lam_c ∧
              fresnelGain β_Δ = 1 - Δ ∧
                (∀ β : ℝ, β_Δ ≤ β → fresnelGain β ≤ fresnelGain β_Δ) ∧
                  1 -
                    fresnelGain
                      (fresnelBeta D θ lam_c (effectiveRayleighDistance β_Δ θ D lam_c)) = Δ ∧
                    ∀ r : ℝ,
                      0 < r →
                        r ≤ effectiveRayleighDistance β_Δ θ D lam_c →
                          Δ ≤ 1 - fresnelGain (fresnelBeta D θ lam_c r) := by
  dsimp only
  have hD : 0 < approxAperture 256 (antennaSpacing (3e-3 : ℝ)) := by
    rw [approxAperture_def, antennaSpacing_def]
    norm_num
  have hcos : 0 < Real.cos (0 : ℝ) := by norm_num
  have hlam : (0 : ℝ) < (3e-3 : ℝ) := by norm_num
  rcases lemma3_effectiveRayleighDistance_exists (by norm_num : (0 : ℝ) < 5 / 100)
    (by norm_num : (5 / 100 : ℝ) < 1) hD hcos hlam with
    ⟨β_Δ, hβ, hroot, hmono, hbd, hall⟩
  exact ⟨β_Δ, hβ, hD, hcos, hlam, hroot, hmono, hbd, hall⟩

/-! ### Cornu-Spiral Non-Monotonicity Counterexample to Lemma 3 Without Tail Dominance -/

private noncomputable def fresnelC (b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..b, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)

private noncomputable def fresnelS (b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..b, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)

private theorem norm_fresnelPrimitive_sq (b : ℝ) :
    ‖fresnelPrimitive b‖ ^ 2 = fresnelC b ^ 2 + fresnelS b ^ 2 := by
  unfold fresnelPrimitive fresnelIntegrand fresnelC fresnelS
  set a : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.pi * t ^ 2
  have ha_cont : Continuous a := by fun_prop
  have hcos_int : IntervalIntegrable (fun t : ℝ ↦ (Real.cos (a t) : ℂ)) volume 0 b :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp ha_cont)).intervalIntegrable 0 b
  have hsin_int : IntervalIntegrable (fun t : ℝ ↦ (Real.sin (a t) : ℂ) * Complex.I) volume 0 b :=
    ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp ha_cont)).mul
      continuous_const).intervalIntegrable 0 b
  have hexp :
      ∀ t : ℝ,
        Complex.exp (-Complex.I * ((a t : ℝ) : ℂ)) =
          (Real.cos (a t) : ℂ) - (Real.sin (a t) : ℂ) * Complex.I := by
    intro t
    have hrew : -Complex.I * ((a t : ℝ) : ℂ) = ((-a t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hrew, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hint :
      ∫ t in (0 : ℝ)..b, Complex.exp (-Complex.I * ((a t : ℝ) : ℂ)) =
        ((∫ t in (0 : ℝ)..b, Real.cos (a t) : ℝ) : ℂ) -
          ((∫ t in (0 : ℝ)..b, Real.sin (a t) : ℝ) : ℂ) * Complex.I := by
    simp only [hexp]
    rw [intervalIntegral.integral_sub hcos_int hsin_int, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  rw [hint, Complex.sq_norm, Complex.normSq_apply]
  simp [sq, a]

private theorem integral_cos_phase_ge {a b : ℝ} (hab : a ≤ b) (hb : 0 < b)
    (hcos : ∀ t ∈ Icc a b, 0 ≤ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) :
    (Real.sin ((1 / 2 : ℝ) * Real.pi * b ^ 2) - Real.sin ((1 / 2 : ℝ) * Real.pi * a ^ 2)) /
        (Real.pi * b) ≤
      ∫ t in a..b, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hderiv :
      ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.sin ((1 / 2 : ℝ) * Real.pi * x ^ 2) / (Real.pi * b))
          ((t / b) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.pi * x ^ 2) (Real.pi * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * Real.pi)).congr_deriv ?_
      ring
    refine (h1.sin.div_const (Real.pi * b)).congr_deriv ?_
    field_simp [ne_of_gt hpi_pos, ne_of_gt hb]
  have hint1 :
      IntervalIntegrable (fun t : ℝ ↦ (t / b) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2))
        volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have heval :
      ∫ t in a..b, (t / b) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
        (Real.sin ((1 / 2 : ℝ) * Real.pi * b ^ 2) - Real.sin ((1 / 2 : ℝ) * Real.pi * a ^ 2)) /
          (Real.pi * b) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1, sub_div]
  rw [← heval]
  refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦ ?_
  have hle : t / b ≤ 1 := (div_le_one hb).mpr ht.2
  have := mul_le_mul_of_nonneg_right hle (hcos t ht)
  simpa using this

private theorem integral_cos_phase_le_of_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcos : ∀ t ∈ Icc a b, 0 ≤ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) :
    ∫ t in a..b, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤
      (Real.sin ((1 / 2 : ℝ) * Real.pi * b ^ 2) - Real.sin ((1 / 2 : ℝ) * Real.pi * a ^ 2)) /
        (Real.pi * a) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hderiv :
      ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.sin ((1 / 2 : ℝ) * Real.pi * x ^ 2) / (Real.pi * a))
          ((t / a) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.pi * x ^ 2) (Real.pi * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * Real.pi)).congr_deriv ?_
      ring
    refine (h1.sin.div_const (Real.pi * a)).congr_deriv ?_
    field_simp [ne_of_gt hpi_pos, ne_of_gt ha]
  have hint1 :
      IntervalIntegrable (fun t : ℝ ↦ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ (t / a) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2))
        volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
  have heval :
      ∫ t in a..b, (t / a) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
        (Real.sin ((1 / 2 : ℝ) * Real.pi * b ^ 2) - Real.sin ((1 / 2 : ℝ) * Real.pi * a ^ 2)) /
          (Real.pi * a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2, sub_div]
  rw [← heval]
  refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦ ?_
  have hge : 1 ≤ t / a := (one_le_div ha).mpr ht.1
  have := mul_le_mul_of_nonneg_right hge (hcos t ht)
  simpa using this

private theorem integral_cos_phase_ge_of_nonpos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcos : ∀ t ∈ Icc a b, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤ 0) :
    (Real.sin ((1 / 2 : ℝ) * Real.pi * b ^ 2) - Real.sin ((1 / 2 : ℝ) * Real.pi * a ^ 2)) /
        (Real.pi * a) ≤
      ∫ t in a..b, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hderiv :
      ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.sin ((1 / 2 : ℝ) * Real.pi * x ^ 2) / (Real.pi * a))
          ((t / a) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.pi * x ^ 2) (Real.pi * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * Real.pi)).congr_deriv ?_
      ring
    refine (h1.sin.div_const (Real.pi * a)).congr_deriv ?_
    field_simp [ne_of_gt hpi_pos, ne_of_gt ha]
  have hint1 :
      IntervalIntegrable (fun t : ℝ ↦ (t / a) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2))
        volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have heval :
      ∫ t in a..b, (t / a) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
        (Real.sin ((1 / 2 : ℝ) * Real.pi * b ^ 2) - Real.sin ((1 / 2 : ℝ) * Real.pi * a ^ 2)) /
          (Real.pi * a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1, sub_div]
  rw [← heval]
  refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦ ?_
  have hge : 1 ≤ t / a := (one_le_div ha).mpr ht.1
  have := mul_le_mul_of_nonpos_right hge (hcos t ht)
  simpa using this

private theorem integral_cos_phase_le_of_nonpos {a b : ℝ} (hab : a ≤ b) (hb : 0 < b)
    (hcos : ∀ t ∈ Icc a b, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤ 0) :
    ∫ t in a..b, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤
      (Real.sin ((1 / 2 : ℝ) * Real.pi * b ^ 2) - Real.sin ((1 / 2 : ℝ) * Real.pi * a ^ 2)) /
        (Real.pi * b) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hderiv :
      ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.sin ((1 / 2 : ℝ) * Real.pi * x ^ 2) / (Real.pi * b))
          ((t / b) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.pi * x ^ 2) (Real.pi * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * Real.pi)).congr_deriv ?_
      ring
    refine (h1.sin.div_const (Real.pi * b)).congr_deriv ?_
    field_simp [ne_of_gt hpi_pos, ne_of_gt hb]
  have hint1 :
      IntervalIntegrable (fun t : ℝ ↦ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ (t / b) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2))
        volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
  have heval :
      ∫ t in a..b, (t / b) * Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
        (Real.sin ((1 / 2 : ℝ) * Real.pi * b ^ 2) - Real.sin ((1 / 2 : ℝ) * Real.pi * a ^ 2)) /
          (Real.pi * b) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2, sub_div]
  rw [← heval]
  refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦ ?_
  have hle : t / b ≤ 1 := (div_le_one hb).mpr ht.2
  have := mul_le_mul_of_nonpos_right hle (hcos t ht)
  simpa using this

private theorem integral_sin_phase_ge_of_nonneg {a b : ℝ} (hab : a ≤ b) (hb : 0 < b)
    (hsin : ∀ t ∈ Icc a b, 0 ≤ Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) :
    (Real.cos ((1 / 2 : ℝ) * Real.pi * a ^ 2) - Real.cos ((1 / 2 : ℝ) * Real.pi * b ^ 2)) /
        (Real.pi * b) ≤
      ∫ t in a..b, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hderiv :
      ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ ↦ -(Real.cos ((1 / 2 : ℝ) * Real.pi * x ^ 2) / (Real.pi * b)))
          ((t / b) * Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.pi * x ^ 2) (Real.pi * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * Real.pi)).congr_deriv ?_
      ring
    refine (h1.cos.div_const (Real.pi * b)).neg.congr_deriv ?_
    field_simp [ne_of_gt hpi_pos, ne_of_gt hb]
  have hint1 :
      IntervalIntegrable (fun t : ℝ ↦ (t / b) * Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2))
        volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have heval :
      ∫ t in a..b, (t / b) * Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
        (Real.cos ((1 / 2 : ℝ) * Real.pi * a ^ 2) - Real.cos ((1 / 2 : ℝ) * Real.pi * b ^ 2)) /
          (Real.pi * b) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
    ring
  rw [← heval]
  refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦ ?_
  have hle : t / b ≤ 1 := (div_le_one hb).mpr ht.2
  have := mul_le_mul_of_nonneg_right hle (hsin t ht)
  simpa using this

private theorem integral_sin_phase_ge_of_nonpos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsin : ∀ t ∈ Icc a b, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤ 0) :
    (Real.cos ((1 / 2 : ℝ) * Real.pi * a ^ 2) - Real.cos ((1 / 2 : ℝ) * Real.pi * b ^ 2)) /
        (Real.pi * a) ≤
      ∫ t in a..b, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hderiv :
      ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ ↦ -(Real.cos ((1 / 2 : ℝ) * Real.pi * x ^ 2) / (Real.pi * a)))
          ((t / a) * Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.pi * x ^ 2) (Real.pi * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * Real.pi)).congr_deriv ?_
      ring
    refine (h1.cos.div_const (Real.pi * a)).neg.congr_deriv ?_
    field_simp [ne_of_gt hpi_pos, ne_of_gt ha]
  have hint1 :
      IntervalIntegrable (fun t : ℝ ↦ (t / a) * Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2))
        volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have heval :
      ∫ t in a..b, (t / a) * Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
        (Real.cos ((1 / 2 : ℝ) * Real.pi * a ^ 2) - Real.cos ((1 / 2 : ℝ) * Real.pi * b ^ 2)) /
          (Real.pi * a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
    ring
  rw [← heval]
  refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦ ?_
  have hge : 1 ≤ t / a := (one_le_div ha).mpr ht.1
  have := mul_le_mul_of_nonpos_right hge (hsin t ht)
  simpa using this

private theorem fresnelC_two_bounds : 0 < fresnelC 2 ∧ fresnelC 2 ≤ 1 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hs3_le2 : Real.sqrt 3 ≤ (2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hcont : Continuous (fun t : ℝ ↦ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) := by fun_prop
  have hsplit :
      fresnelC 2 =
        (∫ t in (0 : ℝ)..(1 : ℝ), Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) +
          (∫ t in (1 : ℝ)..Real.sqrt 3, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) +
          (∫ t in Real.sqrt 3..(2 : ℝ), Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) := by
    unfold fresnelC
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.sqrt 3)) (hcont.intervalIntegrable (Real.sqrt 3) 2),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 (Real.sqrt 3))]
  have hcos_1_s3 :
      ∀ t ∈ Icc (1 : ℝ) (Real.sqrt 3), Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤ 0 := by
    intro t ht
    have ht2_lo : (1 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
    have ht2_hi : t ^ 2 ≤ 3 := by
      calc t ^ 2 ≤ Real.sqrt 3 ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
        _ = 3 := Real.sq_sqrt (by norm_num)
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hcos_s3_2 :
      ∀ t ∈ Icc (Real.sqrt 3) (2 : ℝ), 0 ≤ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
    intro t ht
    have ht2_lo : (3 : ℝ) ≤ t ^ 2 := by
      calc (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt hs3_pos) ht.1 2
    have ht2_hi : t ^ 2 ≤ 4 := by nlinarith [ht.2, hs3_pos, ht.1]
    have hshift :
        Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
          Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2 - 2 * Real.pi) :=
      (Real.cos_sub_two_pi _).symm
    rw [hshift]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hsin_s3 : Real.sin ((1 / 2 : ℝ) * Real.pi * Real.sqrt 3 ^ 2) = -1 := by
    rw [Real.sq_sqrt (by norm_num),
      show (1 / 2 : ℝ) * Real.pi * 3 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hsin_1 : Real.sin ((1 / 2 : ℝ) * Real.pi * (1 : ℝ) ^ 2) = 1 := by
    rw [show (1 / 2 : ℝ) * Real.pi * (1 : ℝ) ^ 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsin_2 : Real.sin ((1 / 2 : ℝ) * Real.pi * (2 : ℝ) ^ 2) = 0 := by
    rw [show (1 / 2 : ℝ) * Real.pi * (2 : ℝ) ^ 2 = 2 * Real.pi by ring, Real.sin_two_pi]
  constructor
  · have h01_lo :
        (2 / 3 : ℝ) ≤ ∫ t in (0 : ℝ)..(1 : ℝ), Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
      have hpoly : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t ^ 2 : ℝ) = 2 / 3 := by
        have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3) (1 - t ^ 2) t := by
          intro t _
          refine ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        norm_num
      rw [← hpoly]
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1) (hcont.intervalIntegrable 0 1)
        fun t ht ↦ ?_
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hj := Real.one_sub_mul_le_cos (by positivity)
        (show (1 / 2 : ℝ) * Real.pi * t ^ 2 ≤ Real.pi / 2 by nlinarith)
      have hcancel : 1 - 2 / Real.pi * ((1 / 2 : ℝ) * Real.pi * t ^ 2) = 1 - t ^ 2 := by
        field_simp [ne_of_gt hpi_pos]
      rwa [hcancel] at hj
    have h1s3_lo :
        -(2 / Real.pi) ≤ ∫ t in (1 : ℝ)..Real.sqrt 3, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
      have h := integral_cos_phase_ge_of_nonpos zero_lt_one hs3_ge1 hcos_1_s3
      rw [hsin_s3, hsin_1] at h
      have hrew : ((-1 : ℝ) - 1) / (Real.pi * 1) = -(2 / Real.pi) := by ring
      rwa [hrew] at h
    have hs32_lo :
        0 ≤ ∫ t in Real.sqrt 3..(2 : ℝ), Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) :=
      intervalIntegral.integral_nonneg hs3_le2 fun t ht ↦ hcos_s3_2 t ht
    have hpi_cmp : 2 / Real.pi < 2 / 3 := by
      rw [div_lt_div_iff₀ hpi_pos (by norm_num)]
      linarith
    linarith [hsplit, h01_lo, h1s3_lo, hs32_lo, hpi_cmp]
  · have h01_hi :
        ∫ t in (0 : ℝ)..(1 : ℝ), Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤ 1 := by
      calc ∫ t in (0 : ℝ)..(1 : ℝ), Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)
          ≤ ∫ _t in (0 : ℝ)..(1 : ℝ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
              (Continuous.intervalIntegrable continuous_const 0 1) fun t _ ↦ Real.cos_le_one _
        _ = 1 := by simp
    have h1s3_hi :
        ∫ t in (1 : ℝ)..Real.sqrt 3, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤
          -(2 / (Real.pi * Real.sqrt 3)) := by
      have h := integral_cos_phase_le_of_nonpos hs3_ge1 hs3_pos hcos_1_s3
      rw [hsin_s3, hsin_1] at h
      have hrew : ((-1 : ℝ) - 1) / (Real.pi * Real.sqrt 3) = -(2 / (Real.pi * Real.sqrt 3)) := by
        ring
      rwa [hrew] at h
    have hs32_hi :
        ∫ t in Real.sqrt 3..(2 : ℝ), Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤
          1 / (Real.pi * Real.sqrt 3) := by
      have h := integral_cos_phase_le_of_nonneg hs3_pos hs3_le2 hcos_s3_2
      rw [hsin_2, hsin_s3] at h
      have hrew : ((0 : ℝ) - -1) / (Real.pi * Real.sqrt 3) = 1 / (Real.pi * Real.sqrt 3) := by
        ring
      rwa [hrew] at h
    have hsum_neg :
        -(2 / (Real.pi * Real.sqrt 3)) + 1 / (Real.pi * Real.sqrt 3) =
          -(1 / (Real.pi * Real.sqrt 3)) := by ring
    have hpos_term : 0 < 1 / (Real.pi * Real.sqrt 3) := by positivity
    linarith [hsplit, h01_hi, h1s3_hi, hs32_hi, hsum_neg, hpos_term]

private theorem fresnelS_two_bounds : 0 ≤ fresnelS 2 ∧ fresnelS 2 ≤ 1 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hs2_le2 : Real.sqrt 2 ≤ (2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs2_lt : Real.sqrt 2 < (1.45 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcont : Continuous (fun t : ℝ ↦ Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) := by fun_prop
  have hsplit :
      fresnelS 2 =
        (∫ t in (0 : ℝ)..Real.sqrt 2, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) +
          (∫ t in Real.sqrt 2..(2 : ℝ), Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) := by
    unfold fresnelS
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.sqrt 2))
      (hcont.intervalIntegrable (Real.sqrt 2) 2)).symm
  have hsin_0_s2 :
      ∀ t ∈ Icc (0 : ℝ) (Real.sqrt 2), 0 ≤ Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
    intro t ht
    have ht2 : t ^ 2 ≤ 2 := by
      calc t ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
        _ = 2 := Real.sq_sqrt (by norm_num)
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have hsin_s2_2 :
      ∀ t ∈ Icc (Real.sqrt 2) (2 : ℝ), Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤ 0 := by
    intro t ht
    have ht2_lo : (2 : ℝ) ≤ t ^ 2 := by
      calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt hs2_pos) ht.1 2
    have ht2_hi : t ^ 2 ≤ 4 := by nlinarith [ht.2, hs2_pos, ht.1]
    have hshift :
        Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
          -Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2 - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [hshift]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
  have hcos_0 : Real.cos ((1 / 2 : ℝ) * Real.pi * (0 : ℝ) ^ 2) = 1 := by simp
  have hcos_s2 : Real.cos ((1 / 2 : ℝ) * Real.pi * Real.sqrt 2 ^ 2) = -1 := by
    rw [Real.sq_sqrt (by norm_num), show (1 / 2 : ℝ) * Real.pi * 2 = Real.pi by ring, Real.cos_pi]
  have hcos_2 : Real.cos ((1 / 2 : ℝ) * Real.pi * (2 : ℝ) ^ 2) = 1 := by
    rw [show (1 / 2 : ℝ) * Real.pi * (2 : ℝ) ^ 2 = 2 * Real.pi by ring, Real.cos_two_pi]
  constructor
  · have h1 := integral_sin_phase_ge_of_nonneg (le_of_lt hs2_pos) hs2_pos hsin_0_s2
    have h2 := integral_sin_phase_ge_of_nonpos hs2_pos hs2_le2 hsin_s2_2
    rw [hcos_0, hcos_s2] at h1
    rw [hcos_s2, hcos_2] at h2
    have hcancel :
        ((1 : ℝ) - -1) / (Real.pi * Real.sqrt 2) + (-1 - 1) / (Real.pi * Real.sqrt 2) = 0 := by
      ring
    linarith [hsplit, h1, h2, hcancel]
  · have hsplit0 :
        ∫ t in (0 : ℝ)..Real.sqrt 2, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) =
          (∫ t in (0 : ℝ)..(1 : ℝ), Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) +
            (∫ t in (1 : ℝ)..Real.sqrt 2, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 (Real.sqrt 2))).symm
    have h01 :
        ∫ t in (0 : ℝ)..(1 : ℝ), Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤ Real.pi / 6 := by
      have hpoly : ∫ t in (0 : ℝ)..(1 : ℝ), ((1 / 2 : ℝ) * Real.pi * t ^ 2) = Real.pi / 6 := by
        have hd :
            ∀ t ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun x : ℝ ↦ Real.pi * x ^ 3 / 6) ((1 / 2 : ℝ) * Real.pi * t ^ 2) t := by
          intro t _
          refine (((hasDerivAt_pow 3 t).const_mul Real.pi).div_const 6).congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        ring
      rw [← hpoly]
      refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t _ ↦ ?_
      exact Real.sin_le (by positivity)
    have h1s2 :
        ∫ t in (1 : ℝ)..Real.sqrt 2, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤
          Real.sqrt 2 - 1 := by
      calc ∫ t in (1 : ℝ)..Real.sqrt 2, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)
          ≤ ∫ _t in (1 : ℝ)..Real.sqrt 2, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hs2_ge1 (hcont.intervalIntegrable 1 (Real.sqrt 2))
              (Continuous.intervalIntegrable continuous_const 1 (Real.sqrt 2))
              fun t _ ↦ Real.sin_le_one _
        _ = Real.sqrt 2 - 1 := by simp
    have hs22 :
        ∫ t in Real.sqrt 2..(2 : ℝ), Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) ≤ 0 := by
      calc ∫ t in Real.sqrt 2..(2 : ℝ), Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)
          ≤ ∫ _t in Real.sqrt 2..(2 : ℝ), (0 : ℝ) :=
            intervalIntegral.integral_mono_on hs2_le2 (hcont.intervalIntegrable (Real.sqrt 2) 2)
              (Continuous.intervalIntegrable continuous_const (Real.sqrt 2) 2)
              fun t ht ↦ hsin_s2_2 t ht
        _ = 0 := by simp
    linarith [hsplit, hsplit0, h01, h1s2, hs22, hpi_lt, hs2_lt]

private theorem fresnel_delta_bounds :
    (1 / 8 : ℝ) ≤ fresnelC (Real.sqrt 5) - fresnelC 2 ∧
      (1 / 8 : ℝ) ≤ fresnelS (Real.sqrt 5) - fresnelS 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2_le_s5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hs5_lt : Real.sqrt 5 < (2.25 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrec : (1 / 8 : ℝ) ≤ 1 / (Real.pi * Real.sqrt 5) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hcontC : Continuous (fun t : ℝ ↦ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2)) := by fun_prop
  have hcontS : Continuous (fun t : ℝ ↦ Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2)) := by fun_prop
  have hdiffC :
      fresnelC (Real.sqrt 5) - fresnelC 2 =
        ∫ t in (2 : ℝ)..Real.sqrt 5, Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
    unfold fresnelC
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcontC.intervalIntegrable (μ := volume) 0 2)
      (hcontC.intervalIntegrable (μ := volume) 2 (Real.sqrt 5))
    linarith
  have hdiffS :
      fresnelS (Real.sqrt 5) - fresnelS 2 =
        ∫ t in (2 : ℝ)..Real.sqrt 5, Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
    unfold fresnelS
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcontS.intervalIntegrable (μ := volume) 0 2)
      (hcontS.intervalIntegrable (μ := volume) 2 (Real.sqrt 5))
    linarith
  have hcos_2_s5 :
      ∀ t ∈ Icc (2 : ℝ) (Real.sqrt 5), 0 ≤ Real.cos ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
    intro t ht
    have ht2_lo : (4 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
    have ht2_hi : t ^ 2 ≤ 5 := by
      calc t ^ 2 ≤ Real.sqrt 5 ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
        _ = 5 := Real.sq_sqrt (by norm_num)
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hsin_2_s5 :
      ∀ t ∈ Icc (2 : ℝ) (Real.sqrt 5), 0 ≤ Real.sin ((1 / 2 : ℝ) * Real.pi * t ^ 2) := by
    intro t ht
    have ht2_lo : (4 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
    have ht2_hi : t ^ 2 ≤ 5 := by
      calc t ^ 2 ≤ Real.sqrt 5 ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
        _ = 5 := Real.sq_sqrt (by norm_num)
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have hsin_s5 : Real.sin ((1 / 2 : ℝ) * Real.pi * Real.sqrt 5 ^ 2) = 1 := by
    rw [Real.sq_sqrt (by norm_num),
      show (1 / 2 : ℝ) * Real.pi * 5 = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  have hsin_2 : Real.sin ((1 / 2 : ℝ) * Real.pi * (2 : ℝ) ^ 2) = 0 := by
    rw [show (1 / 2 : ℝ) * Real.pi * (2 : ℝ) ^ 2 = 2 * Real.pi by ring, Real.sin_two_pi]
  have hcos_2 : Real.cos ((1 / 2 : ℝ) * Real.pi * (2 : ℝ) ^ 2) = 1 := by
    rw [show (1 / 2 : ℝ) * Real.pi * (2 : ℝ) ^ 2 = 2 * Real.pi by ring, Real.cos_two_pi]
  have hcos_s5 : Real.cos ((1 / 2 : ℝ) * Real.pi * Real.sqrt 5 ^ 2) = 0 := by
    rw [Real.sq_sqrt (by norm_num),
      show (1 / 2 : ℝ) * Real.pi * 5 = Real.pi / 2 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_two]
  constructor
  · rw [hdiffC]
    have h := integral_cos_phase_ge h2_le_s5 hs5_pos hcos_2_s5
    rw [hsin_s5, hsin_2, sub_zero] at h
    exact le_trans hrec h
  · rw [hdiffS]
    have h := integral_sin_phase_ge_of_nonneg h2_le_s5 hs5_pos hsin_2_s5
    rw [hcos_2, hcos_s5, sub_zero] at h
    exact le_trans hrec h

/-- Cornu-spiral non-monotonicity of the Fresnel integral function: although $2 < \sqrt{5}$,
$G(2) < G(\sqrt{5})$, showing that `fresnelGain` is not globally antitone on $(0, \infty)$. -/
theorem errata_lemma3_fresnelGain_not_antitone :
    fresnelGain 2 < fresnelGain (Real.sqrt 5) := by
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hC := fresnelC_two_bounds
  have hS := fresnelS_two_bounds
  have hd := fresnel_delta_bounds
  set C2 := fresnelC 2
  set S2 := fresnelS 2
  set dC := fresnelC (Real.sqrt 5) - fresnelC 2
  set dS := fresnelS (Real.sqrt 5) - fresnelS 2
  have hquad : ∀ x d : ℝ, 0 ≤ x → x ≤ 1 → 1 / 8 ≤ d → 5 * x ^ 2 < 4 * (x + d) ^ 2 := by
    intro x d hx0 hx1 hd8
    have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
    nlinarith
  have hC_lt : 5 * C2 ^ 2 < 4 * (C2 + dC) ^ 2 := hquad C2 dC (le_of_lt hC.1) hC.2 hd.1
  have hS_lt : 5 * S2 ^ 2 < 4 * (S2 + dS) ^ 2 := hquad S2 dS hS.1 hS.2 hd.2
  have hC_eq : C2 + dC = fresnelC (Real.sqrt 5) := by dsimp [C2, dC]; ring
  have hS_eq : S2 + dS = fresnelS (Real.sqrt 5) := by dsimp [S2, dS]; ring
  have hnorm_lt : 5 * ‖fresnelPrimitive 2‖ ^ 2 < 4 * ‖fresnelPrimitive (Real.sqrt 5)‖ ^ 2 := by
    rw [norm_fresnelPrimitive_sq 2, norm_fresnelPrimitive_sq (Real.sqrt 5), ← hC_eq, ← hS_eq]
    linarith
  have hsq_lt : (fresnelGain 2) ^ 2 < (fresnelGain (Real.sqrt 5)) ^ 2 := by
    rw [fresnelGain_eq_norm_primitive_div (by norm_num),
      fresnelGain_eq_norm_primitive_div (ne_of_gt hs5_pos), div_pow, div_pow,
      Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num,
      div_lt_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  nlinarith [fresnelGain_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    fresnelGain_nonneg (le_of_lt hs5_pos)]

/-- Counterexample showing that Lemma 3's conclusion fails without the tail-dominance condition
`∀ β ≥ β_Δ, fresnelGain β ≤ fresnelGain β_Δ`, even under the repaired root equation
$G(\beta_\Delta) = 1 - \Delta$: taking $\beta_\Delta = 2$ and $\Delta = 1 - G(2) \in (0, 1)$,
for every $D > 0$, $\cos\theta > 0$, and $\lambda_c > 0$, there exists an interior near-field
distance $0 < r < R_{\mathrm{eff}}$ where the beamforming gain loss $1 - G(\beta(r, \theta))$
is strictly less than $\Delta$. -/
theorem errata_lemma3_root_without_hmono_fails {θ D lam_c : ℝ}
    (hD : 0 < D) (hcos : 0 < Real.cos θ) (hlam : 0 < lam_c) :
    let β_Δ : ℝ := 2
    let Δ : ℝ := 1 - fresnelGain 2
    0 < β_Δ ∧
      0 < Δ ∧
        Δ < 1 ∧
          fresnelGain β_Δ = 1 - Δ ∧
            ∃ r : ℝ,
              0 < r ∧
                r < effectiveRayleighDistance β_Δ θ D lam_c ∧
                  1 - fresnelGain (fresnelBeta D θ lam_c r) < Δ := by
  dsimp only
  have hG_lt := errata_lemma3_fresnelGain_not_antitone
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hG_s5_le1 : fresnelGain (Real.sqrt 5) ≤ 1 := fresnelGain_le_one (le_of_lt hs5_pos)
  have hG2_pos : 0 < fresnelGain 2 := by
    rw [fresnelGain_eq_norm_primitive_div (by norm_num)]
    have hnorm_pos : 0 < ‖fresnelPrimitive 2‖ := by
      have hsq : 0 < ‖fresnelPrimitive 2‖ ^ 2 := by
        rw [norm_fresnelPrimitive_sq 2]
        have hC := fresnelC_two_bounds.1
        have hS2 : 0 ≤ fresnelS 2 ^ 2 := sq_nonneg _
        nlinarith
      nlinarith [norm_nonneg (fresnelPrimitive 2)]
    positivity
  refine ⟨by norm_num, by linarith, by linarith, by ring, ?_⟩
  refine ⟨effectiveRayleighDistance (Real.sqrt 5) θ D lam_c,
    effectiveRayleighDistance_pos hs5_pos hD hcos hlam, ?_, ?_⟩
  · rw [effectiveRayleighDistance_eq, effectiveRayleighDistance_eq, Real.sq_sqrt (by norm_num)]
    have hnum : 0 < D ^ 2 * Real.cos θ ^ 2 := by positivity
    exact div_lt_div_of_pos_left hnum (by positivity) (by nlinarith)
  · rw [fresnelBeta_effectiveRayleighDistance hs5_pos hD hcos hlam]
    linarith

/-! ### Additional Compiled Formula and Monotonicity Discrepancy Counterexamples -/

/-- Errata counterexample for `THz_NF_BF_maintext_single.tex`, Section III-B, line 832, which
prints $\epsilon_m = \frac{B}{f_c}(\frac{2}{M-1} m - 1)$ instead of
$\epsilon_m = \frac{B}{2 f_c}(\frac{2}{M-1} m - 1)$ (implied by
$f_m = f_c + \frac{B}{2}(\frac{2}{M-1} m - 1)$ at line 391 and used in Lemma 2 and Corollary 1):
for any $1 < M$, $B \ne 0$, and $f_c \ne 0$, at $m = M - 1$ the true offset $\frac{B}{2 f_c}$
differs from the printed expression $\frac{B}{f_c}$. -/
theorem errata_relFreqOffset_factor_two {f_c B : ℝ} {M : ℕ}
    (hM : 1 < M) (hB : B ≠ 0) (hf_c : f_c ≠ 0) :
    relFreqOffset f_c B M (M - 1) = B / (2 * f_c) ∧
      relFreqOffset f_c B M (M - 1) ≠
        (B / f_c) * (2 / ((M : ℝ) - 1) * ((M - 1 : ℕ) : ℝ) - 1) := by
  have hM1 : 1 ≤ M := Nat.le_of_lt hM
  have hM_sub : (M : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hrhs : (B / f_c) * (2 / ((M : ℝ) - 1) * ((M - 1 : ℕ) : ℝ) - 1) = B / f_c := by
    rw [Nat.cast_sub hM1, Nat.cast_one, div_mul_cancel₀ 2 hM_sub]
    ring
  refine ⟨relFreqOffset_last hf_c hM, ?_⟩
  rw [relFreqOffset_last hf_c hM, hrhs]
  intro heq
  have hzero : B / (2 * f_c) = 0 := by
    have h2 : B / f_c = 2 * (B / (2 * f_c)) := by field_simp [hf_c]
    linarith
  exact div_ne_zero hB (mul_ne_zero two_ne_zero hf_c) hzero

/-- Errata counterexample for `THz_NF_BF_maintext_single.tex`, Section IV-A, line 1473, which
prints $\frac{1}{2} C_\Delta \cos^2\theta P^2 \lambda_c \le \frac{1}{2} C_\Delta P^2 \lambda_c^2$
with a spurious square on $\lambda_c$: for any $0 < P$, $\beta_\Delta > 0$, and sub-meter
wavelength $0 < \lambda_c < 1$ (such as Table I's $\lambda_c = 3\text{ mm}$), at broadside
$\theta = 0$ the sub-array effective Rayleigh distance strictly exceeds
$\frac{1}{2} C_\Delta P^2 \lambda_c^2$. -/
theorem errata_subarray_rayleigh_lambda_sq {P : ℕ} (hP : 0 < P) {β_Δ lam_c : ℝ}
    (hβ : 0 < β_Δ) (hlam0 : 0 < lam_c) (hlam1 : lam_c < 1) :
    (1 / 2 : ℝ) * effectiveRayleighCoeff β_Δ * (P : ℝ) ^ 2 * lam_c ^ 2 <
      effectiveRayleighDistance β_Δ 0 (approxAperture P (antennaSpacing lam_c)) lam_c := by
  rw [effectiveRayleighDistance_subarray P (ne_of_gt hlam0), Real.cos_zero, one_pow, mul_one]
  have hC : 0 < effectiveRayleighCoeff β_Δ := effectiveRayleighCoeff_pos (ne_of_gt hβ)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hcoeff : 0 < (1 / 2 : ℝ) * effectiveRayleighCoeff β_Δ * (P : ℝ) ^ 2 := by positivity
  have hlam_sq : lam_c ^ 2 < lam_c := by nlinarith
  nlinarith

/-- Errata counterexample for `THz_NF_BF_maintext_single.tex`, Section IV-A, lines 1495–1497,
which describes $\xi(r, \theta, D)$ in prose as *"a decreasing function w.r.t. $\theta$"*
(reversing Section III-C line 1090): in the outer region $0 < D < 2 r$, for any
$0 \le \theta_1 < \theta_2 \le \frac{\pi}{2}$ (e.g. $r = 10$, $D = 0.5$, $\theta_1 = 0$,
$\theta_2 = \frac{\pi}{3}$), $\xi(r, \theta, D)$ is strictly *increasing*,
$\xi(r, \theta_1, D) < \xi(r, \theta_2, D)$. -/
theorem errata_geometryLoss_strictly_increasing_on_nonneg {r D θ₁ θ₂ : ℝ}
    (hD : 0 < D) (hr : D < 2 * r) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ < θ₂) (hθ₂ : θ₂ ≤ Real.pi / 2) :
    geometryLoss r θ₁ D < geometryLoss r θ₂ D := by
  rw [geometryLoss_of_lt θ₁ hr, geometryLoss_of_lt θ₂ hr]
  have hr_pos : 0 < r := by linarith
  have hdiff_pos : 0 < r ^ 2 - (1 / 4 : ℝ) * D ^ 2 := by
    have hfac : r ^ 2 - (1 / 4 : ℝ) * D ^ 2 = (1 / 4 : ℝ) * (2 * r - D) * (2 * r + D) := by ring
    rw [hfac]
    have : 0 < 2 * r - D := by linarith
    have : 0 < 2 * r + D := by linarith
    positivity
  have hcos₂_nonneg : 0 ≤ Real.cos θ₂ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₂⟩
  have hcos_lt : Real.cos θ₂ < Real.cos θ₁ :=
    Real.strictAntiOn_cos ⟨hθ₁, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩
      hθ
  have hcos₁_pos : 0 < Real.cos θ₁ := lt_of_le_of_lt hcos₂_nonneg hcos_lt
  have hfac1_nonneg : 0 ≤ r * Real.cos θ₂ / D := by positivity
  have hfac1_lt : r * Real.cos θ₂ / D < r * Real.cos θ₁ / D :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcos_lt hr_pos) hD
  have harg₂_nonneg : 0 ≤ D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2) := by positivity
  have harg_lt :
      D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2) <
        D * r * Real.cos θ₁ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcos_lt (mul_pos hD hr_pos)) hdiff_pos
  have hfac2_nonneg : 0 ≤ Real.arctan (D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) :=
    Real.arctan_nonneg.mpr harg₂_nonneg
  have hfac2_lt :
      Real.arctan (D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) <
        Real.arctan (D * r * Real.cos θ₁ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) :=
    Real.arctan_strictMono harg_lt
  have hfac1_pos : 0 < r * Real.cos θ₁ / D := by positivity
  have hprod_lt :
      (r * Real.cos θ₂ / D) * Real.arctan (D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) <
        (r * Real.cos θ₁ / D) *
          Real.arctan (D * r * Real.cos θ₁ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) :=
    calc (r * Real.cos θ₂ / D) *
          Real.arctan (D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2))
        ≤ (r * Real.cos θ₁ / D) *
            Real.arctan (D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hfac1_lt) hfac2_nonneg
      _ < (r * Real.cos θ₁ / D) *
            Real.arctan (D * r * Real.cos θ₁ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) :=
          mul_lt_mul_of_pos_left hfac2_lt hfac1_pos
  linarith

end Papers.arxiv_2109_10054
