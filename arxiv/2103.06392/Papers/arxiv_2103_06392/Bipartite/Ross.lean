/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Harshaw, Fredrik Sävje, David
   Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie, "Design and Analysis of Bipartite Experiments
   under a Linear Exposure-Response Model", arXiv:2103.06392 (v3),
   https://arxiv.org/abs/2103.06392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.DependencyGraph
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.CDF

import PaperLib.Probability.SteinMethod.LocalDependence

/-
Harshaw et al. (arXiv:2103.06392v3), Lemma A.4 (Lemma 3.6 of Ross 2011), and the step from a
vanishing Wasserstein distance to convergence of distribution functions.

- `ross_wasserstein_le` (**Lemma A.4**): for centered `L⁴` errors `e₁, …, eₙ` with dependency
  neighbourhoods of size at most `D`, `σ² = Var((1/n) ∑ᵢ eᵢ) > 0` and
  `X = ((1/n) ∑ᵢ eᵢ)/σ`,
  `d_W(X, N(0, 1)) ≤ D²/(σ³ n³) ∑ᵢ E|eᵢ|³ + √(28/π) D^{3/2}/(n² σ²) √(∑ᵢ E eᵢ⁴)`.
  The paper states it under Ross's dependency neighbourhoods, which ask only that each `eᵢ` be
  independent of the variables outside `Nᵢ`. The hypothesis here is PaperLib's
  `IsPairDependencyNeighborhood`, which also asks that each pair `(eᵢ, eⱼ)` be independent of
  the variables outside `Nᵢ ∪ Nⱼ`. The proof specializes PaperLib's
  `IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross`, whose
  constant `√26` is at most the paper's `√28`.
- `tendsto_cdf_of_wassersteinEDist`: if `d_W(μₙ, N(0, 1)) → 0`, then `Fₙ(s) → Φ(s)` at every
  `s` (PaperLib's smoothing bound `|F(s) − Φ(s)| ≤ 2 √d_W`).
-/

public section

namespace Papers.arxiv_2103_06392

open scoped Topology
open Filter MeasureTheory ProbabilityTheory

namespace Bipartite

/-- **Lemma A.4 (Lemma 3.6 of Ross 2011).** Let [`e₁, …, eₙ`](hyp:e) have [dependency
neighbourhoods `Nᵢ`, in PaperLib's pair sense](hyp:h) of [size at most `D`](hyp:hD), with
[`E eᵢ⁴ < ∞`](hyp:h4) and [`E eᵢ = 0`](hyp:hmean), and let [`σ² = Var((1/n) ∑ᵢ eᵢ)` with
`σ > 0`](hyp:hσ,hvar). Then [for `X = ((1/n) ∑ᵢ eᵢ)/σ` and `Z ∼ N(0, 1)`,
`d_W(X, Z) ≤ D²/(σ³ n³) ∑ᵢ E|eᵢ|³ + √(28/π) D^{3/2}/(n² σ²) √(∑ᵢ E eᵢ⁴)`](goal). -/
theorem ross_wasserstein_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ι → Finset ι} {e : ι → Ω → ℝ}
    (h : IsPairDependencyNeighborhood N e P) (h4 : ∀ i, MemLp (e i) 4 P)
    (hmean : ∀ i, ∫ ω, e i ω ∂P = 0) {D : ℕ} (hD : ∀ i, (N i).card ≤ D) {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, e i ω) P = σ ^ 2) :
    TauCeti.wassersteinEDist 1
        (P.map fun ω ↦ ((Fintype.card ι : ℝ)⁻¹ * ∑ i, e i ω) / σ) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 / (σ ^ 3 * (Fintype.card ι : ℝ) ^ 3) *
          ∑ i, ∫ ω, |e i ω| ^ 3 ∂P +
        Real.sqrt (28 / Real.pi) * (D : ℝ) ^ ((3 : ℝ) / 2) /
          ((Fintype.card ι : ℝ) ^ 2 * σ ^ 2) * Real.sqrt (∑ i, ∫ ω, (e i ω) ^ 4 ∂P)) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hint : ∀ i, Integrable (e i) P := fun i => (h4 i).integrable (by norm_num)
  have hS : Measurable fun ω ↦ n⁻¹ * ∑ i, e i ω :=
    (Finset.measurable_sum _ fun i _ => h.measurable i).const_mul _
  have hn : 0 < n := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have h0' : (fun ω ↦ n⁻¹ * ∑ i, e i ω) = 0 := by
        funext ω; rw [hn_def, ← h0, inv_zero, zero_mul, Pi.zero_apply]
      rw [h0', variance_zero] at hvar
      nlinarith
  have hmeanS : ∫ ω, n⁻¹ * ∑ i, e i ω ∂P = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    simp [hmean]
  have hvar' : ∫ ω, (∑ i, e i ω) ^ 2 ∂P = (n * σ) ^ 2 := by
    rw [variance_of_integral_eq_zero hS.aemeasurable hmeanS] at hvar
    simp_rw [mul_pow] at hvar
    rw [integral_const_mul] at hvar
    rw [mul_pow, ← hvar]
    field_simp
  have hmap : (P.map fun ω ↦ (n⁻¹ * ∑ i, e i ω) / σ) = P.map fun ω ↦ (∑ i, e i ω) / (n * σ) := by
    congr 1; funext ω; field_simp
  rw [hmap]
  refine (h.wassersteinEDist_one_sum_div_gaussianReal_le_ross h4 hmean hD (mul_pos hn hσ)
    hvar').trans (ENNReal.ofReal_le_ofReal ?_)
  have h28 : Real.sqrt (28 / Real.pi) = Real.sqrt 28 / Real.sqrt Real.pi :=
    Real.sqrt_div (by norm_num) _
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2628 : Real.sqrt 26 ≤ Real.sqrt 28 := Real.sqrt_le_sqrt (by norm_num)
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [h28]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [show Real.sqrt 28 / Real.sqrt Real.pi * (D : ℝ) ^ ((3 : ℝ) / 2) / (n ^ 2 * σ ^ 2) =
      Real.sqrt 28 * (D : ℝ) ^ ((3 : ℝ) / 2) / (Real.sqrt Real.pi * (n * σ) ^ 2) by
    field_simp]
  gcongr

/-- **Wasserstein convergence gives convergence in distribution.** If [the `1`-Wasserstein
distance from `μₖ` to `N(0, 1)` tends to zero](hyp:h), then [the distribution function of `μₖ`
converges to `Φ` at every `s`](goal). -/
theorem tendsto_cdf_of_wassersteinEDist {μ : ℕ → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (h : Tendsto (fun k => TauCeti.wassersteinEDist 1 (μ k) (gaussianReal 0 1)) atTop (𝓝 0))
    (s : ℝ) :
    Tendsto (fun k => (μ k).real (Set.Iic s)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  have hfin : ∀ᶠ k in atTop, TauCeti.wassersteinEDist 1 (μ k) (gaussianReal 0 1) ≠ ⊤ :=
    ((tendsto_order.1 h).2 ⊤ ENNReal.zero_lt_top).mono fun _ hk => hk.ne
  have hlim : Tendsto (fun k => 2 * Real.sqrt
      (TauCeti.wassersteinEDist 1 (μ k) (gaussianReal 0 1)).toReal) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h)).const_mul 2
    simpa [Function.comp_def] using this
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hfin] with k hk
  rw [Real.norm_eq_abs, ← cdf_eq_real, ← cdf_eq_real]
  exact abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein hk s

end Bipartite

end Papers.arxiv_2103_06392
