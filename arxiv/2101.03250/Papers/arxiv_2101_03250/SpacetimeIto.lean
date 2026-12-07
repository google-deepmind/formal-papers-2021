module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import Papers.arxiv_2101_03250.Regularity

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Algebra.BigOperators.Fin

/-!
# Space-Time `𝒞^{1,2}` Pathwise and Brownian Semimartingale Itô Formulas

Space-time second-order Taylor remainder bounds (`exists_pos_isC12_taylor_bound_on_Icc`),
deterministic Föllmer pathwise Itô and bounded-variation / `C¹` chain rules
(`tendsto_spacetime_ito_isC12`, `hasPathwiseQuadVarAlong_const_zero_of_boundedVariationOn`,
`tendsto_spacetime_bv_isC12`, `IsC11.hasDerivAt_comp`, `IsC12.comp_sub_eq_integral_of_hasDerivAt`),
and Brownian semimartingale / `IsItoProcess` space-time `IsC12` Itô formulas
(`isFilteredPreBrownianReal_ito_formula_isC12`,
`isFilteredPreBrownianReal_ito_formula_isC12_predictable`,
`isFilteredPreBrownianReal_ito_formula_isC12_all_time`, `isItoProcess_ito_formula_isC12`,
`isItoProcess_comp_isC12`), formalizing Section 2 (Theorem 2.1 and Remark, lines 296--316) of
`On_Wong_Zakai_approximations_for_MMSDE.tex` (`arXiv:2101.03250v2`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2101_03250

/-! ### 1. Space-Time `IsC12` Taylor Remainder Bound on Compact Rectangles -/
section TaylorBound
private lemma contDiff_two_snd_of_isC12 {f : ℝ → ℝ → ℝ} (hf : IsC12 f) (t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ f t x) :=
  (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mpr
    ⟨hf.isC11.differentiable_snd t, fun hc ↦ absurd hc (by simp),
      contDiff_one_iff_deriv.mpr ⟨hf.differentiable_partial2 t,
        hf.continuous_partial22.comp (continuous_const.prodMk continuous_id)⟩⟩

private lemma exists_uIoo_deriv_eq_slope {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ}
    (hne : a ≠ b) : ∃ ξ ∈ uIoo a b, deriv g ξ = (g b - g a) / (b - a) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ξ, hξ, hm⟩ := exists_deriv_eq_slope g hlt hg.continuous.continuousOn hg.differentiableOn
    exact ⟨ξ, by simpa [uIoo_of_lt hlt] using hξ, hm⟩
  · obtain ⟨ξ, hξ, hm⟩ := exists_deriv_eq_slope g hgt hg.continuous.continuousOn hg.differentiableOn
    exact ⟨ξ, by simpa [uIoo_of_gt hgt] using hξ, by rw [hm]; field_simp; ring⟩

private lemma uIoo_mem_Icc_and_dist_le {p q u v ξ δ : ℝ} (hp : p ∈ Icc u v) (hq : q ∈ Icc u v)
    (hξ : ξ ∈ uIoo p q) (hd : |q - p| ≤ δ) : ξ ∈ Icc u v ∧ |ξ - p| ≤ δ := by
  refine ⟨⟨le_trans (by grind [Set.uIcc]) hξ.1.le, le_trans hξ.2.le (by grind [Set.uIcc])⟩, ?_⟩
  rw [uIoo] at hξ; cases le_total p q <;> grind [abs_le]

/-- **Space-time `IsC12` Taylor remainder bound on compact rectangles**: for `f ∈ IsC12`,
compact `[a, b] × [c, d]`, and `ε > 0`, there exists `η > 0` such that for all `t₁, t₂ ∈ [a, b]`
and `x₁, x₂ ∈ [c, d]` with `|t₂ - t₁| ≤ η` and `|x₂ - x₁| ≤ η`, the second-order Taylor remainder
is bounded by `ε * (|t₂ - t₁| + |x₂ - x₁| ^ 2)`. -/
theorem exists_pos_isC12_taylor_bound_on_Icc {f : ℝ → ℝ → ℝ} (hf : IsC12 f)
    {a b c d ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ x₁ ∈ Icc c d, ∀ x₂ ∈ Icc c d,
      |t₂ - t₁| ≤ η → |x₂ - x₁| ≤ η →
      |f t₂ x₂ - f t₁ x₁ - partial1 f t₁ x₁ * (t₂ - t₁) -
        partial2 f t₁ x₁ * (x₂ - x₁) - (1 / 2) * partial22 f t₁ x₁ * (x₂ - x₁) ^ 2| ≤
        ε * (|t₂ - t₁| + |x₂ - x₁| ^ 2) := by
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ₁, hδ₁, hosc1⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hf.isC11.continuous_partial1.continuousOn) ε hε
  obtain ⟨δ₂, hδ₂, hosc2⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hf.continuous_partial22.continuousOn)
    (2 * ε) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ hdt hdx ↦ ?_⟩
  have hdt₁ := hdt.trans (min_le_left _ _); have hdx₁ := hdx.trans (min_le_left _ _)
  have hdx₂ := hdx.trans (min_le_right _ _)
  have h_time : |f t₂ x₂ - f t₁ x₂ - partial1 f t₁ x₁ * (t₂ - t₁)| ≤ ε * |t₂ - t₁| := by
    rcases eq_or_ne t₁ t₂ with rfl | hne
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_uIoo_deriv_eq_slope (hf.isC11.differentiable_fst x₂) hne
      obtain ⟨hξ_mem, hξt⟩ := uIoo_mem_Icc_and_dist_le ht₁ ht₂ hξ hdt₁
      have hdist : dist (ξ, x₂) (t₁, x₁) ≤ δ₁ := by
        rw [Prod.dist_eq]
        exact max_le (by simpa [Real.dist_eq] using hξt) (by simpa [Real.dist_eq] using hdx₁)
      have ho : |partial1 f ξ x₂ - partial1 f t₁ x₁| ≤ ε :=
        by simpa [Real.dist_eq] using hosc1 (ξ, x₂) ⟨hξ_mem, hx₂⟩ (t₁, x₁) ⟨ht₁, hx₁⟩ hdist
      have hdiff : f t₂ x₂ - f t₁ x₂ - partial1 f t₁ x₁ * (t₂ - t₁) =
          (partial1 f ξ x₂ - partial1 f t₁ x₁) * (t₂ - t₁) := by
        rw [← partial1_apply] at hslope; rw [hslope]; field_simp
      rw [hdiff, abs_mul]; exact mul_le_mul_of_nonneg_right ho (abs_nonneg _)
  have h_space : |f t₁ x₂ - f t₁ x₁ - partial2 f t₁ x₁ * (x₂ - x₁) -
      (1 / 2) * partial22 f t₁ x₁ * (x₂ - x₁) ^ 2| ≤ ε * |x₂ - x₁| ^ 2 := by
    rcases eq_or_ne x₁ x₂ with rfl | hne
    · simp
    · obtain ⟨ζ, hζ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
        (contDiff_two_snd_of_isC12 hf t₁).contDiffOn
      have htaylor : taylorWithinEval (fun y ↦ f t₁ y) 1 (uIcc x₁ x₂) x₁ x₂ =
          f t₁ x₁ + partial2 f t₁ x₁ * (x₂ - x₁) := by
        rw [taylorWithinEval_succ, taylor_within_zero_eval]
        simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
          iteratedDerivWithin_one, smul_eq_mul]
        rw [((hf.isC11.differentiable_snd t₁ x₁).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_uIcc hne x₁ left_mem_uIcc)), partial2_apply]; ring
      rw [htaylor] at hrem
      change f t₁ x₂ - (f t₁ x₁ + partial2 f t₁ x₁ * (x₂ - x₁)) =
        iteratedDeriv 2 (fun y ↦ f t₁ y) ζ * (x₂ - x₁) ^ 2 / ↑(2 : ℕ).factorial at hrem
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
      obtain ⟨hζ_mem, hζx⟩ := uIoo_mem_Icc_and_dist_le hx₁ hx₂ hζ hdx₂
      have hdist : dist (t₁, ζ) (t₁, x₁) ≤ δ₂ := by
        rw [Prod.dist_eq]; exact max_le (by simp [hδ₂.le]) (by simpa [Real.dist_eq] using hζx)
      have ho : |partial22 f t₁ ζ - partial22 f t₁ x₁| ≤ 2 * ε :=
        by simpa [Real.dist_eq] using hosc2 (t₁, ζ) ⟨ht₁, hζ_mem⟩ (t₁, x₁) ⟨ht₁, hx₁⟩ hdist
      have hdiff : f t₁ x₂ - f t₁ x₁ - partial2 f t₁ x₁ * (x₂ - x₁) -
          (1 / 2) * partial22 f t₁ x₁ * (x₂ - x₁) ^ 2 =
          (1 / 2) * (partial22 f t₁ ζ - partial22 f t₁ x₁) * (x₂ - x₁) ^ 2 := by
        change f t₁ x₂ - (f t₁ x₁ + partial2 f t₁ x₁ * (x₂ - x₁)) =
          partial22 f t₁ ζ * (x₂ - x₁) ^ 2 / 2 at hrem; linarith
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg (x₂ - x₁)), sq_abs]; nlinarith [sq_nonneg (x₂ - x₁)]
  have hsplit : f t₂ x₂ - f t₁ x₁ - partial1 f t₁ x₁ * (t₂ - t₁) -
      partial2 f t₁ x₁ * (x₂ - x₁) - (1 / 2) * partial22 f t₁ x₁ * (x₂ - x₁) ^ 2 =
      (f t₂ x₂ - f t₁ x₂ - partial1 f t₁ x₁ * (t₂ - t₁)) +
        (f t₁ x₂ - f t₁ x₁ - partial2 f t₁ x₁ * (x₂ - x₁) -
          (1 / 2) * partial22 f t₁ x₁ * (x₂ - x₁) ^ 2) := by ring
  rw [hsplit]; exact (abs_add_le _ _).trans (by nlinarith [h_time, h_space])

end TaylorBound

/-! ### 2. Pathwise Space-Time `IsC12` Itô Formula and Bounded-Variation Chain Rules -/
section PathwiseAndBV
private lemma tendsto_leftRiemannSum_of_continuousOn_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) {κ : Type*} {l : Filter κ} {N : κ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k))
    (hτ_zero : ∀ k, τ k 0 = a) (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), g (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc))
      l (𝓝 (∫ s in a..b, g s)) := by
  let g_ext : ℝ → ℝ := fun s ↦ g (Set.projIcc a b hab s)
  have hg_cont : Continuous g_ext :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  have hg_eq {s : ℝ} (hs : s ∈ Icc a b) : g_ext s = g s := by simp [g_ext, projIcc_of_mem hab hs]
  have hint_eq : ∫ s in a..b, g s = ∫ s in a..b, g_ext s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le hab] at hs; exact (hg_eq hs).symm
  rw [hint_eq, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn)
    (ε / (2 * (b - a + 1))) (div_pos hε (by positivity))
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  have hmem (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have htel : ∑ i : Fin (N k), ((∫ u in a..(τ k i.succ), g_ext u) -
      (∫ u in a..(τ k i.castSucc), g_ext u)) = ∫ s in a..b, g_ext s := by
    simpa [hτ_zero k, hτ_last k, intervalIntegral.integral_same] using
      Fin.sum_univ_succ_sub_castSucc (fun j : Fin (N k + 1) ↦ ∫ u in a..(τ k j), g_ext u)
  rw [Real.dist_eq, ← htel, ← sum_sub_distrib]
  have hterm (i : Fin (N k)) :
      |g (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc) -
        ((∫ u in a..(τ k i.succ), g_ext u) - (∫ u in a..(τ k i.castSucc), g_ext u))| ≤
      (ε / (2 * (b - a + 1))) * (τ k i.succ - τ k i.castSucc) := by
    have hle : τ k i.castSucc ≤ τ k i.succ := hτ_mono k (Fin.castSucc_le_succ i)
    rcases eq_or_lt_of_le hle with heq | hlt
    · simp [heq]
    · have hsub_int : (∫ u in a..(τ k i.succ), g_ext u) - (∫ u in a..(τ k i.castSucc), g_ext u) =
          ∫ u in (τ k i.castSucc)..(τ k i.succ), g_ext u := by
        linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg_cont.intervalIntegrable a (τ k i.castSucc))
          (hg_cont.intervalIntegrable (τ k i.castSucc) (τ k i.succ))]
      have hderiv (x : ℝ) :
          HasDerivAt (fun t ↦ ∫ u in (τ k i.castSucc)..t, g_ext u) (g_ext x) x :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ ∫ u in (τ k i.castSucc)..t, g_ext u) g_ext hlt
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (fun x _ ↦ hderiv x)
      rw [intervalIntegral.integral_same, sub_zero] at hslope
      have hξ_mem : ξ ∈ Icc a b :=
        ⟨(hmem i.castSucc).1.trans hξ.1.le, hξ.2.le.trans (hmem i.succ).2⟩
      have hdist : dist (τ k i.castSucc) ξ ≤ η := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hξ.1)]
        exact ((sub_le_sub_right hξ.2.le _).trans (hmesh k i)).trans hk.le
      have ho : |g_ext (τ k i.castSucc) - g_ext ξ| ≤ ε / (2 * (b - a + 1)) :=
        by simpa [Real.dist_eq] using hosc _ (hmem i.castSucc) _ hξ_mem hdist
      have hint_val : ∫ u in (τ k i.castSucc)..(τ k i.succ), g_ext u =
          g_ext ξ * (τ k i.succ - τ k i.castSucc) :=
        by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hsub_int, hint_val, ← hg_eq (hmem i.castSucc), ← sub_mul, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact mul_le_mul_of_nonneg_right ho (sub_nonneg.mpr hle)
  calc
    |∑ i : Fin (N k), (g (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc) -
        ((∫ u in a..(τ k i.succ), g_ext u) - (∫ u in a..(τ k i.castSucc), g_ext u)))|
      ≤ ∑ i : Fin (N k), (ε / (2 * (b - a + 1))) * (τ k i.succ - τ k i.castSucc) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hterm i)
    _ = (ε / (2 * (b - a + 1))) * (b - a) := by
        rw [← mul_sum]; congr 1
        simpa [hτ_zero k, hτ_last k] using Fin.sum_univ_succ_sub_castSucc (τ k)
    _ ≤ (ε / (2 * (b - a + 1))) * (b - a + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by positivity))
    _ < ε := by
        rw [show ε / (2 * (b - a + 1)) * (b - a + 1) = ε / 2 by field_simp]; exact half_lt_self hε

/-- **Space-time `IsC12` Föllmer–Itô formula**: if `HasPathwiseQuadVarAlong X V a b l τ`
(`a ≤ b`) and `f ∈ IsC12`, the spatial Riemann–Itô sums converge along `l` to
`f b (X b) - f a (X a) - ∫ s in a..b, ∂₁ f(s, X s) - (1/2) ∫_a^b ∂₂₂ f(s, X s) dV(s)`. -/
theorem tendsto_spacetime_ito_isC12
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : ProbabilityTheory.HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ} (hf : IsC12 f) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
        partial2 f (τ k i.castSucc) (X (τ k i.castSucc)) *
          (X (τ k i.succ) - X (τ k i.castSucc))) l
      (𝓝 (f b (X b) - f a (X a) - (∫ s in a..b, partial1 f s (X s)) -
        (1 / 2) * ∫ s in Set.Ioc a b, partial22 f s (X s) ∂V.measure)) := by
  have htot := hX.tendsto_covariationSum_self hab
  obtain ⟨hX_cont, _, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, hqv⟩ :=
    ProbabilityTheory.hasPathwiseQuadVarAlong_iff.mp hX
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
  have hcd : ∀ t ∈ Icc a b, X t ∈ Icc (-|M|) (|M|) := fun t ht ↦
    abs_le.mp ((by simpa [Real.norm_eq_abs] using hM t ht : |X t| ≤ M).trans (le_abs_self M))
  have hf1_cont : ContinuousOn (fun s ↦ partial1 f s (X s)) (Icc a b) :=
    hf.isC11.continuous_partial1.comp_continuousOn (continuousOn_id.prodMk hX_cont)
  have hf22_cont := hf.continuous_partial22.comp_continuousOn (continuousOn_id.prodMk hX_cont)
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have ht_riem := tendsto_leftRiemannSum_of_continuousOn_Icc hab hf1_cont
    hτ_mono hτ_zero hτ_last hmesh hδ
  have hxx_qv := hqv (fun s ↦ partial22 f s (X s)) hf22_cont
  let R (k : κ) : ℝ := ∑ i : Fin (N k),
    (f (τ k i.succ) (X (τ k i.succ)) - f (τ k i.castSucc) (X (τ k i.castSucc)) -
      partial1 f (τ k i.castSucc) (X (τ k i.castSucc)) * (τ k i.succ - τ k i.castSucc) -
      partial2 f (τ k i.castSucc) (X (τ k i.castSucc)) * (X (τ k i.succ) - X (τ k i.castSucc)) -
      (1 / 2) * partial22 f (τ k i.castSucc) (X (τ k i.castSucc)) *
        (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
  have hR_zero : Tendsto R l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let L : ℝ := (b - a) + (V b - V a) + 1
    have hL_pos : 0 < L := by linarith [V.mono hab]
    obtain ⟨η_f, hη_f, hrem⟩ := exists_pos_isC12_taylor_bound_on_Icc hf
      (a := a) (b := b) (c := -|M|) (d := |M|) (ε := ε / (2 * L)) (div_pos hε (by positivity))
    obtain ⟨η_X, hη_X, hosc_X⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hX_cont) η_f hη_f
    filter_upwards [hδ.eventually (Iio_mem_nhds (lt_min hη_f hη_X)),
      htot.eventually (Iio_mem_nhds (lt_add_one (V b - V a)))] with k hk htot_k
    rw [Real.dist_eq, sub_zero]
    calc
      |R k| ≤ ∑ i : Fin (N k), (ε / (2 * L)) *
            ((τ k i.succ - τ k i.castSucc) + (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          have hdt_nn : 0 ≤ τ k i.succ - τ k i.castSucc :=
            sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i))
          have hdt_f : |τ k i.succ - τ k i.castSucc| ≤ η_f := by
            rw [abs_of_nonneg hdt_nn]
            exact (hmesh k i).trans ((le_of_lt hk).trans (min_le_left _ _))
          have hdist_X : dist (τ k i.succ) (τ k i.castSucc) ≤ η_X := by
            rw [Real.dist_eq, abs_of_nonneg hdt_nn]
            exact (hmesh k i).trans ((le_of_lt hk).trans (min_le_right _ _))
          simpa only [abs_of_nonneg hdt_nn, sq_abs] using
            hrem _ (hmem k i.castSucc) _ (hmem k i.succ)
              _ (hcd _ (hmem k i.castSucc)) _ (hcd _ (hmem k i.succ)) hdt_f
              (by simpa [Real.dist_eq] using hosc_X _ (hmem k i.succ) _ (hmem k i.castSucc) hdist_X)
      _ = (ε / (2 * L)) * ((b - a) + covariationSum X X (τ k)) := by
          rw [← mul_sum, sum_add_distrib, Fin.sum_univ_succ_sub_castSucc,
            hτ_last k, hτ_zero k, covariationSum_self]
      _ ≤ (ε / (2 * L)) * L :=
          mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (div_nonneg hε.le (by positivity))
      _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε
  have htel (k : κ) : (∑ i : Fin (N k),
        partial2 f (τ k i.castSucc) (X (τ k i.castSucc)) *
          (X (τ k i.succ) - X (τ k i.castSucc))) =
      f b (X b) - f a (X a) -
        (∑ i : Fin (N k), partial1 f (τ k i.castSucc) (X (τ k i.castSucc)) *
          (τ k i.succ - τ k i.castSucc)) -
        (1 / 2) * (∑ i : Fin (N k), partial22 f (τ k i.castSucc) (X (τ k i.castSucc)) *
          (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) - R k := by
    have hsum_f : ∑ i : Fin (N k),
        (f (τ k i.succ) (X (τ k i.succ)) - f (τ k i.castSucc) (X (τ k i.castSucc))) =
        f b (X b) - f a (X a) := by
      simpa only [hτ_last k, hτ_zero k] using
        Fin.sum_univ_succ_sub_castSucc (fun j : Fin (N k + 1) ↦ f (τ k j) (X (τ k j)))
    rw [← hsum_f]; dsimp only [R]
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [htel]
  simpa only [sub_zero] using
    ((tendsto_const_nhds.sub ht_riem).sub (hxx_qv.const_mul (1 / 2))).sub hR_zero

private lemma setIntegral_stieltjes_const_zero (h : ℝ → ℝ) (a b : ℝ) :
    ∫ s in Set.Ioc a b, h s ∂(StieltjesFunction.const ℝ 0).measure = 0 := by simp

/-- A continuous function of bounded variation on `[a, b]` has identically zero pathwise
quadratic variation `StieltjesFunction.const ℝ 0` along any vanishing-mesh monotone partition
family (Remark after Theorem 2.1 in `arXiv:2101.03250v2`). -/
theorem hasPathwiseQuadVarAlong_const_zero_of_boundedVariationOn
    {Z : ℝ → ℝ} {a b : ℝ} (hZ_cont : ContinuousOn Z (Icc a b))
    (hZ_bv : BoundedVariationOn Z (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    ProbabilityTheory.HasPathwiseQuadVarAlong Z (StieltjesFunction.const ℝ 0) a b l τ := by
  refine ProbabilityTheory.hasPathwiseQuadVarAlong_iff.mpr
    ⟨hZ_cont, continuousOn_const, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, fun h hh ↦ ?_⟩
  rw [setIntegral_stieltjes_const_zero]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have hqv0 := tendsto_covariationSum_self_of_boundedVariationOn hZ_cont hZ_bv
    hτ_mono hτ_zero hτ_last hmesh hδ
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hqv0.const_mul (max C 0))
  rw [Real.norm_eq_abs, covariationSum_self, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (Z (τ k i.succ) - Z (τ k i.castSucc)))]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by simpa [Real.norm_eq_abs] using hC _ (hmem k i.castSucc)) (le_max_left C 0))
    (sq_nonneg _)

/-- **Space-time `IsC12` Riemann–Stieltjes chain rule for continuous bounded-variation paths**:
when `Z` is continuous and of bounded variation on `[a, b]` (`[Z] ≡ 0`), the spatial
Riemann–Stieltjes sums converge along any vanishing-mesh monotone partition family to
`f b (Z b) - f a (Z a) - ∫ s in a..b, ∂₁ f(s, Z s)` without second-order correction. -/
theorem tendsto_spacetime_bv_isC12 {Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) {f : ℝ → ℝ → ℝ} (hf : IsC12 f) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
        partial2 f (τ k i.castSucc) (Z (τ k i.castSucc)) *
          (Z (τ k i.succ) - Z (τ k i.castSucc))) l
      (𝓝 (f b (Z b) - f a (Z a) - (∫ s in a..b, partial1 f s (Z s)))) := by
  have h := tendsto_spacetime_ito_isC12
    (hasPathwiseQuadVarAlong_const_zero_of_boundedVariationOn hZ_cont hZ_bv
      hτ_mono hτ_zero hτ_last hmesh hδ) hab hf
  rwa [setIntegral_stieltjes_const_zero, mul_zero, sub_zero] at h

/-- Pointwise chain rule `d/dt f(t, Z(t)) = ∂₁ f(t, Z(t)) + ∂₂ f(t, Z(t)) Z'(t)` for `IsC11`
(and hence `IsC12`) functions along differentiable paths `Z`. -/
theorem IsC11.hasDerivAt_comp {f : ℝ → ℝ → ℝ} (hf : IsC11 f) {Z : ℝ → ℝ} {t₀ z' : ℝ}
    (hZ : HasDerivAt Z z' t₀) :
    HasDerivAt (fun t ↦ f t (Z t)) (partial1 f t₀ (Z t₀) + partial2 f t₀ (Z t₀) * z') t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hZ_lim : Tendsto (fun h : ℝ ↦ Z (t₀ + h)) (𝓝[≠] 0) (𝓝 (Z t₀)) :=
    hZ.continuousAt.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_id.const_add t₀).tendsto (0 : ℝ)))
  have hZ_slope := hasDerivAt_iff_tendsto_slope_zero.mp hZ
  have h_ex (h : ℝ) (hh : h ≠ 0) :
      ∃ ξ η : ℝ, |ξ - t₀| ≤ |h| ∧ |η - Z t₀| ≤ |Z (t₀ + h) - Z t₀| ∧
        h⁻¹ • (f (t₀ + h) (Z (t₀ + h)) - f t₀ (Z t₀)) =
          partial1 f ξ (Z (t₀ + h)) + partial2 f t₀ η * (h⁻¹ • (Z (t₀ + h) - Z t₀)) := by
    have ht_ne : t₀ ≠ t₀ + h := fun hc ↦ hh (by linarith)
    obtain ⟨ξ, hξ, hslope1⟩ := exists_uIoo_deriv_eq_slope (hf.differentiable_fst (Z (t₀ + h))) ht_ne
    have hξ_le : |ξ - t₀| ≤ |h| := by rw [uIoo] at hξ; cases le_total t₀ (t₀ + h) <;> grind [abs_le]
    have hterm1 : h⁻¹ • (f (t₀ + h) (Z (t₀ + h)) - f t₀ (Z (t₀ + h))) =
        partial1 f ξ (Z (t₀ + h)) := by
      rw [partial1_apply, smul_eq_mul, inv_mul_eq_div, hslope1]; congr 1; ring
    rcases eq_or_ne (Z t₀) (Z (t₀ + h)) with hZeq | hZne
    · refine ⟨ξ, Z t₀, hξ_le, by simp [hZeq], ?_⟩
      rw [← hZeq] at hterm1 ⊢; simpa only [smul_eq_mul, sub_self, mul_zero, add_zero] using hterm1
    · obtain ⟨η, hη, hslope2⟩ := exists_uIoo_deriv_eq_slope (hf.differentiable_snd t₀) hZne
      have hη_le : |η - Z t₀| ≤ |Z (t₀ + h) - Z t₀| := by
        rw [uIoo] at hη; cases le_total (Z t₀) (Z (t₀ + h)) <;> grind [abs_le]
      refine ⟨ξ, η, hξ_le, hη_le, ?_⟩
      have hterm2 : h⁻¹ • (f t₀ (Z (t₀ + h)) - f t₀ (Z t₀)) =
          partial2 f t₀ η * (h⁻¹ • (Z (t₀ + h) - Z t₀)) := by
        rw [partial2_apply, smul_eq_mul, smul_eq_mul, hslope2]; field_simp
      have hsplit : h⁻¹ • (f (t₀ + h) (Z (t₀ + h)) - f t₀ (Z t₀)) =
          h⁻¹ • (f (t₀ + h) (Z (t₀ + h)) - f t₀ (Z (t₀ + h))) +
            h⁻¹ • (f t₀ (Z (t₀ + h)) - f t₀ (Z t₀)) := by rw [← smul_add]; congr 1; ring
      rw [hsplit, hterm1, hterm2]
  have h_ex_all : ∀ h : ℝ, ∃ ξ η : ℝ, h ≠ 0 →
      |ξ - t₀| ≤ |h| ∧ |η - Z t₀| ≤ |Z (t₀ + h) - Z t₀| ∧
        h⁻¹ • (f (t₀ + h) (Z (t₀ + h)) - f t₀ (Z t₀)) =
          partial1 f ξ (Z (t₀ + h)) + partial2 f t₀ η * (h⁻¹ • (Z (t₀ + h) - Z t₀)) := fun h ↦ by
    by_cases hh : h = 0
    · exact ⟨t₀, Z t₀, fun hc ↦ absurd hh hc⟩
    · obtain ⟨ξ, η, h1, h2, h3⟩ := h_ex h hh; exact ⟨ξ, η, fun _ ↦ ⟨h1, h2, h3⟩⟩
  choose ξ η hξη using h_ex_all
  have hξ_lim : Tendsto ξ (𝓝[≠] 0) (𝓝 t₀) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun h hh ↦ by simpa [Real.norm_eq_abs] using (hξη h hh).1)
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_norm.tendsto (0 : ℝ)))
  have hη_lim : Tendsto η (𝓝[≠] 0) (𝓝 (Z t₀)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun h hh ↦ by simpa [Real.norm_eq_abs] using (hξη h hh).2.1)
      (by simpa [tendsto_iff_norm_sub_tendsto_zero] using hZ_lim)
  have hlim1 : Tendsto (fun h ↦ partial1 f (ξ h) (Z (t₀ + h))) (𝓝[≠] 0)
      (𝓝 (partial1 f t₀ (Z t₀))) :=
    (hf.continuous_partial1.tendsto (t₀, Z t₀)).comp (hξ_lim.prodMk_nhds hZ_lim)
  have hlim2 : Tendsto (fun h ↦ partial2 f t₀ (η h) * (h⁻¹ • (Z (t₀ + h) - Z t₀))) (𝓝[≠] 0)
      (𝓝 (partial2 f t₀ (Z t₀) * z')) :=
    (((hf.continuous_partial2.comp (continuous_const.prodMk continuous_id)).tendsto
      (Z t₀)).comp hη_lim).mul hZ_slope
  exact (hlim1.add hlim2).congr' (eventually_mem_nhdsWithin.mono fun h hh ↦ (hξη h hh).2.2.symm)

/-- **Fundamental Theorem of Calculus chain rule for `IsC12` along `C¹` trajectories**:
if `hf : IsC12 f` and `Z` has continuous derivative `Z'` on `uIcc a b`, then
`f b (Z b) - f a (Z a) = ∫ s in a..b, (∂₁ f(s, Z s) + ∂₂ f(s, Z s) Z' s)`. -/
theorem IsC12.comp_sub_eq_integral_of_hasDerivAt {f : ℝ → ℝ → ℝ} (hf : IsC12 f)
    {Z Z' : ℝ → ℝ} {a b : ℝ} (hZ : ∀ s ∈ uIcc a b, HasDerivAt Z (Z' s) s)
    (hZ' : ContinuousOn Z' (uIcc a b)) :
    f b (Z b) - f a (Z a) =
      ∫ s in a..b, (partial1 f s (Z s) + partial2 f s (Z s) * Z' s) := by
  have hZ_cont : ContinuousOn Z (uIcc a b) := fun s hs ↦ (hZ s hs).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun s ↦ partial1 f s (Z s) + partial2 f s (Z s) * Z' s)
      volume a b :=
    ContinuousOn.intervalIntegrable <|
      (hf.isC11.continuous_partial1.comp_continuousOn (continuousOn_id.prodMk hZ_cont)).add
        ((hf.isC11.continuous_partial2.comp_continuousOn (continuousOn_id.prodMk hZ_cont)).mul hZ')
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hf.isC11.hasDerivAt_comp (hZ s hs)) hint).symm

end PathwiseAndBV

/-! ### 3. Brownian Semimartingale and Itô Process Space-Time `IsC12` Formulas -/

section StochasticIto

private lemma integral_Iic_eq_Ioc {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, g s ∂nnvolume = ∫ s in Ioc 0 t, g s ∂nnvolume :=
  by rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integrableOn_Iic_iff_Ioc {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn g (Iic t) nnvolume ↔ IntegrableOn g (Ioc 0 t) nnvolume :=
  by simp only [IntegrableOn, ← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma ae_forall_nnreal_of_forall_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : ℝ≥0 → Ω → Prop} (h : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), Q t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Q t ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ); exact hN N t (NNReal.coe_le_coe.mp hle)

private lemma integral_Ioc_real_eq_nnvolume {h : ℝ → ℝ} (t : ℝ≥0)
    (hh : ContinuousOn h (Icc 0 (t : ℝ))) :
    ∫ r in Ioc (0 : ℝ) (t : ℝ), h r = ∫ s in Iic t, h (s : ℝ) ∂nnvolume := by
  let V1 := densityStieltjes (fun _ ↦ zero_le_one) (fun _ ↦ integrableOn_const (hs := by simp))
  have hV1 (x : ℝ) (hx : 0 ≤ x) : V1 x = x :=
    by simp [V1, densityStieltjes_apply, Measure.real, Real.coe_toNNReal _ hx]
  have hm_eq : volume.restrict (Ioc (0 : ℝ) (t : ℝ)) =
      V1.measure.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    simp only [Measure.restrict_apply measurableSet_Ioc]
    by_cases hle : min b (t : ℝ) ≤ max a 0
    · rw [Set.Ioc_inter_Ioc, Set.Ioc_eq_empty (not_lt.mpr hle), measure_empty, measure_empty]
    · push Not at hle
      rw [Set.Ioc_inter_Ioc, Real.volume_Ioc, StieltjesFunction.measure_Ioc,
        hV1 _ ((le_max_right a 0).trans hle.le), hV1 _ (le_max_right a 0)]
  rw [hm_eq, setIntegral_densityStieltjes_eq _ _ t hh, integral_Iic_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_one _

private lemma integrableOn_spacetime_ito_drift {g₁ g₂ g₂₂ b σ : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg₁ : ContinuousOn g₁ (Icc 0 t)) (hg₂ : ContinuousOn g₂ (Icc 0 t))
    (hg₂₂ : ContinuousOn g₂₂ (Icc 0 t)) (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn g₁ (Iic t) nnvolume ∧ IntegrableOn (fun s ↦ g₂ s * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * g₂₂ s * (σ s) ^ 2) (Iic t) nnvolume := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
  obtain ⟨C₂₂, hC₂₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂₂
  have hσt := (integrableOn_Iic_iff_Ioc t).mpr hσ
  have hsm₁ : AEStronglyMeasurable g₁ (nnvolume.restrict (Iic t)) :=
    (hg₁.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  have hsm₂ : AEStronglyMeasurable g₂ (nnvolume.restrict (Iic t)) :=
    (hg₂.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  have hsm₂₂ : AEStronglyMeasurable g₂₂ (nnvolume.restrict (Iic t)) :=
    (hg₂₂.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  refine ⟨(integrableOn_const (C := max C₁ 0) (hs := by simp)).mono' hsm₁
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact le_trans (by simpa [Real.norm_eq_abs] using hC₁ s ⟨zero_le, hs⟩) (le_max_left C₁ 0)),
    (hb.norm.const_mul C₂).mono' (hsm₂.mul hb.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC₂ s ⟨zero_le, hs⟩) (abs_nonneg _)),
    (hσt.const_mul ((1 / 2) * C₂₂)).mono'
      ((aestronglyMeasurable_const.mul hsm₂₂).mul hσt.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg (σ s))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hC₂₂ s ⟨zero_le, hs⟩) (by positivity)) (sq_nonneg _))⟩

private lemma integrableOn_isC12_ito_drift {f : ℝ → ℝ → ℝ} (hf : IsC12 f)
    {x b σ : ℝ≥0 → ℝ} (hx : Continuous x) {t : ℝ≥0} (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s : ℝ≥0 ↦ partial1 f s (x s)) (Iic t) nnvolume ∧
      IntegrableOn (fun s : ℝ≥0 ↦ partial2 f s (x s) * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2) * partial22 f s (x s) * (σ s) ^ 2) (Iic t) nnvolume :=
  integrableOn_spacetime_ito_drift
    (hf.isC11.continuous_partial1.comp (NNReal.continuous_coe.prodMk hx)).continuousOn
    (hf.isC11.continuous_partial2.comp (NNReal.continuous_coe.prodMk hx)).continuousOn
    (hf.continuous_partial22.comp (NNReal.continuous_coe.prodMk hx)).continuousOn hb hσ

private lemma ae_continuousOn_spacetime_ito_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma measurable_predictable_coe_fst {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
  (StronglyAdapted.isStronglyPredictable_of_continuous (ℱ := ℱ)
    (fun _ ↦ stronglyMeasurable_const) fun _ ↦ NNReal.continuous_coe).measurable

/-- Strong predictability of `s ↦ ∂₂ f(s, X s)` for `IsC12 f` and a strongly predictable `X`. -/
theorem isC12_isStronglyPredictable_partial2_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ → ℝ} (hf : IsC12 f)
    (hX : IsStronglyPredictable ℱ X) : IsStronglyPredictable ℱ (fun s ω ↦ partial2 f s (X s ω)) :=
  hf.isC11.continuous_partial2.stronglyMeasurable.comp_measurable
    ((measurable_predictable_coe_fst ℱ).prodMk hX.measurable)

/-- Local Brownian integrability of `∂₂ f(s, X_{s-}) σ s` for `IsC12 f` on a raw filtration `ℱ`. -/
theorem isC12_locallyBrownianIntegrable_partial2_comp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ → ℝ} (hf : IsC12 f)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ partial2 f s (predictableLeftSample X s ω) * σ s ω) := by
  have hpred := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  refine hσ.mul_continuous_predictable (isC12_isStronglyPredictable_partial2_comp hf hpred)
    (hX_cont.mono fun _ hcω ↦
      (hf.isC11.continuous_partial2.comp (NNReal.continuous_coe.prodMk hcω)).congr fun s ↦ by
        dsimp only [Function.comp_apply, Function.uncurry_apply_pair]
        rw [predictableLeftSample_eq_of_continuous hcω s])

private lemma isFilteredPreBrownianReal_ito_formula_isC12_fixed_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ} (hf : IsC12 f) (t : ℝ≥0)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + hW.localItoIntegral σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ f (t : ℝ) (X t ω) - f 0 (X 0 ω)) =ᵐ[P] fun ω ↦
      hW.localItoIntegral (fun s ω' ↦ partial2 f s (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (partial1 f s (X s ω) + partial2 f s (X s ω) * b s ω +
        (1 / 2) * partial22 f s (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW' := hW.ambientNullAugmentation
  have hσ' := locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P) hσ
  let G (s : ℝ≥0) (ω : Ω) : ℝ := partial2 f s (X s ω)
  have hG_ad : Adapted ℱ G := fun s ↦
    hf.isC11.continuous_partial2.measurable.comp (measurable_const.prodMk (hX_ad s))
  have hG_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ G s ω) :=
    hX_cont.mono fun _ hcX ↦ hf.isC11.continuous_partial2.comp (NNReal.continuous_coe.prodMk hcX)
  have hG_loc := isC12_locallyBrownianIntegrable_partial2_comp_mul hf hX_ad hX_cont hσ
  have hS := hW.tendstoInMeasure_dyadic_riemannIto_local hc (G := G) hG_ad hG_cont hX_ad hσ hb hX
  have hG_pred_eq : hW.localItoIntegral (fun s ω' ↦ predictableLeftSample G s ω' * σ s ω') ≡ᵐ[P]
      hW.localItoIntegral (fun s ω' ↦ partial2 f s (predictableLeftSample X s ω') * σ s ω') :=
    hW.localItoIntegral_congr_indist hc
      (hσ.mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample fun u ↦ (hG_ad u).stronglyMeasurable)
        (hG_cont.mono fun _ hcG ↦ hcG.congr fun s ↦
          (predictableLeftSample_eq_of_continuous hcG s).symm))
      hG_loc.isStronglyPredictable fun _ ↦ (hX_cont.and hG_cont).mono fun _ ⟨hcX, hcG⟩ ↦
        .of_forall fun s ↦ by
          rw [predictableLeftSample_eq_of_continuous hcG s,
            predictableLeftSample_eq_of_continuous hcX s]
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hσ'.exists_isLocalizingSequence_brownianIntegrable
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) :=
    NNReal.coe_zero ▸ NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ R ω →
      f (t : ℝ) (X t ω) - f 0 (X 0 ω) =
        hW.localItoIntegral (fun s ω' ↦ partial2 f s (predictableLeftSample X s ω') * σ s ω') t ω +
        ∫ s in Iic t, (partial1 f s (X s ω) + partial2 f s (X s ω) * b s ω +
          (1 / 2) * partial22 f s (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
    let σR (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ s ω else 0
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ hW'.itoIntegral σR s ω)
          (fun s ↦ hW'.itoIntegral σR s ω) (fun i ↦ min (uniformNNRealGrid t m i) u))
        atTop (fun ω ↦ ∫ s in Ioc 0 u, (σR s ω) ^ 2 ∂nnvolume) := by
      simpa only [itoQuadVar_def] using
        hW'.tendstoInMeasure_covariationSum_itoIntegral hc (hτ_bi R)
          (fun m ↦ isGridPartition_min hu (hπ m))
          (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
            (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u)) hmesh)
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := hW'.itoIntegral σR) (g := fun s ω ↦ (σR s ω) ^ 2)
      (hW'.ae_continuous_itoIntegral hc (hτ_bi R)) (fun _ _ ↦ sq_nonneg _)
      (hτ_bi R).locallyBrownianIntegrable.ae_integrableOn_sq hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hX, hσ.ae_integrableOn_sq, hqv, hS_ae,
      hW.localItoIntegral_ambientNullAugmentation_indist hc hσ,
      hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσ'
        (hτ_loc.isStoppingTime R) (hτ_bi R), hG_pred_eq.ae_eq_eval t]
      with ω hcX hbω hXω hσsq ⟨hgω, hqvω⟩ hSω hloc_aug hstop hGeq htτ
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    have hqv_X : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω)
        (densityStieltjes (fun _ ↦ sq_nonneg _) hgω) 0 (t : ℝ) atTop
        (fun k i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn
          t.coe_nonneg hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hst := hstop r.toNNReal
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htτ.le)] at hst
      dsimp only [Pi.add_apply]
      rw [hXω r.toNNReal hr_le, ← hloc_aug r.toNNReal, hst, min_eq_left hr_le, integral_Iic_eq_Ioc]
      ring
    have hpath := tendsto_spacetime_ito_isC12 hqv_X t.coe_nonneg hf
    have hXr : Continuous (fun r : ℝ ↦ (r, X r.toNNReal ω)) :=
      continuous_id.prodMk (hcX.comp continuous_real_toNNReal)
    have hf1_cont : ContinuousOn (fun r : ℝ ↦ partial1 f r (X r.toNNReal ω)) (Icc 0 (t : ℝ)) :=
      (hf.isC11.continuous_partial1.comp hXr).continuousOn
    have hf22_cont : ContinuousOn (fun r : ℝ ↦ partial22 f r (X r.toNNReal ω)) (Icc 0 (t : ℝ)) :=
      (hf.continuous_partial22.comp hXr).continuousOn
    rw [Real.toNNReal_coe, Real.toNNReal_zero, intervalIntegral.integral_of_le t.coe_nonneg,
      integral_Ioc_real_eq_nnvolume t hf1_cont,
      setIntegral_densityStieltjes_eq _ hgω t hf22_cont] at hpath
    have hSω' : Tendsto (fun k ↦ ∑ i : Fin (2 ^ (φ (ψ k))),
        partial2 f (uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ)
          (X ((uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ).toNNReal) ω) *
          (X ((uniformNNRealGrid t (φ (ψ k)) i.succ : ℝ).toNNReal) ω -
            X ((uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ).toNNReal) ω)) atTop
        (𝓝 (hW.localItoIntegral (fun s ω' ↦
            partial2 f s (predictableLeftSample X s ω') * σ s ω') t ω +
          ∫ s in Iic t, partial2 f s (X s ω) * b s ω ∂nnvolume)) := by
      rw [← hGeq]; refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [G, Real.toNNReal_coe, uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ]
    have heq := tendsto_nhds_unique hSω' hpath
    have hsq_eq : ∫ s in Ioc 0 t, partial22 f s (X s ω) * (σR s ω) ^ 2 ∂nnvolume =
        ∫ s in Iic t, partial22 f s (X s ω) * (σ s ω) ^ 2 ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [σR]; rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htτ.le)]
    obtain ⟨hI0, hI1, hI2⟩ := integrableOn_isC12_ito_drift hf hcX hbω (hσsq t)
    have hint_split : ∫ s in Iic t, (partial1 f s (X s ω) + partial2 f s (X s ω) * b s ω +
        (1 / 2) * partial22 f s (X s ω) * (σ s ω) ^ 2) ∂nnvolume =
        (∫ s in Iic t, partial1 f s (X s ω) ∂nnvolume) +
        (∫ s in Iic t, partial2 f s (X s ω) * b s ω ∂nnvolume) +
        (1 / 2) * ∫ s in Iic t, partial22 f s (X s ω) * (σ s ω) ^ 2 ∂nnvolume := by
      have h12 : ∫ s in Iic t, (partial1 f s (X s ω) + partial2 f s (X s ω) * b s ω) ∂nnvolume =
          (∫ s in Iic t, partial1 f s (X s ω) ∂nnvolume) +
          (∫ s in Iic t, partial2 f s (X s ω) * b s ω ∂nnvolume) := integral_add hI0 hI1
      have h123 := integral_add (hI0.add hI1) hI2
      dsimp only [Pi.add_apply] at h123
      rw [h123, h12]; simp_rw [mul_assoc]; rw [integral_const_mul]
    simp_rw [Real.toNNReal_coe] at heq; rw [hsq_eq] at heq; rw [hint_split]; linarith
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **Theorem 2.1 (Space-time `IsC12` Itô formula for Brownian semimartingales, finite horizon)**:
for `f ∈ IsC12` and any continuous adapted Brownian semimartingale `X` on `[0, T]`, `P`-a.s. for all
`t ≤ T`, `f(t, X_t) - f(0, X_0)` equals the sum of the local Itô integral of
`∂₂ f(s, X_{s-}) σ_s` and the Lebesgue integral of
`∂₁ f(s, X_s) + ∂₂ f(s, X_s) b_s + (1/2) ∂₂₂ f(s, X_s) σ_s²`. -/
theorem isFilteredPreBrownianReal_ito_formula_isC12 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W X σ b : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ → ℝ} (hf : IsC12 f) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (t : ℝ) (X t ω) - f 0 (X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ partial2 f s (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (partial1 f s (X s ω) + partial2 f s (X s ω) * b s ω +
        (1 / 2) * partial22 f s (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ partial1 f s (X s ω) +
      partial2 f s (X s ω) * b s ω + (1 / 2) * partial22 f s (X s ω) * (σ s ω) ^ 2)
      (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb, hσ.ae_integrableOn_sq] with ω hcX hbω hσsq
    obtain ⟨h0, h1, h2⟩ := integrableOn_isC12_ito_drift hf hcX hbω (hσsq T)
    exact (h0.add h1).add h2
  have hfix (t : ℝ≥0) (ht : t ≤ T) := isFilteredPreBrownianReal_ito_formula_isC12_fixed_time hW hc
    hf t hX_ad hX_cont hσ (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ h ↦
      ((hf.isC00.comp (NNReal.continuous_coe.prodMk h)).sub continuous_const).continuousOn)
    (ae_continuousOn_spacetime_ito_rhs (hW.ae_continuous_localItoIntegral hc
      (isC12_locallyBrownianIntegrable_partial2_comp_mul hf hX_ad hX_cont hσ)) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `isFilteredPreBrownianReal_ito_formula_isC12` where
`partial2 f s (X s ω')` appears directly inside `hW.localItoIntegral`. -/
theorem isFilteredPreBrownianReal_ito_formula_isC12_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W X σ b : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ → ℝ} (hf : IsC12 f) {T : ℝ≥0}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (t : ℝ) (X t ω) - f 0 (X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ partial2 f s (X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (partial1 f s (X s ω) + partial2 f s (X s ω) * b s ω +
        (1 / 2) * partial22 f s (X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
  have hp_pred : IsStronglyPredictable ℱ (fun s ω ↦ partial2 f s (X s ω) * σ s ω) :=
    (isC12_isStronglyPredictable_partial2_comp hf hX_pred).mul hσ.isStronglyPredictable
  have hcongr := hW.localItoIntegral_congr_indist hc
    (isC12_locallyBrownianIntegrable_partial2_comp_mul hf
      (fun t ↦ (hX_pred.stronglyAdapted t).measurable) hX_cont hσ)
    hp_pred fun _ ↦ hX_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [isFilteredPreBrownianReal_ito_formula_isC12 hW hc hf
    (fun t ↦ (hX_pred.stronglyAdapted t).measurable) hX_cont hσ hb hX, hcongr] with ω hito heq t ht
  rw [← heq t]; exact hito t ht

/-- Global all-time space-time `IsC12` Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`). -/
theorem isFilteredPreBrownianReal_ito_formula_isC12_all_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ} (hf : IsC12 f)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X 0 ω + hW.localItoIntegral σ t ω +
      ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (t : ℝ) (X t ω) - f 0 (X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ partial2 f s (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (partial1 f s (X s ω) + partial2 f s (X s ω) * b s ω +
        (1 / 2) * partial22 f s (X s ω) * (σ s ω) ^ 2) ∂nnvolume :=
  ae_forall_nnreal_of_forall_Iic fun N ↦ isFilteredPreBrownianReal_ito_formula_isC12 hW hc hf
    hX_ad hX_cont hσ (hb (N : ℝ≥0)) (hX.mono fun _ h t _ ↦ h t)

/-- **Theorem 2.1 (`IsItoProcess` space-time `IsC12` Itô formula)**: for any continuous Brownian
Itô process `hX` and `f ∈ IsC12`, `P`-a.s. for all `t ≥ 0`, `f(t, X_t) - f(0, X_0)` equals the sum
of the local Itô integral of `∂₂ f(s, X_s) σ_s` and the Lebesgue integral of
`∂₁ f(s, X_s) + ∂₂ f(s, X_s) μ_s + (1/2) ∂₂₂ f(s, X_s) σ_s²`. -/
theorem isItoProcess_ito_formula_isC12 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : ProbabilityTheory.IsItoProcess ℱ W P X μ σ) {f : ℝ → ℝ → ℝ} (hf : IsC12 f) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (t : ℝ) (X t ω) - f 0 (X 0 ω) =
      hX.isFilteredPreBrownian.localItoIntegral (fun s ω' ↦ partial2 f s (X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (partial1 f s (X s ω) + partial2 f s (X s ω) * μ s ω +
        (1 / 2) * partial22 f s (X s ω) * (σ s ω) ^ 2) ∂nnvolume :=
  ae_forall_nnreal_of_forall_Iic fun N ↦ isFilteredPreBrownianReal_ito_formula_isC12_predictable
    hX.isFilteredPreBrownian hX.ae_continuous_W hf hX.isStronglyPredictable_X
    hX.ae_continuous_X hX.locallyBrownianIntegrable_diff
    (hX.ae_integrableOn_drift.mono fun _ h ↦ (integrableOn_Iic_iff_Ioc N).mpr (h N))
    (hX.eq_indist.mono fun _ h t _ ↦ by rw [h t, integral_Iic_eq_Ioc]; ring)

/-- **Theorem 2.1 (`IsItoProcess` closure under `IsC12` space-time composition)**:
`(t, ω) ↦ f t (X t ω)` is a continuous Brownian Itô process with drift
`∂₁ f(t, X_t) + ∂₂ f(t, X_t) μ_t + (1/2) ∂₂₂ f(t, X_t) σ_t²` and diffusion `∂₂ f(t, X_t) σ_t`. -/
theorem isItoProcess_comp_isC12 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : ProbabilityTheory.IsItoProcess ℱ W P X μ σ) {f : ℝ → ℝ → ℝ} (hf : IsC12 f) :
    ProbabilityTheory.IsItoProcess ℱ W P (fun t ω ↦ f (t : ℝ) (X t ω))
      (fun t ω ↦ partial1 f t (X t ω) + partial2 f t (X t ω) * μ t ω +
        (1 / 2) * partial22 f t (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ partial2 f t (X t ω) * σ t ω) := by
  have hpair := (measurable_predictable_coe_fst ℱ).prodMk hX.isStronglyPredictable_X.measurable
  have hp2_pred := isC12_isStronglyPredictable_partial2_comp hf hX.isStronglyPredictable_X
  refine ⟨hX.isFilteredPreBrownian, hX.ae_continuous_W,
    hf.isC00.stronglyMeasurable.comp_measurable hpair,
    hX.ae_continuous_X.mono fun _ hcX ↦ hf.isC00.comp (NNReal.continuous_coe.prodMk hcX),
    ((hf.isC11.continuous_partial1.stronglyMeasurable.comp_measurable hpair).add
      (hp2_pred.mul hX.stronglyPredictable_drift)).add
      (((hf.continuous_partial22.stronglyMeasurable.comp_measurable hpair).const_mul (1 / 2)).mul
        (hX.locallyBrownianIntegrable_diff.isStronglyPredictable.pow 2)), ?_,
    hX.locallyBrownianIntegrable_diff.mul_continuous_predictable hp2_pred (hX.ae_continuous_X.mono
      fun _ hcω ↦ hf.isC11.continuous_partial2.comp (NNReal.continuous_coe.prodMk hcω)), ?_⟩
  · filter_upwards [hX.ae_continuous_X, hX.ae_integrableOn_drift,
      hX.locallyBrownianIntegrable_diff.ae_integrableOn_sq] with ω hcX hμω hσsq T
    obtain ⟨h0, h1, h2⟩ := integrableOn_isC12_ito_drift hf hcX
      ((integrableOn_Iic_iff_Ioc T).mpr (hμω T)) (hσsq T)
    exact (integrableOn_Iic_iff_Ioc T).mp ((h0.add h1).add h2)
  · filter_upwards [isItoProcess_ito_formula_isC12 hX hf] with ω hito t
    have ht := hito t; rw [← integral_Iic_eq_Ioc, NNReal.coe_zero]; linarith

end StochasticIto

end Papers.arxiv_2101_03250
