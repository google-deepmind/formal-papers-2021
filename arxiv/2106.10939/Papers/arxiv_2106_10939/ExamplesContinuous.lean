module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10939.BolthausenRegime
public import Papers.arxiv_2106_10939.DiscreteRegime
public import Papers.arxiv_2106_10939.KingmanBoundary
public import TauCeti.Probability.Distributions.Pareto.Basic

import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Continuous-Tail Examples: Pareto, Log-Power, and Boundary $\alpha = 0$

This module formalizes the three continuous-tail examples from Section 3 of
Thierry Huillet and Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher
models* (`arXiv:2106.10939v2`):

1. **Example 1 (`\label{pareto}`, Pareto distribution)**: canonical `paretoMeasure 1 α` model,
   exact power moments $\mathbb{E}[X^p] = \alpha / (\alpha - p)$ ($p < \alpha$), $\ell^*(x) =
   \log x$, and all five coalescent attraction regimes ($\alpha > 2$, $\alpha = 2$,
   $1 < \alpha < 2$, $\alpha = 1$, $0 < \alpha < 1$) with simplified $c_N$ asymptotics.
2. **Example 2 (Log-power slowly varying tail)**: $\ell(x) = c (\log x)^{\beta - 1}$ ($x \ge
   \mathrm{e}$, extended positively below $\mathrm{e}$), local integrability on $[1, \infty)$,
   slow variation, $\ell^*(x) \sim (c/\beta)(\log x)^\beta$, all six coalescent regimes,
   explicit model construction (`exists_logPower_model`) for $\alpha > 0$ or $\alpha = 0, \beta \in
   (0, 1)$, and non-existence for $\alpha = 0, \beta \ge 1$.
3. **Example 6 (Boundary case $\alpha = 0$)**: explicit measure `logInvTailMeasure β` with
   $\mathbb{P}(X > x) = (1 + \log x)^{-\beta}$ ($x \ge 1$, $\beta > 0$), `HasRegularTail` with
   $\ell(x) = (\log x)^{-\beta}$, discrete star-shaped attraction, and $c_N \to 1$.

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2106_10939`:

* Example 1: `isIIDPosSeq_pareto`, `hasRegularTail_pareto`, `integrable_rpow_pareto_iff`,
  `integral_rpow_pareto`, `meanX_pareto`, `secondMomentX_pareto`, `logIntegralStar_one_eq_log`,
  `pareto_regime_gt_two`, `pareto_regime_two`, `pareto_regime_Ioo_one_two`, `pareto_regime_one`,
  `pareto_regime_Ioo_zero_one`.
* Example 2: `logPowerEll`, `isSlowlyVarying_logPowerEll`, `hasRegularTail_logPowerEll_iff`,
  `logIntegralStar_logPowerEll_isEquivalent`, `tendsto_logIntegralStar_logPowerEll`,
  `logPower_regime_gt_two`, `logPower_regime_two`, `logPower_regime_Ioo_one_two`,
  `logPower_regime_one`, `logPower_regime_Ioo_zero_one`, `logPower_regime_zero`,
  `exists_logPower_model`, `not_hasRegularTail_zero_logPower_of_one_le`.
* Example 6: `logInvTailDensity`, `logInvTailMeasure`, `isProbabilityMeasure_logInvTailMeasure`,
  `logInvTailMeasure_real_Ioi`, `isIIDPosSeq_logInvTail`, `hasRegularTail_logInvTail`,
  `logInvTail_regime_zero`.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 3 (`\label{examples}`,
  Example 1 lines 551–594, Example 2 lines 598–626, Example 6 lines 719–724).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-! ### 0. Shared Infinite-Mean and CDF Tail Helpers -/

section Helpers

private lemma tail_real_eq_one_sub_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν] (x : ℝ) :
    ν.real (Ioi x) = 1 - cdf ν x := by
  rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

private lemma not_integrable_of_hasRegularTail_one_of_tendsto_logIntegralStar
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume)
    (hdiv : Tendsto (logIntegralStar ℓ) atTop atTop) : ¬ Integrable (X 0) μ := by
  intro hint
  let ν := lawX μ X
  have hprob : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  have hν_nonneg : ∀ᵐ x ∂ν, (0 : ℝ) ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Iio 0 by ext; simp]
    exact hX.lawX_Iio_zero
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := by
    rw [show ν = Measure.map (X 0) μ from lawX_def μ X]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (hX.measurable 0).aemeasurable).mpr hint
  have hmean_eq : ∫ x : ℝ, x ∂ν = meanX μ X :=
    (integral_comp_X_zero hX measurable_id).symm.trans (meanX_def μ X).symm
  have hratio : Tendsto (fun t : ℝ ↦ ν.real (Ioi t) / (ℓ t / t)) atTop (𝓝 1) :=
    ((isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun t ht0 ↦
      mul_ne_zero (Real.rpow_pos_of_pos ht0 (-1 : ℝ)).ne' (ht.pos t ht0).ne')).mp
      (ht.lawX_tail_equiv hX)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by
        dsimp only [Pi.div_apply, ν]; rw [Real.rpow_neg_one, inv_mul_eq_div])
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((hratio.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two)).and
      (eventually_ge_atTop (1 : ℝ)))
  have hT₀1 : 1 ≤ T₀ := (hT₀ T₀ le_rfl).2
  have hloc_div : LocallyIntegrableOn (fun t : ℝ ↦ ℓ t / t) (Ici 1) volume := by
    rw [show (fun t : ℝ ↦ ℓ t / t) = fun t ↦ t⁻¹ * ℓ t from funext fun _ ↦ by ring]
    exact hloc.continuousOn_mul (continuousOn_inv₀.mono fun _ (h : 1 ≤ _) ↦
      (zero_lt_one.trans_le h).ne') isClosed_Ici.isLocallyClosed
  have hint_tail : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ ν.real (Ioi t)) volume a b :=
    fun _ _ ↦ Antitone.intervalIntegrable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  have hint_ℓ : ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b →
      IntervalIntegrable (fun t ↦ ℓ t / t) volume a b := fun {a b} ha hb ↦
    intervalIntegrable_iff.mpr ((hloc_div.integrableOn_compact_subset
      (fun _ (h : _ ∈ uIcc a b) ↦ (le_min ha hb).trans h.1) isCompact_uIcc).mono_set
      uIoc_subset_uIcc)
  have hbound : ∀ T ≥ T₀, (1 / 2 : ℝ) * (logIntegralStar ℓ T - logIntegralStar ℓ T₀) ≤
      2 * meanX μ X - ∫ t in (0 : ℝ)..T₀, ν.real (Ioi t) := fun T hT ↦ by
    have hT0 : 0 ≤ T := (zero_le_one.trans hT₀1).trans hT
    have h1 : ∫ x in Iic T, x ∂ν ≤ meanX μ X := by
      rw [← hmean_eq]
      exact setIntegral_le_integral hint_id hν_nonneg
    have h2 : T * ν.real (Ioi T) ≤ meanX μ X := by
      have hconst : T * ν.real (Ioi T) = ∫ _ in Ioi T, T ∂ν := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hmono : ∫ _ in Ioi T, T ∂ν ≤ ∫ x in Ioi T, x ∂ν :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hint_id.integrableOn measurableSet_Ioi fun _ (hx : T < _) ↦ hx.le
      have hle : ∫ x in Ioi T, x ∂ν ≤ ∫ x : ℝ, x ∂ν :=
        setIntegral_le_integral hint_id hν_nonneg
      linarith [hconst, hmono, hle, hmean_eq]
    have hset := setIntegral_Iic_id_eq hX.lawX_Iio_zero hT0
    have hm_le : ∫ t in (0 : ℝ)..T, ν.real (Ioi t) ≤ 2 * meanX μ X := by linarith
    have hsplit_m : ∫ t in (0 : ℝ)..T, ν.real (Ioi t) =
        (∫ t in (0 : ℝ)..T₀, ν.real (Ioi t)) + ∫ t in T₀..T, ν.real (Ioi t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_tail 0 T₀) (hint_tail T₀ T)).symm
    have hsplit_s : logIntegralStar ℓ T - logIntegralStar ℓ T₀ = ∫ t in T₀..T, ℓ t / t := by
      simp only [logIntegralStar_apply]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hint_ℓ le_rfl hT₀1) (hint_ℓ hT₀1 (hT₀1.trans hT))]
    have hmono : (1 / 2 : ℝ) * ∫ t in T₀..T, ℓ t / t ≤ ∫ t in T₀..T, ν.real (Ioi t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT
        ((hint_ℓ hT₀1 (hT₀1.trans hT)).const_mul (1 / 2)) (hint_tail T₀ T) fun t ht_u ↦ ?_
      obtain ⟨h_mem, ht1⟩ := hT₀ t ht_u.1
      have hden : 0 < ℓ t / t :=
        div_pos (ht.pos t (zero_lt_one.trans_le ht1)) (zero_lt_one.trans_le ht1)
      exact (le_div_iff₀ hden).mp h_mem.1.le
    rw [hsplit_s]; linarith
  obtain ⟨T, hT_ge, hT_gt⟩ := ((eventually_ge_atTop T₀).and (hdiv.eventually (eventually_gt_atTop
    (logIntegralStar ℓ T₀ + 2 * (2 * meanX μ X - ∫ t in (0 : ℝ)..T₀, ν.real (Ioi t)))))).exists
  linarith [hbound T hT_ge]

end Helpers

/-! ### 1. Example 1: Pareto Distribution -/

section ParetoExample

/-- For $\alpha > 0$, the canonical i.i.d. sequence with marginal `paretoMeasure 1 α` is an
`IsIIDPosSeq`. -/
theorem isIIDPosSeq_pareto {α : ℝ} (hα : 0 < α) :
    IsIIDPosSeq (canonicalIIDMeasure (paretoMeasure 1 α)) canonicalIIDSeq := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  exact isIIDPosSeq_canonicalIID
    ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun _ hx ↦ zero_lt_one.trans_le hx)

/-- The canonical Pareto($1, \alpha$) sequence satisfies `HasRegularTail` with exponent $\alpha$ and
constant slowly varying function $\ell \equiv 1$. -/
theorem hasRegularTail_pareto {α : ℝ} (hα : 0 < α) :
    HasRegularTail (canonicalIIDMeasure (paretoMeasure 1 α)) canonicalIIDSeq α (fun _ ↦ 1) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hX := isIIDPosSeq_pareto hα
  refine ⟨measurable_const, fun _ _ ↦ zero_lt_one, isSlowlyVarying_const zero_lt_one, ?_⟩
  refine EventuallyEq.isEquivalent ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  have hlaw : (canonicalIIDMeasure (paretoMeasure 1 α)).real {ω | x < canonicalIIDSeq 0 ω} =
      (paretoMeasure 1 α).real (Ioi x) := by
    have h1 := congr_arg (fun m : Measure ℝ ↦ m.real (Ioi x))
      (lawX_canonicalIID (paretoMeasure 1 α))
    rw [lawX_def, Measure.real_def, Measure.map_apply (hX.measurable 0) measurableSet_Ioi] at h1
    simp only [Set.preimage, Set.mem_Ioi] at h1
    rw [Measure.real_def]
    exact h1
  dsimp only
  rw [hlaw, tail_real_eq_one_sub_cdf, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα x,
    ite_eq_right (not_lt.mpr hx), sub_sub_cancel, one_div, Real.inv_rpow (zero_le_one.trans hx),
    ← Real.rpow_neg (zero_le_one.trans hx), mul_one]

/-- Real-power integrability criterion for the canonical Pareto($1, \alpha$) model:
$\mathbb{E}[X_0^p] < \infty \iff p < \alpha$. -/
theorem integrable_rpow_pareto_iff {α : ℝ} (hα : 0 < α) (p : ℝ) :
    Integrable (fun ω ↦ (canonicalIIDSeq 0 ω) ^ p) (canonicalIIDMeasure (paretoMeasure 1 α)) ↔
      p < α := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hX := isIIDPosSeq_pareto hα
  have h1 : Integrable (fun x : ℝ ↦ x ^ p)
      (Measure.map (canonicalIIDSeq 0) (canonicalIIDMeasure (paretoMeasure 1 α))) ↔
      Integrable ((fun x : ℝ ↦ x ^ p) ∘ canonicalIIDSeq 0)
        (canonicalIIDMeasure (paretoMeasure 1 α)) :=
    integrable_map_measure (continuous_id.measurable.pow_const p).aestronglyMeasurable
      (hX.measurable 0).aemeasurable
  rw [← lawX_def, lawX_canonicalIID] at h1
  exact h1.symm.trans (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hα p)

/-- Exact real-power moment of the canonical Pareto($1, \alpha$) model:
$\mathbb{E}[X_0^p] = \alpha / (\alpha - p)$ for $p < \alpha$. -/
theorem integral_rpow_pareto {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : p < α) :
    ∫ ω, (canonicalIIDSeq 0 ω) ^ p ∂canonicalIIDMeasure (paretoMeasure 1 α) = α / (α - p) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hX := isIIDPosSeq_pareto hα
  rw [integral_comp_X_zero hX (g := fun x : ℝ ↦ x ^ p) (continuous_id.measurable.pow_const p),
    lawX_canonicalIID, TauCeti.Probability.integral_rpow_paretoMeasure zero_lt_one hα hp,
    Real.one_rpow, mul_one]

/-- First moment of the canonical Pareto($1, \alpha$) model for $\alpha > 1$:
$\mu = \mathbb{E}[X_0] = \alpha / (\alpha - 1)$. -/
theorem meanX_pareto {α : ℝ} (hα : 1 < α) :
    meanX (canonicalIIDMeasure (paretoMeasure 1 α)) canonicalIIDSeq = α / (α - 1) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (zero_lt_one.trans hα)
  have hX := isIIDPosSeq_pareto (zero_lt_one.trans hα)
  rw [meanX_def, integral_comp_X_zero hX (g := fun x : ℝ ↦ x) measurable_id, lawX_canonicalIID,
    TauCeti.Probability.integral_id_paretoMeasure zero_lt_one hα, mul_one]

/-- Second moment of the canonical Pareto($1, \alpha$) model for $\alpha > 2$:
$\rho = \mathbb{E}[X_0^2] = \alpha / (\alpha - 2)$. -/
theorem secondMomentX_pareto {α : ℝ} (hα : 2 < α) :
    secondMomentX (canonicalIIDMeasure (paretoMeasure 1 α)) canonicalIIDSeq = α / (α - 2) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have hX := isIIDPosSeq_pareto (by linarith)
  rw [secondMomentX_def, integral_comp_X_zero hX (continuous_pow 2).measurable, lawX_canonicalIID,
    TauCeti.Probability.integral_sq_paretoMeasure zero_lt_one hα, one_pow, mul_one]

/-- Exact log-integral formula for constant $\ell \equiv 1$: $\ell^*(x) = \log x$ for $x \ge 1$. -/
theorem logIntegralStar_one_eq_log {x : ℝ} (hx : 1 ≤ x) :
    logIntegralStar (fun _ ↦ 1) x = Real.log x := by
  rw [logIntegralStar_apply, intervalIntegral.integral_congr (g := fun t : ℝ ↦ t⁻¹)
    (fun _ _ ↦ one_div _), integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx), div_one]

/-- **Example 1 ($\alpha > 2$)**: Kingman coalescent attraction, $c_N \sim
\frac{(\alpha - 1)^2}{\alpha (\alpha - 2) N}$, and $c_N \to 0$. -/
theorem pareto_regime_gt_two {α : ℝ} (hα : 2 < α) :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (paretoMeasure 1 α)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 α))
          canonicalIIDSeq (N + 1))
        kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 α))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ (α - 1) ^ 2 / (α * (α - 2) * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 α))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have hX := isIIDPosSeq_pareto (by linarith)
  have ht := hasRegularTail_pareto (by linarith : 0 < α)
  obtain ⟨hdoa, hc, hc0⟩ := hX.theorem1_part_i_of_hasRegularTail ht hα
  refine ⟨hdoa, hc.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ ?_)), hc0⟩
  rw [meanX_pareto (one_lt_two.trans hα), secondMomentX_pareto hα]
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  have hα2 : α - 2 ≠ 0 := by linarith
  field_simp [hα0, hα1, hα2]

/-- **Example 1 ($\alpha = 2$)**: Kingman coalescent attraction, $c_N \sim \frac{\log N}{2 N}$,
and $c_N \to 0$. -/
theorem pareto_regime_two :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (paretoMeasure 1 2)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 2))
          canonicalIIDSeq (N + 1))
        kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 2))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ Real.log (N : ℝ) / (2 * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 2))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one two_pos
  have hX := isIIDPosSeq_pareto two_pos
  have ht := hasRegularTail_pareto two_pos
  have hloc : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 1) volume :=
    locallyIntegrableOn_const (1 : ℝ)
  have hdiv : Tendsto (logIntegralStar (fun _ ↦ 1)) atTop atTop :=
    Real.tendsto_log_atTop.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
      (logIntegralStar_one_eq_log hx).symm)
  obtain ⟨hdoa, hc, hc0⟩ := hX.theorem1_part_ii_divergent ht hloc hdiv
  refine ⟨hdoa, hc.trans (EventuallyEq.isEquivalent ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)),
    hc0⟩
  have hμ : meanX (canonicalIIDMeasure (paretoMeasure 1 2)) canonicalIIDSeq = 2 := by
    rw [meanX_pareto one_lt_two]; norm_num
  dsimp only
  rw [logIntegralStar_one_eq_log (by exact_mod_cast hN), hμ]; ring

/-- **Example 1 ($1 < \alpha < 2$)**: $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent attraction,
$c_N \sim \frac{\Gamma(2-\alpha)\Gamma(\alpha+1)}{(\alpha / (\alpha - 1))^\alpha N^{\alpha - 1}}$,
and $c_N \to 0$. -/
theorem pareto_regime_Ioo_one_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (paretoMeasure 1 α)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 α))
          canonicalIIDSeq (N + 1))
        (betaCoalescentLaw α) ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 α))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ Real.Gamma (2 - α) * Real.Gamma (α + 1) /
          ((α / (α - 1)) ^ α * (N : ℝ) ^ (α - 1)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 α))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (zero_lt_one.trans hα1)
  have hX := isIIDPosSeq_pareto (zero_lt_one.trans hα1)
  have ht := hasRegularTail_pareto (zero_lt_one.trans hα1)
  refine ⟨hX.inContinuousDomainOfAttraction_beta_of_hasRegularTail ht hα1 hα2,
    (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo ht hα1 hα2).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ ?_)),
    hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo ht hα1 hα2⟩
  rw [meanX_pareto hα1, Real.rpow_neg (div_pos (zero_lt_one.trans hα1) (sub_pos.mpr hα1)).le]
  ring

/-- **Example 1 ($\alpha = 1$)**: Bolthausen–Sznitman (`= betaCoalescentLaw 1`) attraction,
$a_N = N \log N$ satisfying $\ell^*(a_N) \sim a_N / N$, $c_N \sim 1 / \log N$, and $c_N \to 0$. -/
theorem pareto_regime_one :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (paretoMeasure 1 1)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 1))
          canonicalIIDSeq (N + 1))
        bolthausenSznitmanCoalescentLaw ∧
      InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (paretoMeasure 1 1)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 1))
          canonicalIIDSeq (N + 1))
        (betaCoalescentLaw 1) ∧
      ((fun N : ℕ ↦ logIntegralStar (fun _ ↦ 1) ((N : ℝ) * Real.log (N : ℝ))) ~[atTop]
        (fun N : ℕ ↦ ((N : ℝ) * Real.log (N : ℝ)) / (N : ℝ))) ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 1))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ 1 / Real.log (N : ℝ))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 1))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hX := isIIDPosSeq_pareto zero_lt_one
  have ht := hasRegularTail_pareto zero_lt_one
  have hloc : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 1) volume :=
    locallyIntegrableOn_const (1 : ℝ)
  have hnot : ¬ Integrable (canonicalIIDSeq 0) (canonicalIIDMeasure (paretoMeasure 1 1)) := by
    simpa only [Real.rpow_one] using
      (integrable_rpow_pareto_iff zero_lt_one 1).not.mpr (lt_irrefl 1)
  let a : ℕ → ℝ := fun N ↦ if N ≤ 1 then 1 else (N : ℝ) * Real.log (N : ℝ)
  have ha_pos : ∀ N : ℕ, 0 < a N := fun N ↦ by
    dsimp only [a]; split_ifs with h
    · exact zero_lt_one
    · have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      exact mul_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)
  have ha_eq : a =ᶠ[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ) :=
    (eventually_ge_atTop 2).mono fun N hN ↦ by dsimp only [a]; simp [show ¬ N ≤ 1 by omega]
  have ha_top : Tendsto a atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ha_eq.symm)
  have hlogN_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_log_zero : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 0) :=
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlogN_top).congr
      (fun _ ↦ by simp only [Function.comp_apply, id_eq])
  have hlog_a_eq : (fun N : ℕ ↦ Real.log (a N)) ~[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) := by
    refine isEquivalent_of_tendsto_one ?_
    have hlim : Tendsto (fun N : ℕ ↦ 1 + Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        atTop (𝓝 1) := by simpa only [add_zero] using tendsto_const_nhds.add hlog_log_zero
    refine hlim.congr' ((eventually_ge_atTop 3).mono fun N hN ↦ ?_)
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have haN : a N = (N : ℝ) * Real.log (N : ℝ) := by
      dsimp only [a]; simp [show ¬ N ≤ 1 by omega]
    dsimp only [Pi.div_apply]
    rw [haN, Real.log_mul hN0.ne' hlog_pos.ne', add_div, div_self hlog_pos.ne', add_comm]
  have ha_asy : (fun N : ℕ ↦ logIntegralStar (fun _ ↦ 1) (a N)) ~[atTop]
      (fun N : ℕ ↦ a N / (N : ℝ)) := by
    have h1 : (fun N : ℕ ↦ logIntegralStar (fun _ ↦ 1) (a N)) ~[atTop]
        (fun N : ℕ ↦ Real.log (a N)) :=
      EventuallyEq.isEquivalent ((ha_top.eventually (eventually_ge_atTop (1 : ℝ))).mono
        fun N hN ↦ logIntegralStar_one_eq_log hN)
    refine (h1.trans hlog_a_eq).trans (EventuallyEq.isEquivalent
      ((eventually_ge_atTop 2).mono fun N hN ↦ ?_))
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have haN : a N = (N : ℝ) * Real.log (N : ℝ) := by
      dsimp only [a]; simp [show ¬ N ≤ 1 by omega]
    dsimp only
    rw [haN, mul_div_cancel_left₀ _ hN0]
  have hc_a :=
    (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean ht hloc hnot
      ha_pos ha_top ha_asy).1
  have hstar_asy : (fun N : ℕ ↦ logIntegralStar (fun _ ↦ 1) (a N)) ~[atTop]
      (fun N : ℕ ↦ Real.log (N : ℝ)) :=
    (EventuallyEq.isEquivalent ((ha_top.eventually (eventually_ge_atTop (1 : ℝ))).mono
      fun N hN ↦ logIntegralStar_one_eq_log hN)).trans hlog_a_eq
  have hc_log : (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 1))
      canonicalIIDSeq N) ~[atTop] (fun N : ℕ ↦ 1 / Real.log (N : ℝ)) :=
    hc_a.trans ((IsEquivalent.refl (u := fun _ ↦ (1 : ℝ))).div hstar_asy)
  have hdoa := hX.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail ht
  have hlaw_eq : betaCoalescentLaw 1 = bolthausenSznitmanCoalescentLaw :=
    funext ProbabilityTheory.betaCoalescentLaw_one_eq_bolthausenSznitman
  refine ⟨hdoa, hlaw_eq ▸ hdoa, ?_, hc_log,
    hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one ht⟩
  exact (ha_asy.congr_left (ha_eq.mono fun _ hN ↦ by dsimp only; rw [hN])).congr_right
    (ha_eq.mono fun _ hN ↦ by dsimp only; rw [hN])

/-- **Example 1 ($0 < \alpha < 1$)**: discrete-time $\mathrm{PD}(\alpha, 0)$-coalescent attraction
and $c_N \to 1 - \alpha$. -/
theorem pareto_regime_Ioo_zero_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    InDiscreteDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (paretoMeasure 1 α)) canonicalIIDSeq (N + 1))
        (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (paretoMeasure 1 α))
        canonicalIIDSeq N) atTop (𝓝 (1 - α)) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hX := isIIDPosSeq_pareto hα0
  have ht := hasRegularTail_pareto hα0
  exact ⟨hX.inDiscreteDomainOfAttraction_poissonDirichletZero_of_hasRegularTail hα0 hα1 ht,
    hX.tendsto_modelCoalescenceProb_of_hasRegularTail_Ioo_zero_one hα0 hα1 ht⟩

end ParetoExample

/-! ### 2. Example 2: Log-Power Slowly Varying Tail -/

section LogPowerExample

/-- Slowly varying log-power factor $\ell(x) = c (\log x)^{\beta - 1}$ for $x \ge \mathrm{e}$,
extended by the positive constant $c$ for $x < \mathrm{e}$ so that $\ell$ is measurable,
positive everywhere, and locally integrable on $[1, \infty)$ for all $\beta > 0$. -/
noncomputable def logPowerEll (c β x : ℝ) : ℝ :=
  if Real.exp 1 ≤ x then c * (Real.log x) ^ (β - 1) else c

lemma logPowerEll_def (c β : ℝ) :
    logPowerEll c β = fun x : ℝ ↦ if Real.exp 1 ≤ x then c * (Real.log x) ^ (β - 1) else c := by
  rfl

@[simp, grind =]
lemma logPowerEll_apply (c β x : ℝ) :
    logPowerEll c β x = if Real.exp 1 ≤ x then c * (Real.log x) ^ (β - 1) else c := by rfl

lemma logPowerEll_of_exp_le (c β : ℝ) {x : ℝ} (hx : Real.exp 1 ≤ x) :
    logPowerEll c β x = c * (Real.log x) ^ (β - 1) := by
  simp only [logPowerEll_apply, hx, ↓reduceIte]

lemma logPowerEll_of_lt_exp (c β : ℝ) {x : ℝ} (hx : x < Real.exp 1) :
    logPowerEll c β x = c := by
  simp only [logPowerEll_apply, not_le.mpr hx, ↓reduceIte]

lemma logPowerEll_pos {c : ℝ} (hc : 0 < c) (β x : ℝ) : 0 < logPowerEll c β x := by
  rw [logPowerEll_apply]
  split_ifs with h
  · have hlog : 1 ≤ Real.log x :=
      (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h)).mpr h
    exact mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _)
  · exact hc

lemma measurable_logPowerEll (c β : ℝ) : Measurable (logPowerEll c β) := by
  rw [logPowerEll_def]
  exact Measurable.ite measurableSet_Ici
    (measurable_const.mul (Real.measurable_log.pow_const _)) measurable_const

/-- Local integrability of `logPowerEll c β` on $[1, \infty)$ for all $c, \beta \in \mathbb{R}$. -/
theorem locallyIntegrableOn_logPowerEll (c β : ℝ) :
    LocallyIntegrableOn (logPowerEll c β) (Ici 1) volume := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro K hKsub hKcomp
  rcases eq_empty_or_nonempty K with rfl | hKne
  · exact integrableOn_empty
  obtain ⟨B, hB⟩ := hKcomp.bddAbove
  let M : ℝ := max (Real.exp 1) B
  have hsub : K ⊆ Ico 1 (Real.exp 1) ∪ Icc (Real.exp 1) M := fun x hx ↦ by
    rcases lt_or_ge x (Real.exp 1) with hlt | hge
    · exact Or.inl ⟨hKsub hx, hlt⟩
    · exact Or.inr ⟨hge, (hB hx).trans (le_max_right _ _)⟩
  have hint1 : IntegrableOn (logPowerEll c β) (Ico 1 (Real.exp 1)) volume :=
    ((integrableOn_const (hs := measure_Ico_lt_top.ne) (C := c)).congr_fun
      (fun x hx ↦ (logPowerEll_of_lt_exp c β hx.2).symm) measurableSet_Ico)
  have hlog_cont : ContinuousOn Real.log (Icc (Real.exp 1) M) :=
    continuousOn_id.log fun _ hx ↦ ((Real.exp_pos 1).trans_le hx.1).ne'
  have hcont2 : ContinuousOn (fun x : ℝ ↦ c * (Real.log x) ^ (β - 1)) (Icc (Real.exp 1) M) :=
    continuousOn_const.mul (hlog_cont.rpow_const fun x hx ↦ Or.inl (by
      have hlog : 1 ≤ Real.log x :=
        (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx.1)).mpr hx.1
      exact (zero_lt_one.trans_le hlog).ne'))
  have hint2 : IntegrableOn (logPowerEll c β) (Icc (Real.exp 1) M) volume :=
    hcont2.integrableOn_Icc.congr_fun
      (fun x hx ↦ (logPowerEll_of_exp_le c β hx.1).symm) measurableSet_Icc
  exact (hint1.union hint2).mono_set hsub

/-- Slow variation of `logPowerEll c β` at $+\infty$ for every $c > 0$ and
$\beta \in \mathbb{R}$. -/
theorem isSlowlyVarying_logPowerEll {c : ℝ} (hc : 0 < c) (β : ℝ) :
    IsSlowlyVarying (logPowerEll c β) :=
  ((isSlowlyVarying_log.rpow_const (β - 1)).const_mul hc).congr
    ((eventually_ge_atTop (Real.exp 1)).mono fun _ hx ↦ (logPowerEll_of_exp_le c β hx).symm)

/-- Equivalence between `HasRegularTail` for `fun x ↦ if 1 < x then c * (Real.log x) ^ (β - 1)
else c` and `HasRegularTail` for `logPowerEll c β`. -/
theorem hasRegularTail_logPowerEll_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {α c β : ℝ} (hc : 0 < c) :
    HasRegularTail μ X α (fun x : ℝ ↦ if 1 < x then c * (Real.log x) ^ (β - 1) else c) ↔
      HasRegularTail μ X α (logPowerEll c β) := by
  let ℓ₀ : ℝ → ℝ := fun x ↦ if 1 < x then c * (Real.log x) ^ (β - 1) else c
  have heq : ℓ₀ =ᶠ[atTop] logPowerEll c β :=
    (eventually_ge_atTop (Real.exp 1)).mono fun x hx ↦ by
      have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
      dsimp only [ℓ₀]; rw [ite_eq_left hx1, logPowerEll_of_exp_le c β hx]
  have hℓ₀_meas : Measurable ℓ₀ := Measurable.ite measurableSet_Ioi
    (measurable_const.mul (Real.measurable_log.pow_const _)) measurable_const
  have hℓ₀_pos : ∀ x > 0, 0 < ℓ₀ x := fun x _ ↦ by
    dsimp only [ℓ₀]; split_ifs with h
    · exact mul_pos hc (Real.rpow_pos_of_pos (Real.log_pos h) _)
    · exact hc
  constructor <;> intro ht
  · exact ⟨measurable_logPowerEll c β, fun x _ ↦ logPowerEll_pos hc β x,
      isSlowlyVarying_logPowerEll hc β,
      ht.tail_equiv.trans (EventuallyEq.isEquivalent
        (heq.mono fun x hx ↦ by dsimp only [ℓ₀] at hx ⊢; rw [hx]))⟩
  · exact ⟨hℓ₀_meas, hℓ₀_pos, ht.slowlyVarying.congr heq.symm,
      ht.tail_equiv.trans (EventuallyEq.isEquivalent
        (heq.symm.mono fun x hx ↦ by dsimp only [ℓ₀] at hx ⊢; rw [hx]))⟩

/-- Exact formula for $\ell^*(x) = \int_1^x (\ell(t)/t)\,\mathrm{d}t$ for `logPowerEll c β`
when $x \ge \mathrm{e}$ and $\beta \ne 0$:
$\ell^*(x) = c - c / \beta + (c / \beta) (\log x)^\beta$. -/
theorem logIntegralStar_logPowerEll_of_exp_le (c : ℝ) {β : ℝ} (hβ : β ≠ 0) {x : ℝ}
    (hx : Real.exp 1 ≤ x) :
    logIntegralStar (logPowerEll c β) x = c - c / β + (c / β) * (Real.log x) ^ β := by
  have he1 : (1 : ℝ) ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
  have hloc_div : LocallyIntegrableOn (fun t : ℝ ↦ logPowerEll c β t / t) (Ici 1) volume := by
    rw [show (fun t : ℝ ↦ logPowerEll c β t / t) = fun t ↦ t⁻¹ * logPowerEll c β t
      from funext fun _ ↦ by ring]
    exact (locallyIntegrableOn_logPowerEll c β).continuousOn_mul
      (continuousOn_inv₀.mono fun _ (h : 1 ≤ _) ↦ (zero_lt_one.trans_le h).ne')
      isClosed_Ici.isLocallyClosed
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ logPowerEll c β t / t) volume 1 (Real.exp 1) :=
    intervalIntegrable_iff.mpr ((hloc_div.integrableOn_compact_subset
      (fun _ (h : _ ∈ uIcc 1 (Real.exp 1)) ↦ (le_min le_rfl he1).trans h.1)
      isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ logPowerEll c β t / t) volume (Real.exp 1) x :=
    intervalIntegrable_iff.mpr ((hloc_div.integrableOn_compact_subset
      (fun _ (h : _ ∈ uIcc (Real.exp 1) x) ↦ (le_min he1 (he1.trans hx)).trans h.1)
      isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hpart1 : ∫ t in (1 : ℝ)..Real.exp 1, logPowerEll c β t / t = c := by
    have hae : (fun t : ℝ ↦ logPowerEll c β t / t) =ᵐ[volume.restrict (Ioc 1 (Real.exp 1))]
        fun t ↦ c * t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (Real.exp 1))] with t ht hne
      rw [logPowerEll_of_lt_exp c β (lt_of_le_of_ne ht.2 hne), div_eq_mul_inv]
    rw [intervalIntegral.integral_of_le he1, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le he1, intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one (Real.exp_pos 1), div_one, Real.log_exp, mul_one]
  have hpart2 : ∫ t in Real.exp 1..x, logPowerEll c β t / t =
      (c / β) * (Real.log x) ^ β - c / β := by
    have hcongr : EqOn (fun t : ℝ ↦ logPowerEll c β t / t)
        (fun t : ℝ ↦ c * (Real.log t) ^ (β - 1) / t) (uIcc (Real.exp 1) x) := fun t ht ↦ by
      rw [uIcc_of_le hx] at ht
      dsimp only; rw [logPowerEll_of_exp_le c β ht.1]
    have hderiv : ∀ t ∈ uIcc (Real.exp 1) x,
        HasDerivAt (fun s : ℝ ↦ (c / β) * (Real.log s) ^ β)
          (c * (Real.log t) ^ (β - 1) / t) t := fun t ht ↦ by
      rw [uIcc_of_le hx] at ht
      have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht.1
      have hlog : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht.1
      have hd := ((Real.hasDerivAt_log ht0.ne').rpow_const (p := β)
        (Or.inl (zero_lt_one.trans_le hlog).ne')).const_mul (c / β)
      convert hd using 1
      field_simp [hβ, ht0.ne']
    have hint_g : IntervalIntegrable (fun t : ℝ ↦ c * (Real.log t) ^ (β - 1) / t)
        volume (Real.exp 1) x :=
      hint2.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦
        hcongr (uIoc_subset_uIcc ht))
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g,
      Real.log_exp, Real.one_rpow, mul_one]
  rw [logIntegralStar_apply, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    hpart1, hpart2]; ring

/-- Asymptotic equivalence $\ell^*(x) \sim \frac{c}{\beta} (\log x)^\beta$ as $x \to \infty$ for
`logPowerEll c β` ($c > 0$, $\beta > 0$). -/
theorem logIntegralStar_logPowerEll_isEquivalent {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    logIntegralStar (logPowerEll c β) ~[atTop] (fun x : ℝ ↦ (c / β) * (Real.log x) ^ β) := by
  refine isEquivalent_of_tendsto_one ?_
  have hlogβ : Tendsto (fun x : ℝ ↦ (Real.log x) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun x : ℝ ↦ (c - c / β) / ((c / β) * (Real.log x) ^ β) + 1)
      atTop (𝓝 1) := by
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop
      (hlogβ.const_mul_atTop (div_pos hc hβ))).add tendsto_const_nhds
  refine hlim.congr' ((eventually_ge_atTop (Real.exp 1)).mono fun x hx ↦ ?_)
  have hlog_pos : 0 < Real.log x :=
    zero_lt_one.trans_le ((Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx)).mpr hx)
  have hden : (c / β) * (Real.log x) ^ β ≠ 0 :=
    (mul_pos (div_pos hc hβ) (Real.rpow_pos_of_pos hlog_pos β)).ne'
  dsimp only [Pi.div_apply]
  rw [logIntegralStar_logPowerEll_of_exp_le c hβ.ne' hx, add_div, div_self hden]

/-- Divergence $\ell^*(x) \to \infty$ as $x \to \infty$ for `logPowerEll c β` ($c > 0$,
$\beta > 0$). -/
theorem tendsto_logIntegralStar_logPowerEll {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (logIntegralStar (logPowerEll c β)) atTop atTop := by
  have hmain : Tendsto (fun x : ℝ ↦ (c - c / β) + (c / β) * (Real.log x) ^ β) atTop atTop :=
    tendsto_const_nhds.add_atTop (((tendsto_rpow_atTop hβ).comp
      Real.tendsto_log_atTop).const_mul_atTop (div_pos hc hβ))
  exact hmain.congr' ((eventually_ge_atTop (Real.exp 1)).mono fun x hx ↦
    (logIntegralStar_logPowerEll_of_exp_le c hβ.ne' hx).symm)

/-- **Example 2 ($\alpha > 2$)**: Kingman coalescent attraction,
$c_N \sim \rho / (\mu^2 N)$, and $c_N \to 0$. -/
theorem logPower_regime_gt_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α c β : ℝ}
    (ht : HasRegularTail μ X α (logPowerEll c β)) (hα : 2 < α) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ secondMomentX μ X / (meanX μ X ^ 2 * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) :=
  hX.theorem1_part_i_of_hasRegularTail ht hα

/-- **Example 2 ($\alpha = 2$)**: unconditional Kingman coalescent attraction,
$c_N \sim \frac{2 (c / \beta) (\log N)^\beta}{\mu^2 N}$, and $c_N \to 0$. -/
theorem logPower_regime_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (ht : HasRegularTail μ X 2 (logPowerEll c β)) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ 2 * ((c / β) * (Real.log (N : ℝ)) ^ β) /
          (meanX μ X ^ 2 * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  obtain ⟨hdoa, hc_star, hc0⟩ := hX.theorem1_part_ii_divergent ht
    (locallyIntegrableOn_logPowerEll c β) (tendsto_logIntegralStar_logPowerEll hc hβ)
  have hstar_N := (logIntegralStar_logPowerEll_isEquivalent hc hβ).comp_tendsto
    tendsto_natCast_atTop_atTop
  refine ⟨hdoa, hc_star.trans (((IsEquivalent.refl (u := fun _ ↦ (2 : ℝ))).mul hstar_N).div
    IsEquivalent.refl), hc0⟩

/-- **Example 2 ($1 < \alpha < 2$)**: $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent attraction,
$c_N \sim \Gamma(2-\alpha)\Gamma(\alpha+1)\mu^{-\alpha} c(\log N)^{\beta - 1} / N^{\alpha - 1}$,
and $c_N \to 0$. -/
theorem logPower_regime_Ioo_one_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α c β : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht : HasRegularTail μ X α (logPowerEll c β)) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) (betaCoalescentLaw α) ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ Real.Gamma (2 - α) * Real.Gamma (α + 1) * (meanX μ X) ^ (-α) *
          (c * (Real.log (N : ℝ)) ^ (β - 1)) / (N : ℝ) ^ (α - 1))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  have heq : (fun N : ℕ ↦ Real.Gamma (2 - α) * Real.Gamma (α + 1) * (meanX μ X) ^ (-α) *
        logPowerEll c β (N : ℝ) / (N : ℝ) ^ (α - 1)) =ᶠ[atTop]
      (fun N : ℕ ↦ Real.Gamma (2 - α) * Real.Gamma (α + 1) * (meanX μ X) ^ (-α) *
        (c * (Real.log (N : ℝ)) ^ (β - 1)) / (N : ℝ) ^ (α - 1)) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))).mono
      fun N hN ↦ by simp only [logPowerEll_of_exp_le c β hN]
  exact ⟨hX.inContinuousDomainOfAttraction_beta_of_hasRegularTail ht hα1 hα2,
    (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo ht hα1 hα2).trans
      (EventuallyEq.isEquivalent heq),
    hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo ht hα1 hα2⟩

/-- **Example 2 ($\alpha = 1$)**: Bolthausen–Sznitman (`= betaCoalescentLaw 1`) attraction,
explicit scaling sequence $a_N = (c/\beta) N (\log N)^\beta$ ($N \ge 2$, $a_1 = 1$) satisfying
$\ell^*(a_N) \sim a_N / N$, $c_N \sim \beta / \log N$, and $c_N \to 0$. -/
theorem logPower_regime_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (ht : HasRegularTail μ X 1 (logPowerEll c β)) :
    let a : ℕ → ℝ := fun N ↦ if N ≤ 1 then 1 else (c / β) * (N : ℝ) * (Real.log (N : ℝ)) ^ β
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) bolthausenSznitmanCoalescentLaw ∧
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) (betaCoalescentLaw 1) ∧
      ((fun N : ℕ ↦ logIntegralStar (logPowerEll c β) (a N)) ~[atTop]
        (fun N : ℕ ↦ a N / (N : ℝ))) ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ β / Real.log (N : ℝ))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  intro a
  have hloc := locallyIntegrableOn_logPowerEll c β
  have hdiv := tendsto_logIntegralStar_logPowerEll hc hβ
  have hnot := not_integrable_of_hasRegularTail_one_of_tendsto_logIntegralStar hX ht hloc hdiv
  have ha_pos : ∀ N : ℕ, 0 < a N := fun N ↦ by
    dsimp only [a]; split_ifs with h
    · exact zero_lt_one
    · have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      exact mul_pos (mul_pos (div_pos hc hβ) (zero_lt_one.trans hN1))
        (Real.rpow_pos_of_pos (Real.log_pos hN1) β)
  have hlogN_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogN_pow_top : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp hlogN_top
  have ha_eq : a =ᶠ[atTop] fun N : ℕ ↦ (c / β) * (N : ℝ) * (Real.log (N : ℝ)) ^ β :=
    (eventually_ge_atTop 2).mono fun N hN ↦ by dsimp only [a]; simp [show ¬ N ≤ 1 by omega]
  have ha_top : Tendsto a atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hc hβ)).atTop_mul_atTop₀
      hlogN_pow_top).congr' ha_eq.symm
  have hlog_log_zero : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 0) :=
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlogN_top).congr
      (fun _ ↦ by simp only [Function.comp_apply, id_eq])
  have hlog_a_eq : (fun N : ℕ ↦ Real.log (a N)) ~[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) := by
    refine isEquivalent_of_tendsto_one ?_
    have hlim : Tendsto (fun N : ℕ ↦
        Real.log (c / β) / Real.log (N : ℝ) + 1 +
          β * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))) atTop (𝓝 1) := by
      simpa only [zero_add, add_zero, mul_zero] using
        ((tendsto_const_nhds.div_atTop hlogN_top).add tendsto_const_nhds).add
          (hlog_log_zero.const_mul β)
    refine hlim.congr' ((eventually_ge_atTop 3).mono fun N hN ↦ ?_)
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have haN : a N = (c / β) * (N : ℝ) * (Real.log (N : ℝ)) ^ β := by
      dsimp only [a]; simp [show ¬ N ≤ 1 by omega]
    dsimp only [Pi.div_apply]
    rw [haN, Real.log_mul (mul_pos (div_pos hc hβ) hN0).ne'
      (Real.rpow_pos_of_pos hlog_pos β).ne',
      Real.log_mul (div_pos hc hβ).ne' hN0.ne', Real.log_rpow hlog_pos]
    field_simp [hlog_pos.ne']
  have hlog_a_pow : (fun N : ℕ ↦ (Real.log (a N)) ^ β) ~[atTop]
      (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ β) := by
    refine isEquivalent_of_tendsto_one ?_
    have h1 := ((isEquivalent_iff_tendsto_one (hlogN_top.eventually_ne_atTop 0)).mp
      hlog_a_eq).rpow_const (p := β) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h1
    refine h1.congr' ((eventually_ge_atTop 3).and
      (ha_top.eventually (eventually_gt_atTop 1)) |>.mono fun N ⟨hN, ha1⟩ ↦ ?_)
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    dsimp only [Pi.div_apply]
    exact Real.div_rpow (Real.log_pos ha1).le (Real.log_pos hN1).le β
  have hstar_a_a : (fun N : ℕ ↦ logIntegralStar (logPowerEll c β) (a N)) ~[atTop]
      (fun N : ℕ ↦ (c / β) * (Real.log (a N)) ^ β) :=
    (logIntegralStar_logPowerEll_isEquivalent hc hβ).comp_tendsto ha_top
  have hstar_a_N : (fun N : ℕ ↦ logIntegralStar (logPowerEll c β) (a N)) ~[atTop]
      (fun N : ℕ ↦ a N / (N : ℝ)) := by
    refine (hstar_a_a.trans (IsEquivalent.refl.mul hlog_a_pow)).trans
      (EventuallyEq.isEquivalent ((eventually_ge_atTop 2).mono fun N hN ↦ ?_))
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have haN : a N = (c / β) * (N : ℝ) * (Real.log (N : ℝ)) ^ β := by
      dsimp only [a]; simp [show ¬ N ≤ 1 by omega]
    dsimp only [Pi.mul_apply]
    rw [haN]; field_simp [hN0]
  have hc_a :=
    (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean ht hloc hnot
      ha_pos ha_top hstar_a_N).1
  have hratio_a : (fun N : ℕ ↦ logPowerEll c β (a N) / logIntegralStar (logPowerEll c β) (a N))
      ~[atTop] (fun N : ℕ ↦ β / Real.log (N : ℝ)) := by
    have hnum : (fun N : ℕ ↦ logPowerEll c β (a N)) ~[atTop]
        (fun N : ℕ ↦ c * (Real.log (a N)) ^ (β - 1)) :=
      EventuallyEq.isEquivalent ((ha_top.eventually (eventually_ge_atTop (Real.exp 1))).mono
        fun N hN ↦ logPowerEll_of_exp_le c β hN)
    refine (hnum.div hstar_a_a).trans ?_
    refine (EventuallyEq.isEquivalent ((ha_top.eventually (eventually_gt_atTop 1)).mono
      fun N ha1 ↦ ?_)).trans ((IsEquivalent.refl (u := fun _ ↦ β)).div hlog_a_eq)
    have hl : 0 < Real.log (a N) := Real.log_pos ha1
    dsimp only [Pi.div_apply]
    rw [show β - 1 = β - 1 from rfl, Real.rpow_sub hl, Real.rpow_one]
    field_simp [hc.ne', hβ.ne', (Real.rpow_pos_of_pos hl β).ne', hl.ne']
  have hdoa := hX.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail ht
  have hlaw_eq : betaCoalescentLaw 1 = bolthausenSznitmanCoalescentLaw :=
    funext ProbabilityTheory.betaCoalescentLaw_one_eq_bolthausenSznitman
  exact ⟨hdoa, hlaw_eq ▸ hdoa, hstar_a_N, hc_a.trans hratio_a,
    hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one ht⟩

/-- **Example 2 ($0 < \alpha < 1$)**: discrete-time $\mathrm{PD}(\alpha, 0)$-coalescent attraction
and $c_N \to 1 - \alpha$. -/
theorem logPower_regime_Ioo_zero_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α c β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : HasRegularTail μ X α (logPowerEll c β)) :
    InDiscreteDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 (1 - α)) :=
  ⟨hX.inDiscreteDomainOfAttraction_poissonDirichletZero_of_hasRegularTail hα0 hα1 ht,
    hX.tendsto_modelCoalescenceProb_of_hasRegularTail_Ioo_zero_one hα0 hα1 ht⟩

/-- **Example 2 ($\alpha = 0$)**: discrete-time star-shaped coalescent attraction and
$c_N \to 1$. -/
theorem logPower_regime_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {c β : ℝ}
    (ht : HasRegularTail μ X 0 (logPowerEll c β)) :
    InDiscreteDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1)) starShapedDiscreteCoalescentLaw ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 1) :=
  ⟨hX.inDiscreteDomainOfAttraction_starShaped_of_hasRegularTail ht,
    hX.tendsto_modelCoalescenceProb_of_hasRegularTail_zero ht⟩

/-- **Non-vacuity for Example 2**: an explicit i.i.d. positive-weight probability model satisfies
`HasRegularTail μ X α (logPowerEll c β)` whenever either $\alpha > 0, c > 0, \beta > 0$ or
$\alpha = 0, c > 0, 0 < \beta < 1$. -/
theorem exists_logPower_model {α c β : ℝ}
    (h : (0 < α ∧ 0 < c ∧ 0 < β) ∨ (α = 0 ∧ 0 < c ∧ 0 < β ∧ β < 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ), IsIIDPosSeq μ X ∧ HasRegularTail μ X α (logPowerEll c β) := by
  have hα0 : 0 ≤ α := h.elim (fun h1 ↦ h1.1.le) (fun h2 ↦ h2.1.ge)
  have hc : 0 < c := h.elim (fun h1 ↦ h1.2.1) (fun h2 ↦ h2.2.1)
  let G : ℝ → ℝ := fun x ↦ x ^ (-α) * c * (Real.log x) ^ (β - 1)
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    rcases h with ⟨hαpos, _, _⟩ | ⟨rfl, _, _, hβ1⟩
    · have hlo : (fun x : ℝ ↦ c * (Real.log x) ^ (β - 1)) =o[atTop] fun x : ℝ ↦ x ^ α :=
        (isLittleO_log_rpow_rpow_atTop (β - 1) hαpos).const_mul_left c
      refine hlo.tendsto_div_nhds_zero.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only [G]
      rw [Real.rpow_neg hx.le]
      ring
    · have h1β : 0 < 1 - β := sub_pos.mpr hβ1
      simpa only [mul_zero, zero_mul] using
        (((tendsto_rpow_neg_atTop h1β).comp Real.tendsto_log_atTop).const_mul c).congr'
          ((eventually_ge_atTop (Real.exp 1)).mono fun x hx ↦ by
            have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
            dsimp only [G, Function.comp_apply]
            rw [neg_zero, Real.rpow_zero, one_mul, show -(1 - β) = β - 1 by ring])
  have hpos_lin : ∃ x₁ ≥ Real.exp 1, ∀ x ≥ x₁, 0 ≤ α * Real.log x + (1 - β) := by
    rcases h with ⟨hαpos, _, _⟩ | ⟨rfl, _, _, hβ1⟩
    · obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and
        (((Real.tendsto_log_atTop.const_mul_atTop hαpos).atTop_add
          (tendsto_const_nhds (x := 1 - β))).eventually (eventually_ge_atTop (0 : ℝ))))
      exact ⟨x₁, (hx₁ x₁ le_rfl).1, fun x hx ↦ (hx₁ x hx).2⟩
    · exact ⟨Real.exp 1, le_rfl, fun x _ ↦ by linarith⟩
  obtain ⟨x₁, hx₁_exp, hx₁_lin⟩ := hpos_lin
  obtain ⟨x₀, hx₀_x₁, hx₀_le⟩ :=
    ((eventually_ge_atTop x₁).and (hG_lim.eventually (Iic_mem_nhds zero_lt_one))).exists
  have hx₀_exp : Real.exp 1 ≤ x₀ := hx₁_exp.trans hx₀_x₁
  have hx₀_gt1 : 1 < x₀ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx₀_exp
  let g : ℝ → ℝ := fun x ↦
    c * x ^ (-α - 1) * (Real.log x) ^ (β - 2) * (α * Real.log x + (1 - β))
  let f : ℝ → ℝ := fun x ↦ if x ∈ Ioc (0 : ℝ) 1 then (1 - G x₀) else if x₀ < x then g x else 0
  have hderiv_G : ∀ t ∈ Ici x₀, HasDerivAt (fun s : ℝ ↦ -G s) (g t) t := fun t ht ↦ by
    have ht_exp : Real.exp 1 ≤ t := hx₀_exp.trans ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht_exp
    have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht_exp
    have hlog0 : 0 < Real.log t := zero_lt_one.trans_le hlog1
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-α)) ((-α) * t ^ (-α - 1)) t := by
      simpa only [mul_one] using Real.hasDerivAt_rpow_const (x := t) (p := -α) (Or.inl ht0.ne')
    have hd2 := ((Real.hasDerivAt_log ht0.ne').rpow_const (p :=
      β - 1) (Or.inl hlog0.ne')).const_mul c
    have hpow_t : t ^ (-α) * t⁻¹ = t ^ (-α - 1) := by
      rw [show (-α - 1 : ℝ) = -α + -1 by ring, Real.rpow_add ht0, Real.rpow_neg_one]
    have hpow_l : (Real.log t) ^ (β - 1) = Real.log t * (Real.log t) ^ (β - 2) := by
      rw [show (β - 1 : ℝ) = 1 + (β - 2) by ring, Real.rpow_add hlog0, Real.rpow_one]
    have hderiv_raw := (hd1.mul hd2).neg
    convert hderiv_raw using 1
    · funext s
      simp only [G, Pi.neg_apply, Pi.mul_apply]
      ring
    · dsimp only [g]
      rw [show (β - 1) - 1 = β - 2 by ring, hpow_l, ← hpow_t]
      ring
  have hg_nn : ∀ t ∈ Ioi x₀, 0 ≤ g t := fun t (ht : x₀ < t) ↦ by
    have ht0 : 0 < t := ((Real.exp_pos 1).trans_le hx₀_exp).trans ht
    have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr (hx₀_exp.trans ht.le)
    have hlin := hx₁_lin t (hx₀_x₁.trans ht.le)
    dsimp only [g]
    exact mul_nonneg (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg ht0.le _))
      (Real.rpow_nonneg (zero_le_one.trans hlog1) _)) hlin
  have hint_g : ∀ b ≥ x₀, IntegrableOn g (Ioi b) volume ∧ ∫ t in Ioi b, g t = G b := fun b hb ↦ by
    have hG_neg : Tendsto (fun s : ℝ ↦ -G s) atTop (𝓝 0) := by
      simpa only [neg_zero] using hG_lim.neg
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t ht ↦ hderiv_G t (hb.trans ht))
        (fun t ht ↦ hg_nn t (hb.trans_lt ht)) hG_neg, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t ht ↦ hderiv_G t (hb.trans ht))
      (fun t ht ↦ hg_nn t (hb.trans_lt ht)) hG_neg, zero_sub, neg_neg]
  have hf_meas : Measurable f := Measurable.ite measurableSet_Ioc measurable_const
    (Measurable.ite measurableSet_Ioi
      (((measurable_const.mul (measurable_id.pow_const _)).mul
        (Real.measurable_log.pow_const _)).mul
        ((measurable_const.mul Real.measurable_log).add measurable_const)) measurable_const)
  have hGx₀_nn : 0 ≤ G x₀ := by
    have hx₀0 : 0 < x₀ := (Real.exp_pos 1).trans_le hx₀_exp
    have hlog1 : 1 ≤ Real.log x₀ := (Real.le_log_iff_exp_le hx₀0).mpr hx₀_exp
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx₀0.le _) hc.le)
      (Real.rpow_nonneg (zero_le_one.trans hlog1) _)
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    dsimp only [f]; split_ifs with h1 h2
    · linarith [show G x₀ ≤ 1 from hx₀_le]
    · exact hg_nn x h2
    · exact le_rfl
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hν_Iic0 : ν (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic hf_meas.ennreal_ofReal]
    refine Eventually.of_forall fun x (hx : x ≤ 0) ↦ ?_
    have h1 : x ∉ Ioc (0 : ℝ) 1 := fun hm ↦ hx.not_gt hm.1
    have h2 : ¬ x₀ < x := not_lt.mpr (hx.trans (zero_le_one.trans hx₀_gt1.le))
    dsimp only [f]; simp [h1, h2]
  have hν_Ioc1 : ν (Ioc 0 1) = ENNReal.ofReal (1 - G x₀) := by
    rw [withDensity_apply _ measurableSet_Ioc]
    have hae : (fun x : ℝ ↦ ENNReal.ofReal (f x)) =ᵐ[volume.restrict (Ioc 0 1)]
        fun _ ↦ ENNReal.ofReal (1 - G x₀) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
        dsimp only [f]; rw [ite_eq_left hx]
    rw [lintegral_congr_ae hae, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
      mul_one]
  have hν_Ioc2 : ν (Ioc 1 x₀) = 0 := by
    rw [withDensity_apply _ measurableSet_Ioc,
      setLIntegral_eq_zero_iff measurableSet_Ioc hf_meas.ennreal_ofReal]
    refine Eventually.of_forall fun x (hx : x ∈ Ioc 1 x₀) ↦ ?_
    have h1 : x ∉ Ioc (0 : ℝ) 1 := fun hm ↦ hx.1.not_ge hm.2
    have h2 : ¬ x₀ < x := not_lt.mpr hx.2
    dsimp only [f]; simp [h1, h2]
  have hν_Ioi : ∀ b ≥ x₀, ν (Ioi b) = ENNReal.ofReal (G b) := fun b hb ↦ by
    rw [withDensity_apply _ measurableSet_Ioi]
    have hcongr : EqOn f g (Ioi b) := fun x (hx : b < x) ↦ by
      have hx_x₀ : x₀ < x := hb.trans_lt hx
      have h1 : x ∉ Ioc (0 : ℝ) 1 := fun hm ↦ (hx₀_gt1.trans hx_x₀).not_ge hm.2
      dsimp only [f]; simp [h1, hx_x₀]
    have hint_f : IntegrableOn f (Ioi b) volume := (hint_g b hb).1.congr_fun hcongr.symm
      measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f (Eventually.of_forall hf_nn),
      setIntegral_congr_fun measurableSet_Ioi hcongr, (hint_g b hb).2]
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    have huniv : (univ : Set ℝ) = Iic 0 ∪ (Ioc 0 1 ∪ (Ioc 1 x₀ ∪ Ioi x₀)) := by
      ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
      rcases le_or_gt x 0 with h0 | h0
      · exact Or.inl h0
      · rcases le_or_gt x 1 with h1 | h1
        · exact Or.inr (Or.inl ⟨h0, h1⟩)
        · rcases le_or_gt x x₀ with h2 | h2
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
          · exact Or.inr (Or.inr (Or.inr h2))
    have hd1 : Disjoint (Iic (0 : ℝ)) (Ioc 0 1 ∪ (Ioc 1 x₀ ∪ Ioi x₀)) := by
      rw [Set.disjoint_left]; intro x hx hx2
      rcases hx2 with h | h | h
      · exact hx.not_gt h.1
      · exact hx.not_gt (zero_lt_one.trans h.1)
      · exact hx.not_gt ((zero_lt_one.trans hx₀_gt1).trans h)
    have hd2 : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 x₀ ∪ Ioi x₀) := by
      rw [Set.disjoint_left]; intro x hx hx2
      rcases hx2 with h | h
      · exact hx.2.not_gt h.1
      · exact (hx.2.trans_lt hx₀_gt1).not_gt h
    have hd3 : Disjoint (Ioc (1 : ℝ) x₀) (Ioi x₀) := Ioc_disjoint_Ioi le_rfl
    have hm23 : MeasurableSet (Ioc 1 x₀ ∪ Ioi x₀) := measurableSet_Ioc.union measurableSet_Ioi
    have hm123 : MeasurableSet (Ioc 0 1 ∪ (Ioc 1 x₀ ∪ Ioi x₀)) := measurableSet_Ioc.union hm23
    rw [huniv, measure_union hd1 hm123, measure_union hd2 hm23, measure_union hd3 measurableSet_Ioi,
      hν_Iic0, hν_Ioc1, hν_Ioc2, hν_Ioi x₀ le_rfl, zero_add, zero_add,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hx₀_le) hGx₀_nn, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hν_pos : ∀ᵐ x ∂ν, 0 < x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext; simp]; exact hν_Iic0
  let Ω := ℕ → ℝ; let μ := canonicalIIDMeasure ν; let X := canonicalIIDSeq
  have hX := isIIDPosSeq_canonicalIID hν_pos
  have hlaw := lawX_canonicalIID ν
  refine ⟨Ω, inferInstance, μ, inferInstance, X, hX, measurable_logPowerEll c β,
    fun x _ ↦ logPowerEll_pos hc β x, isSlowlyVarying_logPowerEll hc β, ?_⟩
  refine EventuallyEq.isEquivalent ((eventually_ge_atTop x₀).mono fun x hx ↦ ?_)
  have heq_m : μ.real {ω | x < X 0 ω} = ν.real (Ioi x) := by
    have h1 := congr_arg (fun m : Measure ℝ ↦ m.real (Ioi x)) hlaw
    rw [lawX_def, Measure.real_def, Measure.map_apply (hX.measurable 0) measurableSet_Ioi] at h1
    simp only [Set.preimage, Set.mem_Ioi] at h1
    rw [Measure.real_def]
    exact h1
  have hGx_nn : 0 ≤ G x := by
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le (hx₀_exp.trans hx)
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (hx₀_exp.trans hx)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hc.le)
      (Real.rpow_nonneg (zero_le_one.trans hlog1) _)
  dsimp only
  rw [heq_m, Measure.real_def, hν_Ioi x hx, ENNReal.toReal_ofReal hGx_nn]
  dsimp only [G]
  rw [logPowerEll_of_exp_le c β (hx₀_exp.trans hx), mul_assoc]

/-- **Impossibility for Example 2 at $\alpha = 0, \beta \ge 1$**: no probability distribution on
$(0, \infty)$ can satisfy $\mathbb{P}(X > x) \sim c (\log x)^{\beta - 1}$ when $\beta \ge 1$,
because $\mathbb{P}(X > x) \to 0$ whereas $c (\log x)^{\beta - 1} \ge c > 0$ for
$x \ge \mathrm{e}$. -/
theorem not_hasRegularTail_zero_logPower_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X)
    {c β : ℝ} (hc : 0 < c) (hβ : 1 ≤ β) : ¬ HasRegularTail μ X 0 (logPowerEll c β) := by
  intro ht
  have hprob : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  have htail_zero : Tendsto (fun x : ℝ ↦ (lawX μ X).real (Ioi x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - cdf (lawX μ X) x) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_cdf_atTop (lawX μ X))
    rw [sub_self] at h1
    exact h1.congr fun x ↦ (tail_real_eq_one_sub_cdf x).symm
  have hratio_one : Tendsto (fun x : ℝ ↦ (lawX μ X).real (Ioi x) / logPowerEll c β x)
      atTop (𝓝 1) := by
    refine ((isEquivalent_iff_tendsto_one (Eventually.of_forall fun x ↦ by
      rw [neg_zero, Real.rpow_zero, one_mul]
      exact (logPowerEll_pos hc β x).ne')).mp (ht.lawX_tail_equiv hX)).congr'
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.div_apply]; rw [neg_zero, Real.rpow_zero, one_mul])
  have hratio_zero : Tendsto (fun x : ℝ ↦ (lawX μ X).real (Ioi x) / logPowerEll c β x)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x ↦
        div_nonneg measureReal_nonneg (logPowerEll_pos hc β x).le)
      ((eventually_ge_atTop (Real.exp 1)).mono fun x hx ↦ ?_)
      (by simpa only [zero_div] using htail_zero.div_const c)
    have hlog1 : 1 ≤ Real.log x :=
      (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx)).mpr hx
    have hge_c : c ≤ logPowerEll c β x := by
      rw [logPowerEll_of_exp_le c β hx]
      exact le_mul_of_one_le_right hc.le (Real.one_le_rpow hlog1 (sub_nonneg.mpr hβ))
    exact div_le_div_of_nonneg_left measureReal_nonneg hc hge_c
  exact one_ne_zero (tendsto_nhds_unique hratio_one hratio_zero)

end LogPowerExample

/-! ### 3. Example 6: Boundary Case $\alpha = 0$ -/

section LogInvTailExample

/-- Probability density on $[1, \infty)$ for Example 6 with survival function
$\mathbb{P}(X > x) = (1 + \log x)^{-\beta}$ ($x \ge 1$, $\beta > 0$). -/
noncomputable def logInvTailDensity (β x : ℝ) : ℝ :=
  if 1 ≤ x then β * x⁻¹ * (1 + Real.log x) ^ (-(β + 1)) else 0

lemma logInvTailDensity_def (β : ℝ) :
    logInvTailDensity β = fun x : ℝ ↦
      if 1 ≤ x then β * x⁻¹ * (1 + Real.log x) ^ (-(β + 1)) else 0 := by rfl

@[simp, grind =]
lemma logInvTailDensity_apply (β x : ℝ) :
    logInvTailDensity β x =
      if 1 ≤ x then β * x⁻¹ * (1 + Real.log x) ^ (-(β + 1)) else 0 := by rfl

/-- Explicit probability measure on $\mathbb{R}$ supported on $[1, \infty)$ realizing Example 6:
$\mathbb{P}(X > x) = (1 + \log x)^{-\beta}$ for $x \ge 1$ ($\beta > 0$). -/
noncomputable def logInvTailMeasure (β : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (logInvTailDensity β x)

lemma logInvTailMeasure_def (β : ℝ) :
    logInvTailMeasure β = volume.withDensity fun x ↦ ENNReal.ofReal (logInvTailDensity β x) := by
  rfl

lemma measurable_logInvTailDensity (β : ℝ) : Measurable (logInvTailDensity β) := by
  rw [logInvTailDensity_def]
  exact Measurable.ite measurableSet_Ici
    ((measurable_const.mul measurable_inv).mul
      ((measurable_const.add Real.measurable_log).pow_const _))
    measurable_const

lemma logInvTailDensity_nonneg {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 ≤ logInvTailDensity β x := by
  rw [logInvTailDensity_apply]
  split_ifs with hx
  · have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hlog1 : 1 ≤ 1 + Real.log x := by
      linarith [Real.log_one ▸ Real.log_le_log zero_lt_one hx]
    exact mul_nonneg (mul_nonneg hβ.le (inv_nonneg.mpr hx0.le))
      (Real.rpow_nonneg (zero_le_one.trans hlog1) _)
  · exact le_rfl

private lemma logInvTail_integral_Ioi {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (logInvTailDensity β) (Ioi a) volume ∧
      ∫ t in Ioi a, logInvTailDensity β t = (1 + Real.log a) ^ (-β) := by
  let g : ℝ → ℝ := fun x ↦ β * x⁻¹ * (1 + Real.log x) ^ (-(β + 1))
  let G : ℝ → ℝ := fun x ↦ (1 + Real.log x) ^ (-β)
  have hlog1 : ∀ {x : ℝ}, 1 ≤ x → 1 ≤ 1 + Real.log x := fun hx ↦ by
    linarith [Real.log_one ▸ Real.log_le_log zero_lt_one hx]
  have hderiv : ∀ t ∈ Ici a, HasDerivAt (fun s : ℝ ↦ -G s) (g t) t := fun t ht ↦ by
    have ht1 : 1 ≤ t := ha.trans ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have h1l : 0 < 1 + Real.log t := zero_lt_one.trans_le (hlog1 ht1)
    have hd := ((Real.hasDerivAt_log ht0.ne').const_add (1 : ℝ)).rpow_const (p := -β)
      (Or.inl h1l.ne')
    convert hd.neg using 1
    dsimp only [g]; rw [show -β - 1 = -(β + 1) by ring]; ring
  have hg_nn : ∀ t ∈ Ioi a, 0 ≤ g t := fun t ht ↦ by
    simpa only [logInvTailDensity_apply, ite_eq_left (ha.trans ht.le)] using
      logInvTailDensity_nonneg hβ t
  have hG_neg : Tendsto (fun s : ℝ ↦ -G s) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hβ).comp (tendsto_const_nhds.add_atTop Real.tendsto_log_atTop)).neg
  have hcongr : EqOn (logInvTailDensity β) g (Ioi a) := fun t ht ↦ by
    rw [logInvTailDensity_apply, ite_eq_left (ha.trans ht.le)]
  refine ⟨(integrableOn_Ioi_deriv_of_nonneg' hderiv hg_nn hG_neg).congr_fun hcongr.symm
      measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg_nn hG_neg, zero_sub, neg_neg]

private lemma logInvTailMeasure_Iic_one (β : ℝ) : (logInvTailMeasure β) (Iic 1) = 0 := by
  rw [logInvTailMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_eq_zero_iff measurableSet_Iic (measurable_logInvTailDensity β).ennreal_ofReal]
  refine ae_iff.mpr (measure_mono_null (t := {1}) (fun x hx ↦ ?_) Real.volume_singleton)
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  rw [mem_singleton_iff]
  by_contra hne
  apply hx.2
  rw [logInvTailDensity_apply, ite_eq_right (not_le.mpr (lt_of_le_of_ne hx.1 hne)),
    ENNReal.ofReal_zero]

/-- `logInvTailMeasure β` is a probability measure on $\mathbb{R}$ for every $\beta > 0$. -/
theorem isProbabilityMeasure_logInvTailMeasure {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (logInvTailMeasure β) where
  measure_univ := by
    have hIoi1 : (logInvTailMeasure β) (Ioi 1) = 1 := by
      rw [logInvTailMeasure_def, withDensity_apply _ measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal (logInvTail_integral_Ioi hβ le_rfl).1
          (Eventually.of_forall (logInvTailDensity_nonneg hβ)),
        (logInvTail_integral_Ioi hβ le_rfl).2, Real.log_one, add_zero, Real.one_rpow,
        ENNReal.ofReal_one]
    rw [← Iic_union_Ioi (a := (1 : ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      logInvTailMeasure_Iic_one β, hIoi1, zero_add]

/-- Tail probability formula for `logInvTailMeasure β`:
$\mathbb{P}(X > x) = (1 + \log x)^{-\beta}$ for all $x \ge 1$ ($\beta > 0$). -/
theorem logInvTailMeasure_real_Ioi {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 1 ≤ x) :
    (logInvTailMeasure β).real (Ioi x) = (1 + Real.log x) ^ (-β) := by
  have hlog1 : 1 ≤ 1 + Real.log x := by
    linarith [Real.log_one ▸ Real.log_le_log zero_lt_one hx]
  rw [Measure.real_def, logInvTailMeasure_def, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (logInvTail_integral_Ioi hβ hx).1
      (Eventually.of_forall (logInvTailDensity_nonneg hβ)),
    (logInvTail_integral_Ioi hβ hx).2, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (zero_le_one.trans hlog1) _)]

/-- Canonical i.i.d. sequence for `logInvTailMeasure β` ($\beta > 0$) satisfies `IsIIDPosSeq`. -/
theorem isIIDPosSeq_logInvTail {β : ℝ} (hβ : 0 < β) :
    IsIIDPosSeq (canonicalIIDMeasure (logInvTailMeasure β)) canonicalIIDSeq := by
  let _ := isProbabilityMeasure_logInvTailMeasure hβ
  refine isIIDPosSeq_canonicalIID (ae_iff.mpr ?_)
  rw [show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
  exact measure_mono_null (Iic_subset_Iic.mpr zero_le_one) (logInvTailMeasure_Iic_one β)

/-- **Example 6 regular-tail property**: the canonical `logInvTailMeasure β` model ($\beta > 0$)
satisfies `HasRegularTail μ X 0 (fun x ↦ if 1 < x then (Real.log x) ^ (-β) else 1)`. -/
theorem hasRegularTail_logInvTail {β : ℝ} (hβ : 0 < β) :
    HasRegularTail (canonicalIIDMeasure (logInvTailMeasure β)) canonicalIIDSeq 0
      (fun x : ℝ ↦ if 1 < x then (Real.log x) ^ (-β) else 1) := by
  let _ := isProbabilityMeasure_logInvTailMeasure hβ
  have hX := isIIDPosSeq_logInvTail hβ
  let ℓ : ℝ → ℝ := fun x ↦ if 1 < x then (Real.log x) ^ (-β) else 1
  have hℓ_meas : Measurable ℓ :=
    Measurable.ite measurableSet_Ioi (Real.measurable_log.pow_const _) measurable_const
  have hℓ_pos : ∀ x > 0, 0 < ℓ x := fun x _ ↦ by
    dsimp only [ℓ]; split_ifs with hx
    · exact Real.rpow_pos_of_pos (Real.log_pos hx) _
    · exact zero_lt_one
  have hℓ_sv : IsSlowlyVarying ℓ :=
    (isSlowlyVarying_log.rpow_const (-β)).congr
      ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ by dsimp only [ℓ]; rw [ite_eq_left hx])
  refine ⟨hℓ_meas, hℓ_pos, hℓ_sv, ?_⟩
  have hratio : Tendsto (fun x : ℝ ↦
      ((canonicalIIDMeasure (logInvTailMeasure β)).real {ω | x < canonicalIIDSeq 0 ω}) /
        (x ^ (-0 : ℝ) * ℓ x)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun x : ℝ ↦ (1 + Real.log x) / Real.log x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 / Real.log x + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
      rw [zero_add] at h1
      refine h1.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
      have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      dsimp only; rw [add_div, div_self hl]
    have hrpow := hbase.rpow_const (p := -β) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    have heq : (canonicalIIDMeasure (logInvTailMeasure β)).real {ω | x < canonicalIIDSeq 0 ω} =
        (logInvTailMeasure β).real (Ioi x) := by
      have h1 := congr_arg (fun m : Measure ℝ ↦ m.real (Ioi x))
        (lawX_canonicalIID (logInvTailMeasure β))
      rw [lawX_def, Measure.real_def, Measure.map_apply (hX.measurable 0) measurableSet_Ioi] at h1
      simp only [Set.preimage, Set.mem_Ioi] at h1
      rw [Measure.real_def]
      exact h1
    have hl : 0 < Real.log x := Real.log_pos hx
    dsimp only [Pi.div_apply, ℓ]
    rw [heq, logInvTailMeasure_real_Ioi hβ hx.le, ite_eq_left hx, neg_zero, Real.rpow_zero,
      one_mul, Real.div_rpow (by linarith) hl.le (-β)]
  exact isEquivalent_of_tendsto_one hratio

/-- **Example 6 (boundary $\alpha = 0$)**: the `logInvTailMeasure β` model ($\beta > 0$) lies in
the discrete-time domain of attraction of the star-shaped coalescent and satisfies
$c_N \to 1$ as $N \to \infty$. -/
theorem logInvTail_regime_zero {β : ℝ} (hβ : 0 < β) :
    InDiscreteDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (logInvTailMeasure β)) canonicalIIDSeq (N + 1))
        starShapedDiscreteCoalescentLaw ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (logInvTailMeasure β))
        canonicalIIDSeq N) atTop (𝓝 1) := by
  let _ := isProbabilityMeasure_logInvTailMeasure hβ
  have hX := isIIDPosSeq_logInvTail hβ
  have ht := hasRegularTail_logInvTail hβ
  exact ⟨hX.inDiscreteDomainOfAttraction_starShaped_of_hasRegularTail ht,
    hX.tendsto_modelCoalescenceProb_of_hasRegularTail_zero ht⟩

end LogInvTailExample

end Papers.arxiv_2106_10939
