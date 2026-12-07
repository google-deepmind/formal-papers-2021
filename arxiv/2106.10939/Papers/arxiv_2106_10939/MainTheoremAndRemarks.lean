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

public import PaperLib.Probability.MarkovProcess.Coalescent.DomainOfAttraction
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2106_10939.BolthausenCounterexamples
public import Papers.arxiv_2106_10939.DiscreteRegime
public import Papers.arxiv_2106_10939.KingmanBoundary
public import Papers.arxiv_2106_10939.Model

import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Main Theorem (Theorem 1) and Section 2 Remarks

This module combines all six asymptotic regimes of Theorem 1 of Thierry Huillet
and Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher models*
(`arXiv:2106.10939v2`), connects them with the Section 1 effective population size bounds, and
formalizes Remarks 1 and 2 of Section 2.

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2106_10939`:

* `IsIIDPosSeq.theorem1`, `modelPhi_coalescent_summary`:
  unified six-regime classification of domains of attraction, coalescence-probability asymptotics,
  and effective population size behavior.
* `logIntegralStar_const`, `remark1_const_slowlyVarying`, `harmonicTailPMF`,
  `harmonicTailMeasure`, `harmonicTailMeasure_map_natCast_tail`,
  `harmonicTailMeasure_bolthausenSznitman`:
  Section 2 Remark 1 on constant slowly varying functions and the discrete harmonic tail
  $\mathbb{P}(X = k) = 1 / (k (k + 1))$.
* `rem2Density`, `rem2Measure`, `rem2Measure_real_Iic`,
  `remark2_counterexample_inv_partialSum`, `remark2_u_gt_delta_irrelevant`:
  Section 2 Remark 2 constructing the law $\mathbb{P}(X \le x) = 1 / (1 - \log x)$ on $(0, 1]$
  satisfying $\mathbb{E}[X_0^2] < \infty$ and Kingman attraction even though
  $\mathbb{E}[1 / S_N] = \int_0^\infty \psi(u)^N\,\mathrm{d}u = \infty$ for all $N \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2 (`\label{results}`,
  lines 418–524): Theorem 1, Remark 1, and Remark 2.

## Formalization notes

See `Papers/arxiv_2106_10939/README.md` (`## Formalization Notes`) for the sharp boundary
hypotheses added to parts `(ii)` and `(iv)` of Theorem 1.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal NNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-! ### 1. Unified Theorem 1 and Effective Population Size Summary -/

section UnifiedTheorem1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Unified Theorem 1**: complete six-regime classification of the
generalized Wright–Fisher Cannings model under `IsIIDPosSeq μ X`, unifying:
* (i) $\mathbb{E}[X_0^2] < \infty$ (and in particular `HasRegularTail μ X α ℓ` with $\alpha > 2$),
* (ii) `HasRegularTail μ X 2 ℓ` (unconditional Kingman attraction and $m_2(N)$ scaling, plus the
  repaired divergent $\ell^*(N)$ formula when $\ell^*(\infty) = \infty$),
* (iii) `HasRegularTail μ X α ℓ` with $1 < \alpha < 2$ ($\mathrm{Beta}(2 - \alpha, \alpha)$),
* (iv) `HasRegularTail μ X 1 ℓ` (unconditional Bolthausen–Sznitman attraction, $c_N \to 0$,
  repaired infinite-mean $a_N$ scaling, and finite-mean $\ell(N)/\mu$ scaling),
* (v) `HasRegularTail μ X α ℓ` with $0 < \alpha < 1$ (discrete-time $\mathrm{PD}(\alpha, 0)$),
* (vi) `HasRegularTail μ X 0 ℓ` (discrete-time star-shaped coalescent). -/
theorem IsIIDPosSeq.theorem1 [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) :
    (Integrable (fun ω ↦ (X 0 ω) ^ 2) μ →
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
          (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
        ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
          (fun N : ℕ ↦ secondMomentX μ X / (meanX μ X ^ 2 * (N : ℝ)))) ∧
        Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0)) ∧
    (∀ {α : ℝ} {ℓ : ℝ → ℝ}, HasRegularTail μ X α ℓ → 2 < α →
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
          (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
        ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
          (fun N : ℕ ↦ secondMomentX μ X / (meanX μ X ^ 2 * (N : ℝ)))) ∧
        Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0)) ∧
    (∀ {ℓ : ℝ → ℝ}, HasRegularTail μ X 2 ℓ →
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
          (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
        ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
          (fun N : ℕ ↦ (∫ t in (0 : ℝ)..(N : ℝ), 2 * t * (lawX μ X).real (Ioi t)) /
            (meanX μ X ^ 2 * (N : ℝ)))) ∧
        Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) ∧
        (LocallyIntegrableOn ℓ (Ici 1) volume →
          Tendsto (logIntegralStar ℓ) atTop atTop →
          (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
            (fun N : ℕ ↦ 2 * logIntegralStar ℓ (N : ℝ) / (meanX μ X ^ 2 * (N : ℝ))))) ∧
    (∀ {α : ℝ} {ℓ : ℝ → ℝ}, HasRegularTail μ X α ℓ → 1 < α → α < 2 →
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
          (fun N ↦ modelCoalescenceProb μ X (N + 1)) (betaCoalescentLaw α) ∧
        ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
          (fun N ↦ Real.Gamma (2 - α) * Real.Gamma (α + 1) * (meanX μ X) ^ (-α) *
            ℓ (N : ℝ) / (N : ℝ) ^ (α - 1))) ∧
        Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0)) ∧
    (∀ {ℓ : ℝ → ℝ}, HasRegularTail μ X 1 ℓ →
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
          (fun N ↦ modelCoalescenceProb μ X (N + 1)) bolthausenSznitmanCoalescentLaw ∧
        Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) ∧
        (¬ Integrable (X 0) μ → LocallyIntegrableOn ℓ (Ici 1) volume →
          (∃ a : ℕ → ℝ, (∀ N : ℕ, 0 < a N) ∧ Tendsto a atTop atTop ∧
            ((fun N : ℕ ↦ logIntegralStar ℓ (a N)) ~[atTop] (fun N ↦ a N / (N : ℝ)))) ∧
          ∀ a : ℕ → ℝ, (∀ N : ℕ, 0 < a N) → Tendsto a atTop atTop →
            ((fun N : ℕ ↦ logIntegralStar ℓ (a N)) ~[atTop] (fun N ↦ a N / (N : ℝ))) →
            ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
              (fun N ↦ ℓ (a N) / logIntegralStar ℓ (a N))) ∧
            ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
              (fun N ↦ (N : ℝ) * ℓ (a N) / a N))) ∧
        (Integrable (X 0) μ →
          (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
            (fun N ↦ ℓ (N : ℝ) / meanX μ X))) ∧
    (∀ {α : ℝ} {ℓ : ℝ → ℝ}, HasRegularTail μ X α ℓ →
      ∀ (hα0 : 0 < α) (hα1 : α < 1),
      InDiscreteDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
          (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1) ∧
        Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 (1 - α))) ∧
    (∀ {ℓ : ℝ → ℝ}, HasRegularTail μ X 0 ℓ →
      InDiscreteDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
          starShapedDiscreteCoalescentLaw ∧
        Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 1)) := by
  refine ⟨fun hsq ↦ hX.theorem1_part_i_of_integrable_sq hsq,
    fun ht hα ↦ hX.theorem1_part_i_of_hasRegularTail ht hα,
    fun ht ↦ ?_,
    fun ht hα1 hα2 ↦ ?_,
    fun ht ↦ ?_,
    fun ht hα0 hα1 ↦ ?_,
    fun ht ↦ ?_⟩
  · have h2 := hX.theorem1_part_ii_unconditional_kingman ht
    exact ⟨h2.1, h2.2.1, h2.2.2,
      fun hloc hdiv ↦ hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two_divergent
        ht hloc hdiv⟩
  · exact ⟨hX.inContinuousDomainOfAttraction_beta_of_hasRegularTail ht hα1 hα2,
      hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo ht hα1 hα2,
      hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo ht hα1 hα2⟩
  · exact ⟨hX.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail ht,
      hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one ht,
      fun hnot hloc ↦ ⟨hX.exists_seq_logIntegralStar_isEquivalent_div ht hloc hnot,
        fun a ha_pos ha_top ha_eq ↦
          hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean
            ht hloc hnot ha_pos ha_top ha_eq⟩,
      fun hint ↦ hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_integrable ht hint⟩
  · exact ⟨hX.inDiscreteDomainOfAttraction_poissonDirichletZero_of_hasRegularTail hα0 hα1 ht,
      hX.tendsto_modelCoalescenceProb_of_hasRegularTail_Ioo_zero_one hα0 hα1 ht⟩
  · exact ⟨hX.inDiscreteDomainOfAttraction_starShaped_of_hasRegularTail ht,
      hX.tendsto_modelCoalescenceProb_of_hasRegularTail_zero ht⟩

private lemma tendsto_effectivePopSize_atTop_of_tendsto_zero [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X)
    (hc : Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ modelEffectivePopSize μ X N) atTop atTop := by
  have hwithin : Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc, (eventually_ge_atTop 1).mono fun N hN ↦
      modelCoalescenceProb_pos hX hN⟩
  exact (tendsto_inv_nhdsGT_zero.comp hwithin).congr fun N ↦ by
    dsimp only [Function.comp_apply]
    rw [modelEffectivePopSize_eq_one_div, one_div]

/-- **Summary tying Section 1 bounds with `DomainOfAttraction`**: for every `N ≥ 1`, `modelPhi`
is a coalescent collision probability family satisfying $1 / N \le c_N \le 1$ and
$1 \le N_e = 1 / c_N \le N$; under `HasRegularTail μ X α ℓ`, $\alpha \ge 1$ yields
$c_N \to 0$, $N_e \to \infty$, and a continuous-time domain of attraction, whereas
$0 \le \alpha < 1$ yields $c_N \to 1 - \alpha$, $N_e \to (1 - \alpha)^{-1}$, and a discrete-time
domain of attraction. -/
theorem modelPhi_coalescent_summary [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) :
    (∀ {N : ℕ}, 1 ≤ N →
      IsCoalescentProbFamily (modelPhi μ X N) ∧
      1 / (N : ℝ) ≤ modelCoalescenceProb μ X N ∧ modelCoalescenceProb μ X N ≤ 1 ∧
      modelEffectivePopSize μ X N = 1 / modelCoalescenceProb μ X N ∧
      1 ≤ modelEffectivePopSize μ X N ∧ modelEffectivePopSize μ X N ≤ N) ∧
    (∀ {α : ℝ} {ℓ : ℝ → ℝ}, HasRegularTail μ X α ℓ → 1 ≤ α →
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ modelEffectivePopSize μ X N) atTop atTop ∧
      (2 < α ∨ α = 2 → InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw) ∧
      (1 < α → α < 2 → InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) (betaCoalescentLaw α)) ∧
      (α = 1 → InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) bolthausenSznitmanCoalescentLaw)) ∧
    (∀ {α : ℝ} {ℓ : ℝ → ℝ}, HasRegularTail μ X α ℓ → 0 ≤ α → α < 1 →
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun N ↦ modelEffectivePopSize μ X N) atTop (𝓝 ((1 - α)⁻¹)) ∧
      (∀ (hα0 : 0 < α) (hα1 : α < 1), InDiscreteDomainOfAttraction
        (fun N ↦ modelPhi μ X (N + 1)) (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1)) ∧
      (α = 0 → InDiscreteDomainOfAttraction
        (fun N ↦ modelPhi μ X (N + 1)) starShapedDiscreteCoalescentLaw)) := by
  have hthm := hX.theorem1
  refine ⟨fun {N} hN ↦ ⟨isCoalescentProbFamily_modelPhi hX hN,
      one_div_le_modelCoalescenceProb hX hN, modelCoalescenceProb_le_one hX hN,
      modelEffectivePopSize_eq_one_div μ X N, one_le_modelEffectivePopSize hX hN,
      modelEffectivePopSize_le hX hN⟩,
    fun {α} {ℓ} ht hα1 ↦ ?_,
    fun {α} {ℓ} ht hα0 hα1 ↦ ?_⟩
  · have hc0 : Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) := by
      rcases lt_trichotomy α 2 with hlt2 | rfl | hgt2
      · rcases eq_or_lt_of_le hα1 with rfl | hgt1
        · exact (hthm.2.2.2.2.1 ht).2.1
        · exact (hthm.2.2.2.1 ht hgt1 hlt2).2.2
      · exact (hthm.2.2.1 ht).2.2.1
      · exact (hthm.2.1 ht hgt2).2.2
    refine ⟨hc0, tendsto_effectivePopSize_atTop_of_tendsto_zero hX hc0, ?_, ?_, ?_⟩
    · rintro (hgt2 | rfl)
      · exact (hthm.2.1 ht hgt2).1
      · exact (hthm.2.2.1 ht).1
    · exact fun h1 h2 ↦ (hthm.2.2.2.1 ht h1 h2).1
    · rintro rfl; exact (hthm.2.2.2.2.1 ht).1
  · have hc : Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 (1 - α)) := by
      rcases eq_or_lt_of_le hα0 with rfl | hpos
      · simpa only [sub_zero] using (hthm.2.2.2.2.2.2 ht).2
      · exact (hthm.2.2.2.2.2.1 ht hpos hα1).2
    have hNe : Tendsto (fun N : ℕ ↦ modelEffectivePopSize μ X N) atTop (𝓝 ((1 - α)⁻¹)) :=
      (hc.inv₀ (sub_pos.mpr hα1).ne').congr fun N ↦ by
        rw [modelEffectivePopSize_eq_one_div, one_div]
    refine ⟨hc, hNe, fun hpos hlt ↦ (hthm.2.2.2.2.2.1 ht hpos hlt).1, ?_⟩
    rintro rfl; exact (hthm.2.2.2.2.2.2 ht).1

end UnifiedTheorem1

/-! ### 2. Section 2 Remark 1: Constant Slowly Varying Function and Harmonic Tail -/

section Remark1

/-- For any constant $C$ and $x \ge 1$, $\ell^*(x) = \int_1^x \frac{C}{t}\,\mathrm{d}t = C \log x$.
-/
lemma logIntegralStar_const (C : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    logIntegralStar (fun _ ↦ C) x = C * Real.log x := by
  rw [logIntegralStar_apply]
  have h1 : (fun t : ℝ ↦ C / t) = fun t ↦ C * t⁻¹ := funext fun t ↦ div_eq_mul_inv C t
  rw [h1, intervalIntegral.integral_const_mul,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx), div_one]

/-- **Section 2 Remark 1 (constant slowly varying factor $\ell \equiv C > 0$, $\alpha = 1$)**:
when `HasRegularTail μ X 1 (fun _ ↦ C)` with $C > 0$, necessarily $\mathbb{E}[X_0] = \infty$, the
choice $a_1 = 1$, $a_N = C N \log N$ ($N \ge 2$) satisfies $\ell^*(a_N) \sim a_N / N$,
$c_N \sim 1 / \log N$, and the model lies in the domain of attraction of the Bolthausen–Sznitman
coalescent. -/
theorem remark1_const_slowlyVarying {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {C : ℝ} (hC : 0 < C)
    (ht : HasRegularTail μ X 1 (fun _ ↦ C)) :
    let a : ℕ → ℝ := fun N ↦ if N ≤ 1 then 1 else C * (N : ℝ) * Real.log (N : ℝ)
    ¬ Integrable (X 0) μ ∧ (∀ N : ℕ, 0 < a N) ∧ Tendsto a atTop atTop ∧
      ((fun N : ℕ ↦ logIntegralStar (fun _ ↦ C) (a N)) ~[atTop] (fun N ↦ a N / (N : ℝ))) ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop] (fun N ↦ 1 / Real.log (N : ℝ))) ∧
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) bolthausenSznitmanCoalescentLaw := by
  intro a
  have hnot : ¬ Integrable (X 0) μ := fun hint ↦ by
    have h0 := ht.tendsto_zero_of_one_of_integrable hX hint
    exact hC.ne' (tendsto_const_nhds_iff.mp h0)
  have ha_pos : ∀ N : ℕ, 0 < a N := fun N ↦ by
    dsimp only [a]; split_ifs with h
    · exact zero_lt_one
    · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
      positivity
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha_top : Tendsto a atTop atTop := by
    have hlow : Tendsto (fun N : ℕ ↦ (C * Real.log 2) * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hC (Real.log_pos one_lt_two))
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp only [a]; simp only [show ¬ N ≤ 1 by omega, ↓reduceIte]
    have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two hN2
    calc (C * Real.log 2) * (N : ℝ) = C * (N : ℝ) * Real.log 2 := by ring
      _ ≤ C * (N : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hlog_log : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 0) :=
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlog_top).congr
      fun _ ↦ rfl
  have hlog_C : Tendsto (fun N : ℕ ↦ Real.log C / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hstar_eq : (fun N : ℕ ↦ logIntegralStar (fun _ ↦ C) (a N)) ~[atTop]
      (fun N ↦ a N / (N : ℝ)) := by
    refine isEquivalent_of_tendsto_one ?_
    have hsum : Tendsto (fun N : ℕ ↦
        1 + Real.log C / Real.log (N : ℝ) + Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hlog_C).add hlog_log
    refine hsum.congr' ((eventually_ge_atTop 2).and
      ((ha_top.eventually (eventually_ge_atTop (1 : ℝ))).and
      (hlog_top.eventually (eventually_gt_atTop (0 : ℝ)))) |>.mono fun N ⟨hN2, ha1, hlogpos⟩ ↦ ?_)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have haN_eq : a N = C * (N : ℝ) * Real.log (N : ℝ) := by
      dsimp only [a]; simp only [show ¬ N ≤ 1 by omega, ↓reduceIte]
    dsimp only [Pi.div_apply]
    rw [logIntegralStar_const C ha1, haN_eq, Real.log_mul (mul_pos hC hNpos).ne' hlogpos.ne',
      Real.log_mul hC.ne' hNpos.ne']
    have hmul : C * (N : ℝ) * Real.log (N : ℝ) / (N : ℝ) = C * Real.log (N : ℝ) := by
      rw [mul_right_comm, mul_div_cancel_right₀ _ hNpos.ne']
    rw [hmul]; field_simp [hC.ne', hlogpos.ne']; ring
  have hloc : LocallyIntegrableOn (fun _ : ℝ ↦ C) (Ici 1) volume :=
    continuousOn_const.locallyIntegrableOn measurableSet_Ici
  have hc_div := (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean
    ht hloc hnot ha_pos ha_top hstar_eq).2
  have hc_log : (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
      (fun N ↦ 1 / Real.log (N : ℝ)) :=
    hc_div.trans (EventuallyEq.isEquivalent ((eventually_ge_atTop 2).mono fun N hN2 ↦ by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      change (N : ℝ) * C / a N = 1 / Real.log (N : ℝ)
      have haN_eq : a N = C * (N : ℝ) * Real.log (N : ℝ) := by
        dsimp only [a]; simp only [show ¬ N ≤ 1 by omega, ↓reduceIte]
      rw [haN_eq]; field_simp [hC.ne', hNpos.ne']))
  exact ⟨hnot, ha_pos, ha_top, hstar_eq, hc_log,
    hX.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail ht⟩

private lemma harmonic_real_hasSum_from (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ if m ≤ k then 1 / ((k : ℝ) * ((k : ℝ) + 1)) else 0) (1 / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnonneg : ∀ k : ℕ, 0 ≤ if m ≤ k then 1 / ((k : ℝ) * ((k : ℝ) + 1)) else 0 := fun k ↦ by
    split_ifs <;> positivity
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      if m ≤ k then 1 / ((k : ℝ) * ((k : ℝ) + 1)) else 0) atTop (𝓝 (1 / (m : ℝ))) := by
    have h0 : Tendsto (fun N : ℕ ↦ 1 / (m : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h0.congr' ((eventually_ge_atTop m).mono fun N hN ↦ ?_)
    have hpart : ∀ n : ℕ, m ≤ n →
        ∑ k ∈ Finset.range n, (if m ≤ k then 1 / ((k : ℝ) * ((k : ℝ) + 1)) else 0) =
          1 / (m : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [sub_self]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_range] at hk; simp [show ¬ m ≤ k by omega]
      | succ n hmn ih =>
        rw [Finset.sum_range_succ, ih]; simp only [hmn, ↓reduceIte]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hn0, hn1]; ring
    exact (hpart N hN).symm
  exact (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr hlim

private lemma harmonicTail_hasSum_ennreal :
    HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ≥0∞) else
      ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1)))) 1 := by
  have hr : HasSum (fun k : ℕ ↦ if 1 ≤ k then 1 / ((k : ℝ) * ((k : ℝ) + 1)) else 0) 1 := by
    simpa only [Nat.cast_one, div_one] using harmonic_real_hasSum_from 1 le_rfl
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have hlim := ENNReal.tendsto_ofReal hr.tendsto_sum_nat
  rw [ENNReal.ofReal_one] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> positivity]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, show 1 ≤ k by omega]

/-- Discrete PMF on `ℕ` with $p_0 = 0$ and $p_k = \frac{1}{k(k + 1)}$ for $k \ge 1$. -/
noncomputable def harmonicTailPMF : PMF ℕ :=
  ⟨fun k ↦ if k = 0 then 0 else ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))),
    harmonicTail_hasSum_ennreal⟩

lemma harmonicTailPMF_def :
    (harmonicTailPMF : ℕ → ℝ≥0∞) =
      fun k : ℕ ↦ if k = 0 then 0 else ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
  rfl

@[simp]
lemma harmonicTailPMF_zero : harmonicTailPMF 0 = 0 := by
  rw [harmonicTailPMF_def]; rfl

@[simp]
lemma harmonicTailPMF_of_pos {k : ℕ} (hk : 1 ≤ k) :
    harmonicTailPMF k = ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
  rw [harmonicTailPMF_def]
  change (if k = 0 then 0 else ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1)))) = _
  simp [show k ≠ 0 by omega]

/-- Probability measure on `ℕ` associated with `harmonicTailPMF`. -/
noncomputable def harmonicTailMeasure : Measure ℕ :=
  harmonicTailPMF.toMeasure

lemma harmonicTailMeasure_def : harmonicTailMeasure = harmonicTailPMF.toMeasure := by rfl

instance instIsProbabilityMeasureHarmonicTailMeasure :
    IsProbabilityMeasure harmonicTailMeasure := by
  rw [harmonicTailMeasure_def]; infer_instance

/-- Exact tail formula for `harmonicTailMeasure.map Nat.cast`:
$\mathbb{P}(X > x) = \frac{1}{\lfloor x \rfloor + 1}$ for all $x \ge 0$. -/
theorem harmonicTailMeasure_map_natCast_tail {x : ℝ} (hx : 0 ≤ x) :
    (harmonicTailMeasure.map (Nat.cast : ℕ → ℝ)).real (Ioi x) = 1 / ((⌊x⌋₊ : ℝ) + 1) := by
  have hm : 1 ≤ ⌊x⌋₊ + 1 := Nat.le_add_left 1 _
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Ioi x = Ici (⌊x⌋₊ + 1) := by
    ext k; simp only [mem_preimage, mem_Ioi, mem_Ici, Nat.succ_le_iff, Nat.floor_lt hx]
  have hr := harmonic_real_hasSum_from (⌊x⌋₊ + 1) hm
  have hsum_enn : ∑' k : ℕ, (Ici (⌊x⌋₊ + 1)).indicator harmonicTailPMF k =
      ENNReal.ofReal (1 / ((⌊x⌋₊ : ℝ) + 1)) := by
    refine HasSum.tsum_eq ?_
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have hlim := ENNReal.tendsto_ofReal hr.tendsto_sum_nat
    push_cast at hlim
    refine hlim.congr fun N ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> positivity]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ⌊x⌋₊ + 1 ≤ k
    · rw [Set.indicator_of_mem (show k ∈ Ici (⌊x⌋₊ + 1) from hk),
        harmonicTailPMF_of_pos (hm.trans hk)]
      simp only [hk, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show k ∉ Ici (⌊x⌋₊ + 1) from hk)]
      simp only [hk, ↓reduceIte, ENNReal.ofReal_zero]
  rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) measurableSet_Ioi, hpre,
    harmonicTailMeasure_def, PMF.toMeasure_apply (p := harmonicTailPMF) measurableSet_Ici,
    hsum_enn, ENNReal.toReal_ofReal (by positivity)]

/-- **Section 2 Remark 1 (discrete harmonic-tail example)**: the i.i.d. model with distribution
`harmonicTailMeasure.map Nat.cast` ($\mathbb{P}(X = k) = 1 / (k(k + 1))$) satisfies
`HasRegularTail μ X 1 (fun _ ↦ 1)`, lies in the domain of attraction of the Bolthausen–Sznitman
coalescent, and has $c_N \sim 1 / \log N$. -/
theorem harmonicTailMeasure_bolthausenSznitman :
    let ν := harmonicTailMeasure.map (Nat.cast : ℕ → ℝ)
    let μ := canonicalIIDMeasure ν
    let X := canonicalIIDSeq
    IsProbabilityMeasure ν ∧ IsIIDPosSeq μ X ∧ HasRegularTail μ X 1 (fun _ ↦ 1) ∧
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) bolthausenSznitmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop] (fun N ↦ 1 / Real.log (N : ℝ))) := by
  intro ν μ X
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have hpos_ν : ∀ᵐ x ∂ν, 0 < x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext; simp]
    have h0 : harmonicTailMeasure {0} = 0 := by
      rw [harmonicTailMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        harmonicTailPMF_zero]
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
    exact measure_mono_null (fun k (hk : (k : ℝ) ≤ 0) ↦ by
      have : k = 0 := by exact_mod_cast le_antisymm hk (Nat.cast_nonneg k)
      simp [this]) h0
  have hX := isIIDPosSeq_canonicalIID hpos_ν
  have htail_eq : (fun x : ℝ ↦ μ.real {ω | x < X 0 ω}) ~[atTop]
      (fun x : ℝ ↦ x ^ (-1 : ℝ) * 1) := by
    refine isEquivalent_of_tendsto_one ?_
    have hlow : ∀ᶠ x : ℝ in atTop, x / (x + 1) ≤ μ.real {ω | x < X 0 ω} / (x ^ (-1 : ℝ) * 1) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have hmap : μ.real {ω | x < X 0 ω} = ν.real (Ioi x) := by
        conv_rhs => rw [← lawX_canonicalIID ν, lawX_def, Measure.real_def,
          Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
        rfl
      rw [hmap, harmonicTailMeasure_map_natCast_tail hx0.le, Real.rpow_neg_one, mul_one]
      have hfl : (⌊x⌋₊ : ℝ) + 1 ≤ x + 1 := by linarith [Nat.floor_le hx0.le]
      rw [one_div, div_inv_eq_mul, inv_mul_eq_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hfl) hx0.le
    have hhigh : ∀ᶠ x : ℝ in atTop, μ.real {ω | x < X 0 ω} / (x ^ (-1 : ℝ) * 1) ≤ 1 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have hmap : μ.real {ω | x < X 0 ω} = ν.real (Ioi x) := by
        conv_rhs => rw [← lawX_canonicalIID ν, lawX_def, Measure.real_def,
          Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
        rfl
      rw [hmap, harmonicTailMeasure_map_natCast_tail hx0.le, Real.rpow_neg_one, mul_one,
        one_div, div_inv_eq_mul, inv_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (Nat.lt_floor_add_one x).le
    have hlim_low : Tendsto (fun x : ℝ ↦ x / (x + 1)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_id)
      rw [add_zero] at h
      have hinv : Tendsto (fun x : ℝ ↦ (1 + 1 / id x)⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one] using h.inv₀ one_ne_zero
      refine hinv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      simp only [id_eq]; field_simp [hx.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh
  have ht : HasRegularTail μ X 1 (fun _ ↦ 1) :=
    ⟨measurable_const, fun _ _ ↦ zero_lt_one, isSlowlyVarying_const zero_lt_one, htail_eq⟩
  have hrem := remark1_const_slowlyVarying hX zero_lt_one ht
  exact ⟨hprob_ν, hX, ht, hrem.2.2.2.2.2, hrem.2.2.2.2.1⟩

end Remark1

/-! ### 3. Section 2 Remark 2: Infinite $\mathbb{E}[1 / S_N]$ with Kingman Attraction -/

section Remark2

/-- Density of the Remark 2 distribution on $(0, 1]$, corresponding to the CDF
$F(x) = 1 / (1 - \log x)$. -/
noncomputable def rem2Density (x : ℝ) : ℝ :=
  if x ∈ Ioc 0 1 then (x * (1 - Real.log x) ^ 2)⁻¹ else 0

lemma rem2Density_def :
    rem2Density = fun x : ℝ ↦ if x ∈ Ioc 0 1 then (x * (1 - Real.log x) ^ 2)⁻¹ else 0 := by rfl

@[simp]
lemma rem2Density_of_mem {x : ℝ} (hx : x ∈ Ioc 0 1) :
    rem2Density x = (x * (1 - Real.log x) ^ 2)⁻¹ := by
  rw [rem2Density_def]; simp only [hx, ↓reduceIte]

@[simp]
lemma rem2Density_of_notMem {x : ℝ} (hx : x ∉ Ioc 0 1) : rem2Density x = 0 := by
  rw [rem2Density_def]; simp only [hx, ↓reduceIte]

private lemma one_sub_log_ge_one {x : ℝ} (hx : x ∈ Ioc 0 1) : 1 ≤ 1 - Real.log x := by
  have := Real.log_nonpos hx.1.le hx.2; linarith

private lemma rem2Density_nonneg (x : ℝ) : 0 ≤ rem2Density x := by
  by_cases hx : x ∈ Ioc 0 1
  · rw [rem2Density_of_mem hx]
    have := hx.1; have := one_sub_log_ge_one hx; positivity
  · rw [rem2Density_of_notMem hx]

private lemma measurable_rem2Density : Measurable rem2Density := by
  rw [rem2Density_def]
  exact Measurable.ite measurableSet_Ioc
    ((measurable_id.mul ((measurable_const.sub Real.measurable_log).pow_const 2)).inv)
    measurable_const

/-- Probability measure on `ℝ` with density `rem2Density`, having CDF
$P(X \le x) = 1 / (1 - \log x)$ for $x \in (0, 1]$. -/
noncomputable def rem2Measure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (rem2Density x))

lemma rem2Measure_def :
    rem2Measure = volume.withDensity (fun x ↦ ENNReal.ofReal (rem2Density x)) := by rfl

private lemma hasDerivAt_inv_one_sub_log {x : ℝ} (hx : x ∈ Ioc 0 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.log t)⁻¹) (rem2Density x) x := by
  have h1 : 0 < 1 - Real.log x := zero_lt_one.trans_le (one_sub_log_ge_one hx)
  have hd : HasDerivAt (fun t : ℝ ↦ (1 - Real.log t)⁻¹)
      (-(0 - x⁻¹) / (1 - Real.log x) ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx.1.ne')).inv h1.ne'
  rw [rem2Density_of_mem hx]
  refine hd.congr_deriv ?_
  field_simp [hx.1.ne', h1.ne']; ring

private lemma continuousOn_rem2Density_Ioc : ContinuousOn rem2Density (Ioc 0 1) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ (x * (1 - Real.log x) ^ 2)⁻¹) (Ioc 0 1) := by
    refine ContinuousOn.inv₀ (continuousOn_id.mul
      ((continuousOn_const.sub
        (Real.continuousOn_log.mono fun (x : ℝ) (hx : x ∈ Ioc 0 1) ↦ hx.1.ne')).pow 2))
      fun x hx ↦ ?_
    have := hx.1; have := one_sub_log_ge_one hx; positivity
  exact h1.congr fun x hx ↦ rem2Density_of_mem hx

private lemma rem2Measure_Ioc_eq {x : ℝ} (hx : x ∈ Ioc 0 1) :
    rem2Measure (Ioc 0 x) = ENNReal.ofReal (1 / (1 - Real.log x)) := by
  let F : ℝ → ℝ := fun t ↦ (1 - Real.log t)⁻¹
  let a : ℕ → ℝ := fun n ↦ x / ((n : ℝ) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos hx.1 (by positivity)
  have ha_lt : ∀ n : ℕ, a n < x := fun n ↦
    div_lt_self hx.1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha_anti : Antitone a := fun m n hmn ↦
    div_le_div_of_nonneg_left hx.1.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
  have ha_zero : Tendsto a atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ha_pos⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hF_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (F x - F (a n))) atTop
      (𝓝 (ENNReal.ofReal (F x))) := by
    have hlog_bot : Tendsto (fun n : ℕ ↦ Real.log (a n)) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp ha_zero
    have hden_top : Tendsto (fun n : ℕ ↦ 1 - Real.log (a n)) atTop atTop :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        (tendsto_neg_atBot_atTop.comp hlog_bot)).congr fun n ↦ by
          dsimp [Function.comp]; ring
    have hFa_zero : Tendsto (fun n : ℕ ↦ F (a n)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden_top
    simpa only [sub_zero] using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x :=
      F x)).sub hFa_zero)
  have hint_n : ∀ n : ℕ,
      ∫⁻ t in Ioc (a n) x, ENNReal.ofReal (rem2Density t) = ENNReal.ofReal (F x - F (a n)) := by
    intro n
    have hsub : Icc (a n) x ⊆ Ioc 0 1 := fun t ht ↦ ⟨(ha_pos n).trans_le ht.1, ht.2.trans hx.2⟩
    have hcont : ContinuousOn rem2Density (Icc (a n) x) :=
      continuousOn_rem2Density_Ioc.mono hsub
    have hftc : ∫ t in (a n)..x, rem2Density t = F x - F (a n) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_inv_one_sub_log (hsub (uIcc_of_le (ha_lt n).le ▸ ht)))
        (hcont.intervalIntegrable_of_Icc (ha_lt n).le)
    have hint_on : IntegrableOn rem2Density (Ioc (a n) x) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_lt n).le).mp
        (hcont.intervalIntegrable_of_Icc (ha_lt n).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (Eventually.of_forall rem2Density_nonneg),
      ← intervalIntegral.integral_of_le (ha_lt n).le, hftc]
  have hmono_ind : Monotone (fun n : ℕ ↦
      (Ioc (a n) x).indicator (fun t ↦ ENNReal.ofReal (rem2Density t))) := by
    intro m n hmn t
    by_cases ht : t ∈ Ioc (a m) x
    · have ht' : t ∈ Ioc (a n) x := ⟨(ha_anti hmn).trans_lt ht.1, ht.2⟩
      dsimp only
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · dsimp only
      rw [Set.indicator_of_notMem ht]; exact bot_le
  have hsup_eq : (fun t : ℝ ↦ ⨆ n : ℕ,
      (Ioc (a n) x).indicator (fun s ↦ ENNReal.ofReal (rem2Density s)) t) =
      (Ioc 0 x).indicator (fun s ↦ ENNReal.ofReal (rem2Density s)) := by
    ext t
    by_cases ht : t ∈ Ioc 0 x
    · obtain ⟨n, hn⟩ := exists_nat_gt (x / t)
      rw [div_lt_iff₀ ht.1] at hn
      have hnt : t ∈ Ioc (a n) x := by
        refine ⟨(div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr ?_, ht.2⟩
        nlinarith [ht.1]
      refine le_antisymm (iSup_le fun m ↦ ?_) ?_
      · by_cases hm : t ∈ Ioc (a m) x
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem hm]; exact bot_le
      · rw [Set.indicator_of_mem ht]
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem hnt])
    · have hnot : ∀ n : ℕ, t ∉ Ioc (a n) x := fun n hm ↦ ht ⟨(ha_pos n).trans hm.1, hm.2⟩
      simp [ht, hnot]
  rw [rem2Measure_def, withDensity_apply _ measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc,
    ← hsup_eq, lintegral_iSup (fun n ↦ measurable_rem2Density.ennreal_ofReal.indicator
      measurableSet_Ioc) hmono_ind]
  have hsup_val : ⨆ n : ℕ, ∫⁻ t,
      (Ioc (a n) x).indicator (fun s ↦ ENNReal.ofReal (rem2Density s)) t =
      ⨆ n : ℕ, ENNReal.ofReal (F x - F (a n)) :=
    iSup_congr fun n ↦ by rw [lintegral_indicator measurableSet_Ioc, hint_n n]
  rw [hsup_val]
  have hF_mono : Monotone (fun n : ℕ ↦ ENNReal.ofReal (F x - F (a n))) := fun m n hmn ↦ by
    apply ENNReal.ofReal_le_ofReal
    have hm1 : 0 < 1 - Real.log (a m) :=
      zero_lt_one.trans_le (one_sub_log_ge_one ⟨ha_pos m, (ha_lt m).le.trans hx.2⟩)
    have hn1 : 0 < 1 - Real.log (a n) :=
      zero_lt_one.trans_le (one_sub_log_ge_one ⟨ha_pos n, (ha_lt n).le.trans hx.2⟩)
    have hlog_le : Real.log (a n) ≤ Real.log (a m) :=
      Real.log_le_log (ha_pos n) (ha_anti hmn)
    have hF_le : F (a n) ≤ F (a m) :=
      inv_anti₀ hm1 (by linarith)
    linarith
  exact (tendsto_nhds_unique (tendsto_atTop_iSup hF_mono) hF_lim).trans (by simp [F, one_div])

/-- `rem2Measure` assigns zero mass to $(-\infty, 0]$. -/
theorem rem2Measure_Iic_zero : rem2Measure (Iic 0) = 0 := by
  rw [rem2Measure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_eq_zero_iff measurableSet_Iic measurable_rem2Density.ennreal_ofReal]
  exact Eventually.of_forall fun x (hx : x ≤ 0) ↦ by
    rw [rem2Density_of_notMem (fun h ↦ hx.not_gt h.1), ENNReal.ofReal_zero]

/-- `rem2Measure` assigns zero mass to $(1, \infty)$. -/
theorem rem2Measure_Ioi_one : rem2Measure (Ioi 1) = 0 := by
  rw [rem2Measure_def, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_eq_zero_iff measurableSet_Ioi measurable_rem2Density.ennreal_ofReal]
  exact Eventually.of_forall fun x (hx : 1 < x) ↦ by
    rw [rem2Density_of_notMem (fun h ↦ hx.not_ge h.2), ENNReal.ofReal_zero]

/-- `rem2Measure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rem2Measure : IsProbabilityMeasure rem2Measure := by
  refine ⟨?_⟩
  have h1 : rem2Measure (Ioc 0 1) = 1 := by
    rw [rem2Measure_Ioc_eq ⟨zero_lt_one, le_rfl⟩, Real.log_one, sub_zero, div_one,
      ENNReal.ofReal_one]
  have hu : (univ : Set ℝ) = (Iic 0 ∪ Ioc 0 1) ∪ Ioi 1 := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
    rcases le_or_gt x 0 with hx0 | hx0
    · exact Or.inl (Or.inl hx0)
    · rcases le_or_gt x 1 with hx1 | hx1
      · exact Or.inl (Or.inr ⟨hx0, hx1⟩)
      · exact Or.inr hx1
  rw [hu, measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with h1 | h1
    · exact h2.not_ge (h1.trans zero_le_one)
    · exact h2.not_ge h1.2) measurableSet_Ioi,
    measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    rem2Measure_Iic_zero, rem2Measure_Ioi_one, h1, zero_add, add_zero]

instance instIsProbabilityMeasureRem2Measure : IsProbabilityMeasure rem2Measure :=
  isProbabilityMeasure_rem2Measure

/-- Explicit cumulative distribution function $\mathbb{P}(X \le x) = 1 / (1 - \log x)$ for
$x \in (0, 1]$ under `rem2Measure`. -/
theorem rem2Measure_real_Iic {x : ℝ} (hx : x ∈ Ioc 0 1) :
    rem2Measure.real (Iic x) = 1 / (1 - Real.log x) := by
  have hunion : Iic x = Iic 0 ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx.1.le).symm
  rw [Measure.real_def, hunion, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    rem2Measure_Iic_zero, zero_add, rem2Measure_Ioc_eq hx, ENNReal.toReal_ofReal (by
      have := one_sub_log_ge_one hx; positivity)]

private lemma rem2Measure_real_Ioi {t : ℝ} (ht : 0 < t) :
    rem2Measure.real (Ioi t) = if t ≤ 1 then 1 - 1 / (1 - Real.log t) else 0 := by
  split_ifs with ht1
  · rw [show Ioi t = (Iic t)ᶜ by ext; simp, measureReal_compl measurableSet_Iic, probReal_univ,
      rem2Measure_real_Iic ⟨ht, ht1⟩]
  · rw [Measure.real_def, measure_mono_null (Ioi_subset_Ioi (not_le.mp ht1).le)
      rem2Measure_Ioi_one, ENNReal.toReal_zero]

private lemma integral_exp_mul_left (c : ℝ) (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ ↦ by
    simpa [mul_comm c x, mul_div_cancel_right₀ _ hc] using
      ((hasDerivAt_id x).const_mul c).exp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_id).rexp.intervalIntegrable a b), sub_div]

private lemma rem2_laplace_formula {u : ℝ} (hu : 0 < u) :
    laplaceX (canonicalIIDMeasure rem2Measure) canonicalIIDSeq u =
      Real.exp (-u) + u * ∫ t in Ioc (0 : ℝ) 1, Real.exp (-u * t) / (1 - Real.log t) := by
  let μ := canonicalIIDMeasure rem2Measure
  let X := canonicalIIDSeq
  have hX : IsIIDPosSeq μ X := isIIDPosSeq_canonicalIID (ae_iff.mpr (by
    rw [show {x : ℝ | ¬ 0 < x} = Iic 0 by ext; simp]; exact rem2Measure_Iic_zero))
  have hneg : rem2Measure (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self rem2Measure_Iic_zero
  have h1sub := ProbabilityTheory.one_sub_integral_exp_neg_mul_eq hneg hu
  rw [← lawX_canonicalIID rem2Measure, ← hX.laplaceX_eq_integral_lawX u,
    lawX_canonicalIID rem2Measure] at h1sub
  have hint_exp01 : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t)) (Ioc 0 1) volume :=
    (continuous_const.mul continuous_id).rexp.continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_log01 : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) / (1 - Real.log t))
      (Ioc 0 1) volume := by
    refine hint_exp01.mono' (((measurable_id.const_mul (-u)).exp).div
      (measurable_const.sub Real.measurable_log)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hden := one_sub_log_ge_one ht
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
    exact div_le_self (Real.exp_pos _).le hden
  have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * rem2Measure.real (Ioi t) =
      (∫ t in Ioc (0 : ℝ) 1, Real.exp (-u * t)) -
        ∫ t in Ioc (0 : ℝ) 1, Real.exp (-u * t) / (1 - Real.log t) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    have hzero : ∫ t in Ioi (1 : ℝ), Real.exp (-u * t) * rem2Measure.real (Ioi t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 1 < t) ↦ by
        rw [rem2Measure_real_Ioi (zero_lt_one.trans ht)]
        simp only [ht.not_ge, ↓reduceIte, mul_zero]
    have hint_full : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * rem2Measure.real (Ioi t))
        (Ioc 0 1) volume :=
      (hint_exp01.sub hint_log01).congr_fun (fun t ht ↦ by
        dsimp only [Pi.sub_apply]
        rw [rem2Measure_real_Ioi ht.1]
        simp only [ht.2, ↓reduceIte, mul_sub, mul_one, mul_one_div]) measurableSet_Ioc
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_full
      ((integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi 1) volume).congr_fun
        (fun t (ht : 1 < t) ↦ by
          rw [rem2Measure_real_Ioi (zero_lt_one.trans ht)]
          simp only [ht.not_ge, ↓reduceIte, mul_zero])
        measurableSet_Ioi), hzero, add_zero]
    have hcongr_int : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-u * t) * rem2Measure.real (Ioi t) =
        ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-u * t) - Real.exp (-u * t) / (1 - Real.log t)) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [rem2Measure_real_Ioi ht.1]
        simp only [ht.2, ↓reduceIte, mul_sub, mul_one, mul_one_div]
    rw [hcongr_int, integral_sub hint_exp01 hint_log01]
  have hexp_val : u * ∫ t in Ioc (0 : ℝ) 1, Real.exp (-u * t) = 1 - Real.exp (-u) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_left (-u) (neg_ne_zero.mpr hu.ne')]
    simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp [hu.ne']; ring
  rw [hsplit, mul_sub, hexp_val] at h1sub
  linarith

private lemma rem2_laplace_isEquivalent :
    laplaceX (canonicalIIDMeasure rem2Measure) canonicalIIDSeq ~[atTop]
      (fun u : ℝ ↦ 1 / Real.log u) := by
  let μ := canonicalIIDMeasure rem2Measure
  let X := canonicalIIDSeq
  refine isEquivalent_of_tendsto_one ?_
  have h0_exp : Tendsto (fun u : ℝ ↦ Real.log u * Real.exp (-u)) atTop (𝓝 0) := by
    have h1 := isLittleO_log_rpow_atTop one_pos
    have h2 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa only [pow_one, Real.exp_neg, ← div_eq_mul_inv] using
        (Real.isLittleO_pow_exp_atTop (n := 1)).tendsto_div_nhds_zero
    have hprod := h1.tendsto_div_nhds_zero.mul h2
    rw [zero_mul] at hprod
    refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.div_apply]; rw [Real.rpow_one]; field_simp [hu.ne']
  let g : ℝ → ℝ → ℝ := fun u s ↦ Real.exp (-s) * (Real.log u / (1 + Real.log u - Real.log s))
  have hpiece1 : Tendsto (fun u : ℝ ↦ ∫ s in Ioc (0 : ℝ) 1, g u s) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) 1, Real.exp (-s))) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioc 0 1) volume :=
      continuous_neg.rexp.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ Real.exp (-s))
      (Eventually.of_forall fun u ↦ ((continuous_neg.rexp.measurable).mul
        (measurable_const.div (measurable_const.sub Real.measurable_log))).aestronglyMeasurable)
      ?_ hdom ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
      have hls : Real.log s ≤ 0 := Real.log_nonpos hs.1.le hs.2
      have hden : 1 + Real.log u ≤ 1 + Real.log u - Real.log s := by linarith
      have hpos : 0 < 1 + Real.log u - Real.log s := by linarith
      have hrat : Real.log u / (1 + Real.log u - Real.log s) ≤ 1 :=
        (div_le_one hpos).mpr (by linarith)
      dsimp only [g]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hlu hpos.le))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hrat
    · have h1 : Tendsto (fun u : ℝ ↦ Real.log u / (1 + Real.log u - Real.log s)) atTop (𝓝 1) := by
        have hinv := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := 1 - Real.log s)).div_atTop Real.tendsto_log_atTop)
        rw [add_zero] at hinv
        have hinv' : Tendsto (fun u : ℝ ↦ (1 + (1 - Real.log s) / Real.log u)⁻¹) atTop (𝓝 1) := by
          simpa only [inv_one] using hinv.inv₀ one_ne_zero
        refine hinv'.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦ ?_)
        have hlu : Real.log u ≠ 0 := (Real.log_pos hu).ne'
        field_simp [hlu]; ring
      simpa only [mul_one] using (tendsto_const_nhds (x := Real.exp (-s))).mul h1
  have hpiece2 : Tendsto (fun u : ℝ ↦ ∫ s in Ioc (1 : ℝ) √u, g u s) atTop
      (𝓝 (∫ s in Ioi (1 : ℝ), Real.exp (-s))) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ 2 * Real.exp (-s)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).congr_fun
        (fun s _ ↦ by ring_nf) measurableSet_Ioi |>.const_mul 2
    have htend : Tendsto (fun u : ℝ ↦ ∫ s in Ioi (1 : ℝ), (Ioc (1 : ℝ) √u).indicator (g u) s)
        atTop (𝓝 (∫ s in Ioi (1 : ℝ), Real.exp (-s))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ 2 * Real.exp (-s))
        (Eventually.of_forall fun u ↦ (((continuous_neg.rexp.measurable).mul
          (measurable_const.div (measurable_const.sub Real.measurable_log))).indicator
            measurableSet_Ioc).aestronglyMeasurable)
        ?_ hdom ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 1 < s) ↦ ?_)
      · filter_upwards [eventually_ge_atTop (4 : ℝ)] with u hu
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
        by_cases hm : s ∈ Ioc (1 : ℝ) √u
        · have hs0 : 0 < s := zero_lt_one.trans hs
          have hu0 : 0 < u := by linarith
          have hlu : 0 < Real.log u := Real.log_pos (by linarith)
          have hls_le : Real.log s ≤ (1 / 2 : ℝ) * Real.log u := by
            calc Real.log s ≤ Real.log √u := Real.log_le_log hs0 hm.2
              _ = (1 / 2 : ℝ) * Real.log u := by
                  rw [Real.sqrt_eq_rpow, Real.log_rpow hu0]
          have hden : (1 / 2 : ℝ) * Real.log u ≤ 1 + Real.log u - Real.log s := by linarith
          have hden_pos : 0 < 1 + Real.log u - Real.log s := by linarith
          have hrat : Real.log u / (1 + Real.log u - Real.log s) ≤ 2 :=
            (div_le_iff₀ hden_pos).mpr (by linarith)
          rw [Set.indicator_of_mem hm]
          dsimp only [g]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hlu.le hden_pos.le))]
          linarith [mul_le_mul_of_nonneg_left hrat (Real.exp_pos (-s)).le]
        · rw [Set.indicator_of_notMem hm, norm_zero]; positivity
      · have hsqrt_top : Tendsto (fun u : ℝ ↦ √u) atTop atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun u ↦
            (Real.sqrt_eq_rpow u).symm
        have h1 : Tendsto (fun u : ℝ ↦ Real.log u / (1 + Real.log u - Real.log s)) atTop (𝓝 1) := by
          have hinv := (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := 1 - Real.log s)).div_atTop Real.tendsto_log_atTop)
          rw [add_zero] at hinv
          have hinv' : Tendsto (fun u : ℝ ↦ (1 + (1 - Real.log s) / Real.log u)⁻¹) atTop (𝓝 1) := by
            simpa only [inv_one] using hinv.inv₀ one_ne_zero
          refine hinv'.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦ ?_)
          have hlu : Real.log u ≠ 0 := (Real.log_pos hu).ne'
          field_simp [hlu]; ring
        have hlim := (tendsto_const_nhds (x := Real.exp (-s))).mul h1; rw [mul_one] at hlim
        refine hlim.congr' ((hsqrt_top.eventually (eventually_ge_atTop s)).mono fun u hu ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem (⟨hs, hu⟩ : s ∈ Ioc 1 √u)]
    refine htend.congr' (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc,
      Set.indicator_indicator, inter_eq_right.mpr Ioc_subset_Ioi_self]
  have hpiece3 : Tendsto (fun u : ℝ ↦ ∫ s in Ioc √u u, g u s) atTop (𝓝 0) := by
    have hsqrt_exp : Tendsto (fun u : ℝ ↦ Real.log u * Real.exp (-√u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ (2 * y) * Real.exp (-y)) atTop (𝓝 0) := by
        simpa only [mul_zero, Real.exp_neg, ← div_eq_mul_inv] using
          ((Real.isLittleO_pow_exp_atTop (n := 1)).tendsto_div_nhds_zero.const_mul 2).congr
            fun y ↦ by rw [pow_one]; ring
      have hsqrt_top : Tendsto (fun u : ℝ ↦ √u) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun u ↦
          (Real.sqrt_eq_rpow u).symm
      refine squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono fun u hu ↦
        mul_nonneg (Real.log_nonneg hu) (Real.exp_pos _).le) ?_ (h1.comp hsqrt_top)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 < u := zero_lt_one.trans_le hu
      have hsqrt_pos : 0 < √u := Real.sqrt_pos.mpr hu0
      have hlog_le : Real.log u ≤ 2 * √u := by
        have h1' : Real.log √u ≤ √u := (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
        have h2' : Real.log u = 2 * Real.log √u := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow hu0]; ring
        linarith
      exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
    refine squeeze_zero' ((eventually_ge_atTop (4 : ℝ)).mono fun u hu ↦ ?_) ?_ hsqrt_exp
    · refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
      have hls : Real.log s ≤ Real.log u := Real.log_le_log ((Real.sqrt_pos.mpr (by linarith)).trans
        hs.1) hs.2
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg hlu (by linarith))
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with u hu
      have hsu : √u ≤ u := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u)]
      have hint_g : IntegrableOn (g u) (Ioc √u u) volume := by
        refine (continuous_neg.rexp.continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).const_mul (Real.log u) |>.mono'
          (((continuous_neg.rexp.measurable).mul
            (measurable_const.div (measurable_const.sub Real.measurable_log))).aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
        have hs0 : 0 < s := (Real.sqrt_pos.mpr (by linarith)).trans hs.1
        have hls : Real.log s ≤ Real.log u := Real.log_le_log hs0 hs.2
        have hden : 1 ≤ 1 + Real.log u - Real.log s := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hlu (by linarith)))]
        calc Real.exp (-s) * (Real.log u / (1 + Real.log u - Real.log s))
            ≤ Real.exp (-s) * (Real.log u / 1) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hlu zero_lt_one hden)
                (Real.exp_pos _).le
          _ = Real.log u * Real.exp (-s) := by ring
      have hint_exp_sub : ∫ s in Ioc √u u, Real.log u * Real.exp (-s) =
          Real.log u * (Real.exp (-√u) - Real.exp (-u)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hsu,
          show (fun x : ℝ ↦ Real.exp (-x)) = fun x ↦ Real.exp (-1 * x) by ext; ring_nf,
          integral_exp_mul_left (-1) (by norm_num)]
        simp only [neg_one_mul]; ring
      have hmono := setIntegral_mono_on hint_g
        ((continuous_neg.rexp.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul
          (Real.log u)) measurableSet_Ioc fun s hs ↦ by
        have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
        have hs0 : 0 < s := (Real.sqrt_pos.mpr (by linarith)).trans hs.1
        have hls : Real.log s ≤ Real.log u := Real.log_le_log hs0 hs.2
        have hden : 1 ≤ 1 + Real.log u - Real.log s := by linarith
        calc g u s ≤ Real.exp (-s) * (Real.log u / 1) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hlu zero_lt_one hden)
                (Real.exp_pos _).le
          _ = Real.log u * Real.exp (-s) := by ring
      rw [hint_exp_sub] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-u)])
        (Real.log_nonneg (by linarith)))
  have hsum_val : (0 : ℝ) + (∫ s in Ioc (0 : ℝ) 1, Real.exp (-s)) +
      (∫ s in Ioi (1 : ℝ), Real.exp (-s)) + 0 = 1 := by
    have hI01 : ∫ s in Ioc (0 : ℝ) 1, Real.exp (-s) = 1 - Real.exp (-1) := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        show (fun x : ℝ ↦ Real.exp (-x)) = fun x ↦ Real.exp (-1 * x) by ext; ring_nf,
        integral_exp_mul_left (-1) (by norm_num)]
      simp only [mul_zero, Real.exp_zero, mul_one]; ring
    have hI1 : ∫ s in Ioi (1 : ℝ), Real.exp (-s) = Real.exp (-1) := by
      simpa only [neg_one_mul, div_neg, div_one, neg_neg] using
        integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
    rw [hI01, hI1]; ring
  have hlim_tot := ((h0_exp.add hpiece1).add hpiece2).add hpiece3
  rw [hsum_val] at hlim_tot
  refine hlim_tot.congr' ((eventually_ge_atTop (4 : ℝ)).mono fun u hu ↦ ?_)
  have hu0 : 0 < u := by linarith
  have h1s : 1 ≤ √u := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsu : √u ≤ u := by nlinarith [Real.sq_sqrt hu0.le]
  let h : ℝ → ℝ := fun t ↦ Real.exp (-u * t) / (1 - Real.log t)
  have hh_int : IntegrableOn h (Ioc 0 1) volume := by
    have h_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t)) (Ioc 0 1) volume :=
      (continuous_const.mul continuous_id).rexp.continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    refine h_exp.mono' (((measurable_id.const_mul (-u)).exp).div
      (measurable_const.sub Real.measurable_log)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le
        (zero_lt_one.trans_le (one_sub_log_ge_one ht)).le)]
    exact div_le_self (Real.exp_pos _).le (one_sub_log_ge_one ht)
  have hcov : u * ∫ t in Ioc (0 : ℝ) 1, h t =
      ∫ s in Ioc (0 : ℝ) u, Real.exp (-s) / (1 + Real.log u - Real.log s) := by
    have hcov0 := integral_comp_mul_left_Ioi' (g := (Ioc (0 : ℝ) 1).indicator h) 0 (inv_pos.mpr hu0)
    rw [mul_zero, smul_eq_mul] at hcov0
    have hL : ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator h t = ∫ t in Ioc (0 : ℝ) 1, h t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; ext t; by_cases hm : t ∈ Ioc (0 : ℝ) 1
      · simp [hm, hm.1]
      · by_cases hm0 : 0 < t <;> simp [hm, hm0]
    rw [← hL, ← hcov0, ← mul_assoc, mul_inv_cancel₀ hu0.ne', one_mul]
    have hinter : Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) u = Ioc (0 : ℝ) u := inter_eq_right.mpr fun _ h ↦ h.1
    rw [← hinter, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hmem : u⁻¹ * s ∈ Ioc (0 : ℝ) 1 ↔ s ∈ Ioc (0 : ℝ) u := by
      simp only [mem_Ioc, inv_mul_eq_div, div_pos_iff_of_pos_right hu0, div_le_one hu0]
    by_cases hm : s ∈ Ioc (0 : ℝ) u
    · rw [Set.indicator_of_mem (hmem.mpr hm), Set.indicator_of_mem hm]
      dsimp only [h]
      rw [show -u * (u⁻¹ * s) = -s by field_simp [hu0.ne'],
        Real.log_mul (inv_pos.mpr hu0).ne' hs.ne', Real.log_inv,
        show 1 - (-Real.log u + Real.log s) = 1 + Real.log u - Real.log s by ring]
    · rw [Set.indicator_of_notMem (mt hmem.mp hm), Set.indicator_of_notMem hm]
  have hmul_cov : Real.log u * (u * ∫ t in Ioc (0 : ℝ) 1, h t) =
      ∫ s in Ioc (0 : ℝ) u, g u s := by
    rw [hcov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; dsimp only [g]; ring
  have hg_int_0u : IntegrableOn (g u) (Ioc 0 u) volume := by
    have hcov_int : IntegrableOn (fun s ↦ Real.exp (-s) / (1 + Real.log u - Real.log s))
        (Ioc 0 u) volume := by
      have h_exp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioc 0 u) volume :=
        continuous_neg.rexp.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine h_exp.const_mul 1 |>.mono' (((continuous_neg.rexp.measurable).div
        (measurable_const.sub Real.measurable_log))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hls : Real.log s ≤ Real.log u := Real.log_le_log hs.1 hs.2
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)), one_mul]
      exact div_le_self (Real.exp_pos _).le (by linarith)
    exact IntegrableOn.congr_fun (hcov_int.const_mul (Real.log u))
      (fun s _ ↦ by dsimp only [g]; ring) measurableSet_Ioc
  have hsplit_0u : ∫ s in Ioc (0 : ℝ) u, g u s =
      (∫ s in Ioc (0 : ℝ) 1, g u s) + (∫ s in Ioc (1 : ℝ) √u, g u s) +
        (∫ s in Ioc √u u, g u s) := by
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le_one : (0 : ℝ) ≤ 1) (h1s.trans hsu),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int_0u.mono_set (Ioc_subset_Ioc_right (h1s.trans hsu)))
        (hg_int_0u.mono_set (Ioc_subset_Ioc_left zero_le_one)),
      ← Ioc_union_Ioc_eq_Ioc h1s hsu,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int_0u.mono_set (Ioc_subset_Ioc zero_le_one hsu))
        (hg_int_0u.mono_set (Ioc_subset_Ioc_left (zero_le_one.trans h1s))),
      add_assoc]
  dsimp only [Pi.div_apply]
  rw [rem2_laplace_formula hu0, one_div, div_inv_eq_mul, mul_comm _ (Real.log u), mul_add,
    hmul_cov, hsplit_0u]
  ring

private lemma lintegral_inv_Ioi_eq_top {M : ℝ} (hM : 0 < M) :
    ∫⁻ u in Ioi M, ENNReal.ofReal u⁻¹ = ⊤ := by
  by_contra hlt
  have hne : ∫⁻ u in Ioi M, ENNReal.ofReal u⁻¹ ≠ ⊤ := hlt
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioi M) volume := by
    refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun u (hu : M < u) ↦ ?_)) (lt_top_iff_ne_top.mpr hne)
    rw [Real.rpow_neg_one, Real.eNorm_eq_ofReal (inv_nonneg.mpr (hM.trans hu).le)]
  exact (not_lt_of_ge (le_refl (-1 : ℝ))) ((integrableOn_Ioi_rpow_iff hM).mp hint)

/-- **Section 2 Remark 2**: the distribution `rem2Measure` ($\mathbb{P}(X \le x) = 1 / (1 - \log x)$
on $(0, 1]$) generates an i.i.d. positive sequence with finite second moment and Kingman
attraction ($c_N \sim \rho / (\mu^2 N)$), even though $\psi(u) \sim 1 / \log u$ as $u \to \infty$
and therefore $\mathbb{E}[1 / S_N] = \int_0^\infty \psi(u)^N\,\mathrm{d}u = \infty$ for every
$N \ge 1$. -/
theorem remark2_counterexample_inv_partialSum :
    let μ := canonicalIIDMeasure rem2Measure
    let X := canonicalIIDSeq
    IsIIDPosSeq μ X ∧ Integrable (fun ω ↦ (X 0 ω) ^ 2) μ ∧
      InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ secondMomentX μ X / (meanX μ X ^ 2 * (N : ℝ)))) ∧
      (laplaceX μ X ~[atTop] (fun u : ℝ ↦ 1 / Real.log u)) ∧
      ∀ N : ℕ, 1 ≤ N →
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((laplaceX μ X u) ^ N) = ⊤) ∧
        (∫⁻ ω, ENNReal.ofReal ((partialSum X N ω)⁻¹) ∂μ = ⊤) ∧
        ¬ Integrable (fun ω ↦ (partialSum X N ω)⁻¹) μ := by
  intro μ X
  have hX : IsIIDPosSeq μ X := isIIDPosSeq_canonicalIID (ae_iff.mpr (by
    rw [show {x : ℝ | ¬ 0 < x} = Iic 0 by ext; simp]; exact rem2Measure_Iic_zero))
  have hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ := by
    rw [integrable_sq_lawX_iff hX, lawX_canonicalIID]
    refine Integrable.of_bound (continuous_pow 2).aestronglyMeasurable 1 ?_
    have hae : ∀ᵐ x ∂rem2Measure, x ∈ Ioc 0 1 := by
      rw [ae_iff]
      have hcompl : {x : ℝ | ¬ x ∈ Ioc 0 1} = Iic 0 ∪ Ioi 1 := by
        ext x; simp only [Set.mem_ofPred_eq, mem_Ioc, not_and, not_le, mem_union, mem_Iic]
        exact ⟨fun h ↦ (le_or_gt x 0).elim Or.inl (fun hx0 ↦ Or.inr (h hx0)),
          fun h hx0 ↦ h.elim (fun h0 ↦ absurd hx0 h0.not_gt) id⟩
      rw [hcompl, measure_union_null rem2Measure_Iic_zero rem2Measure_Ioi_one]
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    exact pow_le_one₀ hx.1.le hx.2
  have hpart1 := hX.theorem1_part_i_of_integrable_sq hsq
  have hlap := rem2_laplace_isEquivalent
  refine ⟨hX, hsq, hpart1.1, hpart1.2.1, hlap, fun N hN ↦ ?_⟩
  have hψ_ge : ∃ M : ℝ, 1 < M ∧ ∀ u : ℝ, M < u → u⁻¹ ≤ (laplaceX μ X u) ^ N := by
    have hrat := (isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦
        (one_div_pos.mpr (Real.log_pos hu)).ne')).mp hlap
    have hlog_o : Tendsto (fun u : ℝ ↦ 2 * Real.log u / u ^ (1 / (N : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_div_assoc] using
        (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (N : ℝ) by positivity)
          ).tendsto_div_nhds_zero.const_mul 2
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_gt_atTop (1 : ℝ)).and
      ((hrat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
        (hlog_o.eventually (Iio_mem_nhds one_pos))))
    refine ⟨max 2 M, by linarith [le_max_left 2 M], fun u hu ↦ ?_⟩
    obtain ⟨hu1, hu_lap, hu_log⟩ := hM u ((le_max_right 2 M).trans_lt hu).le
    have hlu_pos : 0 < Real.log u := Real.log_pos hu1
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have h1 : (2 * Real.log u)⁻¹ ≤ laplaceX μ X u := by
      have h := (lt_div_iff₀ (one_div_pos.mpr hlu_pos)).mp hu_lap
      rw [show (1 / 2 : ℝ) * (1 / Real.log u) = (2 * Real.log u)⁻¹ by ring] at h
      exact h.le
    have h2 : 2 * Real.log u ≤ u ^ (1 / (N : ℝ)) :=
      ((div_lt_one (Real.rpow_pos_of_pos hu0 _)).mp hu_log).le
    have h3 : (u ^ (1 / (N : ℝ)))⁻¹ ≤ laplaceX μ X u :=
      (inv_anti₀ (by positivity) h2).trans h1
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (Real.rpow_pos_of_pos hu0 _).le) h3 N
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_eq : ((u ^ (1 / (N : ℝ)))⁻¹) ^ N = u⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast (u ^ (1 / (N : ℝ))) N, ← Real.rpow_mul hu0.le,
        one_div_mul_cancel hN0, Real.rpow_one]
    rwa [hpow_eq] at hpow
  obtain ⟨M, hM1, hM_le⟩ := hψ_ge
  have hM0 : 0 < M := zero_lt_one.trans hM1
  have hint_lap_top : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((laplaceX μ X u) ^ N) = ⊤ := by
    have hmono1 : ∫⁻ u in Ioi M, ENNReal.ofReal u⁻¹ ≤
        ∫⁻ u in Ioi M, ENNReal.ofReal ((laplaceX μ X u) ^ N) :=
      setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun u hu ↦
        ENNReal.ofReal_le_ofReal (hM_le u hu))
    have hmono2 : ∫⁻ u in Ioi M, ENNReal.ofReal ((laplaceX μ X u) ^ N) ≤
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((laplaceX μ X u) ^ N) :=
      lintegral_mono_set (Ioi_subset_Ioi hM0.le)
    exact eq_top_iff.mpr ((lintegral_inv_Ioi_eq_top hM0).symm.le.trans (hmono1.trans hmono2))
  have htonelli : ∫⁻ ω, ENNReal.ofReal ((partialSum X N ω)⁻¹) ∂μ =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((laplaceX μ X u) ^ N) := by
    let F : ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (Real.exp (-q.1 * partialSum X N q.2))
    have hF_meas : Measurable F :=
      ((measurable_fst.neg.mul ((hX.measurable_partialSum N).comp measurable_snd)).exp
        ).ennreal_ofReal
    have hrow_ω : ∀ᵐ ω ∂μ, (∫⁻ u in Ioi (0 : ℝ), F (u, ω)) =
        ENNReal.ofReal ((partialSum X N ω)⁻¹) := by
      filter_upwards [hX.partialSum_pos_ae hN] with ω hS
      have hcongr : (fun u : ℝ ↦ Real.exp (-u * partialSum X N ω)) =
          fun u ↦ Real.exp ((-partialSum X N ω) * u) := funext fun u ↦ by ring_nf
      have hint_exp := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hS) 0
      rw [← hcongr] at hint_exp
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ ↦
          (Real.exp_pos _).le), hcongr,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hS) 0]
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
    have hcol_u : ∀ u ∈ Ioi (0 : ℝ), (∫⁻ ω, F (u, ω) ∂μ) = ENNReal.ofReal ((laplaceX μ X u) ^ N) :=
      fun u (hu : 0 < u) ↦ by
        have hint_S : Integrable (fun ω ↦ Real.exp (-u * partialSum X N ω)) μ := by
          refine Integrable.of_bound ((hX.measurable_partialSum N).const_mul (-u)
            ).exp.aestronglyMeasurable 1 ?_
          filter_upwards [hX.partialSum_nonneg_ae N] with ω hS
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hS)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_S (Eventually.of_forall fun _ ↦
            (Real.exp_pos _).le),
          hX.integral_exp_neg_mul_partialSum u N]
    have hswap := lintegral_prod_symm F hF_meas.aemeasurable (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := μ)
    rw [lintegral_prod F hF_meas.aemeasurable (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μ)]
      at hswap
    rw [← lintegral_congr_ae hrow_ω, ← hswap]
    exact setLIntegral_congr_fun measurableSet_Ioi hcol_u
  have hS_top : ∫⁻ ω, ENNReal.ofReal ((partialSum X N ω)⁻¹) ∂μ = ⊤ :=
    htonelli.trans hint_lap_top
  have hnot_int : ¬ Integrable (fun ω ↦ (partialSum X N ω)⁻¹) μ := by
    intro hint
    have hfin := hint.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    have heq : (fun ω ↦ ‖(partialSum X N ω)⁻¹‖ₑ) =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal ((partialSum X N ω)⁻¹) :=
      (hX.partialSum_pos_ae hN).mono fun ω hS ↦ Real.eNorm_eq_ofReal (inv_nonneg.mpr hS.le)
    rw [lintegral_congr_ae heq, hS_top] at hfin
    exact lt_irrefl ⊤ hfin
  exact ⟨hint_lap_top, hS_top, hnot_int⟩

/-- **Section 2 Remark 2 (localization away from $u > \delta$)**: for any i.i.d. positive sequence
(including models with $\mathbb{E}[1 / S_N] = \infty$), any $j \ge 1$, any $p_1, \dots, p_j > 0$,
and any $\delta > 0$, the asymptotic behaviour of $\mathbb{E}[W_1^{p_1} \cdots W_j^{p_j}]$ as
$N \to \infty$ depends only on $\psi(u)$ for $u \in (0, \delta)$. -/
theorem remark2_u_gt_delta_irrelevant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {δ : ℝ} (hδ : 0 < δ) :
    (∀ {j : ℕ}, 1 ≤ j → ∀ {p : Fin j → ℝ}, (∀ i, 0 < p i) →
      (fun N : ℕ ↦ if h : j ≤ N then
          ∫ ω, ∏ i : Fin j, (simplicialWeight X N (Fin.castLE h i) ω) ^ (p i) ∂μ
        else 0) ~[atTop]
        (fun N : ℕ ↦ (Real.Gamma (∑ i : Fin j, p i))⁻¹ *
          ∫ u in Ioo (0 : ℝ) δ, u ^ ((∑ i : Fin j, p i) - 1) * (laplaceX μ X u) ^ (N - j) *
            ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ)) ∧
    (∀ {p : ℝ}, 0 < p →
      (fun N : ℕ ↦ if h : 1 ≤ N then
          ∫ ω, (simplicialWeight X N ⟨0, h⟩ ω) ^ p ∂μ
        else 0) ~[atTop]
        (fun N : ℕ ↦ (Real.Gamma p)⁻¹ *
          ∫ u in Ioo (0 : ℝ) δ, u ^ (p - 1) * (laplaceX μ X u) ^ (N - 1) *
            ∫ ω, (X 0 ω) ^ p * Real.exp (-u * X 0 ω) ∂μ)) := by
  refine ⟨fun {j} hj {p} hp ↦ hX.isEquivalent_integral_prod_simplicialWeight_Ioo hj hp hδ,
    fun {p} hp ↦ ?_⟩
  have h1 := hX.isEquivalent_integral_prod_simplicialWeight_Ioo (j := 1) le_rfl
    (p := fun _ : Fin 1 ↦ p) (fun _ ↦ hp) hδ
  refine (h1.congr_left (Eventually.of_forall fun N ↦ ?_)).congr_right
    (Eventually.of_forall fun N ↦ ?_)
  · by_cases hN : 1 ≤ N
    · simp only [hN, ↓reduceDIte, Fin.prod_univ_one]; rfl
    · simp [hN]
  · simp only [Fin.sum_univ_one, Fin.prod_univ_one]

end Remark2

end Papers.arxiv_2106_10939
