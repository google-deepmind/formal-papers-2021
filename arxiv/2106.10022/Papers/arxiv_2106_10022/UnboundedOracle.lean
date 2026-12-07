module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10022.Algorithm
public import Papers.arxiv_2106_10022.SaddleProblem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2106_10022.BilinearGame
import Papers.arxiv_2106_10022.SequenceBounds
import TauCeti.Probability.Moments.SampleMean
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Oracles, Minibatch Variance Reduction, and Communication Comparisons

This module formalizes the unbounded light-tailed stochastic gradient oracle extension and the
baseline and communication-interval rate comparisons for `LocalAdaSEG` from Luofeng Liao, Li Shen,
Jia Duan, Mladen Kolar, and Dacheng Tao, *"Local AdaGrad-Type Algorithm for Stochastic
Convex-Concave Optimization"* (`arXiv:2106.10022v2`), under standard Lean axioms:

1. **Half-normal maxima concentration**: upper tail bound for the maximum of independent
   half-normal (`|(0, 1)-normal|`) random variables via pushforward of a product standard normal
   measure.
2. **Unbounded homogeneous gradient oracle**: definition of the high-probability threshold
   `unboundedGradThreshold`, the good concentration event `unboundedGoodEvent`, measurability,
   probability lower bound `1 - δ`, an explicit homogeneous additive oracle realization, and
   pathwise gradient norm bounds on the good event.
3. **Minibatch stochastic extragradient and baseline comparisons**: definition of `minibatchGrad`,
   unbiasedness, `σ² / B` variance reduction via `TauCeti.Probability.Moments.SampleMean`, and
   algebraic rate comparisons against minibatch and single-worker extragradient baselines.

## Main declarations

- `Papers.arxiv_2106_10022.measureReal_sup'_ge_sqrt_add_le_two_mul_exp_of_abs_gaussian`
- `Papers.arxiv_2106_10022.unboundedGradThreshold`,
  `Papers.arxiv_2106_10022.unboundedGoodEvent`,
  `Papers.arxiv_2106_10022.measurableSet_unboundedGoodEvent`,
  `Papers.arxiv_2106_10022.normalizedIterGradErr`,
  `Papers.arxiv_2106_10022.probReal_unboundedGoodEvent_ge`,
  `Papers.arxiv_2106_10022.homogAdditiveOracle_normalized_errors_iIndepFun`,
  `Papers.arxiv_2106_10022.norm_grads_le_of_mem_unboundedGoodEvent`.
- `Papers.arxiv_2106_10022.minibatchGrad`,
  `Papers.arxiv_2106_10022.minibatchGrad_unbiased`,
  `Papers.arxiv_2106_10022.integral_norm_sq_minibatchGrad_sub_le`,
  `Papers.arxiv_2106_10022.nonsmooth_det_rate_le_minibatch`,
  `Papers.arxiv_2106_10022.smooth_det_rate_le_minibatch`,
  `Papers.arxiv_2106_10022.minibatch_var_rate_le_single_worker`,
  `Papers.arxiv_2106_10022.minibatch_nonsmooth_rate_le_two_mul_single_worker`,
  `Papers.arxiv_2106_10022.slow_growth_comm_interval_match`.

## Source correspondence

Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):

- Remark `\label{rm:unbdgradient}` and Appendix `\label{app:unbdsg}`:
  half-normal maxima concentration, `unboundedGradThreshold`, `unboundedGoodEvent`,
  `probReal_unboundedGoodEvent_ge`, `homogAdditiveOracle_normalized_errors_iIndepFun`, and
  `norm_grads_le_of_mem_unboundedGoodEvent`.
- Remark `\label{rm:minibatch_EG}`, Baseline 2 (single-worker EG), and Remark on the choice of
  `K`: `minibatchGrad`, `minibatchGrad_unbiased`, `integral_norm_sq_minibatchGrad_sub_le`,
  `nonsmooth_det_rate_le_minibatch`, `smooth_det_rate_le_minibatch`,
  `minibatch_var_rate_le_single_worker`, `minibatch_nonsmooth_rate_le_two_mul_single_worker`, and
  `slow_growth_comm_interval_match`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2106_10022

/-! ### Half-normal maxima concentration -/

section HalfNormalMaxima

private lemma univ_subtype_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (Finset.univ : Finset ↥s).Nonempty :=
  let ⟨i₀, hi₀⟩ := hs
  ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩

private lemma sup'_univ_subtype_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → ℝ) :
    (Finset.univ : Finset ↥s).sup' (univ_subtype_nonempty hs) (fun i : ↥s ↦ g i.1) =
      s.sup' hs g :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' g i.2)
    (Finset.sup'_le _ _ fun i hi ↦
      Finset.le_sup' (fun j : ↥s ↦ g j.1) (Finset.mem_univ ⟨i, hi⟩))

/-- Upper tail concentration for the maximum of independent half-normal (`|(0, 1)-normal|`)
random variables over a nonempty finite index set `s`. -/
theorem measureReal_sup'_ge_sqrt_add_le_two_mul_exp_of_abs_gaussian
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : ι → Ω → ℝ}
    (hIndep : iIndepFun (fun i : ↥s ↦ Y i) μ)
    (hLaw : ∀ i ∈ s, HasLaw (Y i) ((gaussianReal 0 1).map abs) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | Real.sqrt (2 * Real.log (2 * s.card)) + t ≤ s.sup' hs (fun i ↦ Y i ω)} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  let ν : Measure (↥s → ℝ) := Measure.pi fun _ : ↥s ↦ gaussianReal 0 1
  let νAbs : Measure (↥s → ℝ) := Measure.pi fun _ : ↥s ↦ (gaussianReal 0 1).map abs
  let U : Finset ↥s := Finset.univ
  let hU : U.Nonempty := univ_subtype_nonempty hs
  have hPiY : HasLaw (fun ω (i : ↥s) ↦ Y i.1 ω) νAbs μ :=
    hIndep.hasLaw_pi fun i : ↥s ↦ hLaw i.1 i.2
  have hAbsMeas : Measurable (fun x : ↥s → ℝ ↦ fun i : ↥s ↦ |x i|) :=
    Measurable.of_eval fun i ↦ continuous_abs.measurable.comp (measurable_pi_apply i)
  have hPiAbs : HasLaw (fun (x : ↥s → ℝ) (i : ↥s) ↦ |x i|) νAbs ν :=
    ⟨hAbsMeas.aemeasurable, Measure.pi_map_pi fun _ ↦ continuous_abs.aemeasurable⟩
  have hcontSup : Continuous (fun y : ↥s → ℝ ↦ U.sup' hU fun i ↦ y i) :=
    Continuous.finset_sup'_apply hU fun i _ ↦ continuous_apply i
  let c : ℝ := Real.sqrt (2 * Real.log (2 * s.card)) + t
  have hcSet : MeasurableSet {y : ↥s → ℝ | c ≤ U.sup' hU fun i ↦ y i} :=
    (isClosed_le continuous_const hcontSup).measurableSet
  have heqY :
      {ω | Real.sqrt (2 * Real.log (2 * s.card)) + t ≤ s.sup' hs fun i ↦ Y i ω} =
        {ω | c ≤ U.sup' hU fun i ↦ (fun j : ↥s ↦ Y j.1 ω) i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, c, U, sup'_univ_subtype_eq hs (fun i ↦ Y i ω)]
  have heqAbs :
      {x : ↥s → ℝ | c ≤ U.sup' hU fun i ↦ (fun j : ↥s ↦ |x j|) i} =
        {x : ↥s → ℝ |
          Real.sqrt (2 * Real.log (2 * U.card)) + t ≤ U.sup' hU fun i ↦ |x i|} := by
    ext x
    simp only [Set.mem_ofPred_eq, c, U, Finset.card_univ, Fintype.card_coe]
  rw [heqY, hPiY.measureReal_eq hcSet, ← hPiAbs.measureReal_eq hcSet, heqAbs]
  have hIndepCoord : iIndepFun (fun i : ↥U ↦ fun x : ↥s → ℝ ↦ x i.1) ν :=
    (iIndepFun_pi (fun _ : ↥s ↦ measurable_id.aemeasurable)).precomp Subtype.val_injective
  have hLawCoord : ∀ i ∈ U, HasLaw (fun x : ↥s → ℝ ↦ x i) (gaussianReal 0 1) ν :=
    fun i _ ↦ (measurePreserving_eval (fun _ : ↥s ↦ gaussianReal 0 1) i).hasLaw
  exact measureReal_sup'_abs_ge_sqrt_add_le_two_mul_exp hU hIndepCoord hLawCoord ht

end HalfNormalMaxima

/-! ### Unbounded homogeneous stochastic gradient oracle -/

section UnboundedOracle

/-- High-probability threshold `G_inf * (√(2 * log (4 * M * T)) + √(2 * log (2 / δ)))` for
bounding iterate-level gradient errors of an unbounded homogeneous oracle. -/
noncomputable def unboundedGradThreshold (G_inf : ℝ) (M T : ℕ) (δ : ℝ) : ℝ :=
  G_inf * (Real.sqrt (2 * Real.log (4 * (M * T : ℝ))) + Real.sqrt (2 * Real.log (2 / δ)))

/-- Unapplied definitional unfolding of `unboundedGradThreshold`. -/
theorem unboundedGradThreshold_def :
    unboundedGradThreshold =
      fun (G_inf : ℝ) (M T : ℕ) (δ : ℝ) ↦
        G_inf *
          (Real.sqrt (2 * Real.log (4 * (M * T : ℝ))) + Real.sqrt (2 * Real.log (2 / δ))) := by
  rfl

/-- At `G_inf = 0`, `unboundedGradThreshold` vanishes. -/
@[simp]
theorem unboundedGradThreshold_zero_left (M T : ℕ) (δ : ℝ) :
    unboundedGradThreshold 0 M T δ = 0 := by
  rw [unboundedGradThreshold_def]
  simp

/-- Nonnegativity of `unboundedGradThreshold` whenever `0 ≤ G_inf`. -/
theorem unboundedGradThreshold_nonneg {G_inf : ℝ} (hG_inf : 0 ≤ G_inf) (M T : ℕ) (δ : ℝ) :
    0 ≤ unboundedGradThreshold G_inf M T δ := by
  rw [unboundedGradThreshold_def]
  positivity

/-- Strict positivity of `unboundedGradThreshold` when `0 < G_inf`, `0 < M`, `0 < T`, and
`0 < δ < 1`. -/
theorem unboundedGradThreshold_pos {G_inf : ℝ} {M T : ℕ} {δ : ℝ}
    (hG_inf : 0 < G_inf) (hM : 0 < M) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < unboundedGradThreshold G_inf M T δ := by
  rw [unboundedGradThreshold_def]
  have h1MT : (1 : ℝ) ≤ (M : ℝ) * (T : ℝ) := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    exact one_le_mul_of_one_le_of_one_le hM1 hT1
  have h4MT : 1 < 4 * (M * T : ℝ) := by
    linarith
  have h2δ : 1 < 2 / δ := by
    rw [one_lt_div hδ0]
    linarith
  have hlog1 : 0 < Real.log (4 * (M * T : ℝ)) := Real.log_pos h4MT
  have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos h2δ
  positivity

section EventAndConcentration

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  (P : ConvexConcaveProblem X Y) {Ξ : Type*} [MeasurableSpace Ξ]
  (O : StochasticGradientOracle P Ξ) (G₀ α : ℝ) (K R : ℕ)

/-- High-probability event on which all `2 * M * T` stochastic gradient estimation errors along
the `LocalAdaSEG` trajectory up to horizon `T` are bounded by `unboundedGradThreshold`. -/
def unboundedGoodEvent (G_inf : ℝ) (T : ℕ) {M : ℕ} (δ : ℝ) {Ω : Type*}
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) : Set Ω :=
  {ω : Ω | ∀ t < T, ∀ m : Fin M,
    ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
      P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
        unboundedGradThreshold G_inf M T δ ∧
    ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
      P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
        unboundedGradThreshold G_inf M T δ}

/-- Definitional unfolding of `unboundedGoodEvent`. -/
theorem unboundedGoodEvent_def (G_inf : ℝ) (T : ℕ) {M : ℕ} (δ : ℝ) {Ω : Type*}
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) :
    unboundedGoodEvent P O G₀ α K R G_inf T δ ξ =
      {ω : Ω | ∀ t < T, ∀ m : Fin M,
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
          P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
            unboundedGradThreshold G_inf M T δ ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
          P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
            unboundedGradThreshold G_inf M T δ} := by
  rfl

/-- Membership characterization for `unboundedGoodEvent`. -/
@[simp, grind =]
theorem mem_unboundedGoodEvent_iff (G_inf : ℝ) (T : ℕ) {M : ℕ} (δ : ℝ) {Ω : Type*}
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) (ω : Ω) :
    ω ∈ unboundedGoodEvent P O G₀ α K R G_inf T δ ξ ↔
      ∀ t < T, ∀ m : Fin M,
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
          P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
            unboundedGradThreshold G_inf M T δ ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
          P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
            unboundedGradThreshold G_inf M T δ := by
  rfl

private theorem serverAvg_mem_domZ_uncond {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) :
    serverAvg P O G₀ α K R ξ t ∈ P.domZ := by
  rw [serverAvg_def]
  set η : Fin M → ℝ := fun m ↦ stepSize P O G₀ α K R ξ t m
  set S : ℝ := ∑ m' : Fin M, (η m')⁻¹
  by_cases hS : S = 0
  · have hw0 : ∀ m : Fin M, serverWeight P O G₀ α K R ξ t m = 0 := fun m ↦ by
      rw [serverWeight_def]
      change (η m)⁻¹ / S = 0
      rw [hS, div_zero]
    simp only [hw0, zero_smul, Finset.sum_const_zero]
    exact P.zero_mem_domZ
  · have hstep_sign : ∀ m : Fin M, (0 ≤ α → 0 ≤ η m) ∧ (α < 0 → η m ≤ 0) := fun m ↦ by
      have hdr : 0 ≤ P.domRadius := P.domRadius_pos.le
      have hsq : 0 ≤ Real.sqrt (G₀ ^ 2 + accumSq P O G₀ α K R ξ t m) := Real.sqrt_nonneg _
      rw [show η m = P.domRadius * α / Real.sqrt (G₀ ^ 2 + accumSq P O G₀ α K R ξ t m) from
        stepSize_def P O G₀ α K R ξ t m]
      refine ⟨fun hα ↦ div_nonneg (mul_nonneg hdr hα) hsq, fun hα ↦ ?_⟩
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hdr hα.le) hsq
    have hw_nonneg : ∀ m : Fin M, 0 ≤ serverWeight P O G₀ α K R ξ t m := fun m ↦ by
      rw [serverWeight_def]
      change 0 ≤ (η m)⁻¹ / S
      rcases le_or_gt 0 α with hα | hα
      · have hm : 0 ≤ (η m)⁻¹ := inv_nonneg.mpr ((hstep_sign m).1 hα)
        have hSpos : 0 ≤ S := Finset.sum_nonneg fun m' _ ↦ inv_nonneg.mpr ((hstep_sign m').1 hα)
        exact div_nonneg hm hSpos
      · have hm : (η m)⁻¹ ≤ 0 := inv_nonpos.mpr ((hstep_sign m).2 hα)
        have hSneg : S ≤ 0 := Finset.sum_nonpos fun m' _ ↦ inv_nonpos.mpr ((hstep_sign m').2 hα)
        exact div_nonneg_of_nonpos hm hSneg
    have hsum_w : ∑ m : Fin M, serverWeight P O G₀ α K R ξ t m = 1 := by
      simp_rw [serverWeight_def, ← Finset.sum_div]
      exact div_self hS
    exact P.domZ_convex.sum_mem (fun m _ ↦ hw_nonneg m) hsum_w
      (fun m _ ↦ prevEndIter_mem_domZ P O G₀ α K R ξ t m)

private theorem syncAnchor_mem_domZ_uncond {M : ℕ} (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ)
    (m : Fin M) : syncAnchor P O G₀ α K R ξ t m ∈ P.domZ := by
  rw [syncAnchor_def]
  split_ifs
  exacts [serverAvg_mem_domZ_uncond P O G₀ α K R ξ t, prevEndIter_mem_domZ P O G₀ α K R ξ t m]

/-- Measurability of `unboundedGoodEvent` whenever the oracle sample variables `ξ q` are
measurable. -/
theorem measurableSet_unboundedGoodEvent [BorelSpace X] [BorelSpace Y]
    (G_inf : ℝ) (T : ℕ) {M : ℕ} (δ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hξ : ∀ q, Measurable (ξ q)) :
    MeasurableSet (unboundedGoodEvent P O G₀ α K R G_inf T δ ξ) := by
  have heq : unboundedGoodEvent P O G₀ α K R G_inf T δ ξ =
      ⋂ t ∈ Finset.range T, ⋂ m : Fin M,
        ({ω : Ω |
          ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
            P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
              unboundedGradThreshold G_inf M T δ} ∩
         {ω : Ω |
          ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
            P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
              unboundedGradThreshold G_inf M T δ}) := by
    ext ω
    simp [Finset.mem_range]
  rw [heq]
  refine Finset.measurableSet_biInter (Finset.range T) fun t _ ↦
    MeasurableSet.iInter fun m ↦ ?_
  have hmid : Measurable (fun ω ↦
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
        P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖) := by
    simp_rw [← O.meanGrad_eq_gradOp (syncAnchor_mem_domZ_uncond P O G₀ α K R _ t m)]
    exact ((measurable_midGrad P O G₀ α K R hξ t m).sub
      (O.measurable_meanGrad.comp (measurable_syncAnchor P O G₀ α K R hξ t m))).norm
  have hext : Measurable (fun ω ↦
      ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
        P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)‖) := by
    simp_rw [← O.meanGrad_eq_gradOp (midIter_mem_domZ P O G₀ α K R _ t m)]
    exact ((measurable_extGrad P O G₀ α K R hξ t m).sub
      (O.measurable_meanGrad.comp (measurable_midIter P O G₀ α K R hξ t m))).norm
  exact (measurableSet_le hmid measurable_const).inter (measurableSet_le hext measurable_const)

/-- Normalized stochastic gradient estimation error magnitude at index `((t, m), b)`, equal to
the midpoint-stage error when `b = false` and the extragradient-stage error when `b = true`,
normalized by `G_inf`. -/
noncomputable def normalizedIterGradErr (G_inf : ℝ) {M : ℕ} {Ω : Type*}
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) (q : (ℕ × Fin M) × Bool) (ω : Ω) : ℝ :=
  if q.2 then
    ‖extGrad P O G₀ α K R (fun p ↦ ξ p ω) q.1.1 q.1.2 -
      P.gradOp (midIter P O G₀ α K R (fun p ↦ ξ p ω) q.1.1 q.1.2)‖ / G_inf
  else
    ‖midGrad P O G₀ α K R (fun p ↦ ξ p ω) q.1.1 q.1.2 -
      P.gradOp (syncAnchor P O G₀ α K R (fun p ↦ ξ p ω) q.1.1 q.1.2)‖ / G_inf

/-- Unapplied definitional unfolding of `normalizedIterGradErr`. -/
theorem normalizedIterGradErr_def (G_inf : ℝ) {M : ℕ} {Ω : Type*}
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) :
    normalizedIterGradErr P O G₀ α K R G_inf ξ = fun q ω ↦
      if q.2 then
        ‖extGrad P O G₀ α K R (fun p ↦ ξ p ω) q.1.1 q.1.2 -
          P.gradOp (midIter P O G₀ α K R (fun p ↦ ξ p ω) q.1.1 q.1.2)‖ / G_inf
      else
        ‖midGrad P O G₀ α K R (fun p ↦ ξ p ω) q.1.1 q.1.2 -
          P.gradOp (syncAnchor P O G₀ α K R (fun p ↦ ξ p ω) q.1.1 q.1.2)‖ / G_inf := by
  rfl

/-- Evaluation of `normalizedIterGradErr` at the first-stage (`false`) query `((t, m), false)`. -/
@[simp]
theorem normalizedIterGradErr_false (G_inf : ℝ) {M : ℕ} {Ω : Type*}
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) (t : ℕ) (m : Fin M) (ω : Ω) :
    normalizedIterGradErr P O G₀ α K R G_inf ξ ((t, m), false) ω =
      ‖midGrad P O G₀ α K R (fun p ↦ ξ p ω) t m -
        P.gradOp (syncAnchor P O G₀ α K R (fun p ↦ ξ p ω) t m)‖ / G_inf := by
  rfl

/-- Evaluation of `normalizedIterGradErr` at the extragradient-stage (`true`) query
`((t, m), true)`. -/
@[simp]
theorem normalizedIterGradErr_true (G_inf : ℝ) {M : ℕ} {Ω : Type*}
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) (t : ℕ) (m : Fin M) (ω : Ω) :
    normalizedIterGradErr P O G₀ α K R G_inf ξ ((t, m), true) ω =
      ‖extGrad P O G₀ α K R (fun p ↦ ξ p ω) t m -
        P.gradOp (midIter P O G₀ α K R (fun p ↦ ξ p ω) t m)‖ / G_inf := by
  rfl

/-- Under independent half-normal (`|(0, 1)-normal|`) normalized iterate-error magnitudes over
`(Finset.range T ×ˢ univ) ×ˢ univ`, the good event `unboundedGoodEvent` holds with probability at
least `1 - δ`. -/
theorem probReal_unboundedGoodEvent_ge
    {G_inf : ℝ} {T M : ℕ} {δ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hG_inf : 0 < G_inf) (hM : 0 < M) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun
      (fun q : ↥((Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool)) ↦
        normalizedIterGradErr P O G₀ α K R G_inf ξ q.1) μ)
    (hLaw : ∀ q ∈ (Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool),
      HasLaw (normalizedIterGradErr P O G₀ α K R G_inf ξ q)
        ((gaussianReal 0 1).map abs) μ) :
    1 - δ ≤ μ.real (unboundedGoodEvent P O G₀ α K R G_inf T δ ξ) := by
  let idx : Finset ((ℕ × Fin M) × Bool) :=
    (Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ (Finset.univ : Finset Bool)
  have hidx : idx.Nonempty := by
    have ht0 : 0 ∈ Finset.range T := Finset.mem_range.mpr hT
    have hm0 : (⟨0, hM⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
    have hb0 : false ∈ (Finset.univ : Finset Bool) := Finset.mem_univ _
    exact ⟨((0, ⟨0, hM⟩), false), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ht0, hm0⟩, hb0⟩⟩
  have hcard : idx.card = 2 * (M * T) := by
    simp only [idx, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have h2card : (2 * (idx.card : ℝ)) = 4 * (M * T : ℝ) := by
    rw [hcard]
    push_cast
    ring
  let t0 : ℝ := Real.sqrt (2 * Real.log (2 / δ))
  have h2δ_gt1 : 1 < 2 / δ := (one_lt_div hδ0).mpr (by linarith)
  have ht0_nonneg : 0 ≤ t0 := Real.sqrt_nonneg _
  have ht0_sq : t0 ^ 2 = 2 * Real.log (2 / δ) :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_pos h2δ_gt1).le)
  have hexp : 2 * Real.exp (-t0 ^ 2 / 2) = δ := by
    rw [ht0_sq]
    have harg : -(2 * Real.log (2 / δ)) / 2 = Real.log (δ / 2) := by
      rw [Real.log_div hδ0.ne' (by norm_num), Real.log_div (by norm_num) hδ0.ne']
      ring
    rw [harg, Real.exp_log (by positivity)]
    ring
  have hconc :=
    measureReal_sup'_ge_sqrt_add_le_two_mul_exp_of_abs_gaussian hidx hIndep hLaw ht0_nonneg
  rw [h2card, hexp] at hconc
  let thrNorm : ℝ := Real.sqrt (2 * Real.log (4 * (M * T : ℝ))) + t0
  have hthr_eq : unboundedGradThreshold G_inf M T δ = G_inf * thrNorm := by
    rw [unboundedGradThreshold_def]
  have hcompl_eq :
      (unboundedGoodEvent P O G₀ α K R G_inf T δ ξ)ᶜ =
        ⋃ q ∈ idx, (normalizedIterGradErr P O G₀ α K R G_inf ξ q) ⁻¹' Set.Ioi thrNorm := by
    ext ω
    simp only [Set.mem_compl_iff, mem_unboundedGoodEvent_iff, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_Ioi, not_forall, not_and_or, not_le, hthr_eq]
    constructor
    · rintro ⟨t, ht, m, hcase⟩
      rcases hcase with hmid | hext
      · refine ⟨((t, m), false), ?_, ?_⟩
        · simp [idx, ht]
        · rw [normalizedIterGradErr_false]
          exact (lt_div_iff₀' hG_inf).mpr hmid
      · refine ⟨((t, m), true), ?_, ?_⟩
        · simp [idx, ht]
        · rw [normalizedIterGradErr_true]
          exact (lt_div_iff₀' hG_inf).mpr hext
    · rintro ⟨⟨⟨t, m⟩, b⟩, hq, hlt⟩
      have ht : t < T := by
        simp only [idx, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hq
        exact hq
      refine ⟨t, ht, m, ?_⟩
      cases b with
      | false =>
        left
        rw [normalizedIterGradErr_false] at hlt
        exact (lt_div_iff₀' hG_inf).mp hlt
      | true =>
        right
        rw [normalizedIterGradErr_true] at hlt
        exact (lt_div_iff₀' hG_inf).mp hlt
  have hnull_compl : NullMeasurableSet (unboundedGoodEvent P O G₀ α K R G_inf T δ ξ)ᶜ μ := by
    rw [hcompl_eq]
    exact NullMeasurableSet.biUnion idx.countable_toSet fun q hq ↦
      (hLaw q hq).aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hnull : NullMeasurableSet (unboundedGoodEvent P O G₀ α K R G_inf T δ ξ) μ := by
    simpa only [compl_compl] using hnull_compl.compl
  have hsub :
      (unboundedGoodEvent P O G₀ α K R G_inf T δ ξ)ᶜ ⊆
        {ω | thrNorm ≤ idx.sup' hidx fun q ↦ normalizedIterGradErr P O G₀ α K R G_inf ξ q ω} := by
    intro ω hω
    rw [hcompl_eq, Set.mem_iUnion] at hω
    rcases hω with ⟨q, hq⟩
    rw [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioi] at hq
    exact (hq.2.trans_le
      (Finset.le_sup' (fun i ↦ normalizedIterGradErr P O G₀ α K R G_inf ξ i ω) hq.1)).le
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hcompl_le : μ.real (unboundedGoodEvent P O G₀ α K R G_inf T δ ξ)ᶜ ≤ δ :=
    (measureReal_mono hsub).trans hconc
  rw [probReal_compl_eq_one_sub₀ hnull] at hcompl_le
  linarith

/-- For an additive homogeneous oracle `O.eval z y = P.gradOp z + G_inf • noise y` driven by
independent identically distributed samples `ξ q ~ O.law` with `‖noise y‖ ~ |(0, 1)-normal|`, the
`2 * M * T` normalized iterate-error magnitudes on `(Finset.range T ×ˢ univ) ×ˢ univ` are
mutually independent and each has law `(gaussianReal 0 1).map abs`. -/
theorem homogAdditiveOracle_normalized_errors_iIndepFun
    [BorelSpace X] [BorelSpace Y]
    {G_inf : ℝ} (hG_inf : 0 < G_inf) {T M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    {noise : Ξ → WithLp 2 (X × Y)} (hNoiseMeas : Measurable noise)
    (hEval : ∀ z y, O.eval z y = P.gradOp z + G_inf • noise y)
    (hIndep : iIndepFun ξ μ)
    (hLaw_ξ : ∀ q, HasLaw (ξ q) O.law μ)
    (hLaw_noise : HasLaw (fun y ↦ ‖noise y‖) ((gaussianReal 0 1).map abs) O.law) :
    iIndepFun
      (fun q : ↥((Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool)) ↦
        normalizedIterGradErr P O G₀ α K R G_inf ξ q.1) μ ∧
    ∀ q ∈ (Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool),
      HasLaw (normalizedIterGradErr P O G₀ α K R G_inf ξ q)
        ((gaussianReal 0 1).map abs) μ := by
  have herr_eq : ∀ (q : (ℕ × Fin M) × Bool),
      normalizedIterGradErr P O G₀ α K R G_inf ξ q =
        fun ω ↦ ‖noise (ξ (q.1.1, q.1.2, q.2) ω)‖ := by
    intro ⟨⟨t, m⟩, b⟩
    ext ω
    cases b with
    | false =>
      rw [normalizedIterGradErr_false, midGrad_def, hEval, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hG_inf, mul_div_cancel_left₀ _ hG_inf.ne']
    | true =>
      rw [normalizedIterGradErr_true, extGrad_def, hEval, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hG_inf, mul_div_cancel_left₀ _ hG_inf.ne']
  have hinj :
      Function.Injective (fun q : ↥((Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
          (Finset.univ : Finset Bool)) ↦ (q.1.1.1, q.1.1.2, q.1.2)) := by
    intro ⟨⟨⟨t₁, m₁⟩, b₁⟩, h₁⟩ ⟨⟨⟨t₂, m₂⟩, b₂⟩, h₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  have hIndepRaw := (hIndep.precomp hinj).comp (fun _ y ↦ ‖noise y‖)
    (fun _ ↦ continuous_norm.measurable.comp hNoiseMeas)
  have hfun :
      (fun q : ↥((Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
          (Finset.univ : Finset Bool)) ↦
          normalizedIterGradErr P O G₀ α K R G_inf ξ q.1) =
        fun q ↦ (fun y ↦ ‖noise y‖) ∘ ξ (q.1.1.1, q.1.1.2, q.1.2) :=
    funext fun q ↦ herr_eq q.1
  refine ⟨?_, fun q _ ↦ ?_⟩
  · rw [hfun]
    exact hIndepRaw
  · rw [herr_eq q]
    exact hLaw_noise.fun_comp (hLaw_ξ (q.1.1, q.1.2, q.2))

/-- Pathwise stochastic gradient norm bounds on the good event `unboundedGoodEvent`: when
`‖P.gradOp z‖ ≤ G_inf` on `P.domZ`, every first-stage and extragradient-stage stochastic gradient
up to step `T` has norm at most `G_inf + unboundedGradThreshold G_inf M T δ`. -/
theorem norm_grads_le_of_mem_unboundedGoodEvent
    (hG₀ : 0 < G₀) (hα : 0 < α) {G_inf : ℝ}
    (hGrad : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_inf)
    {T M : ℕ} {δ : ℝ} {Ω : Type*} {ξ : ℕ × Fin M × Bool → Ω → Ξ} {ω : Ω}
    (hω : ω ∈ unboundedGoodEvent P O G₀ α K R G_inf T δ ξ) {t : ℕ} (ht : t < T) (m : Fin M) :
    ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤
        G_inf + unboundedGradThreshold G_inf M T δ ∧
      ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤
        G_inf + unboundedGradThreshold G_inf M T δ := by
  rw [mem_unboundedGoodEvent_iff] at hω
  obtain ⟨hmidErr, hextErr⟩ := hω t ht m
  have hsync := hGrad _ (syncAnchor_mem_domZ P O hG₀ hα K R (fun q ↦ ξ q ω) t m)
  have hmid := hGrad _ (midIter_mem_domZ P O G₀ α K R (fun q ↦ ξ q ω) t m)
  refine ⟨?_, ?_⟩
  · calc ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖
        = ‖(midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
            P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)) +
            P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
            P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ +
          ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ := norm_add_le _ _
      _ ≤ G_inf + unboundedGradThreshold G_inf M T δ := by linarith
  · calc ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖
        = ‖(extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
            P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)) +
            P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m -
            P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ +
          ‖P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ := norm_add_le _ _
      _ ≤ G_inf + unboundedGradThreshold G_inf M T δ := by linarith

/-- Combined high-probability bound for pathwise stochastic gradient norms of an unbounded
homogeneous oracle along the `LocalAdaSEG` trajectory. -/
theorem probReal_norm_grads_le_of_unbounded
    {G_inf : ℝ} {T M : ℕ} {δ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hG₀ : 0 < G₀) (hα : 0 < α) (hG_inf : 0 < G_inf)
    (hM : 0 < M) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hGrad : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_inf)
    (hIndep : iIndepFun
      (fun q : ↥((Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool)) ↦
        normalizedIterGradErr P O G₀ α K R G_inf ξ q.1) μ)
    (hLaw : ∀ q ∈ (Finset.range T ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool),
      HasLaw (normalizedIterGradErr P O G₀ α K R G_inf ξ q)
        ((gaussianReal 0 1).map abs) μ) :
    1 - δ ≤ μ.real {ω : Ω | ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤
          G_inf + unboundedGradThreshold G_inf M T δ ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤
          G_inf + unboundedGradThreshold G_inf M T δ} := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  refine (probReal_unboundedGoodEvent_ge P O G₀ α K R hG_inf hM hT hδ0 hδ1 hIndep hLaw).trans ?_
  exact measureReal_mono fun ω hω t ht m ↦
    norm_grads_le_of_mem_unboundedGoodEvent P O G₀ α K R hG₀ hα hGrad hω ht m

end EventAndConcentration

end UnboundedOracle

/-! ### Minibatch stochastic extragradient variance reduction -/

section MinibatchOracle

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Empirical minibatch stochastic saddle-gradient estimator of batch size `B`:
`(B : ℝ)⁻¹ • ∑ i : Fin B, O.eval z (ξb i)`. -/
noncomputable def minibatchGrad (O : StochasticGradientOracle P Ξ) (B : ℕ)
    (z : WithLp 2 (X × Y)) (ξb : Fin B → Ξ) : WithLp 2 (X × Y) :=
  ((B : ℝ)⁻¹) • ∑ i : Fin B, O.eval z (ξb i)

/-- Unapplied definitional unfolding of `minibatchGrad`. -/
theorem minibatchGrad_def (O : StochasticGradientOracle P Ξ) (B : ℕ) :
    minibatchGrad O B = fun z ξb ↦ ((B : ℝ)⁻¹) • ∑ i : Fin B, O.eval z (ξb i) := by
  rfl

/-- Pointwise evaluation of `minibatchGrad`. -/
@[simp, grind =]
theorem minibatchGrad_apply (O : StochasticGradientOracle P Ξ) (B : ℕ)
    (z : WithLp 2 (X × Y)) (ξb : Fin B → Ξ) :
    minibatchGrad O B z ξb = ((B : ℝ)⁻¹) • ∑ i : Fin B, O.eval z (ξb i) := by
  rfl

/-- Unbiasedness of the minibatch stochastic gradient estimator `minibatchGrad` on `P.domZ` for
any positive batch size `0 < B` and identically distributed samples `ξb i ~ O.law`. -/
theorem minibatchGrad_unbiased
    (O : StochasticGradientOracle P Ξ) {B : ℕ} (hB : 0 < B)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξb : Fin B → Ω → Ξ}
    (hLaw : ∀ i : Fin B, HasLaw (ξb i) O.law μ) :
    ∫ ω, minibatchGrad O B z (fun i ↦ ξb i ω) ∂μ = P.gradOp z := by
  have hInt : ∀ i : Fin B, Integrable (fun ω ↦ O.eval z (ξb i ω)) μ :=
    fun i ↦ (hLaw i).integrable_comp (O.eval_integrable z hz)
  have hMean : ∀ i : Fin B, ∫ ω, O.eval z (ξb i ω) ∂μ = P.gradOp z := fun i ↦ by
    rw [show (fun ω ↦ O.eval z (ξb i ω)) = O.eval z ∘ ξb i from rfl]
    rw [(hLaw i).integral_comp (O.eval_integrable z hz).aestronglyMeasurable]
    exact O.eval_unbiased z hz
  simp_rw [minibatchGrad_apply]
  rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hInt i]
  simp_rw [hMean]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hB.ne'), one_smul]

/-- Variance reduction for the minibatch stochastic gradient estimator: if `O` has bounded
variance `σ²` on `P.domZ` and `ξb` are mutually independent with law `O.law`, then the mean
squared error of `minibatchGrad O B` is at most `σ² / B`. -/
theorem integral_norm_sq_minibatchGrad_sub_le
    [BorelSpace X] [BorelSpace Y]
    (O : StochasticGradientOracle P Ξ) {B : ℕ} (hB : 0 < B)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ)
    {σ : ℝ} (hVar : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξb : Fin B → Ω → Ξ}
    (hIndep : iIndepFun ξb μ) (hLaw : ∀ i : Fin B, HasLaw (ξb i) O.law μ) :
    ∫ ω, ‖minibatchGrad O B z (fun i ↦ ξb i ω) - P.gradOp z‖ ^ 2 ∂μ ≤ σ ^ 2 / B := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have hEvalMeas : Measurable (O.eval z) :=
    O.eval_measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hIntVar, hLeVar⟩ := ((O.hasBoundedVariance_iff σ).mp hVar).2 z hz
  have hDiffMemLp : MemLp (fun y ↦ P.gradOp z - O.eval z y) 2 O.law :=
    (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_const.sub hEvalMeas.aestronglyMeasurable)).mpr hIntVar
  have hEvalMemLp : MemLp (O.eval z) 2 O.law := by
    have heq : O.eval z = fun y ↦ P.gradOp z - (P.gradOp z - O.eval z y) := funext fun y ↦ by
      abel
    rw [heq]
    exact (memLp_const (P.gradOp z)).sub hDiffMemLp
  have hSampleMemLp : ∀ i : Fin B, MemLp (fun ω ↦ O.eval z (ξb i ω)) 2 μ :=
    fun i ↦ (hLaw i).memLp_comp hEvalMemLp
  have hSampleMean : ∀ i : Fin B, ∫ ω, O.eval z (ξb i ω) ∂μ = P.gradOp z := fun i ↦ by
    rw [show (fun ω ↦ O.eval z (ξb i ω)) = O.eval z ∘ ξb i from rfl]
    rw [(hLaw i).integral_comp hEvalMeas.aestronglyMeasurable]
    exact O.eval_unbiased z hz
  have hSampleIndep :
      Pairwise fun i j ↦ (fun ω ↦ O.eval z (ξb i ω)) ⟂ᵢ[μ] (fun ω ↦ O.eval z (ξb j ω)) :=
    fun _ _ hij ↦ (hIndep.indepFun hij).comp hEvalMeas hEvalMeas
  have hSampleVar : ∀ i : Fin B, ∫ ω, ‖O.eval z (ξb i ω) - P.gradOp z‖ ^ 2 ∂μ ≤ σ ^ 2 := by
    intro i
    have hcomp :
        (fun ω ↦ ‖O.eval z (ξb i ω) - P.gradOp z‖ ^ 2) =
          (fun y ↦ ‖P.gradOp z - O.eval z y‖ ^ 2) ∘ ξb i := funext fun ω ↦ by
      simp only [Function.comp_apply, norm_sub_rev]
    rw [hcomp, (hLaw i).integral_comp hIntVar.aestronglyMeasurable]
    exact hLeVar
  have hBound := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le
    hSampleMemLp hSampleMean hSampleIndep hSampleVar
  have hMeanEq : ∀ ω,
      minibatchGrad O B z (fun i ↦ ξb i ω) = TauCeti.finiteMean ℝ (fun i ↦ O.eval z (ξb i ω)) :=
    fun ω ↦ by
      rw [minibatchGrad_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  simpa only [hMeanEq, Fintype.card_fin] using hBound

end MinibatchOracle

/-! ### Rate comparisons with minibatch and single-worker extragradient -/

section RateComparisons

/-- In the nonsmooth setting with `1 ≤ K` local iterations per round and `0 < R` rounds, the
`LocalAdaSEG` deterministic rate term `G_inf * D / √(K * R)` is at most the minibatch EG
deterministic rate term `G_inf * D / √R`. -/
theorem nonsmooth_det_rate_le_minibatch {G_inf D : ℝ} {K R : ℕ}
    (hG_inf : 0 ≤ G_inf) (hD : 0 ≤ D) (hK : 1 ≤ K) (hR : 0 < R) :
    G_inf * D / Real.sqrt (K * R : ℕ) ≤ G_inf * D / Real.sqrt R := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hR_le : (R : ℝ) ≤ (K * R : ℕ) := by
    exact_mod_cast (by simpa only [one_mul] using Nat.mul_le_mul_right R hK)
  exact div_le_div_of_nonneg_left (mul_nonneg hG_inf hD)
    (Real.sqrt_pos.mpr hR_pos) (Real.sqrt_le_sqrt hR_le)

/-- In the smooth setting, whenever the local interval satisfies `√M ≤ K`, the `LocalAdaSEG`
deterministic rate term `L * D² * √M / (K * R)` is at most the minibatch EG rate term
`L * D² / R`. -/
theorem smooth_det_rate_le_minibatch {L D : ℝ} {M K R : ℕ}
    (hL : 0 ≤ L) (hK : 0 < K) (hR : 0 < R) (hMK : Real.sqrt M ≤ (K : ℝ)) :
    L * D ^ 2 * Real.sqrt M / ((K * R : ℕ) : ℝ) ≤ L * D ^ 2 / R := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hnum_nonneg : 0 ≤ L * D ^ 2 := by positivity
  have hKR : ((K * R : ℕ) : ℝ) = (K : ℝ) * (R : ℝ) := by push_cast; ring
  rw [hKR, div_le_div_iff₀ (mul_pos hK_pos hR_pos) hR_pos]
  calc L * D ^ 2 * Real.sqrt M * R
      ≤ L * D ^ 2 * (K : ℝ) * R := by
        gcongr
    _ = L * D ^ 2 * ((K : ℝ) * (R : ℝ)) := by ring

/-- Variance-term comparison against single-worker extragradient (`B = 1` over `T` steps):
for `1 ≤ M` workers and `0 < T`, `σ * D / √(M * T) ≤ σ * D / √T`. -/
theorem minibatch_var_rate_le_single_worker {σ D : ℝ} {M T : ℕ}
    (hσ : 0 ≤ σ) (hD : 0 ≤ D) (hM : 1 ≤ M) (hT : 0 < T) :
    σ * D / Real.sqrt (M * T : ℕ) ≤ σ * D / Real.sqrt T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_le : (T : ℝ) ≤ (M * T : ℕ) := by
    exact_mod_cast (by simpa only [one_mul] using Nat.mul_le_mul_right T hM)
  exact div_le_div_of_nonneg_left (mul_nonneg hσ hD)
    (Real.sqrt_pos.mpr hT_pos) (Real.sqrt_le_sqrt hT_le)

/-- Nonsmooth comparison of minibatch extragradient against single-worker extragradient in the
noise-dominant regime `G_inf * √K ≤ σ`: the minibatch rate `σ * D / √(M * K * R) + G_inf * D / √R`
is bounded by twice the single-worker rate `σ * D / √(K * R) + G_inf * D / √(K * R)`. -/
theorem minibatch_nonsmooth_rate_le_two_mul_single_worker
    {G_inf σ D : ℝ} {M K R : ℕ}
    (hG_inf : 0 ≤ G_inf) (hσ : 0 ≤ σ) (hD : 0 ≤ D)
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hR : 0 < R)
    (hNoise : G_inf * Real.sqrt K ≤ σ) :
    σ * D / Real.sqrt (M * (K * R) : ℕ) + G_inf * D / Real.sqrt R ≤
      2 * (σ * D / Real.sqrt (K * R : ℕ) + G_inf * D / Real.sqrt (K * R : ℕ)) := by
  have hK_pos : 0 < K := hK
  have hKR_pos : 0 < K * R := Nat.mul_pos hK_pos hR
  have hvar : σ * D / Real.sqrt (M * (K * R) : ℕ) ≤ σ * D / Real.sqrt (K * R : ℕ) :=
    minibatch_var_rate_le_single_worker hσ hD hM hKR_pos
  have hsqrtKR_pos : 0 < Real.sqrt (K * R : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hKR_pos)
  have hsqrtKR_eq : Real.sqrt (K * R : ℕ) = Real.sqrt K * Real.sqrt R := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg K)]
  have hdet : G_inf * D / Real.sqrt R ≤ σ * D / Real.sqrt (K * R : ℕ) := by
    rw [hsqrtKR_eq, div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR))
      (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos))
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR)))]
    calc G_inf * D * (Real.sqrt K * Real.sqrt R)
        = (G_inf * Real.sqrt K) * (D * Real.sqrt R) := by ring
      _ ≤ σ * (D * Real.sqrt R) := by gcongr
      _ = σ * D * Real.sqrt R := by ring
  have hdet_nonneg : 0 ≤ G_inf * D / Real.sqrt (K * R : ℕ) :=
    div_nonneg (mul_nonneg hG_inf hD) hsqrtKR_pos.le
  linarith

/-- Slow gradient growth communication-interval matching: for `0 < b < 1 / 2`, if
`M ^ (1 / (2 * (1 - b))) * R ^ (b / (1 - b)) ≤ K`, then `√M / (K * R) ^ (1 - b) ≤ 1 / R`. -/
theorem slow_growth_comm_interval_match {M K R : ℕ} {b : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hR : 0 < R) (hb0 : 0 < b) (hb1 : b < 1 / 2)
    (hMatch : (M : ℝ) ^ (1 / (2 * (1 - b))) * (R : ℝ) ^ (b / (1 - b)) ≤ (K : ℝ)) :
    Real.sqrt M / ((K * R : ℕ) : ℝ) ^ (1 - b) ≤ 1 / (R : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have h1b_pos : 0 < 1 - b := by linarith
  have h1b_ne : 1 - b ≠ 0 := h1b_pos.ne'
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hR_pos.le _))
    hMatch h1b_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hR_pos.le _),
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hR_pos.le] at hpow
  have hexp1 : 1 / (2 * (1 - b)) * (1 - b) = (1 / 2 : ℝ) := by
    field_simp
  have hexp2 : b / (1 - b) * (1 - b) = b := by
    field_simp
  rw [hexp1, hexp2, ← Real.sqrt_eq_rpow] at hpow
  have hR1b_pos : 0 < (R : ℝ) ^ (1 - b) := Real.rpow_pos_of_pos hR_pos (1 - b)
  have hmul : Real.sqrt M * (R : ℝ) ^ b * (R : ℝ) ^ (1 - b) ≤
      (K : ℝ) ^ (1 - b) * (R : ℝ) ^ (1 - b) :=
    mul_le_mul_of_nonneg_right hpow hR1b_pos.le
  have hR_combine : (R : ℝ) ^ b * (R : ℝ) ^ (1 - b) = (R : ℝ) := by
    rw [← Real.rpow_add hR_pos, add_sub_cancel, Real.rpow_one]
  have hKR_combine : (K : ℝ) ^ (1 - b) * (R : ℝ) ^ (1 - b) = ((K * R : ℕ) : ℝ) ^ (1 - b) := by
    rw [← Real.mul_rpow hK_pos.le hR_pos.le, Nat.cast_mul]
  rw [mul_assoc, hR_combine, hKR_combine] at hmul
  have hKR1b_pos : 0 < ((K * R : ℕ) : ℝ) ^ (1 - b) :=
    Real.rpow_pos_of_pos (mul_pos hK_pos hR_pos |> fun h ↦ by simpa [Nat.cast_mul] using h) (1 - b)
  rw [div_le_div_iff₀ hKR1b_pos hR_pos, one_mul]
  exact hmul

/-- Under the same communication-interval matching condition (`0 < b < 1 / 2` and
`M ^ (1 / (2 * (1 - b))) * R ^ (b / (1 - b)) ≤ K`), the linear higher-order term satisfies
`√M / (K * R) ≤ 1 / R`. -/
theorem slow_growth_linear_term_le {M K R : ℕ} {b : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hR : 0 < R) (hb0 : 0 < b) (hb1 : b < 1 / 2)
    (hMatch : (M : ℝ) ^ (1 / (2 * (1 - b))) * (R : ℝ) ^ (b / (1 - b)) ≤ (K : ℝ)) :
    Real.sqrt M / ((K * R : ℕ) : ℝ) ≤ 1 / (R : ℝ) := by
  have h1 : Real.sqrt M / ((K * R : ℕ) : ℝ) ^ (1 - b) ≤ 1 / (R : ℝ) :=
    slow_growth_comm_interval_match hM hK hR hb0 hb1 hMatch
  have hKR_ge1 : (1 : ℝ) ≤ ((K * R : ℕ) : ℝ) := by
    have : 1 ≤ K * R := Nat.mul_pos hK hR
    exact_mod_cast this
  have hpow_le : ((K * R : ℕ) : ℝ) ^ (1 - b) ≤ ((K * R : ℕ) : ℝ) := by
    conv_rhs => rw [← Real.rpow_one ((K * R : ℕ) : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hKR_ge1 (by linarith)
  have hKR1b_pos : 0 < ((K * R : ℕ) : ℝ) ^ (1 - b) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hKR_ge1) (1 - b)
  exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg M) hKR1b_pos hpow_le).trans h1

end RateComparisons

end Papers.arxiv_2106_10022
