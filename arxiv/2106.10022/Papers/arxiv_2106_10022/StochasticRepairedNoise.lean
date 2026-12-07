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

public import Papers.arxiv_2106_10022.SequenceBounds
public import Papers.arxiv_2106_10022.SaddleProblem
public import Papers.arxiv_2106_10022.Algorithm
public import Papers.arxiv_2106_10022.StepBounds
public import Papers.arxiv_2106_10022.StochasticAnalysis
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Moments.SampleMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Smooth Noise Moments and Event-Restricted Martingale Estimates

Formalizes the measurability, second-moment bound `4 σ²`, and integrability of
`repairedSmoothNoiseTerm`, martingale orthogonality second-moment and event-restricted integral
bounds for `∑ t, ∑ m, ⟪midIter t m, gradNoise t m⟫`, and integrability of `dualGap` and
cumulative gradient norms under standard Lean axioms.

## Main declarations
- `measurable_smoothDualNoiseDiff`, `measurable_repairedSmoothNoiseTerm`,
  `memLp_smoothDualNoiseDiff`, `integral_norm_sq_smoothDualNoiseDiff_le`,
  `integrable_repairedSmoothNoiseTerm`: measurability, $L^2$ moment bound `4 σ²`, and
  integrability of `repairedSmoothNoiseTerm`.
- `integrable_dualGap_localAdaSEGHorizon`: bounded-continuous integrability of `dualGap`.
- `integral_sq_sum_inner_midIter_gradNoise_le`, `setIntegral_sum_inner_midIter_gradNoise_le`,
  `integrable_sum_inner_midIter_gradNoise`, `integral_norm_sum_gradNoise_set_le`:
  martingale orthogonality second-moment and Cauchy-Schwarz event bounds for Remark 2.
- `integrable_sqrt_sum_grad_norm_sq`, `setIntegral_sum_sqrt_grad_le_cumGradNorm`:
  integrability and event-restricted cumulative-gradient norm bounds via `cumGradNorm`.

## Source correspondence
Anchored to `sn-article.tex` (`arXiv:2106.10022v2`): Section 3.3
(`\eqref{eq:bound2}`), Remark `\label{rm:unbdgradient}`, and Appendix C.2 (`\eqref{eq:defV}`,
Step d).

## Formalization Notes
Uses `smoothDualNoiseDiff` and `repairedSmoothNoiseTerm` (repairing the sign in `\eqref{eq:defV}`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2106_10022

section RepairedNoiseAndMartingales

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α : ℝ} {K R M : ℕ}

section Helpers

private lemma nonempty_of_isProb (ν : Measure Ξ) [IsProbabilityMeasure ν] : Nonempty Ξ := by
  by_contra! h
  have hempty : (Set.univ : Set Ξ) = ∅ := Set.eq_empty_of_forall_notMem fun ξ _ ↦ h.false ξ
  have h1 : ν Set.univ = 1 := measure_univ
  rw [hempty, measure_empty] at h1
  exact zero_ne_one h1

private def pastMidCoords' (M t : ℕ) (m : Fin M) : Finset (ℕ × Fin M × Bool) :=
  (Finset.range (t + 1) ×ˢ
    ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool))).erase (t, m, true)

private def pastSyncCoords' (M t : ℕ) : Finset (ℕ × Fin M × Bool) :=
  Finset.range t ×ˢ ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool))

private def horizonCoords' (M T : ℕ) : Finset (ℕ × Fin M × Bool) :=
  Finset.range T ×ˢ ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool))

private lemma mem_pastMidCoords'_iff {M t : ℕ} {m : Fin M} {q : ℕ × Fin M × Bool} :
    q ∈ pastMidCoords' M t m ↔ q ≠ (t, m, true) ∧ q.1 < t + 1 := by
  simp [pastMidCoords', Finset.mem_erase, Finset.mem_product, Finset.mem_range]

private lemma mem_pastSyncCoords'_iff {M t : ℕ} {q : ℕ × Fin M × Bool} :
    q ∈ pastSyncCoords' M t ↔ q.1 < t := by
  simp [pastSyncCoords', Finset.mem_product, Finset.mem_range]

private lemma mem_horizonCoords'_iff {M T : ℕ} {q : ℕ × Fin M × Bool} :
    q ∈ horizonCoords' M T ↔ q.1 < T := by
  simp [horizonCoords', Finset.mem_product, Finset.mem_range]

private noncomputable def ξExtend' {S : Finset (ℕ × Fin M × Bool)}
    (x : ↥S → Ξ) (fallback : Ξ) : ℕ × Fin M × Bool → Ξ :=
  fun q ↦ if h : q ∈ S then x ⟨q, h⟩ else fallback

omit [MeasurableSpace Ξ] in
private lemma ξExtend'_self {S : Finset (ℕ × Fin M × Bool)} (ξ : ℕ × Fin M × Bool → Ξ)
    (fallback : Ξ) {q : ℕ × Fin M × Bool} (hq : q ∈ S) :
    ξExtend' (fun i : ↥S ↦ ξ i.1) fallback q = ξ q := by
  simp [ξExtend', hq]

private lemma measurable_ξExtend'_eval {S : Finset (ℕ × Fin M × Bool)}
    (fallback : Ξ) (q : ℕ × Fin M × Bool) :
    Measurable (fun x : ↥S → Ξ ↦ ξExtend' x fallback q) := by
  by_cases hq : q ∈ S <;> simp only [ξExtend', hq, ↓reduceDIte]
  · exact measurable_pi_apply (⟨q, hq⟩ : ↥S)
  · exact measurable_const

private lemma ae_grad_norm_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hG₀ : 0 < G₀) (hα : 0 < α)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {G : ℝ} (hG : O.IsBounded G) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G := by
  obtain ⟨_, hG_ae⟩ := (O.isBounded_iff G).mp hG
  have hae : ∀ᵐ ω ∂μ, ∀ q ∈ horizonCoords' M T, ∀ z ∈ P.domZ, ‖O.eval z (ξ q ω)‖ ≤ G :=
    (ae_ball_iff (horizonCoords' M T).countable_toSet).mpr fun q _ ↦
      ae_of_ae_map (hLaw q).aemeasurable (by rw [(hLaw q).map_eq]; exact hG_ae)
  filter_upwards [hae] with ω hω t ht m
  refine ⟨?_, ?_⟩
  · simpa [midGrad_def] using hω (t, m, false) (mem_horizonCoords'_iff.mpr ht) _
      (syncAnchor_mem_domZ P O hG₀ hα K R _ t m)
  · simpa [extGrad_def] using hω (t, m, true) (mem_horizonCoords'_iff.mpr ht) _
      (midIter_mem_domZ P O G₀ α K R _ t m)

private lemma hasLaw_past_prod' {S : Finset (ℕ × Fin M × Bool)} {q₀ : ℕ × Fin M × Bool}
    (hq₀ : q₀ ∉ S) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q))
    (hIndep : iIndepFun ξ μ) (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    HasLaw (fun ω ↦ ((fun i : ↥S ↦ ξ i.1 ω), ξ q₀ ω))
      ((μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω)).prod O.law) μ := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw q₀).isProbabilityMeasure
  have hDisj : Disjoint (S : Set (ℕ × Fin M × Bool)) {q₀} :=
    Set.disjoint_singleton_right.mpr hq₀
  have hSet := hIndep.indepFun_set (S : Set _) {q₀} hDisj hMeas
  have hInd : IndepFun (fun ω (i : ↥S) ↦ ξ i.1 ω) (ξ q₀) μ := by
    simpa [Function.comp_def] using
      hSet.comp measurable_id (measurable_pi_apply ⟨q₀, Set.mem_singleton q₀⟩)
  have hMeasS : Measurable (fun ω (i : ↥S) ↦ ξ i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ hMeas i.1
  exact hInd.hasLaw_prod (hasLaw_map hMeasS.aemeasurable) (hLaw q₀)

private lemma sq_integral_le_integral_sq' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  set c : ℝ := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) μ := hf2.sub (hf1.const_mul (2 * c))
  have heq : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * c * f ω + c ^ 2 := by ext ω; ring
  rw [heq, integral_add hsub (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const] at hnn
  simp only [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnn
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hnn
  linarith

variable [BorelSpace X] [BorelSpace Y]

private lemma past_fresh_prod_bundle' {S : Finset (ℕ × Fin M × Bool)} {q₀ : ℕ × Fin M × Bool}
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q))
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (zS : (↥S → Ξ) → WithLp 2 (X × Y))
    (hzS_meas : Measurable zS) (hzS_mem : ∀ x, zS x ∈ P.domZ) :
    let νS : Measure (↥S → Ξ) := μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω)
    let Δ : (↥S → Ξ) × Ξ → WithLp 2 (X × Y) := fun p ↦ P.gradOp (zS p.1) - O.eval (zS p.1) p.2
    Measurable Δ ∧ Integrable (fun p ↦ ‖Δ p‖ ^ 2) (νS.prod O.law) := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw q₀).isProbabilityMeasure
  have hMeasS : Measurable (fun ω (i : ↥S) ↦ ξ i.1 ω) := measurable_pi_iff.mpr fun i ↦ hMeas i.1
  let νS : Measure (↥S → Ξ) := μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω)
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hMeasS.aemeasurable).mpr ‹_›
  obtain ⟨_, hσ_bd⟩ := (O.hasBoundedVariance_iff σ).mp hσ
  let Δ : (↥S → Ξ) × Ξ → WithLp 2 (X × Y) := fun p ↦ P.gradOp (zS p.1) - O.eval (zS p.1) p.2
  have hΔ_eq : Δ = fun p ↦ O.meanGrad (zS p.1) - O.eval (zS p.1) p.2 := by
    ext1 p; simp only [Δ, O.meanGrad_eq_gradOp (hzS_mem p.1)]
  have hΔ_meas : Measurable Δ := by
    rw [hΔ_eq]
    exact (O.measurable_meanGrad.comp (hzS_meas.comp measurable_fst)).sub
      (O.eval_measurable.comp ((hzS_meas.comp measurable_fst).prodMk measurable_snd))
  have hsq_int : Integrable (fun p ↦ ‖Δ p‖ ^ 2) (νS.prod O.law) := by
    rw [integrable_prod_iff (hΔ_meas.norm.pow_const 2).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x ↦ (hσ_bd (zS x) (hzS_mem x)).1, ?_⟩
    have hsm : StronglyMeasurable (fun x ↦ ∫ y, ‖‖Δ (x, y)‖ ^ 2‖ ∂O.law) :=
      (hΔ_meas.norm.pow_const 2).norm.stronglyMeasurable.integral_prod_right'
    refine Integrable.of_bound hsm.aestronglyMeasurable (σ ^ 2) (Filter.Eventually.of_forall
      fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa [Δ, Real.norm_of_nonneg (sq_nonneg _)] using (hσ_bd (zS x) (hzS_mem x)).2
  exact ⟨hΔ_meas, hsq_int⟩

private lemma past_fresh_memLp' {S : Finset (ℕ × Fin M × Bool)} {q₀ : ℕ × Fin M × Bool}
    (hq₀ : q₀ ∉ S) {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (zS : (↥S → Ξ) → WithLp 2 (X × Y))
    (hzS_meas : Measurable zS) (hzS_mem : ∀ x, zS x ∈ P.domZ) :
    MemLp (fun ω ↦ P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
      O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω)) 2 μ := by
  obtain ⟨hΔ_meas, hsq_int⟩ :=
    past_fresh_prod_bundle' (q₀ := q₀) hσ hMeas hLaw zS hzS_meas hzS_mem
  exact (hasLaw_past_prod' hq₀ hMeas hIndep hLaw).memLp_fun_comp
    ((memLp_two_iff_integrable_sq_norm hΔ_meas.aestronglyMeasurable).mpr hsq_int)

private lemma past_fresh_integral_norm_sq_le' {S : Finset (ℕ × Fin M × Bool)}
    {q₀ : ℕ × Fin M × Bool} (hq₀ : q₀ ∉ S) {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (zS : (↥S → Ξ) → WithLp 2 (X × Y))
    (hzS_meas : Measurable zS) (hzS_mem : ∀ x, zS x ∈ P.domZ) :
    ∫ ω, ‖P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
      O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw q₀).isProbabilityMeasure
  have hMeasS : Measurable (fun ω (i : ↥S) ↦ ξ i.1 ω) := measurable_pi_iff.mpr fun i ↦ hMeas i.1
  have : IsProbabilityMeasure (μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω)) :=
    (Measure.isProbabilityMeasure_map_iff hMeasS.aemeasurable).mpr ‹_›
  obtain ⟨_, hσ_bd⟩ := (O.hasBoundedVariance_iff σ).mp hσ
  obtain ⟨hΔ_meas, hsq_int⟩ :=
    past_fresh_prod_bundle' (q₀ := q₀) hσ hMeas hLaw zS hzS_meas hzS_mem
  rw [show (fun ω ↦ ‖P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
        O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω)‖ ^ 2) =
      (fun p : (↥S → Ξ) × Ξ ↦ ‖P.gradOp (zS p.1) - O.eval (zS p.1) p.2‖ ^ 2) ∘
        (fun ω ↦ ((fun i : ↥S ↦ ξ i.1 ω), ξ q₀ ω)) from rfl,
    (hasLaw_past_prod' hq₀ hMeas hIndep hLaw).integral_comp
      (hΔ_meas.norm.pow_const 2).aestronglyMeasurable,
    integral_prod _ hsq_int]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _) (integrable_const (σ ^ 2))
    (Filter.Eventually.of_forall fun x ↦ (hσ_bd (zS x) (hzS_mem x)).2)).trans_eq (by simp)

private lemma past_fresh_integral_inner_eq_zero' {S : Finset (ℕ × Fin M × Bool)}
    {q₀ : ℕ × Fin M × Bool} (hq₀ : q₀ ∉ S) {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (zS : (↥S → Ξ) → WithLp 2 (X × Y))
    (hzS_meas : Measurable zS) (hzS_mem : ∀ x, zS x ∈ P.domZ)
    (W : (↥S → Ξ) → WithLp 2 (X × Y))
    (hW : MemLp W 2 (μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω))) :
    ∫ ω, inner ℝ (W (fun i : ↥S ↦ ξ i.1 ω))
      (P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
        O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω)) ∂μ = 0 := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw q₀).isProbabilityMeasure
  have hMeasS : Measurable (fun ω (i : ↥S) ↦ ξ i.1 ω) := measurable_pi_iff.mpr fun i ↦ hMeas i.1
  let νS : Measure (↥S → Ξ) := μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω)
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hMeasS.aemeasurable).mpr ‹_›
  obtain ⟨hΔ_meas, hsq_int⟩ :=
    past_fresh_prod_bundle' (q₀ := q₀) hσ hMeas hLaw zS hzS_meas hzS_mem
  let Δ : (↥S → Ξ) × Ξ → WithLp 2 (X × Y) := fun p ↦ P.gradOp (zS p.1) - O.eval (zS p.1) p.2
  let φ : (↥S → Ξ) × Ξ → ℝ := fun p ↦ inner ℝ (W p.1) (Δ p)
  have hφ_aesm : AEStronglyMeasurable φ (νS.prod O.law) :=
    continuous_inner.comp_aestronglyMeasurable
      (hW.aestronglyMeasurable.comp_fst.prodMk hΔ_meas.aestronglyMeasurable)
  have hW_sq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  have hφ_int : Integrable φ (νS.prod O.law) := by
    refine (((hW_sq.comp_fst O.law).const_mul (1 / 2 : ℝ)).add
        (hsq_int.const_mul (1 / 2 : ℝ))).mono' hφ_aesm (Filter.Eventually.of_forall fun p ↦ ?_)
    have h1 : ‖φ p‖ ≤ ‖W p.1‖ * ‖Δ p‖ := by
      simpa only [Real.norm_eq_abs, φ] using abs_real_inner_le_norm (W p.1) (Δ p)
    have h2 : ‖W p.1‖ * ‖Δ p‖ ≤ (1 / 2 : ℝ) * ‖W p.1‖ ^ 2 + (1 / 2 : ℝ) * ‖Δ p‖ ^ 2 := by
      nlinarith [sq_nonneg (‖W p.1‖ - ‖Δ p‖)]
    exact h1.trans h2
  rw [show (fun ω ↦ inner ℝ (W (fun i : ↥S ↦ ξ i.1 ω))
        (P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
          O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω))) =
      φ ∘ (fun ω ↦ ((fun i : ↥S ↦ ξ i.1 ω), ξ q₀ ω)) from rfl,
    (hasLaw_past_prod' hq₀ hMeas hIndep hLaw).integral_comp hφ_aesm, integral_prod _ hφ_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hΔx_int : Integrable (fun y ↦ Δ (x, y)) O.law :=
    (integrable_const (P.gradOp (zS x))).sub (O.eval_integrable (zS x) (hzS_mem x))
  have hΔx_zero : ∫ y, Δ (x, y) ∂O.law = 0 := by
    dsimp only [Δ]
    rw [integral_sub (integrable_const (P.gradOp (zS x))) (O.eval_integrable (zS x) (hzS_mem x)),
      integral_const, O.eval_unbiased (zS x) (hzS_mem x)]
    simp
  have hcomm := (innerSL ℝ (W x)).integral_comp_comm hΔx_int
  rw [hΔx_zero, map_zero] at hcomm
  exact hcomm

end Helpers

section RepairedSmoothNoiseMoments

variable [BorelSpace X] [BorelSpace Y]

/-- Measurability of `ω ↦ smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m` when
`0 < G₀` and `0 < α`. -/
theorem measurable_smoothDualNoiseDiff (hG₀ : 0 < G₀) (hα : 0 < α)
    {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hξ : ∀ q, Measurable (ξ q)) (t : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
  simp_rw [smoothDualNoiseDiff_def,
    ← O.meanGrad_eq_gradOp (midIter_mem_domZ P O G₀ α K R _ t m),
    ← O.meanGrad_eq_gradOp (syncAnchor_mem_domZ P O hG₀ hα K R _ t m)]
  exact ((measurable_extGrad P O G₀ α K R hξ t m).sub
    (O.measurable_meanGrad.comp (measurable_midIter P O G₀ α K R hξ t m))).sub
    ((measurable_midGrad P O G₀ α K R hξ t m).sub
      (O.measurable_meanGrad.comp (measurable_syncAnchor P O G₀ α K R hξ t m)))

/-- Measurability of `ω ↦ repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)` when
`0 < G₀` and `0 < α`. -/
theorem measurable_repairedSmoothNoiseTerm (hG₀ : 0 < G₀) (hα : 0 < α) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hξ : ∀ q, Measurable (ξ q)) :
    Measurable (fun ω ↦ repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) := by
  simp only [repairedSmoothNoiseTerm_def]
  exact Finset.measurable_sum (Finset.range T) fun t _ ↦
    Finset.measurable_sum Finset.univ fun m _ ↦
      (measurable_smoothDualNoiseDiff hG₀ hα hξ t m).norm.mul
        ((measurable_midIter P O G₀ α K R hξ t m).sub
          (measurable_endIter P O G₀ α K R hξ t m)).norm

private lemma memLp_midGradNoise' (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q))
    (hIndep : iIndepFun ξ μ) (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    MemLp (fun ω ↦ P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
      midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) 2 μ := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProb O.law)
  let zS : (↥(pastSyncCoords' M t) → Ξ) → WithLp 2 (X × Y) :=
    fun x ↦ syncAnchor P O G₀ α K R (ξExtend' x fallback) t m
  have hsync : ∀ ω, syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m =
      zS (fun i : ↥(pastSyncCoords' M t) ↦ ξ i.1 ω) := fun ω ↦
    syncAnchor_congr fun _ hτ _ _ ↦
      (ξExtend'_self (fun q ↦ ξ q ω) fallback (mem_pastSyncCoords'_iff.mpr hτ)).symm
  rw [show (fun ω ↦ P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) =
      fun ω ↦ P.gradOp (zS (fun i : ↥(pastSyncCoords' M t) ↦ ξ i.1 ω)) -
        O.eval (zS (fun i : ↥(pastSyncCoords' M t) ↦ ξ i.1 ω)) (ξ (t, m, false) ω) from
    funext fun ω ↦ by rw [midGrad_def, hsync ω]]
  exact past_fresh_memLp' (by simp [mem_pastSyncCoords'_iff]) hσ hMeas hIndep hLaw zS
    (measurable_syncAnchor P O G₀ α K R (measurable_ξExtend'_eval fallback) t m)
    (fun _ ↦ syncAnchor_mem_domZ P O hG₀ hα K R _ t m)

private lemma integral_norm_sq_midGradNoise_le' (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q))
    (hIndep : iIndepFun ξ μ) (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    ∫ ω, ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
      midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProb O.law)
  let zS : (↥(pastSyncCoords' M t) → Ξ) → WithLp 2 (X × Y) :=
    fun x ↦ syncAnchor P O G₀ α K R (ξExtend' x fallback) t m
  have hsync : ∀ ω, syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m =
      zS (fun i : ↥(pastSyncCoords' M t) ↦ ξ i.1 ω) := fun ω ↦
    syncAnchor_congr fun _ hτ _ _ ↦
      (ξExtend'_self (fun q ↦ ξ q ω) fallback (mem_pastSyncCoords'_iff.mpr hτ)).symm
  rw [show (fun ω ↦ ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) =
      fun ω ↦ ‖P.gradOp (zS (fun i : ↥(pastSyncCoords' M t) ↦ ξ i.1 ω)) -
        O.eval (zS (fun i : ↥(pastSyncCoords' M t) ↦ ξ i.1 ω)) (ξ (t, m, false) ω)‖ ^ 2 from
    funext fun ω ↦ by rw [midGrad_def, hsync ω]]
  exact past_fresh_integral_norm_sq_le' (by simp [mem_pastSyncCoords'_iff]) hσ hMeas hIndep hLaw zS
    (measurable_syncAnchor P O G₀ α K R (measurable_ξExtend'_eval fallback) t m)
    (fun _ ↦ syncAnchor_mem_domZ P O hG₀ hα K R _ t m)

/-- The sign-repaired dual stochastic gradient difference `smoothDualNoiseDiff ... t m` belongs to
`L^2(μ)` under `O.HasBoundedVariance σ`. -/
theorem memLp_smoothDualNoiseDiff (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q))
    (hIndep : iIndepFun ξ μ) (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    MemLp (fun ω ↦ smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m) 2 μ := by
  rw [show (fun ω ↦ smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m) =
      (fun ω ↦ -(gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) +
        fun ω ↦ P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
          midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m from
    funext fun ω ↦ by simp only [Pi.add_apply, smoothDualNoiseDiff_def, gradNoise_def]; abel]
  exact (memLp_gradNoise hσ hMeas hIndep hLaw t m).neg.add
    (memLp_midGradNoise' hG₀ hα hσ hMeas hIndep hLaw t m)

/-- Conditional second-moment bound `∫ ω, ‖smoothDualNoiseDiff ... t m‖ ^ 2 ∂μ ≤ 4 * σ ^ 2`. -/
theorem integral_norm_sq_smoothDualNoiseDiff_le (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q))
    (hIndep : iIndepFun ξ μ) (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    ∫ ω, ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ ≤ 4 * σ ^ 2 := by
  have hA_mem := memLp_gradNoise (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    hσ hMeas hIndep hLaw t m
  have hB_mem := memLp_midGradNoise' (P := P) (O := O) (K := K) (R := R)
    hG₀ hα hσ hMeas hIndep hLaw t m
  have hAB_mem := memLp_smoothDualNoiseDiff (P := P) (O := O) (K := K) (R := R)
    hG₀ hα hσ hMeas hIndep hLaw t m
  have hA_int := (memLp_two_iff_integrable_sq_norm hA_mem.aestronglyMeasurable).1 hA_mem
  have hB_int := (memLp_two_iff_integrable_sq_norm hB_mem.aestronglyMeasurable).1 hB_mem
  have hAB_int := (memLp_two_iff_integrable_sq_norm hAB_mem.aestronglyMeasurable).1 hAB_mem
  have hpt : ∀ ω, ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ≤
      2 * ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
        2 * ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
          midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 := fun ω ↦ by
    have hEq : smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m =
        -(gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) +
          (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
            midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
      simp only [smoothDualNoiseDiff_def, gradNoise_def]; abel
    rw [hEq]
    have htri := norm_add_le (-(gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m))
      (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m)
    rw [norm_neg] at htri
    nlinarith [norm_nonneg (-(gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) +
      (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m)),
      norm_nonneg (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m),
      norm_nonneg (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m),
      sq_nonneg (‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ -
        ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
          midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖)]
  have hmono := integral_mono hAB_int ((hA_int.const_mul 2).add (hB_int.const_mul 2)) hpt
  change ∫ ω, ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ ≤
    ∫ ω, (2 * ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
      2 * ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) ∂μ at hmono
  rw [integral_add (hA_int.const_mul 2) (hB_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  linarith [integral_norm_sq_gradNoise_le (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    hσ hMeas hIndep hLaw t m,
    integral_norm_sq_midGradNoise_le' (P := P) (O := O) (K := K) (R := R)
      hG₀ hα hσ hMeas hIndep hLaw t m]

/-- Bochner integrability of `repairedSmoothNoiseTerm` under `O.HasBoundedVariance σ`. -/
theorem integrable_repairedSmoothNoiseTerm (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    Integrable (fun ω ↦ repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) μ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp_rw [repairedSmoothNoiseTerm_def, Fintype.sum_empty, Finset.sum_const_zero]
    exact integrable_zero _ _ _
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    have hmeas := measurable_repairedSmoothNoiseTerm (P := P) (O := O) hG₀ hα (K := K) (R := R)
      T hMeas
    have hdom_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
        (2 * Real.sqrt 2 * P.domRadius) *
          ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖) μ :=
      integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun m _ ↦
        ((memLp_smoothDualNoiseDiff hG₀ hα hσ hMeas hIndep hLaw t m).integrable
          one_le_two).norm.const_mul _
    refine hdom_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) := by
      simp only [repairedSmoothNoiseTerm_def]
      exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn, repairedSmoothNoiseTerm_def]
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
    have hdiff : ‖midIter P O G₀ α K R (fun q ↦ ξ q ω) t m -
          endIter P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ 2 * Real.sqrt 2 * P.domRadius := by
      have h1 := P.norm_le_sqrt_two_mul_domRadius
        (midIter_mem_domZ P O G₀ α K R (fun q ↦ ξ q ω) t m)
      have h2 := P.norm_le_sqrt_two_mul_domRadius
        (endIter_mem_domZ P O G₀ α K R (fun q ↦ ξ q ω) t m)
      linarith [norm_sub_le (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
        (endIter P O G₀ α K R (fun q ↦ ξ q ω) t m)]
    rw [mul_comm (2 * Real.sqrt 2 * P.domRadius)]
    exact mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)

/-- Bochner integrability of `P.dualGap (localAdaSEGHorizon ...)` on any probability measure. -/
theorem integrable_dualGap_localAdaSEGHorizon (T : ℕ) (hT : 0 < T) (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q)) :
    Integrable (fun ω ↦ P.dualGap (localAdaSEGHorizon P O G₀ α K R T (fun q ↦ ξ q ω))) μ := by
  let f : Ω → WithLp 2 (X × Y) := fun ω ↦ localAdaSEGHorizon P O G₀ α K R T (fun q ↦ ξ q ω)
  have hf_mem : ∀ ω, f ω ∈ P.domZ := fun ω ↦ localAdaSEGHorizon_mem_domZ P O G₀ α K R hT hM _
  have hf_meas : Measurable f := measurable_localAdaSEGHorizon P O G₀ α K R hMeas T
  let fSub : Ω → ↥P.domZ := fun ω ↦ ⟨f ω, hf_mem ω⟩
  have hfSub_meas : Measurable fSub := hf_meas.subtype_mk
  have hcont : Continuous (fun z : ↥P.domZ ↦ P.dualGap z.1) := P.continuousOn_dualGap.domRestrict
  have hmeas : Measurable (fun ω ↦ P.dualGap (f ω)) := hcont.measurable.comp hfSub_meas
  obtain ⟨B, _, hB⟩ := P.exists_dualGap_bound
  exact Integrable.of_bound hmeas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB (f ω) (hf_mem ω))

end RepairedSmoothNoiseMoments

section MartingaleSecondMoment

variable [BorelSpace X] [BorelSpace Y]

private lemma memLp_inner_midIter_gradNoise {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    MemLp (fun ω ↦ inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) 2 μ := by
  have hmeas : Measurable (fun ω ↦ inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) :=
    continuous_inner.measurable.comp
      ((measurable_midIter P O G₀ α K R hMeas t m).prodMk
        (measurable_gradNoise P O G₀ α K R hMeas t m))
  refine ((memLp_gradNoise (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    hσ hMeas hIndep hLaw t m).norm.const_mul
    (Real.sqrt 2 * P.domRadius)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hcs := abs_real_inner_le_norm (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
    (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)
  rw [Real.norm_eq_abs]
  exact hcs.trans ((mul_le_mul_of_nonneg_right (P.norm_le_sqrt_two_mul_domRadius
    (midIter_mem_domZ P O G₀ α K R _ t m)) (norm_nonneg _)).trans_eq (by simp))

private lemma integral_inner_midIter_gradNoise_mul_eq_zero_of_le
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q))
    (hIndep : iIndepFun ξ μ) (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    {t₁ t₂ : ℕ} {m₁ m₂ : Fin M} (ht : t₁ ≤ t₂) (hne : (t₁, m₁) ≠ (t₂, m₂)) :
    ∫ ω, (inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁)) *
      (inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂)) ∂μ = 0 := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProb O.law)
  let S := pastMidCoords' M t₂ m₂
  let pastξ : Ω → (↥S → Ξ) := fun ω i ↦ ξ i.1 ω
  have hMeasS : Measurable pastξ := measurable_pi_iff.mpr fun i ↦ hMeas i.1
  let νS : Measure (↥S → Ξ) := μ.map pastξ
  let zPast : (↥S → Ξ) → WithLp 2 (X × Y) :=
    fun x ↦ midIter P O G₀ α K R (ξExtend' x fallback) t₂ m₂
  let yPast : (↥S → Ξ) → ℝ := fun x ↦
    inner ℝ (midIter P O G₀ α K R (ξExtend' x fallback) t₁ m₁)
      (gradNoise P O G₀ α K R (ξExtend' x fallback) t₁ m₁)
  let W : (↥S → Ξ) → WithLp 2 (X × Y) := fun x ↦ yPast x • zPast x
  have hmid₂ : ∀ ω, midIter P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂ = zPast (pastξ ω) := fun ω ↦
    midIter_congr (fun _ hτ _ _ ↦ (ξExtend'_self (fun q ↦ ξ q ω) fallback
        (mem_pastMidCoords'_iff.mpr ⟨(fun h ↦ by cases h; omega), Nat.lt_succ_of_lt hτ⟩)).symm)
      (ξExtend'_self (fun q ↦ ξ q ω) fallback
        (mem_pastMidCoords'_iff.mpr ⟨(fun h ↦ by cases h), Nat.lt_succ_self t₂⟩)).symm
  have hy₁ : ∀ ω, inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁) = yPast (pastξ ω) := fun ω ↦ by
    have hm1 : midIter P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁ =
        midIter P O G₀ α K R (ξExtend' (pastξ ω) fallback) t₁ m₁ :=
      midIter_congr (fun _ hτ _ _ ↦ (ξExtend'_self (fun q ↦ ξ q ω) fallback
          (mem_pastMidCoords'_iff.mpr ⟨(fun h ↦ by cases h; omega), by omega⟩)).symm)
        (ξExtend'_self (fun q ↦ ξ q ω) fallback
          (mem_pastMidCoords'_iff.mpr ⟨(fun h ↦ by cases h), by omega⟩)).symm
    have hg1 : gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁ =
        gradNoise P O G₀ α K R (ξExtend' (pastξ ω) fallback) t₁ m₁ :=
      gradNoise_congr (fun _ hτ _ _ ↦ (ξExtend'_self (fun q ↦ ξ q ω) fallback
          (mem_pastMidCoords'_iff.mpr ⟨(fun h ↦ by cases h; omega), by omega⟩)).symm)
        (ξExtend'_self (fun q ↦ ξ q ω) fallback
          (mem_pastMidCoords'_iff.mpr ⟨(fun h ↦ by cases h), by omega⟩)).symm
        (ξExtend'_self (fun q ↦ ξ q ω) fallback
          (mem_pastMidCoords'_iff.mpr ⟨(fun h ↦ hne (by cases h; rfl)), by omega⟩)).symm
    rw [hm1, hg1]
  have hW_meas : Measurable W := by
    have hz_m : Measurable zPast :=
      measurable_midIter P O G₀ α K R (measurable_ξExtend'_eval fallback) t₂ m₂
    have hy_m : Measurable yPast := continuous_inner.measurable.comp
      ((measurable_midIter P O G₀ α K R (measurable_ξExtend'_eval fallback) t₁ m₁).prodMk
        (measurable_gradNoise P O G₀ α K R (measurable_ξExtend'_eval fallback) t₁ m₁))
    exact hy_m.smul hz_m
  have hW_mem : MemLp W 2 νS := by
    rw [memLp_map_measure_iff hW_meas.aestronglyMeasurable hMeasS.aemeasurable]
    refine ((memLp_inner_midIter_gradNoise (P := P) (O := O) (G₀ := G₀) (α := α) (K := K)
      (R := R) hσ hMeas hIndep hLaw t₁ m₁).norm.const_mul
      (Real.sqrt 2 * P.domRadius)).mono'
      (hW_meas.comp hMeasS).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, W]
    rw [norm_smul, ← hy₁ ω, ← hmid₂ ω, Real.norm_eq_abs, mul_comm (Real.sqrt 2 * P.domRadius)]
    exact mul_le_mul_of_nonneg_left (P.norm_le_sqrt_two_mul_domRadius
      (midIter_mem_domZ P O G₀ α K R _ t₂ m₂)) (abs_nonneg _)
  have hzero := past_fresh_integral_inner_eq_zero' (S := S) (q₀ := (t₂, m₂, true))
    (Finset.notMem_erase _ _) hσ hMeas hIndep hLaw
    zPast (measurable_midIter P O G₀ α K R (measurable_ξExtend'_eval fallback) t₂ m₂)
    (fun _ ↦ midIter_mem_domZ P O G₀ α K R _ t₂ m₂) W hW_mem
  rw [← hzero]
  refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂μ) (funext fun ω ↦ ?_)
  have hgn₂ : gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂ =
      P.gradOp (zPast (pastξ ω)) - O.eval (zPast (pastξ ω)) (ξ (t₂, m₂, true) ω) := by
    rw [gradNoise_def, extGrad_def, hmid₂ ω]
  rw [hy₁ ω, hmid₂ ω, hgn₂]
  dsimp only [W, pastξ]
  rw [real_inner_smul_left]

/-- Second-moment bound for the martingale sum `∑ t < T, ∑ m, ⟪midIter t m, gradNoise t m⟫`:
`∫ ω, (∑ t < T, ∑ m, ⟪midIter t m, gradNoise t m⟫) ^ 2 ∂μ ≤ 2 * D^2 * T * M * σ^2`. -/
theorem integral_sq_sum_inner_midIter_gradNoise_le
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    ∫ ω, (∑ t ∈ Finset.range T, ∑ m : Fin M,
      inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) ^ 2 ∂μ ≤
      2 * P.domRadius ^ 2 * (T * M : ℝ) * σ ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    let s : Finset (ℕ × Fin M) := Finset.range T ×ˢ (Finset.univ : Finset (Fin M))
    let g : ℕ × Fin M → Ω → ℝ := fun p ω ↦
      inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2)
    have hmem : ∀ p, MemLp (g p) 2 μ := fun p ↦
      memLp_inner_midIter_gradNoise hσ hMeas hIndep hLaw p.1 p.2
    have hint : ∀ p ∈ s, ∀ q ∈ s, Integrable (fun ω ↦ inner ℝ (g p ω) (g q ω)) μ := by
      intro p _ q _
      have hp_sq := (memLp_two_iff_integrable_sq_norm (hmem p).aestronglyMeasurable).1 (hmem p)
      have hq_sq := (memLp_two_iff_integrable_sq_norm (hmem q).aestronglyMeasurable).1 (hmem q)
      have hmeas_pq : Measurable (fun ω ↦ inner ℝ (g p ω) (g q ω)) := by
        simp_rw [RCLike.inner_apply, conj_trivial]
        exact ((continuous_inner (E := WithLp 2 (X × Y))).measurable.comp
          ((measurable_midIter P O G₀ α K R hMeas q.1 q.2).prodMk
            (measurable_gradNoise P O G₀ α K R hMeas q.1 q.2))).mul
          ((continuous_inner (E := WithLp 2 (X × Y))).measurable.comp
            ((measurable_midIter P O G₀ α K R hMeas p.1 p.2).prodMk
              (measurable_gradNoise P O G₀ α K R hMeas p.1 p.2)))
      refine ((hp_sq.const_mul (1 / 2 : ℝ)).add (hq_sq.const_mul (1 / 2 : ℝ))).mono'
        hmeas_pq.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_mul, Pi.add_apply,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |g q ω|]
      nlinarith [sq_nonneg (|g p ω| - |g q ω|), sq_abs (g p ω), sq_abs (g q ω)]
    have horth : Set.Pairwise ↑s fun p q ↦ ∫ ω, inner ℝ (g p ω) (g q ω) ∂μ = 0 := by
      intro p _ q _ hpq
      simp_rw [RCLike.inner_apply, conj_trivial]
      rcases le_total p.1 q.1 with ht | ht
      · simp_rw [mul_comm (g q _)]
        exact integral_inner_midIter_gradNoise_mul_eq_zero_of_le hσ hMeas hIndep hLaw ht hpq
      · exact integral_inner_midIter_gradNoise_mul_eq_zero_of_le hσ hMeas hIndep hLaw ht hpq.symm
    have hnorm_eq : (fun ω ↦ (∑ t ∈ Finset.range T, ∑ m : Fin M,
          inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
            (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) ^ 2) =
        fun ω ↦ ‖∑ p ∈ s, g p ω‖ ^ 2 := funext fun ω ↦ by
      rw [← Finset.sum_product', Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq, TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hint horth]
    have hterm : ∀ p ∈ s, ∫ ω, ‖g p ω‖ ^ 2 ∂μ ≤ 2 * P.domRadius ^ 2 * σ ^ 2 := fun p _ ↦ by
      have hp_sq := (memLp_two_iff_integrable_sq_norm (hmem p).aestronglyMeasurable).1 (hmem p)
      have hgn_mem := memLp_gradNoise (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
        hσ hMeas hIndep hLaw p.1 p.2
      have hgn_sq := (memLp_two_iff_integrable_sq_norm hgn_mem.aestronglyMeasurable).1 hgn_mem
      have hpt : ∀ ω, ‖g p ω‖ ^ 2 ≤
          (2 * P.domRadius ^ 2) * ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 :=
        fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hcs := pow_le_pow_left₀ (abs_nonneg _)
          (abs_real_inner_le_norm (midIter P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2)
            (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2)) 2
        have hnr : ‖midIter P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 ≤ 2 * P.domRadius ^ 2 := by
          have := P.half_norm_sq_le_domZ (midIter_mem_domZ P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2)
          linarith
        rw [mul_pow] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right hnr (sq_nonneg _))
      calc ∫ ω, ‖g p ω‖ ^ 2 ∂μ
          ≤ ∫ ω, (2 * P.domRadius ^ 2) *
              ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 ∂μ :=
            integral_mono hp_sq (hgn_sq.const_mul _) hpt
        _ = (2 * P.domRadius ^ 2) *
              ∫ ω, ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 ∂μ :=
            integral_const_mul _ _
        _ ≤ (2 * P.domRadius ^ 2) * σ ^ 2 := mul_le_mul_of_nonneg_left
            (integral_norm_sq_gradNoise_le hσ hMeas hIndep hLaw p.1 p.2) (by positivity)
        _ = 2 * P.domRadius ^ 2 * σ ^ 2 := by ring
    calc ∑ p ∈ s, ∫ ω, ‖g p ω‖ ^ 2 ∂μ
        ≤ ∑ _p ∈ s, 2 * P.domRadius ^ 2 * σ ^ 2 := Finset.sum_le_sum hterm
      _ = 2 * P.domRadius ^ 2 * (T * M : ℝ) * σ ^ 2 := by
          simp [s, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
          ring

/-- Set-integral Cauchy-Schwarz bound for the zero-mean martingale sum on any measurable event
`E`: `∫ ω in E, ∑ t, ∑ m, ⟪midIter t m, gradNoise t m⟫ ∂μ ≤ √(μ.real Eᶜ) * √2 * σ * D * √(T M)`.
-/
theorem setIntegral_sum_inner_midIter_gradNoise_le
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {E : Set Ω} (hE : MeasurableSet E) :
    ∫ ω in E, (∑ t ∈ Finset.range T, ∑ m : Fin M,
      inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) ∂μ ≤
      Real.sqrt (μ.real Eᶜ) * (Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
    let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
      inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)
    have hS_mem : MemLp S 2 μ := memLp_finsetSum (Finset.range T) fun t _ ↦
      memLp_finsetSum Finset.univ fun m _ ↦
        memLp_inner_midIter_gradNoise hσ hMeas hIndep hLaw t m
    have hS_int : Integrable S μ := hS_mem.integrable one_le_two
    have hS_zero : ∫ ω, S ω ∂μ = 0 := by
      dsimp only [S]
      rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun m _ ↦
        (memLp_inner_midIter_gradNoise hσ hMeas hIndep hLaw t m).integrable one_le_two]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [integral_finsetSum _ fun m _ ↦
        (memLp_inner_midIter_gradNoise hσ hMeas hIndep hLaw t m).integrable one_le_two]
      exact Finset.sum_eq_zero fun m _ ↦
        integral_inner_midIter_zero_gradNoise_eq_zero hσ hMeas hIndep hLaw t m
    have hadd := integral_add_compl hE hS_int
    change ∫ ω in E, S ω ∂μ + ∫ ω in Eᶜ, S ω ∂μ = ∫ ω, S ω ∂μ at hadd
    have hE_eq : ∫ ω in E, S ω ∂μ = - ∫ ω in Eᶜ, S ω ∂μ := by linarith
    have hE_le : ∫ ω in E, S ω ∂μ ≤ ∫ ω in Eᶜ, |S ω| ∂μ := by
      rw [hE_eq]
      calc - ∫ ω in Eᶜ, S ω ∂μ
          ≤ ‖- ∫ ω in Eᶜ, S ω ∂μ‖ := le_abs_self _
        _ = ‖∫ ω in Eᶜ, S ω ∂μ‖ := norm_neg _
        _ ≤ ∫ ω in Eᶜ, ‖S ω‖ ∂μ := norm_integral_le_integral_norm _
    let ν : Measure Ω := μ.restrict Eᶜ
    have hν_univ : ν.real Set.univ = μ.real Eᶜ := by
      simp [ν, Measure.real, Measure.restrict_apply MeasurableSet.univ]
    have hL2_nu : (∫ ω, |S ω| ∂ν) ^ 2 ≤ μ.real Eᶜ * ∫ ω, S ω ^ 2 ∂μ := by
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Eᶜ)) with h0 | hpos
      · have hzero : μ Eᶜ = 0 := ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right
          (measure_ne_top μ Eᶜ)
        have hν0 : ν = 0 := Measure.restrict_eq_zero.mpr hzero
        simp [hν0, ← h0]
      · have hν_pos : 0 < ν.real Set.univ := by rwa [hν_univ]
        have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) μ := by
          simpa only [Real.norm_eq_abs, sq_abs] using
            (memLp_two_iff_integrable_sq_norm hS_mem.aestronglyMeasurable).1 hS_mem
        have hS_abs_ν : Integrable (fun ω ↦ |S ω|) ν := hS_int.abs.restrict
        have hS_sq_ν : Integrable (fun ω ↦ S ω ^ 2) ν := hS_sq_int.restrict
        set a : ℝ := ν.real Set.univ
        set c : ℝ := ∫ ω, |S ω| ∂ν
        set q : ℝ := ∫ ω, S ω ^ 2 ∂ν
        have hvar_nn : 0 ≤ ∫ ω, (a * |S ω| - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
        have hlin1 : Integrable (fun ω ↦ a ^ 2 * S ω ^ 2 - 2 * a * c * |S ω|) ν :=
          (hS_sq_ν.const_mul (a ^ 2)).sub (hS_abs_ν.const_mul (2 * a * c))
        have hexp : (fun ω ↦ (a * |S ω| - c) ^ 2) =
            fun ω ↦ a ^ 2 * S ω ^ 2 - 2 * a * c * |S ω| + c ^ 2 := funext fun ω ↦ by
          rw [sub_sq, mul_pow, sq_abs]; ring
        rw [hexp, integral_add hlin1 (integrable_const (c ^ 2)),
          integral_sub (hS_sq_ν.const_mul _) (hS_abs_ν.const_mul _),
          integral_const_mul, integral_const_mul, integral_const] at hvar_nn
        change 0 ≤ a ^ 2 * q - 2 * a * c * c + a * c ^ 2 at hvar_nn
        have hfact : 0 ≤ a * (a * q - c ^ 2) := by linarith
        have hcq : c ^ 2 ≤ a * q := by nlinarith
        have hq_le : q ≤ ∫ ω, S ω ^ 2 ∂μ :=
          setIntegral_le_integral hS_sq_int (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
        rw [hν_univ] at hcq
        exact hcq.trans (mul_le_mul_of_nonneg_left hq_le (measureReal_nonneg))
    have hS_sq_le := integral_sq_sum_inner_midIter_gradNoise_le (P := P) (O := O) (G₀ := G₀)
      (α := α) (K := K) (R := R) hσ T hMeas hIndep hLaw
    have hsq_final : (∫ ω in Eᶜ, |S ω| ∂μ) ^ 2 ≤
        (Real.sqrt (μ.real Eᶜ) * (Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M))) ^ 2 := by
      calc (∫ ω in Eᶜ, |S ω| ∂μ) ^ 2
          ≤ μ.real Eᶜ * ∫ ω, S ω ^ 2 ∂μ := hL2_nu
        _ ≤ μ.real Eᶜ * (2 * P.domRadius ^ 2 * (T * M : ℝ) * σ ^ 2) :=
            mul_le_mul_of_nonneg_left hS_sq_le measureReal_nonneg
        _ = (Real.sqrt (μ.real Eᶜ) * (Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
            ring
    have hrhs_nn :
        0 ≤ Real.sqrt (μ.real Eᶜ) * (Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M)) :=
      by have := P.domRadius_pos; positivity
    exact hE_le.trans (abs_le_of_sq_le_sq' hsq_final hrhs_nn).2

end MartingaleSecondMoment

section EventAndIntegrabilityBounds

variable [BorelSpace X] [BorelSpace Y]

/-- Bochner integrability of the martingale sum `∑ t < T, ∑ m, ⟪midIter t m, gradNoise t m⟫`. -/
theorem integrable_sum_inner_midIter_gradNoise {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
      inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) μ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    exact integrable_finsetSum (Finset.range T) fun t _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
      (memLp_inner_midIter_gradNoise hσ hMeas hIndep hLaw t m).integrable one_le_two

/-- Set-integral norm bound for the martingale gradient-noise sum on any event `E`:
`∫ ω in E, ‖∑ t < T, ∑ m, gradNoise t m‖ ∂μ ≤ σ * √(T * M)`. -/
theorem integral_norm_sum_gradNoise_set_le {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (E : Set Ω) :
    ∫ ω in E, ‖∑ t ∈ Finset.range T, ∑ m : Fin M,
      gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ∂μ ≤ σ * Real.sqrt (T * M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    have hsum_int : Integrable (fun ω ↦ ‖∑ t ∈ Finset.range T, ∑ m : Fin M,
        gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖) μ :=
      (integrable_finsetSum (Finset.range T) fun t _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
        integrable_gradNoise hσ hMeas hIndep hLaw t m).norm
    exact (setIntegral_le_integral hsum_int
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
      (integral_norm_sum_gradNoise_le hσ T hMeas hIndep hLaw)

/-- Bochner integrability of the worker cumulative gradient norm
`√(∑ t < T, (‖extGrad t m‖^2 + ‖midGrad t m‖^2))` under `O.HasBoundedVariance σ` and a uniform
`gradOp` bound on `P.domZ`. -/
theorem integrable_sqrt_sum_grad_norm_sq (hG₀ : 0 < G₀) (hα : 0 < α)
    {G_inf σ : ℝ} (hσ : O.HasBoundedVariance σ) (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_inf)
    (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (m : Fin M) :
    Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
      (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2))) μ := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, m, false)).isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
    (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2))
  have hf_meas : Measurable f := (Finset.measurable_sum (Finset.range T) fun t _ ↦
    ((measurable_extGrad P O G₀ α K R hMeas t m).norm.pow_const 2).add
      ((measurable_midGrad P O G₀ α K R hMeas t m).norm.pow_const 2)).sqrt
  have hsq_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
    have hnorm_sq : (fun ω ↦ ‖f ω‖ ^ 2) = fun ω ↦ ∑ t ∈ Finset.range T,
        (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
          ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) := funext fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    rw [hnorm_sq]
    refine integrable_finsetSum (Finset.range T) fun t _ ↦ Integrable.add ?_ ?_
    · have hgn := memLp_gradNoise (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
        hσ hMeas hIndep hLaw t m
      have hgn_sq := (memLp_two_iff_integrable_sq_norm hgn.aestronglyMeasurable).1 hgn
      refine ((integrable_const (2 * G_inf ^ 2)).add (hgn_sq.const_mul 2)).mono'
        ((measurable_extGrad P O G₀ α K R hMeas t m).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hdec : extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m =
          P.gradOp (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m) -
            gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m := by
        rw [gradNoise_def]; abel
      have htri : ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤
          G_inf + ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ := by
        rw [hdec]
        exact (norm_sub_le _ _).trans (add_le_add
          (hGradOp _ (midIter_mem_domZ P O G₀ α K R _ t m)) le_rfl)
      have hle : ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ≤
          2 * G_inf ^ 2 + 2 * ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 := by
        nlinarith [norm_nonneg (extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m),
          norm_nonneg (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m),
          sq_nonneg (G_inf - ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖)]
      simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)] using hle
    · have hmn := memLp_midGradNoise' (P := P) (O := O) (K := K) (R := R)
        hG₀ hα hσ hMeas hIndep hLaw t m
      have hmn_sq := (memLp_two_iff_integrable_sq_norm hmn.aestronglyMeasurable).1 hmn
      refine ((integrable_const (2 * G_inf ^ 2)).add (hmn_sq.const_mul 2)).mono'
        ((measurable_midGrad P O G₀ α K R hMeas t m).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hdec : midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m =
          P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
            (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
              midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) := by abel
      have htri : ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤
          G_inf + ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
            midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ := by
        calc ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖
            = ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
                (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
                  midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ := by rw [← hdec]
          _ ≤ ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ +
                ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
                  midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ := norm_sub_le _ _
          _ ≤ G_inf + ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
                midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ :=
              add_le_add (hGradOp _ (syncAnchor_mem_domZ P O hG₀ hα K R _ t m)) le_rfl
      have hle : ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ≤
          2 * G_inf ^ 2 + 2 * ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
            midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 := by
        nlinarith [norm_nonneg (midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m),
          norm_nonneg (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
            midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m),
          sq_nonneg (G_inf - ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
            midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖)]
      simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)] using hle
  exact ((memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).mpr hsq_int).integrable
    one_le_two

/-- Event-restricted bound on the worker sum of cumulative gradient norms via `cumGradNorm`:
`∫ ω in E, ∑ m, √(∑ t < T, (‖extGrad‖^2 + ‖midGrad‖^2)) ∂μ ≤ M * cumGradNorm ... m₀`. -/
theorem setIntegral_sum_sqrt_grad_le_cumGradNorm (hG₀ : 0 < G₀) (hα : 0 < α)
    {G_inf σ : ℝ} (hσ : O.HasBoundedVariance σ) (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_inf)
    (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (m₀ : Fin M) (E : Set Ω) :
    ∫ ω in E, ∑ m : Fin M, Real.sqrt (∑ t ∈ Finset.range T,
      (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)) ∂μ ≤
      (M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ m₀ := by
  have hInt : ∀ m : Fin M, Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
      (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2))) μ := fun m ↦
    integrable_sqrt_sum_grad_norm_sq hG₀ hα hσ hGradOp T hMeas hIndep hLaw m
  have hsum_int : Integrable (fun ω ↦ ∑ m : Fin M, Real.sqrt (∑ t ∈ Finset.range T,
      (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2))) μ :=
    integrable_finsetSum Finset.univ fun m _ ↦ hInt m
  have hset := setIntegral_le_integral (s := E) hsum_int
    (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  rw [integral_finsetSum Finset.univ fun m _ ↦ hInt m] at hset
  refine hset.trans_eq ?_
  calc ∑ m : Fin M, ∫ ω, Real.sqrt (∑ t ∈ Finset.range T,
        (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
          ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)) ∂μ
      = ∑ m : Fin M, cumGradNorm P O G₀ α K R T μ ξ m :=
          Finset.sum_congr rfl fun m _ ↦ (cumGradNorm_def P O G₀ α K R T μ ξ m).symm
    _ = ∑ _m : Fin M, cumGradNorm P O G₀ α K R T μ ξ m₀ :=
          Finset.sum_congr rfl fun m _ ↦ cumGradNorm_eq T hIndep hLaw m m₀
    _ = (M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ m₀ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

end EventAndIntegrabilityBounds

end RepairedNoiseAndMartingales

end Papers.arxiv_2106_10022
