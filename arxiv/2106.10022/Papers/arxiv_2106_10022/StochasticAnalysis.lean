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
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Moments.SampleMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Stochastic Expectation, Martingale Orthogonality, and Symmetry Analysis for LocalAdaSEG

Formalizes the probabilistic and martingale-difference estimates for `LocalAdaSEG` from Luofeng
Liao, Li Shen, Jia Duan, Mladen Kolar, and Dacheng Tao, *"Local AdaGrad-Type Algorithm for
Stochastic Convex-Concave Optimization"* (`arXiv:2106.10022v2`), under standard Lean axioms.

## Main declarations
- `memLp_gradNoise`, `integral_gradNoise_eq_zero`,
  `integral_inner_midIter_gradNoise_eq_zero`, `integral_inner_gradNoise_eq_zero`,
  `integral_norm_sq_gradNoise_le`, and `integral_norm_sq_smoothDualNoise_le`: conditional
  unbiasedness, martingale orthogonality, and variance bounds via product-coordinate independence.
- `integral_norm_sq_sum_gradNoise_le`, `integrable_sSup_termI`, and `integral_sSup_termI_le`:
  Step 2 bound on `𝔼[sup_z I(z)]`.
- `integrable_smoothNoiseTerm` and `integral_smoothNoiseTerm_le`: Step d bound on `𝔼[V]`.
- `cumGradNorm_nonneg`, `cumGradNorm_eq`, `cumGradNorm_le_sqrt_two`,
  `integral_sqrt_sum_gradProxySq_le_cumGradNorm`, and `integral_termA_sum_le`: worker symmetry,
  trivial bound, and Step a bound on `𝔼[𝒜]`.

## Source correspondence
Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):
- Section 3.3 (`\eqref{eq:defcVmT}`, Remark `\label{remark-linear-speedup}`): `cumGradNorm_nonneg`,
  `cumGradNorm_eq`, `cumGradNorm_le_sqrt_two`.
- Appendix C.1 (`\label{sec:proof:thmnonsmooth}`, Step 2): `integral_norm_sq_sum_gradNoise_le`,
  `integrable_sSup_termI`, `integral_sSup_termI_le`.
- Appendix C.2 (`\label{sec:proof:thmsmooth}`, Step a and Step d `\eqref{eq:boundVend}`):
  `integral_termA_sum_le`, `integrable_smoothNoiseTerm`, `integral_smoothNoiseTerm_le`.

## Formalization Notes
None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2106_10022

section StochasticAnalysis

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α : ℝ} {K R M : ℕ}

section StepCoordinates

private def pastMidCoords (M t : ℕ) (m : Fin M) : Finset (ℕ × Fin M × Bool) :=
  (Finset.range (t + 1) ×ˢ
    ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool))).erase (t, m, true)

private def pastSyncCoords (M t : ℕ) : Finset (ℕ × Fin M × Bool) :=
  Finset.range t ×ˢ ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool))

private def horizonCoords (M T : ℕ) : Finset (ℕ × Fin M × Bool) :=
  Finset.range T ×ˢ ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool))

private lemma mem_pastMidCoords_iff {M t : ℕ} {m : Fin M} {q : ℕ × Fin M × Bool} :
    q ∈ pastMidCoords M t m ↔ q ≠ (t, m, true) ∧ q.1 < t + 1 := by
  simp [pastMidCoords, Finset.mem_erase, Finset.mem_product, Finset.mem_range]

private lemma mem_pastSyncCoords_iff {M t : ℕ} {q : ℕ × Fin M × Bool} :
    q ∈ pastSyncCoords M t ↔ q.1 < t := by
  simp [pastSyncCoords, Finset.mem_product, Finset.mem_range]

private lemma mem_horizonCoords_iff {M T : ℕ} {q : ℕ × Fin M × Bool} :
    q ∈ horizonCoords M T ↔ q.1 < T := by
  simp [horizonCoords, Finset.mem_product, Finset.mem_range]

private noncomputable def ξExtend {S : Finset (ℕ × Fin M × Bool)}
    (x : ↥S → Ξ) (fallback : Ξ) : ℕ × Fin M × Bool → Ξ :=
  fun q ↦ if h : q ∈ S then x ⟨q, h⟩ else fallback

omit [MeasurableSpace Ξ] in
private lemma ξExtend_self {S : Finset (ℕ × Fin M × Bool)} (ξ : ℕ × Fin M × Bool → Ξ)
    (fallback : Ξ) {q : ℕ × Fin M × Bool} (hq : q ∈ S) :
    ξExtend (fun i : ↥S ↦ ξ i.1) fallback q = ξ q := by
  simp [ξExtend, hq]

private lemma measurable_ξExtend_eval {S : Finset (ℕ × Fin M × Bool)}
    (fallback : Ξ) (q : ℕ × Fin M × Bool) :
    Measurable (fun x : ↥S → Ξ ↦ ξExtend x fallback q) := by
  by_cases hq : q ∈ S <;> simp only [ξExtend, hq, ↓reduceDIte]
  · exact measurable_pi_apply (⟨q, hq⟩ : ↥S)
  · exact measurable_const

private lemma syncAnchor_eq_ξExtend (t : ℕ) (m : Fin M) (ξ : ℕ × Fin M × Bool → Ξ)
    (fallback : Ξ) :
    syncAnchor P O G₀ α K R ξ t m =
      syncAnchor P O G₀ α K R
        (ξExtend (fun i : ↥(pastSyncCoords M t) ↦ ξ i.1) fallback) t m :=
  syncAnchor_congr fun _ hτ _ _ ↦
    (ξExtend_self ξ fallback (mem_pastSyncCoords_iff.mpr hτ)).symm

private lemma midIter_eq_ξExtend (t : ℕ) (m : Fin M) (ξ : ℕ × Fin M × Bool → Ξ)
    (fallback : Ξ) :
    midIter P O G₀ α K R ξ t m =
      midIter P O G₀ α K R
        (ξExtend (fun i : ↥(pastMidCoords M t m) ↦ ξ i.1) fallback) t m :=
  midIter_congr (fun _ hτ _ _ ↦ (ξExtend_self ξ fallback
      (mem_pastMidCoords_iff.mpr ⟨(fun h ↦ by cases h; omega), Nat.lt_succ_of_lt hτ⟩)).symm)
    (ξExtend_self ξ fallback
      (mem_pastMidCoords_iff.mpr ⟨(fun h ↦ by cases h), Nat.lt_succ_self t⟩)).symm

private lemma gradNoise_eq_ξExtend_of_ne {t₁ t₂ : ℕ} {m₁ m₂ : Fin M}
    (ht : t₁ ≤ t₂) (hne : (t₁, m₁) ≠ (t₂, m₂)) (ξ : ℕ × Fin M × Bool → Ξ) (fallback : Ξ) :
    gradNoise P O G₀ α K R ξ t₁ m₁ =
      gradNoise P O G₀ α K R
        (ξExtend (fun i : ↥(pastMidCoords M t₂ m₂) ↦ ξ i.1) fallback) t₁ m₁ :=
  gradNoise_congr (fun _ _ _ _ ↦ (ξExtend_self ξ fallback
      (mem_pastMidCoords_iff.mpr ⟨(fun h ↦ by cases h; omega), by omega⟩)).symm)
    (ξExtend_self ξ fallback
      (mem_pastMidCoords_iff.mpr ⟨(fun h ↦ by cases h), by omega⟩)).symm
    (ξExtend_self ξ fallback
      (mem_pastMidCoords_iff.mpr ⟨(fun h ↦ hne (by cases h; rfl)), by omega⟩)).symm

private lemma ae_eval_norm_le_finset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    {G : ℝ} (hG : O.IsBounded G) (S : Finset (ℕ × Fin M × Bool)) :
    ∀ᵐ ω ∂μ, ∀ q ∈ S, ∀ z ∈ P.domZ, ‖O.eval z (ξ q ω)‖ ≤ G := by
  obtain ⟨_, hG_ae⟩ := (O.isBounded_iff G).mp hG
  refine (ae_ball_iff S.countable_toSet).mpr fun q _ ↦
    ae_of_ae_map (hLaw q).aemeasurable (by rw [(hLaw q).map_eq]; exact hG_ae)

private lemma ae_grad_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hG₀ : 0 < G₀) (hα : 0 < α)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {G : ℝ} (hG : O.IsBounded G) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G := by
  filter_upwards [ae_eval_norm_le_finset hLaw hG (horizonCoords M T)] with ω hω t ht m
  refine ⟨?_, ?_⟩
  · simpa [midGrad_def] using hω (t, m, false) (mem_horizonCoords_iff.mpr ht) _
      (syncAnchor_mem_domZ P O hG₀ hα K R _ t m)
  · simpa [extGrad_def] using hω (t, m, true) (mem_horizonCoords_iff.mpr ht) _
      (midIter_mem_domZ P O G₀ α K R _ t m)

private lemma ae_sum_grad_norm_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hG₀ : 0 < G₀) (hα : 0 < α)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {G : ℝ} (hG : O.IsBounded G) (T : ℕ) (m : Fin M) :
    ∀ᵐ ω ∂μ, Real.sqrt (∑ t ∈ Finset.range T,
        (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
          ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)) ≤ G * Real.sqrt (2 * T) := by
  obtain ⟨hG_pos, _⟩ := (O.isBounded_iff G).mp hG
  filter_upwards [ae_grad_norm_le (K := K) (R := R) hG₀ hα hLaw hG T] with ω hω
  have hsum : ∑ t ∈ Finset.range T,
      (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) ≤ 2 * (T : ℝ) * G ^ 2 :=
    (Finset.sum_le_sum fun t ht ↦ by
      obtain ⟨hm, he⟩ := hω t (Finset.mem_range.mp ht) m
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) he 2)
        (pow_le_pow_left₀ (norm_nonneg _) hm 2)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
    rw [mul_comm (2 * (T : ℝ)) (G ^ 2), Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG_pos.le]

end StepCoordinates

section FubiniIndependence

variable [BorelSpace X] [BorelSpace Y]

omit [BorelSpace X] [BorelSpace Y] in
private lemma hasLaw_past_prod {S : Finset (ℕ × Fin M × Bool)} {q₀ : ℕ × Fin M × Bool}
    (hq₀ : q₀ ∉ S) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q))
    (hIndep : iIndepFun ξ μ) (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    HasLaw (fun ω ↦ ((fun i : ↥S ↦ ξ i.1 ω), ξ q₀ ω))
      ((μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω)).prod O.law) μ := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw q₀).isProbabilityMeasure
  have hDisj : Disjoint (S : Set (ℕ × Fin M × Bool)) {q₀} :=
    Set.disjoint_singleton_right.mpr hq₀
  have hSet : IndepFun (fun ω (i : ↥(S : Set (ℕ × Fin M × Bool))) ↦ ξ i.1 ω)
      (fun ω (j : ↥({q₀} : Set (ℕ × Fin M × Bool))) ↦ ξ j.1 ω) μ :=
    hIndep.indepFun_set (S : Set _) {q₀} hDisj hMeas
  have hInd : IndepFun (fun ω (i : ↥S) ↦ ξ i.1 ω) (ξ q₀) μ := by
    simpa [Function.comp_def] using
      hSet.comp measurable_id (measurable_pi_apply ⟨q₀, Set.mem_singleton q₀⟩)
  have hMeasS : Measurable (fun ω (i : ↥S) ↦ ξ i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ hMeas i.1
  exact hInd.hasLaw_prod (hasLaw_map hMeasS.aemeasurable) (hLaw q₀)

private lemma past_fresh_prod_bundle {S : Finset (ℕ × Fin M × Bool)} {q₀ : ℕ × Fin M × Bool}
    {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    (zS : (↥S → Ξ) → WithLp 2 (X × Y)) (hzS_meas : Measurable zS)
    (hzS_mem : ∀ x, zS x ∈ P.domZ) :
    let νS : Measure (↥S → Ξ) := μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω)
    let Δ : (↥S → Ξ) × Ξ → WithLp 2 (X × Y) := fun p ↦ P.gradOp (zS p.1) - O.eval (zS p.1) p.2
    Measurable Δ ∧ Integrable (fun p ↦ ‖Δ p‖ ^ 2) (νS.prod O.law) ∧
      Integrable Δ (νS.prod O.law) := by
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
    refine Integrable.of_bound hsm.aestronglyMeasurable (σ ^ 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa [Δ, Real.norm_of_nonneg (sq_nonneg _)] using (hσ_bd (zS x) (hzS_mem x)).2
  exact ⟨hΔ_meas, hsq_int,
    ((memLp_two_iff_integrable_sq_norm hΔ_meas.aestronglyMeasurable).mpr hsq_int).integrable
      one_le_two⟩

private lemma past_fresh_memLp {S : Finset (ℕ × Fin M × Bool)} {q₀ : ℕ × Fin M × Bool}
    (hq₀ : q₀ ∉ S) {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (zS : (↥S → Ξ) → WithLp 2 (X × Y))
    (hzS_meas : Measurable zS) (hzS_mem : ∀ x, zS x ∈ P.domZ) :
    MemLp (fun ω ↦ P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
      O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω)) 2 μ := by
  obtain ⟨hΔ_meas, hsq_int, _⟩ :=
    past_fresh_prod_bundle (q₀ := q₀) hσ hMeas hLaw zS hzS_meas hzS_mem
  exact (hasLaw_past_prod hq₀ hMeas hIndep hLaw).memLp_fun_comp
    ((memLp_two_iff_integrable_sq_norm hΔ_meas.aestronglyMeasurable).mpr hsq_int)

private lemma past_fresh_integral_eq_zero {S : Finset (ℕ × Fin M × Bool)}
    {q₀ : ℕ × Fin M × Bool} (hq₀ : q₀ ∉ S) {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (zS : (↥S → Ξ) → WithLp 2 (X × Y))
    (hzS_meas : Measurable zS) (hzS_mem : ∀ x, zS x ∈ P.domZ) :
    ∫ ω, (P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
      O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω)) ∂μ = 0 := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw q₀).isProbabilityMeasure
  have hMeasS : Measurable (fun ω (i : ↥S) ↦ ξ i.1 ω) := measurable_pi_iff.mpr fun i ↦ hMeas i.1
  have : IsProbabilityMeasure (μ.map (fun ω (i : ↥S) ↦ ξ i.1 ω)) :=
    (Measure.isProbabilityMeasure_map_iff hMeasS.aemeasurable).mpr ‹_›
  obtain ⟨hΔ_meas, _, hInt⟩ :=
    past_fresh_prod_bundle (q₀ := q₀) hσ hMeas hLaw zS hzS_meas hzS_mem
  rw [show (fun ω ↦ P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
        O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω)) =
      (fun p : (↥S → Ξ) × Ξ ↦ P.gradOp (zS p.1) - O.eval (zS p.1) p.2) ∘
        (fun ω ↦ ((fun i : ↥S ↦ ξ i.1 ω), ξ q₀ ω)) from rfl,
    (hasLaw_past_prod hq₀ hMeas hIndep hLaw).integral_comp hΔ_meas.aestronglyMeasurable,
    integral_prod _ hInt]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_sub (integrable_const (P.gradOp (zS x))) (O.eval_integrable (zS x) (hzS_mem x)),
    integral_const, O.eval_unbiased (zS x) (hzS_mem x)]
  simp

private lemma past_fresh_integral_norm_sq_le {S : Finset (ℕ × Fin M × Bool)}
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
  obtain ⟨hΔ_meas, hsq_int, _⟩ :=
    past_fresh_prod_bundle (q₀ := q₀) hσ hMeas hLaw zS hzS_meas hzS_mem
  rw [show (fun ω ↦ ‖P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
        O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω)‖ ^ 2) =
      (fun p : (↥S → Ξ) × Ξ ↦ ‖P.gradOp (zS p.1) - O.eval (zS p.1) p.2‖ ^ 2) ∘
        (fun ω ↦ ((fun i : ↥S ↦ ξ i.1 ω), ξ q₀ ω)) from rfl,
    (hasLaw_past_prod hq₀ hMeas hIndep hLaw).integral_comp
      (hΔ_meas.norm.pow_const 2).aestronglyMeasurable,
    integral_prod _ hsq_int]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _) (integrable_const (σ ^ 2))
    (Filter.Eventually.of_forall fun x ↦ (hσ_bd (zS x) (hzS_mem x)).2)).trans_eq (by simp)

private lemma past_fresh_integral_inner_eq_zero {S : Finset (ℕ × Fin M × Bool)}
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
  obtain ⟨hΔ_meas, hsq_int, _⟩ :=
    past_fresh_prod_bundle (q₀ := q₀) hσ hMeas hLaw zS hzS_meas hzS_mem
  let Δ : (↥S → Ξ) × Ξ → WithLp 2 (X × Y) := fun p ↦ P.gradOp (zS p.1) - O.eval (zS p.1) p.2
  let φ : (↥S → Ξ) × Ξ → ℝ := fun p ↦ inner ℝ (W p.1) (Δ p)
  have hφ_aesm : AEStronglyMeasurable φ (νS.prod O.law) :=
    continuous_inner.comp_aestronglyMeasurable
      (hW.aestronglyMeasurable.comp_fst.prodMk hΔ_meas.aestronglyMeasurable)
  have hW_sq : Integrable (fun x ↦ ‖W x‖ ^ 2) νS :=
    (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  have hφ_int : Integrable φ (νS.prod O.law) := by
    refine (((hW_sq.comp_fst O.law).const_mul (1 / 2 : ℝ)).add
        (hsq_int.const_mul (1 / 2 : ℝ))).mono'
      hφ_aesm (Filter.Eventually.of_forall fun p ↦ ?_)
    have h1 : ‖φ p‖ ≤ ‖W p.1‖ * ‖Δ p‖ := by
      simpa only [Real.norm_eq_abs, φ] using abs_real_inner_le_norm (W p.1) (Δ p)
    have h2 : ‖W p.1‖ * ‖Δ p‖ ≤ (1 / 2 : ℝ) * ‖W p.1‖ ^ 2 + (1 / 2 : ℝ) * ‖Δ p‖ ^ 2 := by
      nlinarith [sq_nonneg (‖W p.1‖ - ‖Δ p‖)]
    exact h1.trans h2
  rw [show (fun ω ↦ inner ℝ (W (fun i : ↥S ↦ ξ i.1 ω))
        (P.gradOp (zS (fun i : ↥S ↦ ξ i.1 ω)) -
          O.eval (zS (fun i : ↥S ↦ ξ i.1 ω)) (ξ q₀ ω))) =
      φ ∘ (fun ω ↦ ((fun i : ↥S ↦ ξ i.1 ω), ξ q₀ ω)) from rfl,
    (hasLaw_past_prod hq₀ hMeas hIndep hLaw).integral_comp hφ_aesm, integral_prod _ hφ_int]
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
  change ∫ y, (innerSL ℝ (W x)) (Δ (x, y)) ∂O.law = 0
  exact hcomm

private noncomputable def midIterPast (P : ConvexConcaveProblem X Y)
    (O : StochasticGradientOracle P Ξ) (G₀ α : ℝ) (K R M t : ℕ) (m : Fin M) (fallback : Ξ)
    (x : ↥(pastMidCoords M t m) → Ξ) : WithLp 2 (X × Y) :=
  midIter P O G₀ α K R (ξExtend x fallback) t m

omit [BorelSpace X] [BorelSpace Y] in
private lemma midIter_eq_midIterPast (t : ℕ) (m : Fin M) (ξ : ℕ × Fin M × Bool → Ξ)
    (fallback : Ξ) :
    midIter P O G₀ α K R ξ t m =
      midIterPast P O G₀ α K R M t m fallback (fun i : ↥(pastMidCoords M t m) ↦ ξ i.1) :=
  midIter_eq_ξExtend t m ξ fallback

omit [BorelSpace X] [BorelSpace Y] in
private lemma gradNoise_eq_past_fresh {t : ℕ} {m : Fin M} (ξ : ℕ × Fin M × Bool → Ξ)
    (fallback : Ξ) :
    gradNoise P O G₀ α K R ξ t m =
      P.gradOp (midIterPast P O G₀ α K R M t m fallback
        (fun i : ↥(pastMidCoords M t m) ↦ ξ i.1)) -
        O.eval (midIterPast P O G₀ α K R M t m fallback
          (fun i : ↥(pastMidCoords M t m) ↦ ξ i.1)) (ξ (t, m, true)) := by
  rw [gradNoise_def, extGrad_def, ← midIter_eq_midIterPast]

/-- The extragradient martingale noise difference `gradNoise ... t m` lies in `L^2(μ)`. -/
theorem memLp_gradNoise {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    MemLp (fun ω ↦ gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) 2 μ := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProbabilityMeasure O.law)
  simp_rw [gradNoise_eq_past_fresh (fallback := fallback)]
  exact past_fresh_memLp (Finset.notMem_erase _ _) hσ hMeas hIndep hLaw
    (midIterPast P O G₀ α K R M t m fallback)
    (measurable_midIter P O G₀ α K R (measurable_ξExtend_eval fallback) t m)
    (fun _ ↦ midIter_mem_domZ P O G₀ α K R _ t m)

/-- Bochner integrability of `ω ↦ gradNoise ... (fun q ↦ ξ q ω) t m`. -/
theorem integrable_gradNoise {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    Integrable (fun ω ↦ gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) μ := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, m, false)).isProbabilityMeasure
  exact (memLp_gradNoise hσ hMeas hIndep hLaw t m).integrable one_le_two

/-- Unbiasedness in expectation: `∫ ω, gradNoise ... (fun q ↦ ξ q ω) t m ∂μ = 0`. -/
theorem integral_gradNoise_eq_zero {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    ∫ ω, gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m ∂μ = 0 := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProbabilityMeasure O.law)
  simp_rw [gradNoise_eq_past_fresh (fallback := fallback)]
  exact past_fresh_integral_eq_zero (Finset.notMem_erase _ _) hσ hMeas hIndep hLaw
    (midIterPast P O G₀ α K R M t m fallback)
    (measurable_midIter P O G₀ α K R (measurable_ξExtend_eval fallback) t m)
    (fun _ ↦ midIter_mem_domZ P O G₀ α K R _ t m)

/-- Orthogonality of `midIter ... t m - u` and `gradNoise ... t m` in expectation. -/
theorem integral_inner_midIter_gradNoise_eq_zero {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) (u : WithLp 2 (X × Y)) :
    ∫ ω, inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m - u)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) ∂μ = 0 := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (t, m, true)).isProbabilityMeasure
  let fallback : Ξ := Classical.choice (nonempty_of_isProbabilityMeasure O.law)
  let νS : Measure (↥(pastMidCoords M t m) → Ξ) :=
    μ.map (fun ω (i : ↥(pastMidCoords M t m)) ↦ ξ i.1 ω)
  have hMeasS : Measurable (fun ω (i : ↥(pastMidCoords M t m)) ↦ ξ i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ hMeas i.1
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hMeasS.aemeasurable).mpr ‹_›
  let W : (↥(pastMidCoords M t m) → Ξ) → WithLp 2 (X × Y) :=
    fun x ↦ midIterPast P O G₀ α K R M t m fallback x - u
  have hz_meas : Measurable (midIterPast P O G₀ α K R M t m fallback) :=
    measurable_midIter P O G₀ α K R (measurable_ξExtend_eval fallback) t m
  have hW_memLp : MemLp W 2 νS := by
    refine MemLp.of_bound (hz_meas.sub measurable_const).aestronglyMeasurable
      (Real.sqrt 2 * P.domRadius + ‖u‖) (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (norm_sub_le _ _).trans (add_le_add (P.norm_le_sqrt_two_mul_domRadius
      (midIter_mem_domZ P O G₀ α K R (ξExtend x fallback) t m)) le_rfl)
  rw [show (fun ω ↦ inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m - u)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) =
      fun ω ↦ inner ℝ (W (fun i : ↥(pastMidCoords M t m) ↦ ξ i.1 ω))
        (P.gradOp (midIterPast P O G₀ α K R M t m fallback
          (fun i : ↥(pastMidCoords M t m) ↦ ξ i.1 ω)) -
          O.eval (midIterPast P O G₀ α K R M t m fallback
            (fun i : ↥(pastMidCoords M t m) ↦ ξ i.1 ω)) (ξ (t, m, true) ω)) from by
    ext ω; dsimp only [W]
    rw [gradNoise_eq_past_fresh (t := t) (m := m) _ fallback,
      midIter_eq_midIterPast t m _ fallback]]
  exact past_fresh_integral_inner_eq_zero (Finset.notMem_erase _ _) hσ hMeas hIndep hLaw
    (midIterPast P O G₀ α K R M t m fallback) hz_meas
    (fun _ ↦ midIter_mem_domZ P O G₀ α K R _ t m) W hW_memLp

/-- Orthogonality of `midIter ... t m` and `gradNoise ... t m` in expectation. -/
theorem integral_inner_midIter_zero_gradNoise_eq_zero {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    ∫ ω, inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) ∂μ = 0 := by
  simpa only [sub_zero] using
    integral_inner_midIter_gradNoise_eq_zero hσ hMeas hIndep hLaw t m 0

private lemma integral_inner_gradNoise_eq_zero_of_le {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    {t₁ t₂ : ℕ} {m₁ m₂ : Fin M} (ht : t₁ ≤ t₂) (hne : (t₁, m₁) ≠ (t₂, m₂)) :
    ∫ ω, inner ℝ (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂) ∂μ = 0 := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProbabilityMeasure O.law)
  let νS : Measure (↥(pastMidCoords M t₂ m₂) → Ξ) :=
    μ.map (fun ω (i : ↥(pastMidCoords M t₂ m₂)) ↦ ξ i.1 ω)
  have hMeasS : Measurable (fun ω (i : ↥(pastMidCoords M t₂ m₂)) ↦ ξ i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ hMeas i.1
  let W : (↥(pastMidCoords M t₂ m₂) → Ξ) → WithLp 2 (X × Y) :=
    fun x ↦ gradNoise P O G₀ α K R (ξExtend x fallback) t₁ m₁
  have hW_memLp : MemLp W 2 νS := by
    have hW_meas : Measurable W :=
      measurable_gradNoise P O G₀ α K R
        (measurable_ξExtend_eval (S := pastMidCoords M t₂ m₂) fallback) t₁ m₁
    rw [memLp_map_measure_iff hW_meas.aestronglyMeasurable hMeasS.aemeasurable,
      show W ∘ (fun ω (i : ↥(pastMidCoords M t₂ m₂)) ↦ ξ i.1 ω) =
          fun ω ↦ gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁ from
        funext fun ω ↦ (gradNoise_eq_ξExtend_of_ne ht hne (fun q ↦ ξ q ω) fallback).symm]
    exact memLp_gradNoise hσ hMeas hIndep hLaw t₁ m₁
  rw [show (fun ω ↦ inner ℝ (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂)) =
      fun ω ↦ inner ℝ (W (fun i : ↥(pastMidCoords M t₂ m₂) ↦ ξ i.1 ω))
        (P.gradOp (midIterPast P O G₀ α K R M t₂ m₂ fallback
          (fun i : ↥(pastMidCoords M t₂ m₂) ↦ ξ i.1 ω)) -
          O.eval (midIterPast P O G₀ α K R M t₂ m₂ fallback
            (fun i : ↥(pastMidCoords M t₂ m₂) ↦ ξ i.1 ω)) (ξ (t₂, m₂, true) ω)) from by
    ext ω; dsimp only [W]
    rw [gradNoise_eq_past_fresh (t := t₂) (m := m₂) (fun q ↦ ξ q ω) fallback,
      gradNoise_eq_ξExtend_of_ne ht hne (fun q ↦ ξ q ω) fallback]]
  exact past_fresh_integral_inner_eq_zero (Finset.notMem_erase _ _) hσ hMeas hIndep hLaw
    (midIterPast P O G₀ α K R M t₂ m₂ fallback)
    (measurable_midIter P O G₀ α K R (measurable_ξExtend_eval fallback) t₂ m₂)
    (fun _ ↦ midIter_mem_domZ P O G₀ α K R _ t₂ m₂) W hW_memLp

/-- Martingale-difference orthogonality of `gradNoise` across distinct `(t, m)` queries. -/
theorem integral_inner_gradNoise_eq_zero {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    {t₁ t₂ : ℕ} {m₁ m₂ : Fin M} (hne : (t₁, m₁) ≠ (t₂, m₂)) :
    ∫ ω, inner ℝ (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂) ∂μ = 0 := by
  rcases le_total t₁ t₂ with ht | ht
  · exact integral_inner_gradNoise_eq_zero_of_le hσ hMeas hIndep hLaw ht hne
  · rw [show (fun ω ↦ inner ℝ (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁)
            (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂)) =
          fun ω ↦ inner ℝ (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₂ m₂)
            (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t₁ m₁) from
        funext fun ω ↦ real_inner_comm _ _]
    exact integral_inner_gradNoise_eq_zero_of_le hσ hMeas hIndep hLaw ht hne.symm

/-- Conditional second-moment bound `∫ ω, ‖gradNoise ... t m‖ ^ 2 ∂μ ≤ σ ^ 2`. -/
theorem integral_norm_sq_gradNoise_le {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    ∫ ω, ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProbabilityMeasure O.law)
  simp_rw [gradNoise_eq_past_fresh (fallback := fallback)]
  exact past_fresh_integral_norm_sq_le (Finset.notMem_erase _ _) hσ hMeas hIndep hLaw
    (midIterPast P O G₀ α K R M t m fallback)
    (measurable_midIter P O G₀ α K R (measurable_ξExtend_eval fallback) t m)
    (fun _ ↦ midIter_mem_domZ P O G₀ α K R _ t m)

private lemma memLp_midGradNoise (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    MemLp (fun ω ↦ P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
      midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) 2 μ := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProbabilityMeasure O.law)
  let zS : (↥(pastSyncCoords M t) → Ξ) → WithLp 2 (X × Y) :=
    fun x ↦ syncAnchor P O G₀ α K R (ξExtend x fallback) t m
  rw [show (fun ω ↦ P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) =
      fun ω ↦ P.gradOp (zS (fun i : ↥(pastSyncCoords M t) ↦ ξ i.1 ω)) -
        O.eval (zS (fun i : ↥(pastSyncCoords M t) ↦ ξ i.1 ω)) (ξ (t, m, false) ω) from
    funext fun ω ↦ by dsimp only [zS]; rw [midGrad_def, syncAnchor_eq_ξExtend t m _ fallback]]
  exact past_fresh_memLp (by simp [mem_pastSyncCoords_iff]) hσ hMeas hIndep hLaw zS
    (measurable_syncAnchor P O G₀ α K R (measurable_ξExtend_eval fallback) t m)
    (fun _ ↦ syncAnchor_mem_domZ P O hG₀ hα K R _ t m)

private lemma integral_norm_sq_midGradNoise_le (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    ∫ ω, ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
      midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have : IsProbabilityMeasure O.law := O.isProb
  let fallback : Ξ := Classical.choice (nonempty_of_isProbabilityMeasure O.law)
  let zS : (↥(pastSyncCoords M t) → Ξ) → WithLp 2 (X × Y) :=
    fun x ↦ syncAnchor P O G₀ α K R (ξExtend x fallback) t m
  rw [show (fun ω ↦ ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) =
      fun ω ↦ ‖P.gradOp (zS (fun i : ↥(pastSyncCoords M t) ↦ ξ i.1 ω)) -
        O.eval (zS (fun i : ↥(pastSyncCoords M t) ↦ ξ i.1 ω)) (ξ (t, m, false) ω)‖ ^ 2 from
    funext fun ω ↦ by dsimp only [zS]; rw [midGrad_def, syncAnchor_eq_ξExtend t m _ fallback]]
  exact past_fresh_integral_norm_sq_le (by simp [mem_pastSyncCoords_iff]) hσ hMeas hIndep hLaw zS
    (measurable_syncAnchor P O G₀ α K R (measurable_ξExtend_eval fallback) t m)
    (fun _ ↦ syncAnchor_mem_domZ P O hG₀ hα K R _ t m)

private lemma memLp_smoothDualNoise (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    MemLp (fun ω ↦ smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) 2 μ := by
  rw [show (fun ω ↦ smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) =
      (fun ω ↦ -(gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) +
        fun ω ↦ -(P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
          midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m) from
    funext fun ω ↦ by simp only [Pi.add_apply, smoothDualNoise_def, gradNoise_def]; abel]
  exact (memLp_gradNoise hσ hMeas hIndep hLaw t m).neg.add
    (memLp_midGradNoise hG₀ hα hσ hMeas hIndep hLaw t m).neg

/-- Conditional second-moment bound `∫ ω, ‖smoothDualNoise ... t m‖ ^ 2 ∂μ ≤ 4 * σ ^ 2`. -/
theorem integral_norm_sq_smoothDualNoise_le (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (t : ℕ) (m : Fin M) :
    ∫ ω, ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ ≤ 4 * σ ^ 2 := by
  have hA_mem := memLp_gradNoise (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    hσ hMeas hIndep hLaw t m
  have hB_mem := memLp_midGradNoise (P := P) (O := O) (K := K) (R := R)
    hG₀ hα hσ hMeas hIndep hLaw t m
  have hAB_mem := memLp_smoothDualNoise (P := P) (O := O) (K := K) (R := R)
    hG₀ hα hσ hMeas hIndep hLaw t m
  have hA_int := (memLp_two_iff_integrable_sq_norm hA_mem.aestronglyMeasurable).1 hA_mem
  have hB_int := (memLp_two_iff_integrable_sq_norm hB_mem.aestronglyMeasurable).1 hB_mem
  have hAB_int := (memLp_two_iff_integrable_sq_norm hAB_mem.aestronglyMeasurable).1 hAB_mem
  have hpt : ∀ ω, ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ≤
      2 * ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
        2 * ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
          midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 := fun ω ↦ by
    have hEq : smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) t m =
        -(gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m +
          (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
            midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m)) := by
      simp only [smoothDualNoise_def, gradNoise_def]; abel
    rw [hEq, norm_neg]
    have htri := norm_add_le (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)
      (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m)
    nlinarith [norm_nonneg (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m +
      (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m)),
      norm_nonneg (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m),
      norm_nonneg (P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m),
      sq_nonneg (‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ -
        ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
          midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖)]
  have hmono := integral_mono hAB_int ((hA_int.const_mul 2).add (hB_int.const_mul 2)) hpt
  change ∫ ω, ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ ≤
    ∫ ω, (2 * ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
      2 * ‖P.gradOp (syncAnchor P O G₀ α K R (fun q ↦ ξ q ω) t m) -
        midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) ∂μ at hmono
  rw [integral_add (hA_int.const_mul 2) (hB_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  linarith [integral_norm_sq_gradNoise_le (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    hσ hMeas hIndep hLaw t m,
    integral_norm_sq_midGradNoise_le (P := P) (O := O) (K := K) (R := R)
      hG₀ hα hσ hMeas hIndep hLaw t m]

end FubiniIndependence

section StepTwoI

variable [BorelSpace X] [BorelSpace Y]

private lemma sq_integral_le_integral_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  set c : ℝ := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) μ :=
    hf2.sub (hf1.const_mul (2 * c))
  have heq : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * c * f ω + c ^ 2 := by
    ext ω; ring
  rw [heq, integral_add hsub (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const] at hnn
  simp only [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnn
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hnn
  linarith

/-- Second-moment martingale sum bound:
`∫ ω, ‖∑ t < T, ∑ m, gradNoise ... t m‖ ^ 2 ∂μ ≤ (T * M : ℝ) * σ ^ 2`. -/
theorem integral_norm_sq_sum_gradNoise_le {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, ∑ m : Fin M,
      gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ ≤ (T * M : ℝ) * σ ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    let s : Finset (ℕ × Fin M) := Finset.range T ×ˢ (Finset.univ : Finset (Fin M))
    let g : ℕ × Fin M → Ω → WithLp 2 (X × Y) :=
      fun p ω ↦ gradNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2
    have hmem : ∀ p, MemLp (g p) 2 μ := fun p ↦ memLp_gradNoise hσ hMeas hIndep hLaw p.1 p.2
    have hint : ∀ p ∈ s, ∀ q ∈ s, Integrable (fun ω ↦ inner ℝ (g p ω) (g q ω)) μ := by
      intro p _ q _
      have hp_sq := (memLp_two_iff_integrable_sq_norm (hmem p).aestronglyMeasurable).1 (hmem p)
      have hq_sq := (memLp_two_iff_integrable_sq_norm (hmem q).aestronglyMeasurable).1 (hmem q)
      have hmeas_pq : Measurable (fun ω ↦ inner ℝ (g p ω) (g q ω)) :=
        (continuous_inner (E := WithLp 2 (X × Y))).measurable.comp
          ((measurable_gradNoise P O G₀ α K R hMeas p.1 p.2).prodMk
            (measurable_gradNoise P O G₀ α K R hMeas q.1 q.2))
      refine ((hp_sq.const_mul (1 / 2 : ℝ)).add (hq_sq.const_mul (1 / 2 : ℝ))).mono'
        hmeas_pq.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      have h1 : ‖inner ℝ (g p ω) (g q ω)‖ ≤ ‖g p ω‖ * ‖g q ω‖ := by
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (g p ω) (g q ω)
      have h2 : ‖g p ω‖ * ‖g q ω‖ ≤ (1 / 2 : ℝ) * ‖g p ω‖ ^ 2 + (1 / 2 : ℝ) * ‖g q ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g p ω‖ - ‖g q ω‖)]
      exact h1.trans h2
    have horth : Set.Pairwise ↑s fun p q ↦ ∫ ω, inner ℝ (g p ω) (g q ω) ∂μ = 0 :=
      fun p _ q _ hpq ↦ integral_inner_gradNoise_eq_zero hσ hMeas hIndep hLaw hpq
    rw [show (fun ω ↦ ‖∑ t ∈ Finset.range T, ∑ m : Fin M,
          gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) = fun ω ↦ ‖∑ p ∈ s, g p ω‖ ^ 2 from
        funext fun ω ↦ by rw [← Finset.sum_product'],
      TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hint horth]
    calc ∑ p ∈ s, ∫ ω, ‖g p ω‖ ^ 2 ∂μ
        ≤ ∑ _p ∈ s, σ ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ integral_norm_sq_gradNoise_le hσ hMeas hIndep hLaw p.1 p.2
      _ = (T * M : ℝ) * σ ^ 2 := by
          simp [s, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]

/-- First-moment martingale sum bound:
`∫ ω, ‖∑ t < T, ∑ m, gradNoise ... t m‖ ∂μ ≤ σ * Real.sqrt (T * M)`. -/
theorem integral_norm_sum_gradNoise_le {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, ∑ m : Fin M,
      gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ∂μ ≤ σ * Real.sqrt (T * M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
    let S : Ω → WithLp 2 (X × Y) := fun ω ↦
      ∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m
    have hS_memLp : MemLp S 2 μ := memLp_finsetSum (Finset.range T) fun t _ ↦
      memLp_finsetSum Finset.univ fun m _ ↦ memLp_gradNoise hσ hMeas hIndep hLaw t m
    have hcomb : (∫ ω, ‖S ω‖ ∂μ) ^ 2 ≤ (σ * Real.sqrt (T * M)) ^ 2 :=
      (sq_integral_le_integral_sq_of_memLp hS_memLp.norm).trans <|
        (integral_norm_sq_sum_gradNoise_le (G₀ := G₀) (α := α) (K := K) (R := R)
          hσ T hMeas hIndep hLaw).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
    exact (abs_le_of_sq_le_sq' hcomb (mul_nonneg hσ_nn (Real.sqrt_nonneg _))).2

omit [BorelSpace X] [BorelSpace Y] in
private lemma continuous_termI (T : ℕ) (ξ : ℕ × Fin M × Bool → Ξ) :
    Continuous (fun z ↦ termI P O G₀ α K R T ξ z) := by
  simp only [termI_def]
  induction T with
  | zero => simp [continuous_const]
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    refine ih.add ?_
    have hfin : ∀ s : Finset (Fin M), Continuous (fun z : WithLp 2 (X × Y) ↦
        ∑ m ∈ s, inner ℝ (midIter P O G₀ α K R ξ T m - z) (gradNoise P O G₀ α K R ξ T m)) :=
      fun s ↦ Finset.induction_on s (by simp [continuous_const]) fun a s ha ihs ↦ by
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_const.sub continuous_id).inner continuous_const).add ihs
    exact hfin Finset.univ

private lemma measurable_sSup_termI (T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hMeas : ∀ q, Measurable (ξ q)) :
    Measurable (fun ω ↦ sSup ((fun z ↦ termI P O G₀ α K R T (fun q ↦ ξ q ω) z) '' P.domZ)) := by
  obtain ⟨D₀, hD₀_sub, hD₀_count, hD₀_closure⟩ := P.domZ_compact.exists_countable_dense_subset
  have hD₀_ne : D₀.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨z₀, hz₀⟩ := P.domZ_nonempty
    have hz₀' := hD₀_closure hz₀
    rwa [h, closure_empty] at hz₀'
  have : Countable ↥D₀ := hD₀_count.to_subtype
  have heq : (fun ω ↦ sSup ((fun z ↦ termI P O G₀ α K R T (fun q ↦ ξ q ω) z) '' P.domZ)) =
      fun ω ↦ ⨆ z : ↥D₀, termI P O G₀ α K R T (fun q ↦ ξ q ω) z.1 := by
    ext ω
    let f : WithLp 2 (X × Y) → ℝ := fun z ↦ termI P O G₀ α K R T (fun q ↦ ξ q ω) z
    have hf_cont := continuous_termI (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
      T (fun q ↦ ξ q ω)
    have hbdd : BddAbove (f '' P.domZ) := (P.domZ_compact.image hf_cont).bddAbove
    have hbdd_D₀ : BddAbove (f '' D₀) := hbdd.mono (Set.image_mono hD₀_sub)
    have hsSup_eq : sSup (f '' P.domZ) = sSup (f '' D₀) := by
      apply le_antisymm
      · refine csSup_le (P.domZ_nonempty.image f) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact closure_minimal (fun r hr ↦ le_csSup hbdd_D₀ hr) isClosed_Iic
          (image_closure_subset_closure_image hf_cont ⟨z, hD₀_closure hz, rfl⟩)
      · exact csSup_le_csSup hbdd (hD₀_ne.image f) (Set.image_mono hD₀_sub)
    rw [hsSup_eq]
    have hrange : Set.range (fun z : ↥D₀ ↦ f z.1) = f '' D₀ := by ext r; simp
    change sSup (f '' D₀) = sSup (Set.range (fun z : ↥D₀ ↦ f z.1))
    rw [hrange]
  rw [heq]
  exact Measurable.iSup fun z ↦ measurable_termI P O G₀ α K R hMeas T z.1

omit [BorelSpace X] [BorelSpace Y] in
private lemma sSup_termI_abs_le (T : ℕ) (ξ : ℕ × Fin M × Bool → Ξ) :
    |sSup ((fun z ↦ termI P O G₀ α K R T ξ z) '' P.domZ)| ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        |inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)|) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ ∧
    sSup ((fun z ↦ termI P O G₀ α K R T ξ z) '' P.domZ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ := by
  have hsplit : ∀ z, termI P O G₀ α K R T ξ z =
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) -
        inner ℝ z (∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m) := fun z ↦ by
    simp only [termI_def, inner_sub_left, Finset.sum_sub_distrib, inner_sum]
  have hub : sSup ((fun z ↦ termI P O G₀ α K R T ξ z) '' P.domZ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ := by
    refine csSup_le (P.domZ_nonempty.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hsplit z]
    have hcs := real_inner_le_norm (-z)
      (∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m)
    rw [inner_neg_left, norm_neg] at hcs
    have hbd := hcs.trans (mul_le_mul_of_nonneg_right (P.norm_le_sqrt_two_mul_domRadius hz)
      (norm_nonneg _))
    linarith
  obtain ⟨z₀, hz₀⟩ := P.domZ_nonempty
  have hbdd : BddAbove ((fun z ↦ termI P O G₀ α K R T ξ z) '' P.domZ) :=
    (P.domZ_compact.image (continuous_termI T ξ)).bddAbove
  have hlb : termI P O G₀ α K R T ξ z₀ ≤
      sSup ((fun z ↦ termI P O G₀ α K R T ξ z) '' P.domZ) :=
    le_csSup hbdd ⟨z₀, hz₀, rfl⟩
  have hz₀_bd : inner ℝ z₀ (∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m) ≤
      Real.sqrt 2 * P.domRadius *
        ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ :=
    (real_inner_le_norm z₀ _).trans
      (mul_le_mul_of_nonneg_right (P.norm_le_sqrt_two_mul_domRadius hz₀) (norm_nonneg _))
  have habs_sum : |∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)| ≤
      ∑ t ∈ Finset.range T, ∑ m : Fin M,
        |inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun t _ ↦
      Finset.abs_sum_le_sum_abs _ _
  rw [hsplit z₀] at hlb
  rcases abs_le.mp habs_sum with ⟨h1, h2⟩
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hub⟩

/-- Bochner integrability of the supremum linear-regret noise `sup_{z ∈ P.domZ} I(z)`. -/
theorem integrable_sSup_termI {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    Integrable (fun ω ↦ sSup ((fun z ↦ termI P O G₀ α K R T (fun q ↦ ξ q ω) z) '' P.domZ)) μ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp_rw [termI_def, Fintype.sum_empty, Finset.sum_const_zero]
    simp [P.domZ_nonempty.image_const]
  · have hmeas := measurable_sSup_termI (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
      T hMeas
    have hgn : ∀ t m, Integrable (fun ω ↦ gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) μ :=
      fun t m ↦ integrable_gradNoise hσ hMeas hIndep hLaw t m
    have hsum_int : Integrable (fun ω ↦ ‖∑ t ∈ Finset.range T, ∑ m : Fin M,
        gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖) μ :=
      (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun m _ ↦ hgn t m).norm
    have hdom_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
        Real.sqrt 2 * P.domRadius * ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖) μ :=
      integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun m _ ↦
        (hgn t m).norm.const_mul _
    refine (hdom_int.add (hsum_int.const_mul (Real.sqrt 2 * P.domRadius))).mono'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsum_le : ∑ t ∈ Finset.range T, ∑ m : Fin M,
          |inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
            (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)| ≤
        ∑ t ∈ Finset.range T, ∑ m : Fin M,
          Real.sqrt 2 * P.domRadius * ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ :=
      Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun m _ ↦
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (P.norm_le_sqrt_two_mul_domRadius (midIter_mem_domZ P O G₀ α K R _ t m))
          (norm_nonneg _))
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    exact (sSup_termI_abs_le T (fun q ↦ ξ q ω)).1.trans (add_le_add hsum_le le_rfl)

/-- Step 2 expectation bound:
`∫ ω, sup_{z ∈ P.domZ} I(z) ∂μ ≤ √2 * σ * D * √(T * M)`. -/
theorem integral_sSup_termI_le {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    ∫ ω, sSup ((fun z ↦ termI P O G₀ α K R T (fun q ↦ ξ q ω) z) '' P.domZ) ∂μ ≤
      Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp_rw [termI_def, Fintype.sum_empty, Finset.sum_const_zero]
    simp [P.domZ_nonempty.image_const]
  · have hgn : ∀ t m, Integrable (fun ω ↦ gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) μ :=
      fun t m ↦ integrable_gradNoise hσ hMeas hIndep hLaw t m
    have hinner_int : ∀ t m, Integrable (fun ω ↦ inner ℝ (midIter P O G₀ α K R
        (fun q ↦ ξ q ω) t m) (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) μ := fun t m ↦ by
      refine ((hgn t m).norm.const_mul (Real.sqrt 2 * P.domRadius)).mono'
        (continuous_inner.measurable.comp ((measurable_midIter P O G₀ α K R hMeas t m).prodMk
          (measurable_gradNoise P O G₀ α K R hMeas t m))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hcs : ‖inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
            (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)‖ ≤
          ‖midIter P O G₀ α K R (fun q ↦ ξ q ω) t m‖ *
            ‖gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖ := by
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm _ _
      exact hcs.trans (mul_le_mul_of_nonneg_right
        (P.norm_le_sqrt_two_mul_domRadius (midIter_mem_domZ P O G₀ α K R _ t m))
        (norm_nonneg _))
    have hsum1_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
          (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) μ :=
      integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun m _ ↦ hinner_int t m
    have hsum2_int : Integrable (fun ω ↦ Real.sqrt 2 * P.domRadius * ‖∑ t ∈ Finset.range T,
        ∑ m : Fin M, gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖) μ :=
      (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun m _ ↦ hgn t m).norm.const_mul _
    have hmono := integral_mono (integrable_sSup_termI hσ T hMeas hIndep hLaw)
      (hsum1_int.add hsum2_int) (fun ω ↦ (sSup_termI_abs_le T (fun q ↦ ξ q ω)).2)
    change ∫ ω, sSup ((fun z ↦ termI P O G₀ α K R T (fun q ↦ ξ q ω) z) '' P.domZ) ∂μ ≤
      ∫ ω, ((∑ t ∈ Finset.range T, ∑ m : Fin M, inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω)
        t m) (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)) + Real.sqrt 2 * P.domRadius *
        ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖) ∂μ
      at hmono
    rw [integral_add hsum1_int hsum2_int, integral_const_mul,
      integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun m _ ↦ hinner_int t m] at hmono
    have hzero : ∑ t ∈ Finset.range T, ∫ ω, ∑ m : Fin M, inner ℝ (midIter P O G₀ α K R
        (fun q ↦ ξ q ω) t m) (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m) ∂μ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        rw [integral_finsetSum _ fun m _ ↦ hinner_int t m]
        exact Finset.sum_eq_zero fun m _ ↦
          integral_inner_midIter_zero_gradNoise_eq_zero hσ hMeas hIndep hLaw t m
    rw [hzero, zero_add] at hmono
    have hdr : 0 ≤ Real.sqrt 2 * P.domRadius := by have := P.domRadius_pos; positivity
    exact hmono.trans <| (mul_le_mul_of_nonneg_left
      (integral_norm_sum_gradNoise_le hσ T hMeas hIndep hLaw) hdr).trans_eq (by ring)

end StepTwoI

section SmoothNoiseV

private lemma gradProxySq_le_weighted (hG₀ : 0 < G₀) (hα : 0 < α)
    (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    gradProxySq P O G₀ α K R ξ t m ≤
      (3 / 5 : ℝ) * ‖midGrad P O G₀ α K R ξ t m‖ ^ 2 +
        (2 / 5 : ℝ) * ‖extGrad P O G₀ α K R ξ t m‖ ^ 2 := by
  have hη_pos : 0 < stepSize P O G₀ α K R ξ t m := stepSize_pos P O hG₀ hα K R ξ t m
  have hsync := syncAnchor_mem_domZ P O hG₀ hα K R ξ t m
  have h1 : ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ≤
      stepSize P O G₀ α K R ξ t m * ‖midGrad P O G₀ α K R ξ t m‖ := by
    rw [midIter_def, P.projZ_def]
    simpa [abs_of_pos hη_pos] using hilbertProjection_sub_smul_norm_le P.domZ P.domZ_nonempty
      P.domZ_complete P.domZ_convex hsync (stepSize P O G₀ α K R ξ t m)
      (midGrad P O G₀ α K R ξ t m)
  have h2 : ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ≤
      stepSize P O G₀ α K R ξ t m * ‖extGrad P O G₀ α K R ξ t m‖ := by
    rw [endIter_def, P.projZ_def]
    simpa [abs_of_pos hη_pos] using hilbertProjection_sub_smul_norm_le P.domZ P.domZ_nonempty
      P.domZ_complete P.domZ_convex hsync (stepSize P O G₀ α K R ξ t m)
      (extGrad P O G₀ α K R ξ t m)
  have htri : ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤
      ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ +
        ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_le
      (midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m)
      (endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m)
  have hsq1 : ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 ≤
      stepSize P O G₀ α K R ξ t m ^ 2 * ‖midGrad P O G₀ α K R ξ t m‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 ≤
      stepSize P O G₀ α K R ξ t m ^ 2 * ‖extGrad P O G₀ α K R ξ t m‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hsq_diff : ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
      2 * ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 +
        2 * ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ -
      ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖)]
  have hden_pos : 0 < 5 * stepSize P O G₀ α K R ξ t m ^ 2 := by positivity
  rw [gradProxySq_def, div_le_iff₀ hden_pos]; nlinarith

private lemma gradProxySq_le_sq_of_norm_le (hG₀ : 0 < G₀) (hα : 0 < α)
    (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) {G : ℝ}
    (h1 : ‖midGrad P O G₀ α K R ξ t m‖ ≤ G) (h2 : ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    gradProxySq P O G₀ α K R ξ t m ≤ G ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith [gradProxySq_le_weighted (P := P) (O := O) (K := K) (R := R) hG₀ hα ξ t m]

private lemma gradProxySq_le_extGrad_sq_add_midGrad_sq (hG₀ : 0 < G₀) (hα : 0 < α)
    (ξ : ℕ × Fin M × Bool → Ξ) (t : ℕ) (m : Fin M) :
    gradProxySq P O G₀ α K R ξ t m ≤
      ‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2 := by
  linarith [gradProxySq_le_weighted (P := P) (O := O) (K := K) (R := R) hG₀ hα ξ t m,
    sq_nonneg ‖midGrad P O G₀ α K R ξ t m‖, sq_nonneg ‖extGrad P O G₀ α K R ξ t m‖]

private lemma sum_norm_mid_sub_end_sq_le (hG₀ : 0 < G₀) (hα : 0 < α)
    {G : ℝ} (hG : 0 < G) (T : ℕ) (ξ : ℕ × Fin M × Bool → Ξ)
    (hbd : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    ∑ t ∈ Finset.range T, ∑ m : Fin M,
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
      5 * P.domRadius ^ 2 * α ^ 2 * (M : ℝ) *
        (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
  have hγ : G ^ 2 / G₀ ^ 2 ≤ guessRatio G G₀ ^ 2 := by
    simpa only [div_pow] using pow_le_pow_left₀ (div_nonneg hG.le hG₀.le) (div_le_guessRatio G G₀) 2
  have hworker : ∀ m : Fin M, ∑ t ∈ Finset.range T,
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
      5 * P.domRadius ^ 2 * α ^ 2 *
        (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
    intro m
    have hterm : ∀ t ∈ Finset.range T,
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
          5 * P.domRadius ^ 2 * α ^ 2 * (gradProxySq P O G₀ α K R ξ t m /
            (G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m)) := by
      intro t _
      have hden_pos : 0 < G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m := by
        have := Finset.sum_nonneg (s := Finset.range t) fun τ _ ↦
          gradProxySq_nonneg P O G₀ α K R ξ τ m
        positivity
      have hη_sq : stepSize P O G₀ α K R ξ t m ^ 2 = P.domRadius ^ 2 * α ^ 2 /
          (G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m) := by
        rw [stepSize_eq_div_sqrt_sum, div_pow, mul_pow, Real.sq_sqrt hden_pos.le]
      have hstep_pos := stepSize_pos P O hG₀ hα K R ξ t m
      have hle_gp : ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
          5 * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m := by
        rw [gradProxySq_def, mul_div_cancel₀ _ (by positivity)]
        linarith [sq_nonneg ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖]
      exact hle_gp.trans_eq (by rw [hη_sq]; ring)
    have hlog := sum_div_add_lagged_partialSum_le_log_mul T (G₀ ^ 2) (G ^ 2)
      (sq_pos_of_pos hG₀) (sq_nonneg G) (fun t ↦ gradProxySq P O G₀ α K R ξ t m)
      (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m)
      (fun t ht ↦ gradProxySq_le_sq_of_norm_le hG₀ hα ξ t m (hbd t ht m).1 (hbd t ht m).2)
    have hlog_le := Real.log_le_log (by positivity) (show 1 + (T : ℝ) * G ^ 2 / G₀ ^ 2 ≤
      1 + guessRatio G G₀ ^ 2 * T by
        have : (T : ℝ) * G ^ 2 / G₀ ^ 2 ≤ (T : ℝ) * guessRatio G G₀ ^ 2 := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg T)
        linarith)
    have h4 : 4 * G ^ 2 / G₀ ^ 2 ≤ 4 * guessRatio G G₀ ^ 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    have hsum_log : ∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R ξ t m /
          (G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m) ≤
        2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T) := by linarith
    calc ∑ t ∈ Finset.range T, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2
        ≤ 5 * P.domRadius ^ 2 * α ^ 2 * ∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R ξ t m /
            (G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ 5 * P.domRadius ^ 2 * α ^ 2 *
            (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)) :=
          mul_le_mul_of_nonneg_left hsum_log (by positivity)
  rw [Finset.sum_comm]
  calc ∑ m : Fin M, ∑ t ∈ Finset.range T,
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2
      ≤ ∑ _m : Fin M, 5 * P.domRadius ^ 2 * α ^ 2 *
          (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)) :=
        Finset.sum_le_sum fun m _ ↦ hworker m
    _ = 5 * P.domRadius ^ 2 * α ^ 2 * (M : ℝ) *
          (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

variable [BorelSpace X] [BorelSpace Y]

/-- Bochner integrability of the smooth dual noise-displacement sum `smoothNoiseTerm`. -/
theorem integrable_smoothNoiseTerm (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    Integrable (fun ω ↦ smoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) μ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp_rw [smoothNoiseTerm_def, Fintype.sum_empty, Finset.sum_const_zero]
    exact integrable_zero _ _ _
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    have hmeas := measurable_smoothNoiseTerm P O hG₀ hα K R T hMeas
    have hdom_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
        (2 * Real.sqrt 2 * P.domRadius) *
          ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖) μ :=
      integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun m _ ↦
        ((memLp_smoothDualNoise hG₀ hα hσ hMeas hIndep hLaw t m).integrable
          one_le_two).norm.const_mul _
    refine hdom_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ smoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) := by
      simp only [smoothNoiseTerm_def]
      exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn, smoothNoiseTerm_def]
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

/-- Step d expectation bound on `smoothNoiseTerm`:
`𝔼[V] ≤ 2 √5 σ √(T M) D α √(M (2 + 4 γ² + 2 log (1 + γ² T)))`. -/
theorem integral_smoothNoiseTerm_le (hG₀ : 0 < G₀) (hα : 0 < α)
    {G σ : ℝ} (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    ∫ ω, smoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ∂μ ≤
      2 * Real.sqrt 5 * σ * Real.sqrt (T * M) * P.domRadius * α *
        Real.sqrt ((M : ℝ) *
          (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp_rw [smoothNoiseTerm_def, Fintype.sum_empty, Finset.sum_const_zero]; simp
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    obtain ⟨hG_pos, _⟩ := (O.isBounded_iff G).mp hG
    obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
    let s : Finset (ℕ × Fin M) := Finset.range T ×ˢ (Finset.univ : Finset (Fin M))
    let A : Ω → ℝ := fun ω ↦ Real.sqrt (∑ p ∈ s,
      ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2)
    let logFactor : ℝ :=
      2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)
    let C : ℝ := Real.sqrt 5 * P.domRadius * α * Real.sqrt ((M : ℝ) * logFactor)
    have hlog_nn : 0 ≤ logFactor := by
      have h1 : (1 : ℝ) ≤ 1 + guessRatio G G₀ ^ 2 * T := by
        linarith [mul_nonneg (sq_nonneg (guessRatio G G₀)) (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
      have h2 := Real.log_nonneg h1; have h3 := sq_nonneg (guessRatio G G₀)
      dsimp only [logFactor]; linarith
    have hC_nn : 0 ≤ C := by have := P.domRadius_pos; positivity
    have hC_sq : C ^ 2 = 5 * P.domRadius ^ 2 * α ^ 2 * ((M : ℝ) * logFactor) := by
      dsimp only [C]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg M) hlog_nn)]
    have hA_sq_mem : ∀ p ∈ s,
        Integrable (fun ω ↦ ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2) μ :=
      fun p _ ↦ (memLp_two_iff_integrable_sq_norm
        (memLp_smoothDualNoise hG₀ hα hσ hMeas hIndep hLaw p.1 p.2).aestronglyMeasurable).1
        (memLp_smoothDualNoise hG₀ hα hσ hMeas hIndep hLaw p.1 p.2)
    have hA_meas : Measurable A := (Finset.measurable_sum s fun p _ ↦
      (measurable_smoothDualNoise P O hG₀ hα K R hMeas p.1 p.2).norm.pow_const 2).sqrt
    have hA_memLp : MemLp A 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm hA_meas.aestronglyMeasurable,
        show (fun ω ↦ ‖A ω‖ ^ 2) = fun ω ↦ ∑ p ∈ s,
            ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 from funext fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]]
      exact integrable_finsetSum s hA_sq_mem
    have hae : ∀ᵐ ω ∂μ, smoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ≤ C * A ω := by
      filter_upwards [ae_grad_norm_le (K := K) (R := R) hG₀ hα hLaw hG T] with ω hω
      have hcs : (smoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) ^ 2 ≤
          (∑ p ∈ s, ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2) *
            (∑ p ∈ s, ‖midIter P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2 -
              endIter P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2) := by
        rw [smoothNoiseTerm_def, ← Finset.sum_product']
        exact Finset.sum_mul_sq_le_sq_mul_sq s _ _
      have hB_le : ∑ p ∈ s, ‖midIter P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2 -
            endIter P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 ≤ C ^ 2 := by
        dsimp only [s]
        rw [hC_sq, Finset.sum_product' (f := fun t m ↦ ‖midIter P O G₀ α K R
          (fun q ↦ ξ q ω) t m - endIter P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)]
        simpa only [logFactor, mul_assoc] using
          sum_norm_mid_sub_end_sq_le hG₀ hα hG_pos T (fun q ↦ ξ q ω) hω
      have hA_sq_nn : 0 ≤ ∑ p ∈ s,
          ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq_le : (smoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) ^ 2 ≤ (C * A ω) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA_sq_nn, mul_comm (C ^ 2)]
        exact hcs.trans (mul_le_mul_of_nonneg_left hB_le hA_sq_nn)
      exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hC_nn (Real.sqrt_nonneg _))).2
    have hmono := integral_mono_ae (integrable_smoothNoiseTerm hG₀ hα hσ T hMeas hIndep hLaw)
      ((hA_memLp.integrable one_le_two).const_mul C) hae
    change ∫ ω, smoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ∂μ ≤ ∫ ω, C * A ω ∂μ at hmono
    rw [integral_const_mul] at hmono
    have hA_bd : ∫ ω, A ω ∂μ ≤ 2 * σ * Real.sqrt (T * M) := by
      have hint_Asq : ∫ ω, A ω ^ 2 ∂μ ≤ (2 * σ * Real.sqrt (T * M)) ^ 2 := by
        rw [show (fun ω ↦ A ω ^ 2) = fun ω ↦ ∑ p ∈ s,
              ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 from
            funext fun ω ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          integral_finsetSum s hA_sq_mem]
        calc ∑ p ∈ s, ∫ ω, ‖smoothDualNoise P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 ∂μ
            ≤ ∑ _p ∈ s, 4 * σ ^ 2 := Finset.sum_le_sum fun p _ ↦
              integral_norm_sq_smoothDualNoise_le hG₀ hα hσ hMeas hIndep hLaw p.1 p.2
          _ = (T * M : ℝ) * (4 * σ ^ 2) := by
              simp [s, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
          _ = (2 * σ * Real.sqrt (T * M)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact (abs_le_of_sq_le_sq' ((sq_integral_le_integral_sq_of_memLp hA_memLp).trans hint_Asq)
        (mul_nonneg (mul_nonneg (by norm_num) hσ_nn) (Real.sqrt_nonneg _))).2
    exact (hmono.trans (mul_le_mul_of_nonneg_left hA_bd hC_nn)).trans_eq
      (by dsimp only [C]; ring)

end SmoothNoiseV

section WorkerSymmetryAndStepA

variable [BorelSpace X] [BorelSpace Y]

omit [BorelSpace X] [BorelSpace Y] in
/-- Nonnegativity of `cumGradNorm`. -/
theorem cumGradNorm_nonneg (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ℕ × Fin M × Bool → Ω → Ξ) (m : Fin M) :
    0 ≤ cumGradNorm P O G₀ α K R T μ ξ m := by
  rw [cumGradNorm_def]
  exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- Worker symmetry: for i.i.d. oracle samples, `cumGradNorm` is independent of the worker
index `m`. -/
theorem cumGradNorm_eq (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (m₁ m₂ : Fin M) :
    cumGradNorm P O G₀ α K R T μ ξ m₁ = cumGradNorm P O G₀ α K R T μ ξ m₂ := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, m₁, false)).isProbabilityMeasure
  let fallback : Ξ := Classical.choice (nonempty_of_isProbabilityMeasure O.law)
  let π : Equiv.Perm (Fin M) := Equiv.swap m₁ m₂
  let e : ↥(horizonCoords M T) ≃ ↥(horizonCoords M T) :=
    { toFun := fun i ↦ ⟨(i.1.1, π i.1.2.1, i.1.2.2),
        mem_horizonCoords_iff.mpr (mem_horizonCoords_iff (q := i.1).mp i.2)⟩
      invFun := fun i ↦ ⟨(i.1.1, π.symm i.1.2.1, i.1.2.2),
        mem_horizonCoords_iff.mpr (mem_horizonCoords_iff (q := i.1).mp i.2)⟩
      left_inv := fun ⟨⟨t, m, b⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨t, m, b⟩, _⟩ ↦ by simp }
  let Φ : Ω → (↥(horizonCoords M T) → Ξ) := fun ω i ↦ ξ i.1 ω
  let Φ' : Ω → (↥(horizonCoords M T) → Ξ) :=
    fun ω ↦ MeasurableEquiv.piCongrLeft (fun _ : ↥(horizonCoords M T) ↦ Ξ) e (Φ ω)
  have hLawΦ : HasLaw Φ (Measure.pi fun _ : ↥(horizonCoords M T) ↦ O.law) μ :=
    (hIndep.precomp Subtype.coe_injective).hasLaw_pi fun i ↦ hLaw i.1
  have hLawΦ' : HasLaw Φ' (Measure.pi fun _ : ↥(horizonCoords M T) ↦ O.law) μ :=
    (measurePreserving_piCongrLeft (fun _ : ↥(horizonCoords M T) ↦ O.law) e).comp_hasLaw hLawΦ
  let F : (↥(horizonCoords M T) → Ξ) → ℝ := fun x ↦ Real.sqrt (∑ t ∈ Finset.range T,
    (‖extGrad P O G₀ α K R (ξExtend x fallback) t m₁‖ ^ 2 +
      ‖midGrad P O G₀ α K R (ξExtend x fallback) t m₁‖ ^ 2))
  have hF_meas : Measurable F := (Finset.measurable_sum (Finset.range T) fun t _ ↦
    ((measurable_extGrad P O G₀ α K R (measurable_ξExtend_eval fallback) t m₁).norm.pow_const
      2).add
      ((measurable_midGrad P O G₀ α K R (measurable_ξExtend_eval fallback) t m₁).norm.pow_const
        2)).sqrt
  have hF_Φ : ∀ ω, F (Φ ω) = Real.sqrt (∑ t ∈ Finset.range T,
      (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₁‖ ^ 2 +
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₁‖ ^ 2)) := fun ω ↦ by
    dsimp only [F]; congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT := Finset.mem_range.mp ht
    have hp : ∀ τ < t, ∀ m' b,
        ξExtend (Φ ω) fallback (τ, m', b) = (fun q ↦ ξ q ω) (τ, m', b) :=
      fun _ hτ _ _ ↦ ξExtend_self (fun q ↦ ξ q ω) fallback
        (mem_horizonCoords_iff.mpr (lt_trans hτ htT))
    have hf0 : ξExtend (Φ ω) fallback (t, m₁, false) = (fun q ↦ ξ q ω) (t, m₁, false) :=
      ξExtend_self (fun q ↦ ξ q ω) fallback (mem_horizonCoords_iff.mpr htT)
    have hf1 : ξExtend (Φ ω) fallback (t, m₁, true) = (fun q ↦ ξ q ω) (t, m₁, true) :=
      ξExtend_self (fun q ↦ ξ q ω) fallback (mem_horizonCoords_iff.mpr htT)
    rw [extGrad_congr (ξ₂ := fun q ↦ ξ q ω) hp hf0 hf1,
      midGrad_congr (ξ₂ := fun q ↦ ξ q ω) hp hf0]
  have hF_Φ' : ∀ ω, F (Φ' ω) = Real.sqrt (∑ t ∈ Finset.range T,
      (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₂‖ ^ 2 +
        ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₂‖ ^ 2)) := fun ω ↦ by
    let ξπ : ℕ × Fin M × Bool → Ξ := fun (t, m, b) ↦ (fun q ↦ ξ q ω) (t, π m, b)
    have hΦ'_apply : ∀ (t : ℕ) (m : Fin M) (b : Bool) (h : (t, m, b) ∈ horizonCoords M T),
        ξExtend (Φ' ω) fallback (t, m, b) = ξπ (t, m, b) := by
      intro t m b h; simp only [ξExtend, h, ↓reduceDIte]
      rw [show (⟨(t, m, b), h⟩ : ↥(horizonCoords M T)) = e ⟨(t, π m, b),
          mem_horizonCoords_iff.mpr (mem_horizonCoords_iff (q := (t, m, b)).mp h)⟩ from by
        ext <;> simp [e, π]]
      simp only [Φ', MeasurableEquiv.piCongrLeft_apply_apply, Φ, ξπ]
    have hF_eq : F (Φ' ω) = Real.sqrt (∑ t ∈ Finset.range T,
        (‖extGrad P O G₀ α K R ξπ t m₁‖ ^ 2 + ‖midGrad P O G₀ α K R ξπ t m₁‖ ^ 2)) := by
      dsimp only [F]; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT := Finset.mem_range.mp ht
      have hp : ∀ τ < t, ∀ m' b, ξExtend (Φ' ω) fallback (τ, m', b) = ξπ (τ, m', b) :=
        fun τ hτ m' b ↦ hΦ'_apply τ m' b (mem_horizonCoords_iff.mpr (lt_trans hτ htT))
      rw [extGrad_congr hp (hΦ'_apply t m₁ false (mem_horizonCoords_iff.mpr htT))
          (hΦ'_apply t m₁ true (mem_horizonCoords_iff.mpr htT)),
        midGrad_congr hp (hΦ'_apply t m₁ false (mem_horizonCoords_iff.mpr htT))]
    rw [hF_eq]; congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hex : extGrad P O G₀ α K R ξπ t m₁ = extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₂ :=
      (extGrad_perm P O G₀ α K R (fun q ↦ ξ q ω) π t m₁).trans
        (congrArg (extGrad P O G₀ α K R (fun q ↦ ξ q ω) t) (Equiv.swap_apply_left m₁ m₂))
    have hmi : midGrad P O G₀ α K R ξπ t m₁ = midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₂ :=
      (midGrad_perm P O G₀ α K R (fun q ↦ ξ q ω) π t m₁).trans
        (congrArg (midGrad P O G₀ α K R (fun q ↦ ξ q ω) t) (Equiv.swap_apply_left m₁ m₂))
    rw [hex, hmi]
  rw [cumGradNorm_def, cumGradNorm_def,
    show (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
        (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₁‖ ^ 2 +
          ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₁‖ ^ 2))) = F ∘ Φ from
      funext fun ω ↦ (hF_Φ ω).symm,
    show (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
        (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₂‖ ^ 2 +
          ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m₂‖ ^ 2))) = F ∘ Φ' from
      funext fun ω ↦ (hF_Φ' ω).symm,
    hLawΦ.integral_comp hF_meas.aestronglyMeasurable,
    hLawΦ'.integral_comp hF_meas.aestronglyMeasurable]

omit [BorelSpace X] [BorelSpace Y] in
/-- Trivial upper bound `cumGradNorm ... m ≤ G * √(2 * T)` under `O.IsBounded G`. -/
theorem cumGradNorm_le_sqrt_two (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} (hG : O.IsBounded G)
    (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (m : Fin M) :
    cumGradNorm P O G₀ α K R T μ ξ m ≤ G * Real.sqrt (2 * T) := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, m, false)).isProbabilityMeasure
  obtain ⟨hG_pos, _⟩ := (O.isBounded_iff G).mp hG
  let f : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
    (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2))
  rw [cumGradNorm_def]
  change ∫ ω, f ω ∂μ ≤ G * Real.sqrt (2 * T)
  by_cases hf : Integrable f μ
  · exact (integral_mono_ae hf (integrable_const _)
      (ae_sum_grad_norm_sq_le hG₀ hα hLaw hG T m)).trans_eq (by simp)
  · rw [integral_undef hf]; exact mul_nonneg hG_pos.le (Real.sqrt_nonneg _)

/-- Pointwise/expectation bound `𝔼[√(∑_{t < T} gradProxySq t m)] ≤ cumGradNorm ... m`. -/
theorem integral_sqrt_sum_gradProxySq_le_cumGradNorm (hG₀ : 0 < G₀) (hα : 0 < α)
    {G : ℝ} (hG : O.IsBounded G) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (m : Fin M) :
    ∫ ω, Real.sqrt (∑ t ∈ Finset.range T,
      gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m) ∂μ ≤
      cumGradNorm P O G₀ α K R T μ ξ m := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, m, false)).isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
    gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)
  let g : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
    (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2))
  have hf_meas : Measurable f := (Finset.measurable_sum (Finset.range T) fun t _ ↦
    measurable_gradProxySq P O G₀ α K R hMeas t m).sqrt
  have hg_meas : Measurable g := (Finset.measurable_sum (Finset.range T) fun t _ ↦
    ((measurable_extGrad P O G₀ α K R hMeas t m).norm.pow_const 2).add
      ((measurable_midGrad P O G₀ α K R hMeas t m).norm.pow_const 2)).sqrt
  have hpt : ∀ ω, f ω ≤ g ω := fun ω ↦ Real.sqrt_le_sqrt <|
    Finset.sum_le_sum fun t _ ↦ gradProxySq_le_extGrad_sq_add_midGrad_sq hG₀ hα _ t m
  have hg_ae : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ G * Real.sqrt (2 * T) := by
    filter_upwards [ae_sum_grad_norm_sq_le hG₀ hα hLaw hG T m] with ω hω
    rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hg_int : Integrable g μ :=
    (integrable_const (G * Real.sqrt (2 * T))).mono' hg_meas.aestronglyMeasurable hg_ae
  have hf_int : Integrable f μ := hg_int.mono' hf_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hpt ω)
  rw [cumGradNorm_def]
  exact integral_mono hf_int hg_int hpt

/-- Step a expectation bound on `𝒜 = ∑_{t < T} ∑_m α⁻² η_t^m (Z_t^m)²`:
`𝔼[𝒜] ≤ 8 γ D M G / α + 3 D M cumGradNorm(m₀) / α`. -/
theorem integral_termA_sum_le (hG₀ : 0 < G₀) (hα : 0 < α)
    {G : ℝ} (hG : O.IsBounded G) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (m₀ : Fin M) :
    ∫ ω, ∑ t ∈ Finset.range T, ∑ m : Fin M,
      (1 / α ^ 2) * stepSize P O G₀ α K R (fun q ↦ ξ q ω) t m *
        gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m ∂μ ≤
      8 * guessRatio G G₀ * P.domRadius * (M : ℝ) * G / α +
        3 * P.domRadius * (M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ m₀ / α := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, m₀, false)).isProbabilityMeasure
  obtain ⟨hG_pos, _⟩ := (O.isBounded_iff G).mp hG
  let A : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
    (1 / α ^ 2) * stepSize P O G₀ α K R (fun q ↦ ξ q ω) t m *
      gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m
  have hA_meas : Measurable A := Finset.measurable_sum (Finset.range T) fun t _ ↦
    Finset.measurable_sum Finset.univ fun m _ ↦
      (measurable_const.mul (measurable_stepSize P O G₀ α K R hMeas t m)).mul
        (measurable_gradProxySq P O G₀ α K R hMeas t m)
  have hterm_pt : ∀ ω m, ∑ t ∈ Finset.range T,
      (1 / α ^ 2) * stepSize P O G₀ α K R (fun q ↦ ξ q ω) t m *
        gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m =
      (P.domRadius / α) * ∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m /
        Real.sqrt (G₀ ^ 2 + ∑ τ ∈ Finset.range t,
          gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) τ m) := fun ω m ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [stepSize_eq_div_sqrt_sum]; field_simp
  have hae_pt : ∀ᵐ ω ∂μ, A ω ≤ ∑ m : Fin M, (P.domRadius / α) * (8 * guessRatio G G₀ * G +
      3 * Real.sqrt (∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)) := by
    filter_upwards [ae_grad_norm_le (K := K) (R := R) hG₀ hα hLaw hG T] with ω hω
    dsimp only [A]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [hterm_pt ω m]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg P.domRadius_pos.le hα.le)
    have hsqrt := sum_div_sqrt_add_lagged_partialSum_le T (G₀ ^ 2) (G ^ 2)
      (sq_pos_of_pos hG₀) (sq_nonneg G) (fun t ↦ gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)
      (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R _ t m)
      (fun t ht ↦ gradProxySq_le_sq_of_norm_le hG₀ hα _ t m (hω t ht m).1 (hω t ht m).2)
    have h1 : 2 * G ^ 2 / Real.sqrt (G₀ ^ 2) ≤ 2 * guessRatio G G₀ * G := by
      rw [Real.sqrt_sq hG₀.le]
      calc 2 * G ^ 2 / G₀ = 2 * (G / G₀) * G := by ring
        _ ≤ 2 * guessRatio G G₀ * G := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_guessRatio G G₀) (by norm_num)) hG_pos.le
    have h2 : 3 * Real.sqrt (G ^ 2) ≤ 3 * guessRatio G G₀ * G := by
      rw [Real.sqrt_sq hG_pos.le]; linarith [self_le_guessRatio_mul hG_pos hG₀]
    have h3 : Real.sqrt (G₀ ^ 2 +
        ∑ t ∈ Finset.range (T - 1), gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m) ≤
        guessRatio G G₀ * G +
          Real.sqrt (∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m) := by
      have hsum_sub : ∑ t ∈ Finset.range (T - 1), gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m ≤
          ∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
          fun t _ _ ↦ gradProxySq_nonneg P O G₀ α K R _ t m
      have hsq_sum : G₀ ^ 2 + ∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m ≤
          (G₀ + Real.sqrt (∑ t ∈ Finset.range T,
            gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)) ^ 2 := by
        have hsum_nn := Finset.sum_nonneg (s := Finset.range T) fun t _ ↦
          gradProxySq_nonneg P O G₀ α K R (fun q ↦ ξ q ω) t m
        rw [add_sq, Real.sq_sqrt hsum_nn]
        linarith [mul_nonneg hG₀.le (Real.sqrt_nonneg (∑ t ∈ Finset.range T,
          gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m))]
      have hrt : Real.sqrt (G₀ ^ 2 +
            ∑ t ∈ Finset.range (T - 1), gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m) ≤
          G₀ + Real.sqrt (∑ t ∈ Finset.range T,
            gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m) :=
        (Real.sqrt_le_sqrt (add_le_add le_rfl hsum_sub)).trans
          (Real.sqrt_le_iff.mpr ⟨by positivity, hsq_sum⟩)
      have hG₀_le : G₀ ≤ guessRatio G G₀ * G :=
        (div_le_iff₀ hG_pos).mp (div_symm_le_guessRatio G G₀)
      linarith
    linarith
  have hsqrt_int : ∀ m : Fin M, Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
      gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)) μ := fun m ↦ by
    have hm_meas : Measurable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
        gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)) :=
      (Finset.measurable_sum (Finset.range T) fun t _ ↦
        measurable_gradProxySq P O G₀ α K R hMeas t m).sqrt
    refine (integrable_const (G * Real.sqrt (2 * T))).mono' hm_meas.aestronglyMeasurable ?_
    filter_upwards [ae_sum_grad_norm_sq_le hG₀ hα hLaw hG T m] with ω hω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ ↦
      gradProxySq_le_extGrad_sq_add_midGrad_sq hG₀ hα _ t m)).trans hω
  have hm_int : ∀ m : Fin M, Integrable (fun ω ↦ (P.domRadius / α) * (8 * guessRatio G G₀ * G +
      3 * Real.sqrt (∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m))) μ :=
    fun m ↦ by
      simpa only [Pi.add_apply] using
        ((integrable_const (8 * guessRatio G G₀ * G)).add ((hsqrt_int m).const_mul 3)).const_mul
          (P.domRadius / α)
  have hrhs_int : Integrable (fun ω ↦ ∑ m : Fin M, (P.domRadius / α) * (8 * guessRatio G G₀ * G +
      3 * Real.sqrt (∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m))) μ :=
    integrable_finsetSum Finset.univ fun m _ ↦ hm_int m
  have hA_int : Integrable A μ := by
    refine hrhs_int.mono' hA_meas.aestronglyMeasurable ?_
    filter_upwards [hae_pt] with ω _
    have hA_nn : 0 ≤ A ω := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (by positivity) (stepSize_pos P O hG₀ hα K R _ t m).le)
        (gradProxySq_nonneg P O G₀ α K R _ t m)
    rwa [Real.norm_of_nonneg hA_nn]
  have hmono := integral_mono_ae hA_int hrhs_int hae_pt
  change ∫ ω, A ω ∂μ ≤ ∫ ω, ∑ m : Fin M, (P.domRadius / α) * (8 * guessRatio G G₀ * G +
      3 * Real.sqrt (∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)) ∂μ
    at hmono
  rw [integral_finsetSum Finset.univ fun m _ ↦ hm_int m] at hmono
  have hm_bd : ∀ m : Fin M, ∫ ω, (P.domRadius / α) * (8 * guessRatio G G₀ * G +
      3 * Real.sqrt (∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)) ∂μ ≤
      (P.domRadius / α) * (8 * guessRatio G G₀ * G + 3 * cumGradNorm P O G₀ α K R T μ ξ m₀) := by
    intro m
    rw [integral_const_mul,
      integral_add (integrable_const (8 * guessRatio G G₀ * G)) ((hsqrt_int m).const_mul 3),
      integral_const, integral_const_mul]
    simp only [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg P.domRadius_pos.le hα.le)
    have hcum := integral_sqrt_sum_gradProxySq_le_cumGradNorm (K := K) (R := R)
      hG₀ hα hG T hMeas hLaw m
    rw [cumGradNorm_eq T hIndep hLaw m m₀] at hcum; linarith
  calc ∫ ω, A ω ∂μ
      ≤ ∑ m : Fin M, ∫ ω, (P.domRadius / α) * (8 * guessRatio G G₀ * G + 3 * Real.sqrt
          (∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R (fun q ↦ ξ q ω) t m)) ∂μ := hmono
    _ ≤ ∑ _m : Fin M, (P.domRadius / α) *
          (8 * guessRatio G G₀ * G + 3 * cumGradNorm P O G₀ α K R T μ ξ m₀) :=
        Finset.sum_le_sum fun m _ ↦ hm_bd m
    _ = 8 * guessRatio G G₀ * P.domRadius * (M : ℝ) * G / α +
          3 * P.domRadius * (M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ m₀ / α := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end WorkerSymmetryAndStepA

end StochasticAnalysis

end Papers.arxiv_2106_10022
