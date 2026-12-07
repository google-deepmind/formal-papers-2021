module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pakman, Amin Nejatbakhsh, Dar Gilboa,
   Abdullah Makkeh, Luca Mazzucato, Michael Wibral, Elad Schneidman, "Estimating the Unique
   Information of Continuous Variables", arXiv:2102.00218 (v5),
   https://arxiv.org/abs/2102.00218. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00218.CopulaParametrization

import PaperLib.Probability.Copula.Gaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Quantile

/-!
# Pair-Copula Decomposition and Conditional-Copula Parametrization

This module formalizes the bivariate pair-copula decomposition of trivariate probability densities
and Proposition 2 from Section 3.1 of Pakman et al., proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_00218.copulaDensityCondCdf`,
  `Papers.arxiv_2102_00218.copulaDensityCondQuantile`: conditional CDF
  `u_{i|y} = F(u_i | u_y) = ∫ t in 0..u_i, c₂(u_y, t)` and conditional quantile inverse on
  `(0, 1)`, together with differentiability, `∂ C(u_y, u) / ∂ u_y` derivative identity,
  bijectivity on `(0, 1)`, and change-of-variables pushforward lemmas.
* `Papers.arxiv_2102_00218.pairCopulaDensity₃`,
  `Papers.arxiv_2102_00218.condPairCopula`: trivariate pair-copula density
  `c_{y₁}(u_y, u₁) c_{y₂}(u_y, u₂) θ(u_y)(u_{1|y}, u_{2|y})` and conditional copula extraction.

## Source correspondence

* `arXiv:2102.00218v5`, `unique_info_camera_ready.tex:538-632`:
  * ``, ``–``, ``,
    `` (lines 540–584).
  * Proposition 2 and `` (lines 599–632).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00218

open Filter Function MeasureTheory InformationTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section ConditionalCdf

/-- Conditional CDF `F(u | u_y) = ∫ t in 0..u, c₂(u_y, t)` of a bivariate copula density `c₂`. -/
noncomputable def copulaDensityCondCdf (c₂ : ℝ × ℝ → ℝ) (u_y u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, c₂ (u_y, t)

theorem copulaDensityCondCdf_def (c₂ : ℝ × ℝ → ℝ) (u_y : ℝ) :
    copulaDensityCondCdf c₂ u_y = fun u ↦ ∫ t in (0 : ℝ)..u, c₂ (u_y, t) := (rfl)

@[simp, grind =]
theorem copulaDensityCondCdf_apply (c₂ : ℝ × ℝ → ℝ) (u_y u : ℝ) :
    copulaDensityCondCdf c₂ u_y u = ∫ t in (0 : ℝ)..u, c₂ (u_y, t) := (rfl)

theorem copulaDensityCondCdf_zero (c₂ : ℝ × ℝ → ℝ) (u_y : ℝ) :
    copulaDensityCondCdf c₂ u_y 0 = 0 := by
  rw [copulaDensityCondCdf_apply, intervalIntegral.integral_same]

theorem copulaDensityCondCdf_of_nonpos {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (u_y : ℝ) {u : ℝ} (hu : u ≤ 0) : copulaDensityCondCdf c₂ u_y u = 0 := by
  rw [copulaDensityCondCdf_apply, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le hu, setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      hc₂.eq_zero_of_notMem (p := (u_y, t)) fun h ↦ (h.2.1.trans_le ht.2).false,
    integral_zero, neg_zero]

theorem copulaDensityCondCdf_one {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) : copulaDensityCondCdf c₂ u_y 1 = 1 := by
  rw [copulaDensityCondCdf_apply, hc₂.integral_right hu_y]

theorem copulaDensityCondCdf_of_one_le {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    {u_y u : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (hu : 1 ≤ u) :
    copulaDensityCondCdf c₂ u_y u = 1 := by
  rw [copulaDensityCondCdf_apply, ← intervalIntegral.integral_add_adjacent_intervals
      (hc₂.integrable_right u_y).intervalIntegrable (hc₂.integrable_right u_y).intervalIntegrable,
    hc₂.integral_right hu_y, intervalIntegral.integral_of_le hu, setIntegral_congr_fun
      measurableSet_Ioc fun t ht ↦ hc₂.eq_zero_of_notMem (p := (u_y, t)) fun h ↦
        (ht.1.trans h.2.2).false, integral_zero, add_zero]

theorem copulaDensityCondCdf_of_notMem {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    {u_y : ℝ} (hu_y : u_y ∉ Ioo (0 : ℝ) 1) (u : ℝ) : copulaDensityCondCdf c₂ u_y u = 0 := by
  rw [copulaDensityCondCdf_apply, show (fun t ↦ c₂ (u_y, t)) = fun _ ↦ (0 : ℝ) from
    funext fun t ↦ hc₂.eq_zero_of_notMem (p := (u_y, t)) fun h ↦ hu_y h.1]
  simp

theorem monotone_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (u_y : ℝ) : Monotone (copulaDensityCondCdf c₂ u_y) := fun _ _ hab ↦ by
  rw [copulaDensityCondCdf_apply, copulaDensityCondCdf_apply, ← sub_nonneg,
    intervalIntegral.integral_interval_sub_left
      (hc₂.integrable_right u_y).intervalIntegrable (hc₂.integrable_right u_y).intervalIntegrable]
  exact intervalIntegral.integral_nonneg hab fun t _ ↦ hc₂.nonneg (u_y, t)

theorem continuous_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (u_y : ℝ) : Continuous (copulaDensityCondCdf c₂ u_y) := by
  rw [copulaDensityCondCdf_def]; exact (hc₂.integrable_right u_y).continuous_primitive 0

theorem isUnitCdf_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) : IsUnitCdf (copulaDensityCondCdf c₂ u_y) :=
  isUnitCdf_iff.mpr ⟨monotone_copulaDensityCondCdf hc₂ u_y,
    fun _ ↦ (continuous_copulaDensityCondCdf hc₂ u_y).continuousAt.continuousWithinAt,
    fun _ hx ↦ copulaDensityCondCdf_of_nonpos hc₂ u_y hx.le,
    fun _ hx ↦ copulaDensityCondCdf_of_one_le hc₂ hu_y hx⟩

theorem copulaDensityCondCdf_mem_Icc {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (u_y u : ℝ) : copulaDensityCondCdf c₂ u_y u ∈ Icc (0 : ℝ) 1 := by
  by_cases hu_y : u_y ∈ Ioo (0 : ℝ) 1
  · exact (isUnitCdf_copulaDensityCondCdf hc₂ hu_y).mem_Icc u
  · rw [copulaDensityCondCdf_of_notMem hc₂ hu_y u]; exact ⟨le_rfl, zero_le_one⟩

theorem measurable_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂) :
    Measurable (fun p : ℝ × ℝ ↦ copulaDensityCondCdf c₂ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ copulaDensityCondCdf c₂ p.1 p.2) =
      fun p : ℝ × ℝ ↦ if (0 : ℝ) < p.2 then
        ∫ t : ℝ, (if 0 < t ∧ t ≤ p.2 then c₂ (p.1, t) else 0) else 0 := by
    ext ⟨u_y, u⟩; split_ifs with hu
    · rw [copulaDensityCondCdf_apply, intervalIntegral.integral_of_le hu.le,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext t; by_cases h1 : 0 < t <;> by_cases h2 : t ≤ u <;> simp [mem_Ioc, h1, h2]
    · exact copulaDensityCondCdf_of_nonpos hc₂ u_y (not_lt.mp hu)
  rw [heq]; refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_const
  exact (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
    (hc₂.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    measurable_const).stronglyMeasurable.integral_prod_right.measurable

theorem continuousOn_copulaDensityCondCdf_left {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) (u : ℝ) :
    ContinuousOn (fun u_y ↦ copulaDensityCondCdf c₂ u_y u) (Ioo (0 : ℝ) 1) := by
  intro u₀ hu₀; refine ContinuousAt.continuousWithinAt ?_
  rcases le_or_gt u 0 with hu0 | hu0
  · exact (show (fun u_y ↦ copulaDensityCondCdf c₂ u_y u) = 0 from
      funext fun s ↦ copulaDensityCondCdf_of_nonpos hc₂ s hu0) ▸ continuousAt_const
  rcases le_or_gt 1 u with hu1 | hu1
  · exact (continuousAt_congr <| Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu₀)
      fun s hs ↦ copulaDensityCondCdf_of_one_le hc₂ hs hu1).mpr continuousAt_const
  have hm_sub : ∀ s : ℝ, Measurable (fun t ↦ max (c₂ (u₀, t) - c₂ (s, t)) 0) := fun s ↦
    ((hc₂.measurable.comp (measurable_const.prodMk measurable_id)).sub
      (hc₂.measurable.comp (measurable_const.prodMk measurable_id))).max measurable_const
  have hpos_tend :
      Tendsto (fun s ↦ ∫ t in Ioo (0 : ℝ) 1, max (c₂ (u₀, t) - c₂ (s, t)) 0) (𝓝 u₀) (𝓝 0) := by
    have htend : Tendsto (fun s ↦ ∫ t in Ioo (0 : ℝ) 1, max (c₂ (u₀, t) - c₂ (s, t)) 0)
        (𝓝 u₀) (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ c₂ (u₀, t))
        (Eventually.of_forall fun s ↦ (hm_sub s).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ae_restrict_of_ae (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (sub_le_self _ (hc₂.nonneg (s, t))) (hc₂.nonneg (u₀, t))))
        (hc₂.integrable_right u₀).integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpt : Tendsto (fun s ↦ c₂ (s, t)) (𝓝 u₀) (𝓝 (c₂ (u₀, t))) :=
        (hcont.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hu₀, ht⟩)).tendsto.comp
          (continuousAt_id.prodMk (continuousAt_const (y := t))).tendsto
      simpa using ((tendsto_const_nhds (x := c₂ (u₀, t))).sub hpt).max
        (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using htend
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hpos_tend) ε hε, isOpen_Ioo.mem_nhds hu₀] with s hs hsm
  have h_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, max (c₂ (u₀, t) - c₂ (s, t)) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn] at hs
  have hint_max : IntegrableOn (fun t ↦ max (c₂ (u₀, t) - c₂ (s, t)) 0) (Ioo (0 : ℝ) 1) :=
    (((hc₂.integrable_right u₀).sub (hc₂.integrable_right s)).pos_part).integrableOn
  have hint_max_ioc : IntegrableOn (fun t ↦ max (c₂ (u₀, t) - c₂ (s, t)) 0) (Ioc (0 : ℝ) 1) :=
    hint_max.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hint_sub : IntegrableOn (fun t ↦ c₂ (u₀, t) - c₂ (s, t)) (Ioc (0 : ℝ) 1) :=
    ((hc₂.integrable_right u₀).sub (hc₂.integrable_right s)).integrableOn
  have h_bnd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∫ t in a..b, c₂ (u₀, t) - c₂ (s, t)) ≤
        ∫ t in Ioo (0 : ℝ) 1, max (c₂ (u₀, t) - c₂ (s, t)) 0 := fun a b ha hab hb ↦ by
    rw [intervalIntegral.integral_of_le hab]
    calc (∫ t in Ioc a b, c₂ (u₀, t) - c₂ (s, t))
        ≤ ∫ t in Ioc a b, max (c₂ (u₀, t) - c₂ (s, t)) 0 :=
          setIntegral_mono_on (hint_sub.mono_set (Ioc_subset_Ioc ha hb))
            (hint_max_ioc.mono_set (Ioc_subset_Ioc ha hb)) measurableSet_Ioc fun t _ ↦
            le_max_left _ _
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, max (c₂ (u₀, t) - c₂ (s, t)) 0 :=
          setIntegral_mono_set hint_max_ioc (Eventually.of_forall fun _ ↦ le_max_right _ _)
            (Eventually.of_forall fun _ ht ↦ Ioc_subset_Ioc ha hb ht)
      _ = ∫ t in Ioo (0 : ℝ) 1, max (c₂ (u₀, t) - c₂ (s, t)) 0 :=
          (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
  have h1 : copulaDensityCondCdf c₂ u₀ u - copulaDensityCondCdf c₂ s u ≤
      ∫ t in Ioo (0 : ℝ) 1, max (c₂ (u₀, t) - c₂ (s, t)) 0 := by
    rw [copulaDensityCondCdf_apply, copulaDensityCondCdf_apply, ← intervalIntegral.integral_sub
      (hc₂.integrable_right u₀).intervalIntegrable (hc₂.integrable_right s).intervalIntegrable]
    exact h_bnd 0 u le_rfl hu0.le hu1.le
  have h2 : copulaDensityCondCdf c₂ s u - copulaDensityCondCdf c₂ u₀ u ≤
      ∫ t in Ioo (0 : ℝ) 1, max (c₂ (u₀, t) - c₂ (s, t)) 0 := by
    have hsplit : ∀ a ∈ Ioo (0 : ℝ) 1,
        1 - copulaDensityCondCdf c₂ a u = ∫ t in u..1, c₂ (a, t) := fun a ha ↦ by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hc₂.integrable_right a).intervalIntegrable (hc₂.integrable_right a).intervalIntegrable
        (a := (0 : ℝ)) (b := u) (c := 1)
      rw [hc₂.integral_right ha, ← copulaDensityCondCdf_apply] at h; linarith
    rw [show copulaDensityCondCdf c₂ s u - copulaDensityCondCdf c₂ u₀ u =
        (1 - copulaDensityCondCdf c₂ u₀ u) - (1 - copulaDensityCondCdf c₂ s u) from by ring,
      hsplit u₀ hu₀, hsplit s hsm, ← intervalIntegral.integral_sub
        (hc₂.integrable_right u₀).intervalIntegrable (hc₂.integrable_right s).intervalIntegrable]
    exact h_bnd u 1 hu0.le hu1.le le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨lt_of_le_of_lt h2 hs, lt_of_le_of_lt h1 hs⟩

/-- **Conditional CDF as partial derivative of the bivariate copula CDF** (`eq:exp3`, line 565):
`∂/∂u_y (∫ s in 0..u_y, ∫ t in 0..u, c₂ (s, t)) = copulaDensityCondCdf c₂ u_y u`. -/
theorem hasDerivAt_copulaCdf_left {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    HasDerivAt (fun s ↦ ∫ s' in (0 : ℝ)..s, ∫ t in (0 : ℝ)..u, c₂ (s', t))
      (copulaDensityCondCdf c₂ u_y u) u_y := by
  have hm : Measurable (fun s' ↦ copulaDensityCondCdf c₂ s' u) :=
    (measurable_copulaDensityCondCdf hc₂).comp (measurable_id.prodMk measurable_const)
  have hint : IntervalIntegrable (fun s' ↦ copulaDensityCondCdf c₂ s' u) volume 0 u_y :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
      (Eventually.of_forall fun s' ↦ by
        dsimp only; have h := copulaDensityCondCdf_mem_Icc hc₂ s' u
        rw [Real.norm_of_nonneg h.1]; exact h.2)
  exact intervalIntegral.integral_hasDerivAt_right hint
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousOn_copulaDensityCondCdf_left hc₂ hcont u).continuousAt (isOpen_Ioo.mem_nhds hu_y))

/-- Differentiability of `copulaDensityCondCdf c₂ u_y` on `(0, 1)`. -/
theorem hasDerivAt_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    {u_y u : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (copulaDensityCondCdf c₂ u_y) (c₂ (u_y, u)) u := by
  rw [copulaDensityCondCdf_def]
  exact intervalIntegral.integral_hasDerivAt_right (hc₂.integrable_right u_y).intervalIntegrable
    ((hc₂.measurable.comp
      (measurable_const.prodMk measurable_id)).stronglyMeasurable.stronglyMeasurableAtFilter)
    ((hcont.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hu_y, hu⟩)).comp
      (continuousAt_const.prodMk continuousAt_id))

theorem strictMonoOn_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (copulaDensityCondCdf c₂ u_y) (Icc (0 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (continuous_copulaDensityCondCdf hc₂ u_y).continuousOn fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [(hasDerivAt_copulaDensityCondCdf hc₂ hcont hu_y hu).deriv]; exact hpos (u_y, u) ⟨hu_y, hu⟩

theorem copulaDensityCondCdf_mem_Ioo {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y u : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    copulaDensityCondCdf c₂ u_y u ∈ Ioo (0 : ℝ) 1 :=
  have hsm := strictMonoOn_copulaDensityCondCdf hc₂ hcont hpos hu_y
  ⟨(copulaDensityCondCdf_zero c₂ u_y) ▸ hsm ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hu) hu.1,
    (copulaDensityCondCdf_one hc₂ hu_y) ▸ hsm (Ioo_subset_Icc_self hu) ⟨zero_le_one, le_rfl⟩ hu.2⟩

theorem bijOn_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) :
    BijOn (copulaDensityCondCdf c₂ u_y) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := by
  refine ⟨fun u hu ↦ copulaDensityCondCdf_mem_Ioo hc₂ hcont hpos hu_y hu,
    (strictMonoOn_copulaDensityCondCdf hc₂ hcont hpos hu_y).injOn.mono Ioo_subset_Icc_self, ?_⟩
  have hiv := intermediate_value_Ioo (a := (0 : ℝ)) (b := 1) zero_le_one
    (continuous_copulaDensityCondCdf hc₂ u_y).continuousOn
  rwa [copulaDensityCondCdf_zero, copulaDensityCondCdf_one hc₂ hu_y] at hiv

/-- Conditional quantile inverse `F⁻¹(v | u_y)` of `c₂` conditioned on `u_y ∈ (0, 1)`. -/
noncomputable def copulaDensityCondQuantile (c₂ : ℝ × ℝ → ℝ) (u_y v : ℝ) : ℝ :=
  if u_y ∈ Ioo (0 : ℝ) 1 then unitQuantile (copulaDensityCondCdf c₂ u_y) v else 0

theorem copulaDensityCondQuantile_def (c₂ : ℝ × ℝ → ℝ) (u_y : ℝ) :
    copulaDensityCondQuantile c₂ u_y = fun v ↦
      if u_y ∈ Ioo (0 : ℝ) 1 then unitQuantile (copulaDensityCondCdf c₂ u_y) v else 0 := (rfl)

@[simp, grind =]
theorem copulaDensityCondQuantile_apply (c₂ : ℝ × ℝ → ℝ) (u_y v : ℝ) :
    copulaDensityCondQuantile c₂ u_y v =
      if u_y ∈ Ioo (0 : ℝ) 1 then unitQuantile (copulaDensityCondCdf c₂ u_y) v else 0 := (rfl)

theorem measurable_copulaDensityCondQuantile {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂) :
    Measurable (fun p : ℝ × ℝ ↦ copulaDensityCondQuantile c₂ p.1 p.2) := by
  let K : ℝ → ℝ → ℝ := fun u_y v ↦
    if u_y ∈ Ioo (0 : ℝ) 1 then copulaDensityCondCdf c₂ u_y v else cdf unitUniformMeasure v
  have hK_cdf : ∀ u_y, IsUnitCdf (K u_y) := fun u_y ↦ by
    dsimp only [K]; split_ifs with h
    · exact isUnitCdf_copulaDensityCondCdf hc₂ h
    · exact isUnitCdf_cdf_unitUniformMeasure
  have hq := measurable_unitQuantile_uncurry hK_cdf fun v ↦ Measurable.ite measurableSet_Ioo
    ((measurable_copulaDensityCondCdf hc₂).comp (measurable_id.prodMk measurable_const))
    measurable_const
  rw [show (fun p : ℝ × ℝ ↦ copulaDensityCondQuantile c₂ p.1 p.2) =
      fun p : ℝ × ℝ ↦ if p.1 ∈ Ioo (0 : ℝ) 1 then unitQuantile (K p.1) p.2 else 0 from by
    ext ⟨u_y, v⟩; by_cases hu : u_y ∈ Ioo (0 : ℝ) 1
    · have hK : K u_y = copulaDensityCondCdf c₂ u_y :=
        funext fun t ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
      simp [hu, hK]
    · simp [hu]]
  exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst) hq measurable_const

theorem copulaDensityCondQuantile_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ}
    (hc₂ : IsCopulaDensity₂ c₂) (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y u : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    copulaDensityCondQuantile c₂ u_y (copulaDensityCondCdf c₂ u_y u) = u := by
  rw [copulaDensityCondQuantile_apply, ite_eq_left_iff.mpr fun h ↦ absurd hu_y h]
  have hF := isUnitCdf_copulaDensityCondCdf hc₂ hu_y
  have hFu := copulaDensityCondCdf_mem_Ioo hc₂ hcont hpos hu_y hu
  refine le_antisymm ((unitQuantile_le_iff hF hFu.2.le (Ioo_subset_Icc_self hu)).mpr le_rfl) ?_
  by_contra hlt; push Not at hlt
  exact ((strictMonoOn_copulaDensityCondCdf hc₂ hcont hpos hu_y)
    (unitQuantile_mem_Icc hF _) (Ioo_subset_Icc_self hu) hlt).not_ge
    (le_apply_unitQuantile hF hFu.2.le)

theorem copulaDensityCondCdf_copulaDensityCondQuantile {c₂ : ℝ × ℝ → ℝ}
    (hc₂ : IsCopulaDensity₂ c₂) (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y v : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    copulaDensityCondCdf c₂ u_y (copulaDensityCondQuantile c₂ u_y v) = v := by
  obtain ⟨u, hu, rfl⟩ := (bijOn_copulaDensityCondCdf hc₂ hcont hpos hu_y).surjOn hv
  rw [copulaDensityCondQuantile_copulaDensityCondCdf hc₂ hcont hpos hu_y hu]

theorem copulaDensityCondQuantile_mem_Ioo {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y v : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    copulaDensityCondQuantile c₂ u_y v ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨u, hu, rfl⟩ := (bijOn_copulaDensityCondCdf hc₂ hcont hpos hu_y).surjOn hv
  rwa [copulaDensityCondQuantile_copulaDensityCondCdf hc₂ hcont hpos hu_y hu]

theorem map_withDensity_copulaDensityCondCdf_mul {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (g : ℝ → ℝ≥0∞) :
    ((volume : Measure ℝ).withDensity fun u ↦
        ENNReal.ofReal (c₂ (u_y, u)) * g (copulaDensityCondCdf c₂ u_y u)).map
        (copulaDensityCondCdf c₂ u_y) = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity g := by
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (φ := copulaDensityCondCdf c₂ u_y) (φ' := fun u ↦ c₂ (u_y, u)) (f := g) measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_copulaDensityCondCdf hc₂ hcont hu_y hu).hasDerivWithinAt)
    ((strictMonoOn_copulaDensityCondCdf hc₂ hcont hpos hu_y).injOn.mono Ioo_subset_Icc_self)
  rw [(bijOn_copulaDensityCondCdf hc₂ hcont hpos hu_y).image_eq] at hcov
  have hwd : ((volume : Measure ℝ).withDensity fun u ↦
        ENNReal.ofReal (c₂ (u_y, u)) * g (copulaDensityCondCdf c₂ u_y u)) =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u ↦
        ENNReal.ofReal |c₂ (u_y, u)| * g (copulaDensityCondCdf c₂ u_y u) := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
      show (fun u ↦ ENNReal.ofReal (c₂ (u_y, u)) * g (copulaDensityCondCdf c₂ u_y u)) =
        (Ioo (0 : ℝ) 1).indicator
          (fun u ↦ ENNReal.ofReal |c₂ (u_y, u)| * g (copulaDensityCondCdf c₂ u_y u)) from by
        ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;>
          simp [hu, hc₂.eq_zero_of_notMem (p := (u_y, u)), abs_of_nonneg (hc₂.nonneg _)],
      setLIntegral_indicator measurableSet_Ioo, inter_comm]
  rw [hwd, hcov]

theorem map_withDensity_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) :
    ((volume : Measure ℝ).withDensity fun u ↦ ENNReal.ofReal (c₂ (u_y, u))).map
        (copulaDensityCondCdf c₂ u_y) = volume.restrict (Ioo (0 : ℝ) 1) := by
  simpa only [mul_one, show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] using
    map_withDensity_copulaDensityCondCdf_mul hc₂ hcont hpos hu_y (fun _ ↦ 1)

theorem measurePreserving_copulaDensityCondCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) :
    MeasurePreserving (copulaDensityCondCdf c₂ u_y)
      ((volume : Measure ℝ).withDensity fun u ↦ ENNReal.ofReal (c₂ (u_y, u)))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨(continuous_copulaDensityCondCdf hc₂ u_y).measurable,
    map_withDensity_copulaDensityCondCdf hc₂ hcont hpos hu_y⟩

theorem measurePreserving_copulaDensityCondQuantile {c₂ : ℝ × ℝ → ℝ}
    (hc₂ : IsCopulaDensity₂ c₂) (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) :
    MeasurePreserving (copulaDensityCondQuantile c₂ u_y) (volume.restrict (Ioo (0 : ℝ) 1))
      ((volume : Measure ℝ).withDensity fun u ↦ ENNReal.ofReal (c₂ (u_y, u))) := by
  let μ : Measure ℝ := volume.withDensity fun u ↦ ENNReal.ofReal (c₂ (u_y, u))
  have hQ_m : Measurable (copulaDensityCondQuantile c₂ u_y) :=
    (measurable_copulaDensityCondQuantile hc₂).comp (measurable_const.prodMk measurable_id)
  refine ⟨hQ_m, ?_⟩
  rw [← map_withDensity_copulaDensityCondCdf hc₂ hcont hpos hu_y,
    Measure.map_map hQ_m (continuous_copulaDensityCondCdf hc₂ u_y).measurable]
  have hae : (copulaDensityCondQuantile c₂ u_y ∘ copulaDensityCondCdf c₂ u_y) =ᵐ[μ] id := by
    have hcomp : μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo.compl, setLIntegral_congr_fun
        measurableSet_Ioo.compl (g := fun _ ↦ (0 : ℝ≥0∞)) (fun u hu ↦ by
          simp [hc₂.eq_zero_of_notMem (p := (u_y, u)) (fun h ↦ hu h.2)]), lintegral_zero]
    filter_upwards [ae_iff.mpr hcomp] with u hu
    exact copulaDensityCondQuantile_copulaDensityCondCdf hc₂ hcont hpos hu_y hu
  rw [Measure.map_congr hae, Measure.map_id]

private lemma lintegral_Ioo_comp_condCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ≥0∞} (_ : Measurable g) :
    ∫⁻ v in Ioo (0 : ℝ) 1, g v =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (c₂ (u_y, u)) * g (copulaDensityCondCdf c₂ u_y u) := by
  have h := congrArg (fun ν : Measure ℝ ↦ ν univ)
    (map_withDensity_copulaDensityCondCdf_mul hc₂ hcont hpos hu_y g)
  rw [Measure.map_apply (continuous_copulaDensityCondCdf hc₂ u_y).measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  rw [← h, ← lintegral_indicator measurableSet_Ioo]; congr 1; ext u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> simp [hu, hc₂.eq_zero_of_notMem (p := (u_y, u))]

private lemma lintegral_Ioo_comp_condQuantile {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in Ioo (0 : ℝ) 1, f (copulaDensityCondQuantile c₂ u_y v) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (c₂ (u_y, u)) * f u := by
  have hQ_m : Measurable (copulaDensityCondQuantile c₂ u_y) :=
    (measurable_copulaDensityCondQuantile hc₂).comp (measurable_const.prodMk measurable_id)
  have h1 : ∫⁻ v in Ioo (0 : ℝ) 1, f (copulaDensityCondQuantile c₂ u_y v) =
      ∫⁻ u, f u ∂(volume.withDensity fun u ↦ ENNReal.ofReal (c₂ (u_y, u))) := by
    rw [← (measurePreserving_copulaDensityCondQuantile hc₂ hcont hpos hu_y).map_eq,
      lintegral_map hf hQ_m]
  rw [h1, lintegral_withDensity_eq_lintegral_mul volume
    (f := fun u ↦ ENNReal.ofReal (c₂ (u_y, u)))
    (hc₂.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal hf,
    ← lintegral_indicator measurableSet_Ioo]
  congr 1; ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;>
    simp [hu, hc₂.eq_zero_of_notMem (p := (u_y, u))]

private lemma intervalIntegral_mul_condCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo (0 : ℝ) 1)) :
    Integrable (fun u ↦ c₂ (u_y, u) * g (copulaDensityCondCdf c₂ u_y u)) volume ∧
      (∫ u in (0 : ℝ)..1, c₂ (u_y, u) * g (copulaDensityCondCdf c₂ u_y u)) =
        ∫ v in (0 : ℝ)..1, g v := by
  let μ : Measure ℝ := volume.withDensity fun u ↦ ENNReal.ofReal (c₂ (u_y, u))
  have hF_m := (continuous_copulaDensityCondCdf hc₂ u_y).measurable
  have hmap := map_withDensity_copulaDensityCondCdf hc₂ hcont hpos hu_y
  have hc_m : Measurable (fun u ↦ ENNReal.ofReal (c₂ (u_y, u))) :=
    (hc₂.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hg_comp : Integrable (fun u ↦ g (copulaDensityCondCdf c₂ u_y u)) μ :=
    (integrable_map_measure (hmap.symm ▸ hg.aestronglyMeasurable) hF_m.aemeasurable).mp
      (hmap.symm ▸ hg)
  have hint : Integrable (fun u ↦ c₂ (u_y, u) * g (copulaDensityCondCdf c₂ u_y u)) volume :=
    ((integrable_withDensity_iff hc_m
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hg_comp).congr
      (Eventually.of_forall fun u ↦ by simp [ENNReal.toReal_ofReal (hc₂.nonneg _), mul_comm])
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ by
      simp [hc₂.eq_zero_of_notMem (p := (u_y, u)) (fun h ↦ hu h.2)]),
    show (fun u ↦ c₂ (u_y, u) * g (copulaDensityCondCdf c₂ u_y u)) =
      fun u ↦ (ENNReal.ofReal (c₂ (u_y, u))).toReal • g (copulaDensityCondCdf c₂ u_y u) from
      funext fun u ↦ by rw [ENNReal.toReal_ofReal (hc₂.nonneg _), smul_eq_mul],
    ← integral_withDensity_eq_integral_toReal_smul hc_m
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _,
    ← integral_map hF_m.aemeasurable (hmap.symm ▸ hg.aestronglyMeasurable), hmap,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integrableOn_Ioo_of_intervalIntegral_ne_zero {f : ℝ → ℝ}
    (hf : ∫ u in (0 : ℝ)..1, f u ≠ 0) : IntegrableOn f (Ioo (0 : ℝ) 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (by_contra fun h ↦ hf (intervalIntegral.integral_undef h))).congr_set_ae Ioo_ae_eq_Ioc

private lemma intervalIntegral_condQuantile {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf_int : IntegrableOn (fun u ↦ c₂ (u_y, u) * f u) (Ioo (0 : ℝ) 1)) :
    (∫ v in (0 : ℝ)..1, f (copulaDensityCondQuantile c₂ u_y v)) =
      ∫ u in (0 : ℝ)..1, c₂ (u_y, u) * f u := by
  let μ : Measure ℝ := volume.withDensity fun u ↦ ENNReal.ofReal (c₂ (u_y, u))
  have hc_m : Measurable (fun u ↦ ENNReal.ofReal (c₂ (u_y, u))) :=
    (hc₂.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hint_all : Integrable (fun u ↦ c₂ (u_y, u) * f u) volume := by
    rw [show (fun u ↦ c₂ (u_y, u) * f u) = (Ioo (0 : ℝ) 1).indicator (fun u ↦ c₂ (u_y, u) * f u)
      from by ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> simp [hu, hc₂.eq_zero_of_notMem]]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hf_int
  have hf_mu : Integrable f μ := (integrable_withDensity_iff hc_m
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr (hint_all.congr
      (Eventually.of_forall fun u ↦ by simp [ENNReal.toReal_ofReal (hc₂.nonneg _), mul_comm]))
  have hQ_m : Measurable (copulaDensityCondQuantile c₂ u_y) :=
    (measurable_copulaDensityCondQuantile hc₂).comp (measurable_const.prodMk measurable_id)
  have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (copulaDensityCondQuantile c₂ u_y) = μ :=
    (measurePreserving_copulaDensityCondQuantile hc₂ hcont hpos hu_y).map_eq
  have him := integral_map hQ_m.aemeasurable (hmap ▸ hf_mu.aestronglyMeasurable)
  rw [hmap] at him
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← him,
    integral_withDensity_eq_integral_toReal_smul hc_m
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f,
    show (fun u ↦ (ENNReal.ofReal (c₂ (u_y, u))).toReal • f u) = fun u ↦ c₂ (u_y, u) * f u from
      funext fun u ↦ by rw [ENNReal.toReal_ofReal (hc₂.nonneg _), smul_eq_mul],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0 : ℝ) 1) (fun u hu ↦ by
      simp [hc₂.eq_zero_of_notMem (p := (u_y, u)) (fun h ↦ hu h.2)]),
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_Ioo_prod_mul_condCdf {c₁ c₂ : ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c₁) (hcont₁ : ContinuousOn c₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₁ p)
    (hc₂ : IsCopulaDensity₂ c₂) (hcont₂ : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        c₁ (u_y, p.1) * c₂ (u_y, p.2) *
          g (copulaDensityCondCdf c₁ u_y p.1, copulaDensityCondCdf c₂ u_y p.2)) =
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g q := by
  let μ₁ : Measure ℝ := volume.withDensity fun u₁ ↦ ENNReal.ofReal (c₁ (u_y, u₁))
  let μ₂ : Measure ℝ := volume.withDensity fun u₂ ↦ ENNReal.ofReal (c₂ (u_y, u₂))
  let Φ : ℝ × ℝ → ℝ × ℝ := Prod.map (copulaDensityCondCdf c₁ u_y) (copulaDensityCondCdf c₂ u_y)
  have hF₁_m := (continuous_copulaDensityCondCdf hc₁ u_y).measurable
  have hF₂_m := (continuous_copulaDensityCondCdf hc₂ u_y).measurable
  have hmap : (μ₁.prod μ₂).map Φ =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    rw [← Measure.map_prod_map μ₁ μ₂ hF₁_m hF₂_m,
      map_withDensity_copulaDensityCondCdf hc₁ hcont₁ hpos₁ hu_y,
      map_withDensity_copulaDensityCondCdf hc₂ hcont₂ hpos₂ hu_y,
      Measure.prod_restrict, Measure.volume_eq_prod]
  have hc₁_m : Measurable (fun u₁ ↦ ENNReal.ofReal (c₁ (u_y, u₁))) :=
    (hc₁.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hc₂_m : Measurable (fun u₂ ↦ ENNReal.ofReal (c₂ (u_y, u₂))) :=
    (hc₂.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hc12_m : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c₁ (u_y, p.1) * c₂ (u_y, p.2))) :=
    ((hc₁.measurable.comp (measurable_const.prodMk measurable_fst)).mul
      (hc₂.measurable.comp (measurable_const.prodMk measurable_snd))).ennreal_ofReal
  have hprod : μ₁.prod μ₂ = (volume : Measure (ℝ × ℝ)).withDensity
      fun p ↦ ENNReal.ofReal (c₁ (u_y, p.1) * c₂ (u_y, p.2)) := by
    rw [Measure.volume_eq_prod, prod_withDensity hc₁_m hc₂_m]
    congr 1; ext p; rw [ENNReal.ofReal_mul (hc₁.nonneg _)]
  have him := integral_map (hF₁_m.prodMap hF₂_m).aemeasurable (hmap ▸ hg.aestronglyMeasurable)
  rw [hmap] at him; rw [him, hprod, integral_withDensity_eq_integral_toReal_smul hc12_m
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun p ↦ g (Φ p)),
    show (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (c₁ (u_y, p.1) * c₂ (u_y, p.2))).toReal • g (Φ p)) =
      fun p ↦ c₁ (u_y, p.1) * c₂ (u_y, p.2) *
        g (copulaDensityCondCdf c₁ u_y p.1, copulaDensityCondCdf c₂ u_y p.2) from funext fun p ↦ by
          rw [ENNReal.toReal_ofReal (mul_nonneg (hc₁.nonneg _) (hc₂.nonneg _)), smul_eq_mul]; rfl]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
  by_cases h1 : p.1 ∈ Ioo (0 : ℝ) 1
  · simp [hc₂.eq_zero_of_notMem (p := (u_y, p.2)) (fun h ↦ hp ⟨h1, h.2⟩)]
  · simp [hc₁.eq_zero_of_notMem (p := (u_y, p.1)) (fun h ↦ h1 h.2)]

end ConditionalCdf

section PairCopulaDecomposition

/-- **Pair-copula trivariate density (`eq:full_c` / `eq:q_expansion`)**:
`c_y₁(u_y, u₁) * c_y₂(u_y, u₂) * θ(u_y)(F(u₁ | u_y), F(u₂ | u_y))` on `(0, 1)³` and `0` outside. -/
noncomputable def pairCopulaDensity₃ (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) :
    ℝ × ℝ × ℝ → ℝ := fun u ↦
  if u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then
    c_y₁ (u.1, u.2.1) * c_y₂ (u.1, u.2.2) *
      θ u.1 (copulaDensityCondCdf c_y₁ u.1 u.2.1, copulaDensityCondCdf c_y₂ u.1 u.2.2)
  else 0

theorem pairCopulaDensity₃_def (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) :
    pairCopulaDensity₃ c_y₁ c_y₂ θ = fun u ↦
      if u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then
        c_y₁ (u.1, u.2.1) * c_y₂ (u.1, u.2.2) *
          θ u.1 (copulaDensityCondCdf c_y₁ u.1 u.2.1, copulaDensityCondCdf c_y₂ u.1 u.2.2)
      else 0 := (rfl)

@[simp, grind =]
theorem pairCopulaDensity₃_of_mem_Ioo {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    {u : ℝ × ℝ × ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    pairCopulaDensity₃ c_y₁ c_y₂ θ u =
      c_y₁ (u.1, u.2.1) * c_y₂ (u.1, u.2.2) *
        θ u.1 (copulaDensityCondCdf c_y₁ u.1 u.2.1, copulaDensityCondCdf c_y₂ u.1 u.2.2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hu h

@[simp, grind =]
theorem pairCopulaDensity₃_of_notMem {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    {u : ℝ × ℝ × ℝ} (hu : u ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    pairCopulaDensity₃ c_y₁ c_y₂ θ u = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hu

theorem measurable_pairCopulaDensity₃ {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hc₂ : IsCopulaDensity₂ c_y₂)
    (hθ : Measurable (Function.uncurry θ)) : Measurable (pairCopulaDensity₃ c_y₁ c_y₂ θ) := by
  rw [pairCopulaDensity₃_def]
  refine Measurable.ite (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    ?_ measurable_const
  exact ((hc₁.measurable.comp (by fun_prop : Measurable fun u : ℝ × ℝ × ℝ ↦ (u.1, u.2.1))).mul
      (hc₂.measurable.comp (by fun_prop : Measurable fun u : ℝ × ℝ × ℝ ↦ (u.1, u.2.2)))).mul
    (hθ.comp (measurable_fst.prodMk
      (((measurable_copulaDensityCondCdf hc₁).comp
          (by fun_prop : Measurable fun u : ℝ × ℝ × ℝ ↦ (u.1, u.2.1))).prodMk
        ((measurable_copulaDensityCondCdf hc₂).comp
          (by fun_prop : Measurable fun u : ℝ × ℝ × ℝ ↦ (u.1, u.2.2))))))

theorem pairCopulaDensity₃_nonneg {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hc₂ : IsCopulaDensity₂ c_y₂)
    (hθ_nn : ∀ u_y ∈ Ioo (0 : ℝ) 1, ∀ v, 0 ≤ θ u_y v) (u : ℝ × ℝ × ℝ) :
    0 ≤ pairCopulaDensity₃ c_y₁ c_y₂ θ u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · rw [pairCopulaDensity₃_of_mem_Ioo hu]
    exact mul_nonneg (mul_nonneg (hc₁.nonneg _) (hc₂.nonneg _)) (hθ_nn u.1 hu.1 _)
  · rw [pairCopulaDensity₃_of_notMem hu]

/-- **Conditional pair-copula density** extracted from `c` and marginal densities `c_y₁, c_y₂`. -/
noncomputable def condPairCopula (c : ℝ × ℝ × ℝ → ℝ) (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (u_y : ℝ)
    (v : ℝ × ℝ) : ℝ :=
  if u_y ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then
    let u₁ := copulaDensityCondQuantile c_y₁ u_y v.1
    let u₂ := copulaDensityCondQuantile c_y₂ u_y v.2
    c (u_y, u₁, u₂) / (c_y₁ (u_y, u₁) * c_y₂ (u_y, u₂))
  else 0

theorem condPairCopula_def (c : ℝ × ℝ × ℝ → ℝ) (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (u_y : ℝ) :
    condPairCopula c c_y₁ c_y₂ u_y = fun v ↦
      if u_y ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then
        let u₁ := copulaDensityCondQuantile c_y₁ u_y v.1
        let u₂ := copulaDensityCondQuantile c_y₂ u_y v.2
        c (u_y, u₁, u₂) / (c_y₁ (u_y, u₁) * c_y₂ (u_y, u₂))
      else 0 := (rfl)

@[simp, grind =]
theorem condPairCopula_of_mem_Ioo {c : ℝ × ℝ × ℝ → ℝ} {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {u_y : ℝ}
    {v : ℝ × ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    condPairCopula c c_y₁ c_y₂ u_y v =
      c (u_y, copulaDensityCondQuantile c_y₁ u_y v.1, copulaDensityCondQuantile c_y₂ u_y v.2) /
        (c_y₁ (u_y, copulaDensityCondQuantile c_y₁ u_y v.1) *
          c_y₂ (u_y, copulaDensityCondQuantile c_y₂ u_y v.2)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu_y, hv⟩ h

@[grind =]
theorem condPairCopula_of_notMem {c : ℝ × ℝ × ℝ → ℝ} {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {u_y : ℝ}
    {v : ℝ × ℝ} (h : ¬(u_y ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    condPairCopula c c_y₁ c_y₂ u_y v = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

theorem measurable_condPairCopula {c : ℝ × ℝ × ℝ → ℝ} {c_y₁ c_y₂ : ℝ × ℝ → ℝ}
    (hc : Measurable c) (hc₁ : IsCopulaDensity₂ c_y₁) (hc₂ : IsCopulaDensity₂ c_y₂) :
    Measurable (Function.uncurry (condPairCopula c c_y₁ c_y₂)) := by
  have heq : Function.uncurry (condPairCopula c c_y₁ c_y₂) =
      fun q : ℝ × ℝ × ℝ ↦
        if q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then
          let u₁ := copulaDensityCondQuantile c_y₁ q.1 q.2.1
          let u₂ := copulaDensityCondQuantile c_y₂ q.1 q.2.2
          c (q.1, u₁, u₂) / (c_y₁ (q.1, u₁) * c_y₂ (q.1, u₂))
        else 0 := by ext ⟨u_y, v₁, v₂⟩; rfl
  rw [heq]; refine Measurable.ite ((measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_Ioo.prod measurableSet_Ioo).preimage measurable_snd)) ?_ measurable_const
  have hq1 := (measurable_copulaDensityCondQuantile hc₁).comp
    (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1))
  have hq2 := (measurable_copulaDensityCondQuantile hc₂).comp
    (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.2))
  exact (hc.comp (measurable_fst.prodMk (hq1.prodMk hq2))).div
    ((hc₁.measurable.comp (measurable_fst.prodMk hq1)).mul
      (hc₂.measurable.comp (measurable_fst.prodMk hq2)))

theorem condPairCopula_nonneg {c : ℝ × ℝ × ℝ → ℝ} {c_y₁ c_y₂ : ℝ × ℝ → ℝ}
    (hc_nn : ∀ u, 0 ≤ c u) (hc₁_nn : ∀ p, 0 ≤ c_y₁ p) (hc₂_nn : ∀ p, 0 ≤ c_y₂ p)
    (u_y : ℝ) (v : ℝ × ℝ) : 0 ≤ condPairCopula c c_y₁ c_y₂ u_y v := by
  by_cases h : u_y ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · rw [condPairCopula_of_mem_Ioo h.1 h.2]
    exact div_nonneg (hc_nn _) (mul_nonneg (hc₁_nn _) (hc₂_nn _))
  · rw [condPairCopula_of_notMem h]

end PairCopulaDecomposition

section PairCopulaValidity

private lemma integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_m : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_l : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤) : Integrable f μ := by
  refine ⟨hf_m.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, show (fun x ↦ ENNReal.ofReal ‖f x‖) =
    fun x ↦ ENNReal.ofReal (f x) from funext fun x ↦ by rw [Real.norm_of_nonneg (hf_nn x)]]
  exact hf_l

private lemma integral_Ioo_prod_eq_one_of_slice {g : ℝ × ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {u : ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ p, 0 ≤ g p)
    (hg_out : ∀ p, p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → g p = 0)
    (hc₂ : IsCopulaDensity₂ c₂) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hslice : ∀ u_y, ∫⁻ t : ℝ, ENNReal.ofReal (g (u_y, t)) = ENNReal.ofReal (c₂ (u_y, u))) :
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g p = 1 := by
  have hg_l : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g p) = 1 := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hg_m.ennreal_ofReal.aemeasurable]
    simp_rw [hslice]
    rw [← ofReal_integral_eq_lintegral_ofReal (hc₂.integrable_left u)
        (Eventually.of_forall fun _ ↦ hc₂.nonneg _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0 : ℝ) 1) fun u_y hu_y ↦
        hc₂.eq_zero_of_notMem (p := (u_y, u)) (fun h ↦ hu_y h.1),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      hc₂.integral_left hu, ENNReal.ofReal_one]
  have hg_int := integrable_of_lintegral_ofReal_lt_top hg_m hg_nn (hg_l ▸ ENNReal.one_lt_top)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg_out]
  have h := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)).trans hg_l)
  rwa [ENNReal.toReal_ofReal (integral_nonneg hg_nn), ENNReal.toReal_one] at h

private lemma pairCopulaDensity₃_slice₂_eq {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) (u_y u₁ : ℝ) :
    Integrable (fun u₂ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) volume ∧
      (∫ u₂ : ℝ, pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) = c_y₁ (u_y, u₁) ∧
      IsCopulaDensity₃.marginal₁₂ (pairCopulaDensity₃ c_y₁ c_y₂ θ) (u_y, u₁) =
        c_y₁ (u_y, u₁) := by
  by_cases hp : (u_y, u₁) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · have hv₁ := copulaDensityCondCdf_mem_Ioo hc₁ hcont₁ hpos₁ hp.1 hp.2
    have heq : (fun u₂ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) = fun u₂ ↦
        c_y₁ (u_y, u₁) * (c_y₂ (u_y, u₂) *
          θ u_y (copulaDensityCondCdf c_y₁ u_y u₁, copulaDensityCondCdf c_y₂ u_y u₂)) := by
      ext u₂; by_cases hu₂ : u₂ ∈ Ioo (0 : ℝ) 1
      · rw [pairCopulaDensity₃_of_mem_Ioo ⟨hp.1, hp.2, hu₂⟩, mul_assoc]
      · rw [pairCopulaDensity₃_of_notMem (fun h ↦ hu₂ h.2.2),
          hc₂.eq_zero_of_notMem (p := (u_y, u₂)) (fun h ↦ hu₂ h.2), zero_mul, mul_zero]
    have hiv := intervalIntegral_mul_condCdf hc₂ hcont₂ hpos₂ hp.1
      ((hθ u_y hp.1).integrable_right (copulaDensityCondCdf c_y₁ u_y u₁)).integrableOn
    have hmarg : IsCopulaDensity₃.marginal₁₂ (pairCopulaDensity₃ c_y₁ c_y₂ θ) (u_y, u₁) =
        c_y₁ (u_y, u₁) := by
      rw [IsCopulaDensity₃.marginal₁₂_def, heq, intervalIntegral.integral_const_mul, hiv.2,
        (hθ u_y hp.1).integral_right hv₁, mul_one]
    refine ⟨heq ▸ hiv.1.const_mul _, ?_, hmarg⟩
    rw [← hmarg, IsCopulaDensity₃.marginal₁₂_def, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u₂ hu₂ ↦
      pairCopulaDensity₃_of_notMem (fun h ↦ hu₂ h.2.2)).symm
  · have h0 : ∀ u₂, pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂) = 0 :=
      fun u₂ ↦ pairCopulaDensity₃_of_notMem fun h ↦ hp ⟨h.1, h.2.1⟩
    rw [hc₁.eq_zero_of_notMem hp]; simp [IsCopulaDensity₃.marginal₁₂_def, h0]

private lemma pairCopulaDensity₃_slice₃_eq {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) (u_y u₂ : ℝ) :
    Integrable (fun u₁ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) volume ∧
      (∫ u₁ : ℝ, pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) = c_y₂ (u_y, u₂) ∧
      IsCopulaDensity₃.marginal₁₃ (pairCopulaDensity₃ c_y₁ c_y₂ θ) (u_y, u₂) =
        c_y₂ (u_y, u₂) := by
  by_cases hp : (u_y, u₂) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · have hv₂ := copulaDensityCondCdf_mem_Ioo hc₂ hcont₂ hpos₂ hp.1 hp.2
    have heq : (fun u₁ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) = fun u₁ ↦
        c_y₂ (u_y, u₂) * (c_y₁ (u_y, u₁) *
          θ u_y (copulaDensityCondCdf c_y₁ u_y u₁, copulaDensityCondCdf c_y₂ u_y u₂)) := by
      ext u₁; by_cases hu₁ : u₁ ∈ Ioo (0 : ℝ) 1
      · rw [pairCopulaDensity₃_of_mem_Ioo ⟨hp.1, hu₁, hp.2⟩]; ring
      · rw [pairCopulaDensity₃_of_notMem (fun h ↦ hu₁ h.2.1),
          hc₁.eq_zero_of_notMem (p := (u_y, u₁)) (fun h ↦ hu₁ h.2), zero_mul, mul_zero]
    have hiv := intervalIntegral_mul_condCdf hc₁ hcont₁ hpos₁ hp.1
      ((hθ u_y hp.1).integrable_left (copulaDensityCondCdf c_y₂ u_y u₂)).integrableOn
    have hmarg : IsCopulaDensity₃.marginal₁₃ (pairCopulaDensity₃ c_y₁ c_y₂ θ) (u_y, u₂) =
        c_y₂ (u_y, u₂) := by
      rw [IsCopulaDensity₃.marginal₁₃_def, heq, intervalIntegral.integral_const_mul, hiv.2,
        (hθ u_y hp.1).integral_left hv₂, mul_one]
    refine ⟨heq ▸ hiv.1.const_mul _, ?_, hmarg⟩
    rw [← hmarg, IsCopulaDensity₃.marginal₁₃_def, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u₁ hu₁ ↦
      pairCopulaDensity₃_of_notMem (fun h ↦ hu₁ h.2.1)).symm
  · have h0 : ∀ u₁, pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂) = 0 :=
      fun u₁ ↦ pairCopulaDensity₃_of_notMem fun h ↦ hp ⟨h.1, h.2.2⟩
    rw [hc₂.eq_zero_of_notMem hp]; simp [IsCopulaDensity₃.marginal₁₃_def, h0]

/-- Integrating out `u₂` from `pairCopulaDensity₃ c_y₁ c_y₂ θ` recovers the `(u_y, u₁)` marginal
copula density `c_y₁`. -/
theorem marginal₁₂_pairCopulaDensity₃ {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) (p : ℝ × ℝ) :
    IsCopulaDensity₃.marginal₁₂ (pairCopulaDensity₃ c_y₁ c_y₂ θ) p = c_y₁ p :=
  (pairCopulaDensity₃_slice₂_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ p.1 p.2).2.2

/-- Integrating out `u₁` from `pairCopulaDensity₃ c_y₁ c_y₂ θ` recovers the `(u_y, u₂)` marginal
copula density `c_y₂`. -/
theorem marginal₁₃_pairCopulaDensity₃ {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) (p : ℝ × ℝ) :
    IsCopulaDensity₃.marginal₁₃ (pairCopulaDensity₃ c_y₁ c_y₂ θ) p = c_y₂ p :=
  (pairCopulaDensity₃_slice₃_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ p.1 p.2).2.2

/-- Validity of the pair-copula construction (`eq:full_c` / `eq:q_expansion`):
`pairCopulaDensity₃` defines a valid trivariate copula density `IsCopulaDensity₃`. -/
theorem isCopulaDensity₃_pairCopulaDensity₃ {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_meas : Measurable (Function.uncurry θ))
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) :
    IsCopulaDensity₃ (pairCopulaDensity₃ c_y₁ c_y₂ θ) := by
  have hc_m := measurable_pairCopulaDensity₃ hc₁ hc₂ hθ_meas
  have hc_nn : ∀ u, 0 ≤ pairCopulaDensity₃ c_y₁ c_y₂ θ u :=
    pairCopulaDensity₃_nonneg hc₁ hc₂ fun u_y hu_y v ↦ (hθ u_y hu_y).nonneg v
  rw [isCopulaDensity₃_iff]
  refine ⟨hc_m, hc_nn, fun _ hu ↦ pairCopulaDensity₃_of_notMem hu, ?_, ?_, ?_⟩
  · intro u_y hu_y
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦
        pairCopulaDensity₃_of_mem_Ioo ⟨hu_y, hp.1, hp.2⟩,
      integral_Ioo_prod_mul_condCdf hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hu_y
        (hθ u_y hu_y).integrable.integrableOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hp ↦
        (hθ u_y hu_y).eq_zero_of_notMem hp,
      (hθ u_y hu_y).integral_eq_one]
  · intro u₁ hu₁
    refine integral_Ioo_prod_eq_one_of_slice
      (hc_m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (fun _ ↦ hc_nn _) (fun p hp ↦ pairCopulaDensity₃_of_notMem fun h ↦ hp ⟨h.1, h.2.2⟩)
      hc₁ hu₁ fun u_y ↦ ?_
    have h := pairCopulaDensity₃_slice₂_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ u_y u₁
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Eventually.of_forall fun _ ↦ hc_nn _), h.2.1]
  · intro u₂ hu₂
    refine integral_Ioo_prod_eq_one_of_slice
      (hc_m.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      (fun _ ↦ hc_nn _) (fun p hp ↦ pairCopulaDensity₃_of_notMem fun h ↦ hp ⟨h.1, h.2.1⟩)
      hc₂ hu₂ fun u_y ↦ ?_
    have h := pairCopulaDensity₃_slice₃_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ u_y u₂
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Eventually.of_forall fun _ ↦ hc_nn _), h.2.1]

end PairCopulaValidity

section PairCopulaFactorization

/-- **Pair-copula conditional density `p(y | x₁)` (`eq:exp1`)**:
`(p_y(y) p₁(x₁) c_y₁(F_y(y), F₁(x₁))) / p₁(x₁) = c_y₁(F_y(y), F₁(x₁)) p_y(y)`. -/
theorem pairCopula_condDensity_fst {F_y p_y F₁ p₁ : ℝ → ℝ} (c_y₁ : ℝ × ℝ → ℝ)
    (hp₁ : ∀ x₁, 0 < p₁ x₁) (y x₁ : ℝ) :
    (p_y y * p₁ x₁ * c_y₁ (F_y y, F₁ x₁)) / p₁ x₁ = c_y₁ (F_y y, F₁ x₁) * p_y y := by
  field_simp [(hp₁ x₁).ne']

/-- **Pair-copula conditional and full density identities (`eq:full_density`, `eq:exp2`,
`eq:exp3`)**: `p(x₂ | y, x₁) = p(x₁, x₂ | y) / p(x₁ | y) = θ(F_y(y))(u_{1|y}, u_{2|y})
c_y₂(F_y(y), F₂(x₂)) p₂(x₂)` and `p₁(x₁) p(y | x₁) p(x₂ | y, x₁) = p(y, x₁, x₂)`. -/
theorem pairCopula_condDensity_snd {F_y p_y F₁ p₁ F₂ p₂ : ℝ → ℝ}
    {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hp_y : ∀ y, 0 < p_y y) (hFy_range : Set.range F_y = Ioo (0 : ℝ) 1)
    (hp₁ : ∀ x₁, 0 < p₁ x₁) (hF₁_range : Set.range F₁ = Ioo (0 : ℝ) 1)
    (hF₂_range : Set.range F₂ = Ioo (0 : ℝ) 1)
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (y x₁ x₂ : ℝ) :
    let p : ℝ × ℝ × ℝ → ℝ := fun z ↦
      p_y z.1 * p₁ z.2.1 * p₂ z.2.2 *
        pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y z.1, F₁ z.2.1, F₂ z.2.2)
    let p_y1 := p_y y * p₁ x₁ * c_y₁ (F_y y, F₁ x₁)
    let p_y_x1 := p_y1 / p₁ x₁
    let p_x2_yx1 := p (y, x₁, x₂) / p_y1
    p_x2_yx1 =
      θ (F_y y) (copulaDensityCondCdf c_y₁ (F_y y) (F₁ x₁),
        copulaDensityCondCdf c_y₂ (F_y y) (F₂ x₂)) *
      c_y₂ (F_y y, F₂ x₂) * p₂ x₂ ∧
    (p (y, x₁, x₂) / p_y y) / (p_y1 / p_y y) = p_x2_yx1 ∧
    p₁ x₁ * p_y_x1 * p_x2_yx1 = p (y, x₁, x₂) := by
  intro p p_y1 p_y_x1 p_x2_yx1
  have hy : F_y y ∈ Ioo (0 : ℝ) 1 := hFy_range ▸ Set.mem_range_self y
  have h1 : F₁ x₁ ∈ Ioo (0 : ℝ) 1 := hF₁_range ▸ Set.mem_range_self x₁
  have h2 : F₂ x₂ ∈ Ioo (0 : ℝ) 1 := hF₂_range ▸ Set.mem_range_self x₂
  have hc1_ne : c_y₁ (F_y y, F₁ x₁) ≠ 0 := (hpos₁ (F_y y, F₁ x₁) ⟨hy, h1⟩).ne'
  have hpy1_ne : p_y1 ≠ 0 := mul_ne_zero (mul_ne_zero (hp_y y).ne' (hp₁ x₁).ne') hc1_ne
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [p_x2_yx1, p, p_y1]; rw [pairCopulaDensity₃_of_mem_Ioo ⟨hy, h1, h2⟩]
    field_simp [(hp_y y).ne', (hp₁ x₁).ne', hc1_ne]
  · dsimp only [p_x2_yx1]; field_simp [(hp_y y).ne']
  · dsimp only [p_y_x1, p_x2_yx1]; field_simp [(hp₁ x₁).ne', hpy1_ne]

/-- **`c_{1,2|y}` is the copula of the conditional `p(x₁, x₂ | y)` (grade coordinates, lines
568–569)**: pushing the `(x₁, x₂)` conditional copula slice at `u_y ∈ (0, 1)` forward along the
conditional CDFs `(u₁, u₂) ↦ (F(u₁ | u_y), F(u₂ | u_y))` yields `θ u_y`. -/
theorem map_condSlice_pairCopulaDensity₃ {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (hθ : IsCopulaDensity₂ (θ u_y)) :
    ((volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).withDensity
        (fun x : ℝ × ℝ ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, x.1, x.2)))).map
      (Prod.map (copulaDensityCondCdf c_y₁ u_y) (copulaDensityCondCdf c_y₂ u_y)) =
      (volume : Measure (ℝ × ℝ)).withDensity fun v ↦ ENNReal.ofReal (θ u_y v) := by
  let μ₁ : Measure ℝ := volume.withDensity fun u₁ ↦ ENNReal.ofReal (c_y₁ (u_y, u₁))
  let μ₂ : Measure ℝ := volume.withDensity fun u₂ ↦ ENNReal.ofReal (c_y₂ (u_y, u₂))
  let Φ := Prod.map (copulaDensityCondCdf c_y₁ u_y) (copulaDensityCondCdf c_y₂ u_y)
  have hΦ_m : Measurable Φ := (continuous_copulaDensityCondCdf hc₁ u_y).measurable.prodMap
    (continuous_copulaDensityCondCdf hc₂ u_y).measurable
  have hmap_base : (μ₁.prod μ₂).map Φ =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    rw [← Measure.map_prod_map μ₁ μ₂ (continuous_copulaDensityCondCdf hc₁ u_y).measurable
        (continuous_copulaDensityCondCdf hc₂ u_y).measurable,
      map_withDensity_copulaDensityCondCdf hc₁ hcont₁ hpos₁ hu_y,
      map_withDensity_copulaDensityCondCdf hc₂ hcont₂ hpos₂ hu_y,
      Measure.prod_restrict, Measure.volume_eq_prod]
  have hc12_m : Measurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal (c_y₁ (u_y, x.1) * c_y₂ (u_y, x.2))) :=
    ((hc₁.measurable.comp (measurable_const.prodMk measurable_fst)).mul
      (hc₂.measurable.comp (measurable_const.prodMk measurable_snd))).ennreal_ofReal
  have hprod : μ₁.prod μ₂ = (volume : Measure (ℝ × ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (c_y₁ (u_y, x.1) * c_y₂ (u_y, x.2)) := by
    rw [Measure.volume_eq_prod, show μ₁ = volume.withDensity _ from rfl,
      show μ₂ = volume.withDensity _ from rfl, prod_withDensity
        (show Measurable fun u₁ ↦ ENNReal.ofReal (c_y₁ (u_y, u₁)) from
          (hc₁.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)
        (show Measurable fun u₂ ↦ ENNReal.ofReal (c_y₂ (u_y, u₂)) from
          (hc₂.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)]
    congr 1; ext x; rw [ENNReal.ofReal_mul (hc₁.nonneg _)]
  have hwd :
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).withDensity
        (fun x : ℝ × ℝ ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, x.1, x.2))) =
      (μ₁.prod μ₂).withDensity ((fun v ↦ ENNReal.ofReal (θ u_y v)) ∘ Φ) := by
    rw [hprod, ← withDensity_mul volume hc12_m (hθ.measurable.ennreal_ofReal.comp hΦ_m),
      ← withDensity_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx, Pi.mul_apply, Function.comp_apply]
      rw [pairCopulaDensity₃_of_mem_Ioo (u := (u_y, x.1, x.2)) ⟨hu_y, hx.1, hx.2⟩,
        ← ENNReal.ofReal_mul (mul_nonneg (hc₁.nonneg _) (hc₂.nonneg _))]; rfl
    · by_cases hx1 : x.1 ∈ Ioo (0 : ℝ) 1
      · simp [hx, hc₂.eq_zero_of_notMem (p := (u_y, x.2)) (fun h ↦ hx ⟨hx1, h.2⟩)]
      · simp [hx, hc₁.eq_zero_of_notMem (p := (u_y, x.1)) (fun h ↦ hx1 h.2)]
  rw [hwd, Measure.map_withDensity_comp hΦ_m hθ.measurable.ennreal_ofReal, hmap_base,
    ← withDensity_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  congr 1; ext v; by_cases hv : v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 <;>
    simp [hv, hθ.eq_zero_of_notMem]

private lemma map_withDensity_hasDerivAt {F p : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (p x) x)
    (hp : ∀ x, 0 < p x) (hF_range : Set.range F = Ioo (0 : ℝ) 1) :
    ((volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p x)).map F =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hF_m := strictMono_of_deriv_pos fun x ↦ by rw [(hF x).deriv]; exact hp x
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (φ := F) (φ' := p)
    (f := fun _ ↦ 1) MeasurableSet.univ (fun x _ ↦ (hF x).hasDerivWithinAt)
    hF_m.injective.injOn
  rw [Measure.restrict_univ, Set.image_univ, hF_range,
    show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
    show (fun t ↦ ENNReal.ofReal |p t| * 1) = fun t ↦ ENNReal.ofReal (p t) from
      funext fun t ↦ by rw [abs_of_pos (hp t), mul_one]] at hcov
  exact hcov

/-- **`c_{1,2|y}` is the copula of the conditional `p(x₁, x₂ | y)` (in `ℝ × ℝ` coordinates)**:
pushing the conditional `(x₁, x₂)` law given `y` forward along
`(x₁, x₂) ↦ (F(F₁(x₁) | F_y(y)), F(F₂(x₂) | F_y(y)))` yields `θ(F_y(y))`. -/
theorem map_condJoint_pairCopulaDensity {F_y F₁ p₁ F₂ p₂ : ℝ → ℝ}
    {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hFy_range : Set.range F_y = Ioo (0 : ℝ) 1)
    (hF₁ : ∀ x₁, HasDerivAt F₁ (p₁ x₁) x₁) (hp₁ : ∀ x₁, 0 < p₁ x₁)
    (hF₁_range : Set.range F₁ = Ioo (0 : ℝ) 1)
    (hF₂ : ∀ x₂, HasDerivAt F₂ (p₂ x₂) x₂) (hp₂ : ∀ x₂, 0 < p₂ x₂)
    (hF₂_range : Set.range F₂ = Ioo (0 : ℝ) 1)
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (y : ℝ) (hθ : IsCopulaDensity₂ (θ (F_y y))) :
    ((volume : Measure (ℝ × ℝ)).withDensity fun x : ℝ × ℝ ↦
        ENNReal.ofReal (p₁ x.1 * p₂ x.2 *
          pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y y, F₁ x.1, F₂ x.2))).map
      (fun x : ℝ × ℝ ↦ (copulaDensityCondCdf c_y₁ (F_y y) (F₁ x.1),
        copulaDensityCondCdf c_y₂ (F_y y) (F₂ x.2))) =
      (volume : Measure (ℝ × ℝ)).withDensity fun v ↦ ENNReal.ofReal (θ (F_y y) v) := by
  have hy : F_y y ∈ Ioo (0 : ℝ) 1 := hFy_range ▸ Set.mem_range_self y
  have hF₁_m : Measurable F₁ :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hF₁ x).continuousAt).measurable
  have hF₂_m : Measurable F₂ :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hF₂ x).continuousAt).measurable
  have hp₁_m : Measurable p₁ :=
    (show p₁ = deriv F₁ from funext fun x ↦ (hF₁ x).deriv.symm) ▸ measurable_deriv F₁
  have hp₂_m : Measurable p₂ :=
    (show p₂ = deriv F₂ from funext fun x ↦ (hF₂ x).deriv.symm) ▸ measurable_deriv F₂
  let μ₁ : Measure ℝ := volume.withDensity fun x₁ ↦ ENNReal.ofReal (p₁ x₁)
  let μ₂ : Measure ℝ := volume.withDensity fun x₂ ↦ ENNReal.ofReal (p₂ x₂)
  have hprod : μ₁.prod μ₂ = (volume : Measure (ℝ × ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (p₁ x.1 * p₂ x.2) := by
    rw [Measure.volume_eq_prod, prod_withDensity hp₁_m.ennreal_ofReal hp₂_m.ennreal_ofReal]
    congr 1; ext x; rw [ENNReal.ofReal_mul (hp₁ x.1).le]
  have hmap₁₂ : (μ₁.prod μ₂).map (Prod.map F₁ F₂) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    rw [← Measure.map_prod_map μ₁ μ₂ hF₁_m hF₂_m, map_withDensity_hasDerivAt hF₁ hp₁ hF₁_range,
      map_withDensity_hasDerivAt hF₂ hp₂ hF₂_range, Measure.prod_restrict, Measure.volume_eq_prod]
  have hpc_m : Measurable (fun u : ℝ × ℝ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y y, u.1, u.2)) := by
    have heq : (fun u : ℝ × ℝ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y y, u.1, u.2)) =
        fun u ↦ pairCopulaDensity₃ c_y₁ c_y₂ (fun _ ↦ θ (F_y y)) (F_y y, u.1, u.2) := by
      ext u
      by_cases hu : (F_y y, u.1, u.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 <;>
        simp [hu]
    exact heq ▸ (measurable_pairCopulaDensity₃ (θ := fun _ ↦ θ (F_y y)) hc₁ hc₂
      (by exact hθ.measurable.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have hp12_m : Measurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal (p₁ x.1 * p₂ x.2)) :=
    ((hp₁_m.comp measurable_fst).mul (hp₂_m.comp measurable_snd)).ennreal_ofReal
  have hwd : (volume : Measure (ℝ × ℝ)).withDensity (fun x : ℝ × ℝ ↦ ENNReal.ofReal
        (p₁ x.1 * p₂ x.2 * pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y y, F₁ x.1, F₂ x.2))) =
      (μ₁.prod μ₂).withDensity
        ((fun u : ℝ × ℝ ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y y, u.1, u.2))) ∘
          Prod.map F₁ F₂) := by
    rw [hprod, ← withDensity_mul volume hp12_m
        (hpc_m.ennreal_ofReal.comp (hF₁_m.prodMap hF₂_m))]
    congr 1; ext x; simp only [Pi.mul_apply, Function.comp_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hp₁ x.1).le (hp₂ x.2).le)]; rfl
  have hcond_m : Measurable
      (Prod.map (copulaDensityCondCdf c_y₁ (F_y y)) (copulaDensityCondCdf c_y₂ (F_y y))) :=
    (continuous_copulaDensityCondCdf hc₁ (F_y y)).measurable.prodMap
      (continuous_copulaDensityCondCdf hc₂ (F_y y)).measurable
  change ((volume : Measure (ℝ × ℝ)).withDensity _).map
      (Prod.map (copulaDensityCondCdf c_y₁ (F_y y)) (copulaDensityCondCdf c_y₂ (F_y y)) ∘
        Prod.map F₁ F₂) = _
  rw [← Measure.map_map hcond_m (hF₁_m.prodMap hF₂_m), hwd,
    Measure.map_withDensity_comp (hF₁_m.prodMap hF₂_m) hpc_m.ennreal_ofReal, hmap₁₂]
  exact map_condSlice_pairCopulaDensity₃ hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hy hθ

/-- **Sklar pair-copula factorization (`eq:full_p`, `eq:full_c`)**:
`p_y(y) p₁(x₁) p₂(x₂) pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y(y), F₁(x₁), F₂(x₂))` is a valid
trivariate joint probability density `IsJointDensity₃` pushing forward along `(F_y, F₁, F₂)`
to `volume.withDensity (ofReal ∘ pairCopulaDensity₃ c_y₁ c_y₂ θ)`. -/
theorem sklar_pairCopula_factorization {F_y p_y F₁ p₁ F₂ p₂ : ℝ → ℝ}
    {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hFy : ∀ y, HasDerivAt F_y (p_y y) y) (hp_y : ∀ y, 0 < p_y y)
    (hFy_range : Set.range F_y = Ioo (0 : ℝ) 1)
    (hF₁ : ∀ x₁, HasDerivAt F₁ (p₁ x₁) x₁) (hp₁ : ∀ x₁, 0 < p₁ x₁)
    (hF₁_range : Set.range F₁ = Ioo (0 : ℝ) 1)
    (hF₂ : ∀ x₂, HasDerivAt F₂ (p₂ x₂) x₂) (hp₂ : ∀ x₂, 0 < p₂ x₂)
    (hF₂_range : Set.range F₂ = Ioo (0 : ℝ) 1)
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_meas : Measurable (Function.uncurry θ))
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) :
    let q : ℝ × ℝ × ℝ → ℝ := fun z ↦
      p_y z.1 * p₁ z.2.1 * p₂ z.2.2 *
        pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y z.1, F₁ z.2.1, F₂ z.2.2)
    IsJointDensity₃ q ∧
      ((volume : Measure (ℝ × ℝ × ℝ)).withDensity fun z ↦ ENNReal.ofReal (q z)).map
          (Prod.map F_y (Prod.map F₁ F₂)) =
        (volume : Measure (ℝ × ℝ × ℝ)).withDensity
          fun u ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ u) :=
  sklar_density_factorization hFy hp_y hFy_range hF₁ hp₁ hF₁_range hF₂ hp₂ hF₂_range
    (isCopulaDensity₃_pairCopulaDensity₃ hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ_meas hθ)

end PairCopulaFactorization

section Proposition2

private lemma intervalIntegral_condQuantile_div_mul {c_b : ℝ × ℝ → ℝ}
    (hc_b : IsCopulaDensity₂ c_b) (hcont_b : ContinuousOn c_b (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos_b : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_b p)
    {u_y a : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) {h : ℝ → ℝ}
    (hh_int : ∫ t in (0 : ℝ)..1, h t = a) :
    ∫ v in (0 : ℝ)..1,
      h (copulaDensityCondQuantile c_b u_y v) /
        (a * c_b (u_y, copulaDensityCondQuantile c_b u_y v)) = 1 := by
  let f : ℝ → ℝ := fun t ↦ h t / (a * c_b (u_y, t))
  have hh_ion : IntegrableOn h (Ioo (0 : ℝ) 1) :=
    integrableOn_Ioo_of_intervalIntegral_ne_zero (hh_int ▸ ha.ne')
  have hf_ion : IntegrableOn (fun t ↦ c_b (u_y, t) * f t) (Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun (hh_ion.div_const a) (fun t ht ↦ by
      simp only [f]; field_simp [(hpos_b (u_y, t) ⟨hu_y, ht⟩).ne']) measurableSet_Ioo
  have h2 : (∫ t in (0 : ℝ)..1, c_b (u_y, t) * f t) = ∫ t in (0 : ℝ)..1, h t / a := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      simp only [f]; field_simp [(hpos_b (u_y, t) ⟨hu_y, ht⟩).ne']
  rw [show (fun v ↦ h (copulaDensityCondQuantile c_b u_y v) /
      (a * c_b (u_y, copulaDensityCondQuantile c_b u_y v))) =
    fun v ↦ f (copulaDensityCondQuantile c_b u_y v) from rfl,
    intervalIntegral_condQuantile hc_b hcont_b hpos_b hu_y hf_ion, h2]
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const, hh_int]
  exact mul_inv_cancel₀ ha.ne'

/-- **Bivariate conditional copula validity**: for any `IsCopulaDensity₃ c` with continuous,
strictly positive `(u_y, u₁)` and `(u_y, u₂)` marginal densities on `(0, 1)²`,
`condPairCopula c c_y₁ c_y₂ u_y` is a bivariate copula density `IsCopulaDensity₂` for every
`u_y ∈ (0, 1)`. -/
theorem isCopulaDensity₂_condPairCopula {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c)
    (hcont₁ : ContinuousOn (IsCopulaDensity₃.marginal₁₂ c) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < IsCopulaDensity₃.marginal₁₂ c p)
    (hcont₂ : ContinuousOn (IsCopulaDensity₃.marginal₁₃ c) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < IsCopulaDensity₃.marginal₁₃ c p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) :
    IsCopulaDensity₂ (condPairCopula c (IsCopulaDensity₃.marginal₁₂ c)
      (IsCopulaDensity₃.marginal₁₃ c) u_y) := by
  let c_y₁ := IsCopulaDensity₃.marginal₁₂ c
  let c_y₂ := IsCopulaDensity₃.marginal₁₃ c
  have hc₁ : IsCopulaDensity₂ c_y₁ := hc.marginal₁₂_isCopulaDensity₂
  have hc₂ : IsCopulaDensity₂ c_y₂ := hc.marginal₁₃_isCopulaDensity₂
  have hm : Measurable (condPairCopula c c_y₁ c_y₂ u_y) :=
    (measurable_condPairCopula hc.measurable hc₁ hc₂).comp (measurable_const.prodMk measurable_id)
  rw [isCopulaDensity₂_iff]
  refine ⟨hm, condPairCopula_nonneg hc.nonneg hc₁.nonneg hc₂.nonneg u_y,
    fun _ hv ↦ condPairCopula_of_notMem (fun h ↦ hv h.2), ?_, ?_⟩
  · intro v₁ hv₁
    have hu₁ := copulaDensityCondQuantile_mem_Ioo hc₁ hcont₁ hpos₁ hu_y hv₁
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo fun v₂ hv₂ ↦
        condPairCopula_of_mem_Ioo hu_y ⟨hv₁, hv₂⟩,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral_condQuantile_div_mul hc₂ hcont₂ hpos₂ hu_y
      (hpos₁ (u_y, _) ⟨hu_y, hu₁⟩) (IsCopulaDensity₃.marginal₁₂_def c (u_y, _)).symm
  · intro v₂ hv₂
    have hu₂ := copulaDensityCondQuantile_mem_Ioo hc₂ hcont₂ hpos₂ hu_y hv₂
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo fun v₁ hv₁ ↦ by
        rw [condPairCopula_of_mem_Ioo hu_y ⟨hv₁, hv₂⟩, mul_comm (c_y₁ _)],
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral_condQuantile_div_mul hc₁ hcont₁ hpos₁ hu_y
      (hpos₂ (u_y, _) ⟨hu_y, hu₂⟩) (IsCopulaDensity₃.marginal₁₃_def c (u_y, _)).symm

private lemma pairCopulaDensity₃_condPairCopula_of_eq_zero {c : ℝ × ℝ × ℝ → ℝ}
    {c_y₁ c_y₂ : ℝ × ℝ → ℝ}
    (hc_out : ∀ u, u ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → c u = 0)
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p) :
    pairCopulaDensity₃ c_y₁ c_y₂ (condPairCopula c c_y₁ c_y₂) = c := by
  ext ⟨u_y, u₁, u₂⟩
  by_cases hu : (u_y, u₁, u₂) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · have hv₁ : copulaDensityCondCdf c_y₁ u_y u₁ ∈ Ioo (0 : ℝ) 1 :=
      copulaDensityCondCdf_mem_Ioo hc₁ hcont₁ hpos₁ hu.1 hu.2.1
    have hv₂ : copulaDensityCondCdf c_y₂ u_y u₂ ∈ Ioo (0 : ℝ) 1 :=
      copulaDensityCondCdf_mem_Ioo hc₂ hcont₂ hpos₂ hu.1 hu.2.2
    rw [pairCopulaDensity₃_of_mem_Ioo hu, condPairCopula_of_mem_Ioo hu.1 ⟨hv₁, hv₂⟩,
      copulaDensityCondQuantile_copulaDensityCondCdf hc₁ hcont₁ hpos₁ hu.1 hu.2.1,
      copulaDensityCondQuantile_copulaDensityCondCdf hc₂ hcont₂ hpos₂ hu.1 hu.2.2]
    field_simp [(hpos₁ (u_y, u₁) ⟨hu.1, hu.2.1⟩).ne', (hpos₂ (u_y, u₂) ⟨hu.1, hu.2.2⟩).ne']
  · rw [pairCopulaDensity₃_of_notMem hu, hc_out _ hu]

/-- **Pair-copula reconstruction identity (`eq:full_c`)**: any regular trivariate copula density
`c` is identically reconstructed by `pairCopulaDensity₃` from its marginals `marginal₁₂ c`,
`marginal₁₃ c` and its conditional pair-copula `condPairCopula`. -/
theorem pairCopulaDensity₃_condPairCopula {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c)
    (hcont₁ : ContinuousOn (IsCopulaDensity₃.marginal₁₂ c) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < IsCopulaDensity₃.marginal₁₂ c p)
    (hcont₂ : ContinuousOn (IsCopulaDensity₃.marginal₁₃ c) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < IsCopulaDensity₃.marginal₁₃ c p) :
    pairCopulaDensity₃ (IsCopulaDensity₃.marginal₁₂ c) (IsCopulaDensity₃.marginal₁₃ c)
      (condPairCopula c (IsCopulaDensity₃.marginal₁₂ c) (IsCopulaDensity₃.marginal₁₃ c)) = c :=
  pairCopulaDensity₃_condPairCopula_of_eq_zero (fun _ hu ↦ hc.eq_zero_of_notMem hu)
    hc.marginal₁₂_isCopulaDensity₂ hcont₁ hpos₁ hc.marginal₁₃_isCopulaDensity₂ hcont₂ hpos₂

private lemma condPairCopula_eq_of_marginals {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {q_c : ℝ × ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hq : IsCopulaDensity₃ q_c) (hm12 : IsCopulaDensity₃.marginal₁₂ q_c = c_y₁)
    (hm13 : IsCopulaDensity₃.marginal₁₃ q_c = c_y₂) :
    Measurable (Function.uncurry (condPairCopula q_c c_y₁ c_y₂)) ∧
      (∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (condPairCopula q_c c_y₁ c_y₂ u_y)) ∧
      q_c = pairCopulaDensity₃ c_y₁ c_y₂ (condPairCopula q_c c_y₁ c_y₂) := by
  refine ⟨measurable_condPairCopula hq.measurable hc₁ hc₂, fun u_y hu_y ↦ ?_,
    (pairCopulaDensity₃_condPairCopula_of_eq_zero (fun _ hu ↦ hq.eq_zero_of_notMem hu)
      hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂).symm⟩
  simpa only [hm12, hm13] using isCopulaDensity₂_condPairCopula hq
    (by rwa [hm12]) (by rwa [hm12]) (by rwa [hm13]) (by rwa [hm13]) hu_y

/-- **Proposition 2 (forward direction, density space)**: varying the conditional copula `θ`
preserves both bivariate marginals `(u_y, u₁)` and `(u_y, u₂)`, keeping `pairCopulaDensity₃` inside
`brojaDensityFamily`. -/
theorem pairCopulaDensity₃_mem_brojaDensityFamily {c_y₁ c_y₂ : ℝ × ℝ → ℝ}
    {θ₀ θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ₀ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ₀ u_y))
    (hθ_meas : Measurable (Function.uncurry θ))
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) :
    pairCopulaDensity₃ c_y₁ c_y₂ θ ∈
      brojaDensityFamily (pairCopulaDensity₃ c_y₁ c_y₂ θ₀) := by
  rw [mem_brojaDensityFamily_iff]
  refine ⟨IsCopulaDensity₃.isJointDensity₃
      (isCopulaDensity₃_pairCopulaDensity₃ hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ_meas hθ), ?_, ?_⟩
  · intro u_y u₁
    rw [(pairCopulaDensity₃_slice₂_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ u_y u₁).2.1,
      (pairCopulaDensity₃_slice₂_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ₀ u_y u₁).2.1]
  · intro u_y u₂
    rw [(pairCopulaDensity₃_slice₃_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ u_y u₂).2.1,
      (pairCopulaDensity₃_slice₃_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ₀ u_y u₂).2.1]

/-- **Proposition 2 (forward direction, measure space)**: varying `θ` keeps the induced copula
probability measure inside `brojaFamily`. -/
theorem withDensity_pairCopulaDensity₃_mem_brojaFamily {c_y₁ c_y₂ : ℝ × ℝ → ℝ}
    {θ₀ θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ₀_meas : Measurable (Function.uncurry θ₀))
    (hθ₀ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ₀ u_y))
    (hθ_meas : Measurable (Function.uncurry θ))
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) :
    (volume : Measure (ℝ × ℝ × ℝ)).withDensity
        (fun u ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ u)) ∈
      brojaFamily ((volume : Measure (ℝ × ℝ × ℝ)).withDensity
        fun u ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ₀ u)) :=
  withDensity_mem_brojaFamily_of_mem_brojaDensityFamily
    (IsCopulaDensity₃.isJointDensity₃
      (isCopulaDensity₃_pairCopulaDensity₃ hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ₀_meas hθ₀))
    (pairCopulaDensity₃_mem_brojaDensityFamily hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ₀ hθ_meas hθ)

/-- **Proposition 2 (converse on copula space, `eq:q_expansion`)**: any trivariate copula density
`q_c` inside `brojaDensityFamily (pairCopulaDensity₃ c_y₁ c_y₂ θ₀)` equals
`pairCopulaDensity₃ c_y₁ c_y₂ (condPairCopula q_c c_y₁ c_y₂)`, with
`condPairCopula q_c c_y₁ c_y₂ u_y` a valid bivariate copula density for every `u_y ∈ (0, 1)`. -/
theorem mem_brojaDensityFamily_eq_pairCopulaDensity₃ {c_y₁ c_y₂ : ℝ × ℝ → ℝ}
    {θ₀ : ℝ → ℝ × ℝ → ℝ} {q_c : ℝ × ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ₀ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ₀ u_y))
    (hq_dens : IsCopulaDensity₃ q_c)
    (hq_mem : q_c ∈ brojaDensityFamily (pairCopulaDensity₃ c_y₁ c_y₂ θ₀)) :
    Measurable (Function.uncurry (condPairCopula q_c c_y₁ c_y₂)) ∧
      (∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (condPairCopula q_c c_y₁ c_y₂ u_y)) ∧
      q_c = pairCopulaDensity₃ c_y₁ c_y₂ (condPairCopula q_c c_y₁ c_y₂) := by
  rw [mem_brojaDensityFamily_iff] at hq_mem
  have hm12 : IsCopulaDensity₃.marginal₁₂ q_c = c_y₁ := by
    ext ⟨u_y, u₁⟩; by_cases hp : (u_y, u₁) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    · rw [IsCopulaDensity₃.marginal₁₂_def, intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero
          fun u₂ hu₂ ↦ hq_dens.eq_zero_of_notMem (u := (u_y, u₁, u₂)) (fun h ↦ hu₂ h.2.2),
        hq_mem.2.1 u_y u₁,
        (pairCopulaDensity₃_slice₂_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ₀ u_y u₁).2.1]
    · rw [hq_dens.marginal₁₂_isCopulaDensity₂.eq_zero_of_notMem hp, hc₁.eq_zero_of_notMem hp]
  have hm13 : IsCopulaDensity₃.marginal₁₃ q_c = c_y₂ := by
    ext ⟨u_y, u₂⟩; by_cases hp : (u_y, u₂) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    · rw [IsCopulaDensity₃.marginal₁₃_def, intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero
          fun u₁ hu₁ ↦ hq_dens.eq_zero_of_notMem (u := (u_y, u₁, u₂)) (fun h ↦ hu₁ h.2.1),
        hq_mem.2.2 u_y u₂,
        (pairCopulaDensity₃_slice₃_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ₀ u_y u₂).2.1]
    · rw [hq_dens.marginal₁₃_isCopulaDensity₂.eq_zero_of_notMem hp, hc₂.eq_zero_of_notMem hp]
  exact condPairCopula_eq_of_marginals hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hq_dens hm12 hm13

private lemma integral_mul_comp_hasDerivAt {F p g : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (p x) x) (hp : ∀ x, 0 < p x)
    (hF_range : Set.range F = Ioo (0 : ℝ) 1) (hg_int : Integrable g volume) :
    Integrable (fun x ↦ p x * g (F x)) volume ∧
      (∫ x : ℝ, p x * g (F x)) = ∫ u in (0 : ℝ)..1, g u := by
  have hp_m : Measurable p :=
    (show p = deriv F from funext fun x ↦ (hF x).deriv.symm) ▸ measurable_deriv F
  have hF_c : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hmap := map_withDensity_hasDerivAt hF hp hF_range
  refine ⟨((integrable_withDensity_iff hp_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
        ((integrable_map_measure (hmap ▸ hg_int.integrableOn.aestronglyMeasurable)
          hF_c.measurable.aemeasurable).mp (hmap ▸ hg_int.integrableOn))).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hp x).le, mul_comm]; rfl),
    ?_⟩
  rw [show (fun x ↦ p x * g (F x)) = fun x ↦ (ENNReal.ofReal (p x)).toReal • g (F x) from
      funext fun x ↦ by rw [ENNReal.toReal_ofReal (hp x).le, smul_eq_mul],
    ← integral_withDensity_eq_integral_toReal_smul hp_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _,
    ← integral_map hF_c.measurable.aemeasurable (hmap ▸ hg_int.integrableOn.aestronglyMeasurable),
    hmap, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- **Proposition 2 (forward parametrization on `ℝ³`)**: for any valid conditional copula family
`θ`, the pair-copula Sklar density `p_y p₁ p₂ pairCopulaDensity₃(c_y₁, c_y₂, θ)(F_y, F₁, F₂)`
belongs to `brojaDensityFamily p`. -/
theorem sklar_pairCopula_mem_brojaDensityFamily {F_y p_y F₁ p₁ F₂ p₂ : ℝ → ℝ}
    {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hFy : ∀ y, HasDerivAt F_y (p_y y) y) (hp_y : ∀ y, 0 < p_y y)
    (hFy_range : Set.range F_y = Ioo (0 : ℝ) 1)
    (hF₁ : ∀ x₁, HasDerivAt F₁ (p₁ x₁) x₁) (hp₁ : ∀ x₁, 0 < p₁ x₁)
    (hF₁_range : Set.range F₁ = Ioo (0 : ℝ) 1)
    (hF₂ : ∀ x₂, HasDerivAt F₂ (p₂ x₂) x₂) (hp₂ : ∀ x₂, 0 < p₂ x₂)
    (hF₂_range : Set.range F₂ = Ioo (0 : ℝ) 1)
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ r)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ r)
    (hp₁₂ : ∀ y x₁ : ℝ, ∫ x₂ : ℝ, p (y, x₁, x₂) = p_y y * p₁ x₁ * c_y₁ (F_y y, F₁ x₁))
    (hp₁₃ : ∀ y x₂ : ℝ, ∫ x₁ : ℝ, p (y, x₁, x₂) = p_y y * p₂ x₂ * c_y₂ (F_y y, F₂ x₂))
    (hθ_meas : Measurable (Function.uncurry θ))
    (hθ : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) :
    (fun z : ℝ × ℝ × ℝ ↦
      p_y z.1 * p₁ z.2.1 * p₂ z.2.2 *
        pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y z.1, F₁ z.2.1, F₂ z.2.2)) ∈
      brojaDensityFamily p := by
  rw [mem_brojaDensityFamily_iff]
  refine ⟨(sklar_pairCopula_factorization hFy hp_y hFy_range hF₁ hp₁ hF₁_range hF₂ hp₂ hF₂_range
      hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ_meas hθ).1, ?_, ?_⟩
  · intro y x₁
    have hsl := pairCopulaDensity₃_slice₂_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ (F_y y) (F₁ x₁)
    rw [hp₁₂ y x₁]; simp_rw [mul_assoc (p_y y * p₁ x₁), integral_const_mul]
    rw [(integral_mul_comp_hasDerivAt hF₂ hp₂ hF₂_range hsl.1).2,
      ← IsCopulaDensity₃.marginal₁₂_def _ (F_y y, F₁ x₁), hsl.2.2]
  · intro y x₂
    have hsl := pairCopulaDensity₃_slice₃_eq hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hθ (F_y y) (F₂ x₂)
    rw [hp₁₃ y x₂]; simp_rw [show ∀ x₁ : ℝ, p_y y * p₁ x₁ * p₂ x₂ *
        pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y y, F₁ x₁, F₂ x₂) = p_y y * p₂ x₂ *
          (p₁ x₁ * pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y y, F₁ x₁, F₂ x₂)) from fun _ ↦ by ring,
      integral_const_mul]
    rw [(integral_mul_comp_hasDerivAt hF₁ hp₁ hF₁_range hsl.1).2,
      ← IsCopulaDensity₃.marginal₁₃_def _ (F_y y, F₂ x₂), hsl.2.2]

private lemma integrable_of_integral_mul_pos {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hf : ∫ x, f x = a) : Integrable f volume := by
  by_contra hni; exact ha (hf ▸ integral_undef hni)

private lemma prod_slice_integral_eq {f : ℝ × ℝ → ℝ} {F p g : ℝ → ℝ} {val : ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ r, 0 ≤ f r)
    (hf_int : ∀ a, Integrable (fun b ↦ f (a, b)) volume)
    (hF : ∀ a, HasDerivAt F (p a) a) (hp : ∀ a, 0 < p a) (hF_r : Set.range F = Ioo (0 : ℝ) 1)
    (hg_int : Integrable g volume) (hg_nn : ∀ u, 0 ≤ g u) (hg_one : ∫ u in (0 : ℝ)..1, g u = 1)
    (hval_nn : 0 ≤ val) (hslice : ∀ a, ∫ b : ℝ, f (a, b) = val * (p a * g (F a))) :
    ∫ r : ℝ × ℝ, f r = val := by
  have him := integral_mul_comp_hasDerivAt hF hp hF_r hg_int
  have hf_l : ∫⁻ r : ℝ × ℝ, ENNReal.ofReal (f r) = ENNReal.ofReal val := by
    have hin (a) :
        ∫⁻ b : ℝ, ENNReal.ofReal (f (a, b)) = ENNReal.ofReal (val * (p a * g (F a))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int a)
        (Eventually.of_forall fun _ ↦ hf_nn _), hslice a]
    rw [Measure.volume_eq_prod, lintegral_prod _ hf_m.ennreal_ofReal.aemeasurable]
    simp_rw [hin]
    rw [← ofReal_integral_eq_lintegral_ofReal (him.1.const_mul val) (Eventually.of_forall fun a ↦
        mul_nonneg hval_nn (mul_nonneg (hp a).le (hg_nn _))),
      integral_const_mul, him.2, hg_one, mul_one]
  have hf_prod := integrable_of_lintegral_ofReal_lt_top hf_m hf_nn (hf_l ▸ ENNReal.ofReal_lt_top)
  have h := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hf_prod (Eventually.of_forall hf_nn)).trans hf_l)
  rwa [ENNReal.toReal_ofReal (integral_nonneg hf_nn), ENNReal.toReal_ofReal hval_nn] at h

private lemma slice_integral_zero_one_eq_of_comp {g F p q_slice : ℝ → ℝ} {a cval : ℝ}
    (hg_m : Measurable g) (hF : ∀ x, HasDerivAt F (p x) x) (hp : ∀ x, 0 < p x)
    (hF_r : Set.range F = Ioo (0 : ℝ) 1) (ha : a ≠ 0)
    (h_eq : ∀ x, p x * g (F x) = q_slice x / a) (hq_val : ∫ x, q_slice x = a * cval) :
    ∫ u in (0 : ℝ)..1, g u = cval := by
  have hp_m : Measurable p :=
    (show p = deriv F from funext fun x ↦ (hF x).deriv.symm) ▸ measurable_deriv F
  have hF_c : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← map_withDensity_hasDerivAt hF hp hF_r,
    integral_map hF_c.measurable.aemeasurable hg_m.stronglyMeasurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hp_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _,
    show (fun x ↦ (ENNReal.ofReal (p x)).toReal • g (F x)) = fun x ↦ q_slice x / a from
      funext fun x ↦ by rw [ENNReal.toReal_ofReal (hp x).le, smul_eq_mul, h_eq x]]
  simp_rw [div_eq_mul_inv, integral_mul_const, hq_val]; field_simp [ha]

/-- **Proposition 2 (converse parametrization on `ℝ³`, `eq:q_expansion`)**: any
`q ∈ brojaDensityFamily p` extracts a trivariate copula density `c_q` (`sklar_density_extraction`)
factoring as `pairCopulaDensity₃ c_y₁ c_y₂ (condPairCopula c_q c_y₁ c_y₂)` with
`condPairCopula c_q c_y₁ c_y₂ u_y` a valid bivariate copula density for every `u_y ∈ (0, 1)`. -/
theorem mem_brojaDensityFamily_sklar_pairCopula {F_y p_y F₁ p₁ F₂ p₂ : ℝ → ℝ}
    {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {p q : ℝ × ℝ × ℝ → ℝ}
    (hFy : ∀ y, HasDerivAt F_y (p_y y) y) (hp_y : ∀ y, 0 < p_y y)
    (hFy_range : Set.range F_y = Ioo (0 : ℝ) 1)
    (hF₁ : ∀ x₁, HasDerivAt F₁ (p₁ x₁) x₁) (hp₁ : ∀ x₁, 0 < p₁ x₁)
    (hF₁_range : Set.range F₁ = Ioo (0 : ℝ) 1)
    (hF₂ : ∀ x₂, HasDerivAt F₂ (p₂ x₂) x₂) (hp₂ : ∀ x₂, 0 < p₂ x₂)
    (hF₂_range : Set.range F₂ = Ioo (0 : ℝ) 1)
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ r)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ r)
    (hp₁₂ : ∀ y x₁ : ℝ, ∫ x₂ : ℝ, p (y, x₁, x₂) = p_y y * p₁ x₁ * c_y₁ (F_y y, F₁ x₁))
    (hp₁₃ : ∀ y x₂ : ℝ, ∫ x₁ : ℝ, p (y, x₁, x₂) = p_y y * p₂ x₂ * c_y₂ (F_y y, F₂ x₂))
    (hq : q ∈ brojaDensityFamily p) :
    ∃ c_q : ℝ × ℝ × ℝ → ℝ, IsCopulaDensity₃ c_q ∧
      Measurable (Function.uncurry (condPairCopula c_q c_y₁ c_y₂)) ∧
      (∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (condPairCopula c_q c_y₁ c_y₂ u_y)) ∧
      c_q = pairCopulaDensity₃ c_y₁ c_y₂ (condPairCopula c_q c_y₁ c_y₂) ∧
      (∀ y x₁ x₂ : ℝ, q (y, x₁, x₂) =
        p_y y * p₁ x₁ * p₂ x₂ *
          pairCopulaDensity₃ c_y₁ c_y₂ (condPairCopula c_q c_y₁ c_y₂) (F_y y, F₁ x₁, F₂ x₂)) ∧
      ((volume : Measure (ℝ × ℝ × ℝ)).withDensity fun z ↦ ENNReal.ofReal (q z)).map
          (Prod.map F_y (Prod.map F₁ F₂)) =
        (volume : Measure (ℝ × ℝ × ℝ)).withDensity fun u ↦
          ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ (condPairCopula c_q c_y₁ c_y₂) u) := by
  rw [mem_brojaDensityFamily_iff] at hq
  obtain ⟨hq_dens, hq12, hq13⟩ := hq
  have h12 : ∀ y x₁ : ℝ, ∫ x₂ : ℝ, q (y, x₁, x₂) = p_y y * p₁ x₁ * c_y₁ (F_y y, F₁ x₁) :=
    fun y x₁ ↦ (hq12 y x₁).trans (hp₁₂ y x₁)
  have h13 : ∀ y x₂ : ℝ, ∫ x₁ : ℝ, q (y, x₁, x₂) = p_y y * p₂ x₂ * c_y₂ (F_y y, F₂ x₂) :=
    fun y x₂ ↦ (hq13 y x₂).trans (hp₁₃ y x₂)
  have h12_int : ∀ y x₁ : ℝ, Integrable (fun x₂ ↦ q (y, x₁, x₂)) volume := fun y x₁ ↦
    integrable_of_integral_mul_pos (mul_ne_zero (mul_ne_zero (hp_y y).ne' (hp₁ x₁).ne')
      (hpos₁ _ ⟨hFy_range ▸ Set.mem_range_self y, hF₁_range ▸ Set.mem_range_self x₁⟩).ne')
      (h12 y x₁)
  have h13_int : ∀ y x₂ : ℝ, Integrable (fun x₁ ↦ q (y, x₁, x₂)) volume := fun y x₂ ↦
    integrable_of_integral_mul_pos (mul_ne_zero (mul_ne_zero (hp_y y).ne' (hp₂ x₂).ne')
      (hpos₂ _ ⟨hFy_range ▸ Set.mem_range_self y, hF₂_range ▸ Set.mem_range_self x₂⟩).ne')
      (h13 y x₂)
  have hmy : ∀ y, ∫ r : ℝ × ℝ, q (y, r.1, r.2) = p_y y := fun y ↦ prod_slice_integral_eq
    (hq_dens.measurable.comp (measurable_const.prodMk measurable_id)) (fun _ ↦ hq_dens.nonneg _)
    (h12_int y) hF₁ hp₁ hF₁_range (hc₁.integrable_right (F_y y)) (fun _ ↦ hc₁.nonneg _)
    (hc₁.integral_right (hFy_range ▸ Set.mem_range_self y)) (hp_y y).le
    fun x₁ ↦ by rw [h12 y x₁, mul_assoc]
  have hm₁ : ∀ x₁, ∫ r : ℝ × ℝ, q (r.1, x₁, r.2) = p₁ x₁ := fun x₁ ↦ prod_slice_integral_eq
    (hq_dens.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    (fun _ ↦ hq_dens.nonneg _) (fun y ↦ h12_int y x₁) hFy hp_y hFy_range
    (hc₁.integrable_left (F₁ x₁)) (fun _ ↦ hc₁.nonneg _)
    (hc₁.integral_left (hF₁_range ▸ Set.mem_range_self x₁)) (hp₁ x₁).le
    fun y ↦ by rw [h12 y x₁]; ring
  have hm₂ : ∀ x₂, ∫ r : ℝ × ℝ, q (r.1, r.2, x₂) = p₂ x₂ := fun x₂ ↦ prod_slice_integral_eq
    (hq_dens.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    (fun _ ↦ hq_dens.nonneg _) (fun y ↦ h13_int y x₂) hFy hp_y hFy_range
    (hc₂.integrable_left (F₂ x₂)) (fun _ ↦ hc₂.nonneg _)
    (hc₂.integral_left (hF₂_range ▸ Set.mem_range_self x₂)) (hp₂ x₂).le
    fun y ↦ by rw [h13 y x₂]; ring
  obtain ⟨c_q, hcq, hfact, hmap⟩ := sklar_density_extraction hq_dens hFy hp_y hFy_range
    hF₁ hp₁ hF₁_range hF₂ hp₂ hF₂_range hmy hm₁ hm₂
  have hm_eq₁₂ : IsCopulaDensity₃.marginal₁₂ c_q = c_y₁ := by
    ext ⟨u_y, u₁⟩; by_cases hmem : (u_y, u₁) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    · obtain ⟨y, rfl⟩ := hFy_range ▸ hmem.1; obtain ⟨x₁, rfl⟩ := hF₁_range ▸ hmem.2
      exact (IsCopulaDensity₃.marginal₁₂_def _ _).trans <| slice_integral_zero_one_eq_of_comp
        (hcq.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        hF₂ hp₂ hF₂_range (mul_ne_zero (hp_y y).ne' (hp₁ x₁).ne')
        (fun x₂ ↦ by rw [hfact y x₁ x₂]; field_simp [(hp_y y).ne', (hp₁ x₁).ne']) (h12 y x₁)
    · rw [hcq.marginal₁₂_isCopulaDensity₂.eq_zero_of_notMem hmem, hc₁.eq_zero_of_notMem hmem]
  have hm_eq₁₃ : IsCopulaDensity₃.marginal₁₃ c_q = c_y₂ := by
    ext ⟨u_y, u₂⟩; by_cases hmem : (u_y, u₂) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    · obtain ⟨y, rfl⟩ := hFy_range ▸ hmem.1; obtain ⟨x₂, rfl⟩ := hF₂_range ▸ hmem.2
      exact (IsCopulaDensity₃.marginal₁₃_def _ _).trans <| slice_integral_zero_one_eq_of_comp
        (hcq.measurable.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
        hF₁ hp₁ hF₁_range (mul_ne_zero (hp_y y).ne' (hp₂ x₂).ne')
        (fun x₁ ↦ by rw [hfact y x₁ x₂]; field_simp [(hp_y y).ne', (hp₂ x₂).ne']) (h13 y x₂)
    · rw [hcq.marginal₁₃_isCopulaDensity₂.eq_zero_of_notMem hmem, hc₂.eq_zero_of_notMem hmem]
  obtain ⟨hm_c, hcop, hrec⟩ := condPairCopula_eq_of_marginals
    hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hcq hm_eq₁₂ hm_eq₁₃
  refine ⟨c_q, hcq, hm_c, hcop, hrec, fun y x₁ x₂ ↦ ?_, by rw [← hrec]; exact hmap⟩
  rw [hfact y x₁ x₂]; nth_rw 1 [hrec]

/-- **Proposition 2 (complete pair-copula parametrization equivalence on `ℝ³`,
`eq:q_expansion`)**: for any joint density marginal specification
`(F_y, p_y, F₁, p₁, F₂, p₂, c_y₁, c_y₂)`,
1. every measurable conditional copula family `θ` yields a density in `brojaDensityFamily p`, and
2. every `q ∈ brojaDensityFamily p` arises from a measurable conditional copula family `θ`
via `pairCopulaDensity₃ c_y₁ c_y₂ θ`. -/
theorem pairCopula_brojaDensityFamily_equiv {F_y p_y F₁ p₁ F₂ p₂ : ℝ → ℝ}
    {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ → ℝ}
    (hFy : ∀ y, HasDerivAt F_y (p_y y) y) (hp_y : ∀ y, 0 < p_y y)
    (hFy_range : Set.range F_y = Ioo (0 : ℝ) 1)
    (hF₁ : ∀ x₁, HasDerivAt F₁ (p₁ x₁) x₁) (hp₁ : ∀ x₁, 0 < p₁ x₁)
    (hF₁_range : Set.range F₁ = Ioo (0 : ℝ) 1)
    (hF₂ : ∀ x₂, HasDerivAt F₂ (p₂ x₂) x₂) (hp₂ : ∀ x₂, 0 < p₂ x₂)
    (hF₂_range : Set.range F₂ = Ioo (0 : ℝ) 1)
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₁ : ∀ r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ r)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos₂ : ∀ r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ r)
    (hp₁₂ : ∀ y x₁ : ℝ, ∫ x₂ : ℝ, p (y, x₁, x₂) = p_y y * p₁ x₁ * c_y₁ (F_y y, F₁ x₁))
    (hp₁₃ : ∀ y x₂ : ℝ, ∫ x₁ : ℝ, p (y, x₁, x₂) = p_y y * p₂ x₂ * c_y₂ (F_y y, F₂ x₂)) :
    (∀ θ : ℝ → ℝ × ℝ → ℝ, Measurable (Function.uncurry θ) →
      (∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) →
      (fun z : ℝ × ℝ × ℝ ↦
        p_y z.1 * p₁ z.2.1 * p₂ z.2.2 *
          pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y z.1, F₁ z.2.1, F₂ z.2.2)) ∈
        brojaDensityFamily p) ∧
    (∀ q ∈ brojaDensityFamily p,
      ∃ θ : ℝ → ℝ × ℝ → ℝ,
        Measurable (Function.uncurry θ) ∧
        (∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) ∧
        (∀ y x₁ x₂ : ℝ, q (y, x₁, x₂) =
          p_y y * p₁ x₁ * p₂ x₂ *
            pairCopulaDensity₃ c_y₁ c_y₂ θ (F_y y, F₁ x₁, F₂ x₂)) ∧
        ((volume : Measure (ℝ × ℝ × ℝ)).withDensity fun z ↦ ENNReal.ofReal (q z)).map
            (Prod.map F_y (Prod.map F₁ F₂)) =
          (volume : Measure (ℝ × ℝ × ℝ)).withDensity
            fun u ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ u)) := by
  refine ⟨fun θ hθ_m hθ ↦ sklar_pairCopula_mem_brojaDensityFamily hFy hp_y hFy_range hF₁ hp₁
    hF₁_range hF₂ hp₂ hF₂_range hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hp₁₂ hp₁₃ hθ_m hθ,
    fun q hq ↦ ?_⟩
  obtain ⟨c_q, _, hm, hcop, _, hfact, hmap⟩ := mem_brojaDensityFamily_sklar_pairCopula hFy hp_y
    hFy_range hF₁ hp₁ hF₁_range hF₂ hp₂ hF₂_range hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂ hp₁₂ hp₁₃ hq
  exact ⟨condPairCopula c_q c_y₁ c_y₂, hm, hcop, hfact, hmap⟩

end Proposition2

end Papers.arxiv_2102_00218
