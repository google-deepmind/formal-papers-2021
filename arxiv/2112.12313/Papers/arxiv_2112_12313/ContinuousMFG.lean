module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Petrakova, Olga Krivorotko,
   "Mean field game for modeling of COVID-19 spread", arXiv:2112.12313 (v1),
   https://arxiv.org/abs/2112.12313, DOI: https://doi.org/10.1016/j.jmaa.2022.126271. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2112_12313.ContinuousSIRC

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Mean Field Game SIRC PDEs and Weak Formulation

Lean 4 formalization (under standard Lean axioms) of the continuous Mean Field Game (MFG) PDE
systems (single-population Fokker–Planck equation and spatial four-compartment MFG-SIRC system),
mass conservation laws, objective functional, weak PDE residuals, and two-dimensional spacetime
integration by parts from Petrakova and Krivorotko, *Mean field game for modeling of COVID-19
spread* (`ArticleMFG_COVID.tex`, Sections 2.2–2.3, Eqs. (5)–(20)).

## Main declarations

- **Single-population 1D Fokker–Planck PDE (Eqs. (5)–(7))**:
  - `fokkerPlanckResidual`, `IsFokkerPlanckSolution`.
  - `IsFokkerPlanckSolution.hasDerivAt_totalMass`, `IsFokkerPlanckSolution.totalMass_eq_initial`
    (conservation of total spatial mass under smooth regularity and zero boundary control flux).
- **Spatial four-compartment MFG-SIRC PDE (Eqs. (8)–(10), (19)–(20))**:
  - `mfgSIRCPDEResidual`, `SatisfiesNeumannBC`, `SatisfiesZeroBoundaryControl`,
    `IsMFGSIRCPDESolution`.
  - `mfgSIRCPDEResidual_S`, `mfgSIRCPDEResidual_I`, `mfgSIRCPDEResidual_R`, `mfgSIRCPDEResidual_C`.
  - `sum_mfgSIRCPDEResidual_eq_fokkerPlanckResidual`,
    `IsMFGSIRCPDESolution.to_isFokkerPlanckSolution` (summing Eq. (8) under common
    diffusion and drift yields Eq. (5) for total population density).
  - `integral_sum_sircCompartment` (spatial mass balance identity),
    `IsMFGSIRCPDESolution.hasDerivAt_totalMass`, `IsMFGSIRCPDESolution.totalMass_eq_initial`
    (conservation of total population mass across all four compartments).
- **Objective functional, weak residuals, and 2D integration by parts (Eqs. (11), (15)–(20))**:
  - `mfgCostFunctional`, `weakResidual`.
  - `weakResidual_S`, `weakResidual_I`, `weakResidual_R`, `weakResidual_C`.
  - `weakResidual_eq_zero_of_isMFGSIRCPDESolution` (2D spacetime integration by parts deriving
    Eqs. (15)–(18) from Eqs. (8)–(10) under Eqs. (19) and (20)).
- **Parametric-integral variation infrastructure**:
  - `contDiff_slice_right`, `contDiff_slice_left`, `continuous_deriv_of_contDiff_one`,
    `continuous_deriv_right_of_contDiff_one`, `continuous_deriv_left_of_contDiff_one`,
    `continuous_deriv2_right_of_contDiff_two`, `hasDerivAt_of_contDiff_one`, `hasDerivAt_sum_sirc`,
    `continuousOn_unit_intervalIntegral`, `hasDerivAt_intervalIntegral_of_continuousOn`,
    `hasDerivAt_double_intervalIntegral`, `sum_neg_double_intervalIntegral_eq`,
    `eq_initial_of_hasDerivAt_zero_on_Icc`.

## Source correspondence

- Section 2.2 (Eqs. (5)–(11)) and Section 2.3 (Eqs. (15)–(20)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12313

/-! ### 1. Calculus and Parametric Interval-Integral Infrastructure -/

/-- A function on `[0, T]` with zero derivative everywhere on `[0, T]` equals its initial value at
every `t ∈ [0, T]`. -/
theorem eq_initial_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ s ∈ Set.Icc 0 T, HasDerivAt f 0 s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f t = f 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rfl
  · have hdiff : DifferentiableOn ℝ f (Set.Icc 0 T) :=
      fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt
    have hzero : ∀ s ∈ Set.Icc 0 T, fderivWithin ℝ f (Set.Icc 0 T) s = 0 := by
      intro s hs
      have hfd := (hf s hs).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 T)
      simpa using hfd.fderivWithin (uniqueDiffOn_Icc hT_pos s hs)
    exact (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero hdiff hzero ht ⟨le_rfl, hT⟩

/-- Spatial slice `y ↦ f t y` of a `C^n` bivariate function `f` is `C^n`. -/
theorem contDiff_slice_right {f : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ n (fun y ↦ f t y) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/-- Temporal slice `s ↦ f s x` of a `C^n` bivariate function `f` is `C^n`. -/
theorem contDiff_slice_left {f : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n (Function.uncurry f)) (x : ℝ) :
    ContDiff ℝ n (fun s ↦ f s x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

/-- Spatial partial derivative `(t, x) ↦ ∂_x f(t, x)` of a `C^m` function is `C^n` whenever
`n + 1 ≤ m`. -/
theorem contDiff_deriv_right {f : ℝ → ℝ → ℝ} {m n : WithTop ℕ∞}
    (hf : ContDiff ℝ m (Function.uncurry f)) (hnm : n + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f p.1 y) p.2) := by
  have hF : ContDiff ℝ m (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) ↦ f p.1 y) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact ContDiff.fderiv_apply hF contDiff_snd contDiff_const hnm

/-- Temporal partial derivative `(t, x) ↦ ∂_t f(t, x)` of a `C^m` function is `C^n` whenever
`n + 1 ≤ m`. -/
theorem contDiff_deriv_left {f : ℝ → ℝ → ℝ} {m n : WithTop ℕ∞}
    (hf : ContDiff ℝ m (Function.uncurry f)) (hnm : n + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f s p.2) p.1) := by
  have hF : ContDiff ℝ m (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦ f s p.2) :=
    hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact ContDiff.fderiv_apply hF contDiff_fst contDiff_const hnm

/-- Derivative of a `C^1` univariate real function is continuous. -/
theorem continuous_deriv_of_contDiff_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (deriv g) :=
  ((hg.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

/-- Spatial partial derivative of a `C^1` bivariate function is jointly continuous. -/
theorem continuous_deriv_right_of_contDiff_one {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f p.1 y) p.2) :=
  (contDiff_deriv_right (n := 0) hf (by norm_num)).continuous

/-- Temporal partial derivative of a `C^1` bivariate function is jointly continuous. -/
theorem continuous_deriv_left_of_contDiff_one {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f s p.2) p.1) :=
  (contDiff_deriv_left (n := 0) hf (by norm_num)).continuous

/-- Second spatial partial derivative of a `C^2` bivariate function is jointly continuous. -/
theorem continuous_deriv2_right_of_contDiff_two {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ f p.1 y)) p.2) := by
  have hd1 : ContDiff ℝ 1 (Function.uncurry fun t x ↦ deriv (fun y ↦ f t y) x) :=
    contDiff_deriv_right (n := 1) hf (by norm_num)
  exact continuous_deriv_right_of_contDiff_one hd1

/-- A `C^1` univariate function has `HasDerivAt g (deriv g x) x` at every point. -/
theorem hasDerivAt_of_contDiff_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    HasDerivAt g (deriv g x) x :=
  (hg.differentiable one_ne_zero x).hasDerivAt

/-- Sum rule for `HasDerivAt` indexed over the four `SIRCCompartment` compartments. -/
theorem hasDerivAt_sum_sirc {f : SIRCCompartment → ℝ → ℝ} {f' : SIRCCompartment → ℝ}
    {x : ℝ} (hf : ∀ i : SIRCCompartment, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun s ↦ ∑ i : SIRCCompartment, f i s) (∑ i : SIRCCompartment, f' i) x := by
  simpa only [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hf i

private lemma hasDerivAt_integral_of_contDiff_one {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (a b t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in a..b, f s x)
      (∫ x in a..b, deriv (fun s ↦ f s x) t) t := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (a := a) (b := b) (x₀ := t) Filter.univ_mem hf.contDiffOn
  have hd := hfd.hasDerivAt
  have hcont_clm : Continuous (fun x : ℝ ↦ fderiv ℝ (fun s ↦ f s x) t) := by
    have hswap : ContDiff ℝ 1 (Function.uncurry fun x s ↦ f s x) :=
      hf.comp (contDiff_snd.prodMk contDiff_fst)
    exact Continuous.fderiv_one hswap continuous_const
  have hint : IntervalIntegrable (fun x : ℝ ↦ fderiv ℝ (fun s ↦ f s x) t)
      MeasureTheory.volume a b := hcont_clm.intervalIntegrable a b
  rwa [ContinuousLinearMap.intervalIntegral_apply hint 1] at hd

private lemma swap_intervalIntegral_of_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    ∫ t in a..b, ∫ x in c..d, F t x = ∫ x in c..d, ∫ t in a..b, F t x := by
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
  exact (hF.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- Differentiation under a univariate interval integral on `a..b` from joint `ContinuousOn`
hypotheses on `[η₀ - r, η₀ + r] × uIcc a b`. -/
theorem hasDerivAt_intervalIntegral_of_continuousOn {F F' : ℝ → ℝ → ℝ}
    {a b η₀ r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc (η₀ - r) (η₀ + r) ×ˢ Set.uIcc a b))
    (hF' : ContinuousOn (Function.uncurry F') (Set.Icc (η₀ - r) (η₀ + r) ×ˢ Set.uIcc a b))
    (hderiv : ∀ η ∈ Set.Ioo (η₀ - r) (η₀ + r), ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ F s x) (F' η x) η) :
    HasDerivAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, F' η₀ x) η₀ := by
  have hK : IsCompact (Set.Icc (η₀ - r) (η₀ + r) ×ˢ Set.uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  have hne : (Set.Icc (η₀ - r) (η₀ + r) ×ˢ Set.uIcc a b).Nonempty :=
    ⟨(η₀, a), ⟨by linarith, by linarith⟩, Set.left_mem_uIcc⟩
  obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne hF'.norm
  let B : ℝ := ‖Function.uncurry F' p₀‖
  have hs : Set.Ioo (η₀ - r) (η₀ + r) ∈ nhds η₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hη₀_mem : η₀ ∈ Set.Icc (η₀ - r) (η₀ + r) := ⟨by linarith, by linarith⟩
  have hF_slice : ∀ η ∈ Set.Icc (η₀ - r) (η₀ + r), ContinuousOn (F η) (Set.uIcc a b) :=
    fun η hη ↦ hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hη, hx⟩
  have hF'_slice : ContinuousOn (F' η₀) (Set.uIcc a b) :=
    hF'.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hη₀_mem, hx⟩
  have hmeas : ∀ᶠ η in nhds η₀, MeasureTheory.AEStronglyMeasurable (F η)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    filter_upwards [hs] with η hη
    exact (intervalIntegrable_iff.mp
      ((hF_slice η ⟨hη.1.le, hη.2.le⟩).intervalIntegrable)).aestronglyMeasurable
  have hint₀ : IntervalIntegrable (F η₀) MeasureTheory.volume a b :=
    (hF_slice η₀ hη₀_mem).intervalIntegrable
  have hmeas' : MeasureTheory.AEStronglyMeasurable (F' η₀)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (intervalIntegrable_iff.mp hF'_slice.intervalIntegrable).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b →
      ∀ η ∈ Set.Ioo (η₀ - r) (η₀ + r), ‖F' η x‖ ≤ B :=
    Filter.Eventually.of_forall fun x hx η hη ↦
      isMaxOn_iff.mp hp₀ (η, x) ⟨⟨hη.1.le, hη.2.le⟩, Set.uIoc_subset_uIcc hx⟩
  have hdiff : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b →
      ∀ η ∈ Set.Ioo (η₀ - r) (η₀ + r), HasDerivAt (fun s ↦ F s x) (F' η x) η :=
    Filter.Eventually.of_forall fun x hx η hη ↦ hderiv η hη x (Set.uIoc_subset_uIcc hx)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint₀ hmeas'
    hbound intervalIntegrable_const hdiff).2

/-- Continuity on `S` of a parametric integral `p ↦ ∫ x in 0..1, H p x` from `ContinuousOn` on
`S × [0, 1]`. -/
theorem continuousOn_unit_intervalIntegral {X : Type*} [TopologicalSpace X]
    {H : X → ℝ → ℝ} {S : Set X}
    (hH : ContinuousOn (Function.uncurry H) (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p ↦ ∫ x in (0 : ℝ)..1, H p x) S := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Set.uIcc (0 : ℝ) 1, clamp x = x := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
  rw [continuousOn_iff_continuous_domRestrict]
  have hH_dom : Continuous ((S ×ˢ Set.Icc (0 : ℝ) 1).domRestrict (Function.uncurry H)) :=
    continuousOn_iff_continuous_domRestrict.mp hH
  have hsub_cont : Continuous (Function.uncurry fun (p : S) (x : ℝ) ↦ H p.1 (clamp x)) := by
    have hg : Continuous (fun q : S × ℝ ↦
        (⟨(q.1.1, clamp q.2), ⟨q.1.2, hclamp_mem q.2⟩⟩ : ↥(S ×ˢ Set.Icc (0 : ℝ) 1))) :=
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk (hclamp_cont.comp continuous_snd)) _
    exact hH_dom.comp hg
  have hint_cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hsub_cont 0 1
  refine hint_cont.congr fun p ↦ ?_
  change (∫ x in (0 : ℝ)..1, H p.1 (clamp x)) = ∫ x in (0 : ℝ)..1, H p.1 x
  exact intervalIntegral.integral_congr fun x hx ↦ congrArg (H p.1) (hclamp_eq x hx)

/-- Differentiation under a double spacetime interval integral `∫ t in 0..T, ∫ x in 0..1, Φ η t x`
at `η = 0` from joint `ContinuousOn` hypotheses on `[-r, r] × uIcc 0 T × [0, 1]`. -/
theorem hasDerivAt_double_intervalIntegral {Φ Φ' : ℝ → ℝ → ℝ → ℝ} {T r : ℝ}
    (hr : 0 < r)
    (hΦ : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2)
      (Set.Icc (-r) r ×ˢ (Set.uIcc 0 T ×ˢ Set.Icc 0 1)))
    (hΦ' : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Φ' q.1 q.2.1 q.2.2)
      (Set.Icc (-r) r ×ˢ (Set.uIcc 0 T ×ˢ Set.Icc 0 1)))
    (hderiv : ∀ η ∈ Set.Icc (-r) r, ∀ t ∈ Set.uIcc 0 T, ∀ x ∈ Set.Icc 0 1,
      HasDerivAt (fun s ↦ Φ s t x) (Φ' η t x) η) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, Φ s t x)
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, Φ' 0 t x) 0 := by
  have hr₂ : 0 < r / 2 := half_pos hr
  have hsub_r : Set.Icc (0 - r / 2) (0 + r / 2) ⊆ Set.Icc (-r) r :=
    fun η hη ↦ ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hG_cont : ContinuousOn (Function.uncurry fun s t ↦ ∫ x in (0 : ℝ)..1, Φ s t x)
      (Set.Icc (0 - r / 2) (0 + r / 2) ×ˢ Set.uIcc 0 T) := by
    refine (continuousOn_unit_intervalIntegral (S := Set.Icc (-r) r ×ˢ Set.uIcc 0 T) ?_).mono
      (Set.prod_mono_left hsub_r)
    exact hΦ.comp (continuousOn_fst.fst.prodMk (continuousOn_fst.snd.prodMk continuousOn_snd))
      fun q hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩
  have hG'_cont : ContinuousOn (Function.uncurry fun s t ↦ ∫ x in (0 : ℝ)..1, Φ' s t x)
      (Set.Icc (0 - r / 2) (0 + r / 2) ×ˢ Set.uIcc 0 T) := by
    refine (continuousOn_unit_intervalIntegral (S := Set.Icc (-r) r ×ˢ Set.uIcc 0 T) ?_).mono
      (Set.prod_mono_left hsub_r)
    exact hΦ'.comp (continuousOn_fst.fst.prodMk (continuousOn_fst.snd.prodMk continuousOn_snd))
      fun q hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩
  refine hasDerivAt_intervalIntegral_of_continuousOn hr₂ hG_cont hG'_cont ?_
  intro η₁ hη₁ t ht
  have hsub₁ : Set.Icc (η₁ - r / 2) (η₁ + r / 2) ⊆ Set.Icc (-r) r :=
    fun s hs ↦ ⟨by linarith [hs.1, hη₁.1], by linarith [hs.2, hη₁.2]⟩
  have huIcc01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  refine hasDerivAt_intervalIntegral_of_continuousOn
    (F := fun s x ↦ Φ s t x) (F' := fun s x ↦ Φ' s t x) hr₂ ?_ ?_ ?_
  · rw [huIcc01]
    exact hΦ.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hsub₁ hp.1, ht, hp.2⟩
  · rw [huIcc01]
    exact hΦ'.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hsub₁ hp.1, ht, hp.2⟩
  · intro s hs x hx
    rw [huIcc01] at hx
    exact hderiv s (hsub₁ ⟨hs.1.le, hs.2.le⟩) t ht x hx

/-- Pulls the `SIRCCompartment` sum and negation inside a double spacetime interval integral. -/
theorem sum_neg_double_intervalIntegral_eq {T : ℝ} {f : SIRCCompartment → ℝ → ℝ → ℝ}
    (hf : ∀ i : SIRCCompartment, Continuous (Function.uncurry (f i))) :
    (∑ i : SIRCCompartment, -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, f i t x)) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, f i t x) := by
  rw [Finset.sum_neg_distrib, neg_inj, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hfin : ∑ i : SIRCCompartment, ∫ x in (0 : ℝ)..1, f i t x =
        ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, f i t x := by
      rw [← intervalIntegral.integral_finsetSum]
      intro i _
      exact ((hf i).comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
        continuous_id)).intervalIntegrable 0 1
    exact hfin
  · intro i _
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) (hf i) 0 1).intervalIntegrable 0 T

/-! ### 2. Single-Population 1D Fokker–Planck PDE -/

/-- Pointwise residual of the one-dimensional Kolmogorov–Fokker–Planck equation
`∂_t m - (σ^2 / 2) ∂_{xx} m + ∂_x (m α) = 0` for agent density `m` and strategy `α`. -/
noncomputable def fokkerPlanckResidual (σ : ℝ) (m α : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ m s x) t - σ ^ 2 / 2 * deriv (deriv (fun y ↦ m t y)) x +
    deriv (fun y ↦ m t y * α t y) x

theorem fokkerPlanckResidual_def (σ : ℝ) (m α : ℝ → ℝ → ℝ) (t x : ℝ) :
    fokkerPlanckResidual σ m α t x =
      deriv (fun s ↦ m s x) t - σ ^ 2 / 2 * deriv (deriv (fun y ↦ m t y)) x +
        deriv (fun y ↦ m t y * α t y) x := by rfl

@[simp, grind =]
theorem fokkerPlanckResidual_zero_density (σ : ℝ) (α : ℝ → ℝ → ℝ) (t x : ℝ) :
    fokkerPlanckResidual σ (fun _ _ ↦ 0) α t x = 0 := by
  simp [fokkerPlanckResidual_def]

@[simp, grind =]
theorem fokkerPlanckResidual_neg_sigma (σ : ℝ) (m α : ℝ → ℝ → ℝ) (t x : ℝ) :
    fokkerPlanckResidual (-σ) m α t x = fokkerPlanckResidual σ m α t x := by
  simp [fokkerPlanckResidual_def]

/-- `IsFokkerPlanckSolution T σ m₀ m α` states that `(m, α)` satisfies the one-dimensional
Fokker–Planck equation on `[0, T] × [0, 1]` with initial density `m₀` on `[0, 1]` and homogeneous
Neumann boundary conditions at `x = 0` and `x = 1` across `[0, T]`. -/
def IsFokkerPlanckSolution (T σ : ℝ) (m₀ : ℝ → ℝ) (m α : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, fokkerPlanckResidual σ m α t x = 0) ∧
  (∀ x ∈ Set.Icc 0 1, m 0 x = m₀ x) ∧
  (∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ m t y) 0 = 0 ∧ deriv (fun y ↦ m t y) 1 = 0)

theorem isFokkerPlanckSolution_def (T σ : ℝ) (m₀ : ℝ → ℝ) (m α : ℝ → ℝ → ℝ) :
    IsFokkerPlanckSolution T σ m₀ m α =
      ((∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, fokkerPlanckResidual σ m α t x = 0) ∧
       (∀ x ∈ Set.Icc 0 1, m 0 x = m₀ x) ∧
       (∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ m t y) 0 = 0 ∧ deriv (fun y ↦ m t y) 1 = 0)) := by rfl

@[simp, grind =]
theorem isFokkerPlanckSolution_iff {T σ : ℝ} {m₀ : ℝ → ℝ} {m α : ℝ → ℝ → ℝ} :
    IsFokkerPlanckSolution T σ m₀ m α ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, fokkerPlanckResidual σ m α t x = 0) ∧
      (∀ x ∈ Set.Icc 0 1, m 0 x = m₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ m t y) 0 = 0 ∧ deriv (fun y ↦ m t y) 1 = 0) := Iff.rfl

/-- Instantaneous conservation of total spatial mass for a `C^2` Fokker–Planck solution with `C^1`
control satisfying zero boundary drift `α t 0 = 0` and `α t 1 = 0`. -/
theorem IsFokkerPlanckSolution.hasDerivAt_totalMass {T σ t : ℝ} {m₀ : ℝ → ℝ}
    {m α : ℝ → ℝ → ℝ} (hm : IsFokkerPlanckSolution T σ m₀ m α)
    (hm_reg : ContDiff ℝ 2 (Function.uncurry m))
    (hα_reg : ContDiff ℝ 1 (Function.uncurry α))
    (ht : t ∈ Set.Icc 0 T) (hflux : α t 0 = 0 ∧ α t 1 = 0) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, m s x) 0 t := by
  have hd := hasDerivAt_integral_of_contDiff_one (hm_reg.of_le one_le_two) 0 1 t
  have hrw : (∫ x in (0 : ℝ)..1, deriv (fun s ↦ m s x) t) =
      ∫ x in (0 : ℝ)..1,
        (σ ^ 2 / 2 * deriv (deriv (fun y ↦ m t y)) x - deriv (fun y ↦ m t y * α t y) x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hres := hm.1 t ht x hx
    rw [fokkerPlanckResidual_def] at hres
    linarith
  have hm_slice : ContDiff ℝ 2 (fun y ↦ m t y) := contDiff_slice_right hm_reg t
  have hm_x_reg : ContDiff ℝ 1 (deriv (fun y ↦ m t y)) := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ m p.1 y) p.2) :=
      contDiff_deriv_right (n := 1) hm_reg (by norm_num)
    exact h1.comp (contDiff_const.prodMk contDiff_id)
  have hflux_reg : ContDiff ℝ 1 (fun y ↦ m t y * α t y) :=
    (hm_slice.of_le one_le_two).mul (contDiff_slice_right hα_reg t)
  have hint_diff1 : IntervalIntegrable (deriv (deriv (fun y ↦ m t y)))
      MeasureTheory.volume 0 1 :=
    (continuous_deriv_of_contDiff_one hm_x_reg).intervalIntegrable 0 1
  have hint_diff : IntervalIntegrable
      (fun x ↦ σ ^ 2 / 2 * deriv (deriv (fun y ↦ m t y)) x) MeasureTheory.volume 0 1 :=
    hint_diff1.const_mul _
  have hint_adv : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ m t y * α t y) x) MeasureTheory.volume 0 1 :=
    (continuous_deriv_of_contDiff_one hflux_reg).intervalIntegrable 0 1
  have hdiff_zero : (∫ x in (0 : ℝ)..1, deriv (deriv (fun y ↦ m t y)) x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_of_contDiff_one hm_x_reg x) hint_diff1]
    rw [(hm.2.2 t ht).2, (hm.2.2 t ht).1, sub_self]
  have hadv_zero : (∫ x in (0 : ℝ)..1, deriv (fun y ↦ m t y * α t y) x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_of_contDiff_one hflux_reg x) hint_adv]
    simp [hflux.1, hflux.2]
  have hzero : (∫ x in (0 : ℝ)..1, deriv (fun s ↦ m s x) t) = 0 := by
    rw [hrw, intervalIntegral.integral_sub hint_diff hint_adv,
      intervalIntegral.integral_const_mul, hdiff_zero, hadv_zero]
    ring
  rwa [hzero] at hd

/-- Total spatial mass invariance on `[0, T]` for a `C^2` Fokker–Planck solution with `C^1`
zero-boundary-flux control. -/
theorem IsFokkerPlanckSolution.totalMass_eq_initial {T σ t : ℝ} {m₀ : ℝ → ℝ}
    {m α : ℝ → ℝ → ℝ} (hm : IsFokkerPlanckSolution T σ m₀ m α) (hT : 0 ≤ T)
    (hm_reg : ContDiff ℝ 2 (Function.uncurry m))
    (hα_reg : ContDiff ℝ 1 (Function.uncurry α))
    (hflux : ∀ s ∈ Set.Icc 0 T, α s 0 = 0 ∧ α s 1 = 0) (ht : t ∈ Set.Icc 0 T) :
    ∫ x in (0 : ℝ)..1, m t x = ∫ x in (0 : ℝ)..1, m₀ x := by
  have hconst := eq_initial_of_hasDerivAt_zero_on_Icc hT
    (fun s hs ↦ hm.hasDerivAt_totalMass hm_reg hα_reg hs (hflux s hs)) ht
  refine hconst.trans (intervalIntegral.integral_congr fun x hx ↦ ?_)
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact hm.2.1 x hx

/-! ### 3. Spatial Four-Compartment MFG-SIRC PDE System -/

/-- Pointwise residual of the spatial four-compartment MFG-SIRC PDE system for compartment `i`,
combining transport `∂_t m_i + ∂_x (m_i α_i)`, nonlinear SIRC reaction `-sircReaction`, and
stochastic diffusion `-(σ_i^2 / 2) ∂_{xx} m_i`. -/
noncomputable def mfgSIRCPDEResidual (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m α : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ m i s x) t + deriv (fun y ↦ m i t y * α i t y) x -
    sircReaction β μ ε γ δ (fun j ↦ m j t x) i -
    (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x

theorem mfgSIRCPDEResidual_def (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m α : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    mfgSIRCPDEResidual β μ ε γ δ σ m α i t x =
      deriv (fun s ↦ m i s x) t + deriv (fun y ↦ m i t y * α i t y) x -
        sircReaction β μ ε γ δ (fun j ↦ m j t x) i -
        (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x := by rfl

/-- Explicit susceptible-compartment (`S`) MFG-SIRC PDE residual. -/
theorem mfgSIRCPDEResidual_S (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m α : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) :
    mfgSIRCPDEResidual β μ ε γ δ σ m α .S t x =
      deriv (fun s ↦ m .S s x) t + deriv (fun y ↦ m .S t y * α .S t y) x +
        β * m .S t x * m .I t x - μ * m .C t x -
        (σ .S) ^ 2 / 2 * deriv (deriv (fun y ↦ m .S t y)) x := by
  rw [mfgSIRCPDEResidual_def, sircReaction_S]
  ring

/-- Explicit infected-compartment (`I`) MFG-SIRC PDE residual. -/
theorem mfgSIRCPDEResidual_I (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m α : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) :
    mfgSIRCPDEResidual β μ ε γ δ σ m α .I t x =
      deriv (fun s ↦ m .I s x) t + deriv (fun y ↦ m .I t y * α .I t y) x -
        β * m .S t x * m .I t x - ε * β * m .C t x * m .I t x + γ * m .I t x -
        (σ .I) ^ 2 / 2 * deriv (deriv (fun y ↦ m .I t y)) x := by
  rw [mfgSIRCPDEResidual_def, sircReaction_I]
  ring

/-- Explicit recovered-compartment (`R`) MFG-SIRC PDE residual. -/
theorem mfgSIRCPDEResidual_R (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m α : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) :
    mfgSIRCPDEResidual β μ ε γ δ σ m α .R t x =
      deriv (fun s ↦ m .R s x) t + deriv (fun y ↦ m .R t y * α .R t y) x -
        (1 - ε) * β * m .C t x * m .I t x - γ * m .I t x + δ * m .R t x -
        (σ .R) ^ 2 / 2 * deriv (deriv (fun y ↦ m .R t y)) x := by
  rw [mfgSIRCPDEResidual_def, sircReaction_R]
  ring

/-- Explicit cross-immune-compartment (`C`) MFG-SIRC PDE residual. -/
theorem mfgSIRCPDEResidual_C (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m α : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) :
    mfgSIRCPDEResidual β μ ε γ δ σ m α .C t x =
      deriv (fun s ↦ m .C s x) t + deriv (fun y ↦ m .C t y * α .C t y) x -
        δ * m .R t x + β * m .C t x * m .I t x + μ * m .C t x -
        (σ .C) ^ 2 / 2 * deriv (deriv (fun y ↦ m .C t y)) x := by
  rw [mfgSIRCPDEResidual_def, sircReaction_C]
  ring

/-- Homogeneous Neumann boundary conditions `∂_x v_i(t, 0) = ∂_x v_i(t, 1) = 0` across all four
SIRC compartments on `[0, T]`. -/
def SatisfiesNeumannBC (v : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun y ↦ v i t y) 0 0 ∧ HasDerivAt (fun y ↦ v i t y) 0 1

theorem satisfiesNeumannBC_def (v : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ) :
    SatisfiesNeumannBC v T =
      (∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun y ↦ v i t y) 0 0 ∧ HasDerivAt (fun y ↦ v i t y) 0 1) := by rfl

@[simp, grind =]
theorem satisfiesNeumannBC_iff {v : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ} :
    SatisfiesNeumannBC v T ↔
      ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun y ↦ v i t y) 0 0 ∧ HasDerivAt (fun y ↦ v i t y) 0 1 := Iff.rfl

/-- The identically zero field satisfies homogeneous Neumann boundary conditions on `[0, T]`. -/
theorem satisfiesNeumannBC_zero (T : ℝ) :
    SatisfiesNeumannBC (0 : SIRCCompartment → ℝ → ℝ → ℝ) T := by
  intro _ _ _
  exact ⟨hasDerivAt_const 0 0, hasDerivAt_const 1 0⟩

/-- Scalar multiples of homogeneous-Neumann test fields continue to satisfy
`SatisfiesNeumannBC`. -/
theorem SatisfiesNeumannBC.smul {v : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ}
    (hv : SatisfiesNeumannBC v T) (c : ℝ) :
    SatisfiesNeumannBC (c • v) T := by
  intro i t ht
  obtain ⟨h0, h1⟩ := hv i t ht
  have hs0 : HasDerivAt (fun y ↦ (c • v) i t y) (c * 0) 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul] using h0.const_mul c
  have hs1 : HasDerivAt (fun y ↦ (c • v) i t y) (c * 0) 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul] using h1.const_mul c
  rw [mul_zero] at hs0 hs1
  exact ⟨hs0, hs1⟩

/-- Homogeneous Dirichlet boundary conditions `α_i(t, 0) = α_i(t, 1) = 0` on the compartment
controls across `[0, T]`. -/
def SatisfiesZeroBoundaryControl (α : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, α i t 0 = 0 ∧ α i t 1 = 0

theorem satisfiesZeroBoundaryControl_def (α : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ) :
    SatisfiesZeroBoundaryControl α T =
      (∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, α i t 0 = 0 ∧ α i t 1 = 0) := by rfl

@[simp, grind =]
theorem satisfiesZeroBoundaryControl_iff {α : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ} :
    SatisfiesZeroBoundaryControl α T ↔
      ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, α i t 0 = 0 ∧ α i t 1 = 0 := Iff.rfl

/-- The identically zero control field satisfies homogeneous Dirichlet boundary conditions. -/
theorem satisfiesZeroBoundaryControl_zero (T : ℝ) :
    SatisfiesZeroBoundaryControl (0 : SIRCCompartment → ℝ → ℝ → ℝ) T := by
  intro _ _ _
  simp

/-- `IsMFGSIRCPDESolution T β μ ε γ δ σ m₀ m α` states that `(m, α)` solves the four-compartment
spatial MFG-SIRC PDE system on `[0, T] × [0, 1]` with initial densities `m₀` on `[0, 1]` and
homogeneous Neumann boundary conditions across `[0, T]`. -/
def IsMFGSIRCPDESolution (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α : SIRCCompartment → ℝ → ℝ → ℝ) : Prop :=
  (∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
    mfgSIRCPDEResidual β μ ε γ δ σ m α i t x = 0) ∧
  (∀ i : SIRCCompartment, ∀ x ∈ Set.Icc 0 1, m i 0 x = m₀ i x) ∧
  SatisfiesNeumannBC m T

theorem isMFGSIRCPDESolution_def (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α : SIRCCompartment → ℝ → ℝ → ℝ) :
    IsMFGSIRCPDESolution T β μ ε γ δ σ m₀ m α =
      ((∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
        mfgSIRCPDEResidual β μ ε γ δ σ m α i t x = 0) ∧
       (∀ i : SIRCCompartment, ∀ x ∈ Set.Icc 0 1, m i 0 x = m₀ i x) ∧
       SatisfiesNeumannBC m T) := by rfl

@[simp, grind =]
theorem isMFGSIRCPDESolution_iff {T β μ ε γ δ : ℝ} {σ : SIRCCompartment → ℝ}
    {m₀ : SIRCCompartment → ℝ → ℝ} {m α : SIRCCompartment → ℝ → ℝ → ℝ} :
    IsMFGSIRCPDESolution T β μ ε γ δ σ m₀ m α ↔
      (∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
        mfgSIRCPDEResidual β μ ε γ δ σ m α i t x = 0) ∧
      (∀ i : SIRCCompartment, ∀ x ∈ Set.Icc 0 1, m i 0 x = m₀ i x) ∧
      SatisfiesNeumannBC m T := Iff.rfl

/-- Summing the four MFG-SIRC PDE residuals under common diffusion `σ₀` and common drift `α₀`
cancels the nonlinear SIRC reaction terms and recovers the single-population Fokker–Planck
residual for the total density `∑ i, m i`. -/
theorem sum_mfgSIRCPDEResidual_eq_fokkerPlanckResidual (β μ ε γ δ σ₀ : ℝ)
    {m : SIRCCompartment → ℝ → ℝ → ℝ} {α₀ : ℝ → ℝ → ℝ}
    (hm_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (m i)))
    (hα_reg : ContDiff ℝ 1 (Function.uncurry α₀)) (t x : ℝ) :
    ∑ i : SIRCCompartment,
        mfgSIRCPDEResidual β μ ε γ δ (fun _ ↦ σ₀) m (fun _ ↦ α₀) i t x =
      fokkerPlanckResidual σ₀ (fun s y ↦ ∑ i : SIRCCompartment, m i s y) α₀ t x := by
  have hd_t : HasDerivAt (fun s ↦ ∑ i : SIRCCompartment, m i s x)
      (∑ i : SIRCCompartment, deriv (fun s ↦ m i s x) t) t :=
    hasDerivAt_sum_sirc fun i ↦
      hasDerivAt_of_contDiff_one ((contDiff_slice_left (hm_reg i) x).of_le one_le_two) t
  have hd_adv : HasDerivAt (fun y ↦ (∑ i : SIRCCompartment, m i t y) * α₀ t y)
      (∑ i : SIRCCompartment, deriv (fun y ↦ m i t y * α₀ t y) x) x := by
    have hsum := hasDerivAt_sum_sirc (f := fun i y ↦ m i t y * α₀ t y) fun i ↦
      hasDerivAt_of_contDiff_one
        (((contDiff_slice_right (hm_reg i) t).of_le one_le_two).mul
          (contDiff_slice_right hα_reg t)) x
    simpa only [Finset.sum_mul] using hsum
  have hd_x1 : deriv (fun y ↦ ∑ i : SIRCCompartment, m i t y) =
      fun y ↦ ∑ i : SIRCCompartment, deriv (fun z ↦ m i t z) y := by
    ext y
    exact (hasDerivAt_sum_sirc fun i ↦
      hasDerivAt_of_contDiff_one ((contDiff_slice_right (hm_reg i) t).of_le one_le_two) y).deriv
  have hd_x2 : HasDerivAt (deriv (fun y ↦ ∑ i : SIRCCompartment, m i t y))
      (∑ i : SIRCCompartment, deriv (deriv (fun z ↦ m i t z)) x) x := by
    rw [hd_x1]
    refine hasDerivAt_sum_sirc fun i ↦ ?_
    have hm_x_reg : ContDiff ℝ 1 (deriv (fun z ↦ m i t z)) :=
      (contDiff_deriv_right (n := 1) (hm_reg i) (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)
    exact hasDerivAt_of_contDiff_one hm_x_reg x
  simp only [mfgSIRCPDEResidual_def, fokkerPlanckResidual_def, hd_t.deriv, hd_adv.deriv,
    hd_x2.deriv]
  calc ∑ i : SIRCCompartment,
        (deriv (fun s ↦ m i s x) t + deriv (fun y ↦ m i t y * α₀ t y) x -
          sircReaction β μ ε γ δ (fun j ↦ m j t x) i -
          σ₀ ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x)
    _ = (∑ i : SIRCCompartment, deriv (fun s ↦ m i s x) t) +
        (∑ i : SIRCCompartment, deriv (fun y ↦ m i t y * α₀ t y) x) -
        (∑ i : SIRCCompartment, sircReaction β μ ε γ δ (fun j ↦ m j t x) i) -
        σ₀ ^ 2 / 2 * ∑ i : SIRCCompartment, deriv (deriv (fun y ↦ m i t y)) x := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    _ = (∑ i : SIRCCompartment, deriv (fun s ↦ m i s x) t) -
        σ₀ ^ 2 / 2 * (∑ i : SIRCCompartment, deriv (deriv (fun z ↦ m i t z)) x) +
        ∑ i : SIRCCompartment, deriv (fun y ↦ m i t y * α₀ t y) x := by
      rw [sum_sircReaction]
      ring

/-- Under common diffusion `σ₀` and common control `α₀`, the total population density
`∑ i, m i` of any smooth `IsMFGSIRCPDESolution` solves `IsFokkerPlanckSolution`. -/
theorem IsMFGSIRCPDESolution.to_isFokkerPlanckSolution {T β μ ε γ δ σ₀ : ℝ}
    {m₀ : SIRCCompartment → ℝ → ℝ} {m : SIRCCompartment → ℝ → ℝ → ℝ} {α₀ : ℝ → ℝ → ℝ}
    (hm : IsMFGSIRCPDESolution T β μ ε γ δ (fun _ ↦ σ₀) m₀ m (fun _ ↦ α₀))
    (hm_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (m i)))
    (hα_reg : ContDiff ℝ 1 (Function.uncurry α₀)) :
    IsFokkerPlanckSolution T σ₀ (fun x ↦ ∑ i : SIRCCompartment, m₀ i x)
      (fun t x ↦ ∑ i : SIRCCompartment, m i t x) α₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x hx
    rw [← sum_mfgSIRCPDEResidual_eq_fokkerPlanckResidual β μ ε γ δ σ₀ hm_reg hα_reg t x]
    exact Finset.sum_eq_zero fun i _ ↦ hm.1 i t ht x hx
  · intro x hx
    exact Finset.sum_congr rfl fun i _ ↦ hm.2.1 i x hx
  · intro t ht
    have hd : ∀ x : ℝ, deriv (fun y ↦ ∑ i : SIRCCompartment, m i t y) x =
        ∑ i : SIRCCompartment, deriv (fun y ↦ m i t y) x := fun x ↦
      (hasDerivAt_sum_sirc fun i ↦
        hasDerivAt_of_contDiff_one ((contDiff_slice_right (hm_reg i) t).of_le one_le_two) x).deriv
    rw [hd 0, hd 1]
    exact ⟨Finset.sum_eq_zero fun i _ ↦ (hm.2.2 i t ht).1.deriv,
      Finset.sum_eq_zero fun i _ ↦ (hm.2.2 i t ht).2.deriv⟩

/-- Spatial mass balance identity: for integrable compartment densities on `[0, 1]`, the integral
of the total population density equals the sum of the four compartment masses. -/
theorem integral_sum_sircCompartment {m : SIRCCompartment → ℝ → ℝ → ℝ} {t : ℝ}
    (hm_int : ∀ i : SIRCCompartment,
      IntervalIntegrable (fun x ↦ m i t x) MeasureTheory.volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, m i t x =
      ∑ i : SIRCCompartment, ∫ x in (0 : ℝ)..1, m i t x :=
  intervalIntegral.integral_finsetSum fun i _ ↦ hm_int i

/-- Instantaneous conservation of total population mass across all four SIRC compartments for any
`C^2` solution of `IsMFGSIRCPDESolution` with `C^1` controls satisfying
`SatisfiesZeroBoundaryControl` (allowing compartment-dependent diffusions `σ_i` and controls
`α_i`). -/
theorem IsMFGSIRCPDESolution.hasDerivAt_totalMass {T β μ ε γ δ t : ℝ}
    {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m α : SIRCCompartment → ℝ → ℝ → ℝ}
    (hm : IsMFGSIRCPDESolution T β μ ε γ δ σ m₀ m α)
    (hα_bc : SatisfiesZeroBoundaryControl α T)
    (hm_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (m i)))
    (hα_reg : ∀ i : SIRCCompartment, ContDiff ℝ 1 (Function.uncurry (α i)))
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, m i s x) 0 t := by
  have hm_tot_reg : ContDiff ℝ 2
      (Function.uncurry fun s x ↦ ∑ i : SIRCCompartment, m i s x) := by
    have h : (Function.uncurry fun s x ↦ ∑ i : SIRCCompartment, m i s x) =
        fun p : ℝ × ℝ ↦ ∑ i : SIRCCompartment, Function.uncurry (m i) p := by rfl
    rw [h]
    exact ContDiff.sum fun i _ ↦ hm_reg i
  have hd := hasDerivAt_integral_of_contDiff_one (hm_tot_reg.of_le one_le_two) 0 1 t
  have hsum_deriv : ∀ x ∈ Set.Icc 0 1,
      deriv (fun s ↦ ∑ i : SIRCCompartment, m i s x) t =
        ∑ i : SIRCCompartment,
          ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x -
            deriv (fun y ↦ m i t y * α i t y) x) := by
    intro x hx
    have hd_s : deriv (fun s ↦ ∑ i : SIRCCompartment, m i s x) t =
        ∑ i : SIRCCompartment, deriv (fun s ↦ m i s x) t :=
      (hasDerivAt_sum_sirc fun i ↦
        hasDerivAt_of_contDiff_one ((contDiff_slice_left (hm_reg i) x).of_le one_le_two) t).deriv
    rw [hd_s]
    have hres_sum : ∑ i : SIRCCompartment, mfgSIRCPDEResidual β μ ε γ δ σ m α i t x = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hm.1 i t ht x hx
    have hsplit : ∑ i : SIRCCompartment, mfgSIRCPDEResidual β μ ε γ δ σ m α i t x =
        (∑ i : SIRCCompartment, deriv (fun s ↦ m i s x) t) -
        ∑ i : SIRCCompartment,
          ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x -
            deriv (fun y ↦ m i t y * α i t y) x) -
        ∑ i : SIRCCompartment, sircReaction β μ ε γ δ (fun j ↦ m j t x) i := by
      simp only [mfgSIRCPDEResidual_def, sub_eq_add_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      ring
    rw [sum_sircReaction, sub_zero] at hsplit
    linarith
  have hint_term : ∀ i : SIRCCompartment,
      (∫ x in (0 : ℝ)..1,
        ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x -
          deriv (fun y ↦ m i t y * α i t y) x)) = 0 := by
    intro i
    have hm_x_reg : ContDiff ℝ 1 (deriv (fun y ↦ m i t y)) :=
      (contDiff_deriv_right (n := 1) (hm_reg i) (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)
    have hflux_reg : ContDiff ℝ 1 (fun y ↦ m i t y * α i t y) :=
      ((contDiff_slice_right (hm_reg i) t).of_le one_le_two).mul
        (contDiff_slice_right (hα_reg i) t)
    have hint1 : IntervalIntegrable (deriv (deriv (fun y ↦ m i t y)))
        MeasureTheory.volume 0 1 :=
      (continuous_deriv_of_contDiff_one hm_x_reg).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun x ↦ deriv (fun y ↦ m i t y * α i t y) x)
        MeasureTheory.volume 0 1 :=
      (continuous_deriv_of_contDiff_one hflux_reg).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (hint1.const_mul _) hint2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_of_contDiff_one hm_x_reg x) hint1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_of_contDiff_one hflux_reg x) hint2]
    obtain ⟨hm0, hm1⟩ := hm.2.2 i t ht
    obtain ⟨hα0, hα1⟩ := hα_bc i t ht
    simp [hm0.deriv, hm1.deriv, hα0, hα1]
  have hzero : (∫ x in (0 : ℝ)..1, deriv (fun s ↦ ∑ i : SIRCCompartment, m i s x) t) = 0 := by
    have hcongr : (∫ x in (0 : ℝ)..1, deriv (fun s ↦ ∑ i : SIRCCompartment, m i s x) t) =
        ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment,
          ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x -
            deriv (fun y ↦ m i t y * α i t y) x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact hsum_deriv x hx
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ ↦ hint_term i
    · intro i _
      have hm_x_reg : ContDiff ℝ 1 (deriv (fun y ↦ m i t y)) :=
        (contDiff_deriv_right (n := 1) (hm_reg i) (by norm_num)).comp
          (contDiff_const.prodMk contDiff_id)
      have hflux_reg : ContDiff ℝ 1 (fun y ↦ m i t y * α i t y) :=
        ((contDiff_slice_right (hm_reg i) t).of_le one_le_two).mul
          (contDiff_slice_right (hα_reg i) t)
      exact ((continuous_const.mul (continuous_deriv_of_contDiff_one hm_x_reg)).sub
        (continuous_deriv_of_contDiff_one hflux_reg)).intervalIntegrable 0 1
  rwa [hzero] at hd

/-- Total population mass invariance on `[0, T]` for any `C^2` solution of `IsMFGSIRCPDESolution`
with `C^1` controls satisfying `SatisfiesZeroBoundaryControl`. -/
theorem IsMFGSIRCPDESolution.totalMass_eq_initial {T β μ ε γ δ t : ℝ}
    {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m α : SIRCCompartment → ℝ → ℝ → ℝ}
    (hm : IsMFGSIRCPDESolution T β μ ε γ δ σ m₀ m α) (hT : 0 ≤ T)
    (hα_bc : SatisfiesZeroBoundaryControl α T)
    (hm_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (m i)))
    (hα_reg : ∀ i : SIRCCompartment, ContDiff ℝ 1 (Function.uncurry (α i)))
    (ht : t ∈ Set.Icc 0 T) :
    ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, m i t x =
      ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, m₀ i x := by
  have hconst := eq_initial_of_hasDerivAt_zero_on_Icc hT
    (fun s hs ↦ hm.hasDerivAt_totalMass hα_bc hm_reg hα_reg hs) ht
  refine hconst.trans (intervalIntegral.integral_congr fun x hx ↦ ?_)
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact Finset.sum_congr rfl fun i _ ↦ hm.2.1 i x hx

/-! ### 4. Objective Functional, Weak Forms, and 2D Integration by Parts -/

/-- Mean Field Game social cost functional `J(m, α)` over `[0, T] × [0, 1]`, combining running
strategy-implementation costs, state-dependent isolation payments, and quadratic terminal infected
density cost. -/
noncomputable def mfgCostFunctional (T : ℝ) (c₁ c₂ : SIRCCompartment → ℝ)
    (m α : SIRCCompartment → ℝ → ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
    ∑ i : SIRCCompartment,
      (strategyCostField i (α i t x) t x * m i t x + statePayment c₁ c₂ i t x (m i t x))) +
    ∫ x in (0 : ℝ)..1, (m .I T x) ^ 2 / 2

theorem mfgCostFunctional_def (T : ℝ) (c₁ c₂ : SIRCCompartment → ℝ)
    (m α : SIRCCompartment → ℝ → ℝ → ℝ) :
    mfgCostFunctional T c₁ c₂ m α =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          (strategyCostField i (α i t x) t x * m i t x + statePayment c₁ c₂ i t x (m i t x))) +
        ∫ x in (0 : ℝ)..1, (m .I T x) ^ 2 / 2 := by rfl

/-- Weak PDE residual `L_i(m, α, v)` for compartment `i`, obtained by testing the `i`-th
MFG-SIRC equation against a smooth multiplier `v_i` and integrating by parts in time and space. -/
noncomputable def weakResidual (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ)
    (i : SIRCCompartment) : ℝ :=
  -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
        α i t x * deriv (fun y ↦ v i t y) x) * m i t x) +
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x) +
    ∫ x in (0 : ℝ)..1, (v i T x * m i T x - v i 0 x * m₀ i x)

theorem weakResidual_def (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ)
    (i : SIRCCompartment) :
    weakResidual T β μ ε γ δ σ m₀ m α v i =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
            α i t x * deriv (fun y ↦ v i t y) x) * m i t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x) +
        ∫ x in (0 : ℝ)..1, (v i T x * m i T x - v i 0 x * m₀ i x) := by rfl

@[simp, grind =]
theorem weakResidual_zero_test (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α : SIRCCompartment → ℝ → ℝ → ℝ)
    (i : SIRCCompartment) :
    weakResidual T β μ ε γ δ σ m₀ m α 0 i = 0 := by
  simp [weakResidual_def]

@[simp, grind =]
theorem weakResidual_smul_test (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ)
    (c : ℝ) (i : SIRCCompartment) :
    weakResidual T β μ ε γ δ σ m₀ m α (c • v) i =
      c * weakResidual T β μ ε γ δ σ m₀ m α v i := by
  rw [weakResidual_def, weakResidual_def]
  have h1 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (deriv (fun s ↦ (c • v) i s x) t +
          (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ (c • v) i t y)) x +
          α i t x * deriv (fun y ↦ (c • v) i t y) x) * m i t x) =
      c * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (deriv (fun s ↦ v i s x) t +
          (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
          α i t x * deriv (fun y ↦ v i t y) x) * m i t x := by
    simp only [Pi.smul_apply, smul_eq_mul, deriv_const_mul_field', deriv_const_mul_field]
    have h_in : ∀ t x : ℝ,
        (c * deriv (fun s ↦ v i s x) t +
          (σ i) ^ 2 / 2 * (c * deriv (deriv (fun y ↦ v i t y)) x) +
          α i t x * (c * deriv (fun y ↦ v i t y) x)) * m i t x =
        c * ((deriv (fun s ↦ v i s x) t +
          (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
          α i t x * deriv (fun y ↦ v i t y) x) * m i t x) := fun _ _ ↦ by ring
    simp_rw [h_in, intervalIntegral.integral_const_mul]
  have h2 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * (c • v) i t x) =
      c * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h_in : ∀ t x : ℝ,
        -sircReaction β μ ε γ δ (fun j ↦ m j t x) i * (c * v i t x) =
        c * (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i * v i t x) := fun _ _ ↦ by ring
    simp_rw [h_in, intervalIntegral.integral_const_mul]
  have h3 : (∫ x in (0 : ℝ)..1, ((c • v) i T x * m i T x - (c • v) i 0 x * m₀ i x)) =
      c * ∫ x in (0 : ℝ)..1, (v i T x * m i T x - v i 0 x * m₀ i x) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h_in : ∀ x : ℝ,
        c * v i T x * m i T x - c * v i 0 x * m₀ i x =
        c * (v i T x * m i T x - v i 0 x * m₀ i x) := fun _ ↦ by ring
    simp_rw [h_in, intervalIntegral.integral_const_mul]
  rw [h1, h2, h3]
  ring

/-- Explicit weak residual `L_S` for the susceptible compartment. -/
theorem weakResidual_S (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ) :
    weakResidual T β μ ε γ δ σ m₀ m α v .S =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (deriv (fun s ↦ v .S s x) t + (σ .S) ^ 2 / 2 * deriv (deriv (fun y ↦ v .S t y)) x +
            α .S t x * deriv (fun y ↦ v .S t y) x) * m .S t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (β * m .S t x * m .I t x * v .S t x - μ * m .C t x * v .S t x)) +
        ∫ x in (0 : ℝ)..1, (v .S T x * m .S T x - v .S 0 x * m₀ .S x) := by
  rw [weakResidual_def]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [sircReaction_S]
  ring

/-- Explicit weak residual `L_I` for the infected compartment. -/
theorem weakResidual_I (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ) :
    weakResidual T β μ ε γ δ σ m₀ m α v .I =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (deriv (fun s ↦ v .I s x) t + (σ .I) ^ 2 / 2 * deriv (deriv (fun y ↦ v .I t y)) x +
            α .I t x * deriv (fun y ↦ v .I t y) x) * m .I t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (-β * m .S t x * m .I t x * v .I t x -
            ε * β * m .C t x * m .I t x * v .I t x + γ * m .I t x * v .I t x)) +
        ∫ x in (0 : ℝ)..1, (v .I T x * m .I T x - v .I 0 x * m₀ .I x) := by
  rw [weakResidual_def]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [sircReaction_I]
  ring

/-- Explicit weak residual `L_R` for the recovered compartment. -/
theorem weakResidual_R (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ) :
    weakResidual T β μ ε γ δ σ m₀ m α v .R =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (deriv (fun s ↦ v .R s x) t + (σ .R) ^ 2 / 2 * deriv (deriv (fun y ↦ v .R t y)) x +
            α .R t x * deriv (fun y ↦ v .R t y) x) * m .R t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (-(1 - ε) * β * m .C t x * m .I t x * v .R t x -
            γ * m .I t x * v .R t x + δ * m .R t x * v .R t x)) +
        ∫ x in (0 : ℝ)..1, (v .R T x * m .R T x - v .R 0 x * m₀ .R x) := by
  rw [weakResidual_def]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [sircReaction_R]
  ring

/-- Explicit weak residual `L_C` for the cross-immune compartment. -/
theorem weakResidual_C (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ) :
    weakResidual T β μ ε γ δ σ m₀ m α v .C =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (deriv (fun s ↦ v .C s x) t + (σ .C) ^ 2 / 2 * deriv (deriv (fun y ↦ v .C t y)) x +
            α .C t x * deriv (fun y ↦ v .C t y) x) * m .C t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (-δ * m .R t x * v .C t x + β * m .C t x * m .I t x * v .C t x +
            μ * m .C t x * v .C t x)) +
        ∫ x in (0 : ℝ)..1, (v .C T x * m .C T x - v .C 0 x * m₀ .C x) := by
  rw [weakResidual_def]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [sircReaction_C]
  ring

private lemma continuous_sircReaction_comp (β μ ε γ δ : ℝ)
    {m : SIRCCompartment → ℝ → ℝ → ℝ}
    (hm : ∀ j : SIRCCompartment, Continuous (Function.uncurry (m j)))
    (i : SIRCCompartment) :
    Continuous (fun p : ℝ × ℝ ↦ sircReaction β μ ε γ δ (fun j ↦ m j p.1 p.2) i) := by
  have hm_eval : ∀ j : SIRCCompartment, Continuous (fun p : ℝ × ℝ ↦ m j p.1 p.2) :=
    fun j ↦ hm j
  cases i <;>
    simp only [sircReaction_S, sircReaction_I, sircReaction_R, sircReaction_C] <;>
    fun_prop

/-- Two-dimensional spacetime integration by parts: if `(m, α)` is a `C^2`/`C^1` solution of
`IsMFGSIRCPDESolution` on `[0, T] × [0, 1]` (`0 ≤ T`) with zero boundary control
`SatisfiesZeroBoundaryControl α T`, and `v` is a `C^2` test field satisfying homogeneous Neumann
boundary conditions `SatisfiesNeumannBC v T`, then all four weak residuals vanish identically. -/
theorem weakResidual_eq_zero_of_isMFGSIRCPDESolution {T β μ ε γ δ : ℝ}
    {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m α v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hm : IsMFGSIRCPDESolution T β μ ε γ δ σ m₀ m α)
    (hα_bc : SatisfiesZeroBoundaryControl α T)
    (hv_bc : SatisfiesNeumannBC v T)
    (hm_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (m i)))
    (hα_reg : ∀ i : SIRCCompartment, ContDiff ℝ 1 (Function.uncurry (α i)))
    (hv_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (v i)))
    (i : SIRCCompartment) :
    weakResidual T β μ ε γ δ σ m₀ m α v i = 0 := by
  have hm_c1 : ContDiff ℝ 1 (Function.uncurry (m i)) := (hm_reg i).of_le one_le_two
  have hv_c1 : ContDiff ℝ 1 (Function.uncurry (v i)) := (hv_reg i).of_le one_le_two
  have hm_cont : Continuous (Function.uncurry (m i)) := (hm_reg i).continuous
  have hv_cont : Continuous (Function.uncurry (v i)) := (hv_reg i).continuous
  have hα_cont : Continuous (Function.uncurry (α i)) := (hα_reg i).continuous
  have hflux_c1 : ContDiff ℝ 1 (Function.uncurry fun t y ↦ m i t y * α i t y) :=
    hm_c1.mul (hα_reg i)
  have hc_mt : Continuous (Function.uncurry fun t x ↦ v i t x * deriv (fun s ↦ m i s x) t) :=
    hv_cont.mul (continuous_deriv_left_of_contDiff_one hm_c1)
  have hc_vt : Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ v i s x) t * m i t x) :=
    (continuous_deriv_left_of_contDiff_one hv_c1).mul hm_cont
  have hc_adv_m : Continuous
      (Function.uncurry fun t x ↦ v i t x * deriv (fun y ↦ m i t y * α i t y) x) :=
    hv_cont.mul (continuous_deriv_right_of_contDiff_one hflux_c1)
  have hc_adv_v : Continuous
      (Function.uncurry fun t x ↦ (α i t x * deriv (fun y ↦ v i t y) x) * m i t x) :=
    (hα_cont.mul (continuous_deriv_right_of_contDiff_one hv_c1)).mul hm_cont
  have hc_diff_m : Continuous
      (Function.uncurry fun t x ↦
        (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x * v i t x) :=
    (continuous_const.mul (continuous_deriv2_right_of_contDiff_two (hm_reg i))).mul hv_cont
  have hc_diff_v : Continuous
      (Function.uncurry fun t x ↦
        ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x) * m i t x) :=
    (continuous_const.mul (continuous_deriv2_right_of_contDiff_two (hv_reg i))).mul hm_cont
  have hc_react : Continuous
      (Function.uncurry fun t x ↦ (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x) :=
    (continuous_sircReaction_comp β μ ε γ δ (fun j ↦ (hm_reg j).continuous) i).neg.mul hv_cont
  have hibp_time :
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, v i t x * deriv (fun s ↦ m i s x) t) =
      (∫ x in (0 : ℝ)..1, (v i T x * m i T x - v i 0 x * m₀ i x)) -
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, deriv (fun s ↦ v i s x) t * m i t x := by
    rw [swap_intervalIntegral_of_continuous hc_mt 0 T 0 1]
    have hslice : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        (∫ t in (0 : ℝ)..T, v i t x * deriv (fun s ↦ m i s x) t) =
        (v i T x * m i T x - v i 0 x * m₀ i x) -
        ∫ t in (0 : ℝ)..T, deriv (fun s ↦ v i s x) t * m i t x := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hv_s : ContDiff ℝ 1 (fun s ↦ v i s x) := contDiff_slice_left hv_c1 x
      have hm_s : ContDiff ℝ 1 (fun s ↦ m i s x) := contDiff_slice_left hm_c1 x
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hasDerivAt_of_contDiff_one hv_s t)
        (fun t _ ↦ hasDerivAt_of_contDiff_one hm_s t)
        ((continuous_deriv_of_contDiff_one hv_s).intervalIntegrable 0 T)
        ((continuous_deriv_of_contDiff_one hm_s).intervalIntegrable 0 T),
        hm.2.1 i x hx]
    rw [intervalIntegral.integral_congr hslice]
    have hint_bnd : IntervalIntegrable
        (fun x ↦ v i T x * m i T x - v i 0 x * m₀ i x) MeasureTheory.volume 0 1 := by
      have hcongr_bnd : Set.EqOn (fun x ↦ v i T x * m i T x - v i 0 x * m i 0 x)
          (fun x ↦ v i T x * m i T x - v i 0 x * m₀ i x) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        have h0 := hm.2.1 i x hx
        simp only [h0]
      exact (((hv_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hm_cont.comp (continuous_const.prodMk continuous_id))).sub
        ((hv_cont.comp (continuous_const.prodMk continuous_id)).mul
          (hm_cont.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
        |>.congr (hcongr_bnd.mono Set.uIoc_subset_uIcc)
    have hint_int : IntervalIntegrable
        (fun x ↦ ∫ t in (0 : ℝ)..T, deriv (fun s ↦ v i s x) t * m i t x)
        MeasureTheory.volume 0 1 := by
      have hc_swap : Continuous
          (Function.uncurry fun x t ↦ deriv (fun s ↦ v i s x) t * m i t x) :=
        hc_vt.comp (continuous_snd.prodMk continuous_fst)
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hc_swap 0 T).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hint_bnd hint_int,
      ← swap_intervalIntegral_of_continuous hc_vt 0 T 0 1]
  have hibp_adv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (∫ x in (0 : ℝ)..1, v i t x * deriv (fun y ↦ m i t y * α i t y) x) =
      -∫ x in (0 : ℝ)..1, (α i t x * deriv (fun y ↦ v i t y) x) * m i t x := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hv_x : ContDiff ℝ 1 (fun y ↦ v i t y) := contDiff_slice_right hv_c1 t
    have hflux_x : ContDiff ℝ 1 (fun y ↦ m i t y * α i t y) :=
      (contDiff_slice_right hm_c1 t).mul (contDiff_slice_right (hα_reg i) t)
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hasDerivAt_of_contDiff_one hv_x x)
      (fun x _ ↦ hasDerivAt_of_contDiff_one hflux_x x)
      ((continuous_deriv_of_contDiff_one hv_x).intervalIntegrable 0 1)
      ((continuous_deriv_of_contDiff_one hflux_x).intervalIntegrable 0 1)]
    obtain ⟨hα0, hα1⟩ := hα_bc i t ht
    simp only [hα0, hα1, mul_zero, sub_self, zero_sub, neg_inj]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hibp_diff : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (∫ x in (0 : ℝ)..1, (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x * v i t x) =
      ∫ x in (0 : ℝ)..1, ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x) * m i t x := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hv_x : ContDiff ℝ 1 (fun y ↦ v i t y) := contDiff_slice_right hv_c1 t
    have hm_x : ContDiff ℝ 1 (fun y ↦ m i t y) := contDiff_slice_right hm_c1 t
    have hv_xx : ContDiff ℝ 1 (deriv (fun y ↦ v i t y)) :=
      (contDiff_deriv_right (n := 1) (hv_reg i) (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)
    have hm_xx : ContDiff ℝ 1 (deriv (fun y ↦ m i t y)) :=
      (contDiff_deriv_right (n := 1) (hm_reg i) (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)
    have step1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (fun x _ ↦ hasDerivAt_of_contDiff_one hv_x x)
      (fun x _ ↦ hasDerivAt_of_contDiff_one hm_xx x)
      ((continuous_deriv_of_contDiff_one hv_x).intervalIntegrable 0 1)
      ((continuous_deriv_of_contDiff_one hm_xx).intervalIntegrable 0 1)
    have step2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (fun x _ ↦ hasDerivAt_of_contDiff_one hv_xx x)
      (fun x _ ↦ hasDerivAt_of_contDiff_one hm_x x)
      ((continuous_deriv_of_contDiff_one hv_xx).intervalIntegrable 0 1)
      ((continuous_deriv_of_contDiff_one hm_x).intervalIntegrable 0 1)
    obtain ⟨hm0, hm1⟩ := hm.2.2 i t ht
    obtain ⟨hv0, hv1⟩ := hv_bc i t ht
    rw [hm0.deriv, hm1.deriv] at step1
    rw [hv0.deriv, hv1.deriv] at step2
    have hcore : (∫ x in (0 : ℝ)..1, v i t x * deriv (deriv (fun y ↦ m i t y)) x) =
        ∫ x in (0 : ℝ)..1, deriv (deriv (fun y ↦ v i t y)) x * m i t x := by
      linarith
    calc (∫ x in (0 : ℝ)..1, (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x * v i t x)
      _ = (σ i) ^ 2 / 2 * ∫ x in (0 : ℝ)..1, v i t x * deriv (deriv (fun y ↦ m i t y)) x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = (σ i) ^ 2 / 2 * ∫ x in (0 : ℝ)..1, deriv (deriv (fun y ↦ v i t y)) x * m i t x := by
        rw [hcore]
      _ = ∫ x in (0 : ℝ)..1, ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x) * m i t x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hpde_zero : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      mfgSIRCPDEResidual β μ ε γ δ σ m α i t x * v i t x) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hT] at ht
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp [hm.1 i t ht x hx]
  have h_outer : ∀ (G : ℝ → ℝ → ℝ), Continuous (Function.uncurry G) →
      IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..1, G t x) MeasureTheory.volume 0 T :=
    fun G hG ↦ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hG 0 1).intervalIntegrable 0 T
  have hpde_split : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      mfgSIRCPDEResidual β μ ε γ δ σ m α i t x * v i t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, v i t x * deriv (fun s ↦ m i s x) t) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        v i t x * deriv (fun y ↦ m i t y * α i t y) x) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x * v i t x) := by
    have h_in_eq : ∀ t x : ℝ,
        mfgSIRCPDEResidual β μ ε γ δ σ m α i t x * v i t x =
        ((v i t x * deriv (fun s ↦ m i s x) t +
            v i t x * deriv (fun y ↦ m i t y * α i t y) x) +
          (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x) -
          (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x * v i t x := by
      intro t x
      rw [mfgSIRCPDEResidual_def]
      ring
    simp_rw [h_in_eq]
    have h_slice_split : ∀ t : ℝ,
        (∫ x in (0 : ℝ)..1,
          (((v i t x * deriv (fun s ↦ m i s x) t +
              v i t x * deriv (fun y ↦ m i t y * α i t y) x) +
            (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x) -
            (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x * v i t x)) =
        (((∫ x in (0 : ℝ)..1, v i t x * deriv (fun s ↦ m i s x) t) +
          (∫ x in (0 : ℝ)..1, v i t x * deriv (fun y ↦ m i t y * α i t y) x)) +
          (∫ x in (0 : ℝ)..1, (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x)) -
          (∫ x in (0 : ℝ)..1,
            (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x * v i t x) := by
      intro t
      have h_slice_int : ∀ (G : ℝ → ℝ → ℝ), Continuous (Function.uncurry G) →
          IntervalIntegrable (G t) MeasureTheory.volume 0 1 := fun G hG ↦
        (hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
          continuous_id)).intervalIntegrable 0 1
      have hi1 := h_slice_int _ hc_mt
      have hi2 := h_slice_int _ hc_adv_m
      have hi3 := h_slice_int _ hc_react
      have hi4 := h_slice_int _ hc_diff_m
      rw [intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2]
    simp_rw [h_slice_split]
    have ho1 := h_outer _ hc_mt
    have ho2 := h_outer _ hc_adv_m
    have ho3 := h_outer _ hc_react
    have ho4 := h_outer _ hc_diff_m
    rw [intervalIntegral.integral_sub ((ho1.add ho2).add ho3) ho4,
      intervalIntegral.integral_add (ho1.add ho2) ho3,
      intervalIntegral.integral_add ho1 ho2]
  have hadv_int : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      v i t x * deriv (fun y ↦ m i t y * α i t y) x) =
      -∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (α i t x * deriv (fun y ↦ v i t y) x) * m i t x := by
    rw [intervalIntegral.integral_congr hibp_adv, intervalIntegral.integral_neg]
  have hdiff_int : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x * v i t x) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x) * m i t x :=
    intervalIntegral.integral_congr hibp_diff
  have hadj_combine :
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
          α i t x * deriv (fun y ↦ v i t y) x) * m i t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, deriv (fun s ↦ v i s x) t * m i t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x) * m i t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        (α i t x * deriv (fun y ↦ v i t y) x) * m i t x) := by
    have h_in_eq : ∀ t x : ℝ,
        (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
          α i t x * deriv (fun y ↦ v i t y) x) * m i t x =
        (deriv (fun s ↦ v i s x) t * m i t x +
          ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x) * m i t x) +
          (α i t x * deriv (fun y ↦ v i t y) x) * m i t x := fun _ _ ↦ by ring
    simp_rw [h_in_eq]
    have h_slice : ∀ t : ℝ,
        (∫ x in (0 : ℝ)..1,
          ((deriv (fun s ↦ v i s x) t * m i t x +
            ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x) * m i t x) +
            (α i t x * deriv (fun y ↦ v i t y) x) * m i t x)) =
        ((∫ x in (0 : ℝ)..1, deriv (fun s ↦ v i s x) t * m i t x) +
          (∫ x in (0 : ℝ)..1,
            ((σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x) * m i t x)) +
          (∫ x in (0 : ℝ)..1, (α i t x * deriv (fun y ↦ v i t y) x) * m i t x) := by
      intro t
      have h_slice_int : ∀ (G : ℝ → ℝ → ℝ), Continuous (Function.uncurry G) →
          IntervalIntegrable (G t) MeasureTheory.volume 0 1 := fun G hG ↦
        (hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
          continuous_id)).intervalIntegrable 0 1
      have hi1 := h_slice_int _ hc_vt
      have hi2 := h_slice_int _ hc_diff_v
      have hi3 := h_slice_int _ hc_adv_v
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    simp_rw [h_slice]
    have ho1 := h_outer _ hc_vt
    have ho2 := h_outer _ hc_diff_v
    have ho3 := h_outer _ hc_adv_v
    rw [intervalIntegral.integral_add (ho1.add ho2) ho3, intervalIntegral.integral_add ho1 ho2]
  rw [weakResidual_def, hadj_combine]
  linarith [hpde_zero, hpde_split, hibp_time, hadv_int, hdiff_int]

end Papers.arxiv_2112_12313
