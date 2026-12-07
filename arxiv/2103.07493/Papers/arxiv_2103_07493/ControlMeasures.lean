module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Papers.arxiv_2103_07493.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prokhorov
import Papers.arxiv_2103_07493.WellPosedness
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Continuous-Time Finite-State Mean Field Games: Control Measures and Flows

Control-measure representation of relaxed feedback strategies, bidirectional disintegration
equivalence, control-measure Kolmogorov flows and Bellman value trajectories, optimal control
graphs, and equivalence between relaxed mean field game solutions and fixed points of the
control-measure best-response correspondence.

## Main declarations

* `Papers.arxiv_2103_07493.controlMeasureSet`,
  `Papers.arxiv_2103_07493.isCompact_controlMeasureSet`,
  `Papers.arxiv_2103_07493.exists_subseq_tendsto_controlMeasureSet`: set of control measures on
  `Icc t₀ r × U`
  compatible with Lebesgue measure on `Icc t₀ r`, together with narrow compactness and metrizability
  of its subspace.
* `Papers.arxiv_2103_07493.IsRelaxedStrategyOn.controlMeasure`,
  `Papers.arxiv_2103_07493.disintegrateControlMeasure`,
  `Papers.arxiv_2103_07493.ae_eq_of_controlMeasure_eq`,
  `Papers.arxiv_2103_07493.exists_subseq_tendsto_of_isRelaxedStrategyOn`:
  bidirectional disintegration bridge between relaxed feedback strategies and control measures.
* `Papers.arxiv_2103_07493.MeanFieldGame.SolvesControlMeasureKolmogorovOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.controlMeasureFlow`,
  `Papers.arxiv_2103_07493.MeanFieldGame.controlMeasureFlowMap`,
  `Papers.arxiv_2103_07493.MeanFieldGame.controlMeasureValue`,
  `Papers.arxiv_2103_07493.MeanFieldGame.controlMeasureValueMap`,
  `Papers.arxiv_2103_07493.MeanFieldGame.hamiltonianArgmax`,
  `Papers.arxiv_2103_07493.MeanFieldGame.optimalControlGraph`,
  `Papers.arxiv_2103_07493.MeanFieldGame.controlMeasureBestResponse`: control-measure
  trajectories, optimal
  control graphs, and the best-response correspondence on control measures.
*
  `Papers.arxiv_2103_07493.
  MeanFieldGame.IsRegular.isMFGSolutionWith_disintegrateControlMeasure_iff`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolution_iff_exists_controlMeasure`:
  equivalence between
  relaxed MFG solutions and control-measure fixed points.

## Source correspondence

`averboukh_finite_mfg_b.tex`:
* `` and disintegration uniqueness (lines 465–475):
  `controlMeasureSet`, `IsRelaxedStrategyOn.controlMeasure`,
  `IsRelaxedStrategyOn.integral_controlMeasure_eq_intervalIntegral`, `disintegrateControlMeasure`,
  `controlMeasure_disintegrateControlMeasure`,
  `integral_eq_intervalIntegral_disintegrateControlMeasure`, `ae_eq_of_controlMeasure_eq`.
* ``, ``, `` (lines
  476–494): `MeanFieldGame.SolvesControlMeasureKolmogorovOn`,
  `MeanFieldGame.controlMeasureFlow`, `MeanFieldGame.controlMeasureValue`,
  `MeanFieldGame.hamiltonianArgmax`, `MeanFieldGame.optimalControlGraph`,
  `MeanFieldGame.controlMeasureBestResponse`.
* `` (lines 498–519):
  `MeanFieldGame.IsRegular.isMFGSolutionWith_disintegrateControlMeasure_iff`,
  `MeanFieldGame.IsRegular.isMFGSolution_iff_exists_controlMeasure`.

## Formalization Notes

* In `` (line 477), the left-hand side is printed with `\frac{d}{dt}`
  as `\frac{d}{dt} m_j(t) = m_{0, j} + \int_{[t_0, t] \times U} \dots` rather than the integral
  form `m_j(t) = m_{0, j} + \int_{[t_0, t] \times U} \dots`.
* In `` (line 509) and `` (line 512), the third
  argument of `H_i` is printed as `H_i(t, m[t, \hat{\alpha}], u)` rather than
  `H_i(t, m[t, \hat{\alpha}], \phi[t, \hat{\alpha}])`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Control measures and disintegration -/

section ControlMeasures

/-- Set `𝒰` of control measures on `Icc t₀ r × U`, i.e., finite measures whose first marginal on
`Icc t₀ r` equals the subspace pullback of Lebesgue measure. -/
def controlMeasureSet (t₀ r : ℝ) (U : Type*) [MeasurableSpace U] :
    Set (FiniteMeasure (Icc t₀ r × U)) :=
  {α : FiniteMeasure (Icc t₀ r × U) |
    (α : Measure (Icc t₀ r × U)).fst = Measure.comap Subtype.val volume}

/-- Definitional expansion of `controlMeasureSet`. -/
theorem controlMeasureSet_def (t₀ r : ℝ) (U : Type*) [MeasurableSpace U] :
    controlMeasureSet t₀ r U =
      {α : FiniteMeasure (Icc t₀ r × U) |
        (α : Measure (Icc t₀ r × U)).fst = Measure.comap Subtype.val volume} := rfl

@[simp, grind =]
theorem mem_controlMeasureSet_iff {t₀ r : ℝ} {U : Type*} [MeasurableSpace U]
    {α : FiniteMeasure (Icc t₀ r × U)} :
    α ∈ controlMeasureSet t₀ r U ↔
      (α : Measure (Icc t₀ r × U)).fst = Measure.comap Subtype.val volume := Iff.rfl

private lemma measurableEmbedding_subtype_Icc (t₀ r : ℝ) :
    MeasurableEmbedding (Subtype.val : Icc t₀ r → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private lemma map_subtype_comap_volume_Icc (t₀ r : ℝ) :
    Measure.map (Subtype.val : Icc t₀ r → ℝ) (Measure.comap Subtype.val volume) =
      (volume : Measure ℝ).restrict (Icc t₀ r) := by
  simpa only [Subtype.range_coe] using (measurableEmbedding_subtype_Icc t₀ r).map_comap volume

/-- Subspace Lebesgue measure `Measure.comap Subtype.val volume` on `Icc t₀ r` is finite. -/
local instance instIsFiniteMeasureComapVolumeIcc (t₀ r : ℝ) :
    IsFiniteMeasure (Measure.comap (Subtype.val : Icc t₀ r → ℝ) volume) := by
  refine ⟨?_⟩
  rw [(measurableEmbedding_subtype_Icc t₀ r).comap_apply, image_univ, Subtype.range_coe]
  exact measure_Icc_lt_top

private lemma integral_comap_volume_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t₀ r : ℝ) (g : ℝ → E) :
    ∫ x : Icc t₀ r, g x.1 ∂Measure.comap Subtype.val volume = ∫ t in Icc t₀ r, g t := by
  rw [← map_subtype_comap_volume_Icc t₀ r, (measurableEmbedding_subtype_Icc t₀ r).integral_map]

private lemma integral_comap_volume_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t₀ r : ℝ} (htr : t₀ ≤ r) (g : ℝ → E) :
    ∫ x : Icc t₀ r, g x.1 ∂Measure.comap Subtype.val volume = ∫ t in t₀..r, g t := by
  rw [integral_comap_volume_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le htr]

private lemma setIntegral_Iic_comap_volume_Icc_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ r t : ℝ} (ht : t ∈ Icc t₀ r) (g : ℝ → E) :
    ∫ x in {x : Icc t₀ r | x.1 ≤ t}, g x.1 ∂Measure.comap Subtype.val volume =
      ∫ τ in t₀..t, g τ := by
  have hs : MeasurableSet {x : Icc t₀ r | x.1 ≤ t} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hind : (fun x : Icc t₀ r ↦ ({x : Icc t₀ r | x.1 ≤ t}).indicator (fun y ↦ g y.1) x) =
      fun x : Icc t₀ r ↦ (Iic t).indicator g x.1 := by
    ext x
    by_cases hx : x.1 ≤ t <;> simp [hx]
  have hinter : Icc t₀ r ∩ Iic t = Icc t₀ t := by
    ext τ
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩
  rw [← integral_indicator hs, hind, integral_comap_volume_Icc,
    setIntegral_indicator measurableSet_Iic, hinter,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]

/-- Characterization of `controlMeasureSet` via measurable subsets `Γ ⊆ Icc t₀ r`:
`(α : Measure _) (Γ ×ˢ univ) = volume (Subtype.val '' Γ)`. -/
theorem mem_controlMeasureSet_iff_forall_measurableSet {t₀ r : ℝ} {U : Type*} [MeasurableSpace U]
    {α : FiniteMeasure (Icc t₀ r × U)} :
    α ∈ controlMeasureSet t₀ r U ↔
      ∀ Γ : Set (Icc t₀ r), MeasurableSet Γ →
        (α : Measure (Icc t₀ r × U)) (Γ ×ˢ Set.univ) = volume (Subtype.val '' Γ) := by
  rw [mem_controlMeasureSet_iff, Measure.ext_iff]
  refine forall_congr' fun Γ ↦ imp_congr_right fun hΓ ↦ ?_
  rw [Measure.fst_apply hΓ, (measurableEmbedding_subtype_Icc t₀ r).comap_apply,
    show Prod.fst ⁻¹' Γ = Γ ×ˢ (Set.univ : Set U) by ext; simp]

/-- Total `ℝ≥0∞` mass of any control measure in `controlMeasureSet t₀ r U`. -/
theorem measure_univ_of_mem_controlMeasureSet {t₀ r : ℝ} {U : Type*} [MeasurableSpace U]
    {α : FiniteMeasure (Icc t₀ r × U)} (hα : α ∈ controlMeasureSet t₀ r U) :
    (α : Measure (Icc t₀ r × U)) Set.univ = ENNReal.ofReal (r - t₀) := by
  have h := (mem_controlMeasureSet_iff_forall_measurableSet.mp hα) Set.univ MeasurableSet.univ
  simpa only [univ_prod_univ, image_univ, Subtype.range_coe, Real.volume_Icc] using h

/-- Total `ℝ≥0` mass of any control measure in `controlMeasureSet t₀ r U`. -/
theorem mass_of_mem_controlMeasureSet {t₀ r : ℝ} {U : Type*} [MeasurableSpace U]
    {α : FiniteMeasure (Icc t₀ r × U)} (hα : α ∈ controlMeasureSet t₀ r U) :
    α.mass = Real.toNNReal (r - t₀) := by
  rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, measure_univ_of_mem_controlMeasureSet hα,
    ENNReal.ofReal]

/-- Real total mass `(α.mass : ℝ) = r - t₀` for `α ∈ controlMeasureSet t₀ r U` when `t₀ ≤ r`. -/
theorem coe_mass_of_mem_controlMeasureSet {t₀ r : ℝ} {U : Type*} [MeasurableSpace U]
    (htr : t₀ ≤ r) {α : FiniteMeasure (Icc t₀ r × U)} (hα : α ∈ controlMeasureSet t₀ r U) :
    (α.mass : ℝ) = r - t₀ := by
  rw [mass_of_mem_controlMeasureSet hα, Real.coe_toNNReal (r - t₀) (sub_nonneg.mpr htr)]

/-- At a degenerate interval `[r, r]`, `controlMeasureSet r r U` reduces to `{0}`. -/
theorem controlMeasureSet_self (r : ℝ) (U : Type*) [MeasurableSpace U] :
    controlMeasureSet r r U = {0} := by
  ext α
  rw [mem_singleton_iff]
  refine ⟨fun hα ↦ ?_, ?_⟩
  · apply (FiniteMeasure.mass_zero_iff α).mp
    simpa using mass_of_mem_controlMeasureSet hα
  · rintro rfl
    rw [mem_controlMeasureSet_iff_forall_measurableSet]
    intro Γ _
    have hsub : Subtype.val '' Γ ⊆ ({r} : Set ℝ) := by
      rintro _ ⟨⟨t, ht₁, ht₂⟩, -, rfl⟩
      exact mem_singleton_iff.mpr (le_antisymm ht₂ ht₁)
    rw [FiniteMeasure.toMeasure_zero, FunLike.coe_zero, Pi.zero_apply]
    exact (measure_mono_null hsub Real.volume_singleton).symm

/-- `controlMeasureSet t₀ r U` is nonempty whenever `U` is nonempty. -/
theorem controlMeasureSet_nonempty (t₀ r : ℝ) (U : Type*) [MeasurableSpace U] [Nonempty U] :
    (controlMeasureSet t₀ r U).Nonempty := by
  let u₀ : U := Classical.arbitrary U
  let μLeb : Measure (Icc t₀ r) := Measure.comap Subtype.val volume
  let α₀ : FiniteMeasure (Icc t₀ r × U) := ⟨μLeb.prod (Measure.dirac u₀), inferInstance⟩
  exact ⟨α₀, Measure.fst_prod⟩

section TopologicalControlMeasures

variable {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- `controlMeasureSet t₀ r U` is closed in `FiniteMeasure (Icc t₀ r × U)`. -/
theorem isClosed_controlMeasureSet (t₀ r : ℝ) : IsClosed (controlMeasureSet t₀ r U) := by
  let μLeb : FiniteMeasure (Icc t₀ r) := ⟨Measure.comap Subtype.val volume, inferInstance⟩
  have heq : controlMeasureSet t₀ r U =
      (fun α : FiniteMeasure (Icc t₀ r × U) ↦ FiniteMeasure.map α Prod.fst) ⁻¹' {μLeb} := by
    ext α
    rw [mem_controlMeasureSet_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [heq]
  exact isClosed_singleton.preimage (FiniteMeasure.continuous_map continuous_fst)

/-- `controlMeasureSet t₀ r U` is compact in the topology of narrow convergence. -/
theorem isCompact_controlMeasureSet (t₀ r : ℝ) : IsCompact (controlMeasureSet t₀ r U) := by
  refine (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Icc t₀ r × U)
    (Real.toNNReal (r - t₀))).of_isClosed_subset (isClosed_controlMeasureSet t₀ r) ?_
  intro α hα
  exact (mass_of_mem_controlMeasureSet hα).le

/-- The subspace `↥(controlMeasureSet t₀ r U)` is metrizable under narrow convergence. -/
scoped instance instMetrizableSpaceControlMeasureSet (t₀ r : ℝ) :
    MetrizableSpace ↥(controlMeasureSet t₀ r U) := by
  rcases isEmpty_or_nonempty U with hU | hU
  · have hEmpty : IsEmpty (Icc t₀ r × U) := ⟨fun p ↦ IsEmpty.false p.2⟩
    have : Subsingleton ↥(controlMeasureSet t₀ r U) := ⟨fun α β ↦ by
      apply Subtype.ext; apply FiniteMeasure.toMeasure_injective
      rw [Measure.eq_zero_of_isEmpty (α.1 : Measure (Icc t₀ r × U)),
        Measure.eq_zero_of_isEmpty (β.1 : Measure (Icc t₀ r × U))]⟩
    infer_instance
  · rcases le_or_gt r t₀ with hrt | htr
    · have : Subsingleton ↥(controlMeasureSet t₀ r U) := ⟨fun α β ↦ by
        apply Subtype.ext
        have h0 : Real.toNNReal (r - t₀) = 0 := Real.toNNReal_of_nonpos (sub_nonpos.mpr hrt)
        have hα0 : α.1 = 0 := (FiniteMeasure.mass_zero_iff α.1).mp
          ((mass_of_mem_controlMeasureSet α.2).trans h0)
        have hβ0 : β.1 = 0 := (FiniteMeasure.mass_zero_iff β.1).mp
          ((mass_of_mem_controlMeasureSet β.2).trans h0)
        exact hα0.trans hβ0.symm⟩
      infer_instance
    · have : Nonempty (Icc t₀ r × U) := ⟨(⟨t₀, le_rfl, htr.le⟩, Classical.arbitrary U)⟩
      let c : ℝ≥0 := Real.toNNReal (r - t₀)
      have hc : c ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr htr)).ne'
      have hne : ∀ α : ↥(controlMeasureSet t₀ r U), α.1 ≠ 0 := fun α ↦
        (FiniteMeasure.mass_ne_zero_iff α.1).mp ((mass_of_mem_controlMeasureSet α.2).trans_ne hc)
      let f : ↥(controlMeasureSet t₀ r U) → ProbabilityMeasure (Icc t₀ r × U) :=
        fun α ↦ α.1.normalize
      have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun α ↦
        FiniteMeasure.tendsto_normalize_of_tendsto continuous_subtype_val.continuousAt (hne α)
      let g : ProbabilityMeasure (Icc t₀ r × U) → FiniteMeasure (Icc t₀ r × U) :=
        fun μ ↦ c • μ.toFiniteMeasure
      have hg_cont : Continuous g := ProbabilityMeasure.toFiniteMeasure_continuous.const_smul c
      have hgf : g ∘ f = Subtype.val := by
        ext α : 1
        dsimp only [Function.comp_apply, g, f]
        rw [show c = α.1.mass from (mass_of_mem_controlMeasureSet α.2).symm,
          ← α.1.self_eq_mass_smul_normalize]
      have hf_emb : Topology.IsEmbedding f :=
        Topology.IsEmbedding.of_comp hf_cont hg_cont (hgf.symm ▸ Topology.IsEmbedding.subtypeVal)
      exact hf_emb.metrizableSpace

/-- Compactness of `d`-tuples of control measures in `Fin d → FiniteMeasure (Icc t₀ r × U)`. -/
theorem isCompact_pi_controlMeasureSet (d : ℕ) (t₀ r : ℝ) :
    IsCompact {α : Fin d → FiniteMeasure (Icc t₀ r × U) | ∀ i, α i ∈ controlMeasureSet t₀ r U} := by
  have heq : {α : Fin d → FiniteMeasure (Icc t₀ r × U) | ∀ i, α i ∈ controlMeasureSet t₀ r U} =
      Set.pi Set.univ fun _ : Fin d ↦ controlMeasureSet t₀ r U := by ext α; simp
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_controlMeasureSet t₀ r

/-- Closedness of `d`-tuples of control measures in `Fin d → FiniteMeasure (Icc t₀ r × U)`. -/
theorem isClosed_pi_controlMeasureSet (d : ℕ) (t₀ r : ℝ) :
    IsClosed {α : Fin d → FiniteMeasure (Icc t₀ r × U) | ∀ i, α i ∈ controlMeasureSet t₀ r U} :=
  (isCompact_pi_controlMeasureSet d t₀ r).isClosed

/-- Metrizability of the subspace of `d`-tuples of control measures. -/
scoped instance instMetrizableSpacePiControlMeasureSet (d : ℕ) (t₀ r : ℝ) :
    MetrizableSpace
      ↥{α : Fin d → FiniteMeasure (Icc t₀ r × U) | ∀ i, α i ∈ controlMeasureSet t₀ r U} := by
  let f : ↥{α : Fin d → FiniteMeasure (Icc t₀ r × U) | ∀ i, α i ∈ controlMeasureSet t₀ r U} →
      (Fin d → ↥(controlMeasureSet t₀ r U)) := fun α i ↦ ⟨α.1 i, α.2 i⟩
  have hf_cont : Continuous f :=
    continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  let g : (Fin d → ↥(controlMeasureSet t₀ r U)) → (Fin d → FiniteMeasure (Icc t₀ r × U)) :=
    fun β i ↦ (β i).1
  have hg_cont : Continuous g :=
    continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  have hf_emb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp hf_cont hg_cont Topology.IsEmbedding.subtypeVal
  exact hf_emb.metrizableSpace

/-- Sequential compactness of `d`-tuples of control measures on `Icc t₀ r × U`. -/
theorem exists_subseq_tendsto_controlMeasureSet {d : ℕ} {t₀ r : ℝ}
    {αseq : ℕ → Fin d → FiniteMeasure (Icc t₀ r × U)}
    (hα : ∀ n i, αseq n i ∈ controlMeasureSet t₀ r U) :
    ∃ (α : Fin d → FiniteMeasure (Icc t₀ r × U)) (φ : ℕ → ℕ),
      (∀ i, α i ∈ controlMeasureSet t₀ r U) ∧ StrictMono φ ∧
        Tendsto (αseq ∘ φ) atTop (𝓝 α) := by
  let S := {α : Fin d → FiniteMeasure (Icc t₀ r × U) | ∀ i, α i ∈ controlMeasureSet t₀ r U}
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_pi_controlMeasureSet d t₀ r)
  let sseq : ℕ → S := fun n ↦ ⟨αseq n, hα n⟩
  obtain ⟨sStar, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.isSeqCompact fun n ↦ mem_univ (sseq n)
  exact ⟨sStar.1, φ, sStar.2, hφ_mono, continuous_subtype_val.continuousAt.tendsto.comp hφ_lim⟩

/-! #### Bidirectional disintegration bridge -/

/-- Markov kernel on `Icc t₀ r` with values in `U` associated with state `i` of a relaxed feedback
strategy `ν`. -/
def IsRelaxedStrategyOn.controlKernel {d : ℕ} {t₀ r : ℝ}
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d) :
    Kernel (Icc t₀ r) U where
  toFun x := (ν x.1 i : Measure U)
  measurable' := measurable_subtype_coe.comp (isRelaxedStrategyOn_iff_measurable.mp hν i)

/-- Definitional expansion of `IsRelaxedStrategyOn.controlKernel`. -/
theorem IsRelaxedStrategyOn.controlKernel_def {d : ℕ} {t₀ r : ℝ}
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d) :
    (hν.controlKernel i : Icc t₀ r → Measure U) = fun x ↦ (ν x.1 i : Measure U) := rfl

@[simp, grind =]
theorem IsRelaxedStrategyOn.controlKernel_apply {d : ℕ} {t₀ r : ℝ}
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d)
    (x : Icc t₀ r) :
    hν.controlKernel i x = (ν x.1 i : Measure U) := rfl

instance IsRelaxedStrategyOn.instIsMarkovKernelControlKernel {d : ℕ} {t₀ r : ℝ}
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d) :
    IsMarkovKernel (hν.controlKernel i) :=
  ⟨fun x ↦ (ν x.1 i).prop⟩

/-- Control measure tuple `α = (α_i)_{i : Fin d}` on `Icc t₀ r × U` induced by a relaxed feedback
strategy `ν` on `[t₀, r]` via composition-product with Lebesgue measure. -/
def IsRelaxedStrategyOn.controlMeasure {d : ℕ} {t₀ r : ℝ}
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d) :
    FiniteMeasure (Icc t₀ r × U) :=
  ⟨(Measure.comap Subtype.val volume) ⊗ₘ (hν.controlKernel i), inferInstance⟩

/-- Underlying measure of `IsRelaxedStrategyOn.controlMeasure`. -/
theorem IsRelaxedStrategyOn.toMeasure_controlMeasure {d : ℕ} {t₀ r : ℝ}
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d) :
    (hν.controlMeasure i : Measure (Icc t₀ r × U)) =
      (Measure.comap Subtype.val volume) ⊗ₘ (hν.controlKernel i) := rfl

/-- Every coordinate of `hν.controlMeasure` belongs to `controlMeasureSet t₀ r U`. -/
theorem IsRelaxedStrategyOn.controlMeasure_mem {d : ℕ} {t₀ r : ℝ}
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d) :
    hν.controlMeasure i ∈ controlMeasureSet t₀ r U := by
  rw [mem_controlMeasureSet_iff, hν.toMeasure_controlMeasure, Measure.fst_compProd]

/-- Integration against `hν.controlMeasure i` equals iterated integration over `Icc t₀ r` and `U`.
-/
theorem IsRelaxedStrategyOn.integral_controlMeasure {d : ℕ} {t₀ r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d)
    {f : Icc t₀ r × U → E} (hf : Integrable f (hν.controlMeasure i : Measure (Icc t₀ r × U))) :
    ∫ p, f p ∂(hν.controlMeasure i : Measure (Icc t₀ r × U)) =
      ∫ x : Icc t₀ r, ∫ u, f (x, u) ∂(ν x.1 i : Measure U) ∂Measure.comap Subtype.val volume := by
  rw [hν.toMeasure_controlMeasure] at hf ⊢
  simpa only [IsRelaxedStrategyOn.controlKernel_apply] using Measure.integral_compProd hf

/-- When `t₀ ≤ r`, integrating `p ↦ g p.1.1 p.2` against `hν.controlMeasure i` equals the interval
integral `∫ t in t₀..r, ∫ u, g t u ∂(ν t i)`. -/
theorem IsRelaxedStrategyOn.integral_controlMeasure_eq_intervalIntegral {d : ℕ} {t₀ r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (htr : t₀ ≤ r)
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d)
    {g : ℝ → U → E}
    (hg : Integrable (fun p : Icc t₀ r × U ↦ g p.1.1 p.2)
      (hν.controlMeasure i : Measure (Icc t₀ r × U))) :
    ∫ p, g p.1.1 p.2 ∂(hν.controlMeasure i : Measure (Icc t₀ r × U)) =
      ∫ t in t₀..r, ∫ u, g t u ∂(ν t i : Measure U) := by
  rw [hν.integral_controlMeasure i hg,
    integral_comap_volume_Icc_eq_intervalIntegral htr (fun t ↦ ∫ u, g t u ∂(ν t i : Measure U))]

/-- Integrating `p ↦ g p.1.1 p.2` over `{p : Icc t₀ r × U | p.1.1 ≤ t}` (`t ∈ Icc t₀ r`) against
`hν.controlMeasure i` equals `∫ τ in t₀..t, ∫ u, g τ u ∂(ν τ i)`. -/
theorem IsRelaxedStrategyOn.setIntegral_Iic_controlMeasure_eq_intervalIntegral {d : ℕ}
    {t₀ r t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ht : t ∈ Icc t₀ r)
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ r ν) (i : Fin d)
    {g : ℝ → U → E}
    (hg : Integrable (fun p : Icc t₀ r × U ↦ g p.1.1 p.2)
      (hν.controlMeasure i : Measure (Icc t₀ r × U))) :
    ∫ p in {p : Icc t₀ r × U | p.1.1 ≤ t}, g p.1.1 p.2
        ∂(hν.controlMeasure i : Measure (Icc t₀ r × U)) =
      ∫ τ in t₀..t, ∫ u, g τ u ∂(ν τ i : Measure U) := by
  have hs : MeasurableSet {x : Icc t₀ r | x.1 ≤ t} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hset : {p : Icc t₀ r × U | p.1.1 ≤ t} = {x : Icc t₀ r | x.1 ≤ t} ×ˢ (Set.univ : Set U) := by
    ext p; simp
  rw [hset, hν.toMeasure_controlMeasure]
  rw [hν.toMeasure_controlMeasure] at hg
  have hcomp := Measure.setIntegral_compProd hs MeasurableSet.univ hg.integrableOn
  simp only [Measure.restrict_univ, IsRelaxedStrategyOn.controlKernel_apply] at hcomp
  rw [hcomp, setIntegral_Iic_comap_volume_Icc_eq_intervalIntegral ht
    (fun τ ↦ ∫ u, g τ u ∂(ν τ i : Measure U))]

/-- Relaxed feedback strategy obtained by disintegrating each coordinate `α i` of a control-measure
tuple `α : Fin d → FiniteMeasure (Icc t₀ r × U)` with respect to its first marginal on `Icc t₀ r`.
-/
def disintegrateControlMeasure [Nonempty U] {d : ℕ} {t₀ r : ℝ}
    (α : Fin d → FiniteMeasure (Icc t₀ r × U)) (t : ℝ) (i : Fin d) : ProbabilityMeasure U :=
  if ht : t ∈ Icc t₀ r then
    ⟨(α i : Measure (Icc t₀ r × U)).condKernel ⟨t, ht⟩, inferInstance⟩
  else
    MeasureTheory.diracProba (Classical.arbitrary U)

/-- Definitional expansion of `disintegrateControlMeasure`. -/
theorem disintegrateControlMeasure_def [Nonempty U] {d : ℕ} {t₀ r : ℝ}
    (α : Fin d → FiniteMeasure (Icc t₀ r × U)) (t : ℝ) (i : Fin d) :
    disintegrateControlMeasure α t i =
      if ht : t ∈ Icc t₀ r then
        ⟨(α i : Measure (Icc t₀ r × U)).condKernel ⟨t, ht⟩, inferInstance⟩
      else
        MeasureTheory.diracProba (Classical.arbitrary U) := rfl

@[simp, grind =]
theorem toMeasure_disintegrateControlMeasure_of_mem [Nonempty U] {d : ℕ} {t₀ r t : ℝ}
    (α : Fin d → FiniteMeasure (Icc t₀ r × U)) (ht : t ∈ Icc t₀ r) (i : Fin d) :
    (disintegrateControlMeasure α t i : Measure U) =
      (α i : Measure (Icc t₀ r × U)).condKernel ⟨t, ht⟩ := by
  simp [disintegrateControlMeasure, ht]

/-- `disintegrateControlMeasure α` is a relaxed feedback strategy on `[t₀, r]`. -/
theorem isRelaxedStrategyOn_disintegrateControlMeasure [Nonempty U] {d : ℕ} {t₀ r : ℝ}
    (α : Fin d → FiniteMeasure (Icc t₀ r × U)) :
    IsRelaxedStrategyOn t₀ r (disintegrateControlMeasure α) := by
  rw [isRelaxedStrategyOn_iff_measurable]
  intro i
  have heq : (fun x : Icc t₀ r ↦ disintegrateControlMeasure α x.1 i) =
      fun x : Icc t₀ r ↦ ⟨(α i : Measure (Icc t₀ r × U)).condKernel x, inferInstance⟩ := by
    ext x : 1
    exact dite_eq_left x.2
  rw [heq]
  exact ((α i : Measure (Icc t₀ r × U)).condKernel.measurable).subtype_mk

/-- Reconstructing the control measure from `disintegrateControlMeasure α` recovers `α` whenever
every `α i` lies in `controlMeasureSet t₀ r U`. -/
@[simp]
theorem controlMeasure_disintegrateControlMeasure [Nonempty U] {d : ℕ} {t₀ r : ℝ}
    {α : Fin d → FiniteMeasure (Icc t₀ r × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ r U) (i : Fin d) :
    (isRelaxedStrategyOn_disintegrateControlMeasure α).controlMeasure i = α i := by
  apply FiniteMeasure.toMeasure_injective
  rw [(isRelaxedStrategyOn_disintegrateControlMeasure α).toMeasure_controlMeasure,
    ← mem_controlMeasureSet_iff.mp (hα i)]
  have hker : (isRelaxedStrategyOn_disintegrateControlMeasure α).controlKernel i =
      (α i : Measure (Icc t₀ r × U)).condKernel := by
    ext x s hs
    simp [IsRelaxedStrategyOn.controlKernel_apply, x.2]
  rw [hker]
  exact (α i : Measure (Icc t₀ r × U)).disintegrate _

/-- Interval-integral disintegration identity for any `α i ∈ controlMeasureSet t₀ r U` (`t₀ ≤ r`).
-/
theorem integral_eq_intervalIntegral_disintegrateControlMeasure [Nonempty U] {d : ℕ} {t₀ r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (htr : t₀ ≤ r)
    {α : Fin d → FiniteMeasure (Icc t₀ r × U)} (hα : ∀ k, α k ∈ controlMeasureSet t₀ r U)
    (i : Fin d) {g : ℝ → U → E}
    (hg : Integrable (fun p : Icc t₀ r × U ↦ g p.1.1 p.2) (α i : Measure (Icc t₀ r × U))) :
    ∫ p, g p.1.1 p.2 ∂(α i : Measure (Icc t₀ r × U)) =
      ∫ t in t₀..r, ∫ u, g t u ∂(disintegrateControlMeasure α t i : Measure U) := by
  have heq := controlMeasure_disintegrateControlMeasure hα i
  rw [← heq] at hg ⊢
  exact (isRelaxedStrategyOn_disintegrateControlMeasure α
    |>.integral_controlMeasure_eq_intervalIntegral htr i hg)

/-- Sub-interval disintegration identity over `{p : Icc t₀ r × U | p.1.1 ≤ t}` (`t ∈ Icc t₀ r`). -/
theorem setIntegral_Iic_eq_intervalIntegral_disintegrateControlMeasure [Nonempty U] {d : ℕ}
    {t₀ r t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ht : t ∈ Icc t₀ r)
    {α : Fin d → FiniteMeasure (Icc t₀ r × U)} (hα : ∀ k, α k ∈ controlMeasureSet t₀ r U)
    (i : Fin d) {g : ℝ → U → E}
    (hg : Integrable (fun p : Icc t₀ r × U ↦ g p.1.1 p.2) (α i : Measure (Icc t₀ r × U))) :
    ∫ p in {p : Icc t₀ r × U | p.1.1 ≤ t}, g p.1.1 p.2 ∂(α i : Measure (Icc t₀ r × U)) =
      ∫ τ in t₀..t, ∫ u, g τ u ∂(disintegrateControlMeasure α τ i : Measure U) := by
  have heq := controlMeasure_disintegrateControlMeasure hα i
  rw [← heq] at hg ⊢
  exact (isRelaxedStrategyOn_disintegrateControlMeasure α
    |>.setIntegral_Iic_controlMeasure_eq_intervalIntegral ht i hg)

/-- Almost-everywhere uniqueness of disintegration: two relaxed strategies on `[t₀, r]` inducing
the same control measures agree almost everywhere on `Icc t₀ r`. -/
theorem ae_eq_of_controlMeasure_eq [Nonempty U] {d : ℕ} {t₀ r : ℝ}
    {ν₁ ν₂ : ℝ → Fin d → ProbabilityMeasure U}
    (hν₁ : IsRelaxedStrategyOn t₀ r ν₁) (hν₂ : IsRelaxedStrategyOn t₀ r ν₂)
    (heq : hν₁.controlMeasure = hν₂.controlMeasure) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ r), ν₁ t = ν₂ t := by
  have : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  rw [eventually_congr (Filter.Eventually.of_forall fun t ↦ funext_iff (f := ν₁ t) (g := ν₂ t)),
    ae_all_iff]
  intro i
  let μLeb : Measure (Icc t₀ r) := Measure.comap Subtype.val volume
  have h1 := ProbabilityTheory.condKernel_compProd μLeb (hν₁.controlKernel i)
  have hcm : (μLeb ⊗ₘ hν₁.controlKernel i) = (μLeb ⊗ₘ hν₂.controlKernel i) :=
    congrArg FiniteMeasure.toMeasure (congrFun heq i)
  have h2' := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (ρ := μLeb ⊗ₘ hν₁.controlKernel i) (hν₂.controlKernel i)
    (by rw [Measure.fst_compProd]; exact hcm)
  rw [Measure.fst_compProd] at h2'
  have hae_sub : ∀ᵐ x : Icc t₀ r ∂μLeb, ν₁ x.1 i = ν₂ x.1 i := by
    filter_upwards [h1, h2'] with x hx1 hx2
    exact ProbabilityMeasure.toMeasure_injective (hx1.symm.trans hx2.symm)
  have hmeas_eq : MeasurableSet {x : Icc t₀ r | ν₁ x.1 i = ν₂ x.1 i} :=
    measurableSet_eq_fun (isRelaxedStrategyOn_iff_measurable.mp hν₁ i)
      (isRelaxedStrategyOn_iff_measurable.mp hν₂ i)
  have hnull : μLeb {x : Icc t₀ r | ν₁ x.1 i ≠ ν₂ x.1 i} = 0 := hae_sub
  rw [ae_iff, ← map_subtype_comap_volume_Icc t₀ r]
  have hm_compl : MeasurableSet {x : Icc t₀ r | ν₁ x.1 i ≠ ν₂ x.1 i} := hmeas_eq.compl
  let bad : Set ℝ := Subtype.val '' {x : Icc t₀ r | ν₁ x.1 i ≠ ν₂ x.1 i}
  have hbad_meas : MeasurableSet bad :=
    (measurableEmbedding_subtype_Icc t₀ r).measurableSet_image.mpr hm_compl
  have hbad_zero : Measure.map (Subtype.val : Icc t₀ r → ℝ) μLeb bad = 0 := by
    rw [Measure.map_apply measurable_subtype_coe hbad_meas,
      preimage_image_eq _ Subtype.val_injective]
    exact hnull
  have hsub_bad : {t : ℝ | ν₁ t i ≠ ν₂ t i} ⊆ bad ∪ (Icc t₀ r)ᶜ := by
    intro t ht
    by_cases htI : t ∈ Icc t₀ r
    · exact Or.inl ⟨⟨t, htI⟩, ht, rfl⟩
    · exact Or.inr htI
  have hcompl_zero : Measure.map (Subtype.val : Icc t₀ r → ℝ) μLeb (Icc t₀ r)ᶜ = 0 := by
    rw [map_subtype_comap_volume_Icc, Measure.restrict_apply measurableSet_Icc.compl,
      compl_inter_self, measure_empty]
  exact measure_mono_null hsub_bad (measure_union_null hbad_zero hcompl_zero)

/-- Sequential compactness of relaxed feedback strategies via control measures and disintegration:
every sequence of relaxed strategies on `[t₀, r]` has a subsequence whose induced control measures
converge narrowly to a limit tuple `α` disintegrated by `disintegrateControlMeasure α`. -/
theorem exists_subseq_tendsto_of_isRelaxedStrategyOn {d : ℕ} {t₀ r : ℝ}
    {νseq : ℕ → ℝ → Fin d → ProbabilityMeasure U}
    (hν : ∀ n, IsRelaxedStrategyOn t₀ r (νseq n)) :
    ∃ (α : Fin d → FiniteMeasure (Icc t₀ r × U)) (φ : ℕ → ℕ),
      (∀ i, α i ∈ controlMeasureSet t₀ r U) ∧ StrictMono φ ∧
        Tendsto (fun k ↦ (hν (φ k)).controlMeasure) atTop (𝓝 α) :=
  exists_subseq_tendsto_controlMeasureSet fun n i ↦ (hν n).controlMeasure_mem i

end TopologicalControlMeasures

end ControlMeasures

/-! ### 2. Control-measure Kolmogorov flows, Bellman values, and optimal control graphs -/

section TrajectoriesAndEquivalence

variable {d : ℕ} {U : Type*}

private lemma neZero_of_mem_probSimplex {m₀ : EuclideanSpace ℝ (Fin d)}
    (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩
  subst hd
  have hsum := (Convex.mem_probSimplex_iff.mp hm₀).2
  simp at hsum

/-- Forward Kolmogorov integral equation on `[t₀, G.horizon]` driven directly by a tuple of control
measures `α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)`. -/
def MeanFieldGame.SolvesControlMeasureKolmogorovOn [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U))
    (m : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn m (Icc t₀ G.horizon) ∧
  (∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d)) ∧
  ∀ t ∈ Icc t₀ G.horizon, ∀ j : Fin d,
    m t j = m₀ j + ∑ i : Fin d,
      ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
        m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
        ∂(α i : Measure (Icc t₀ G.horizon × U))

/-- Definitional expansion of `MeanFieldGame.SolvesControlMeasureKolmogorovOn`. -/
theorem MeanFieldGame.solvesControlMeasureKolmogorovOn_def [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U))
    (m : ℝ → EuclideanSpace ℝ (Fin d)) :
    G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m =
      (ContinuousOn m (Icc t₀ G.horizon) ∧
      (∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d)) ∧
      ∀ t ∈ Icc t₀ G.horizon, ∀ j : Fin d,
        m t j = m₀ j + ∑ i : Fin d,
          ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
            m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
            ∂(α i : Measure (Icc t₀ G.horizon × U))) := rfl

@[simp, grind =]
theorem MeanFieldGame.solvesControlMeasureKolmogorovOn_iff [MeasurableSpace U]
    {G : MeanFieldGame d U} {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    {m : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m ↔
      ContinuousOn m (Icc t₀ G.horizon) ∧
      (∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d)) ∧
      ∀ t ∈ Icc t₀ G.horizon, ∀ j : Fin d,
        m t j = m₀ j + ∑ i : Fin d,
          ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
            m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
            ∂(α i : Measure (Icc t₀ G.horizon × U)) := Iff.rfl

/-- Canonical Kolmogorov trajectory `m[·, α]` associated with `(t₀, m₀, α)`, extended continuously
outside `[t₀, G.horizon]` by endpoint clamping when `t₀ ≤ G.horizon`. -/
def MeanFieldGame.controlMeasureFlow [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  by
    classical
    exact if h : ∃ m : ℝ → EuclideanSpace ℝ (Fin d),
        G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m then
      if ht : t₀ ≤ G.horizon then
        Set.IccExtend ht ((Icc t₀ G.horizon).domRestrict h.choose)
      else
        h.choose
    else
      fun _ ↦ m₀

/-- Continuity of `G.controlMeasureFlow t₀ m₀ α` on `Icc t₀ G.horizon`. -/
theorem MeanFieldGame.continuousOn_controlMeasureFlow [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :
    ContinuousOn (G.controlMeasureFlow t₀ m₀ α) (Icc t₀ G.horizon) := by
  classical
  by_cases h : ∃ m : ℝ → EuclideanSpace ℝ (Fin d), G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m
  · by_cases ht : t₀ ≤ G.horizon
    · refine h.choose_spec.1.congr fun t htI ↦ ?_
      rw [MeanFieldGame.controlMeasureFlow, dite_eq_left h, dite_eq_left ht,
        Set.IccExtend_of_mem ht _ htI]
      rfl
    · rw [MeanFieldGame.controlMeasureFlow, dite_eq_left h, dite_eq_right ht]
      exact h.choose_spec.1
  · rw [MeanFieldGame.controlMeasureFlow, dite_eq_right h]
    exact continuousOn_const

/-- Bundled continuous map `m[·, α] ∈ C(Icc t₀ G.horizon, ℝ^d)` associated with `(t₀, m₀, α)`. -/
def MeanFieldGame.controlMeasureFlowMap [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :
    C(Icc t₀ G.horizon, EuclideanSpace ℝ (Fin d)) :=
  ⟨(Icc t₀ G.horizon).domRestrict (G.controlMeasureFlow t₀ m₀ α),
    continuousOn_iff_continuous_domRestrict.mp (G.continuousOn_controlMeasureFlow t₀ m₀ α)⟩

/-- Definitional expansion of `MeanFieldGame.controlMeasureFlowMap`. -/
theorem MeanFieldGame.controlMeasureFlowMap_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :
    G.controlMeasureFlowMap t₀ m₀ α =
      ⟨(Icc t₀ G.horizon).domRestrict (G.controlMeasureFlow t₀ m₀ α),
        continuousOn_iff_continuous_domRestrict.mp (G.continuousOn_controlMeasureFlow t₀ m₀ α)⟩ :=
  rfl

@[simp, grind =]
theorem MeanFieldGame.controlMeasureFlowMap_apply [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) (t : Icc t₀ G.horizon) :
    G.controlMeasureFlowMap t₀ m₀ α t = G.controlMeasureFlow t₀ m₀ α t.1 := rfl

/-- Canonical Bellman value trajectory `φ[·, α]` associated with `(t₀, m₀, α)`, solving the
backward Bellman equation along `G.controlMeasureFlow t₀ m₀ α` with terminal condition
`G.terminalVec (m[T, α])`. -/
def MeanFieldGame.controlMeasureValue [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  by
    classical
    let m := G.controlMeasureFlow t₀ m₀ α
    exact if h : ∃ φ : ℝ → EuclideanSpace ℝ (Fin d),
        G.SolvesBellmanOn t₀ G.horizon m φ ∧ φ G.horizon = G.terminalVec (m G.horizon) then
      if ht : t₀ ≤ G.horizon then
        Set.IccExtend ht ((Icc t₀ G.horizon).domRestrict h.choose)
      else
        h.choose
    else
      fun _ ↦ G.terminalVec (m G.horizon)

/-- Continuity of `G.controlMeasureValue t₀ m₀ α` on `Icc t₀ G.horizon`. -/
theorem MeanFieldGame.continuousOn_controlMeasureValue [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :
    ContinuousOn (G.controlMeasureValue t₀ m₀ α) (Icc t₀ G.horizon) := by
  classical
  let m := G.controlMeasureFlow t₀ m₀ α
  by_cases h : ∃ φ : ℝ → EuclideanSpace ℝ (Fin d),
      G.SolvesBellmanOn t₀ G.horizon m φ ∧ φ G.horizon = G.terminalVec (m G.horizon)
  · by_cases ht : t₀ ≤ G.horizon
    · refine h.choose_spec.1.1.congr fun t htI ↦ ?_
      rw [MeanFieldGame.controlMeasureValue, dite_eq_left h, dite_eq_left ht,
        Set.IccExtend_of_mem ht _ htI]
      rfl
    · rw [MeanFieldGame.controlMeasureValue, dite_eq_left h, dite_eq_right ht]
      exact h.choose_spec.1.1
  · rw [MeanFieldGame.controlMeasureValue, dite_eq_right h]
    exact continuousOn_const

/-- Bundled continuous map `φ[·, α] ∈ C(Icc t₀ G.horizon, ℝ^d)` associated with `(t₀, m₀, α)`. -/
def MeanFieldGame.controlMeasureValueMap [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :
    C(Icc t₀ G.horizon, EuclideanSpace ℝ (Fin d)) :=
  ⟨(Icc t₀ G.horizon).domRestrict (G.controlMeasureValue t₀ m₀ α),
    continuousOn_iff_continuous_domRestrict.mp (G.continuousOn_controlMeasureValue t₀ m₀ α)⟩

/-- Definitional expansion of `MeanFieldGame.controlMeasureValueMap`. -/
theorem MeanFieldGame.controlMeasureValueMap_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :
    G.controlMeasureValueMap t₀ m₀ α =
      ⟨(Icc t₀ G.horizon).domRestrict (G.controlMeasureValue t₀ m₀ α),
        continuousOn_iff_continuous_domRestrict.mp (G.continuousOn_controlMeasureValue t₀ m₀ α)⟩ :=
  rfl

@[simp, grind =]
theorem MeanFieldGame.controlMeasureValueMap_apply [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) (t : Icc t₀ G.horizon) :
    G.controlMeasureValueMap t₀ m₀ α t = G.controlMeasureValue t₀ m₀ α t.1 := rfl

/-- Pointwise maximizing control set `Ξ_i(t, m, φ) ⊆ U` attaining `G.hamiltonianCoord t m φ i`. -/
def MeanFieldGame.hamiltonianArgmax (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : Set U :=
  {u : U | G.hamiltonianPre t m φ i u = G.hamiltonianCoord t m φ i}

/-- Definitional expansion of `MeanFieldGame.hamiltonianArgmax`. -/
theorem MeanFieldGame.hamiltonianArgmax_def (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    G.hamiltonianArgmax t m φ i =
      {u : U | G.hamiltonianPre t m φ i u = G.hamiltonianCoord t m φ i} := rfl

@[simp, grind =]
theorem MeanFieldGame.mem_hamiltonianArgmax_iff {G : MeanFieldGame d U} {t : ℝ}
    {m φ : EuclideanSpace ℝ (Fin d)} {i : Fin d} {u : U} :
    u ∈ G.hamiltonianArgmax t m φ i ↔ G.hamiltonianPre t m φ i u = G.hamiltonianCoord t m φ i :=
  Iff.rfl

/-- Graph `𝒦_i[α] ⊆ Icc t₀ G.horizon × U` of optimal controls for state `i` along the trajectory
pair `(m[·, α], φ[·, α])`. -/
def MeanFieldGame.optimalControlGraph [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) (i : Fin d) :
    Set (Icc t₀ G.horizon × U) :=
  {p | p.2 ∈ G.hamiltonianArgmax p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
    (G.controlMeasureValue t₀ m₀ α p.1.1) i}

/-- Definitional expansion of `MeanFieldGame.optimalControlGraph`. -/
theorem MeanFieldGame.optimalControlGraph_def [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) (i : Fin d) :
    G.optimalControlGraph t₀ m₀ α i =
      {p | p.2 ∈ G.hamiltonianArgmax p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
        (G.controlMeasureValue t₀ m₀ α p.1.1) i} := rfl

@[simp, grind =]
theorem MeanFieldGame.mem_optimalControlGraph_iff [MeasurableSpace U] {G : MeanFieldGame d U}
    {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)} {i : Fin d}
    {p : Icc t₀ G.horizon × U} :
    p ∈ G.optimalControlGraph t₀ m₀ α i ↔
      G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
        (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2 =
      G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
        (G.controlMeasureValue t₀ m₀ α p.1.1) i := Iff.rfl

/-- Control-measure best-response correspondence `Φ(α)` assigning to `α` the set of control-measure
tuples `β ∈ 𝒰^d` such that `supp(β_i) ⊆ 𝒦_i[α]` for every state `i : Fin d`. -/
def MeanFieldGame.controlMeasureBestResponse [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :
    Set (Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :=
  {β | (∀ i : Fin d, β i ∈ controlMeasureSet t₀ G.horizon U) ∧
    ∀ i : Fin d, (β i : Measure (Icc t₀ G.horizon × U)).support ⊆
      G.optimalControlGraph t₀ m₀ α i}

/-- Definitional expansion of `MeanFieldGame.controlMeasureBestResponse`. -/
theorem MeanFieldGame.controlMeasureBestResponse_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :
    G.controlMeasureBestResponse t₀ m₀ α =
      {β | (∀ i : Fin d, β i ∈ controlMeasureSet t₀ G.horizon U) ∧
        ∀ i : Fin d, (β i : Measure (Icc t₀ G.horizon × U)).support ⊆
          G.optimalControlGraph t₀ m₀ α i} := rfl

@[simp, grind =]
theorem MeanFieldGame.mem_controlMeasureBestResponse_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U} {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    {α β : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)} :
    β ∈ G.controlMeasureBestResponse t₀ m₀ α ↔
      (∀ i : Fin d, β i ∈ controlMeasureSet t₀ G.horizon U) ∧
        ∀ i : Fin d, (β i : Measure (Icc t₀ G.horizon × U)).support ⊆
          G.optimalControlGraph t₀ m₀ α i := Iff.rfl

section RegularTrajectories

variable [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

omit [CompactSpace U] [MeasurableSpace U] [BorelSpace U] in
/-- Continuity of `(t, u) ↦ m t i * G.rateMatrix t (m t) u i j` on `Icc t₀ G.horizon × U`. -/
theorem MeanFieldGame.IsRegular.continuous_kolmogorovIntegrand {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon) {m : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d)) (i j : Fin d) :
    Continuous (fun p : Icc t₀ G.horizon × U ↦
      m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j) := by
  have hm_sub : Continuous (fun p : Icc t₀ G.horizon × U ↦ m p.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hm_cont).comp continuous_fst
  have htriple : Continuous (fun p : Icc t₀ G.horizon × U ↦
      ((⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
        (⟨m p.1.1, hm_simp p.1.1 p.1.2⟩ : ↥(Convex.probSimplex (Fin d))), p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((hm_sub.subtype_mk _).prodMk continuous_snd)
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hm_sub)).mul
    ((hG.continuous_rateMatrix i j).comp htriple)

omit [CompactSpace U] [MeasurableSpace U] [BorelSpace U] in
/-- Joint continuity of `G.hamiltonianPre` in `(t, m, φ, u)` on `[0, T] × Σ^d × ℝ^d × U`. -/
theorem MeanFieldGame.IsRegular.continuous_hamiltonianPre_joint {G : MeanFieldGame d U}
    (hG : G.IsRegular) (i : Fin d) :
    Continuous (fun q : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × U ↦
      G.hamiltonianPre q.1.1 q.2.1.1 q.2.2.1 i q.2.2.2) := by
  have hrm : Continuous (fun q : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × U ↦ (q.1, q.2.1, q.2.2.2)) :=
    continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hφ : Continuous (fun q : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × U ↦ q.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have heq : (fun q : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × U ↦ G.hamiltonianPre q.1.1 q.2.1.1 q.2.2.1 i q.2.2.2) =
      fun q ↦ (∑ j : Fin d, G.rateMatrix q.1.1 q.2.1.1 q.2.2.2 i j * q.2.2.1 j) +
        G.runningPayoff q.1.1 i q.2.1.1 q.2.2.2 := by
    ext q
    exact G.hamiltonianPre_def q.1.1 q.2.1.1 q.2.2.1 i q.2.2.2
  rw [heq]
  exact (continuous_finsetSum _ fun j _ ↦ ((hG.continuous_rateMatrix i j).comp hrm).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hφ)).add
      ((hG.continuous_runningPayoff i).comp hrm)

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
/-- Initial condition `m t₀ = m₀` of any solution to `G.SolvesControlMeasureKolmogorovOn`. -/
theorem MeanFieldGame.SolvesControlMeasureKolmogorovOn.initial_eq {G : MeanFieldGame d U}
    {t₀ : ℝ} (ht₀ : t₀ ≤ G.horizon) {m₀ : EuclideanSpace ℝ (Fin d)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    {m : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m) :
    m t₀ = m₀ := by
  ext j
  have ht0_mem : t₀ ∈ Icc t₀ G.horizon := ⟨le_rfl, ht₀⟩
  rw [hm.2.2 t₀ ht0_mem j]
  suffices ∑ i : Fin d, ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t₀},
      m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
      ∂(α i : Measure (Icc t₀ G.horizon × U)) = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsub : {p : Icc t₀ G.horizon × U | p.1.1 ≤ t₀} =
      ({⟨t₀, ht0_mem⟩} : Set (Icc t₀ G.horizon)) ×ˢ (Set.univ : Set U) := by
    ext ⟨⟨τ, hτ1, hτ2⟩, u⟩
    simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
    exact ⟨fun h ↦ Subtype.ext (le_antisymm h hτ1), fun h ↦ (congrArg Subtype.val h).le⟩
  have hzero : (α i : Measure (Icc t₀ G.horizon × U))
      {p : Icc t₀ G.horizon × U | p.1.1 ≤ t₀} = 0 := by
    rw [hsub, (mem_controlMeasureSet_iff_forall_measurableSet.mp (hα i)) _
      (measurableSet_singleton _), image_singleton]
    exact Real.volume_singleton
  rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]

/-- Equivalence between `G.SolvesControlMeasureKolmogorovOn` for `hν.controlMeasure` and
`G.SolvesKolmogorovOn` with initial value `m t₀ = m₀`. -/
theorem MeanFieldGame.IsRegular.solvesControlMeasureKolmogorovOn_controlMeasure_iff
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsRelaxedStrategyOn t₀ G.horizon ν) {m : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.SolvesControlMeasureKolmogorovOn t₀ m₀ hν.controlMeasure m ↔
      G.SolvesKolmogorovOn t₀ G.horizon ν m ∧ m t₀ = m₀ := by
  have haux (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
      (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
      {t : ℝ} (ht : t ∈ Icc t₀ G.horizon) (j : Fin d) :
      (∑ i : Fin d, ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
          m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
          ∂(hν.controlMeasure i : Measure (Icc t₀ G.horizon × U))) =
        ∫ τ in t₀..t, ∑ i : Fin d, m τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j := by
    have hterm (i : Fin d) :
        ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
            m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
            ∂(hν.controlMeasure i : Measure (Icc t₀ G.horizon × U)) =
          ∫ τ in t₀..t, m τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j := by
      let g : ℝ → U → ℝ := fun τ u ↦ m τ i * G.rateMatrix τ (m τ) u i j
      have hcont := hG.continuous_kolmogorovIntegrand ht₀ hm_cont hm_simp i j
      have hint : Integrable (fun p : Icc t₀ G.horizon × U ↦ g p.1.1 p.2)
          (hν.controlMeasure i : Measure (Icc t₀ G.horizon × U)) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t}, g p.1.1 p.2
          ∂(hν.controlMeasure i : Measure (Icc t₀ G.horizon × U)) = _
      rw [hν.setIntegral_Iic_controlMeasure_eq_intervalIntegral ht i hint]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      change ∫ u, m τ i * G.rateMatrix τ (m τ) u i j ∂(ν τ i : Measure U) = _
      rw [integral_const_mul, G.relaxedRateMatrix_apply]
    have hii (i : Fin d) : IntervalIntegrable
        (fun τ ↦ m τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) volume t₀ t := by
      have hcont := hG.continuous_kolmogorovIntegrand ht₀ hm_cont hm_simp i j
      have hint : Integrable (fun p : Icc t₀ G.horizon × U ↦
          m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j)
          (hν.controlMeasure i : Measure (Icc t₀ G.horizon × U)) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hν.toMeasure_controlMeasure] at hint
      have : IsFiniteMeasure (Measure.comap (Subtype.val : Icc t₀ G.horizon → ℝ) volume) :=
        instIsFiniteMeasureComapVolumeIcc t₀ G.horizon
      have hint_cp := hint.integral_compProd
      have hint_real : IntegrableOn
          (fun τ ↦ m τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) (Icc t₀ G.horizon) := by
        rw [IntegrableOn, ← map_subtype_comap_volume_Icc t₀ G.horizon,
          (measurableEmbedding_subtype_Icc t₀ G.horizon).integrable_map_iff]
        refine hint_cp.congr (Eventually.of_forall fun x ↦ ?_)
        change ∫ y : U, m x.1 i * G.rateMatrix x.1 (m x.1) y i j ∂(ν x.1 i : Measure U) =
          m x.1 i * G.relaxedRateMatrix x.1 (m x.1) (ν x.1) i j
        rw [integral_const_mul, G.relaxedRateMatrix_apply]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint_real.mono_set (Icc_subset_Icc_right ht.2))
    simp_rw [hterm]
    exact (intervalIntegral.integral_finsetSum fun i _ ↦ hii i).symm
  constructor
  · intro hm
    have hm0 : m t₀ = m₀ := hm.initial_eq ht₀.2 hν.controlMeasure_mem
    refine ⟨⟨hm.1, hm.2.1, fun t ht j ↦ ?_⟩, hm0⟩
    rw [hm.2.2 t ht j, hm0, haux hm.1 hm.2.1 ht j]
  · rintro ⟨⟨hm_cont, hm_simp, hm_eq⟩, hm0⟩
    refine ⟨hm_cont, hm_simp, fun t ht j ↦ ?_⟩
    rw [hm_eq t ht j, hm0, ← haux hm_cont hm_simp ht j]

/-- Equivalence between `G.SolvesControlMeasureKolmogorovOn` for `α ∈ 𝒰^d` and
`G.SolvesKolmogorovOn` along `disintegrateControlMeasure α`. -/
theorem MeanFieldGame.IsRegular.solvesControlMeasureKolmogorovOn_iff [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m ↔
      G.SolvesKolmogorovOn t₀ G.horizon (disintegrateControlMeasure α) m ∧ m t₀ = m₀ := by
  have heq : α = (isRelaxedStrategyOn_disintegrateControlMeasure α).controlMeasure :=
    funext fun i ↦ (controlMeasure_disintegrateControlMeasure hα i).symm
  nth_rw 1 [heq]
  exact hG.solvesControlMeasureKolmogorovOn_controlMeasure_iff ht₀
    (isRelaxedStrategyOn_disintegrateControlMeasure α)

/-- Existence of a solution to `G.SolvesControlMeasureKolmogorovOn t₀ m₀ α`. -/
theorem MeanFieldGame.IsRegular.exists_solvesControlMeasureKolmogorovOn [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U) :
    ∃ m : ℝ → EuclideanSpace ℝ (Fin d), G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m := by
  have : NeZero d := neZero_of_mem_probSimplex hm₀
  obtain ⟨m, hm_sol, hm0⟩ := hG.exists_solvesKolmogorovOn ht₀.1 ht₀.2 le_rfl
    (isRelaxedStrategyOn_disintegrateControlMeasure α) hm₀
  exact ⟨m, (hG.solvesControlMeasureKolmogorovOn_iff ht₀ hα).mpr ⟨hm_sol, hm0⟩⟩

/-- Uniqueness on `Icc t₀ G.horizon` of solutions to `G.SolvesControlMeasureKolmogorovOn`. -/
theorem MeanFieldGame.IsRegular.solvesControlMeasureKolmogorovOn_eqOn [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    {m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h₁ : G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m₁)
    (h₂ : G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m₂) :
    EqOn m₁ m₂ (Icc t₀ G.horizon) := by
  have : NeZero d := neZero_of_mem_probSimplex hm₀
  obtain ⟨hk₁, hi₁⟩ := (hG.solvesControlMeasureKolmogorovOn_iff ht₀ hα).mp h₁
  obtain ⟨hk₂, hi₂⟩ := (hG.solvesControlMeasureKolmogorovOn_iff ht₀ hα).mp h₂
  exact hG.solvesKolmogorovOn_eqOn ht₀.1 ht₀.2 le_rfl
    (isRelaxedStrategyOn_disintegrateControlMeasure α) hk₁ hk₂ (hi₁.trans hi₂.symm)

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma solvesControlMeasureKolmogorovOn_congr {G : MeanFieldGame d U}
    {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    {m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm₁ : G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m₁)
    (heq : EqOn m₁ m₂ (Icc t₀ G.horizon)) :
    G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m₂ := by
  refine ⟨hm₁.1.congr heq.symm, fun t ht ↦ heq ht ▸ hm₁.2.1 t ht, fun t ht j ↦ ?_⟩
  rw [← heq ht, hm₁.2.2 t ht j]
  congr 1
  have hs : MeasurableSet {p : Icc t₀ G.horizon × U | p.1.1 ≤ t} := by
    have h1 : MeasurableSet {x : Icc t₀ G.horizon | x.1 ≤ t} :=
      (isClosed_le continuous_subtype_val continuous_const).measurableSet
    exact h1.preimage measurable_fst
  refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun hs fun p _ ↦ ?_
  simp only [heq p.1.2]

omit [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] in
private lemma solvesBellmanOn_congr {G : MeanFieldGame d U} {s r : ℝ} (hsr : s ≤ r)
    {m₁ m₂ φ₁ φ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ₁ : G.SolvesBellmanOn s r m₁ φ₁)
    (hm : EqOn m₁ m₂ (Icc s r)) (hφ : EqOn φ₁ φ₂ (Icc s r)) :
    G.SolvesBellmanOn s r m₂ φ₂ := by
  refine ⟨hφ₁.1.congr hφ.symm, fun t ht ↦ ?_⟩
  rw [← hφ ht, ← hφ ⟨hsr, le_rfl⟩, hφ₁.2 t ht]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτI : τ ∈ Icc s r := Icc_subset_Icc_left ht.1 (uIcc_of_le ht.2 ▸ hτ)
  rw [hm hτI, hφ hτI]

/-- `G.controlMeasureFlow t₀ m₀ α` solves `G.SolvesControlMeasureKolmogorovOn t₀ m₀ α`. -/
theorem MeanFieldGame.IsRegular.solvesControlMeasureKolmogorovOn_controlMeasureFlow [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U) :
    G.SolvesControlMeasureKolmogorovOn t₀ m₀ α (G.controlMeasureFlow t₀ m₀ α) := by
  have hex := hG.exists_solvesControlMeasureKolmogorovOn ht₀ hm₀ hα
  have heq : EqOn hex.choose (G.controlMeasureFlow t₀ m₀ α) (Icc t₀ G.horizon) := by
    intro t ht
    rw [MeanFieldGame.controlMeasureFlow, dite_eq_left hex, dite_eq_left ht₀.2,
      Set.IccExtend_of_mem ht₀.2 _ ht]
    rfl
  exact solvesControlMeasureKolmogorovOn_congr hex.choose_spec heq

/-- Initial value `G.controlMeasureFlow t₀ m₀ α t₀ = m₀`. -/
theorem MeanFieldGame.IsRegular.controlMeasureFlow_initial [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U) :
    G.controlMeasureFlow t₀ m₀ α t₀ = m₀ :=
  (hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα).initial_eq ht₀.2 hα

/-- Any solution `m` of `G.SolvesControlMeasureKolmogorovOn t₀ m₀ α` agrees on `[t₀, G.horizon]`
with `G.controlMeasureFlow t₀ m₀ α`. -/
theorem MeanFieldGame.IsRegular.eqOn_controlMeasureFlow [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    {m : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m) :
    EqOn m (G.controlMeasureFlow t₀ m₀ α) (Icc t₀ G.horizon) :=
  hG.solvesControlMeasureKolmogorovOn_eqOn ht₀ hm₀ hα hm
    (hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα)

/-- `G.controlMeasureValue t₀ m₀ α` solves `G.SolvesBellmanOn` along `G.controlMeasureFlow` with
terminal value `G.terminalVec (m[T, α])`. -/
theorem MeanFieldGame.IsRegular.solvesBellmanOn_controlMeasureValue [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U) :
    G.SolvesBellmanOn t₀ G.horizon (G.controlMeasureFlow t₀ m₀ α)
      (G.controlMeasureValue t₀ m₀ α) ∧
    G.controlMeasureValue t₀ m₀ α G.horizon =
      G.terminalVec (G.controlMeasureFlow t₀ m₀ α G.horizon) := by
  have hm := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα
  have hex : ∃ φ : ℝ → EuclideanSpace ℝ (Fin d),
      G.SolvesBellmanOn t₀ G.horizon (G.controlMeasureFlow t₀ m₀ α) φ ∧
        φ G.horizon = G.terminalVec (G.controlMeasureFlow t₀ m₀ α G.horizon) :=
    hG.exists_solvesBellmanOn ht₀.1 ht₀.2 le_rfl hm.1 hm.2.1 _
  have heq : EqOn hex.choose (G.controlMeasureValue t₀ m₀ α) (Icc t₀ G.horizon) := by
    intro t ht
    rw [MeanFieldGame.controlMeasureValue, dite_eq_left hex, dite_eq_left ht₀.2,
      Set.IccExtend_of_mem ht₀.2 _ ht]
    rfl
  exact ⟨solvesBellmanOn_congr ht₀.2 hex.choose_spec.1 (eqOn_refl _ _) heq,
    (heq ⟨ht₀.2, le_rfl⟩).symm.trans hex.choose_spec.2⟩

/-- Any Bellman solution `φ` along a flow `m` agreeing with `G.controlMeasureFlow t₀ m₀ α` on
`[t₀, G.horizon]` and satisfying `φ G.horizon = G.terminalVec (m G.horizon)` agrees on
`[t₀, G.horizon]` with `G.controlMeasureValue t₀ m₀ α`. -/
theorem MeanFieldGame.IsRegular.eqOn_controlMeasureValue [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_eq : EqOn m (G.controlMeasureFlow t₀ m₀ α) (Icc t₀ G.horizon))
    (hφ : G.SolvesBellmanOn t₀ G.horizon m φ)
    (hφT : φ G.horizon = G.terminalVec (m G.horizon)) :
    EqOn φ (G.controlMeasureValue t₀ m₀ α) (Icc t₀ G.horizon) := by
  have hm_flow := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα
  have hval := hG.solvesBellmanOn_controlMeasureValue ht₀ hm₀ hα
  have hφ_flow : G.SolvesBellmanOn t₀ G.horizon (G.controlMeasureFlow t₀ m₀ α) φ :=
    solvesBellmanOn_congr ht₀.2 hφ hm_eq (eqOn_refl _ _)
  have hterm : φ G.horizon = G.controlMeasureValue t₀ m₀ α G.horizon := by
    rw [hφT, hm_eq ⟨ht₀.2, le_rfl⟩, hval.2]
  exact hG.solvesBellmanOn_eqOn ht₀.1 ht₀.2 le_rfl hm_flow.1 hm_flow.2.1 hφ_flow hval.1 hterm

omit [MeasurableSpace U] [BorelSpace U] in
/-- Nonemptiness of the pointwise maximizing control set `G.hamiltonianArgmax t m φ i`. -/
theorem MeanFieldGame.IsRegular.hamiltonianArgmax_nonempty [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (G.hamiltonianArgmax t m φ i).Nonempty :=
  hG.exists_mem_argmax_hamiltonianCoord ht hm φ i

omit [MeasurableSpace U] [BorelSpace U] in
/-- Upper hemicontinuity of `t ↦ G.hamiltonianArgmax t (m t) (φ t) i` along continuous trajectories
`m, φ` on `[t₀, G.horizon]`. -/
theorem MeanFieldGame.IsRegular.upperHemicontinuousOn_hamiltonianArgmax
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    (hφ_cont : ContinuousOn φ (Icc t₀ G.horizon)) (i : Fin d) :
    UpperHemicontinuousOn (fun t ↦ G.hamiltonianArgmax t (m t) (φ t) i) (Icc t₀ G.horizon) := by
  refine upperHemicontinuousOn_of_isClosed_subspace_graph (L := Set.univ) isCompact_univ
    (fun _ _ ↦ subset_univ _) ?_
  have hm_sub : Continuous (fun p : Icc t₀ G.horizon × ↥(Set.univ : Set U) ↦ m p.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hm_cont).comp continuous_fst
  have hφ_sub : Continuous (fun p : Icc t₀ G.horizon × ↥(Set.univ : Set U) ↦ φ p.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hφ_cont).comp continuous_fst
  have hquad : Continuous (fun p : Icc t₀ G.horizon × ↥(Set.univ : Set U) ↦
      ((⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
        (⟨m p.1.1, hm_simp p.1.1 p.1.2⟩ : ↥(Convex.probSimplex (Fin d))),
        φ p.1.1, (p.2 : U))) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((hm_sub.subtype_mk _).prodMk (hφ_sub.prodMk (continuous_subtype_val.comp continuous_snd)))
  have htriple : Continuous (fun p : Icc t₀ G.horizon × ↥(Set.univ : Set U) ↦
      ((⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
        (⟨m p.1.1, hm_simp p.1.1 p.1.2⟩ : ↥(Convex.probSimplex (Fin d))),
        φ p.1.1)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((hm_sub.subtype_mk _).prodMk hφ_sub)
  exact isClosed_eq ((hG.continuous_hamiltonianPre_joint i).comp hquad)
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hG.continuous_hamiltonian).comp htriple)

/-- Continuity of the Hamiltonian optimality gap `H_i - h_i` on `Icc t₀ G.horizon × U` along
`(m[·, α], φ[·, α])`. -/
theorem MeanFieldGame.IsRegular.continuous_hamiltonianGap [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon) {m₀ : EuclideanSpace ℝ (Fin d)}
    (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ k, α k ∈ controlMeasureSet t₀ G.horizon U) (i : Fin d) :
    Continuous (fun p : Icc t₀ G.horizon × U ↦
      G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
        (G.controlMeasureValue t₀ m₀ α p.1.1) i -
      G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
        (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2) := by
  have hm := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα
  have hm_sub : Continuous (fun p : Icc t₀ G.horizon × U ↦ G.controlMeasureFlow t₀ m₀ α p.1.1) :=
    (G.controlMeasureFlowMap t₀ m₀ α).continuous.comp continuous_fst
  have hφ_sub : Continuous (fun p : Icc t₀ G.horizon × U ↦ G.controlMeasureValue t₀ m₀ α p.1.1) :=
    (G.controlMeasureValueMap t₀ m₀ α).continuous.comp continuous_fst
  have htriple : Continuous (fun p : Icc t₀ G.horizon × U ↦
      ((⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
        (⟨G.controlMeasureFlow t₀ m₀ α p.1.1, hm.2.1 p.1.1 p.1.2⟩ :
          ↥(Convex.probSimplex (Fin d))),
        G.controlMeasureValue t₀ m₀ α p.1.1)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((hm_sub.subtype_mk _).prodMk hφ_sub)
  have hquad : Continuous (fun p : Icc t₀ G.horizon × U ↦
      ((⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
        (⟨G.controlMeasureFlow t₀ m₀ α p.1.1, hm.2.1 p.1.1 p.1.2⟩ :
          ↥(Convex.probSimplex (Fin d))),
        G.controlMeasureValue t₀ m₀ α p.1.1, p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((hm_sub.subtype_mk _).prodMk (hφ_sub.prodMk continuous_snd))
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hG.continuous_hamiltonian).comp
    htriple).sub ((hG.continuous_hamiltonianPre_joint i).comp hquad)

/-- Closedness of the optimal control graph `𝒦_i[α]` in `Icc t₀ G.horizon × U`. -/
theorem MeanFieldGame.IsRegular.isClosed_optimalControlGraph [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ k, α k ∈ controlMeasureSet t₀ G.horizon U) (i : Fin d) :
    IsClosed (G.optimalControlGraph t₀ m₀ α i) := by
  have heq : G.optimalControlGraph t₀ m₀ α i =
      {p : Icc t₀ G.horizon × U |
        G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i -
        G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2 = 0} := by
    ext p
    rw [G.mem_optimalControlGraph_iff, mem_ofPred_eq, sub_eq_zero, eq_comm]
  rw [heq]
  exact isClosed_eq (hG.continuous_hamiltonianGap ht₀ hm₀ hα i) continuous_const

/-- Compactness of the optimal control graph `𝒦_i[α]` in `Icc t₀ G.horizon × U`. -/
theorem MeanFieldGame.IsRegular.isCompact_optimalControlGraph [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ k, α k ∈ controlMeasureSet t₀ G.horizon U) (i : Fin d) :
    IsCompact (G.optimalControlGraph t₀ m₀ α i) :=
  (hG.isClosed_optimalControlGraph ht₀ hm₀ hα i).isCompact

/-- Characterization of `supp(β) ⊆ 𝒦_i[α]` via vanishing of the integrated Hamiltonian gap. -/
theorem MeanFieldGame.IsRegular.support_subset_optimalControlGraph_iff_integral_eq_zero
    [Nonempty U] {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ k, α k ∈ controlMeasureSet t₀ G.horizon U)
    (β : FiniteMeasure (Icc t₀ G.horizon × U)) (i : Fin d) :
    (β : Measure (Icc t₀ G.horizon × U)).support ⊆ G.optimalControlGraph t₀ m₀ α i ↔
      ∫ p : Icc t₀ G.horizon × U,
        (G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i -
        G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2)
        ∂(β : Measure (Icc t₀ G.horizon × U)) = 0 := by
  let gap : Icc t₀ G.horizon × U → ℝ := fun p ↦
    G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
      (G.controlMeasureValue t₀ m₀ α p.1.1) i -
    G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
      (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2
  have hm := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα
  have hgap_cont : Continuous gap := hG.continuous_hamiltonianGap ht₀ hm₀ hα i
  have hgap_int : Integrable gap (β : Measure (Icc t₀ G.horizon × U)) :=
    hgap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgap_nn : ∀ p : Icc t₀ G.horizon × U, 0 ≤ gap p := fun p ↦
    sub_nonneg.mpr (hG.hamiltonianPre_le_hamiltonianCoord ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩
      (hm.2.1 p.1.1 p.1.2) _ i p.2)
  rw [integral_eq_zero_iff_of_nonneg hgap_nn hgap_int]
  constructor
  · intro hsupp
    filter_upwards [(β : Measure (Icc t₀ G.horizon × U)).support_mem_ae] with p hp
    exact sub_eq_zero.mpr (G.mem_optimalControlGraph_iff.mp (hsupp hp)).symm
  · intro hae
    refine Measure.support_subset_of_isClosed (hG.isClosed_optimalControlGraph ht₀ hm₀ hα i) ?_
    filter_upwards [hae] with p hp
    exact G.mem_optimalControlGraph_iff.mpr (sub_eq_zero.mp hp).symm

/-- Equivalence between `G.IsOptimalRelaxedControl` along `(m[·, α], φ[·, α])` and support
inclusion of the induced control measures in `𝒦_i[α]`. -/
theorem MeanFieldGame.IsRegular.isOptimalRelaxedControl_iff_forall_support_subset [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ k, α k ∈ controlMeasureSet t₀ G.horizon U)
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ G.horizon ν) :
    G.IsOptimalRelaxedControl t₀ (G.controlMeasureFlow t₀ m₀ α)
      (G.controlMeasureValue t₀ m₀ α) ν ↔
    ∀ i : Fin d, (hν.controlMeasure i : Measure (Icc t₀ G.horizon × U)).support ⊆
      G.optimalControlGraph t₀ m₀ α i := by
  let m := G.controlMeasureFlow t₀ m₀ α
  let φ := G.controlMeasureValue t₀ m₀ α
  have hm := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα
  rw [G.isOptimalRelaxedControl_iff, ae_all_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hG.support_subset_optimalControlGraph_iff_integral_eq_zero ht₀ hm₀ hα (hν.controlMeasure i) i]
  let gap : Icc t₀ G.horizon × U → ℝ := fun p ↦
    G.hamiltonianCoord p.1.1 (m p.1.1) (φ p.1.1) i -
      G.hamiltonianPre p.1.1 (m p.1.1) (φ p.1.1) i p.2
  have hgap_cont : Continuous gap := hG.continuous_hamiltonianGap ht₀ hm₀ hα i
  have hgap_int : Integrable gap (hν.controlMeasure i : Measure (Icc t₀ G.horizon × U)) :=
    hgap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hν.integral_controlMeasure i hgap_int]
  let D : ℝ → ℝ := fun t ↦ G.hamiltonianCoord t (m t) (φ t) i -
    (∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
      G.relaxedRunningPayoff t (m t) (ν t) i)
  have hinner (x : Icc t₀ G.horizon) :
      (∫ u, gap (x, u) ∂(ν x.1 i : Measure U)) = D x.1 := by
    have hpre_cont : Continuous (fun u : U ↦ G.hamiltonianPre x.1 (m x.1) (φ x.1) i u) :=
      hG.continuous_hamiltonianPre ⟨ht₀.1.trans x.2.1, x.2.2⟩ (hm.2.1 x.1 x.2) (φ x.1) i
    have hpre_int : Integrable (fun u : U ↦ G.hamiltonianPre x.1 (m x.1) (φ x.1) i u)
        (ν x.1 i : Measure U) :=
      hpre_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ u, (G.hamiltonianCoord x.1 (m x.1) (φ x.1) i -
      G.hamiltonianPre x.1 (m x.1) (φ x.1) i u) ∂(ν x.1 i : Measure U) = D x.1
    rw [integral_sub (integrable_const _) hpre_int, integral_const, probReal_univ, one_smul,
      ← hG.relaxed_hamiltonian_eq_integral ⟨ht₀.1.trans x.2.1, x.2.2⟩ (hm.2.1 x.1 x.2) (φ x.1)
        (ν x.1) i]
  simp_rw [hinner]
  rw [integral_comap_volume_Icc]
  have hD_int : IntegrableOn D (Icc t₀ G.horizon) := by
    rw [IntegrableOn, ← map_subtype_comap_volume_Icc t₀ G.horizon,
      (measurableEmbedding_subtype_Icc t₀ G.horizon).integrable_map_iff]
    rw [hν.toMeasure_controlMeasure] at hgap_int
    have : IsFiniteMeasure (Measure.comap (Subtype.val : Icc t₀ G.horizon → ℝ) volume) :=
      instIsFiniteMeasureComapVolumeIcc t₀ G.horizon
    have hcp := hgap_int.integral_compProd
    exact hcp.congr (Eventually.of_forall hinner)
  have hD_nn : 0 ≤ᶠ[ae (volume.restrict (Icc t₀ G.horizon))] D := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact sub_nonneg.mpr
      (hG.relaxed_hamiltonian_le_hamiltonianCoord ⟨ht₀.1.trans ht.1, ht.2⟩ (hm.2.1 t ht) (φ t)
        (ν t) i)
  rw [integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int]
  constructor
  · intro h
    filter_upwards [h] with t ht
    have h0 : D t = 0 := sub_eq_zero.mpr (Eq.symm ht)
    exact h0
  · intro h
    filter_upwards [h] with t ht
    have h0 : D t = 0 := ht
    exact (sub_eq_zero.mp h0).symm

/-- Fixed-point optimality equivalence for a control-measure tuple `α ∈ 𝒰^d`:
`(φ[·, α], m[·, α], disintegrateControlMeasure α)` is a witnessed MFG solution if and only if
`α ∈ G.controlMeasureBestResponse t₀ m₀ α`. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_disintegrateControlMeasure_iff [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U) :
    G.IsMFGSolutionWith t₀ m₀ (G.controlMeasureValue t₀ m₀ α)
      (G.controlMeasureFlow t₀ m₀ α) (disintegrateControlMeasure α) ↔
      α ∈ G.controlMeasureBestResponse t₀ m₀ α := by
  have hm := (hG.solvesControlMeasureKolmogorovOn_iff ht₀ hα).mp
    (hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα)
  have hφ := hG.solvesBellmanOn_controlMeasureValue ht₀ hm₀ hα
  have hν := isRelaxedStrategyOn_disintegrateControlMeasure α
  have hopt_iff := hG.isOptimalRelaxedControl_iff_forall_support_subset ht₀ hm₀ hα hν
  simp_rw [controlMeasure_disintegrateControlMeasure hα] at hopt_iff
  rw [G.isMFGSolutionWith_iff, G.mem_controlMeasureBestResponse_iff, hopt_iff]
  exact ⟨fun h ↦ ⟨hα, h.2.2.2.2.2⟩, fun h ↦ ⟨hν, hm.1, hm.2, hφ.1, hφ.2, h.2⟩⟩

/-- Control-measure reformulation of relaxed MFG solutions: `(φ, m)` is a relaxed solution of `G`
from `(t₀, m₀)` if and only if there exists a control-measure tuple `α ∈ 𝒰^d` such that `m` and
`φ` agree on `[t₀, G.horizon]` with `m[·, α]` and `φ[·, α]`, and `supp(α_i) ⊆ 𝒦_i[α]` for each
state `i`. -/
theorem MeanFieldGame.IsRegular.isMFGSolution_iff_exists_controlMeasure [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {φ m : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.IsMFGSolution t₀ m₀ φ m ↔
      ∃ α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U),
        (∀ i : Fin d, α i ∈ controlMeasureSet t₀ G.horizon U) ∧
        EqOn m (G.controlMeasureFlow t₀ m₀ α) (Icc t₀ G.horizon) ∧
        EqOn φ (G.controlMeasureValue t₀ m₀ α) (Icc t₀ G.horizon) ∧
        ∀ i : Fin d, (α i : Measure (Icc t₀ G.horizon × U)).support ⊆
          G.optimalControlGraph t₀ m₀ α i := by
  constructor
  · rintro ⟨ν, hν, hm_sol, hm0, hφ_sol, hφT, hopt⟩
    let α := hν.controlMeasure
    have hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U := hν.controlMeasure_mem
    have hm_cm : G.SolvesControlMeasureKolmogorovOn t₀ m₀ α m :=
      (hG.solvesControlMeasureKolmogorovOn_controlMeasure_iff ht₀ hν).mpr ⟨hm_sol, hm0⟩
    have hm_eq : EqOn m (G.controlMeasureFlow t₀ m₀ α) (Icc t₀ G.horizon) :=
      hG.eqOn_controlMeasureFlow ht₀ hm₀ hα hm_cm
    have hφ_eq : EqOn φ (G.controlMeasureValue t₀ m₀ α) (Icc t₀ G.horizon) :=
      hG.eqOn_controlMeasureValue ht₀ hm₀ hα hm_eq hφ_sol hφT
    have hopt_flow : G.IsOptimalRelaxedControl t₀ (G.controlMeasureFlow t₀ m₀ α)
        (G.controlMeasureValue t₀ m₀ α) ν := by
      rw [G.isOptimalRelaxedControl_iff] at hopt ⊢
      filter_upwards [hopt, ae_restrict_mem measurableSet_Icc] with t ht htI i
      rw [← hm_eq htI, ← hφ_eq htI]
      exact ht i
    exact ⟨α, hα, hm_eq, hφ_eq,
      (hG.isOptimalRelaxedControl_iff_forall_support_subset ht₀ hm₀ hα hν).mp hopt_flow⟩
  · rintro ⟨α, hα, hm_eq, hφ_eq, hsupp⟩
    have hsol_flow := (hG.isMFGSolutionWith_disintegrateControlMeasure_iff ht₀ hm₀ hα).mpr
      ⟨hα, hsupp⟩
    obtain ⟨hν, hm_k, hm0_k, hφ_b, hφT_b, hopt_k⟩ := G.isMFGSolutionWith_iff.mp hsol_flow
    refine ⟨disintegrateControlMeasure α, G.isMFGSolutionWith_iff.mpr ⟨hν, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine ⟨hm_k.1.congr hm_eq, fun t ht ↦ (hm_eq ht).symm ▸ hm_k.2.1 t ht, fun t ht j ↦ ?_⟩
      rw [hm_eq ht, hm_eq ⟨le_rfl, ht₀.2⟩, hm_k.2.2 t ht j]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτI : τ ∈ Icc t₀ G.horizon := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hτ)
      simp only [hm_eq hτI]
    · exact (hm_eq ⟨le_rfl, ht₀.2⟩).trans hm0_k
    · exact solvesBellmanOn_congr ht₀.2 hφ_b hm_eq.symm hφ_eq.symm
    · rw [hφ_eq ⟨ht₀.2, le_rfl⟩, hm_eq ⟨ht₀.2, le_rfl⟩, hφT_b]
    · rw [G.isOptimalRelaxedControl_iff] at hopt_k ⊢
      filter_upwards [hopt_k, ae_restrict_mem measurableSet_Icc] with t ht htI i
      rw [hm_eq htI, hφ_eq htI]
      exact ht i

end RegularTrajectories

end TrajectoriesAndEquivalence

end Papers.arxiv_2103_07493
