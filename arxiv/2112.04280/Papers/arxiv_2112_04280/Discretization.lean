module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rangel Baldasso, Roberto I. Oliveira, Alan
   Pereira, Guilherme Reis, "A proof of Sanov's Theorem via discretizations", arXiv:2112.04280v2,
   https://arxiv.org/abs/2112.04280v1, DOI: https://doi.org/10.1007/s10959-022-01174-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import PaperLib.Probability.LargeDeviations.SubsequenceCompactness
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Polish Space Discretization, Tagged Partition Sequences, and Discrete Sanov Rate Formulas

Formalization of the discretization machinery for Sanov's theorem on Polish Borel spaces
(`Sanov.tex`, `arXiv:2112.04280`, Section 3, lines 165–227):

1. **Compact exhaustion and closed-support reduction** (`\eqref{eq:choice_K}`, lines 169–177):
   for any Borel probability measure `μ` on a Polish metric space `M`, there exist compact sets
   `K m` with `μ (K m)ᶜ ≤ ENNReal.ofReal (exp (-((m + 1)^2 + 1)) / (m + 1))`
   (`exists_compact_measure_compl_le`). Their closed union closure `F = closure (⋃ m, K m)` carries
   full `μ`-mass, defines a weakly closed locus `{ν | (ν : Measure M) F = 1}` in
   `ProbabilityMeasure M`, and satisfies `sanovRate μ ν = ⊤` outside this locus
   (`closed_support_reduction`, `hasLDP_map_subtypeVal_of_closedSupport`).
2. **Nested tagged Borel partitions** (`\label{lemma:good_partition}`, lines 180–220):
   `TaggedPartitionSeq μ` bundles a sequence of nested finite tagged Borel partitions of `M`
   with good cells inside `compactSet m` of diameter `< 1 / (m + 1)`, bad cells partitioning
   `(compactSet m)ᶜ`, generating filtration `filtration`, `⨆ m, filtration m = ‹MeasurableSpace M›`,
   and monotone tag sets `range (tag m) ⊆ range (tag (m + 1))`. We ship the full API for
   `cellIndex`, `proj` ($\pi^m$), `discMeasure` ($\upsilon^m$), and `discEmpirical` ($L_n^m$),
   prove `exists_taggedPartitionSeq` for every Polish Borel space, and instantiate
   `gaussianDiscretization` on `(ℝ, gaussianReal 0 1)`.
3. **Discretized Sanov LDP and discrete relative entropy** (`\eqref{eq:DefLnk}`, lines 221–226):
   for i.i.d. `X_k ~ μ`, the discretized empirical measures `D.discEmpirical m X n` satisfy a full
   LDP on `ProbabilityMeasure M` with rate `sanovRate (D.discMeasure m μ)` (`hasLDP_discEmpirical`),
   with `sanovRate (D.discMeasure m μ) (D.discMeasure m υ)` matching the sub-`σ`-algebra KL
   divergence on `D.filtration m` (`sanovRate_discMeasure_eq_klDiv_trim`) and the finite log-ratio
   sum (`sanovRate_discMeasure_eq_sum`), alongside active witnesses on `gaussianDiscretization`
   (`gaussianDiscretization_hasLDP`, `gaussianDiscretization_sanovRate_witness`).

## Main declarations

- `Papers.arxiv_2112_04280.exists_compact_measure_compl_le`,
  `Papers.arxiv_2112_04280.closed_support_reduction`,
  `Papers.arxiv_2112_04280.hasLDP_map_subtypeVal_of_closedSupport`
- `Papers.arxiv_2112_04280.TaggedPartitionSeq`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.ell`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.filtration`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.iSup_filtration_eq`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.cellIndex`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.tag_injective`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.proj`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.discMeasure`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.discEmpirical`
- `Papers.arxiv_2112_04280.exists_taggedPartitionSeq`,
  `Papers.arxiv_2112_04280.gaussianDiscretization`,
  `Papers.arxiv_2112_04280.gaussianDiscretization_hasLDP`,
  `Papers.arxiv_2112_04280.gaussianDiscretization_sanovRate_witness`
- `Papers.arxiv_2112_04280.hasLDP_discEmpirical`,
  `Papers.arxiv_2112_04280.sanovRate_discMeasure_eq_klDiv_trim`,
  `Papers.arxiv_2112_04280.sanovRate_discMeasure_eq_sum`,
  `Papers.arxiv_2112_04280.sanovRate_discMeasure_eq_top_of_not_ac_tag`,
  `Papers.arxiv_2112_04280.sanovRate_discMeasure_eq_top_of_compl_ne_zero`

## Source correspondence

- `Sanov.tex`, Section 3 (lines 165–227):
  - Eq. (3.1) (lines 169–172):
    `Papers.arxiv_2112_04280.exists_compact_measure_compl_le`.
  - Lines 174–177: `Papers.arxiv_2112_04280.closed_support_reduction`,
    `Papers.arxiv_2112_04280.hasLDP_map_subtypeVal_of_closedSupport`.
  - Lemma 3.1 (lines 180–203):
    `Papers.arxiv_2112_04280.TaggedPartitionSeq`,
    `Papers.arxiv_2112_04280.exists_taggedPartitionSeq`.
  - Lines 205–220 (Eq. (3.6)):
    `Papers.arxiv_2112_04280.TaggedPartitionSeq.proj`,
    `Papers.arxiv_2112_04280.TaggedPartitionSeq.discMeasure`,
    `Papers.arxiv_2112_04280.TaggedPartitionSeq.discEmpirical`.
  - Lines 221–226: `Papers.arxiv_2112_04280.hasLDP_discEmpirical`,
    `Papers.arxiv_2112_04280.sanovRate_discMeasure_eq_klDiv_trim`,
    `Papers.arxiv_2112_04280.sanovRate_discMeasure_eq_sum`,
    `Papers.arxiv_2112_04280.sanovRate_discMeasure_eq_top_of_not_ac_tag`,
    `Papers.arxiv_2112_04280.sanovRate_discMeasure_eq_top_of_compl_ne_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_04280

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Metric Function
  TauCeti.Probability
open scoped ENNReal NNReal

private lemma measurableSet_biUnion_finset {M ι : Type*} {m : MeasurableSpace M}
    (S : Finset ι) {f : ι → Set M} (hf : ∀ i ∈ S, MeasurableSet[m] (f i)) :
    MeasurableSet[m] (⋃ i ∈ S, f i) :=
  @MeasurableSet.biUnion M ι m _ (fun i ↦ i ∈ S) (Finset.countable_toSet S) hf

/-! ### 1. Compact exhaustion and closed-support reduction -/

section CompactExhaustion

/-- Compact exhaustion: for every Borel probability measure `μ` on a Polish metric space `M` and
every `m : ℕ`, there exists a compact set `K ⊆ M` such that
`(μ : Measure M) Kᶜ ≤ ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ))`. -/
theorem exists_compact_measure_compl_le {M : Type*} [MetricSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : ProbabilityMeasure M) (m : ℕ) :
    ∃ K : Set M, IsCompact K ∧
      (μ : Measure M) Kᶜ ≤
        ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ)) := by
  have htight : IsTightMeasureSet ({(μ : Measure M)} : Set (Measure M)) :=
    isTightMeasureSet_singleton
  have hε : 0 < ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ)) :=
    ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (by positivity))
  obtain ⟨K, hK_comp, hK_le⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight _ hε
  exact ⟨K, hK_comp, hK_le (μ : Measure M) rfl⟩

/-- **Closed-support reduction:** for any sequence `K : ℕ → Set M` satisfying the exhaustion bound,
`F := closure (⋃ m : ℕ, K m)` is closed, satisfies `(μ : Measure M) Fᶜ = 0` and
`(μ : Measure M) F = 1`, determines a weakly closed locus `{ν | (ν : Measure M) F = 1}` in
`ProbabilityMeasure M`, and forces `sanovRate μ ν = ⊤` for all `ν` with `(ν : Measure M) F ≠ 1`. -/
theorem closed_support_reduction {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : ProbabilityMeasure M) {K : ℕ → Set M}
    (hK : ∀ m : ℕ, (μ : Measure M) (K m)ᶜ ≤
      ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ))) :
    let F : Set M := closure (⋃ m : ℕ, K m)
    IsClosed F ∧ (μ : Measure M) Fᶜ = 0 ∧ (μ : Measure M) F = 1 ∧
      IsClosed {ν : ProbabilityMeasure M | (ν : Measure M) F = 1} ∧
      ∀ ν : ProbabilityMeasure M, (ν : Measure M) F ≠ 1 → sanovRate μ ν = ⊤ := by
  intro F
  have hF_closed : IsClosed F := isClosed_closure
  have hF_compl : (μ : Measure M) Fᶜ = 0 := by
    have hle : ∀ m : ℕ, (μ : Measure M) Fᶜ ≤ ENNReal.ofReal (1 / (m + 1 : ℝ)) := fun m ↦ by
      have hsub : Fᶜ ⊆ (K m)ᶜ :=
        compl_subset_compl.mpr ((subset_iUnion K m).trans subset_closure)
      have hle_real : Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (m + 1 : ℝ)])
      exact (measure_mono hsub).trans ((hK m).trans (ENNReal.ofReal_le_ofReal hle_real))
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / (m + 1 : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [ENNReal.ofReal_zero] using h0
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) bot_le
  have hF_univ : (μ : Measure M) F = 1 := by
    rwa [← prob_compl_eq_zero_iff hF_closed.measurableSet]
  have hF_weak : IsClosed {ν : ProbabilityMeasure M | (ν : Measure M) F = 1} :=
    isClosed_setOf_probabilityMeasure_apply_eq_one hF_closed
  have hrate : ∀ ν : ProbabilityMeasure M, (ν : Measure M) F ≠ 1 → sanovRate μ ν = ⊤ := by
    intro ν hν
    refine sanovRate_of_not_ac fun hac ↦ hν ?_
    exact (prob_compl_eq_zero_iff hF_closed.measurableSet).mp (hac hF_compl)
  exact ⟨hF_closed, hF_compl, hF_univ, hF_weak, hrate⟩

private lemma measurable_probabilityMeasure_map {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {g : α → β} (hg : Measurable g) :
    Measurable (fun σ : ProbabilityMeasure α ↦ σ.map g) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
  simp_rw [Measure.map_apply hg hs]
  exact (Measure.measurable_coe (hg hs)).comp measurable_subtype_coe

private lemma klDiv_trim_eq_of_eq' {α : Type*} {m₁ m₂ m₀ : MeasurableSpace α} (h : m₁ = m₂)
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (ν μ : @Measure α m₀) :
    klDiv (ν.trim hm₁) (μ.trim hm₁) = klDiv (ν.trim hm₂) (μ.trim hm₂) := by
  subst h; rfl

private lemma klDiv_map_of_measurableEmbedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {g : α → β} (hg : MeasurableEmbedding g) (ν μ : Measure α)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv (ν.map g) (μ.map g) = klDiv ν μ := by
  rw [klDiv_map_eq_klDiv_trim_comap ν μ hg.measurable]
  have hcomap : ‹MeasurableSpace β›.comap g = ‹MeasurableSpace α› := by
    refine le_antisymm hg.measurable.comap_le fun s hs ↦ ?_
    exact ⟨g '' s, hg.measurableSet_image' hs, hg.injective.preimage_image s⟩
  rw [klDiv_trim_eq_of_eq' hcomap hg.measurable.comap_le le_rfl ν μ, trim_eq_self, trim_eq_self]

private lemma sanovRate_map_eq_of_measurableEmbedding {α M : Type*} [MeasurableSpace α]
    [MeasurableSpace M] {g : α → M} (hg : MeasurableEmbedding g)
    (μ σ : ProbabilityMeasure α) :
    sanovRate (μ.map g) (σ.map g) = sanovRate μ σ := by
  rw [sanovRate_def, sanovRate_def, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, klDiv_map_of_measurableEmbedding hg]

private lemma sanovRate_map_eq_top_of_notMem_range {α M : Type*} [MeasurableSpace α]
    [MeasurableSpace M] {g : α → M} (hg : MeasurableEmbedding g) (μ : ProbabilityMeasure α)
    {ν : ProbabilityMeasure M} (hν : ν ∉ Set.range (fun σ : ProbabilityMeasure α ↦ σ.map g)) :
    sanovRate (μ.map g) ν = ⊤ := by
  refine sanovRate_of_not_ac fun hac ↦ hν ?_
  have hcompl0 : (ν : Measure M) (Set.range g)ᶜ = 0 := by
    refine hac ?_
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hg.measurable hg.measurableSet_range.compl]
    simp
  have hpre : (ν : Measure M).comap g Set.univ = 1 := by
    rw [Measure.comap_apply g hg.injective (fun _ ht ↦ hg.measurableSet_image' ht)
        (ν : Measure M) MeasurableSet.univ,
      Set.image_univ, ← prob_compl_eq_zero_iff hg.measurableSet_range]
    exact hcompl0
  let σ : ProbabilityMeasure α := ⟨(ν : Measure M).comap g, ⟨hpre⟩⟩
  refine ⟨σ, ProbabilityMeasure.toMeasure_injective ?_⟩
  ext s hs
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg.measurable hs,
    show (σ : Measure α) (g ⁻¹' s) = ((ν : Measure M).comap g) (g ⁻¹' s) from rfl,
    Measure.comap_apply g hg.injective
      (fun _ ht ↦ hg.measurableSet_image' ht) (ν : Measure M) (hg.measurable hs)]
  have himg : g '' (g ⁻¹' s) = s ∩ Set.range g := Set.image_preimage_eq_inter_range
  rw [himg]
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  calc (ν : Measure M) s
      ≤ (ν : Measure M) (s ∩ Set.range g ∪ (Set.range g)ᶜ) :=
        measure_mono fun x hx ↦ by by_cases hx' : x ∈ Set.range g <;> simp [hx, hx']
    _ ≤ (ν : Measure M) (s ∩ Set.range g) + (ν : Measure M) (Set.range g)ᶜ :=
        measure_union_le _ _
    _ = (ν : Measure M) (s ∩ Set.range g) := by rw [hcompl0, add_zero]

/-- **Closed-support LDP extension:** if `F ⊆ M` is closed in a Polish Borel metric space `M`,
`μF : ProbabilityMeasure F`, and `P i` satisfies `HasLDP` on `ProbabilityMeasure F` with rate
`sanovRate μF`, then pushing forward along `σ ↦ σ.map Subtype.val` yields `HasLDP` on
`ProbabilityMeasure M` with rate `sanovRate (μF.map Subtype.val)` (and
`sanovRate (μF.map Subtype.val) ν = ⊤` whenever `(ν : Measure M) F ≠ 1`). -/
theorem hasLDP_map_subtypeVal_of_closedSupport {ι M : Type*} [MetricSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {F : Set M} (hF : IsClosed F) {μF : ProbabilityMeasure F}
    {P : ι → Measure (ProbabilityMeasure F)} (hP : HasLDP l ε P (sanovRate μF)) :
    let mapSub : ProbabilityMeasure F → ProbabilityMeasure M := fun σ ↦ σ.map Subtype.val
    HasLDP l ε (fun i ↦ (P i).map mapSub) (sanovRate (mapSub μF)) ∧
      ∀ ν : ProbabilityMeasure M, (ν : Measure M) F ≠ 1 → sanovRate (mapSub μF) ν = ⊤ := by
  intro mapSub
  have hPF : PolishSpace F := hF.polishSpace
  have hgood : IsGoodRateFunction (sanovRate μF) := by
    have hlsc : LowerSemicontinuous (sanovRate μF) := by
      rw [show sanovRate μF = fun ν : ProbabilityMeasure F ↦
          klDiv (ν : Measure F) (μF : Measure F) from funext fun ν ↦ sanovRate_def μF ν]
      exact TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
        (continuous_id.prodMk continuous_const)
    refine ⟨hlsc, fun α hα ↦ ?_⟩
    have hclosed : IsClosed {ν : ProbabilityMeasure F | sanovRate μF ν ≤ α} :=
      hlsc.isClosed_preimage α
    have htight : IsTightMeasureSet
        {((ν : ProbabilityMeasure F) : Measure F) | ν ∈ {ν | sanovRate μF ν ≤ α}} :=
      (TauCeti.isTightMeasureSet_setOf_klDiv_le (ν := (μF : Measure F))
        isTightMeasureSet_singleton hα).subset
        fun _ ⟨ν, hν, hEq⟩ ↦ hEq ▸ ⟨inferInstance, by rwa [← sanovRate_def]⟩
    simpa only [hclosed.closure_eq] using isCompact_closure_of_isTightMeasureSet htight
  have hg : MeasurableEmbedding (Subtype.val : F → M) :=
    MeasurableEmbedding.subtype_coe hF.measurableSet
  have hinj : Function.Injective mapSub := by
    intro σ₁ σ₂ h
    refine ProbabilityMeasure.toMeasure_injective ?_
    ext s hs
    have h' := congrArg (fun ρ : ProbabilityMeasure M ↦ (ρ : Measure M) (Subtype.val '' s)) h
    simpa only [mapSub, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hg.measurable (hg.measurableSet_image' hs),
      hg.injective.preimage_image s] using h'
  have hldp : HasLDP l ε (fun i ↦ (P i).map mapSub) (sanovRate (mapSub μF)) :=
    hP.map_of_injective_eq hgood (ProbabilityMeasure.continuous_map continuous_subtype_val) hinj
      (fun σ ↦ sanovRate_map_eq_of_measurableEmbedding hg μF σ)
      (fun ν hν ↦ sanovRate_map_eq_top_of_notMem_range hg μF hν)
  refine ⟨hldp, fun ν hν ↦ ?_⟩
  have hloc : IsClosed {ρ : ProbabilityMeasure M | (ρ : Measure M) F = 1} :=
    isClosed_setOf_probabilityMeasure_apply_eq_one hF
  have hsupp : ∀ i, ((P i).map mapSub) {ρ : ProbabilityMeasure M | (ρ : Measure M) F = 1}ᶜ = 0 := by
    intro i
    rw [Measure.map_apply (measurable_probabilityMeasure_map hg.measurable)
      hloc.isOpen_compl.measurableSet]
    have hpre : mapSub ⁻¹' {ρ : ProbabilityMeasure M | (ρ : Measure M) F = 1}ᶜ = ∅ := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_not, mapSub, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hg.measurable hF.measurableSet, Subtype.coe_preimage_self, measure_univ]
    rw [hpre, measure_empty]
  exact eq_top_of_notMem_of_hasLDP hε_pos hldp hloc hsupp hν

end CompactExhaustion

/-! ### 2. Nested finite tagged Borel partition sequences -/

section TaggedPartitionDef

/-- A nested sequence of finite tagged Borel partitions of a metric measurable space `M` adapted
to a probability measure `μ`, satisfying the diameter, compact-exhaustion, Borel-generation, and
monotone-tag conditions. -/
structure TaggedPartitionSeq {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : ProbabilityMeasure M) where
  /-- Compact exhaustion sets `K m ⊆ M`. -/
  compactSet : ℕ → Set M
  /-- Each `compactSet m` is compact. -/
  isCompact_compactSet : ∀ m, IsCompact (compactSet m)
  /-- Complement mass bound for `compactSet m`. -/
  measure_compl_compactSet_le : ∀ m, (μ : Measure M) (compactSet m)ᶜ ≤
    ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ))
  /-- Predecessor count of cells at level `m`, so `ell m = ellSucc m + 1 ≥ 1`. -/
  ellSucc : ℕ → ℕ
  /-- Number of well-behaved (small-diameter) cells at level `m`. -/
  tildeEll : ℕ → ℕ
  /-- Bound `tildeEll m ≤ ellSucc m + 1`. -/
  tildeEll_le : ∀ m, tildeEll m ≤ ellSucc m + 1
  /-- Partition cells `A_{m, i}` indexed by `Fin (ellSucc m + 1)`. -/
  cell : (m : ℕ) → Fin (ellSucc m + 1) → Set M
  /-- Every cell `cell m i` is measurable. -/
  measurableSet_cell : ∀ m i, MeasurableSet (cell m i)
  /-- Cells at a fixed level `m` are pairwise disjoint. -/
  pairwise_disjoint_cell : ∀ m, Pairwise (Disjoint on cell m)
  /-- Cells at level `m` cover `Set.univ`. -/
  iUnion_cell : ∀ m, (⋃ i, cell m i) = Set.univ
  /-- Every cell `cell m i` is nonempty. -/
  nonempty_cell : ∀ m i, (cell m i).Nonempty
  /-- Good cells (`i.1 < tildeEll m`) lie inside `compactSet m`. -/
  cell_subset_compactSet : ∀ m (i : Fin (ellSucc m + 1)), i.1 < tildeEll m →
    cell m i ⊆ compactSet m
  /-- Good cells (`i.1 < tildeEll m`) have diameter `< 1 / (m + 1)`. -/
  diam_cell_lt : ∀ m (i : Fin (ellSucc m + 1)), i.1 < tildeEll m →
    Metric.diam (cell m i) < 1 / (m + 1 : ℝ)
  /-- Bad cells (`tildeEll m ≤ i.1`) partition `(compactSet m)ᶜ`. -/
  iUnion_bad_cells : ∀ m,
    (⋃ (i : Fin (ellSucc m + 1)) (_ : tildeEll m ≤ i.1), cell m i) = (compactSet m)ᶜ
  /-- Partition nestedness: every cell at level `m + 1` is contained in a cell at level `m`. -/
  refines : ∀ m (j : Fin (ellSucc (m + 1) + 1)), ∃ i : Fin (ellSucc m + 1),
    cell (m + 1) j ⊆ cell m i
  /-- The union of the generated sub-`σ`-algebras generates the ambient Borel `σ`-algebra. -/
  iSup_sigma_eq :
    (⨆ m : ℕ, MeasurableSpace.generateFrom (Set.range (cell m))) = ‹MeasurableSpace M›
  /-- Tag points `a_{m, i} ∈ M` representing each cell. -/
  tag : (m : ℕ) → Fin (ellSucc m + 1) → M
  /-- Each tag lies inside its corresponding cell. -/
  tag_mem : ∀ m i, tag m i ∈ cell m i
  /-- Monotonicity of tag alphabets `M_m ⊆ M_{m + 1}`. -/
  range_tag_mono : ∀ m, Set.range (tag m) ⊆ Set.range (tag (m + 1))

end TaggedPartitionDef

namespace TaggedPartitionSeq

section CoreAPI

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {μ : ProbabilityMeasure M}
  (D : TaggedPartitionSeq μ)

/-- Total number of partition cells `ℓ_m = ellSucc m + 1` at level `m`. -/
def ell (m : ℕ) : ℕ := D.ellSucc m + 1

/-- Definitional expansion of `TaggedPartitionSeq.ell`. -/
theorem ell_def (m : ℕ) : D.ell m = D.ellSucc m + 1 := rfl

/-- Positivity of `D.ell m`. -/
theorem ell_pos (m : ℕ) : 0 < D.ell m := Nat.succ_pos _

/-- Bound `D.tildeEll m ≤ D.ell m`. -/
theorem tildeEll_le_ell (m : ℕ) : D.tildeEll m ≤ D.ell m := D.tildeEll_le m

/-- The filtration `(ℱ_m)_{m ∈ ℕ}` generated by the partition cells `D.cell m`. -/
def filtration : MeasureTheory.Filtration ℕ ‹MeasurableSpace M› where
  seq m := MeasurableSpace.generateFrom (Set.range (D.cell m))
  mono' := by
    classical
    refine monotone_nat_of_le_succ fun m ↦ MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rcases hs with ⟨i, rfl⟩
    let S : Finset (Fin (D.ellSucc (m + 1) + 1)) :=
      Finset.univ.filter fun j ↦ D.cell (m + 1) j ⊆ D.cell m i
    have hrep : D.cell m i = ⋃ j ∈ S, D.cell (m + 1) j := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun j hj ↦ ?_)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((D.iUnion_cell (m + 1)).symm ▸ Set.mem_univ x)
        obtain ⟨i', hi'⟩ := D.refines m j
        have hii' : i' = i := by
          by_contra hne
          exact (D.pairwise_disjoint_cell m hne).le_bot ⟨hi' hj, hx⟩
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hii' ▸ hi'⟩, hj⟩
      · exact (Finset.mem_filter.mp hj).2
    rw [hrep]
    exact measurableSet_biUnion_finset S fun j _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩
  le' m := MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦ hi ▸ D.measurableSet_cell m i

/-- Definitional expansion of `TaggedPartitionSeq.filtration`. -/
theorem filtration_def (m : ℕ) :
    D.filtration m = MeasurableSpace.generateFrom (Set.range (D.cell m)) := rfl

/-- Simplification lemma for `D.filtration m`. -/
@[simp] theorem filtration_apply (m : ℕ) :
    D.filtration m = MeasurableSpace.generateFrom (Set.range (D.cell m)) := rfl

/-- The supremum of `D.filtration` equals the ambient measurable space. -/
theorem iSup_filtration_eq : (⨆ m : ℕ, D.filtration m) = ‹MeasurableSpace M› :=
  D.iSup_sigma_eq

/-- Unique cell index `i` at level `m` such that `x ∈ D.cell m i`. -/
def cellIndex (m : ℕ) (x : M) : Fin (D.ellSucc m + 1) := by
  classical exact Classical.choose (Set.mem_iUnion.mp ((D.iUnion_cell m).symm ▸ Set.mem_univ x))

/-- Every point lies in the cell indexed by `D.cellIndex m x`. -/
@[simp] theorem mem_cell_cellIndex (m : ℕ) (x : M) : x ∈ D.cell m (D.cellIndex m x) := by
  classical
  exact Classical.choose_spec (Set.mem_iUnion.mp ((D.iUnion_cell m).symm ▸ Set.mem_univ x))

/-- Characterization of `D.cellIndex m x = i` by membership in `D.cell m i`. -/
@[simp] theorem cellIndex_eq_iff (m : ℕ) {x : M} {i : Fin (D.ellSucc m + 1)} :
    D.cellIndex m x = i ↔ x ∈ D.cell m i := by
  refine ⟨fun h ↦ h ▸ D.mem_cell_cellIndex m x, fun h ↦ ?_⟩
  by_contra hne
  exact (D.pairwise_disjoint_cell m hne).le_bot ⟨D.mem_cell_cellIndex m x, h⟩

/-- Preimage of `{i}` under `D.cellIndex m` equals `D.cell m i`. -/
theorem cellIndex_preimage_singleton (m : ℕ) (i : Fin (D.ellSucc m + 1)) :
    D.cellIndex m ⁻¹' {i} = D.cell m i := by
  ext x
  simp

/-- `D.cellIndex m` is measurable with respect to `D.filtration m`. -/
theorem measurable_cellIndex_filtration (m : ℕ) :
    @Measurable M (Fin (D.ellSucc m + 1)) (D.filtration m) _ (D.cellIndex m) := by
  classical
  intro s _
  let S : Finset (Fin (D.ellSucc m + 1)) := (Set.toFinite s).toFinset
  have hs : D.cellIndex m ⁻¹' s = ⋃ i ∈ S, D.cell m i := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, S, Set.Finite.mem_toFinset]
    refine ⟨fun hx ↦ ⟨D.cellIndex m x, hx, D.mem_cell_cellIndex m x⟩, fun ⟨i, his, hxi⟩ ↦ ?_⟩
    rwa [(D.cellIndex_eq_iff m).mpr hxi]
  rw [hs]
  exact measurableSet_biUnion_finset S fun i _ ↦
    @MeasurableSpace.measurableSet_generateFrom M (Set.range (D.cell m)) (D.cell m i) ⟨i, rfl⟩

/-- `D.cellIndex m` is measurable with respect to the ambient measurable space. -/
theorem measurable_cellIndex (m : ℕ) : Measurable (D.cellIndex m) :=
  (D.measurable_cellIndex_filtration m).mono (D.filtration.le m) le_rfl

/-- `D.cellIndex m` recovers `i` on `D.tag m i`. -/
@[simp] theorem cellIndex_tag (m : ℕ) (i : Fin (D.ellSucc m + 1)) :
    D.cellIndex m (D.tag m i) = i :=
  (D.cellIndex_eq_iff m).mpr (D.tag_mem m i)

/-- Membership in `D.compactSet m` is equivalent to `D.cellIndex m x` being a good cell index. -/
theorem mem_compactSet_iff_cellIndex_lt (m : ℕ) (x : M) :
    x ∈ D.compactSet m ↔ (D.cellIndex m x).1 < D.tildeEll m := by
  refine ⟨fun hx ↦ ?_, fun hlt ↦ D.cell_subset_compactSet m _ hlt (D.mem_cell_cellIndex m x)⟩
  by_contra hge
  push Not at hge
  have hx_bad : x ∈ ⋃ (i : Fin (D.ellSucc m + 1)) (_ : D.tildeEll m ≤ i.1), D.cell m i :=
    Set.mem_iUnion₂.mpr ⟨D.cellIndex m x, hge, D.mem_cell_cellIndex m x⟩
  rw [D.iUnion_bad_cells m] at hx_bad
  exact hx_bad hx

/-- The tag map `D.tag m` is injective at every level `m`. -/
theorem tag_injective (m : ℕ) : Function.Injective (D.tag m) := by
  intro i j hij
  by_contra hne
  exact (D.pairwise_disjoint_cell m hne).le_bot ⟨D.tag_mem m i, hij ▸ D.tag_mem m j⟩

/-- The partition projection `\pi^m : M → M` mapping each point to its cell's tag. -/
def proj (m : ℕ) (x : M) : M := D.tag m (D.cellIndex m x)

/-- Definitional expansion of `TaggedPartitionSeq.proj`. -/
theorem proj_def (m : ℕ) (x : M) : D.proj m x = D.tag m (D.cellIndex m x) := rfl

/-- Evaluation of `D.proj m` on a point in `D.cell m i`. -/
theorem proj_eq_of_mem (m : ℕ) {x : M} {i : Fin (D.ellSucc m + 1)} (hx : x ∈ D.cell m i) :
    D.proj m x = D.tag m i := by
  rw [proj_def, (D.cellIndex_eq_iff m).mpr hx]

/-- `D.proj m` is measurable with respect to `D.filtration m`. -/
theorem measurable_proj_filtration (m : ℕ) :
    @Measurable M M (D.filtration m) _ (D.proj m) :=
  (measurable_of_countable (D.tag m)).comp (D.measurable_cellIndex_filtration m)

/-- `D.proj m` is measurable with respect to the ambient measurable space. -/
theorem measurable_proj (m : ℕ) : Measurable (D.proj m) :=
  (D.measurable_proj_filtration m).mono (D.filtration.le m) le_rfl

/-- Every value of `D.proj m` lies in `Set.range (D.tag m)`. -/
theorem proj_mem_range_tag (m : ℕ) (x : M) : D.proj m x ∈ Set.range (D.tag m) :=
  ⟨D.cellIndex m x, rfl⟩

/-- `D.proj m x` lies in the same cell `D.cell m (D.cellIndex m x)` as `x`. -/
theorem proj_mem_cell_cellIndex (m : ℕ) (x : M) : D.proj m x ∈ D.cell m (D.cellIndex m x) :=
  D.tag_mem m _

/-- `D.proj m` fixes every tag `D.tag m i`. -/
@[simp] theorem proj_tag (m : ℕ) (i : Fin (D.ellSucc m + 1)) :
    D.proj m (D.tag m i) = D.tag m i := by
  simp [proj_def]

/-- `D.proj m` is idempotent. -/
@[simp] theorem proj_proj (m : ℕ) (x : M) : D.proj m (D.proj m x) = D.proj m x := by
  simp [proj_def]

/-- Coherence of projections across successive levels: `\pi^m (\pi^{m + 1} x) = \pi^m x`. -/
@[simp] theorem proj_comp_proj (m : ℕ) (x : M) :
    D.proj m (D.proj (m + 1) x) = D.proj m x := by
  obtain ⟨i, hi⟩ := D.refines m (D.cellIndex (m + 1) x)
  rw [D.proj_eq_of_mem m (hi (D.proj_mem_cell_cellIndex (m + 1) x)),
    D.proj_eq_of_mem m (hi (D.mem_cell_cellIndex (m + 1) x))]

/-- Coherence of projections across arbitrary levels `m ≤ k`: `\pi^m (\pi^k x) = \pi^m x`. -/
theorem proj_proj_of_le {m k : ℕ} (hmk : m ≤ k) (x : M) : D.proj m (D.proj k x) = D.proj m x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, ← ih (D.proj (m + d + 1) x), D.proj_comp_proj (m + d) x, ih x]

/-- Diameter approximation on `D.compactSet m`: for `x ∈ D.compactSet m`,
`dist x (D.proj m x) < 1 / (m + 1 : ℝ)`. -/
theorem dist_proj_lt_of_mem_compactSet (m : ℕ) {x : M} (hx : x ∈ D.compactSet m) :
    dist x (D.proj m x) < 1 / (m + 1 : ℝ) := by
  have hlt := (D.mem_compactSet_iff_cellIndex_lt m x).mp hx
  have hbdd : Bornology.IsBounded (D.cell m (D.cellIndex m x)) :=
    (D.isCompact_compactSet m).isBounded.subset (D.cell_subset_compactSet m _ hlt)
  exact (Metric.dist_le_diam_of_mem hbdd (D.mem_cell_cellIndex m x)
    (D.proj_mem_cell_cellIndex m x)).trans_lt (D.diam_cell_lt m _ hlt)

/-- Equivalence `D.proj m x = D.tag m i ↔ x ∈ D.cell m i`. -/
@[simp, grind =] theorem proj_eq_tag_iff (m : ℕ) {x : M} {i : Fin (D.ellSucc m + 1)} :
    D.proj m x = D.tag m i ↔ x ∈ D.cell m i := by
  rw [proj_def, (D.tag_injective m).eq_iff, D.cellIndex_eq_iff m]

/-- Preimage of `{D.tag m i}` under `D.proj m` equals `D.cell m i`. -/
theorem proj_preimage_singleton_tag (m : ℕ) (i : Fin (D.ellSucc m + 1)) :
    D.proj m ⁻¹' {D.tag m i} = D.cell m i := by
  ext x
  simp

/-- Preimage of `D.cell m i` under `D.proj m` equals `D.cell m i`. -/
theorem proj_preimage_cell (m : ℕ) (i : Fin (D.ellSucc m + 1)) :
    D.proj m ⁻¹' (D.cell m i) = D.cell m i := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have heq : D.cellIndex m x = i := by
      by_contra hne
      exact (D.pairwise_disjoint_cell m hne).le_bot ⟨D.proj_mem_cell_cellIndex m x, hx⟩
    exact (D.cellIndex_eq_iff m).mp heq
  · rw [Set.mem_preimage, D.proj_eq_of_mem m hx]
    exact D.tag_mem m i

/-- Pulling back the ambient measurable space along `D.proj m` equals `D.filtration m`. -/
theorem comap_proj_eq_filtration (m : ℕ) :
    ‹MeasurableSpace M›.comap (D.proj m) = D.filtration m := by
  refine le_antisymm (D.measurable_proj_filtration m).comap_le (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨D.cell m i, D.measurableSet_cell m i, D.proj_preimage_cell m i⟩

/-- For `x ∈ Set.range (D.tag m)`, `D.proj (m + 1) x = x`. -/
theorem proj_succ_eq_self_of_mem_range_tag (m : ℕ) {x : M} (hx : x ∈ Set.range (D.tag m)) :
    D.proj (m + 1) x = x := by
  obtain ⟨j, rfl⟩ := D.range_tag_mono m hx
  exact D.proj_tag (m + 1) j

/-- The discretized probability measure `\upsilon^m = (\pi^m)_* \upsilon`. -/
def discMeasure (m : ℕ) (υ : ProbabilityMeasure M) : ProbabilityMeasure M :=
  υ.map (D.proj m)

/-- Definitional expansion of `TaggedPartitionSeq.discMeasure`. -/
theorem discMeasure_def (m : ℕ) (υ : ProbabilityMeasure M) :
    D.discMeasure m υ = υ.map (D.proj m) := rfl

/-- Underlying measure of `D.discMeasure m υ`. -/
@[simp] theorem toMeasure_discMeasure (m : ℕ) (υ : ProbabilityMeasure M) :
    (D.discMeasure m υ : Measure M) = (υ : Measure M).map (D.proj m) := rfl

/-- Evaluation of `D.discMeasure m υ` on a partition cell `D.cell m i`. -/
theorem discMeasure_cell (m : ℕ) (υ : ProbabilityMeasure M) (i : Fin (D.ellSucc m + 1)) :
    (D.discMeasure m υ : Measure M) (D.cell m i) = (υ : Measure M) (D.cell m i) := by
  rw [toMeasure_discMeasure, Measure.map_apply (D.measurable_proj m) (D.measurableSet_cell m i),
    D.proj_preimage_cell m i]

/-- Evaluation of `D.discMeasure m υ` on a tag singleton `{D.tag m i}`. -/
theorem discMeasure_singleton_tag [MeasurableSingletonClass M] (m : ℕ)
    (υ : ProbabilityMeasure M) (i : Fin (D.ellSucc m + 1)) :
    (D.discMeasure m υ : Measure M) {D.tag m i} = (υ : Measure M) (D.cell m i) := by
  rw [toMeasure_discMeasure, Measure.map_apply (D.measurable_proj m) (measurableSet_singleton _),
    D.proj_preimage_singleton_tag m i]

/-- `D.discMeasure m υ` gives full mass to `Set.range (D.tag m)`. -/
theorem discMeasure_range_tag [MeasurableSingletonClass M] (m : ℕ) (υ : ProbabilityMeasure M) :
    (D.discMeasure m υ : Measure M) (Set.range (D.tag m)) = 1 := by
  have hmeas : MeasurableSet (Set.range (D.tag m)) := (Set.finite_range _).measurableSet
  rw [toMeasure_discMeasure, Measure.map_apply (D.measurable_proj m) hmeas,
    show D.proj m ⁻¹' Set.range (D.tag m) = Set.univ by
      ext x; simp [D.proj_mem_range_tag m x], measure_univ]

/-- `D.discMeasure m υ` vanishes on `(Set.range (D.tag m))ᶜ`. -/
theorem discMeasure_range_tag_compl [MeasurableSingletonClass M] (m : ℕ)
    (υ : ProbabilityMeasure M) :
    (D.discMeasure m υ : Measure M) (Set.range (D.tag m))ᶜ = 0 := by
  have hmeas : MeasurableSet (Set.range (D.tag m)) := (Set.finite_range _).measurableSet
  exact (prob_compl_eq_zero_iff hmeas).mpr (D.discMeasure_range_tag m υ)

/-- Compatibility of discretized measures across levels:
`(D.discMeasure (m + 1) υ).map (D.proj m) = D.discMeasure m υ`. -/
@[simp] theorem discMeasure_comp_proj (m : ℕ) (υ : ProbabilityMeasure M) :
    (D.discMeasure (m + 1) υ).map (D.proj m) = D.discMeasure m υ := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_discMeasure, toMeasure_discMeasure,
    Measure.map_map (D.measurable_proj m) (D.measurable_proj (m + 1))]
  congr 1
  ext x
  exact D.proj_comp_proj m x

/-- A probability measure `υ` equals `D.discMeasure m υ` if and only if it is concentrated on
`Set.range (D.tag m)`. -/
theorem discMeasure_eq_self_iff [MeasurableSingletonClass M] (m : ℕ) (υ : ProbabilityMeasure M) :
    D.discMeasure m υ = υ ↔ (υ : Measure M) (Set.range (D.tag m)) = 1 := by
  refine ⟨fun h ↦ h ▸ D.discMeasure_range_tag m υ, fun h ↦ ?_⟩
  have hmeas : MeasurableSet (Set.range (D.tag m)) := (Set.finite_range _).measurableSet
  have hcompl : (υ : Measure M) (Set.range (D.tag m))ᶜ = 0 :=
    (prob_compl_eq_zero_iff hmeas).mpr h
  have hae : D.proj m =ᵐ[(υ : Measure M)] id := by
    change ∀ᵐ a ∂(υ : Measure M), D.proj m a = id a
    rw [ae_iff]
    have hsub : {a | D.proj m a ≠ id a} ⊆ (Set.range (D.tag m))ᶜ := by
      intro x hx hmem
      obtain ⟨i, rfl⟩ := hmem
      exact hx (D.proj_tag m i)
    exact measure_mono_null hsub hcompl
  exact ProbabilityMeasure.toMeasure_injective <| by
    rw [toMeasure_discMeasure, Measure.map_congr hae, Measure.map_id]

/-- Pushing `υ.map (D.cellIndex m)` forward along `D.tag m` recovers `D.discMeasure m υ`. -/
theorem discMeasure_map_cellIndex_map_tag (m : ℕ) (υ : ProbabilityMeasure M) :
    (υ.map (D.cellIndex m)).map (D.tag m) = D.discMeasure m υ := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, toMeasure_discMeasure,
    Measure.map_map (measurable_of_countable (D.tag m)) (D.measurable_cellIndex m)]
  rfl

/-- The discretized empirical measure `L_n^m` of `X` at level `m`. -/
def discEmpirical (m : ℕ) {Ω : Type*} (X : ℕ → Ω → M) (n : ℕ) (ω : Ω) :
    ProbabilityMeasure M :=
  empiricalMeasure (fun k ↦ D.proj m (X k ω)) n

/-- Definitional expansion of `TaggedPartitionSeq.discEmpirical`. -/
theorem discEmpirical_def (m : ℕ) {Ω : Type*} (X : ℕ → Ω → M) (n : ℕ) (ω : Ω) :
    D.discEmpirical m X n ω = empiricalMeasure (fun k ↦ D.proj m (X k ω)) n := rfl

/-- Pushing forward the empirical measure of `X` by `D.proj m` gives `D.discEmpirical m X n ω`. -/
theorem discEmpirical_eq_map_proj (m : ℕ) {Ω : Type*} (X : ℕ → Ω → M) (n : ℕ) (ω : Ω) :
    (empiricalMeasure (fun k ↦ X k ω) n).map (D.proj m) = D.discEmpirical m X n ω := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  ext s hs
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (D.measurable_proj m) hs,
    discEmpirical_def, empiricalMeasure_apply ((D.measurable_proj m) hs),
    empiricalMeasure_apply hs]
  rfl

/-- Pushing forward the cell-index empirical measure by `D.tag m` gives
`D.discEmpirical m X n ω`. -/
theorem discEmpirical_eq_map_tag (m : ℕ) {Ω : Type*} (X : ℕ → Ω → M) (n : ℕ) (ω : Ω) :
    (empiricalMeasure (fun k ↦ D.cellIndex m (X k ω)) n).map (D.tag m) =
      D.discEmpirical m X n ω := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  ext s hs
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable (D.tag m)) hs,
    discEmpirical_def, empiricalMeasure_apply ((measurable_of_countable (D.tag m)) hs),
    empiricalMeasure_apply hs]
  rfl

end CoreAPI

end TaggedPartitionSeq

/-! ### 3. Existence on Polish Borel spaces and Gaussian instantiation -/

section Existence

private structure TaggedLevel (M : Type*) [MetricSpace M] [MeasurableSpace M]
    (K B : ℕ → Set M) (m : ℕ) where
  ellSucc : ℕ
  tildeEll : ℕ
  tildeEll_le : tildeEll ≤ ellSucc + 1
  cell : Fin (ellSucc + 1) → Set M
  measurableSet_cell : ∀ i, MeasurableSet (cell i)
  pairwise_disjoint_cell : Pairwise (Disjoint on cell)
  iUnion_cell : (⋃ i, cell i) = Set.univ
  nonempty_cell : ∀ i, (cell i).Nonempty
  cell_subset_K : ∀ i : Fin (ellSucc + 1), i.1 < tildeEll → cell i ⊆ K m
  diam_cell_lt : ∀ i : Fin (ellSucc + 1), i.1 < tildeEll → Metric.diam (cell i) < 1 / (m + 1 : ℝ)
  iUnion_bad_cells : (⋃ (i : Fin (ellSucc + 1)) (_ : tildeEll ≤ i.1), cell i) = (K m)ᶜ
  measurableSet_B :
    MeasurableSet[MeasurableSpace.generateFrom (Set.range cell)] (B m)
  tag : Fin (ellSucc + 1) → M
  tag_mem : ∀ i, tag i ∈ cell i

private def buildTaggedLevelOfPieces {M Idx : Type*} [MetricSpace M] [MeasurableSpace M]
    [Fintype Idx] [Nonempty M] (K B : ℕ → Set M) (m : ℕ)
    (piece : Idx → Set M) (isGood : Idx → Bool)
    (hmeas : ∀ p, MeasurableSet (piece p))
    (hdisj : Pairwise (Disjoint on piece))
    (hunion : (⋃ p, piece p) = Set.univ)
    (hgood_K : ∀ p, isGood p = true → piece p ⊆ K m)
    (hgood_diam : ∀ p, isGood p = true → Metric.diam (piece p) < 1 / (m + 1 : ℝ))
    (hbad_K : ∀ p, isGood p = false → piece p ⊆ (K m)ᶜ)
    (hB_meas : MeasurableSet[MeasurableSpace.generateFrom (Set.range piece)] (B m))
    (tagPick : ∀ p : Idx, (piece p).Nonempty → M)
    (htagPick : ∀ p h, tagPick p h ∈ piece p) :
    { lv : TaggedLevel M K B m //
      ∀ i : Fin (lv.ellSucc + 1), ∃ p : Idx,
        lv.cell i = piece p ∧
        ∃ (hne : (piece p).Nonempty), lv.tag i = tagPick p hne } := by
  classical
  let Good := {p : Idx // isGood p = true ∧ (piece p).Nonempty}
  let Bad := {p : Idx // isGood p = false ∧ (piece p).Nonempty}
  let ng : ℕ := Fintype.card Good
  let nb : ℕ := Fintype.card Bad
  have hpos : 0 < ng + nb := by
    obtain ⟨x₀⟩ := ‹Nonempty M›
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x₀)
    cases hg : isGood p
    · exact Nat.add_pos_right _ (Fintype.card_pos_iff.mpr ⟨⟨p, hg, ⟨x₀, hp⟩⟩⟩)
    · exact Nat.add_pos_left (Fintype.card_pos_iff.mpr ⟨⟨p, hg, ⟨x₀, hp⟩⟩⟩) _
  let ellSucc : ℕ := ng + nb - 1
  have hlen : ellSucc + 1 = ng + nb := Nat.sub_add_cancel hpos
  have hsub_lt : ∀ i : Fin (ellSucc + 1), ¬ i.1 < ng → i.1 - ng < nb := fun i hi ↦ by
    have hi_lt : i.1 < ellSucc + 1 := i.isLt
    dsimp only [ellSucc] at hi_lt
    omega
  let eGood : Fin ng ≃ Good := (Fintype.equivFin Good).symm
  let eBad : Fin nb ≃ Bad := (Fintype.equivFin Bad).symm
  let pairOf : Fin (ellSucc + 1) → Idx := fun i ↦
    if h : i.1 < ng then (eGood ⟨i.1, h⟩).1 else (eBad ⟨i.1 - ng, hsub_lt i h⟩).1
  have hpair_inj : Function.Injective pairOf := by
    intro i₁ i₂ heq
    by_cases h1 : i₁.1 < ng <;> by_cases h2 : i₂.1 < ng
    · simp only [pairOf, h1, ↓reduceDIte, h2] at heq
      exact Fin.ext (congrArg (fun x : Fin ng ↦ x.1) (eGood.injective (Subtype.ext heq)))
    · have ht : isGood (pairOf i₁) = true := by
        simpa [pairOf, h1] using (eGood ⟨i₁.1, h1⟩).2.1
      have hf : isGood (pairOf i₂) = false := by
        simpa [pairOf, h2] using (eBad ⟨i₂.1 - ng, hsub_lt i₂ h2⟩).2.1
      rw [heq, hf] at ht
      simp at ht
    · have ht : isGood (pairOf i₂) = true := by
        simpa [pairOf, h2] using (eGood ⟨i₂.1, h2⟩).2.1
      have hf : isGood (pairOf i₁) = false := by
        simpa [pairOf, h1] using (eBad ⟨i₁.1 - ng, hsub_lt i₁ h1⟩).2.1
      rw [← heq, hf] at ht
      simp at ht
    · simp only [pairOf, h1, ↓reduceDIte, h2] at heq
      have hval := congrArg (fun x : Fin nb ↦ x.1) (eBad.injective (Subtype.ext heq))
      dsimp only at hval
      exact Fin.ext (by omega)
  let cell : Fin (ellSucc + 1) → Set M := fun i ↦ piece (pairOf i)
  have hcell_ne : ∀ i, (piece (pairOf i)).Nonempty := fun i ↦ by
    by_cases h : i.1 < ng
    · simpa [pairOf, h] using (eGood ⟨i.1, h⟩).2.2
    · simpa [pairOf, h] using (eBad ⟨i.1 - ng, hsub_lt i h⟩).2.2
  have hcell_mem : ∀ p : Idx, (piece p).Nonempty →
      ∃ i, pairOf i = p ∧ (isGood p = false → ng ≤ i.1) := by
    intro p hne
    cases hg : isGood p
    · let b : Bad := ⟨p, hg, hne⟩
      let k : Fin nb := eBad.symm b
      have hk_lt : ng + k.1 < ellSucc + 1 := by
        have hk : k.1 < nb := k.isLt
        dsimp only [ellSucc]
        omega
      refine ⟨⟨ng + k.1, hk_lt⟩, ?_, fun _ ↦ by dsimp only; omega⟩
      dsimp only [pairOf]
      have hnot : ¬ ng + k.1 < ng := by omega
      rw [dite_eq_right hnot]
      have hk_eq : (⟨ng + k.1 - ng, hsub_lt ⟨ng + k.1, hk_lt⟩ hnot⟩ : Fin nb) = k :=
        Fin.ext (by simp)
      rw [hk_eq]
      exact congrArg Subtype.val (eBad.apply_symm_apply b)
    · let g : Good := ⟨p, hg, hne⟩
      let k : Fin ng := eGood.symm g
      have hk_lt : k.1 < ellSucc + 1 := by
        have hk : k.1 < ng := k.isLt
        dsimp only [ellSucc]
        omega
      refine ⟨⟨k.1, hk_lt⟩, ?_, fun hgf ↦ by simp at hgf⟩
      dsimp only [pairOf]
      rw [dite_eq_left k.isLt]
      exact congrArg Subtype.val (eGood.apply_symm_apply g)
  have hcell_union : (⋃ i, cell i) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    obtain ⟨i, hi, _⟩ := hcell_mem p ⟨x, hp⟩
    exact Set.mem_iUnion.mpr ⟨i, by simpa [cell, hi] using hp⟩
  have hgood_sub : ∀ i : Fin (ellSucc + 1), i.1 < ng → cell i ⊆ K m := fun i hi ↦
    hgood_K (pairOf i) (by simpa [pairOf, hi] using (eGood ⟨i.1, hi⟩).2.1)
  have hgood_diam : ∀ i : Fin (ellSucc + 1), i.1 < ng →
      Metric.diam (cell i) < 1 / (m + 1 : ℝ) := fun i hi ↦
    hgood_diam (pairOf i) (by simpa [pairOf, hi] using (eGood ⟨i.1, hi⟩).2.1)
  have hbad_union : (⋃ (i : Fin (ellSucc + 1)) (_ : ng ≤ i.1), cell i) = (K m)ᶜ := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun i hi ↦ ?_) fun x hxK ↦ ?_
    · have hnot : ¬ i.1 < ng := by omega
      exact hbad_K (pairOf i) (by simpa [pairOf, hnot] using (eBad ⟨i.1 - ng, hsub_lt i hnot⟩).2.1)
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
      have hfalse : isGood p = false := by
        by_contra ht
        exact hxK (hgood_K p (Bool.eq_true_of_not_eq_false ht) hp)
      obtain ⟨i, hi, hge⟩ := hcell_mem p ⟨x, hp⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hge hfalse, by simpa [cell, hi] using hp⟩
  have hmeas_B : MeasurableSet[MeasurableSpace.generateFrom (Set.range cell)] (B m) := by
    have hle : MeasurableSpace.generateFrom (Set.range piece) ≤
        MeasurableSpace.generateFrom (Set.range cell) := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨p, rfl⟩
      by_cases hne : (piece p).Nonempty
      · obtain ⟨i, hi, _⟩ := hcell_mem p hne
        exact MeasurableSpace.measurableSet_generateFrom ⟨i, by simp [cell, hi]⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact @MeasurableSet.empty M (MeasurableSpace.generateFrom (Set.range cell))
    exact hle (B m) hB_meas
  let tag : Fin (ellSucc + 1) → M := fun i ↦ tagPick (pairOf i) (hcell_ne i)
  exact ⟨
    { ellSucc := ellSucc
      tildeEll := ng
      tildeEll_le := by omega
      cell := cell
      measurableSet_cell := fun i ↦ hmeas (pairOf i)
      pairwise_disjoint_cell := fun _ _ hne ↦ hdisj (fun h ↦ hne (hpair_inj h))
      iUnion_cell := hcell_union
      nonempty_cell := hcell_ne
      cell_subset_K := hgood_sub
      diam_cell_lt := hgood_diam
      iUnion_bad_cells := hbad_union
      measurableSet_B := hmeas_B
      tag := tag
      tag_mem := fun i ↦ htagPick (pairOf i) (hcell_ne i) },
    fun i ↦ ⟨pairOf i, rfl, hcell_ne i, rfl⟩⟩

private def rawTaggedLevel {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] (K B : ℕ → Set M) (hK_comp : ∀ m, IsCompact (K m))
    (hBm : ∀ m, MeasurableSet (B m)) (m : ℕ) : TaggedLevel M K B m := by
  classical
  let r : ℝ := 1 / (3 * (m + 1 : ℝ))
  have hr : 0 < r := by positivity
  have hsubcov := (hK_comp m).elim_finite_subcover (fun x : M ↦ Metric.ball x r)
    (fun _ ↦ isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  let t : Finset M := Classical.choose hsubcov
  have ht : K m ⊆ ⋃ x ∈ t, Metric.ball x r := Classical.choose_spec hsubcov
  let n₀ : ℕ := t.card
  let e₀ : Fin n₀ ≃ {x // x ∈ t} := t.equivFin.symm
  let C_ball : Fin n₀ → Set M := fun a ↦ K m ∩ Metric.ball (e₀ a).1 r
  let C : Fin n₀ → Set M := disjointed C_ball
  have hC_meas : ∀ a, MeasurableSet (C a) := fun _ ↦
    disjointedRec (p := MeasurableSet)
      (fun _ _ ht' ↦ ht'.diff ((hK_comp m).isClosed.measurableSet.inter isOpen_ball.measurableSet))
      ((hK_comp m).isClosed.measurableSet.inter isOpen_ball.measurableSet)
  have hC_disj : Pairwise (Disjoint on C) := disjoint_disjointed C_ball
  have hC_union : (⋃ a, C a) = K m := by
    rw [iUnion_disjointed]
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion.mpr ⟨e₀.symm ⟨y, hy⟩, hx, by simpa [C_ball] using hxy⟩
  have hC_sub_K : ∀ a, C a ⊆ K m := fun a ↦
    (disjointed_subset C_ball a).trans Set.inter_subset_left
  have hC_diam : ∀ a, Metric.diam (C a) < 1 / (m + 1 : ℝ) := fun a ↦ by
    have h1 : Metric.diam (C a) ≤ Metric.diam (Metric.ball (e₀ a).1 r) :=
      Metric.diam_mono ((disjointed_subset C_ball a).trans Set.inter_subset_right)
        Metric.isBounded_ball
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have h3 : 2 * r < 1 / (m + 1 : ℝ) := by
      dsimp only [r]
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) hm_pos]
      linarith
    exact (h1.trans (Metric.diam_ball hr.le)).trans_lt h3
  let RawIdx := Option (Fin n₀) × Bool
  let piece : RawIdx → Set M := fun p ↦
    (match p.1 with | some a => C a | none => (K m)ᶜ) ∩ (if p.2 then B m else (B m)ᶜ)
  have hpiece_meas : ∀ p, MeasurableSet (piece p) := fun p ↦ by
    refine MeasurableSet.inter ?_ ?_
    · cases hp : p.1 with
      | some a => exact hC_meas a
      | none => exact (hK_comp m).isClosed.measurableSet.compl
    · cases p.2 <;> [exact (hBm m).compl; exact hBm m]
  have hpiece_disj : Pairwise (Disjoint on piece) := by
    rintro ⟨o₁, b₁⟩ ⟨o₂, b₂⟩ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    by_cases ho : o₁ = o₂
    · have hb : b₁ ≠ b₂ := fun hb ↦ hne (Prod.ext ho hb)
      cases b₁ <;> cases b₂ <;> simp_all [piece]
    · cases o₁ with
      | none =>
        cases o₂ with
        | none => exact ho rfl
        | some a₂ => exact hx₁.1 (hC_sub_K a₂ hx₂.1)
      | some a₁ =>
        cases o₂ with
        | none => exact hx₂.1 (hC_sub_K a₁ hx₁.1)
        | some a₂ =>
          exact (hC_disj (fun h ↦ ho (congrArg some h))).le_bot ⟨hx₁.1, hx₂.1⟩
  have hpiece_union : (⋃ p, piece p) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hxK : x ∈ K m
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hC_union.symm ▸ hxK)
      exact Set.mem_iUnion.mpr ⟨(some a, decide (x ∈ B m)), ha, by
        by_cases hxB : x ∈ B m <;> simp [hxB]⟩
    · exact Set.mem_iUnion.mpr ⟨(none, decide (x ∈ B m)), hxK, by
        by_cases hxB : x ∈ B m <;> simp [hxB]⟩
  have hB_meas : MeasurableSet[MeasurableSpace.generateFrom (Set.range piece)] (B m) := by
    let S : Finset RawIdx := Finset.univ.filter fun p ↦ p.2 = true
    have hrep : B m = ⋃ p ∈ S, piece p := by
      refine Set.Subset.antisymm (fun x hxB ↦ ?_) (Set.iUnion₂_subset fun p hp ↦ ?_)
      · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hpiece_union.symm ▸ Set.mem_univ x)
        have htrue : p.2 = true := by
          cases hb : p.2
          · exfalso; simp only [piece, hb] at hp; exact hp.2 hxB
          · rfl
        exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩, hp⟩
      · have htrue : p.2 = true := (Finset.mem_filter.mp hp).2
        intro x hx; simp only [piece, htrue] at hx; exact hx.2
    rw [hrep]
    exact measurableSet_biUnion_finset S fun p _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩
  exact (buildTaggedLevelOfPieces K B m piece (fun p ↦ p.1.isSome) hpiece_meas hpiece_disj
    hpiece_union (fun p hp ↦ by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp
      simp only [piece, ha]
      exact Set.inter_subset_left.trans (hC_sub_K a))
    (fun p hp ↦ by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp
      have hsub : piece p ⊆ C a := by simp only [piece, ha]; exact Set.inter_subset_left
      exact (Metric.diam_mono hsub ((hK_comp m).isBounded.subset (hC_sub_K a))).trans_lt
        (hC_diam a))
    (fun p hp ↦ by
      have hnone : p.1 = none := Option.not_isSome_iff_eq_none.mp (by simp [hp])
      simp only [piece, hnone]
      exact Set.inter_subset_left)
    hB_meas (fun _ h ↦ h.some) (fun _ h ↦ h.some_mem)).1

private def refineTaggedLevel {M : Type*} [MetricSpace M] [MeasurableSpace M] [Nonempty M]
    (K B : ℕ → Set M) (hK_comp : ∀ m, IsCompact (K m)) {m : ℕ}
    (prev : TaggedLevel M K B m) (nextRaw : TaggedLevel M K B (m + 1)) :
    { next : TaggedLevel M K B (m + 1) //
      (∀ j, ∃ i, next.cell j ⊆ prev.cell i) ∧ Set.range prev.tag ⊆ Set.range next.tag } := by
  classical
  let Idx := Fin (prev.ellSucc + 1) × Fin (nextRaw.ellSucc + 1)
  let piece : Idx → Set M := fun p ↦ prev.cell p.1 ∩ nextRaw.cell p.2
  have hpiece_meas : ∀ p, MeasurableSet (piece p) := fun p ↦
    (prev.measurableSet_cell p.1).inter (nextRaw.measurableSet_cell p.2)
  have hpiece_disj : Pairwise (Disjoint on piece) := by
    intro p₁ p₂ hpne
    rcases ne_or_eq p₁.1 p₂.1 with h1 | h1
    · exact (prev.pairwise_disjoint_cell h1).mono Set.inter_subset_left Set.inter_subset_left
    · have h2 : p₁.2 ≠ p₂.2 := fun h2 ↦ hpne (Prod.ext h1 h2)
      exact (nextRaw.pairwise_disjoint_cell h2).mono Set.inter_subset_right Set.inter_subset_right
  have hpiece_union : (⋃ p, piece p) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (prev.iUnion_cell.symm ▸ Set.mem_univ x)
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (nextRaw.iUnion_cell.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨(i, r), hi, hr⟩
  have hB_meas : MeasurableSet[MeasurableSpace.generateFrom (Set.range piece)] (B (m + 1)) := by
    have hle : MeasurableSpace.generateFrom (Set.range nextRaw.cell) ≤
        MeasurableSpace.generateFrom (Set.range piece) := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨r, rfl⟩
      let S : Finset Idx := Finset.univ.filter fun p ↦ p.2 = r
      have hrep : nextRaw.cell r = ⋃ p ∈ S, piece p := by
        refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun p hp ↦ ?_)
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (prev.iUnion_cell.symm ▸ Set.mem_univ x)
          exact Set.mem_iUnion₂.mpr ⟨(i, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            hi, hx⟩
        · have hp2 : p.2 = r := (Finset.mem_filter.mp hp).2
          exact hp2 ▸ Set.inter_subset_right
      rw [hrep]
      exact measurableSet_biUnion_finset S fun p _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩
    exact hle (B (m + 1)) nextRaw.measurableSet_B
  let tagPick : ∀ p : Idx, (piece p).Nonempty → M := fun p h ↦
    if prev.tag p.1 ∈ piece p then prev.tag p.1 else h.some
  have htagPick : ∀ p h, tagPick p h ∈ piece p := fun p h ↦ by
    dsimp only [tagPick]
    split_ifs with hm
    · exact hm
    · exact h.some_mem
  obtain ⟨next, hnext⟩ := buildTaggedLevelOfPieces K B (m + 1) piece
    (fun p ↦ decide (p.2.1 < nextRaw.tildeEll)) hpiece_meas hpiece_disj hpiece_union
    (fun p hp ↦ Set.inter_subset_right.trans (nextRaw.cell_subset_K p.2 (by simpa using hp)))
    (fun p hp ↦ by
      have hlt : p.2.1 < nextRaw.tildeEll := by simpa using hp
      have hbdd : Bornology.IsBounded (nextRaw.cell p.2) :=
        (hK_comp (m + 1)).isBounded.subset (nextRaw.cell_subset_K p.2 hlt)
      exact (Metric.diam_mono Set.inter_subset_right hbdd).trans_lt (nextRaw.diam_cell_lt p.2 hlt))
    (fun p hp ↦ by
      have hge : nextRaw.tildeEll ≤ p.2.1 := by simpa using hp
      refine Set.inter_subset_right.trans ?_
      rw [← nextRaw.iUnion_bad_cells]
      intro y hy
      exact Set.mem_iUnion₂.mpr ⟨p.2, hge, hy⟩)
    hB_meas tagPick htagPick
  refine ⟨next, fun j ↦ ?_, ?_⟩
  · obtain ⟨p, hp, _⟩ := hnext j
    exact ⟨p.1, hp ▸ Set.inter_subset_left⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (next.iUnion_cell.symm ▸ Set.mem_univ (prev.tag i))
    obtain ⟨p, hp, hne, htag⟩ := hnext j
    rw [hp] at hj
    have hi_eq : p.1 = i := by
      by_contra hne_i
      exact (prev.pairwise_disjoint_cell hne_i).le_bot ⟨hj.1, prev.tag_mem i⟩
    have hmem : prev.tag p.1 ∈ piece p := hi_eq ▸ hj
    refine ⟨j, ?_⟩
    rw [htag]
    dsimp only [tagPick]
    rw [ite_eq_left hmem, hi_eq]

/-- **Existence of nested tagged Borel partitions:** for every Polish Borel metric space `M` and
probability measure `μ : ProbabilityMeasure M`, there exists a `TaggedPartitionSeq μ`. -/
theorem exists_taggedPartitionSeq {M : Type*} [MetricSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : ProbabilityMeasure M) :
    Nonempty (TaggedPartitionSeq μ) := by
  classical
  have hne : Nonempty M := μ.nonempty
  choose K hK_comp hK_meas using exists_compact_measure_compl_le μ
  obtain ⟨B, hB_basis⟩ := TopologicalSpace.exists_seq_basis M
  have hBm : ∀ m, MeasurableSet (B m) := fun m ↦
    (hB_basis.isOpen (Set.mem_range_self m)).measurableSet
  let raw : (m : ℕ) → TaggedLevel M K B m := fun m ↦ rawTaggedLevel K B hK_comp hBm m
  let build : (m : ℕ) → TaggedLevel M K B m :=
    Nat.rec (raw 0) fun m prev ↦ (refineTaggedLevel K B hK_comp prev (raw (m + 1))).1
  have href : ∀ m j, ∃ i, (build (m + 1)).cell j ⊆ (build m).cell i := fun m j ↦
    (refineTaggedLevel K B hK_comp (build m) (raw (m + 1))).2.1 j
  have htag_mono : ∀ m, Set.range (build m).tag ⊆ Set.range (build (m + 1)).tag := fun m ↦
    (refineTaggedLevel K B hK_comp (build m) (raw (m + 1))).2.2
  have hsup : (⨆ m : ℕ, MeasurableSpace.generateFrom (Set.range (build m).cell)) =
      ‹MeasurableSpace M› := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun m ↦ MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦
        hi ▸ (build m).measurableSet_cell i
    · have hgen : ‹MeasurableSpace M› = MeasurableSpace.generateFrom (Set.range B) :=
        (BorelSpace.measurable_eq (α := M)).trans hB_basis.borel_eq_generateFrom
      have hle_gen : MeasurableSpace.generateFrom (Set.range B) ≤
          ⨆ m : ℕ, MeasurableSpace.generateFrom (Set.range (build m).cell) := by
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨m, rfl⟩
        exact le_iSup (fun k ↦ MeasurableSpace.generateFrom (Set.range (build k).cell)) m
          (B m) (build m).measurableSet_B
      exact le_of_eq_of_le hgen hle_gen
  exact ⟨
    { compactSet := K
      isCompact_compactSet := hK_comp
      measure_compl_compactSet_le := hK_meas
      ellSucc := fun m ↦ (build m).ellSucc
      tildeEll := fun m ↦ (build m).tildeEll
      tildeEll_le := fun m ↦ (build m).tildeEll_le
      cell := fun m ↦ (build m).cell
      measurableSet_cell := fun m ↦ (build m).measurableSet_cell
      pairwise_disjoint_cell := fun m ↦ (build m).pairwise_disjoint_cell
      iUnion_cell := fun m ↦ (build m).iUnion_cell
      nonempty_cell := fun m ↦ (build m).nonempty_cell
      cell_subset_compactSet := fun m ↦ (build m).cell_subset_K
      diam_cell_lt := fun m ↦ (build m).diam_cell_lt
      iUnion_bad_cells := fun m ↦ (build m).iUnion_bad_cells
      refines := href
      iSup_sigma_eq := hsup
      tag := fun m ↦ (build m).tag
      tag_mem := fun m ↦ (build m).tag_mem
      range_tag_mono := htag_mono }⟩

/-- Concrete instantiation of `TaggedPartitionSeq` on `(ℝ, gaussianReal 0 1)` witnessing
non-vacuity on the canonical continuous Polish Borel space. -/
def gaussianDiscretization : TaggedPartitionSeq (gaussianReal 0 1).toProbabilityMeasure :=
  (exists_taggedPartitionSeq (gaussianReal 0 1).toProbabilityMeasure).some

end Existence

/-! ### 4. Discretized Sanov LDP and discrete relative entropy formulas -/

section DiscretizedSanov

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- When `ν` charges `(Set.range (D.tag m))ᶜ`, `sanovRate (D.discMeasure m μ) ν = ⊤`. -/
theorem sanovRate_discMeasure_eq_top_of_compl_ne_zero [MeasurableSingletonClass M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ) {ν : ProbabilityMeasure M}
    (hν : (ν : Measure M) (Set.range (D.tag m))ᶜ ≠ 0) :
    sanovRate (D.discMeasure m μ) ν = ⊤ :=
  sanovRate_of_not_ac fun hac ↦ hν (hac (D.discMeasure_range_tag_compl m μ))

/-- Exact identification of the discretized Sanov rate with the sub-`σ`-algebra relative entropy:
`sanovRate (D.discMeasure m μ) (D.discMeasure m υ) =
  klDiv ((υ : Measure M).trim (D.filtration.le m)) ((μ : Measure M).trim (D.filtration.le m))`. -/
theorem sanovRate_discMeasure_eq_klDiv_trim {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (m : ℕ) (υ : ProbabilityMeasure M) :
    sanovRate (D.discMeasure m μ) (D.discMeasure m υ) =
      klDiv ((υ : Measure M).trim (D.filtration.le m))
        ((μ : Measure M).trim (D.filtration.le m)) := by
  rw [sanovRate_def, D.toMeasure_discMeasure, D.toMeasure_discMeasure,
    klDiv_map_eq_klDiv_trim_comap (υ : Measure M) (μ : Measure M) (D.measurable_proj m)]
  exact klDiv_trim_eq_of_eq' (D.comap_proj_eq_filtration m)
    (D.measurable_proj m).comap_le (D.filtration.le m) (υ : Measure M) (μ : Measure M)

/-- **Discrete relative-entropy formula:** for any `υ` concentrated on the tag set
`Set.range (D.tag m)` and absolutely continuous with respect to `D.discMeasure m μ` on tag
singletons, `sanovRate (D.discMeasure m μ) υ` equals the finite log-ratio sum over tag points. -/
theorem sanovRate_discMeasure_eq_sum [MeasurableSingletonClass M] {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (m : ℕ) {υ : ProbabilityMeasure M}
    (hυ : (υ : Measure M) (Set.range (D.tag m)) = 1)
    (hac : ∀ i, (D.discMeasure m μ : Measure M) {D.tag m i} = 0 →
      (υ : Measure M) {D.tag m i} = 0) :
    sanovRate (D.discMeasure m μ) υ = ENNReal.ofReal
      (∑ i : Fin (D.ellSucc m + 1), (υ : Measure M).real {D.tag m i} *
        Real.log ((υ : Measure M).real {D.tag m i} /
          (D.discMeasure m μ : Measure M).real {D.tag m i})) := by
  have hυ_eq : D.discMeasure m υ = υ := (D.discMeasure_eq_self_iff m υ).mpr hυ
  have hac_cell : ∀ i, (μ : Measure M) (D.cell m i) = 0 → (υ : Measure M) (D.cell m i) = 0 := by
    intro i hμi
    have htag0 : (D.discMeasure m μ : Measure M) {D.tag m i} = 0 := by
      rwa [D.discMeasure_singleton_tag]
    have hυ0 := hac i htag0
    rwa [← hυ_eq, D.discMeasure_singleton_tag] at hυ0
  have htrim : klDiv ((υ : Measure M).trim (D.filtration.le m))
        ((μ : Measure M).trim (D.filtration.le m)) =
      ENNReal.ofReal ((∑ i : Fin (D.ellSucc m + 1),
        (υ : Measure M).real (D.cell m i) *
          Real.log ((υ : Measure M).real (D.cell m i) / (μ : Measure M).real (D.cell m i))) +
        (μ : Measure M).real Set.univ - (υ : Measure M).real Set.univ) :=
    klDiv_trim_generateFrom_partition_eq_ofReal_sum_log (D.cell m) (D.measurableSet_cell m)
      (D.pairwise_disjoint_cell m) (D.iUnion_cell m) (D.filtration.le m)
      (υ : Measure M) (μ : Measure M) hac_cell
  nth_rw 1 [← hυ_eq]
  rw [sanovRate_discMeasure_eq_klDiv_trim, htrim, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (υ : Measure M).real (D.cell m i) = (υ : Measure M).real {D.tag m i} := by
    simp only [Measure.real]
    congr 1
    rw [← D.discMeasure_singleton_tag m υ i, hυ_eq]
  have h2 : (μ : Measure M).real (D.cell m i) =
      (D.discMeasure m μ : Measure M).real {D.tag m i} := by
    simp only [Measure.real]
    congr 1
    exact (D.discMeasure_singleton_tag m μ i).symm
  rw [h1, h2]

/-- Infinite relative entropy on `Set.range (D.tag m)` when tag absolute continuity fails: if some
tag `D.tag m i` has `D.discMeasure m μ {D.tag m i} = 0` and `υ {D.tag m i} ≠ 0`, then
`sanovRate (D.discMeasure m μ) υ = ⊤`. -/
theorem sanovRate_discMeasure_eq_top_of_not_ac_tag {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (m : ℕ) {υ : ProbabilityMeasure M}
    (i : Fin (D.ellSucc m + 1)) (hμi : (D.discMeasure m μ : Measure M) {D.tag m i} = 0)
    (hυi : (υ : Measure M) {D.tag m i} ≠ 0) :
    sanovRate (D.discMeasure m μ) υ = ⊤ :=
  sanovRate_of_not_ac fun hac ↦ hυi (hac hμi)

/-- **Discretized Sanov LDP:** for any `D : TaggedPartitionSeq μ` on a Polish Borel metric space
`M` and i.i.d. observations `X : ℕ → Ω → M` with common law `μ`, the discretized empirical measures
`D.discEmpirical m X n` satisfy the full large deviation principle on `ProbabilityMeasure M` at
speed `(n + 1)⁻¹` with rate function `sanovRate (D.discMeasure m μ)`. -/
theorem hasLDP_discEmpirical [PolishSpace M] [BorelSpace M] {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → M} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure M) P)
    (m : ℕ) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ D.discEmpirical m X n ω)) (sanovRate (D.discMeasure m μ)) := by
  let Z : ℕ → Ω → Fin (D.ellSucc m + 1) := fun k ω ↦ D.cellIndex m (X k ω)
  let μFin : ProbabilityMeasure (Fin (D.ellSucc m + 1)) := μ.map (D.cellIndex m)
  have hZ_ind : iIndepFun Z P :=
    hind.comp (fun _ ↦ D.cellIndex m) (fun _ ↦ D.measurable_cellIndex m)
  have hZ_law : ∀ k, HasLaw (Z k) (μFin : Measure (Fin (D.ellSucc m + 1))) P := fun k ↦
    { aemeasurable := (D.measurable_cellIndex m).comp_aemeasurable (hX k).aemeasurable
      map_eq := by
        rw [show Z k = D.cellIndex m ∘ X k from rfl,
          ← AEMeasurable.map_map_of_aemeasurable
            (D.measurable_cellIndex m).aemeasurable (hX k).aemeasurable,
          (hX k).map_eq]
        rfl }
  have hLDP_fin := TauCeti.Probability.hasLDP_empiricalMeasure hZ_ind hZ_law
  let f : ProbabilityMeasure (Fin (D.ellSucc m + 1)) → ProbabilityMeasure M :=
    fun σ ↦ σ.map (D.tag m)
  have htag_emb : MeasurableEmbedding (D.tag m) :=
    ⟨D.tag_injective m, measurable_of_countable (D.tag m),
      fun {s} _ ↦ (Set.toFinite (D.tag m '' s)).measurableSet⟩
  have hf_inj : Function.Injective f := fun σ₁ σ₂ h ↦ ProbabilityMeasure.toMeasure_injective <| by
    ext s hs
    have h' := congrArg (fun ρ : ProbabilityMeasure M ↦ (ρ : Measure M) (D.tag m '' s)) h
    simpa only [f, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply htag_emb.measurable (htag_emb.measurableSet_image' hs),
      htag_emb.injective.preimage_image s] using h'
  have hLDP_map := hLDP_fin.map_of_injective_eq (I := sanovRate (D.discMeasure m μ))
    (isGoodRateFunction_sanovRate μFin)
    (ProbabilityMeasure.continuous_map continuous_of_discreteTopology) hf_inj
    (fun σ ↦ by
      rw [← D.discMeasure_map_cellIndex_map_tag m μ]
      exact sanovRate_map_eq_of_measurableEmbedding htag_emb μFin σ)
    (fun ν hν ↦ by
      rw [← D.discMeasure_map_cellIndex_map_tag m μ]
      exact sanovRate_map_eq_top_of_notMem_range htag_emb μFin hν)
  have hmap_eq : (fun n ↦ (P.map (fun ω ↦ empiricalMeasure (fun k ↦ Z k ω) n)).map f) =
      fun n ↦ P.map (fun ω ↦ D.discEmpirical m X n ω) := funext fun n ↦ by
    let Z' : ℕ → Ω → Fin (D.ellSucc m + 1) := fun k ↦ (hZ_law k).aemeasurable.mk (Z k)
    have hZ'_meas : Measurable fun ω ↦ empiricalMeasure (fun k ↦ Z' k ω) n :=
      measurable_empiricalMeasure n fun k _ ↦ (hZ_law k).aemeasurable.measurable_mk
    have hZ_ae : (fun ω ↦ empiricalMeasure (fun k ↦ Z' k ω) n) =ᵐ[P]
        fun ω ↦ empiricalMeasure (fun k ↦ Z k ω) n := by
      have hall : ∀ᵐ ω ∂P, ∀ k, Z' k ω = Z k ω :=
        ae_all_iff.mpr fun k ↦ (hZ_law k).aemeasurable.ae_eq_mk.symm
      filter_upwards [hall] with ω hω
      exact ProbabilityMeasure.toMeasure_injective (by simp [hω])
    have hZa : AEMeasurable (fun ω ↦ empiricalMeasure (fun k ↦ Z k ω) n) P :=
      hZ'_meas.aemeasurable.congr hZ_ae
    have hf_meas : Measurable f :=
      measurable_probabilityMeasure_map (measurable_of_countable (D.tag m))
    rw [AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hZa]
    congr 1
    ext ω : 1
    exact D.discEmpirical_eq_map_tag m X n ω
  rwa [hmap_eq] at hLDP_map

/-- Active non-vacuity witness on `(ℝ, gaussianReal 0 1)`: the discretized empirical measures of
i.i.d. standard normal coordinate projections under `gaussianDiscretization` satisfy `HasLDP` at
every discretization level `m : ℕ`. -/
theorem gaussianDiscretization_hasLDP (m : ℕ) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).map
        (fun ω ↦ gaussianDiscretization.discEmpirical m (fun k (ω' : ℕ → ℝ) ↦ ω' k) n ω))
      (sanovRate (gaussianDiscretization.discMeasure m (gaussianReal 0 1).toProbabilityMeasure)) :=
  hasLDP_discEmpirical gaussianDiscretization
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k).hasLaw) m

/-- Non-vacuity and separation witness on `gaussianDiscretization`: at every level `m : ℕ`,
`sanovRate` vanishes on `discMeasure m μ`, while a Dirac measure off the finite tag range has
infinite discretized Sanov rate `⊤`. -/
theorem gaussianDiscretization_sanovRate_witness (m : ℕ) :
    let μG := (gaussianReal 0 1).toProbabilityMeasure
    let x₀ : ℝ :=
      (Finset.univ.image (gaussianDiscretization.tag m)).sup'
        ⟨gaussianDiscretization.tag m 0,
          Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ id + 1
    sanovRate (gaussianDiscretization.discMeasure m μG)
      (gaussianDiscretization.discMeasure m μG) = 0 ∧
      sanovRate (gaussianDiscretization.discMeasure m μG)
        (Measure.dirac x₀).toProbabilityMeasure = ⊤ := by
  intro μG x₀
  refine ⟨sanovRate_self _,
    sanovRate_discMeasure_eq_top_of_compl_ne_zero gaussianDiscretization m ?_⟩
  have hx₀ : x₀ ∉ Set.range (gaussianDiscretization.tag m) := by
    rintro ⟨i, hi⟩
    have hle : gaussianDiscretization.tag m i ≤
        (Finset.univ.image (gaussianDiscretization.tag m)).sup'
          ⟨gaussianDiscretization.tag m 0,
            Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ id :=
      Finset.le_sup' id (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    dsimp only [x₀] at hi
    linarith
  simp [hx₀]

end DiscretizedSanov

end Papers.arxiv_2112_04280
