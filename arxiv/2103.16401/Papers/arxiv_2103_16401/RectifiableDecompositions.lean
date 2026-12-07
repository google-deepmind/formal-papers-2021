module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401, https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.HorizontalVerticalGraphs

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.MeasurableTangent

/-!
# Rectifiable Decompositions and Dimension Boundary Remarks

This module formalizes the rectifiable/purely-unrectifiable decompositions (`main.tex` lines
324–329) and the boundary remarks of Section 4 (`main.tex` lines 574–576) in Pertti Mattila's
*Parabolic rectifiability, tangent planes and tangent measures* (`arXiv:2103.16401v4`):

1. **Monotonicity, countable unions, and pure-unrectifiability characterizations**:
   * `ParabolicSpace.IsParabolicLipRectifiableWith.mono`, `.iUnion`, `.union`,
     `ParabolicSpace.IsLGRectifiable.mono`, `.iUnion`,
     `ParabolicSpace.IsHorizontallyLGRectifiable.iUnion`, `.isLGRectifiable`,
     `ParabolicSpace.IsVerticallyLGRectifiable.isLGRectifiable`.
   * `ParabolicSpace.isPurelyParabolicLipUnrectifiableWith_iff_forall_graph`,
     `ParabolicSpace.isPurelyLGUnrectifiable_iff_forall_graph`.
2. **Rectifiable / purely-unrectifiable decompositions (`main.tex` line 329)**:
   * `ParabolicSpace.exists_parabolicLipRectifiableWith_decomposition` and
     `ParabolicSpace.exists_lgRectifiable_decomposition`.
3. **Dimension boundary remarks (`main.tex` lines 574–576)**:
   * `ParabolicSpace.not_isHorizontallyLGRectifiable_succ_of_measure_pos`,
     `ParabolicSpace.not_isVerticallyLGRectifiable_one_of_measure_pos`,
     `ParabolicSpace.isVerticallyLGRectifiable_succ_iff`.
   * `ParabolicSpace.isLGRectifiable_iff_isHorizontallyLGRectifiable_of_subset_iUnion_translate`,
     `ParabolicSpace.isEuclideanRectifiable_of_isHorizontallyLGRectifiable`, and horizontal/
     Euclidean equivalence on countable horizontal-slice unions.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

section DecompositionsAndBoundary
variable {n m : ℕ}

private noncomputable def subspaceBasis' {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (hd : finrank ℝ U = d) : OrthonormalBasis (Fin d) ℝ U :=
  (stdOrthonormalBasis ℝ U).reindex (Fintype.equivFinOfCardEq (by simp [hd]))

private lemma isLipschitzGraphWith_subset {L : ℝ} {G H : Set (ParabolicSpace n)}
    (hG : IsLipschitzGraphWith n m L G) (hHG : H ⊆ G) : IsLipschitzGraphWith n m L H := by
  obtain ⟨V, hGV⟩ := isLipschitzGraphWith_iff.1 hG
  obtain ⟨hL, hV, A, g, hg, rfl⟩ := isLipschitzGraphOver_iff.1 hGV
  let B : Set (ParabolicSpace n) := {x ∈ A | graphMap g x ∈ H}
  have hH_eq : H = parabolicGraph B g := by
    ext p; simp only [mem_parabolicGraph]
    refine ⟨fun hp ↦ ?_, fun ⟨x, hxB, hxp⟩ ↦ ((graphMap_apply g x).trans hxp) ▸ hxB.2⟩
    obtain ⟨x, hxA, hxp⟩ := mem_parabolicGraph.1 (hHG hp)
    exact ⟨x, ⟨hxA, ((graphMap_apply g x).trans hxp).symm ▸ hp⟩, hxp⟩
  exact isLipschitzGraphWith_iff.2 ⟨V, isLipschitzGraphOver_iff.2
    ⟨hL, hV, B, g, hg.mono_set (fun _ h ↦ h.1), hH_eq⟩⟩

/-- Monotonicity of `IsParabolicLipRectifiableWith` under subsets. -/
theorem IsParabolicLipRectifiableWith.mono {L : ℝ} {E F : Set (ParabolicSpace n)}
    (hF : IsParabolicLipRectifiableWith n m L F) (hEF : E ⊆ F) :
    IsParabolicLipRectifiableWith n m L E := by
  obtain ⟨hL, S, hS_cnt, hS_graph, hS_cov⟩ := isParabolicLipRectifiableWith_iff.1 hF
  exact isParabolicLipRectifiableWith_iff.2
    ⟨hL, S, hS_cnt, hS_graph, measure_mono_null (sdiff_subset_sdiff_left hEF) hS_cov⟩

/-- Countable unions preserve `IsParabolicLipRectifiableWith` when $L > 0$. -/
theorem IsParabolicLipRectifiableWith.iUnion {ι : Type*} [Countable ι] {L : ℝ} (hL : 0 < L)
    {E : ι → Set (ParabolicSpace n)} (hE : ∀ i, IsParabolicLipRectifiableWith n m L (E i)) :
    IsParabolicLipRectifiableWith n m L (⋃ i, E i) := by
  choose S hS_cnt hS_graph hS_cov using fun i ↦ (isParabolicLipRectifiableWith_iff.1 (hE i)).2
  refine isParabolicLipRectifiableWith_iff.2 ⟨hL, ⋃ i, S i, countable_iUnion hS_cnt, ?_, ?_⟩
  · rintro G hGS; obtain ⟨i, hi⟩ := mem_iUnion.1 hGS; exact hS_graph i G hi
  · refine measure_mono_null ?_ (measure_iUnion_null hS_cov)
    rintro p ⟨hp1, hp2⟩
    obtain ⟨i, hpi⟩ := mem_iUnion.1 hp1
    exact mem_iUnion.2 ⟨i, hpi, fun h ↦ hp2 <| by
      obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 h; exact mem_sUnion.2 ⟨G, mem_iUnion.2 ⟨i, hGS⟩, hpG⟩⟩

/-- Binary unions preserve `IsParabolicLipRectifiableWith`. -/
theorem IsParabolicLipRectifiableWith.union {L : ℝ} {E₁ E₂ : Set (ParabolicSpace n)}
    (hE₁ : IsParabolicLipRectifiableWith n m L E₁)
    (hE₂ : IsParabolicLipRectifiableWith n m L E₂) :
    IsParabolicLipRectifiableWith n m L (E₁ ∪ E₂) := by
  rw [union_eq_iUnion]
  exact IsParabolicLipRectifiableWith.iUnion (isParabolicLipRectifiableWith_iff.1 hE₁).1
    (fun b ↦ Bool.rec hE₂ hE₁ b)

/-- Monotonicity of `IsLGRectifiable` under subsets. -/
theorem IsLGRectifiable.mono {E F : Set (ParabolicSpace n)} (hF : IsLGRectifiable n m F)
    (hEF : E ⊆ F) : IsLGRectifiable n m E :=
  isLGRectifiable_iff.2 fun L hL ↦ ((isLGRectifiable_iff.1 hF) L hL).mono hEF

/-- Countable unions preserve `IsLGRectifiable`. -/
theorem IsLGRectifiable.iUnion {ι : Type*} [Countable ι] {E : ι → Set (ParabolicSpace n)}
    (hE : ∀ i, IsLGRectifiable n m (E i)) : IsLGRectifiable n m (⋃ i, E i) :=
  isLGRectifiable_iff.2 fun L hL ↦ IsParabolicLipRectifiableWith.iUnion hL fun i ↦
    (isLGRectifiable_iff.1 (hE i)) L hL

/-- Countable unions preserve `IsHorizontallyLGRectifiable`. -/
theorem IsHorizontallyLGRectifiable.iUnion {ι : Type*} [Countable ι]
    {E : ι → Set (ParabolicSpace n)} (hE : ∀ i, IsHorizontallyLGRectifiable n m (E i)) :
    IsHorizontallyLGRectifiable n m (⋃ i, E i) := isHorizontallyLGRectifiable_iff.2 fun L hL ↦ by
  choose S hS_cnt hS_graph hS_cov using fun i ↦ isHorizontallyLGRectifiable_iff.1 (hE i) L hL
  refine ⟨⋃ i, S i, countable_iUnion hS_cnt, ?_, ?_⟩
  · rintro G hGS; obtain ⟨i, hi⟩ := mem_iUnion.1 hGS; exact hS_graph i G hi
  · refine measure_mono_null ?_ (measure_iUnion_null hS_cov)
    rintro p ⟨hp1, hp2⟩
    obtain ⟨i, hpi⟩ := mem_iUnion.1 hp1
    exact mem_iUnion.2 ⟨i, hpi, fun h ↦ hp2 <| by
      obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 h; exact mem_sUnion.2 ⟨G, mem_iUnion.2 ⟨i, hGS⟩, hpG⟩⟩

/-- Countable unions preserve `IsVerticallyLGRectifiable`. -/
theorem IsVerticallyLGRectifiable.iUnion {ι : Type*} [Countable ι]
    {E : ι → Set (ParabolicSpace n)} (hE : ∀ i, IsVerticallyLGRectifiable n m (E i)) :
    IsVerticallyLGRectifiable n m (⋃ i, E i) := isVerticallyLGRectifiable_iff.2 fun L hL ↦ by
  choose S hS_cnt hS_graph hS_cov using fun i ↦ isVerticallyLGRectifiable_iff.1 (hE i) L hL
  refine ⟨⋃ i, S i, countable_iUnion hS_cnt, ?_, ?_⟩
  · rintro G hGS; obtain ⟨i, hi⟩ := mem_iUnion.1 hGS; exact hS_graph i G hi
  · refine measure_mono_null ?_ (measure_iUnion_null hS_cov)
    rintro p ⟨hp1, hp2⟩
    obtain ⟨i, hpi⟩ := mem_iUnion.1 hp1
    exact mem_iUnion.2 ⟨i, hpi, fun h ↦ hp2 <| by
      obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 h; exact mem_sUnion.2 ⟨G, mem_iUnion.2 ⟨i, hGS⟩, hpG⟩⟩

/-- Horizontally LG $m$-rectifiable sets are LG $m$-rectifiable. -/
theorem IsHorizontallyLGRectifiable.isLGRectifiable {E : Set (ParabolicSpace n)}
    (hE : IsHorizontallyLGRectifiable n m E) : IsLGRectifiable n m E := isLGRectifiable_iff.2
  fun L hL ↦ by
    obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ := isHorizontallyLGRectifiable_iff.1 hE L hL
    exact isParabolicLipRectifiableWith_iff.2 ⟨hL, S, hS_cnt,
      fun G hG ↦ isLipschitzGraphWith_iff_or.2 (Or.inl (hS_graph G hG)), hS_cov⟩

/-- Vertically LG $m$-rectifiable sets are LG $m$-rectifiable. -/
theorem IsVerticallyLGRectifiable.isLGRectifiable {E : Set (ParabolicSpace n)}
    (hE : IsVerticallyLGRectifiable n m E) : IsLGRectifiable n m E := isLGRectifiable_iff.2
  fun L hL ↦ by
    obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ := isVerticallyLGRectifiable_iff.1 hE L hL
    exact isParabolicLipRectifiableWith_iff.2 ⟨hL, S, hS_cnt,
      fun G hG ↦ isLipschitzGraphWith_iff_or.2 (Or.inr (hS_graph G hG)), hS_cov⟩

/-- Characterization of purely $(m, L)$-unrectifiable sets via $(m, L)$-Lipschitz graphs
(`main.tex` line 324). -/
theorem isPurelyParabolicLipUnrectifiableWith_iff_forall_graph {L : ℝ}
    {E : Set (ParabolicSpace n)} :
    IsPurelyParabolicLipUnrectifiableWith n m L E ↔
      ∀ G : Set (ParabolicSpace n), IsLipschitzGraphWith n m L G → μH[(m : ℝ)] (E ∩ G) = 0 := by
  rw [isPurelyParabolicLipUnrectifiableWith_iff]
  refine ⟨fun hE G hG ↦ ?_, fun hE F hF ↦ ?_⟩
  · obtain ⟨V, hGV⟩ := isLipschitzGraphWith_iff.1 hG
    exact hE G (isParabolicLipRectifiableWith_iff.2 ⟨(isLipschitzGraphOver_iff.1 hGV).1, {G},
      countable_singleton G, fun _ h ↦ h ▸ hG, by simp⟩)
  · obtain ⟨_, S, hS_cnt, hS_graph, hS_cov⟩ := isParabolicLipRectifiableWith_iff.1 hF
    have hbi : μH[(m : ℝ)] (⋃ G ∈ S, E ∩ G) = 0 :=
      (measure_biUnion_null_iff hS_cnt).2 fun G hG ↦ hE G (hS_graph G hG)
    refine measure_mono_null ?_ (measure_union_null hS_cov hbi)
    rintro p ⟨hpE, hpF⟩
    by_cases hpS : p ∈ ⋃₀ S
    · obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS; exact Or.inr (mem_biUnion hGS ⟨hpE, hpG⟩)
    · exact Or.inl ⟨hpF, hpS⟩

/-- Pure $(m, L)$-unrectifiability for some $L > 0$ implies pure LG $m$-unrectifiability. -/
theorem isPurelyLGUnrectifiable_of_purelyParabolicLipUnrectifiableWith {L : ℝ} (hL : 0 < L)
    {E : Set (ParabolicSpace n)} (hE : IsPurelyParabolicLipUnrectifiableWith n m L E) :
    IsPurelyLGUnrectifiable n m E := isPurelyLGUnrectifiable_iff.2 fun F hF ↦
  isPurelyParabolicLipUnrectifiableWith_iff.1 hE F ((isLGRectifiable_iff.1 hF) L hL)

/-- Characterization of purely LG $m$-unrectifiable sets via LG $m$-rectifiable $m$-Lipschitz
graphs. Note that testing against arbitrary $m$-Lipschitz graphs without LG $m$-rectifiability
fails (for example `weierstrassGraph n`). -/
theorem isPurelyLGUnrectifiable_iff_forall_graph {E : Set (ParabolicSpace n)} :
    IsPurelyLGUnrectifiable n m E ↔
      ∀ G : Set (ParabolicSpace n), IsLipschitzGraph n m G → IsLGRectifiable n m G →
        μH[(m : ℝ)] (E ∩ G) = 0 := by
  rw [isPurelyLGUnrectifiable_iff]
  refine ⟨fun hE G _ hG_rect ↦ hE G hG_rect, fun hE F hF ↦ ?_⟩
  obtain ⟨_, S, hS_cnt, hS_graph, hS_cov⟩ :=
    isParabolicLipRectifiableWith_iff.1 ((isLGRectifiable_iff.1 hF) 1 zero_lt_one)
  have hbi : μH[(m : ℝ)] (⋃ G ∈ S, E ∩ (F ∩ G)) = 0 :=
    (measure_biUnion_null_iff hS_cnt).2 fun G hG ↦ by
      have hFG_graph : IsLipschitzGraph n m (F ∩ G) :=
        isLipschitzGraph_iff.2 ⟨1, isLipschitzGraphWith_subset (hS_graph G hG) inter_subset_right⟩
      exact hE (F ∩ G) hFG_graph (hF.mono inter_subset_left)
  refine measure_mono_null ?_ (measure_union_null hS_cov hbi)
  rintro p ⟨hpE, hpF⟩
  by_cases hpS : p ∈ ⋃₀ S
  · obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS
    exact Or.inr (mem_biUnion hGS ⟨hpE, hpF, hpG⟩)
  · exact Or.inl ⟨hpF, hpS⟩

private lemma exists_measurable_rectifiable_superset {L : ℝ} {F : Set (ParabolicSpace n)}
    (hF : IsParabolicLipRectifiableWith n m L F) :
    ∃ V : Set (ParabolicSpace n),
      MeasurableSet V ∧ IsParabolicLipRectifiableWith n m L V ∧ μH[(m : ℝ)] (F \ V) = 0 := by
  obtain ⟨hL, S, hS_cnt, hS_graph, hS_cov⟩ := isParabolicLipRectifiableWith_iff.1 hF
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp only [sUnion_empty, sdiff_empty] at hS_cov
    exact ⟨∅, MeasurableSet.empty, isParabolicLipRectifiableWith_iff.2
      ⟨hL, ∅, countable_empty, fun _ h ↦ h.elim, by simp⟩, by simpa using hS_cov⟩
  obtain ⟨G, hGS⟩ := hS_cnt.exists_eq_range hS_ne
  choose G' hGG' hG'_cl hG'_graph using fun k : ℕ ↦
    exists_isClosed_superset_of_isLipschitzGraphWith (hS_graph (G k) (hGS ▸ mem_range_self k))
  refine ⟨⋃ k, G' k, MeasurableSet.iUnion fun k ↦ (hG'_cl k).measurableSet, ?_, ?_⟩
  · refine isParabolicLipRectifiableWith_iff.2 ⟨hL, Set.range G', countable_range G', ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact hG'_graph k
    · simp [sUnion_range]
  · refine measure_mono_null (sdiff_subset_sdiff_right ?_) hS_cov
    rw [hGS, sUnion_range]; exact iUnion_mono hGG'

/-- **$(m, L)$-rectifiable decomposition (`main.tex` line 329)**: every set $E \subseteq
\mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ decomposes into a disjoint $(m, L)$-rectifiable
set $R$ and purely $(m, L)$-unrectifiable set $P$, uniquely up to $\mathcal{H}^m$-null sets. -/
theorem exists_parabolicLipRectifiableWith_decomposition {L : ℝ} (hL : 0 < L)
    {E : Set (ParabolicSpace n)} (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∃ R P : Set (ParabolicSpace n), R ∪ P = E ∧ Disjoint R P ∧
      IsParabolicLipRectifiableWith n m L R ∧ IsPurelyParabolicLipUnrectifiableWith n m L P ∧
      (NullMeasurableSet E μH[(m : ℝ)] →
        NullMeasurableSet R μH[(m : ℝ)] ∧ NullMeasurableSet P μH[(m : ℝ)]) ∧
      (∀ R' P', R' ∪ P' = E → IsParabolicLipRectifiableWith n m L R' →
        IsPurelyParabolicLipUnrectifiableWith n m L P' →
        μH[(m : ℝ)] (R \ R') = 0 ∧ μH[(m : ℝ)] (R' \ R) = 0 ∧
        μH[(m : ℝ)] (P \ P') = 0 ∧ μH[(m : ℝ)] (P' \ P) = 0) := by
  let μ : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict E
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, hE_fin.lt_top]⟩
  let B : Set (Set (ParabolicSpace n)) :=
    {U | MeasurableSet U ∧ IsParabolicLipRectifiableWith n m L U}
  have hB_emp : ∅ ∈ B := ⟨MeasurableSet.empty, isParabolicLipRectifiableWith_iff.2
    ⟨hL, ∅, countable_empty, fun _ h ↦ h.elim, by simp⟩⟩
  let M : ℝ≥0∞ := ⨆ U : B, μ U.1
  have hM_top : M ≠ ⊤ := ne_top_of_le_ne_top (measure_lt_top μ univ).ne
    (iSup_le fun _ ↦ measure_mono (subset_univ _))
  have hU_star : ∃ U ∈ B, μ U = M := by
    by_cases hM0 : M = 0
    · exact ⟨∅, hB_emp, by simp [hM0]⟩
    have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM0 hM_top
    have hex : ∀ k : ℕ, ∃ U : B,
        ENNReal.ofReal (M.toReal * (1 - 1 / ((k : ℝ) + 2))) < μ U.1 := fun k ↦ by
      refine lt_iSup_iff.1 (?_ : ENNReal.ofReal _ < M)
      conv_rhs => rw [← ENNReal.ofReal_toReal hM_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).2 (by
        have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
        nlinarith)
    choose U hU using hex
    refine ⟨⋃ k, (U k).1, ⟨MeasurableSet.iUnion fun k ↦ (U k).2.1,
      IsParabolicLipRectifiableWith.iUnion hL fun k ↦ (U k).2.2⟩, le_antisymm ?_ ?_⟩
    · exact le_iSup (fun V : B ↦ μ V.1) ⟨⋃ k, (U k).1, MeasurableSet.iUnion fun k ↦ (U k).2.1,
        IsParabolicLipRectifiableWith.iUnion hL fun k ↦ (U k).2.2⟩
    · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (M.toReal * (1 - 1 / ((k : ℝ) + 2))))
          atTop (𝓝 M) := by
        have hreal : Tendsto (fun k : ℕ ↦ M.toReal * (1 - 1 / ((k : ℝ) + 2)))
            atTop (𝓝 (M.toReal * (1 - 0))) :=
          (tendsto_const_nhds (x := M.toReal)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        simpa [ENNReal.ofReal_toReal hM_top] using ENNReal.tendsto_ofReal hreal
      exact le_of_tendsto hlim (Eventually.of_forall fun k ↦
        (hU k).le.trans (measure_mono (subset_iUnion (fun k ↦ (U k).1) k)))
  obtain ⟨U, ⟨hUm, hU_rect⟩, hUM⟩ := hU_star
  have hU_pure : IsPurelyParabolicLipUnrectifiableWith n m L (E \ U) :=
    isPurelyParabolicLipUnrectifiableWith_iff.2 fun F hF ↦ by
      obtain ⟨V, hVm, hV_rect, hFV⟩ := exists_measurable_rectifiable_superset hF
      have hle : μ (U ∪ V) ≤ μ U := hUM ▸ le_iSup (fun W : B ↦ μ W.1)
        ⟨U ∪ V, hUm.union hVm, hU_rect.union hV_rect⟩
      rw [← union_sdiff_self, measure_union disjoint_sdiff_self_right (hVm.diff hUm)] at hle
      have hVU0 : μ (V \ U) = 0 := (ENNReal.add_right_inj (measure_ne_top μ U)).1
        ((le_antisymm hle le_self_add).trans (add_zero _).symm)
      rw [Measure.restrict_apply (hVm.diff hUm)] at hVU0
      refine measure_mono_null ?_ (measure_union_null hVU0 hFV)
      rintro p ⟨hp1, hp2⟩
      by_cases hpV : p ∈ V
      · exact Or.inl ⟨⟨hpV, hp1.2⟩, hp1.1⟩
      · exact Or.inr ⟨hp2, hpV⟩
  refine ⟨E ∩ U, E \ U, inter_union_sdiff E U, disjoint_inf_sdiff, hU_rect.mono inter_subset_right,
    hU_pure, fun hEm ↦ ⟨hEm.inter hUm.nullMeasurableSet, hEm.diff hUm.nullMeasurableSet⟩,
    fun R' P' hE' hR' hP' ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine measure_mono_null ?_
      ((isPurelyParabolicLipUnrectifiableWith_iff.1 hP') ((E ∩ U) \ R')
        ((hU_rect.mono inter_subset_right).mono sdiff_subset))
    exact fun p hp ↦ ⟨(hE' ▸ hp.1.1 : p ∈ R' ∪ P').resolve_left hp.2, hp⟩
  · refine measure_mono_null ?_
      ((isPurelyParabolicLipUnrectifiableWith_iff.1 hU_pure) (R' \ (E ∩ U))
        (hR'.mono sdiff_subset))
    intro p hp
    have hpE : p ∈ E := hE' ▸ Or.inl hp.1
    exact ⟨⟨hpE, fun hpU ↦ hp.2 ⟨hpE, hpU⟩⟩, hp⟩
  · refine measure_mono_null ?_ ((isPurelyParabolicLipUnrectifiableWith_iff.1 hU_pure) R' hR')
    exact fun p hp ↦ ⟨hp.1, (hE' ▸ hp.1.1 : p ∈ R' ∪ P').resolve_right hp.2⟩
  · refine measure_mono_null ?_
      ((isPurelyParabolicLipUnrectifiableWith_iff.1 hP') (E ∩ U)
        (hU_rect.mono inter_subset_right))
    intro p hp
    have hpE : p ∈ E := hE' ▸ Or.inr hp.1
    exact ⟨hp.1, hpE, Classical.byContradiction fun hpU ↦ hp.2 ⟨hpE, hpU⟩⟩

/-- **LG $m$-rectifiable decomposition (`main.tex` line 329)**: every set $E \subseteq
\mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ decomposes into a disjoint LG $m$-rectifiable set
$R$ and purely LG $m$-unrectifiable set $P$, uniquely up to $\mathcal{H}^m$-null sets. -/
theorem exists_lgRectifiable_decomposition {E : Set (ParabolicSpace n)}
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∃ R P : Set (ParabolicSpace n), R ∪ P = E ∧ Disjoint R P ∧
      IsLGRectifiable n m R ∧ IsPurelyLGUnrectifiable n m P ∧
      (NullMeasurableSet E μH[(m : ℝ)] →
        NullMeasurableSet R μH[(m : ℝ)] ∧ NullMeasurableSet P μH[(m : ℝ)]) ∧
      (∀ R' P', R' ∪ P' = E → IsLGRectifiable n m R' → IsPurelyLGUnrectifiable n m P' →
        μH[(m : ℝ)] (R \ R') = 0 ∧ μH[(m : ℝ)] (R' \ R) = 0 ∧
        μH[(m : ℝ)] (P \ P') = 0 ∧ μH[(m : ℝ)] (P' \ P) = 0) := by
  have hstep : ∀ k : ℕ, ∃ R P : Set (ParabolicSpace n), R ∪ P = E ∧ Disjoint R P ∧
      IsParabolicLipRectifiableWith n m (1 / ((k : ℝ) + 1)) R ∧
      IsPurelyParabolicLipUnrectifiableWith n m (1 / ((k : ℝ) + 1)) P ∧
      (NullMeasurableSet E μH[(m : ℝ)] →
        NullMeasurableSet R μH[(m : ℝ)] ∧ NullMeasurableSet P μH[(m : ℝ)]) := fun k ↦ by
    obtain ⟨R, P, h1, h2, h3, h4, h5, _⟩ :=
      exists_parabolicLipRectifiableWith_decomposition
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hE_fin
    exact ⟨R, P, h1, h2, h3, h4, h5⟩
  choose Rk Pk hEPk _ hRk_rect hPk_pure hnull_k using hstep
  let R : Set (ParabolicSpace n) := E ∩ ⋂ k, Rk k
  let P : Set (ParabolicSpace n) := E \ R
  have hR_rect : IsLGRectifiable n m R := isLGRectifiable_iff.2 fun L hL ↦ by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hL
    obtain ⟨_, S, hS_cnt, hS_graph, hS_cov⟩ := isParabolicLipRectifiableWith_iff.1 (hRk_rect k)
    exact (isParabolicLipRectifiableWith_iff.2 ⟨hL, S, hS_cnt,
      fun G hG ↦ (hS_graph G hG).mono_const hk.le, hS_cov⟩).mono
      (inter_subset_right.trans (iInter_subset _ k))
  have hP_pure : IsPurelyLGUnrectifiable n m P := isPurelyLGUnrectifiable_iff.2 fun F hF ↦ by
    have hP_sub : P ⊆ ⋃ k, Pk k := fun p ⟨hpE, hpR⟩ ↦ by
      have hnot : ¬ ∀ k, p ∈ Rk k := fun h ↦ hpR ⟨hpE, mem_iInter.2 h⟩
      push Not at hnot
      obtain ⟨k, hk⟩ := hnot
      exact mem_iUnion.2 ⟨k, (hEPk k ▸ hpE).resolve_left hk⟩
    refine measure_mono_null (inter_subset_inter_left F hP_sub) ?_
    rw [iUnion_inter]
    exact measure_iUnion_null fun k ↦
      isPurelyParabolicLipUnrectifiableWith_iff.1 (hPk_pure k) F
        ((isLGRectifiable_iff.1 hF) _ (by positivity))
  have hRP_eq : R ∪ P = E := by
    ext p; simp only [mem_union]
    exact ⟨fun h ↦ h.elim (fun hp ↦ hp.1) (fun hp ↦ hp.1),
      fun hp ↦ by by_cases h : p ∈ R; exacts [Or.inl h, Or.inr ⟨hp, h⟩]⟩
  refine ⟨R, P, hRP_eq, disjoint_sdiff_self_right, hR_rect,
    hP_pure, fun hEm ↦ ?_, fun R' P' hE' hR' hP' ↦ ?_⟩
  · have hRm : NullMeasurableSet R μH[(m : ℝ)] :=
      hEm.inter (NullMeasurableSet.iInter fun k ↦ (hnull_k k hEm).1)
    exact ⟨hRm, hEm.diff hRm⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine measure_mono_null ?_
        (isPurelyLGUnrectifiable_iff.1 hP' (R \ R') (hR_rect.mono sdiff_subset))
      exact fun p hp ↦ ⟨(hE' ▸ hp.1.1 : p ∈ R' ∪ P').resolve_left hp.2, hp⟩
    · refine measure_mono_null ?_
        (isPurelyLGUnrectifiable_iff.1 hP_pure (R' \ R) (hR'.mono sdiff_subset))
      intro p hp
      have hpE : p ∈ E := hE' ▸ Or.inl hp.1
      exact ⟨⟨hpE, hp.2⟩, hp⟩
    · refine measure_mono_null ?_ (isPurelyLGUnrectifiable_iff.1 hP_pure R' hR')
      exact fun p hp ↦ ⟨hp.1, (hE' ▸ hp.1.1 : p ∈ R' ∪ P').resolve_right hp.2⟩
    · refine measure_mono_null ?_ (isPurelyLGUnrectifiable_iff.1 hP' R hR_rect)
      intro p hp
      have hpE : p ∈ E := hE' ▸ Or.inr hp.1
      exact ⟨hp.1, Classical.byContradiction fun hpR ↦ hp.2 ⟨hpE, hpR⟩⟩

/-- **Boundary remark (`main.tex` line 574)**: no set of positive $\mathcal{H}^{n+1}$-measure in
$\mathbb{P}^n$ is horizontally LG $(n + 1)$-rectifiable. -/
theorem not_isHorizontallyLGRectifiable_succ_of_measure_pos {E : Set (ParabolicSpace n)}
    (hE : μH[(n + 1 : ℝ)] E ≠ 0) : ¬ IsHorizontallyLGRectifiable n (n + 1) E := by
  intro hrect
  obtain ⟨S, _, hS_graph, hS_cov⟩ := isHorizontallyLGRectifiable_iff.1 hrect 1 zero_lt_one
  have hS_emp : S = ∅ := eq_empty_of_forall_notMem fun G hGS ↦ by
    obtain ⟨_, V, hV, _⟩ := isHorizontalLipschitzGraphWith_iff.1 (hS_graph G hGS)
    have := hV.2.1; omega
  rw [hS_emp, sUnion_empty, sdiff_empty] at hS_cov
  exact hE (by simpa only [Nat.cast_add, Nat.cast_one] using hS_cov)

/-- **Boundary remark (`main.tex` line 574)**: no set of positive $\mathcal{H}^1$-measure in
$\mathbb{P}^n$ is vertically LG $1$-rectifiable. -/
theorem not_isVerticallyLGRectifiable_one_of_measure_pos {E : Set (ParabolicSpace n)}
    (hE : μH[(1 : ℝ)] E ≠ 0) : ¬ IsVerticallyLGRectifiable n 1 E := by
  intro hrect
  obtain ⟨S, _, hS_graph, hS_cov⟩ := isVerticallyLGRectifiable_iff.1 hrect 1 zero_lt_one
  have hS_emp : S = ∅ := eq_empty_of_forall_notMem fun G hGS ↦ by
    obtain ⟨_, V, hV, _⟩ := isVerticalLipschitzGraphWith_iff.1 (hS_graph G hGS)
    have := hV.1; omega
  rw [hS_emp, sUnion_empty, sdiff_empty] at hS_cov
  exact hE (by simpa only [Nat.cast_one] using hS_cov)

/-- **Boundary remark (`main.tex` line 574)**: a set $E \subseteq \mathbb{P}^n$ is LG
$(n + 1)$-rectifiable if and only if it is vertically LG $(n + 1)$-rectifiable. -/
theorem isVerticallyLGRectifiable_succ_iff {E : Set (ParabolicSpace n)} :
    IsLGRectifiable n (n + 1) E ↔ IsVerticallyLGRectifiable n (n + 1) E := by
  refine ⟨fun h ↦ isVerticallyLGRectifiable_iff.2 fun L hL ↦ ?_,
    IsVerticallyLGRectifiable.isLGRectifiable⟩
  obtain ⟨_, S, hS_cnt, hS_graph, hS_cov⟩ :=
    isParabolicLipRectifiableWith_iff.1 ((isLGRectifiable_iff.1 h) L hL)
  refine ⟨S, hS_cnt, fun G hGS ↦ ?_, hS_cov⟩
  rcases isLipschitzGraphWith_iff_or.1 (hS_graph G hGS) with hH | hV
  · obtain ⟨_, V, hVH, _⟩ := isHorizontalLipschitzGraphWith_iff.1 hH
    have := hVH.2.1; omega
  · exact hV

private lemma isometry_translate_inlLM (t₀ : ℝ) :
    Isometry (fun x : EuclideanSpace ℝ (Fin n) ↦ inrLM n t₀ + inlLM n x) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq, show (inrLM n t₀ + inlLM n x) - (inrLM n t₀ + inlLM n y) = inlLM n (x - y) by
        ext <;> simp,
      homNorm_def, inlLM_t, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _), inlLM_x,
      dist_eq_norm]

/-- **Boundary remark (`main.tex` line 576, part 1)**: for any subset $E$ of a countable union
of vertical translates of $H = \mathbb{R}^n \times \{0\}$, LG $m$-rectifiability is equivalent
to horizontal LG $m$-rectifiability. -/
theorem isLGRectifiable_iff_isHorizontallyLGRectifiable_of_subset_iUnion_translate
    (t : ℕ → ℝ) {E : Set (ParabolicSpace n)}
    (hE : E ⊆ ⋃ i : ℕ, (fun p ↦ inrLM n (t i) + p) '' (horizontalHyperplane n : Set _)) :
    IsLGRectifiable n m E ↔ IsHorizontallyLGRectifiable n m E := by
  refine ⟨fun h ↦ isHorizontallyLGRectifiable_iff.2 fun L hL ↦ ?_, fun h ↦ h.isLGRectifiable⟩
  obtain ⟨_, S, hS_cnt, hS_graph, hS_cov⟩ :=
    isParabolicLipRectifiableWith_iff.1 ((isLGRectifiable_iff.1 h) L hL)
  let SH : Set (Set (ParabolicSpace n)) := {G ∈ S | IsHorizontalLipschitzGraphWith n m L G}
  let SV : Set (Set (ParabolicSpace n)) := {G ∈ S | IsVerticalLipschitzGraphWith n m L G}
  refine ⟨SH, hS_cnt.mono (fun _ h ↦ h.1), fun _ hG ↦ hG.2, ?_⟩
  have hvert_null : ∀ G ∈ S, IsVerticalLipschitzGraphWith n m L G →
      μH[(m : ℝ)] (E ∩ G) = 0 := fun G _ hGV ↦ by
    obtain ⟨_, V, hV, A, g, hg, rfl⟩ := isVerticalLipschitzGraphWith_iff.1 hGV
    have hV_dim : finrank ℝ (spatialSubmodule (V ⊓ horizontalHyperplane n)) = m - 2 := by
      rw [finrank_spatialSubmodule_of_le_horizontal inf_le_right,
        hV.finrank_inf_horizontalHyperplane]
    obtain ⟨b0⟩ : Nonempty
        (OrthonormalBasis (Fin (m - 2)) ℝ (spatialSubmodule (V ⊓ horizontalHyperplane n))) :=
      ⟨subspaceBasis' hV_dim⟩
    let eV : EuclideanSpace ℝ (Fin (m - 2)) →ₗ[ℝ] ParabolicSpace n :=
      (inlLM n).comp ((spatialSubmodule (V ⊓ horizontalHyperplane n)).subtype.comp
        b0.repr.symm.toLinearEquiv.toLinearMap)
    have h_iso_eV : Isometry eV := Isometry.of_dist_eq fun u v ↦ by
      rw [dist_eq, ← map_sub, homNorm_def]
      have ht0 : (eV (u - v)).t = 0 := rfl
      rw [ht0, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
      change ‖(b0.repr.symm (u - v) : EuclideanSpace ℝ (Fin n))‖ = dist u v
      rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, dist_eq_norm]
    have hG_i_null : ∀ i : ℕ, μH[(m : ℝ)]
        (((fun p ↦ inrLM n (t i) + p) '' (horizontalHyperplane n : Set _)) ∩
          parabolicGraph A g) = 0 := fun i ↦ by
      have hsub_i : ((fun p ↦ inrLM n (t i) + p) '' (horizontalHyperplane n : Set _)) ∩
          parabolicGraph A g ⊆
          (fun u ↦ graphMap g (inrLM n (t i) + eV u)) ''
            (eV ⁻¹' ((inrLM n (t i) + ·) ⁻¹' A)) := fun p ⟨hpH, hpG⟩ ↦ by
        obtain ⟨q, hqH, hqp⟩ := hpH
        obtain ⟨x, hxA, hxp⟩ := mem_parabolicGraph.1 hpG
        have hgt : (g x).t = 0 :=
          mem_horizontalHyperplane.1
            (((orthCompl_verticalAxis (n := n)) ▸ orthCompl_anti hV.2.2.1)
              ((isParabolicLipschitzGraphFun_iff.1 hg).2.1 x hxA))
        have hxt : x.t = t i := by
          have h1 := congrArg ParabolicSpace.t hxp
          have h2 := congrArg ParabolicSpace.t hqp
          rw [add_t, hgt, add_zero] at h1
          rw [add_t, inrLM_t, mem_horizontalHyperplane.1 hqH, add_zero] at h2
          linarith
        have hxin : inlLM n x.x ∈ V ⊓ horizontalHyperplane n := by
          have heq : inlLM n x.x = x - inrLM n x.t := by ext <;> simp
          exact ⟨heq ▸ V.sub_mem ((isParabolicLipschitzGraphFun_iff.1 hg).1 hxA)
            (hV.2.2.1 (inrLM_mem_verticalAxis x.t)), inlLM_mem_horizontalHyperplane x.x⟩
        let u := b0.repr ⟨x.x, hxin⟩
        have heVu : eV u = inlLM n x.x := by
          have hsub : b0.repr.symm (b0.repr ⟨x.x, hxin⟩) = ⟨x.x, hxin⟩ :=
            b0.repr.symm_apply_apply ⟨x.x, hxin⟩
          refine ParabolicSpace.ext ?_ ?_
          · exact congrArg (fun q : spatialSubmodule (V ⊓ horizontalHyperplane n) ↦
              (q : EuclideanSpace ℝ (Fin n))) hsub
          · rfl
        have hsum : inrLM n (t i) + eV u = x := by rw [heVu, ← hxt, add_comm, inlLM_add_inrLM]
        exact ⟨u, by simpa [hsum] using hxA, by dsimp only; rw [graphMap_apply, hsum, hxp]⟩
      have hlip_u : LipschitzOnWith (Real.toNNReal √(L ^ 2 + 1))
          (fun u ↦ graphMap g (inrLM n (t i) + eV u)) (eV ⁻¹' ((inrLM n (t i) + ·) ⁻¹' A)) :=
        LipschitzOnWith.of_dist_le' fun u hu v hv ↦ by
          refine (dist_graphMap_le (Or.inr hV) hg hu hv).trans ?_
          rw [dist_add_left, h_iso_eV.dist_eq]
      have hnull_dom : μH[(m : ℝ)] (eV ⁻¹' ((inrLM n (t i) + ·) ⁻¹' A)) = 0 := by
        have hm2 : 2 ≤ m := hV.1
        have hlt : ((finrank ℝ (EuclideanSpace ℝ (Fin (m - 2))) : ℕ) : ℝ) < (m : ℝ) := by
          rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : m - 2 < m)
        rw [Real.hausdorffMeasure_of_finrank_lt hlt]; rfl
      refine measure_mono_null hsub_i ?_
      have hle := hlip_u.hausdorffMeasure_image_le (Nat.cast_nonneg m)
      rw [hnull_dom, mul_zero] at hle
      exact le_antisymm hle zero_le
    refine measure_mono_null ?_ (measure_iUnion_null hG_i_null)
    rintro p ⟨hpE, hpG⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hE hpE)
    exact mem_iUnion.2 ⟨i, hi, hpG⟩
  have hSV_sub : SV ⊆ S := fun _ h ↦ h.1
  have hbi : μH[(m : ℝ)] (⋃ G ∈ SV, E ∩ G) = 0 :=
    (measure_biUnion_null_iff (hS_cnt.mono hSV_sub)).2
      fun G hG ↦ hvert_null G hG.1 hG.2
  refine measure_mono_null ?_ (measure_union_null hS_cov hbi)
  rintro p ⟨hpE, hpSH⟩
  by_cases hpS : p ∈ ⋃₀ S
  · obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS
    rcases isLipschitzGraphWith_iff_or.1 (hS_graph G hGS) with hH | hV
    · exact absurd (mem_sUnion.2 ⟨G, show G ∈ SH from ⟨hGS, hH⟩, hpG⟩) hpSH
    · exact Or.inr (mem_biUnion (show G ∈ SV from ⟨hGS, hV⟩) ⟨hpE, hpG⟩)
  · exact Or.inl ⟨hpE, hpS⟩

/-- Every horizontally LG $m$-rectifiable set is Euclidean $m$-rectifiable. -/
theorem isEuclideanRectifiable_of_isHorizontallyLGRectifiable {E : Set (ParabolicSpace n)}
    (hE : IsHorizontallyLGRectifiable n m E) : IsEuclideanRectifiable n m E := by
  obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ := isHorizontallyLGRectifiable_iff.1 hE 1 zero_lt_one
  rw [isEuclideanRectifiable_iff]
  have hsub : toEuclidean '' E ⊆ toEuclidean '' (E \ ⋃₀ S) ∪ ⋃ G ∈ S, toEuclidean '' G := by
    rintro _ ⟨p, hpE, rfl⟩
    by_cases hpS : p ∈ ⋃₀ S
    · obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS; exact Or.inr (mem_biUnion hGS ⟨p, hpG, rfl⟩)
    · exact Or.inl ⟨p, ⟨hpE, hpS⟩, rfl⟩
  refine (TauCeti.CountablyRectifiable.union ?_ ?_).mono hsub
  · refine TauCeti.CountablyRectifiable.of_null ?_
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff]
    exact euclideanHausdorff_eq_zero_of_hausdorffMeasure_eq_zero (Nat.cast_nonneg m) hS_cov
  · rw [← sUnion_image]
    refine TauCeti.CountablyRectifiable.sUnion (hS_cnt.image _) ?_
    rintro _ ⟨G, hGS, rfl⟩
    exact isEuclideanRectifiable_iff.1 (isEuclideanRectifiable_of_isHorizontalLipschitzGraph
      (isHorizontalLipschitzGraph_iff.2 ⟨1, hS_graph G hGS⟩))

/-- **Boundary remark (`main.tex` line 576, part 2)**: for any $m \ge 1$ and any subset $E$ of a
countable union of vertical translates of $H = \mathbb{R}^n \times \{0\}$, horizontal LG
$m$-rectifiability is equivalent to Euclidean $m$-rectifiability. -/
theorem isHorizontallyLGRectifiable_iff_isEuclideanRectifiable_of_subset_iUnion_translate
    (hm1 : 1 ≤ m) (t : ℕ → ℝ) {E : Set (ParabolicSpace n)}
    (hE : E ⊆ ⋃ i : ℕ, (fun p ↦ inrLM n (t i) + p) '' (horizontalHyperplane n : Set _)) :
    IsHorizontallyLGRectifiable n m E ↔ IsEuclideanRectifiable n m E := by
  refine ⟨isEuclideanRectifiable_of_isHorizontallyLGRectifiable, fun hEuc ↦ ?_⟩
  by_cases hmn : m ≤ n
  · have hE_eq : E = ⋃ i : ℕ,
        E ∩ ((fun p ↦ inrLM n (t i) + p) '' (horizontalHyperplane n : Set _)) := by
      ext p; simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hp ↦ by obtain ⟨i, hi⟩ := mem_iUnion.1 (hE hp); exact ⟨i, hp, hi⟩,
        fun ⟨_, hp, _⟩ ↦ hp⟩
    rw [hE_eq]
    refine IsHorizontallyLGRectifiable.iUnion fun i ↦
      isHorizontallyLGRectifiable_iff.2 fun L hL ↦ ?_
    let Ei := E ∩ ((fun p ↦ inrLM n (t i) + p) '' (horizontalHyperplane n : Set _))
    let ψ : EuclideanSpace ℝ (Fin n) → ParabolicSpace n := fun x ↦ inrLM n (t i) + inlLM n x
    let Fi : Set (EuclideanSpace ℝ (Fin n)) := ψ ⁻¹' Ei
    have hψ_iso := isometry_translate_inlLM (n := n) (t i)
    have hEi_eq : Ei = ψ '' Fi := by
      ext p; refine ⟨fun hp ↦ ?_, fun ⟨x, hx, hxp⟩ ↦ hxp ▸ hx⟩
      obtain ⟨q, hqH, hqp⟩ := hp.2
      dsimp only at hqp
      have hq_eq : inlLM n q.x = q := by ext <;> simp [mem_horizontalHyperplane.1 hqH]
      have hψq : ψ q.x = p := by dsimp [ψ]; rw [hq_eq, hqp]
      exact ⟨q.x, show ψ q.x ∈ Ei by rw [hψq]; exact hp, hψq⟩
    have hFi_rect : TauCeti.CountablyRectifiable m Fi := by
      let φE : EuclideanSpace ℝ (Fin n) → ParabolicEuclidean n := fun x ↦ toEuclidean (ψ x)
      have hφE_iso : Isometry φE := Isometry.of_dist_eq fun x y ↦ by
        have hdiff : φE x - φE y = toEuclidean (inlLM n (x - y)) := by
          dsimp [φE, ψ]; rw [← map_sub]; congr 1; ext <;> simp [map_sub]
        rw [dist_eq_norm, hdiff, ← Real.sqrt_sq (norm_nonneg _), norm_toEuclidean_sq, inlLM_x,
          inlLM_t, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
      have h_img : toEuclidean '' Ei = φE '' Fi := by rw [hEi_eq, ← image_comp]; rfl
      rw [← TauCeti.CountablyRectifiable.isometry_image_iff hφE_iso, ← h_img]
      exact (isEuclideanRectifiable_iff.1 hEuc).mono (image_mono inter_subset_left)
    obtain ⟨T, Q, _, _, hT_cov, hT_cone⟩ := hFi_rect.exists_measurable_cover_tangent_projection
    let s : ℝ := L / (2 * √(L ^ 2 + 1))
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := (div_lt_one (by positivity)).2 (by
      have hle_sq : L ^ 2 ≤ L ^ 2 + 1 := by linarith
      have h1 : L ≤ √(L ^ 2 + 1) := by
        conv_lhs => rw [← Real.sqrt_sq hL.le]
        exact Real.sqrt_le_sqrt hle_sq
      have h2 : 0 < √(L ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
      linarith)
    have hsL : s / √(1 - s ^ 2) ≤ L := by
      have hden : 0 < 1 - s ^ 2 := by nlinarith [hs0, hs1]
      have hsq : s ^ 2 / (1 - s ^ 2) ≤ L ^ 2 := by
        have hs2 : s ^ 2 = L ^ 2 / (4 * (L ^ 2 + 1)) := by
          dsimp [s]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [div_le_iff₀ hden, hs2]
        field_simp [(by positivity : (0 : ℝ) < 4 * (L ^ 2 + 1)).ne']
        nlinarith [sq_nonneg L, sq_nonneg (L ^ 2)]
      have hsq2 : (s / √(1 - s ^ 2)) ^ 2 ≤ L ^ 2 := by rwa [div_pow, Real.sq_sqrt hden.le]
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ s / √(1 - s ^ 2)), Real.sqrt_sq hL.le] using
        Real.sqrt_le_sqrt hsq2
    let η : ℝ := s / 3
    let ε : ℝ := s / 3
    let ProjSet : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      {A | ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ P = m ∧ A = P.starProjection}
    obtain ⟨V₀, hV₀⟩ := exists_isHorizontalPlane (n := n) (m := m) hm1 hmn
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ProjSet
    have hD_ne : D.Nonempty := by
      obtain ⟨y, hyD, _⟩ := Metric.mem_closure_iff.1
        (hD_dense ⟨(spatialSubmodule V₀).starProjection, spatialSubmodule V₀,
          by rw [finrank_spatialSubmodule_of_le_horizontal hV₀.2.2.1, hV₀.2.2.2], rfl⟩) 1 one_pos
      exact ⟨y, hyD⟩
    obtain ⟨d, hd_eq⟩ := hD_cnt.exists_eq_range hD_ne
    choose Pseq hPseq_dim hPseq_eq using fun k : ℕ ↦ (d k).2
    obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin n))
    let U (idx : ℕ × ℕ × ℕ × ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
      {y ∈ T idx.1 | ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        finrank ℝ P = m ∧ Q idx.1 y = P.starProjection ∧
        dist P.starProjection (Pseq idx.2.1).starProjection < η ∧
        ∀ z ∈ T idx.1, dist z y < 1 / ((idx.2.2.2 : ℝ) + 1) →
          Metric.infDist (z - y) (P : Set (EuclideanSpace ℝ (Fin n))) ≤ ε * dist z y} ∩
        ball (c idx.2.2.1) (1 / (2 * ((idx.2.2.2 : ℝ) + 1)))
    let S : Set (Set (ParabolicSpace n)) := Set.range (fun idx ↦ ψ '' U idx)
    refine ⟨S, countable_range _, ?_, ?_⟩
    · rintro _ ⟨idx, rfl⟩
      let V : Submodule ℝ (ParabolicSpace n) := (Pseq idx.2.1).map (inlLM n)
      have hVH : V ≤ horizontalHyperplane n := by
        rintro _ ⟨x, _, rfl⟩; exact inlLM_mem_horizontalHyperplane x
      have hspV : spatialSubmodule V = Pseq idx.2.1 := by
        ext x
        exact ⟨fun ⟨y, hy, hyx⟩ ↦
          (by simpa using congrArg ParabolicSpace.x hyx : y = x) ▸ hy,
          fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hV : IsHorizontalPlane n m V := ⟨hm1, hmn, hVH,
        by rw [← finrank_spatialSubmodule_of_le_horizontal hVH, hspV, hPseq_dim idx.2.1]⟩
      let G₀ : Set (ParabolicSpace n) := inlLM n '' U idx
      have hG₀_cone : ∀ p ∈ G₀, (G₀ \ {p}) \ parabolicCone p V s = ∅ := fun p hp ↦ by
        rw [eq_empty_iff_forall_notMem]
        rintro q ⟨⟨hq, hqp⟩, hqcone⟩
        obtain ⟨y, hy, hyp⟩ := hp; subst hyp
        obtain ⟨z, hz, hzq⟩ := hq; subst hzq
        have hyz : z ≠ y := fun h ↦ hqp (by simp [h])
        have hdist_yz : dist z y < 1 / ((idx.2.2.2 : ℝ) + 1) := by
          have h1 := mem_ball.1 hz.2; have h2 := mem_ball.1 hy.2
          rw [dist_comm] at h2
          have hhalf : 1 / (2 * ((idx.2.2.2 : ℝ) + 1)) + 1 / (2 * ((idx.2.2.2 : ℝ) + 1)) =
              1 / ((idx.2.2.2 : ℝ) + 1) := by field_simp; ring
          linarith [dist_triangle z (c idx.2.2.1) y]
        obtain ⟨P, _, _, hP_near, hP_inf⟩ := hy.1.2
        have hnorm_P : ‖(z - y) - P.starProjection (z - y)‖ ≤ ε * dist z y := by
          refine le_trans ?_ (hP_inf z hz.1.1 hdist_yz)
          rw [P.starProjection_minimal (z - y)]
          refine (Metric.le_infDist ⟨0, P.zero_mem⟩).2 fun w hw ↦ ?_
          exact (ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨w, hw⟩ : P)).trans_eq
            (dist_eq_norm (z - y) w).symm
        have hnorm_Pk : ‖(z - y) - (Pseq idx.2.1).starProjection (z - y)‖ < s * dist z y := by
          have htri := norm_add_le ((z - y) - P.starProjection (z - y))
            ((P.starProjection - (Pseq idx.2.1).starProjection) (z - y))
          have heq : ((z - y) - P.starProjection (z - y)) +
              (P.starProjection - (Pseq idx.2.1).starProjection) (z - y) =
              (z - y) - (Pseq idx.2.1).starProjection (z - y) := by
            simp only [sub_apply]; abel
          rw [heq] at htri
          have h2 : ‖(P.starProjection - (Pseq idx.2.1).starProjection) (z - y)‖ ≤
              dist P.starProjection (Pseq idx.2.1).starProjection * dist z y := by
            simpa [dist_eq_norm] using
              (P.starProjection - (Pseq idx.2.1).starProjection).le_opNorm (z - y)
          have hdist_pos : 0 < dist z y := dist_pos.2 hyz
          have h3 :
              dist P.starProjection (Pseq idx.2.1).starProjection * dist z y < η * dist z y :=
            mul_lt_mul_of_pos_right hP_near hdist_pos
          have hsum : ε * dist z y + η * dist z y < s * dist z y := by
            dsimp [ε, η]; nlinarith
          linarith
        apply hqcone
        rw [parabolicCone_def, mem_ofPred_eq]
        have hproj_eq : proj (orthCompl V) (inlLM n z - inlLM n y) =
            inlLM n ((z - y) - (Pseq idx.2.1).starProjection (z - y)) := by
          rw [proj_orthCompl_apply, proj_apply_of_le_horizontal hV.2.2.1, hspV, ← map_sub, inlLM_x]
          ext <;> simp
        have hhom1 : (proj (orthCompl V) (inlLM n z - inlLM n y)).homNorm =
            ‖(z - y) - (Pseq idx.2.1).starProjection (z - y)‖ := by
          rw [hproj_eq, homNorm_def, inlLM_x, inlLM_t, abs_zero, add_zero,
            Real.sqrt_sq (norm_nonneg _)]
        have hhom2 : (inlLM n z - inlLM n y).homNorm = dist z y := by
          rw [← dist_eq, (isometry_inlLM n).dist_eq]
        rwa [hhom1, hhom2]
      obtain ⟨_, _, A, g, hg, hG₀_eq⟩ := isLipschitzGraphOver_iff.1
        (isLipschitzGraphOver_of_subset_parabolicCone (Or.inl hV) hs0 hs1 hG₀_cone)
      let g' : ParabolicSpace n → ParabolicSpace n := fun p ↦ inrLM n (t i) + g p
      have hg' : IsParabolicLipschitzGraphFun V L A g' := by
        obtain ⟨hAV, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
        exact isParabolicLipschitzGraphFun_iff.2 ⟨hAV,
          fun p hp ↦ (orthCompl V).add_mem (((orthCompl_horizontalHyperplane (n := n)) ▸
            orthCompl_anti hV.2.2.1) (inrLM_mem_verticalAxis (t i))) (hgO p hp),
          fun p hp q hq ↦ by
            dsimp [g']; rw [dist_add_left]
            exact (hgLip p hp q hq).trans (mul_le_mul_of_nonneg_right hsL dist_nonneg)⟩
      have hG_eq : ψ '' U idx = parabolicGraph A g' := by
        have h1 : ψ '' U idx = (fun p ↦ inrLM n (t i) + p) '' G₀ := by
          dsimp [ψ, G₀]; rw [← image_comp]; rfl
        rw [h1, hG₀_eq]; ext q; simp only [mem_image, mem_parabolicGraph, g']
        exact ⟨by rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩; exact ⟨x, hxA, by abel⟩,
          by rintro ⟨x, hxA, rfl⟩; exact ⟨x + g x, ⟨x, hxA, rfl⟩, by abel⟩⟩
      exact isHorizontalLipschitzGraphWith_iff.2 ⟨hL, V, hV, A, g', hg', hG_eq⟩
    · have hcov_U : ⋃ j, T j ⊆ ⋃ idx, U idx := fun y hy ↦ by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        obtain ⟨P, hP_dim, hP_eq, hP_cone⟩ := hT_cone j y hj
        obtain ⟨r, hr_pos, hr⟩ := hP_cone ε (by positivity)
        have hcl : (⟨P.starProjection, P, hP_dim, rfl⟩ : ProjSet) ∈ closure D :=
          hD_dense ⟨P.starProjection, P, hP_dim, rfl⟩
        obtain ⟨⟨d₀, hd₀_mem⟩, hd₀D, hd₀_dist⟩ := Metric.mem_closure_iff.1 hcl η (by positivity)
        obtain ⟨k, hk⟩ := hd_eq ▸ hd₀D
        have hk_dist : dist P.starProjection (Pseq k).starProjection < η := by
          have hd_sub : dist P.starProjection d₀ < η := by rwa [Subtype.dist_eq] at hd₀_dist
          have hdk : (d k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = d₀ :=
            congrArg Subtype.val hk
          rwa [← hdk, hPseq_eq k] at hd_sub
        obtain ⟨q, hq⟩ := exists_nat_one_div_lt hr_pos
        obtain ⟨l, hl⟩ := Metric.mem_closure_range_iff.1 (hc_dense y) (1 / (2 * ((q : ℝ) + 1)))
          (by positivity)
        exact mem_iUnion.2 ⟨(j, k, l, q), ⟨⟨hj, P, hP_dim, hP_eq, hk_dist, fun z hz hdz ↦
          hr z hz (hdz.trans hq)⟩, mem_ball.2 hl⟩⟩
      have hdiff_sub : Ei \ ⋃₀ S ⊆ ψ '' (Fi \ ⋃ j, T j) := fun p ⟨hpE, hpS⟩ ↦ by
        obtain ⟨y, hyF, rfl⟩ := hEi_eq ▸ hpE
        refine ⟨y, ⟨hyF, fun hyT ↦ hpS ?_⟩, rfl⟩
        obtain ⟨idx, hidx⟩ := mem_iUnion.1 (hcov_U hyT)
        exact mem_sUnion.2 ⟨ψ '' U idx, ⟨idx, rfl⟩, y, hidx, rfl⟩
      refine measure_mono_null hdiff_sub ?_
      rw [hψ_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
      exact MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff.1 hT_cov
  · have hH_null : ∀ i : ℕ, μH[(m : ℝ)]
        ((fun p ↦ inrLM n (t i) + p) '' (horizontalHyperplane n : Set _)) = 0 := fun i ↦ by
      let ψ : EuclideanSpace ℝ (Fin n) → ParabolicSpace n := fun x ↦ inrLM n (t i) + inlLM n x
      have himg : (fun p ↦ inrLM n (t i) + p) '' (horizontalHyperplane n : Set _) = ψ '' univ := by
        ext p; refine ⟨fun ⟨q, hqH, hqp⟩ ↦ ?_, fun ⟨x, _, hxp⟩ ↦
          ⟨inlLM n x, inlLM_mem_horizontalHyperplane x, hxp⟩⟩
        dsimp only at hqp
        have hq : inlLM n q.x = q := by ext <;> simp [mem_horizontalHyperplane.1 hqH]
        exact ⟨q.x, mem_univ _, by dsimp [ψ]; rw [hq, hqp]⟩
      rw [himg, (isometry_translate_inlLM (n := n) (t i)).hausdorffMeasure_image
        (Or.inl (Nat.cast_nonneg m))]
      have hlt : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (m : ℝ) := by
        rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : n < m)
      rw [Real.hausdorffMeasure_of_finrank_lt hlt]; rfl
    exact isHorizontallyLGRectifiable_iff.2 fun L _ ↦
      ⟨∅, countable_empty, fun _ h ↦ h.elim,
        by simpa using measure_mono_null hE (measure_iUnion_null hH_null)⟩

end DecompositionsAndBoundary

end ParabolicSpace

end Papers.arxiv_2103_16401
