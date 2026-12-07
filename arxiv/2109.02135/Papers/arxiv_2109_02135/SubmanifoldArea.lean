module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Hausdorff
public import PaperLib.Geometry.MeasureTheory.TangentialCalculus

import TauCeti.MeasureTheory.Function.Coarea.Measurability
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Submanifold Area Formula and Fiber Multiplicity

This module formalizes the submanifold measure, slice-chart nullity, fiber multiplicity, and area
formula foundations of `arXiv:2109.02135` (`LMPrevised1.tex`) under
standard Lean axioms:

1. **Fiber multiplicity and slice-chart null sets**: extended-cardinality fiber multiplicity
   `Papers.«arxiv-2109.02135».fiberMultiplicity` (`#(E, y) ∈ ℝ≥0∞`), its equivalence with
   `0`-dimensional Euclidean Hausdorff measure `μHE[0] (E ∩ Φ ⁻¹' {y})` on Borel sets, and the
   slice-chart Lebesgue null condition `Papers.«arxiv-2109.02135».IsSubmanifoldSliceNull` together
   with its equivalence with `μHE[n] A = 0` on `n`-dimensional `C^r` (`1 ≤ r`) embedded
   submanifolds.
2. **Area formula on embedded submanifolds**: Borel measurability, strict countable
   `n`-rectifiability (`MeasureTheory.IsCountableLipschitzImage`), countable `n`-rectifiability
   (`TauCeti.CountablyRectifiable`), `σ`-finiteness, intrinsic subtype local finiteness, and
   closed-ambient local finiteness of `μHE[n].restrict M`, almost-everywhere Lebesgue measurability
   of `y ↦ fiberMultiplicity Φ E y`, and the `ℝ≥0∞` and real Bochner area formulas on
   `n`-dimensional `C^r` (`1 ≤ r`) embedded submanifolds of any finite-dimensional real inner
   product space `W` (covering both `EuclideanSpace ℝ (Fin d)` and `WithLp 2 (E₂ × E₂)`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2109.02135»`:

- `fiberMultiplicity`, `fiberMultiplicity_def`, `fiberMultiplicity_empty`,
  `fiberMultiplicity_mono`, `fiberMultiplicity_eq_top_iff`,
  `fiberMultiplicity_eq_ncard_of_finite`, `fiberMultiplicity_eq_hausdorffMeasure_zero`.
- `IsSubmanifoldSliceNull`, `isSubmanifoldSliceNull_def`, `isSubmanifoldSliceNull_iff`,
  `isSubmanifoldSliceNull_empty`, `isSubmanifoldSliceNull_mono`,
  `isSubmanifoldSliceNull_iff_euclideanHausdorffMeasure_eq_zero`,
  `isSubmanifoldSliceNull_iff_isChartHausdorffMeasureZero`.
- `isEmbeddedSubmanifold_measurableSet`, `isEmbeddedSubmanifold_isCountableLipschitzImage`,
  `isEmbeddedSubmanifold_countablyRectifiable`, `isEmbeddedSubmanifold_sigmaFinite_restrict`,
  `isEmbeddedSubmanifold_isLocallyFiniteMeasure_comap`,
  `isEmbeddedSubmanifold_isLocallyFiniteMeasure_restrict_of_isClosed`.
- `aemeasurable_fiberMultiplicity_submanifold`,
  `lintegral_approxTangentialJacobian_submanifold_eq_lintegral_fiberMultiplicity`,
  `lintegral_approxTangentialJacobian_euclidean_eq_lintegral_fiberMultiplicity`,
  `integral_approxTangentialJacobian_submanifold_eq_integral_fiberMultiplicity`,
  `integral_approxTangentialJacobian_euclidean_eq_integral_fiberMultiplicity`.

## Source correspondence

- `LMPrevised1.tex` (all declarations in
  `namespace Papers.«arxiv-2109.02135»`):
  - `\label{inverim}` (lines 340–344): `fiberMultiplicity`, `fiberMultiplicity_eq_top_iff`,
    `fiberMultiplicity_eq_hausdorffMeasure_zero`, `IsSubmanifoldSliceNull`,
    `isSubmanifoldSliceNull_iff_euclideanHausdorffMeasure_eq_zero`.
  - `\label{main2}` (lines 348–353): `aemeasurable_fiberMultiplicity_submanifold`,
    `lintegral_approxTangentialJacobian_submanifold_eq_lintegral_fiberMultiplicity`,
    `lintegral_approxTangentialJacobian_euclidean_eq_lintegral_fiberMultiplicity`,
    `integral_approxTangentialJacobian_submanifold_eq_integral_fiberMultiplicity`,
    `integral_approxTangentialJacobian_euclidean_eq_integral_fiberMultiplicity`.
-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function MeasureTheory Measure Metric Module Set Topology Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### Part 1: Fiber Multiplicity and Slice-Chart Submanifold Null Sets -/

section FiberMultiplicity
variable {α β : Type*}

/-- The fiber multiplicity `#(E, y)` of a subset `E ⊆ α` over a target point `y : β` under a map
`Φ : α → β`, valued in `ℝ≥0∞` as the extended cardinality of `E ∩ Φ ⁻¹' {y}` (taking the value `⊤`
precisely when `Φ x = y` for infinitely many `x ∈ E`). -/
noncomputable def fiberMultiplicity (Φ : α → β) (E : Set α) (y : β) : ℝ≥0∞ :=
  ((E ∩ Φ ⁻¹' {y}).encard : ℝ≥0∞)

/-- Definitional unfolding of `fiberMultiplicity`. -/
theorem fiberMultiplicity_def (Φ : α → β) (E : Set α) (y : β) :
    fiberMultiplicity Φ E y = ((E ∩ Φ ⁻¹' {y}).encard : ℝ≥0∞) := by rfl

/-- Over the empty domain set, `fiberMultiplicity` vanishes everywhere. -/
@[simp, grind =]
theorem fiberMultiplicity_empty (Φ : α → β) (y : β) :
    fiberMultiplicity Φ (∅ : Set α) y = 0 := by simp [fiberMultiplicity_def]

/-- Monotonicity of `fiberMultiplicity` with respect to domain inclusion. -/
theorem fiberMultiplicity_mono (Φ : α → β) {E₁ E₂ : Set α} (hE : E₁ ⊆ E₂) (y : β) :
    fiberMultiplicity Φ E₁ y ≤ fiberMultiplicity Φ E₂ y := by
  rw [fiberMultiplicity_def, fiberMultiplicity_def, ENat.toENNReal_le]
  exact Set.encard_le_encard (inter_subset_inter_left _ hE)

/-- `fiberMultiplicity Φ E y` equals `⊤` if and only if infinitely many points `x ∈ E` satisfy
`Φ x = y`. -/
@[simp, grind =]
theorem fiberMultiplicity_eq_top_iff {Φ : α → β} {E : Set α} {y : β} :
    fiberMultiplicity Φ E y = ⊤ ↔ (E ∩ Φ ⁻¹' {y}).Infinite := by
  rw [fiberMultiplicity_def, ENat.toENNReal_eq_top, Set.encard_eq_top_iff]

/-- When the restricted fiber `E ∩ Φ ⁻¹' {y}` is finite, `fiberMultiplicity Φ E y` coincides with
the natural cardinality `(E ∩ Φ ⁻¹' {y}).ncard` cast to `ℝ≥0∞`. -/
theorem fiberMultiplicity_eq_ncard_of_finite {Φ : α → β} {E : Set α} {y : β}
    (hfin : (E ∩ Φ ⁻¹' {y}).Finite) :
    fiberMultiplicity Φ E y = ((E ∩ Φ ⁻¹' {y}).ncard : ℝ≥0∞) := by
  rw [fiberMultiplicity_def, ← hfin.cast_ncard_eq, ENat.toENNReal_coe]

/-- On an extended metric Borel space `α`, whenever the fiber `E ∩ Φ ⁻¹' {y}` is Borel measurable,
`fiberMultiplicity Φ E y` equals its `0`-dimensional Euclidean Hausdorff measure
`μHE[0] (E ∩ Φ ⁻¹' {y})`. -/
theorem fiberMultiplicity_eq_hausdorffMeasure_zero [EMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] {Φ : α → β} {E : Set α} {y : β} (hm : MeasurableSet (E ∩ Φ ⁻¹' {y})) :
    fiberMultiplicity Φ E y = μHE[0] (E ∩ Φ ⁻¹' {y}) := by
  rw [Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
    Measure.count_apply hm, fiberMultiplicity_def]

end FiberMultiplicity

section SubmanifoldSliceNull

/-- Slice-chart Lebesgue measure zero condition for a subset `A` relative to `M ⊆ E`: for every
`C^r` ambient slice chart `e` flattening `M` onto `(Fin n → ℝ) × {0}`, the projected image
`Prod.fst '' (e '' (A ∩ M ∩ e.source))` has Lebesgue measure zero in `Fin n → ℝ`. -/
def IsSubmanifoldSliceNull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ∞ω) (n : ℕ) (M A : Set E) : Prop :=
  ∀ e : OpenPartialHomeomorph E ((Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)),
    TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - n) → ℝ))) M →
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)) r e e.source →
    ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)) 𝓘(ℝ, E) r e.symm e.target →
    volume (Prod.fst '' (e '' (A ∩ M ∩ e.source))) = 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definitional unfolding of `IsSubmanifoldSliceNull`. -/
theorem isSubmanifoldSliceNull_def (r : ℕ∞ω) (n : ℕ) (M A : Set E) :
    IsSubmanifoldSliceNull r n M A =
      (∀ e : OpenPartialHomeomorph E ((Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)),
        TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - n) → ℝ))) M →
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)) r e e.source →
        ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)) 𝓘(ℝ, E) r
          e.symm e.target →
        volume (Prod.fst '' (e '' (A ∩ M ∩ e.source))) = 0) := by rfl

/-- Characterization of `IsSubmanifoldSliceNull` across `C^r` ambient slice charts. -/
@[simp, grind =]
theorem isSubmanifoldSliceNull_iff {r : ℕ∞ω} {n : ℕ} {M A : Set E} :
    IsSubmanifoldSliceNull r n M A ↔
      ∀ e : OpenPartialHomeomorph E ((Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)),
        TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - n) → ℝ))) M →
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)) r e e.source →
        ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)) 𝓘(ℝ, E) r
          e.symm e.target →
        volume (Prod.fst '' (e '' (A ∩ M ∩ e.source))) = 0 := Iff.rfl

/-- The empty subset satisfies `IsSubmanifoldSliceNull`. -/
theorem isSubmanifoldSliceNull_empty (r : ℕ∞ω) (n : ℕ) (M : Set E) :
    IsSubmanifoldSliceNull r n M ∅ := fun _ _ _ _ ↦ by simp

/-- Monotonicity of `IsSubmanifoldSliceNull` in the subset `A`. -/
theorem isSubmanifoldSliceNull_mono {r : ℕ∞ω} {n : ℕ} {M A₁ A₂ : Set E}
    (h : IsSubmanifoldSliceNull r n M A₂) (hA : A₁ ⊆ A₂) :
    IsSubmanifoldSliceNull r n M A₁ := fun e hsl he hes ↦
  measure_mono_null (image_mono (image_mono (inter_subset_inter_left _
    (inter_subset_inter_left _ hA)))) (h e hsl he hes)

private lemma hausdorffMeasure_fin_real (n : ℕ) :
    (μH[(n : ℝ)] : Measure (Fin n → ℝ)) = volume := by
  have h := hausdorffMeasure_pi_real (ι := Fin n)
  rwa [Fintype.card_fin] at h

/-- For any `n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ E` of a finite-dimensional
real inner product Borel space `E` and any subset `A ⊆ M`, `A` has Lebesgue measure zero in every
`C^r` slice chart of `M` if and only if `μHE[n] A = 0`. -/
theorem isSubmanifoldSliceNull_iff_euclideanHausdorffMeasure_eq_zero [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℕ∞ω} {n : ℕ} {M A : Set E} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r n M) (hAM : A ⊆ M) :
    IsSubmanifoldSliceNull r n M A ↔ μHE[n] A = 0 := by
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
  constructor
  · intro hnull
    have hchart : ∀ y : M, ∃ e : OpenPartialHomeomorph E
        ((Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)),
        (y : E) ∈ e.source ∧
        TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - n) → ℝ))) M ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)) r e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin (Module.finrank ℝ E - n) → ℝ)) 𝓘(ℝ, E) r
          e.symm e.target :=
      fun y ↦ (isEmbeddedSubmanifold_def 𝓘(ℝ, E) r n M).mp hM |>.2 y y.2
    choose e hye hslice he hesymm using hchart
    obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun y : M ↦ (e y).source) fun y ↦ (e y).open_source
    have hA_eq : A = ⋃ y ∈ c, (A ∩ M ∩ (e y).source) := by
      ext z; simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hzA ↦ ?_, fun ⟨_, _, ⟨hzA, _⟩, _⟩ ↦ hzA⟩
      have hzU : z ∈ ⋃ y : M, (e y).source := mem_iUnion.mpr ⟨⟨z, hAM hzA⟩, hye ⟨z, hAM hzA⟩⟩
      rw [← hcov] at hzU
      obtain ⟨y, hyc, hzy⟩ := mem_iUnion₂.mp hzU
      exact ⟨y, hyc, ⟨hzA, hAM hzA⟩, hzy⟩
    rw [hA_eq, biUnion_eq_iUnion]
    have := hcc.to_subtype
    refine measure_iUnion_null fun y ↦ ?_
    let G := Fin (Module.finrank ℝ E - n) → ℝ
    let ι : (Fin n → ℝ) → (Fin n → ℝ) × G := fun u ↦ (u, 0)
    have hι_cd : ContDiff ℝ 1 ι := contDiff_id.prodMk contDiff_const
    let U₀ : Set (Fin n → ℝ) := ι ⁻¹' (e y.1).target
    have hU₀_open : IsOpen U₀ := (e y.1).open_target.preimage hι_cd.continuous
    let φ : (Fin n → ℝ) → E := (e y.1).symm ∘ ι
    have hφ_cd : ContDiffOn ℝ 1 φ U₀ :=
      ((hesymm y.1).contDiffOn.of_le hr).comp hι_cd.contDiffOn fun _ hu ↦ hu
    let S : Set (Fin n → ℝ) := Prod.fst '' ((e y.1) '' (A ∩ M ∩ (e y.1).source))
    have hS_haus : μH[(n : ℝ)] S = 0 := by
      rw [hausdorffMeasure_fin_real]
      exact isSubmanifoldSliceNull_iff.mp hnull (e y.1) (hslice y.1) (he y.1) (hesymm y.1)
    have hS_sub : S ⊆ U₀ := by
      rintro _ ⟨_, ⟨z, ⟨⟨_, hzM⟩, hzsrc⟩, rfl⟩, rfl⟩
      have hz2 : ((e y.1) z).2 = 0 := by
        simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
          ((hslice y.1).mem_iff hzsrc).mp hzM
      change (((e y.1) z).1, (0 : G)) ∈ (e y.1).target
      rw [← hz2]; exact (e y.1).map_source hzsrc
    have hsub_img : A ∩ M ∩ (e y.1).source ⊆ φ '' S := fun z ⟨⟨hzA, hzM⟩, hzsrc⟩ ↦ by
      have hz2 : ((e y.1) z).2 = 0 := by
        simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
          ((hslice y.1).mem_iff hzsrc).mp hzM
      refine ⟨((e y.1) z).1, ⟨(e y.1) z, ⟨z, ⟨⟨hzA, hzM⟩, hzsrc⟩, rfl⟩, rfl⟩, ?_⟩
      change (e y.1).symm (((e y.1) z).1, 0) = z
      rw [← hz2]; exact (e y.1).left_inv hzsrc
    exact measure_mono_null hsub_img
      (hausdorffMeasure_image_eq_zero_of_contDiffOn hU₀_open hφ_cd hS_sub hS_haus)
  · intro hA0
    rw [isSubmanifoldSliceNull_iff]
    intro e _ he _
    have hproj_cd : ContDiffOn ℝ 1 (Prod.fst ∘ e) e.source :=
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin (Module.finrank ℝ E - n) → ℝ)).contDiff
        |>.comp_contDiffOn (he.contDiffOn.of_le hr)
    have hsub_null : μH[(n : ℝ)] (A ∩ M ∩ e.source) = 0 :=
      measure_mono_null (inter_subset_left.trans inter_subset_left) hA0
    rw [← image_comp, ← hausdorffMeasure_fin_real]
    exact hausdorffMeasure_image_eq_zero_of_contDiffOn e.open_source hproj_cd inter_subset_right
      hsub_null

/-- Equivalence between `IsSubmanifoldSliceNull` and ambient
`Manifold.IsChartHausdorffMeasureZero` on an `n`-dimensional `C^r` (`1 ≤ r`) embedded
submanifold. -/
theorem isSubmanifoldSliceNull_iff_isChartHausdorffMeasureZero [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℕ∞ω} {n : ℕ} {M A : Set E} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r n M) (hAM : A ⊆ M) :
    IsSubmanifoldSliceNull r n M A ↔ IsChartHausdorffMeasureZero 𝓘(ℝ, E) n A := by
  rw [isSubmanifoldSliceNull_iff_euclideanHausdorffMeasure_eq_zero hr hM hAM,
    isChartHausdorffMeasureZero_modelSpace_iff, Measure.euclideanHausdorffMeasure_eq_zero_iff]

end SubmanifoldSliceNull

/-! ### Part 2: Submanifold Rectifiability, Measure Properties, and the Area Formula -/

section SubmanifoldMeasureAndCover

/-- Every `C^r` embedded submanifold of a real normed Borel space is Borel measurable (as a
locally closed set). -/
theorem isEmbeddedSubmanifold_measurableSet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] {r : ℕ∞ω} {n : ℕ} {M : Set W}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) : MeasurableSet M := by
  obtain ⟨U, V, hU, hV, hEq⟩ := hM.isLocallyClosed
  exact hEq ▸ hU.measurableSet.inter hV.measurableSet

private lemma euclideanHausdorffMeasure_image_closedBall_lt_top {W : Type*} [EMetricSpace W]
    [MeasurableSpace W] [BorelSpace W] {n : ℕ} (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → W} {Kφ : ℝ≥0}
    (hLip : LipschitzOnWith Kφ φ (closedBall u₀ ρ)) :
    μHE[n] (φ '' closedBall u₀ ρ) < ⊤ := by
  refine lt_of_le_of_lt (hLip.euclideanHausdorffMeasure_image_le n) ?_
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) measure_closedBall_lt_top

private lemma exists_open_slice_patch_around {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ∞ω} {n : ℕ} {M U : Set W} {Ψ : W → Y} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    {x : W} (hxM : x ∈ M) (hxU : x ∈ U) :
    ∃ (V : Set W) (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
      (φ : EuclideanSpace ℝ (Fin n) → W) (Kφ KΨ : ℝ≥0),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen B ∧ 0 < ρ ∧ B ⊆ closedBall u₀ ρ ∧
      LipschitzOnWith Kφ φ (closedBall u₀ ρ) ∧ φ '' B = M ∩ V ∧
      LipschitzOnWith KΨ Ψ (M ∩ V) ∧ (∀ z ∈ M ∩ V, z ∈ φ '' closedBall u₀ ρ) := by
  let F := EuclideanSpace ℝ (Fin n)
  let G := EuclideanSpace ℝ (Fin (Module.finrank ℝ W - n))
  have hdimF : Module.finrank ℝ F = n := finrank_euclideanSpace_fin
  have hdimFG : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ W := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact Nat.add_sub_of_le ((isEmbeddedSubmanifold_def 𝓘(ℝ, W) r n M).mp hM).1
  obtain ⟨e, hxsrc, hslice, _, hesymm⟩ :=
    (isEmbeddedSubmanifold_iff_of_finrank (I := 𝓘(ℝ, W)) hdimF hdimFG).mp hM x hxM
  let e' : OpenPartialHomeomorph W (F × G) := e.restrOpen U hU
  have hx' : x ∈ e'.source := ⟨hxsrc, hxU⟩
  have hesymm' : ContDiffOn ℝ 1 e'.symm e'.target := by
    refine (hesymm.contDiffOn.of_le hr).mono fun w hw ↦ ?_
    change w ∈ (e.restrOpen U hU).toPartialEquiv.target at hw
    rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
    exact hw.1
  let u₀ : F := (e' x).1
  have hx2 : (e' x).2 = 0 := by
    change (e x).2 = 0
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
      (hslice.mem_iff hxsrc).mp hxM
  have hu₀_tgt : (u₀, (0 : G)) ∈ e'.target := by
    change ((e' x).1, (0 : G)) ∈ e'.target
    rw [← hx2]; exact e'.map_source hx'
  let ι : F → F × G := fun u ↦ (u, 0)
  have hι_cd : ContDiff ℝ 1 ι := contDiff_id.prodMk contDiff_const
  let Ω : Set F := ι ⁻¹' e'.target
  have hΩ_open : IsOpen Ω := e'.open_target.preimage hι_cd.continuous
  let φ : F → W := e'.symm ∘ ι
  have hφ_cd : ContDiffOn ℝ 1 φ Ω := hesymm'.comp hι_cd.contDiffOn fun _ hu ↦ hu
  obtain ⟨Kφ, t₁, ht₁, hLipφ₀⟩ :=
    (hφ_cd.contDiffAt (hΩ_open.mem_nhds hu₀_tgt)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem (hΩ_open.mem_nhds hu₀_tgt) ht₁)
  obtain ⟨KΨ, s₁, hs₁, hLipΨ₀⟩ := (hΨ.contDiffAt (hU.mem_nhds hxU)).exists_lipschitzOnWith
  let V₀ : Set W := e'.source ∩ (Prod.fst ∘ e') ⁻¹' ball u₀ ρ
  have hV₀_open : IsOpen V₀ :=
    (continuous_fst.comp_continuousOn e'.continuousOn).isOpen_inter_preimage e'.open_source
      isOpen_ball
  let V : Set W := V₀ ∩ interior s₁
  have hV_open : IsOpen V := hV₀_open.inter isOpen_interior
  have hxV : x ∈ V := ⟨⟨hx', mem_ball_self hρ_pos⟩, mem_interior_iff_mem_nhds.mpr hs₁⟩
  let B : Set F := ball u₀ ρ ∩ φ ⁻¹' V
  have hB_open : IsOpen B :=
    (hφ_cd.continuousOn.mono fun u hu ↦ (hρ_sub (ball_subset_closedBall hu)).1)
      |>.isOpen_inter_preimage isOpen_ball hV_open
  have hB_sub : B ⊆ closedBall u₀ ρ := inter_subset_left.trans ball_subset_closedBall
  have hLipφ : LipschitzOnWith Kφ φ (closedBall u₀ ρ) := hLipφ₀.mono fun _ hu ↦ (hρ_sub hu).2
  have himgB : φ '' B = M ∩ V := by
    ext z; constructor
    · rintro ⟨u, ⟨hu_ball, huV⟩, rfl⟩
      have hut : (u, (0 : G)) ∈ e'.target := (hρ_sub (ball_subset_closedBall hu_ball)).1
      have hsrc : φ u ∈ e'.source := e'.map_target hut
      have hM_u : φ u ∈ M := by
        rw [hslice.mem_iff hsrc.1]
        change e' (e'.symm (u, 0)) ∈ Set.univ ×ˢ ({0} : Set G)
        rw [e'.right_inv hut]; exact ⟨mem_univ u, rfl⟩
      exact ⟨hM_u, huV⟩
    · rintro ⟨hzM, hzV⟩
      have hzsrc : z ∈ e'.source := hzV.1.1
      have hz2 : (e' z).2 = 0 := by
        change (e z).2 = 0
        simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
          (hslice.mem_iff hzsrc.1).mp hzM
      have hφz : φ (e' z).1 = z := by
        change e'.symm ((e' z).1, 0) = z
        rw [← hz2]; exact e'.left_inv hzsrc
      exact ⟨(e' z).1, ⟨hzV.1.2, by simpa only [mem_preimage, hφz] using hzV⟩, hφz⟩
  refine ⟨V, u₀, ρ, B, φ, Kφ, KΨ, hV_open, hxV, fun _ hz ↦ hz.1.1.2, hB_open, hρ_pos, hB_sub,
    hLipφ, himgB, hLipΨ₀.mono (inter_subset_right.trans (inter_subset_right.trans interior_subset)),
    fun z hz ↦ image_mono hB_sub (himgB.symm ▸ hz)⟩

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Every `n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ W` of a finite-dimensional real
inner product space is strictly countably `n`-rectifiable
(`MeasureTheory.IsCountableLipschitzImage n M`). -/
theorem isEmbeddedSubmanifold_isCountableLipschitzImage {r : ℕ∞ω} {n : ℕ} {M : Set W}
    (hr : 1 ≤ r) (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) :
    IsCountableLipschitzImage n M := by
  have hloc : ∀ x : M, ∃ (V : Set W) (B : Set (EuclideanSpace ℝ (Fin n)))
      (φ : EuclideanSpace ℝ (Fin n) → W) (Kφ : ℝ≥0),
      IsOpen V ∧ (x : W) ∈ V ∧ LipschitzOnWith Kφ φ B ∧ φ '' B = M ∩ V := fun x ↦ by
    obtain ⟨V, _, _, B, φ, Kφ, _, hVo, hxV, _, _, _, hBsub, hLipφ, himg, _, _⟩ :=
      exists_open_slice_patch_around hr hM isOpen_univ (contDiffOn_const (c := (0 : ℝ))) x.2
        (mem_univ x.1)
    exact ⟨V, B, φ, Kφ, hVo, hxV, hLipφ.mono hBsub, himg⟩
  choose V B φ Kφ hVo hxV hLipφ himg using hloc
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hM_eq : M = ⋃ x ∈ c, M ∩ V x := by
    ext z; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun hzM ↦ ?_, fun ⟨_, _, hzM, _⟩ ↦ hzM⟩
    have hzU : z ∈ ⋃ x : M, V x := mem_iUnion.mpr ⟨⟨z, hzM⟩, hxV ⟨z, hzM⟩⟩
    rw [← hcov] at hzU
    obtain ⟨x, hxc, hzx⟩ := mem_iUnion₂.mp hzU
    exact ⟨x, hxc, hzM, hzx⟩
  rw [hM_eq, biUnion_eq_iUnion]
  have := hcc.to_subtype
  exact IsCountableLipschitzImage.iUnion fun x ↦
    himg x.1 ▸ IsCountableLipschitzImage.of_lipschitzOnWith (hLipφ x.1)

/-- Every `n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ W` of a finite-dimensional real
inner product Borel space is countably `n`-rectifiable (`TauCeti.CountablyRectifiable n M`). -/
theorem isEmbeddedSubmanifold_countablyRectifiable [MeasurableSpace W] [BorelSpace W] {r : ℕ∞ω}
    {n : ℕ} {M : Set W} (hr : 1 ≤ r) (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) :
    TauCeti.CountablyRectifiable n M :=
  (isEmbeddedSubmanifold_isCountableLipschitzImage hr hM).countablyRectifiable

/-- For any `n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ W`, the restricted `n`-volume
measure `μHE[n].restrict M` is `σ`-finite. -/
theorem isEmbeddedSubmanifold_sigmaFinite_restrict [MeasurableSpace W]
    [BorelSpace W] {r : ℕ∞ω} {n : ℕ} {M : Set W} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) :
    SigmaFinite (μHE[n].restrict M) := by
  have hloc : ∀ x : M, ∃ (V : Set W) (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
      (φ : EuclideanSpace ℝ (Fin n) → W) (Kφ : ℝ≥0),
      IsOpen V ∧ (x : W) ∈ V ∧ LipschitzOnWith Kφ φ (closedBall u₀ ρ) ∧
      M ∩ V ⊆ φ '' closedBall u₀ ρ := fun x ↦ by
    obtain ⟨V, u₀, ρ, _, φ, Kφ, _, hVo, hxV, _, _, _, _, hLipφ, _, _, hsub⟩ :=
      exists_open_slice_patch_around hr hM isOpen_univ (contDiffOn_const (c := (0 : ℝ))) x.2
        (mem_univ x.1)
    exact ⟨V, u₀, ρ, φ, Kφ, hVo, hxV, hLipφ, hsub⟩
  choose V u₀ ρ φ Kφ hVo hxV hLipφ hsub using hloc
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  rcases c.eq_empty_or_nonempty with rfl | hne
  · have hM_empty : M = ∅ := eq_empty_iff_forall_notMem.mpr fun z hzM ↦ by
      have hzU : z ∈ ⋃ x : M, V x := mem_iUnion.mpr ⟨⟨z, hzM⟩, hxV ⟨z, hzM⟩⟩
      rw [← hcov] at hzU; simp at hzU
    rw [hM_empty, Measure.restrict_empty]; infer_instance
  · obtain ⟨f, rfl⟩ := hcc.exists_eq_range hne
    refine ⟨⟨⟨fun i ↦ if i = 0 then Mᶜ ∪ V (f 0) else V (f i), fun _ ↦ trivial, fun i ↦ ?_, ?_⟩⟩⟩
    · have hfin (j : ℕ) : (μHE[n].restrict M) (V (f j)) < ⊤ := by
        rw [Measure.restrict_apply (hVo (f j)).measurableSet, inter_comm]
        exact lt_of_le_of_lt (measure_mono (hsub (f j)))
          (euclideanHausdorffMeasure_image_closedBall_lt_top (u₀ (f j)) (ρ (f j)) (hLipφ (f j)))
      split_ifs with hi
      · rw [measure_union_lt_top_iff]
        refine ⟨?_, hfin 0⟩
        rw [Measure.restrict_apply (isEmbeddedSubmanifold_measurableSet hM).compl,
          compl_inter_self, measure_empty]
        exact ENNReal.zero_lt_top
      · exact hfin i
    · ext z; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hzM : z ∈ M
      · have hzU : z ∈ ⋃ x : M, V x := mem_iUnion.mpr ⟨⟨z, hzM⟩, hxV ⟨z, hzM⟩⟩
        rw [← hcov, biUnion_range] at hzU
        obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
        rcases eq_or_ne i 0 with rfl | hi0
        · exact ⟨0, by simp [hzi]⟩
        · exact ⟨i, by simp [hi0, hzi]⟩
      · exact ⟨0, by simp [hzM]⟩

end SubmanifoldMeasureAndCover

/-- For any `n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ W` of a real normed Borel
space, the intrinsic `n`-volume measure `Measure.comap (Subtype.val : M → W) μHE[n]` on `↥M` is
locally finite. -/
theorem isEmbeddedSubmanifold_isLocallyFiniteMeasure_comap
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    {r : ℕ∞ω} {n : ℕ} {M : Set W} (hr : 1 ≤ r) (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) :
    IsLocallyFiniteMeasure (Measure.comap (Subtype.val : M → W) μHE[n]) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨V, u₀, ρ, _, φ, Kφ, _, hVo, hxV, _, _, _, _, hLipφ, _, _, hsub⟩ :=
    exists_open_slice_patch_around hr hM isOpen_univ (contDiffOn_const (c := (0 : ℝ))) x.2
      (mem_univ x.1)
  have hVs_open : IsOpen ((Subtype.val : M → W) ⁻¹' V) := hVo.preimage continuous_subtype_val
  refine ⟨Subtype.val ⁻¹' V, hVs_open.mem_nhds hxV, ?_⟩
  rw [Measure.comap_apply _ Subtype.coe_injective
    (fun t ht ↦
      (MeasurableEmbedding.subtype_coe (isEmbeddedSubmanifold_measurableSet hM)).measurableSet_image
        |>.mpr ht) _
    hVs_open.measurableSet, Subtype.image_preimage_coe]
  exact lt_of_le_of_lt (measure_mono hsub)
    (euclideanHausdorffMeasure_image_closedBall_lt_top u₀ ρ hLipφ)

/-- When an `n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ W` is closed in a real normed
Borel space `W`, the restricted submanifold measure `μHE[n].restrict M` is locally finite on `W`. -/
theorem isEmbeddedSubmanifold_isLocallyFiniteMeasure_restrict_of_isClosed
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    {r : ℕ∞ω} {n : ℕ} {M : Set W} (hr : 1 ≤ r) (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M)
    (hcl : IsClosed M) :
    IsLocallyFiniteMeasure (μHE[n].restrict M) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hxM : x ∈ M
  · obtain ⟨V, u₀, ρ, _, φ, Kφ, _, hVo, hxV, _, _, _, _, hLipφ, _, _, hsub⟩ :=
      exists_open_slice_patch_around hr hM isOpen_univ (contDiffOn_const (c := (0 : ℝ))) hxM
        (mem_univ x)
    refine ⟨V, hVo.mem_nhds hxV, ?_⟩
    rw [Measure.restrict_apply hVo.measurableSet, inter_comm]
    exact lt_of_le_of_lt (measure_mono hsub)
      (euclideanHausdorffMeasure_image_closedBall_lt_top u₀ ρ hLipφ)
  · refine ⟨Mᶜ, hcl.isOpen_compl.mem_nhds hxM, ?_⟩
    rw [Measure.restrict_apply hcl.isOpen_compl.measurableSet, compl_inter_self, measure_empty]
    exact ENNReal.zero_lt_top

section OpenTangentialCongruence

private lemma inter_open_closedBall_eventuallyEq {W : Type*} [PseudoMetricSpace W] {M V : Set W}
    (hV : IsOpen V) {x : W} (hxV : x ∈ V) :
    (fun r : ℝ ↦ (M ∩ V) ∩ closedBall x r) =ᶠ[𝓝[>] 0] fun r : ℝ ↦ M ∩ closedBall x r := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x hxV
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨_, hrδ⟩
  ext z; simp only [mem_inter_iff]
  exact ⟨fun ⟨⟨hzM, _⟩, hzB⟩ ↦ ⟨hzM, hzB⟩,
    fun ⟨hzM, hzB⟩ ↦ ⟨⟨hzM, hball ((mem_closedBall.mp hzB).trans_lt hrδ)⟩, hzB⟩⟩

variable {W Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private lemma isApproximateTangentPlaneAt_inter_isOpen_iff {n : ℕ} {M V : Set W} (hV : IsOpen V)
    {x : W} (hxV : x ∈ V) {P : Submodule ℝ W} :
    IsApproximateTangentPlaneAt n (M ∩ V) x P ↔ IsApproximateTangentPlaneAt n M x P := by
  rw [isApproximateTangentPlaneAt_iff, isApproximateTangentPlaneAt_iff]
  have hev := inter_open_closedBall_eventuallyEq (M := M) hV hxV
  have h1 : limsup (fun r ↦ μHE[n] ((M ∩ V) ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)) (𝓝[>] 0) =
      limsup (fun r ↦ μHE[n] (M ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)) (𝓝[>] 0) :=
    Filter.limsup_congr (hev.mono fun r hr ↦ by dsimp only at hr ⊢; rw [hr])
  refine and_congr_right fun _ ↦ and_congr (by rw [h1]) (forall₂_congr fun ε _ ↦ ?_)
  refine tendsto_congr' (hev.mono fun r hr ↦ ?_)
  dsimp only at hr ⊢
  refine congrArg (μHE[n] · / volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)) ?_
  ext z; simp only [mem_ofPred_eq]; rw [hr]

private lemma approxTangentPlane_inter_isOpen {n : ℕ} {M V : Set W} (hV : IsOpen V) {x : W}
    (hxV : x ∈ V) :
    approxTangentPlane n (M ∩ V) x = approxTangentPlane n M x := by
  classical
  have hiff : ∀ P : Submodule ℝ W,
      IsApproximateTangentPlaneAt n (M ∩ V) x P ↔ IsApproximateTangentPlaneAt n M x P :=
    fun _ ↦ isApproximateTangentPlaneAt_inter_isOpen_iff hV hxV
  by_cases hex : ∃! P : Submodule ℝ W, IsApproximateTangentPlaneAt n M x P
  · obtain ⟨P₀, hP₀, huniq⟩ := hex
    have hex' : ∃! P : Submodule ℝ W, IsApproximateTangentPlaneAt n (M ∩ V) x P :=
      ⟨P₀, (hiff P₀).mpr hP₀, fun Q hQ ↦ huniq Q ((hiff Q).mp hQ)⟩
    rw [approxTangentPlane_eq_of_existsUnique hex' ((hiff P₀).mpr hP₀),
      approxTangentPlane_eq_of_existsUnique ⟨P₀, hP₀, huniq⟩ hP₀]
  · have hex' : ¬ ∃! P : Submodule ℝ W, IsApproximateTangentPlaneAt n (M ∩ V) x P :=
      fun ⟨P₀, hP₀, huniq⟩ ↦ hex ⟨P₀, (hiff P₀).mp hP₀, fun Q hQ ↦ huniq Q ((hiff Q).mpr hQ)⟩
    rw [approxTangentPlane_eq_bot_of_not_existsUnique hex',
      approxTangentPlane_eq_bot_of_not_existsUnique hex]

private lemma isApproxTangentialFDerivAt_inter_isOpen_iff [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {f : W → Y} {M V : Set W} (hV : IsOpen V) {L : W →L[ℝ] Y} {x : W} (hxV : x ∈ V) :
    IsApproxTangentialFDerivAt n f (M ∩ V) L x ↔ IsApproxTangentialFDerivAt n f M L x := by
  rw [isApproxTangentialFDerivAt_iff, isApproxTangentialFDerivAt_iff]
  have hev := inter_open_closedBall_eventuallyEq (M := M) hV hxV
  refine exists_congr fun P ↦ and_congr (isApproximateTangentPlaneAt_inter_isOpen_iff hV hxV)
    (and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ tendsto_congr' (hev.mono fun r hr ↦ ?_))
  dsimp only at hr ⊢
  refine congrArg (μHE[n] · / volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)) ?_
  ext z; simp only [mem_ofPred_eq]; rw [hr]

private lemma approxTangentialJacobian_inter_isOpen [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {n : ℕ} {f : W → Y} {M V : Set W} (hV : IsOpen V) {x : W}
    (hxV : x ∈ V) :
    approxTangentialJacobian n f (M ∩ V) x = approxTangentialJacobian n f M x := by
  classical
  have hP_iff : ∀ P : Submodule ℝ W,
      IsApproximateTangentPlaneAt n (M ∩ V) x P ↔ IsApproximateTangentPlaneAt n M x P :=
    fun _ ↦ isApproximateTangentPlaneAt_inter_isOpen_iff hV hxV
  have hL_iff : ∀ L : W →L[ℝ] Y,
      IsApproxTangentialFDerivAt n f (M ∩ V) L x ↔ IsApproxTangentialFDerivAt n f M L x :=
    fun _ ↦ isApproxTangentialFDerivAt_inter_isOpen_iff hV hxV
  have hD_eq : approxTangentialFDeriv n f (M ∩ V) x = approxTangentialFDeriv n f M x := by
    by_cases h : (∃! P, IsApproximateTangentPlaneAt n M x P) ∧
        (∃! L, IsApproxTangentialFDerivAt n f M L x)
    · obtain ⟨⟨P₀, hP₀, hPu⟩, ⟨L₀, hL₀, hLu⟩⟩ := h
      have h' : (∃! P, IsApproximateTangentPlaneAt n (M ∩ V) x P) ∧
          (∃! L, IsApproxTangentialFDerivAt n f (M ∩ V) L x) :=
        ⟨⟨P₀, (hP_iff P₀).mpr hP₀, fun Q hQ ↦ hPu Q ((hP_iff Q).mp hQ)⟩,
          ⟨L₀, (hL_iff L₀).mpr hL₀, fun L' hL' ↦ hLu L' ((hL_iff L').mp hL')⟩⟩
      rw [approxTangentialFDeriv_eq_of_existsUnique h'.1 h'.2 ((hL_iff L₀).mpr hL₀),
        approxTangentialFDeriv_eq_of_existsUnique ⟨P₀, hP₀, hPu⟩ ⟨L₀, hL₀, hLu⟩ hL₀]
    · have h' : ¬ ((∃! P, IsApproximateTangentPlaneAt n (M ∩ V) x P) ∧
          (∃! L, IsApproxTangentialFDerivAt n f (M ∩ V) L x)) := by
        rintro ⟨⟨P₀, hP₀, hPu⟩, ⟨L₀, hL₀, hLu⟩⟩
        exact h ⟨⟨P₀, (hP_iff P₀).mp hP₀, fun Q hQ ↦ hPu Q ((hP_iff Q).mpr hQ)⟩,
          ⟨L₀, (hL_iff L₀).mp hL₀, fun L' hL' ↦ hLu L' ((hL_iff L').mpr hL')⟩⟩
      rw [approxTangentialFDeriv_eq_zero_of_not h', approxTangentialFDeriv_eq_zero_of_not h]
  rw [approxTangentialJacobian_def, approxTangentialJacobian_def, hD_eq,
    approxTangentPlane_inter_isOpen hV hxV]

end OpenTangentialCongruence

section SubmanifoldAreaFormula

private lemma measurableSet_inter_fiber {W Y : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [BorelSpace W] [TopologicalSpace Y] [T1Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {M D : Set W} (hMm : MeasurableSet M) (hDm : MeasurableSet D) (hDM : D ⊆ M) {Φ : W → Y}
    (hΦ : ContinuousOn Φ M) (y : Y) : MeasurableSet (D ∩ Φ ⁻¹' {y}) := by
  have heq : D ∩ Φ ⁻¹' {y} = Subtype.val '' (M.domRestrict Φ ⁻¹' {y}) ∩ D := by
    ext x
    exact ⟨fun ⟨hxD, hfx⟩ ↦ ⟨⟨⟨x, hDM hxD⟩, hfx, rfl⟩, hxD⟩,
      fun ⟨⟨⟨_, _⟩, hw, rfl⟩, hxD⟩ ↦ ⟨hxD, hw⟩⟩
  rw [heq]
  exact ((MeasurableEmbedding.subtype_coe hMm).measurableSet_image.mpr
    ((measurableSet_singleton y).preimage
      (continuousOn_iff_continuous_domRestrict.mp hΦ).measurable)).inter hDm

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private lemma patch_area_and_aemeasurable_fiberMultiplicity {n : ℕ} {M V D : Set W}
    {u₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → W} {Φ : W → EuclideanSpace ℝ (Fin n)} {Kφ KΦ : ℝ≥0}
    (hMm : MeasurableSet M) (hVo : IsOpen V) (hBo : IsOpen B) (hBsub : B ⊆ closedBall u₀ ρ)
    (hLipφ : LipschitzOnWith Kφ φ (closedBall u₀ ρ)) (himg : φ '' B = M ∩ V)
    (hLipΦ : LipschitzOnWith KΦ Φ (M ∩ V)) (hDm : MeasurableSet D) (hDsub : D ⊆ M ∩ V) :
    AEMeasurable (fiberMultiplicity Φ D) volume ∧
      ∫⁻ x in D, ENNReal.ofReal (approxTangentialJacobian n Φ M x) ∂μHE[n] =
        ∫⁻ y : EuclideanSpace ℝ (Fin n), fiberMultiplicity Φ D y ∂volume := by
  have hMVm : MeasurableSet (M ∩ V) := hMm.inter hVo.measurableSet
  have hMV_rect : TauCeti.CountablyRectifiable n (M ∩ V) :=
    himg ▸ (IsCountableLipschitzImage.of_lipschitzOnWith (hLipφ.mono hBsub)).countablyRectifiable
  have hMV_fin : μHE[n] (M ∩ V) < ⊤ :=
    himg ▸ lt_of_le_of_lt (measure_mono (image_mono hBsub))
      (euclideanHausdorffMeasure_image_closedBall_lt_top u₀ ρ hLipφ)
  have _ : IsFiniteMeasure (μHE[n].restrict (M ∩ V)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hMV_fin⟩
  have haem : AEMeasurable (fiberMultiplicity Φ D) volume := by
    let A : Set (EuclideanSpace ℝ (Fin n)) := B ∩ φ ⁻¹' D
    have hAm : MeasurableSet A := by
      have heq : A = Subtype.val '' (B.domRestrict φ ⁻¹' D) := by
        ext u
        exact ⟨fun ⟨huB, huD⟩ ↦ ⟨⟨u, huB⟩, huD, rfl⟩,
          fun ⟨⟨_, huB⟩, huD, rfl⟩ ↦ ⟨huB, huD⟩⟩
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe hBo.measurableSet).measurableSet_image.mpr
        (hDm.preimage
          (continuousOn_iff_continuous_domRestrict.mp (hLipφ.continuousOn.mono hBsub)).measurable)
    obtain ⟨S₀, hS₀A, hS₀_sc, hS₀_ae⟩ :=
      (hAm.nullMeasurableSet (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))))
        |>.exists_isSigmaCompact_subset_ae_eq
    have hφS_sc : IsSigmaCompact (φ '' S₀) := by
      obtain ⟨C, hCc, rfl⟩ := hS₀_sc
      refine ⟨fun k ↦ φ '' C k, fun k ↦ (hCc k).image_of_continuousOn
        (hLipφ.continuousOn.mono ((subset_iUnion C k).trans (hS₀A.trans
          (inter_subset_left.trans hBsub)))), image_iUnion.symm⟩
    have himgA : φ '' A = D := by
      ext z; constructor
      · rintro ⟨u, ⟨_, huD⟩, rfl⟩; exact huD
      · intro hzD
        obtain ⟨u, huB, rfl⟩ : z ∈ φ '' B := himg.symm ▸ hDsub hzD
        exact ⟨u, ⟨huB, hzD⟩, rfl⟩
    have hφS_sub : φ '' S₀ ⊆ D := himgA ▸ image_mono hS₀A
    have hnull_n : μH[finrank ℝ (EuclideanSpace ℝ (Fin n)) + (0 : ℝ)] (D \ φ '' S₀) = 0 := by
      rw [finrank_euclideanSpace_fin, add_zero, ← Measure.euclideanHausdorffMeasure_eq_zero_iff]
      have hdiff_sub : D \ φ '' S₀ ⊆ φ '' (A \ S₀) := by
        rw [← himgA]
        rintro _ ⟨⟨u, huA, rfl⟩, hxS⟩
        exact ⟨u, ⟨huA, fun huS ↦ hxS ⟨u, huS, rfl⟩⟩, rfl⟩
      refine measure_mono_null hdiff_sub (nonpos_iff_eq_zero.mp ?_)
      have hAS_sub : A \ S₀ ⊆ closedBall u₀ ρ :=
        (sdiff_subset : A \ S₀ ⊆ A).trans (inter_subset_left.trans hBsub)
      have hle := (hLipφ.mono hAS_sub).euclideanHausdorffMeasure_image_le n
      rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, (ae_eq_set.mp hS₀_ae).2, mul_zero]
        at hle
    have haem_H := (hLipΦ.mono hDsub).aemeasurable_hausdorffMeasure_inter_preimage
      volume hφS_sub hφS_sc hnull_n
    refine haem_H.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hfib_m : MeasurableSet (D ∩ Φ ⁻¹' {y}) :=
      measurableSet_inter_fiber hMVm hDm hDsub hLipΦ.continuousOn y
    rw [← Measure.euclideanHausdorffMeasure_zero,
      ← fiberMultiplicity_eq_hausdorffMeasure_zero hfib_m]
  refine ⟨haem, ?_⟩
  have harea := lintegral_approxTangentialJacobian_mul_eq_lintegral_tsum_fiber hMVm hMV_rect
    hLipΦ (measurable_one.indicator hDm)
  have hlhs : ∫⁻ x in M ∩ V, ENNReal.ofReal (approxTangentialJacobian n Φ (M ∩ V) x) *
        D.indicator 1 x ∂μHE[n] =
      ∫⁻ x in D, ENNReal.ofReal (approxTangentialJacobian n Φ M x) ∂μHE[n] := by
    have hmul_ind : (fun x ↦ ENNReal.ofReal (approxTangentialJacobian n Φ (M ∩ V) x) *
          D.indicator 1 x) =
        D.indicator (fun x ↦ ENNReal.ofReal (approxTangentialJacobian n Φ (M ∩ V) x)) := by
      ext x; by_cases hx : x ∈ D <;> simp [hx]
    rw [hmul_ind, lintegral_indicator hDm, Measure.restrict_restrict hDm, inter_eq_left.mpr hDsub]
    exact setLIntegral_congr_fun hDm fun x hxD ↦
      congrArg ENNReal.ofReal (approxTangentialJacobian_inter_isOpen hVo (hDsub hxD).2)
  have hrhs : (∫⁻ y : EuclideanSpace ℝ (Fin n),
        ∑' x : ↥((M ∩ V) ∩ Φ ⁻¹' {y}), D.indicator (1 : W → ℝ≥0∞) x.1 ∂μHE[n]) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n), fiberMultiplicity Φ D y ∂volume := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    refine lintegral_congr fun y ↦ ?_
    have hfib_m : MeasurableSet (D ∩ Φ ⁻¹' {y}) :=
      measurableSet_inter_fiber hMVm hDm hDsub hLipΦ.continuousOn y
    rw [fiberMultiplicity_eq_hausdorffMeasure_zero hfib_m,
      Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
      Measure.count_apply hfib_m, ← ENNReal.tsum_set_one]
    let ι : ↥(D ∩ Φ ⁻¹' {y}) → ↥((M ∩ V) ∩ Φ ⁻¹' {y}) := fun x ↦ ⟨x.1, hDsub x.2.1, x.2.2⟩
    have hι_inj : Injective ι := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : ↥((M ∩ V) ∩ Φ ⁻¹' {y}) → W) h)
    rw [← hι_inj.tsum_eq]
    · exact tsum_congr fun x ↦ indicator_of_mem x.2.1 _
    · intro z hz
      rw [mem_support, ne_eq, indicator_apply_eq_zero] at hz
      push Not at hz
      exact ⟨⟨z.1, hz.1, z.2.2⟩, rfl⟩
  exact hlhs.symm.trans (harea.trans hrhs)

private lemma submanifold_area_and_aemeasurable_core {r : ℕ∞ω} {n : ℕ} {M U E : Set W}
    {Φ : W → EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) (hU : IsOpen U) (hMU : M ⊆ U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hEM : E ⊆ M) (hEm : MeasurableSet E) :
    AEMeasurable (fiberMultiplicity Φ E) volume ∧
      ∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian n Φ M x) ∂μHE[n] =
        ∫⁻ y : EuclideanSpace ℝ (Fin n), fiberMultiplicity Φ E y ∂volume := by
  classical
  have hMm : MeasurableSet M := isEmbeddedSubmanifold_measurableSet hM
  have hloc : ∀ x : M, ∃ (V : Set W) (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
      (B : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → W) (Kφ KΦ : ℝ≥0),
      IsOpen V ∧ (x : W) ∈ V ∧ V ⊆ U ∧ IsOpen B ∧ 0 < ρ ∧ B ⊆ closedBall u₀ ρ ∧
      LipschitzOnWith Kφ φ (closedBall u₀ ρ) ∧ φ '' B = M ∩ V ∧
      LipschitzOnWith KΦ Φ (M ∩ V) ∧ (∀ z ∈ M ∩ V, z ∈ φ '' closedBall u₀ ρ) :=
    fun x ↦ exists_open_slice_patch_around hr hM hU hΦ x.2 (hMU x.2)
  choose V u₀ ρ B φ Kφ KΦ hVo hxV _ hBo _ hBsub hLipφ himg hLipΦ _ using hloc
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  rcases c.eq_empty_or_nonempty with rfl | hne
  · have hE_empty : E = ∅ := eq_empty_iff_forall_notMem.mpr fun z hzE ↦ by
      have hzU : z ∈ ⋃ x : M, V x := mem_iUnion.mpr ⟨⟨z, hEM hzE⟩, hxV ⟨z, hEM hzE⟩⟩
      rw [← hcov] at hzU; simp at hzU
    subst hE_empty
    refine ⟨(aemeasurable_const (b := (0 : ℝ≥0∞))).congr
      (Filter.Eventually.of_forall fun y ↦ (fiberMultiplicity_empty Φ y).symm), by simp⟩
  obtain ⟨idx, rfl⟩ := hcc.exists_eq_range hne
  let P : ℕ → Set W := fun i ↦ M ∩ V (idx i)
  have hPm (i : ℕ) : MeasurableSet (P i) := hMm.inter (hVo (idx i)).measurableSet
  let D : ℕ → Set W := fun i ↦ E ∩ disjointed P i
  have hDm (i : ℕ) : MeasurableSet (D i) := hEm.inter (MeasurableSet.disjointed hPm i)
  have hDsub (i : ℕ) : D i ⊆ M ∩ V (idx i) := inter_subset_right.trans (disjointed_subset P i)
  have hDdisj : Pairwise (Disjoint on D) :=
    fun _ _ hij ↦ (disjoint_disjointed P hij).mono inter_subset_right inter_subset_right
  have hDcov : (⋃ i, D i) = E := by
    rw [← inter_iUnion, iUnion_disjointed]
    refine inter_eq_left.mpr fun z hzE ↦ ?_
    have hzU : z ∈ ⋃ x : M, V x := mem_iUnion.mpr ⟨⟨z, hEM hzE⟩, hxV ⟨z, hEM hzE⟩⟩
    rw [← hcov, biUnion_range] at hzU
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
    exact mem_iUnion.mpr ⟨i, hEM hzE, hzi⟩
  have hpatch (i : ℕ) := patch_area_and_aemeasurable_fiberMultiplicity hMm (hVo (idx i))
    (hBo (idx i)) (hBsub (idx i)) (hLipφ (idx i)) (himg (idx i)) (hLipΦ (idx i))
    (hDm i) (hDsub i)
  have hΦ_contM : ContinuousOn Φ M := hΦ.continuousOn.mono hMU
  have hfib_sum (y : EuclideanSpace ℝ (Fin n)) :
      fiberMultiplicity Φ E y = ∑' i, fiberMultiplicity Φ (D i) y := by
    have hE_fib_m : MeasurableSet (E ∩ Φ ⁻¹' {y}) :=
      measurableSet_inter_fiber hMm hEm hEM hΦ_contM y
    have hDi_fib_m (i : ℕ) : MeasurableSet (D i ∩ Φ ⁻¹' {y}) :=
      measurableSet_inter_fiber hMm (hDm i) ((hDsub i).trans inter_subset_left) hΦ_contM y
    rw [fiberMultiplicity_eq_hausdorffMeasure_zero hE_fib_m]
    simp_rw [fiberMultiplicity_eq_hausdorffMeasure_zero (hDi_fib_m _)]
    rw [← hDcov, iUnion_inter]
    exact measure_iUnion (fun _ _ hij ↦ (hDdisj hij).mono inter_subset_left inter_subset_left)
      hDi_fib_m
  have haemE : AEMeasurable (fiberMultiplicity Φ E) volume := by
    rw [show fiberMultiplicity Φ E = fun y ↦ ∑' i, fiberMultiplicity Φ (D i) y from
      funext hfib_sum]
    exact AEMeasurable.tsum fun i ↦ (hpatch i).1
  refine ⟨haemE, ?_⟩
  rw [← hDcov, lintegral_iUnion hDm hDdisj]
  simp_rw [(hpatch _).2]
  rw [← lintegral_tsum fun i ↦ (hpatch i).1, hDcov]
  exact lintegral_congr fun y ↦ (hfib_sum y).symm

/-- For any `n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ W` of a finite-dimensional
real inner product Borel space `W`, any map `Φ : W → EuclideanSpace ℝ (Fin n)` that is `C^1` on an
open neighborhood `U ⊇ M`, and any Borel measurable subset `E ⊆ M`, the fiber multiplicity
`y ↦ fiberMultiplicity Φ E y` is Lebesgue almost-everywhere measurable on
`EuclideanSpace ℝ (Fin n)`. -/
theorem aemeasurable_fiberMultiplicity_submanifold {r : ℕ∞ω} {n : ℕ} {M U E : Set W}
    {Φ : W → EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) (hU : IsOpen U) (hMU : M ⊆ U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hEM : E ⊆ M) (hEm : MeasurableSet E) :
    AEMeasurable (fiberMultiplicity Φ E) volume :=
  (submanifold_area_and_aemeasurable_core hr hM hU hMU hΦ hEM hEm).1

/-- **Area formula on embedded submanifolds (`ℝ≥0∞` form).** Let `M ⊆ W` be an `n`-dimensional
`C^r` (`1 ≤ r`) embedded submanifold of a finite-dimensional real inner product Borel space `W`,
let `Φ : W → EuclideanSpace ℝ (Fin n)` be `C^1` on an open neighborhood `U ⊇ M`, and let `E ⊆ M`
be Borel measurable. Then integrating `approxTangentialJacobian n Φ M` over `E` with respect to
`μHE[n]` equals the Lebesgue integral of `fiberMultiplicity Φ E` over
`EuclideanSpace ℝ (Fin n)`. -/
theorem lintegral_approxTangentialJacobian_submanifold_eq_lintegral_fiberMultiplicity {r : ℕ∞ω}
    {n : ℕ} {M U E : Set W} {Φ : W → EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) (hU : IsOpen U) (hMU : M ⊆ U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hEM : E ⊆ M) (hEm : MeasurableSet E) :
    ∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian n Φ M x) ∂μHE[n] =
      ∫⁻ y : EuclideanSpace ℝ (Fin n), fiberMultiplicity Φ E y ∂volume :=
  (submanifold_area_and_aemeasurable_core hr hM hU hMU hΦ hEM hEm).2

/-- Euclidean-ambient specialization of
`lintegral_approxTangentialJacobian_submanifold_eq_lintegral_fiberMultiplicity` for an
`n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem lintegral_approxTangentialJacobian_euclidean_eq_lintegral_fiberMultiplicity {d n : ℕ}
    {r : ℕ∞ω} {M U E : Set (EuclideanSpace ℝ (Fin d))}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r n M) (hU : IsOpen U)
    (hMU : M ⊆ U) (hΦ : ContDiffOn ℝ 1 Φ U) (hEM : E ⊆ M) (hEm : MeasurableSet E) :
    ∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian n Φ M x) ∂μHE[n] =
      ∫⁻ y : EuclideanSpace ℝ (Fin n), fiberMultiplicity Φ E y ∂volume :=
  lintegral_approxTangentialJacobian_submanifold_eq_lintegral_fiberMultiplicity hr hM hU hMU hΦ
    hEM hEm

/-- **Area formula on embedded submanifolds (real Bochner integral form).** When
`approxTangentialJacobian n Φ M` is `μHE[n]`-integrable on a Borel measurable subset `E ⊆ M` of an
`n`-dimensional `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ W`, `y ↦ (fiberMultiplicity Φ E y).toReal`
is Lebesgue integrable on `EuclideanSpace ℝ (Fin n)`, `(E ∩ Φ ⁻¹' {y}).Finite` holds for Lebesgue
almost every `y`, and the submanifold integral of `approxTangentialJacobian n Φ M` over `E` equals
`∫ y, (fiberMultiplicity Φ E y).toReal ∂volume`. -/
theorem integral_approxTangentialJacobian_submanifold_eq_integral_fiberMultiplicity {r : ℕ∞ω}
    {n : ℕ} {M U E : Set W} {Φ : W → EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, W) r n M) (hU : IsOpen U) (hMU : M ⊆ U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hEM : E ⊆ M) (hEm : MeasurableSet E)
    (hInt : IntegrableOn (approxTangentialJacobian n Φ M) E μHE[n]) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (fiberMultiplicity Φ E y).toReal) volume ∧
      (∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, (E ∩ Φ ⁻¹' {y}).Finite) ∧
      ∫ x in E, approxTangentialJacobian n Φ M x ∂μHE[n] =
        ∫ y : EuclideanSpace ℝ (Fin n), (fiberMultiplicity Φ E y).toReal ∂volume := by
  obtain ⟨haem, hlint⟩ := submanifold_area_and_aemeasurable_core hr hM hU hMU hΦ hEM hEm
  have hnn : ∀ x, 0 ≤ approxTangentialJacobian n Φ M x := approxTangentialJacobian_nonneg n Φ M
  have hfin_lhs : ∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian n Φ M x) ∂μHE[n] < ⊤ := by
    have h1 := hInt.hasFiniteIntegral
    rw [HasFiniteIntegral] at h1
    exact lt_of_eq_of_lt (lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal (hnn x)).symm) h1
  have hfin_rhs : ∫⁻ y : EuclideanSpace ℝ (Fin n), fiberMultiplicity Φ E y ∂volume < ⊤ :=
    hlint ▸ hfin_lhs
  have hae_lt : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, fiberMultiplicity Φ E y < ⊤ :=
    ae_lt_top' haem hfin_rhs.ne
  have hae_fin : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, (E ∩ Φ ⁻¹' {y}).Finite :=
    hae_lt.mono fun y hy ↦ by
      rwa [lt_top_iff_ne_top, Ne, fiberMultiplicity_eq_top_iff, Set.not_infinite] at hy
  have hint_rhs : Integrable (fun y ↦ (fiberMultiplicity Φ E y).toReal) volume := by
    refine ⟨haem.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hfin_rhs
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨hint_rhs, hae_fin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
      hInt.aestronglyMeasurable,
    integral_toReal haem hae_lt, hlint]

/-- Euclidean-ambient specialization of
`integral_approxTangentialJacobian_submanifold_eq_integral_fiberMultiplicity`. -/
theorem integral_approxTangentialJacobian_euclidean_eq_integral_fiberMultiplicity {d n : ℕ}
    {r : ℕ∞ω} {M U E : Set (EuclideanSpace ℝ (Fin d))}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r n M) (hU : IsOpen U)
    (hMU : M ⊆ U) (hΦ : ContDiffOn ℝ 1 Φ U) (hEM : E ⊆ M) (hEm : MeasurableSet E)
    (hInt : IntegrableOn (approxTangentialJacobian n Φ M) E μHE[n]) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (fiberMultiplicity Φ E y).toReal) volume ∧
      (∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, (E ∩ Φ ⁻¹' {y}).Finite) ∧
      ∫ x in E, approxTangentialJacobian n Φ M x ∂μHE[n] =
        ∫ y : EuclideanSpace ℝ (Fin n), (fiberMultiplicity Φ E y).toReal ∂volume :=
  integral_approxTangentialJacobian_submanifold_eq_integral_fiberMultiplicity hr hM hU hMU hΦ
    hEM hEm hInt

end SubmanifoldAreaFormula

end Papers.arxiv_2109_02135
