module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Q. Song, J. D. H. Smith, L. Luo, J.
   Wang, "Geometric pumping and dephasing at topological phase transition", arXiv:2107.05560,
   https://arxiv.org/abs/2107.05560, DOI: https://doi.org/10.1103/PhysRevB.105.035101. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import PaperLib.MeasureTheory.Group.MultiTranslate
public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.RepresentationTheory.SU2.Borel

import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.Dynamics.Ergodic.Conservative
import TauCeti.RepresentationTheory.SU2.Weyl.Basic

/-!
# Measure-Preserving Formalism, Ergodicity, and Haar Measure on `SU(2)`

This module formalizes the abstract ergodic theory and compact-group Haar measure foundations of
the measure-preserving formalism (MPF) for quantum unitary evolution (`arXiv:2107.05560v3`,
Section 2 and Appendix B) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_05560.IsErgodicProbMap`,
  `Papers.arxiv_2107_05560.isErgodicProbMap_def`,
  `Papers.arxiv_2107_05560.isErgodicProbMap_iff_def1`: ergodicity of a probability-space
  transformation and its invariant-set zero-one characterization.
- `Papers.arxiv_2107_05560.compactGroup_ergodic_leftMul_iff_denseRange`,
  `Papers.arxiv_2107_05560.compactGroup_ergodic_leftMul_iff_denseRange_of_isHaarMeasure`,
  `Papers.arxiv_2107_05560.compactGroup_isMulCommutative_of_ergodic_leftMul`,
  `Papers.arxiv_2107_05560.isMulCommutative_of_ergodic_leftMul`: compact-group rotation
  ergodicity criterion and induced commutativity.
- `Papers.arxiv_2107_05560.su2_not_comm`,
  `Papers.arxiv_2107_05560.su2_not_isMulCommutative`,
  `Papers.arxiv_2107_05560.su2_leftMul_not_ergodic`: non-commutativity of `TauCeti.SU2` and
  consequent non-ergodicity of every left rotation on `TauCeti.SU2`.
- `Papers.arxiv_2107_05560.birkhoff_pointwise_ergodic_mp`,
  `Papers.arxiv_2107_05560.birkhoff_pointwise_ergodic_mp_exists`,
  `Papers.arxiv_2107_05560.birkhoff_pointwise_ergodic_integral`: Birkhoff's pointwise ergodic
  theorem for finite measure-preserving systems and ergodic probability systems.
- `Papers.arxiv_2107_05560.haarProbMeasure_measurePreserving_of_surjective`,
  `Papers.arxiv_2107_05560.haarProbMeasure_preimage_mul_left`,
  `Papers.arxiv_2107_05560.haarProbMeasure_preimage_mul_right`,
  `Papers.arxiv_2107_05560.haarProbMeasure_image_mul_left`,
  `Papers.arxiv_2107_05560.haarProbMeasure_image_mul_right`,
  `Papers.arxiv_2107_05560.su2_haarProbMeasure_preimage_mul_left`,
  `Papers.arxiv_2107_05560.su2_haarProbMeasure_preimage_mul_right`,
  `Papers.arxiv_2107_05560.su2_haarProbMeasure_image_mul_left`,
  `Papers.arxiv_2107_05560.su2_haarProbMeasure_image_mul_right`,
  `Papers.arxiv_2107_05560.su2_haarProbMeasure_mul_singleton`,
  `Papers.arxiv_2107_05560.su2_mul_left_measurePreserving`,
  `Papers.arxiv_2107_05560.su2_mul_right_measurePreserving`: measure preservation of continuous
  surjective endomorphisms and left/right translations on compact groups and `TauCeti.SU2`.
- `Papers.arxiv_2107_05560.ergodic_iff_forall_measure_inter_pos`: positive-measure hitting
  characterization of ergodicity.
- `Papers.arxiv_2107_05560.poincare_recurrence_frequently`,
  `Papers.arxiv_2107_05560.poincare_recurrence_ae`,
  `Papers.arxiv_2107_05560.poincare_recurrence_exists_pos`: Poincaré recurrence theorems for
  finite measure-preserving transformations.

## Source correspondence

Corresponds to `Ad_Pump_8.tex` (arXiv:2107.05560):
- Section 2, Definition 1: `IsErgodicProbMap`, `isErgodicProbMap_iff_def1`.
- Section 2, Theorem 1.1 and `SU(2)` corollary:
  `compactGroup_ergodic_leftMul_iff_denseRange`,
  `compactGroup_isMulCommutative_of_ergodic_leftMul`, `isMulCommutative_of_ergodic_leftMul`,
  `su2_not_comm`, `su2_leftMul_not_ergodic`.
- Section 2, Theorem 1.2: `birkhoff_pointwise_ergodic_mp`,
  `birkhoff_pointwise_ergodic_mp_exists`, `birkhoff_pointwise_ergodic_integral`.
- Appendix B (continuous surjective endomorphisms of compact groups, `SU(2)` Haar measure
  invariance, Walters Theorem 1.5, and Poincaré recurrence Theorem 1.4):
  `haarProbMeasure_measurePreserving_of_surjective`,
  `haarProbMeasure_preimage_mul_left`, `haarProbMeasure_preimage_mul_right`,
  `su2_haarProbMeasure_preimage_mul_left`, `su2_haarProbMeasure_preimage_mul_right`,
  `su2_haarProbMeasure_image_mul_left`, `su2_haarProbMeasure_image_mul_right`,
  `ergodic_iff_forall_measure_inter_pos`, `poincare_recurrence_frequently`,
  `poincare_recurrence_ae`, `poincare_recurrence_exists_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Pointwise Topology

namespace Papers.arxiv_2107_05560

/-! ### 1. Ergodic maps on probability spaces -/

/-- A self-map `T : X → X` on a probability space `(X, μ)` is an ergodic probability-space
transformation when it is measure-preserving and every almost invariant measurable set is null or
conull. -/
def IsErgodicProbMap {X : Type*} [MeasurableSpace X] (T : X → X)
    (μ : MeasureTheory.Measure X) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ Ergodic T μ

/-- Definitional characterization of `IsErgodicProbMap`. -/
theorem isErgodicProbMap_def {X : Type*} [MeasurableSpace X] (T : X → X)
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] :
    IsErgodicProbMap T μ ↔ Ergodic T μ :=
  and_iff_right inferInstance

/-- A self-map `T : X → X` on a probability space `(X, μ)` is ergodic if and only if it is
measure-preserving and every strictly `T`-invariant measurable set `B` (`T ⁻¹' B = B`) satisfies
`μ B = 0 ∨ μ B = 1`. -/
theorem isErgodicProbMap_iff_def1 {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ] :
    IsErgodicProbMap T μ ↔
      MeasureTheory.MeasurePreserving T μ μ ∧
        ∀ B : Set X, MeasurableSet B → T ⁻¹' B = B → μ B = 0 ∨ μ B = 1 := by
  rw [isErgodicProbMap_def]
  constructor
  · intro h
    refine ⟨h.toMeasurePreserving, fun B hB hTB => ?_⟩
    exact h.toPreErgodic.prob_eq_zero_or_one hB.nullMeasurableSet hTB.eventuallyEqSet
  · rintro ⟨hmp, h01⟩
    refine Ergodic.of_preimage_eq hmp fun B hB hTB => ?_
    rw [Filter.eventuallyEmptyOrUniv_iff]
    rcases h01 B hB hTB with h0 | h1
    · exact Or.inr (MeasureTheory.measure_eq_zero_iff_ae_notMem.mp h0)
    · exact Or.inl ((MeasureTheory.mem_ae_iff_prob_eq_one hB).mpr h1)

/-! ### 2. Compact group rotations, commutativity, and `SU(2)` -/

/-- Left multiplication `(a * ·)` on a compact second-countable Borel topological group `G` is
ergodic with respect to the normalized Haar probability measure if and only if `{a ^ n | n : ℤ}`
is dense in `G`. -/
theorem compactGroup_ergodic_leftMul_iff_denseRange
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (a : G) :
    Ergodic (a * ·) (MeasureTheory.Measure.haarProbMeasure G) ↔
      DenseRange (fun n : ℤ => a ^ n) :=
  ergodic_mul_left_iff_denseRange_zpow (MeasureTheory.Measure.haarProbMeasure G)

/-- Left multiplication `(a * ·)` on a compact second-countable Borel topological group `G` is
ergodic with respect to any Borel Haar measure `μ` if and only if `{a ^ n | n : ℤ}` is dense in
`G`. -/
theorem compactGroup_ergodic_leftMul_iff_denseRange_of_isHaarMeasure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] (a : G) :
    Ergodic (a * ·) μ ↔ DenseRange (fun n : ℤ => a ^ n) := by
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  exact ergodic_mul_left_iff_denseRange_zpow μ

/-- If a left rotation `(a * ·)` on a Hausdorff topological group `G` is ergodic with respect to
an open-positive Borel measure `μ`, then `G` is commutative. -/
theorem compactGroup_isMulCommutative_of_ergodic_leftMul_of_isOpenPos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : MeasureTheory.Measure G} [μ.IsOpenPosMeasure]
    {a : G} (ha : Ergodic (a * ·) μ) :
    ∀ x y : G, x * y = y * x := by
  have hd : DenseRange (fun n : ℤ => a ^ n) := DenseRange.zpow_of_ergodic_mul_left ha
  have hprod : Dense (Set.range (fun n : ℤ => a ^ n) ×ˢ Set.range (fun n : ℤ => a ^ n)) :=
    Dense.prod hd hd
  have hclosed : IsClosed {p : G × G | p.1 * p.2 = p.2 * p.1} :=
    isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)
  have hsub : Set.range (fun n : ℤ => a ^ n) ×ˢ Set.range (fun n : ℤ => a ^ n) ⊆
      {p : G × G | p.1 * p.2 = p.2 * p.1} := by
    rintro ⟨_, _⟩ ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    change a ^ m * a ^ n = a ^ n * a ^ m
    rw [← zpow_add, add_comm, zpow_add]
  have huniv : {p : G × G | p.1 * p.2 = p.2 * p.1} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p =>
      hclosed.closure_subset_iff.mpr hsub (hprod.closure_eq ▸ Set.mem_univ p)
  intro x y
  have hp : (x, y) ∈ {p : G × G | p.1 * p.2 = p.2 * p.1} := huniv ▸ Set.mem_univ (x, y)
  exact hp

/-- If a left rotation `(a * ·)` on a compact Hausdorff Borel topological group `G` is ergodic
with respect to the normalized Haar probability measure, then all elements of `G` commute. -/
theorem compactGroup_isMulCommutative_of_ergodic_leftMul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {a : G} (ha : Ergodic (a * ·) (MeasureTheory.Measure.haarProbMeasure G)) :
    ∀ x y : G, x * y = y * x :=
  compactGroup_isMulCommutative_of_ergodic_leftMul_of_isOpenPos ha

/-- Typeclass form of `compactGroup_isMulCommutative_of_ergodic_leftMul`: an ergodic left rotation
with respect to the normalized Haar probability measure on a compact Hausdorff Borel topological
group forces `IsMulCommutative G`. -/
theorem isMulCommutative_of_ergodic_leftMul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {a : G} (ha : Ergodic (a * ·) (MeasureTheory.Measure.haarProbMeasure G)) :
    IsMulCommutative G :=
  IsMulCommutative.of_comm (compactGroup_isMulCommutative_of_ergodic_leftMul ha)

/-- `TauCeti.SU2` is non-abelian, witnessed by the Weyl quarter turn `TauCeti.SU2.weylElement` and
the diagonal element `diag (i, -i)`. -/
theorem su2_not_comm : ∃ x y : TauCeti.SU2, x * y ≠ y * x := by
  let z : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  refine ⟨TauCeti.SU2.weylElement, TauCeti.SU2.torusHom z, fun hcomm => ?_⟩
  have hconj : TauCeti.SU2.weylElement * TauCeti.SU2.torusHom z =
      TauCeti.SU2.torusHom z⁻¹ * TauCeti.SU2.weylElement :=
    TauCeti.SU2.weylElement_mul_torusHom z
  have hcancel : TauCeti.SU2.torusHom z⁻¹ = TauCeti.SU2.torusHom z :=
    mul_right_cancel (hconj.symm.trans hcomm)
  have hz_eq : z⁻¹ = z := TauCeti.SU2.torusHom_injective hcancel
  have hsq : z * z = 1 := by
    nth_rw 1 [← hz_eq]
    exact inv_mul_cancel z
  have hcoe : ((z * z : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
    congrArg (fun w : Circle => (w : ℂ)) hsq
  rw [Circle.coe_mul, Circle.coe_one] at hcoe
  dsimp [z] at hcoe
  rw [Complex.I_mul_I] at hcoe
  norm_num at hcoe

/-- `TauCeti.SU2` does not satisfy `IsMulCommutative`. -/
theorem su2_not_isMulCommutative : ¬ IsMulCommutative TauCeti.SU2 := by
  intro hcomm
  obtain ⟨x, y, hxy⟩ := su2_not_comm
  exact hxy (mul_comm' x y)

/-- No left multiplication `(a * ·)` on `TauCeti.SU2` is ergodic with respect to the normalized
Haar probability measure `MeasureTheory.Measure.haarProbMeasure TauCeti.SU2`. -/
theorem su2_leftMul_not_ergodic (a : TauCeti.SU2) :
    ¬ Ergodic (a * ·) (MeasureTheory.Measure.haarProbMeasure TauCeti.SU2) := by
  intro ha
  obtain ⟨x, y, hxy⟩ := su2_not_comm
  exact hxy (compactGroup_isMulCommutative_of_ergodic_leftMul ha x y)

/-! ### 3. Birkhoff's pointwise ergodic theorem -/

/-- **Birkhoff's pointwise ergodic theorem (finite measure-preserving form)**: for a
measure-preserving map `T` on a finite measure space `(X, μ)` and an integrable real observable
`f`, the conditional expectation `fStar = μ[f | MeasurableSpace.invariants T]` is integrable,
equals the `μ`-a.e. limit of the Birkhoff time averages `birkhoffAverage ℝ T f n x`, is
`μ`-a.e. `T`-invariant, and has the same total integral as `f`. -/
theorem birkhoff_pointwise_ergodic_mp {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    (hT : MeasureTheory.MeasurePreserving T μ μ) {f : X → ℝ} (hf : MeasureTheory.Integrable f μ) :
    let fStar : X → ℝ := MeasureTheory.condExp (MeasurableSpace.invariants T) μ f
    MeasureTheory.Integrable fStar μ ∧
      (∀ᵐ x ∂μ,
        Filter.Tendsto (fun n => birkhoffAverage ℝ T f n x) Filter.atTop (𝓝 (fStar x))) ∧
      fStar ∘ T =ᵐ[μ] fStar ∧
      ∫ x, fStar x ∂μ = ∫ x, f x ∂μ := by
  refine ⟨MeasureTheory.integrable_condExp, hT.ae_tendsto_birkhoffAverage_condExp hf, ?_, ?_⟩
  · exact Filter.EventuallyEq.of_eq
      (MeasurableSpace.comp_eq_of_measurable_invariants
        MeasureTheory.stronglyMeasurable_condExp.measurable)
  · exact MeasureTheory.integral_condExp (MeasurableSpace.invariants_le T)

/-- Existential formulation of Birkhoff's pointwise ergodic theorem on a finite measure space
`(X, μ)`. -/
theorem birkhoff_pointwise_ergodic_mp_exists {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    (hT : MeasureTheory.MeasurePreserving T μ μ) {f : X → ℝ} (hf : MeasureTheory.Integrable f μ) :
    ∃ fStar : X → ℝ,
      MeasureTheory.Integrable fStar μ ∧
        (∀ᵐ x ∂μ,
          Filter.Tendsto (fun n => birkhoffAverage ℝ T f n x) Filter.atTop (𝓝 (fStar x))) ∧
        fStar ∘ T =ᵐ[μ] fStar ∧
        ∫ x, fStar x ∂μ = ∫ x, f x ∂μ :=
  ⟨_, birkhoff_pointwise_ergodic_mp hT hf⟩

/-- **Birkhoff's pointwise ergodic theorem (ergodic probability-space form)**: for an ergodic
transformation `T` on a probability space `(X, μ)` and an integrable observable `f : X → ℝ`, the
Birkhoff averages `birkhoffAverage ℝ T f n x` converge `μ`-almost everywhere to `∫ y, f y ∂μ`. -/
theorem birkhoff_pointwise_ergodic_integral {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : MeasureTheory.Integrable f μ) :
    ∀ᵐ x ∂μ, Filter.Tendsto (fun n => birkhoffAverage ℝ T f n x) Filter.atTop (𝓝 (∫ y, f y ∂μ)) :=
  hT.ae_tendsto_birkhoffAverage_integral hf

/-! ### 4. Surjective endomorphisms, `SU(2)` Haar invariance, hitting criterion, and recurrence -/

/-- Every continuous surjective group endomorphism `φ : G →* G` of a compact Borel topological
group preserves the normalized Haar probability measure `MeasureTheory.Measure.haarProbMeasure G`.
-/
theorem haarProbMeasure_measurePreserving_of_surjective
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (φ : G →* G) (hcont : Continuous φ) (hsurj : Function.Surjective φ) :
    MeasureTheory.MeasurePreserving φ (MeasureTheory.Measure.haarProbMeasure G)
      (MeasureTheory.Measure.haarProbMeasure G) :=
  φ.measurePreserving hcont hsurj rfl

/-- Left-multiplication preimages preserve `MeasureTheory.Measure.haarProbMeasure G` on any
compact Borel topological group `G`. -/
theorem haarProbMeasure_preimage_mul_left
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (x : G) (E : Set G) :
    MeasureTheory.Measure.haarProbMeasure G ((x * ·) ⁻¹' E) =
      MeasureTheory.Measure.haarProbMeasure G E := by
  have hemb : MeasurableEmbedding (Homeomorph.mulLeft x) :=
    (Homeomorph.mulLeft x).measurableEmbedding
  change MeasureTheory.Measure.haarProbMeasure G ((Homeomorph.mulLeft x) ⁻¹' E) =
    MeasureTheory.Measure.haarProbMeasure G E
  rw [← hemb.map_apply (MeasureTheory.Measure.haarProbMeasure G) E]
  exact congrArg (fun ν : MeasureTheory.Measure G => ν E)
    (MeasureTheory.map_mul_left_eq_self (MeasureTheory.Measure.haarProbMeasure G) x)

/-- Right-multiplication preimages preserve `MeasureTheory.Measure.haarProbMeasure G` on any
compact Borel topological group `G`. -/
theorem haarProbMeasure_preimage_mul_right
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (x : G) (E : Set G) :
    MeasureTheory.Measure.haarProbMeasure G ((· * x) ⁻¹' E) =
      MeasureTheory.Measure.haarProbMeasure G E := by
  have hemb : MeasurableEmbedding (Homeomorph.mulRight x) :=
    (Homeomorph.mulRight x).measurableEmbedding
  change MeasureTheory.Measure.haarProbMeasure G ((Homeomorph.mulRight x) ⁻¹' E) =
    MeasureTheory.Measure.haarProbMeasure G E
  rw [← hemb.map_apply (MeasureTheory.Measure.haarProbMeasure G) E]
  exact congrArg (fun ν : MeasureTheory.Measure G => ν E)
    (MeasureTheory.map_mul_right_eq_self (MeasureTheory.Measure.haarProbMeasure G) x)

/-- Left-multiplication images preserve `MeasureTheory.Measure.haarProbMeasure G` on any compact
Borel topological group `G`. -/
theorem haarProbMeasure_image_mul_left
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (x : G) (E : Set G) :
    MeasureTheory.Measure.haarProbMeasure G ((x * ·) '' E) =
      MeasureTheory.Measure.haarProbMeasure G E := by
  have himg : (x * ·) '' E = (x⁻¹ * ·) ⁻¹' E := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, hay⟩ => by subst hay; simpa using ha,
      fun hy => ⟨x⁻¹ * y, hy, by simp⟩⟩
  rw [himg, haarProbMeasure_preimage_mul_left]

/-- Right-multiplication images preserve `MeasureTheory.Measure.haarProbMeasure G` on any compact
Borel topological group `G`. -/
theorem haarProbMeasure_image_mul_right
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (x : G) (E : Set G) :
    MeasureTheory.Measure.haarProbMeasure G ((· * x) '' E) =
      MeasureTheory.Measure.haarProbMeasure G E := by
  have himg : (· * x) '' E = (· * x⁻¹) ⁻¹' E := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, hay⟩ => by subst hay; simpa using ha,
      fun hy => ⟨y * x⁻¹, hy, by simp⟩⟩
  rw [himg, haarProbMeasure_preimage_mul_right]

/-- Preimages under left translation by `U : TauCeti.SU2` preserve the normalized Haar
probability measure on `TauCeti.SU2`. -/
theorem su2_haarProbMeasure_preimage_mul_left (U : TauCeti.SU2) (E : Set TauCeti.SU2) :
    MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 ((U * ·) ⁻¹' E) =
      MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 E :=
  haarProbMeasure_preimage_mul_left U E

/-- Preimages under right translation by `U : TauCeti.SU2` preserve the normalized Haar
probability measure on `TauCeti.SU2`. -/
theorem su2_haarProbMeasure_preimage_mul_right (U : TauCeti.SU2) (E : Set TauCeti.SU2) :
    MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 ((· * U) ⁻¹' E) =
      MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 E :=
  haarProbMeasure_preimage_mul_right U E

/-- Images under left translation by `U : TauCeti.SU2` preserve the normalized Haar probability
measure on `TauCeti.SU2`. -/
theorem su2_haarProbMeasure_image_mul_left (U : TauCeti.SU2) (E : Set TauCeti.SU2) :
    MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 ((U * ·) '' E) =
      MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 E :=
  haarProbMeasure_image_mul_left U E

/-- Images under right translation by `U : TauCeti.SU2` preserve the normalized Haar probability
measure on `TauCeti.SU2`. -/
theorem su2_haarProbMeasure_image_mul_right (U : TauCeti.SU2) (E : Set TauCeti.SU2) :
    MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 ((· * U) '' E) =
      MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 E :=
  haarProbMeasure_image_mul_right U E

/-- Pointwise right-coset translation `E * {U}` preserves the normalized Haar probability measure
on `TauCeti.SU2`. -/
theorem su2_haarProbMeasure_mul_singleton (U : TauCeti.SU2) (E : Set TauCeti.SU2) :
    MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 (E * {U}) =
      MeasureTheory.Measure.haarProbMeasure TauCeti.SU2 E := by
  simpa only [Set.mul_singleton] using su2_haarProbMeasure_image_mul_right U E

/-- Left multiplication by `U : TauCeti.SU2` is measure-preserving for the normalized Haar
probability measure on `TauCeti.SU2`. -/
theorem su2_mul_left_measurePreserving (U : TauCeti.SU2) :
    MeasureTheory.MeasurePreserving (U * ·)
      (MeasureTheory.Measure.haarProbMeasure TauCeti.SU2)
      (MeasureTheory.Measure.haarProbMeasure TauCeti.SU2) :=
  ⟨(continuous_const_mul U).measurable,
    MeasureTheory.map_mul_left_eq_self (MeasureTheory.Measure.haarProbMeasure TauCeti.SU2) U⟩

/-- Right multiplication by `U : TauCeti.SU2` is measure-preserving for the normalized Haar
probability measure on `TauCeti.SU2`. -/
theorem su2_mul_right_measurePreserving (U : TauCeti.SU2) :
    MeasureTheory.MeasurePreserving (· * U)
      (MeasureTheory.Measure.haarProbMeasure TauCeti.SU2)
      (MeasureTheory.Measure.haarProbMeasure TauCeti.SU2) :=
  ⟨(continuous_mul_const U).measurable,
    MeasureTheory.map_mul_right_eq_self (MeasureTheory.Measure.haarProbMeasure TauCeti.SU2) U⟩

/-- **Positive-measure hitting characterization of ergodicity**: on a probability space `(X, μ)`,
`T : X → X` is ergodic if and only if it is measure-preserving and every pair of measurable sets
`A, B` of strictly positive measure satisfies `0 < μ (T^[n] ⁻¹' A ∩ B)` for some `n > 0`. -/
theorem ergodic_iff_forall_measure_inter_pos {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ] :
    Ergodic T μ ↔
      MeasureTheory.MeasurePreserving T μ μ ∧
        ∀ A B : Set X, MeasurableSet A → MeasurableSet B → 0 < μ A → 0 < μ B →
          ∃ n : ℕ, 0 < n ∧ 0 < μ (T^[n] ⁻¹' A ∩ B) := by
  constructor
  · intro hT
    refine ⟨hT.toMeasurePreserving, fun A B hA hB hμA hμB => ?_⟩
    let S : Set X := ⋃ n : ℕ, T^[n + 1] ⁻¹' A
    have hS_meas : MeasurableSet S :=
      MeasurableSet.iUnion fun n => (hT.measurable.iterate (n + 1)) hA
    have hT_sub : T ⁻¹' S ≤ᵐ[μ] S := Filter.Eventually.of_forall fun x hx => by
      change x ∈ T ⁻¹' S at hx
      rw [Set.mem_preimage, Set.mem_iUnion] at hx
      obtain ⟨n, hn⟩ := hx
      rw [Set.mem_iUnion]
      refine ⟨n + 1, ?_⟩
      simpa only [Set.mem_preimage, Function.iterate_succ_apply] using hn
    have hS_ae : S =ᵐ[μ] (∅ : Set X) ∨ S =ᵐ[μ] Set.univ :=
      hT.ae_empty_or_univ_of_preimage_ae_le hS_meas.nullMeasurableSet hT_sub
    have hS_ne_empty : ¬ S =ᵐ[μ] (∅ : Set X) := by
      intro hS_empty
      have hS_zero : μ S = 0 := MeasureTheory.ae_eq_empty.mp hS_empty
      have h1_sub : T^[1] ⁻¹' A ⊆ S := Set.subset_iUnion (fun n : ℕ => T^[n + 1] ⁻¹' A) 0
      have h1_eq : μ (T^[1] ⁻¹' A) = μ A :=
        (hT.toMeasurePreserving.iterate 1).measure_preimage hA.nullMeasurableSet
      have hA_zero : μ A = 0 :=
        le_antisymm (h1_eq ▸ (measure_mono h1_sub).trans hS_zero.le) zero_le
      exact hμA.ne' hA_zero
    have hS_univ : S =ᵐ[μ] Set.univ := hS_ae.resolve_left hS_ne_empty
    have hSB_ae : S ∩ B =ᵐ[μ] B := by
      simpa only [Set.univ_inter] using hS_univ.inter Filter.EventuallyEqSet.rfl
    have hSB_pos : 0 < μ (S ∩ B) := by
      rwa [MeasureTheory.measure_congr hSB_ae]
    have hUnion_eq : S ∩ B = ⋃ n : ℕ, T^[n + 1] ⁻¹' A ∩ B := Set.iUnion_inter _ _
    rw [hUnion_eq] at hSB_pos
    have hnot_all_zero : ¬ ∀ n : ℕ, μ (T^[n + 1] ⁻¹' A ∩ B) = 0 := fun hall =>
      hSB_pos.ne' (MeasureTheory.measure_iUnion_null hall)
    push Not at hnot_all_zero
    obtain ⟨n, hn⟩ := hnot_all_zero
    exact ⟨n + 1, Nat.succ_pos n, pos_iff_ne_zero.mpr hn⟩
  · rintro ⟨hmp, hinter⟩
    refine Ergodic.of_preimage_eq hmp fun B hB hTB => ?_
    rw [Filter.eventuallyEmptyOrUniv_iff]
    by_cases hB0 : μ B = 0
    · exact Or.inr (MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hB0)
    · by_cases hBc0 : μ Bᶜ = 0
      · exact Or.inl (MeasureTheory.mem_ae_iff.mpr hBc0)
      · obtain ⟨n, -, hpos⟩ :=
          hinter Bᶜ B hB.compl hB (pos_iff_ne_zero.mpr hBc0) (pos_iff_ne_zero.mpr hB0)
        have hiter : T^[n] ⁻¹' B = B := by
          rw [Set.preimage_iterate_eq, Function.iterate_fixed hTB]
        have hdisj : T^[n] ⁻¹' Bᶜ ∩ B = ∅ := by
          rw [Set.preimage_compl, hiter, Set.compl_inter_self]
        rw [hdisj, MeasureTheory.measure_empty] at hpos
        exact (lt_irrefl 0 hpos).elim

/-- **Poincaré recurrence theorem (infinite-return positive-measure form)**: if `T` preserves a
finite measure `μ` and `B` is a measurable set with `0 < μ B`, then for infinitely many `n : ℕ`
the return intersection `B ∩ T^[n] ⁻¹' B` has strictly positive measure. -/
theorem poincare_recurrence_frequently {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    (hT : MeasureTheory.MeasurePreserving T μ μ) {B : Set X} (hB : MeasurableSet B)
    (hμB : 0 < μ B) :
    ∃ᶠ n in Filter.atTop, 0 < μ (B ∩ T^[n] ⁻¹' B) :=
  (hT.conservative.frequently_measure_inter_ne_zero hB.nullMeasurableSet hμB.ne').mono
    fun _ hn => pos_iff_ne_zero.mpr hn

/-- **Poincaré recurrence theorem (almost-everywhere orbit form)**: if `T` preserves a finite
measure `μ` and `B` is a measurable set, then `μ`-almost every point of `B` returns to `B`
infinitely often under iteration of `T`. -/
theorem poincare_recurrence_ae {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    (hT : MeasureTheory.MeasurePreserving T μ μ) {B : Set X} (hB : MeasurableSet B) :
    ∀ᵐ x ∂μ, x ∈ B → ∃ᶠ n in Filter.atTop, T^[n] x ∈ B :=
  hT.conservative.ae_mem_imp_frequently_image_mem hB.nullMeasurableSet

/-- **Poincaré recurrence theorem (positive-time return form)**: if `T` preserves a finite measure
`μ` and `B` is a measurable set with `0 < μ B`, then there exists `n > 0` such that
`0 < μ (B ∩ T^[n] ⁻¹' B)`. -/
theorem poincare_recurrence_exists_pos {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    (hT : MeasureTheory.MeasurePreserving T μ μ) {B : Set X} (hB : MeasurableSet B)
    (hμB : 0 < μ B) :
    ∃ n : ℕ, 0 < n ∧ 0 < μ (B ∩ T^[n] ⁻¹' B) := by
  obtain ⟨n, hpos, hn⟩ :=
    ((poincare_recurrence_frequently hT hB hμB).and_eventually
      (Filter.eventually_gt_atTop 0)).exists
  exact ⟨n, hn, hpos⟩

end Papers.arxiv_2107_05560
