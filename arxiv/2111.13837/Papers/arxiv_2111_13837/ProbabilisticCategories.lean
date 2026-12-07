module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Granda, Miguel Flores, "Category
   theory with examples in probability theory", arXiv:2111.13837,
   https://arxiv.org/abs/2111.13837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Probabilistic Categories: Adachi's χ, CMS, and CPS

This module formalizes the probabilistic categories and functors from Chapter 3 of
William Gabriel Granda Betancourt and Miguel Alfonso Flores Sánchez,
*Category Theory with examples in probability theory* (`arXiv:2111.13837v2`,
`Capitulos/03Categorias.tex`, CC0 1.0):

1. **Adachi's category $\chi(X, \mathcal{F}_X)$**: pairs consisting of a sub-$\sigma$-algebra
   and a probability measure on $(X, \mathcal{F}_X)$, preordered by sub-$\sigma$-algebra inclusion
   and reverse absolute continuity (`Papers.arxiv_2111_13837.AdachiSubalgebraProb`), yielding a
   thin small category via `CategoryTheory.Preorder.smallCategory`, together with concrete
   non-degenerate witnesses on `Bool`.
2. **Motoyama–Tanaka bounded measurable functions and `CMS`**: the boundedness predicate
   `Papers.arxiv_2111_13837.IsBoundedMeasurable` (`isBoundedMeasurable_id`,
   `IsBoundedMeasurable.comp`), the concrete category
   `Papers.arxiv_2111_13837.MeasuredSpaceCat` of measured spaces and bounded measurable
   morphisms `Papers.arxiv_2111_13837.BoundedMeasurableHom`, and the scaling isomorphism
   `Papers.arxiv_2111_13837.MeasuredSpaceCat.scalingIso`.
3. **The category `CPS` of probability spaces**: the object property
   `Papers.arxiv_2111_13837.isProbabilityMeasureProp`, the concrete category
   `Papers.arxiv_2111_13837.ProbSpaceCat`, its categorical equivalence
   `Papers.arxiv_2111_13837.probSpaceCatEquivFullSubcategory` with the full subcategory of
   `MeasuredSpaceCat` on probability spaces, the fully faithful inclusion functor
   `Papers.arxiv_2111_13837.probSpaceToMeasuredSpace`, and local smallness via the injection
   `Papers.arxiv_2111_13837.BoundedMeasurableHom.coe_injective` into function spaces.
4. **Forgetful and repaired normalization functors**: the faithful forgetful functor
   `Papers.arxiv_2111_13837.probSpaceForgetToMeasCat` from `ProbSpaceCat` to `MeasCat`, and the
   canonical normalization functor `Papers.arxiv_2111_13837.normalizationFunctor` from the full
   subcategory `isFinitePosMeasureProp.FullSubcategory` of nonzero finite measured spaces to
   `ProbSpaceCat`, together with a non-degenerate `Bool` witness and counterexamples on zero and
   infinite measures explaining the domain restriction.

## Main declarations

- `Papers.arxiv_2111_13837.AdachiSubalgebraProb`,
  `Papers.arxiv_2111_13837.AdachiSubalgebraProb.le_iff`,
  `Papers.arxiv_2111_13837.AdachiSubalgebraProb.isThin`,
  `Papers.arxiv_2111_13837.adachiBoolBotHalf_lt_adachiBoolTopThird`:
  Adachi's preorder category and its non-degenerate `Bool` witnesses.
- `Papers.arxiv_2111_13837.IsBoundedMeasurable`,
  `Papers.arxiv_2111_13837.isBoundedMeasurable_id`,
  `Papers.arxiv_2111_13837.IsBoundedMeasurable.comp`:
  Motoyama–Tanaka bounded measurable functions.
- `Papers.arxiv_2111_13837.MeasuredSpaceCat`,
  `Papers.arxiv_2111_13837.BoundedMeasurableHom`,
  `Papers.arxiv_2111_13837.MeasuredSpaceCat.scalingIso`:
  the category `CMS` of measured spaces and positive scalar rescaling isomorphisms.
- `Papers.arxiv_2111_13837.isProbabilityMeasureProp`,
  `Papers.arxiv_2111_13837.ProbSpaceCat`,
  `Papers.arxiv_2111_13837.probSpaceCatEquivFullSubcategory`,
  `Papers.arxiv_2111_13837.probSpaceToMeasuredSpace`,
  `Papers.arxiv_2111_13837.BoundedMeasurableHom.coe_injective`:
  the category `CPS` of probability spaces, its full embedding in `CMS`, and local smallness.
- `Papers.arxiv_2111_13837.probSpaceForgetToMeasCat`,
  `Papers.arxiv_2111_13837.isFinitePosMeasureProp`,
  `Papers.arxiv_2111_13837.normalizationFunctor`,
  `Papers.arxiv_2111_13837.normalization_boolTwoTwo_isProb`:
  the forgetful functor `CPS ⥤ MeasCat`, the repaired normalization functor `CMSFinitePos ⥤ CPS`,
  and concrete witnesses.

## Source correspondence

- `Capitulos/03Categorias.tex`:
  - Lines 99–123 (`\label{def:categoriachi}` and subsequent observation):
    `AdachiSubalgebraProb`, `AdachiSubalgebraProb.le_iff`, `AdachiSubalgebraProb.isThin`.
  - Lines 128–134 (`\label{def:flechasacotadas}`): `IsBoundedMeasurable`.
  - Lines 138–188 (`\label{def:catCPS}` and subsequent observation): `ProbSpaceCat`,
    `isBoundedMeasurable_id`, `IsBoundedMeasurable.comp`.
  - Lines 191–193 (`\label{obs:catCMS}`): `MeasuredSpaceCat`, `BoundedMeasurableHom`.
  - Lines 503–520 (scaling isomorphism example in `CMS`): `MeasuredSpaceCat.scalingIso`.
  - Lines 596–598 (`CPS` as a full subcategory of `CMS`): `probSpaceToMeasuredSpace` (`Full`,
    `Faithful`) and `probSpaceCatEquivFullSubcategory`.
  - Lines 620–626 (`CPS` is locally small): `BoundedMeasurableHom.coe_injective`,
    `ProbSpaceCat.homEmbedding`, `ProbSpaceCat.small_hom`.
  - Lines 723–738 (forgetful functor `U : CPS → Meas`): `probSpaceForgetToMeasCat`.
  - Lines 740–757 (canonical normalization functor `N`): `isFinitePosMeasureProp`,
    `normalizationFunctor`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_13837

open CategoryTheory MeasureTheory
open scoped ENNReal NNReal

universe u

section AdachiCategory

/-- An object of Adachi's category $\chi(X, m_X)$: a sub-$\sigma$-algebra `subSigma ≤ mX` paired
with a probability measure `prob` on `(X, mX)`. -/
@[ext]
structure AdachiSubalgebraProb (X : Type u) (mX : MeasurableSpace X) : Type u where
  /-- The sub-$\sigma$-algebra on `X`. -/
  subSigma : MeasurableSpace X
  /-- Witness that `subSigma` is coarser than or equal to the ambient $\sigma$-algebra `mX`. -/
  le_ambient : subSigma ≤ mX
  /-- The probability measure on `(X, mX)`. -/
  prob : @ProbabilityMeasure X mX

namespace AdachiSubalgebraProb

/-- Adachi's preorder on `AdachiSubalgebraProb X mX`: `V ≤ U` holds iff `V.subSigma ≤ U.subSigma`
and `U.prob` is absolutely continuous with respect to `V.prob`. -/
instance instPreorder (X : Type u) (mX : MeasurableSpace X) :
    Preorder (AdachiSubalgebraProb X mX) where
  le V U := V.subSigma ≤ U.subSigma ∧
    @Measure.AbsolutelyContinuous X mX
      (@ProbabilityMeasure.toMeasure X mX U.prob)
      (@ProbabilityMeasure.toMeasure X mX V.prob)
  le_refl U :=
    ⟨le_rfl, @Measure.AbsolutelyContinuous.refl X mX (@ProbabilityMeasure.toMeasure X mX U.prob)⟩
  le_trans V U W hVU hUW := ⟨hVU.1.trans hUW.1, hUW.2.trans hVU.2⟩

/-- Explicit characterization of the preorder `V ≤ U` in `AdachiSubalgebraProb X mX`. -/
theorem le_def {X : Type u} {mX : MeasurableSpace X}
    {V U : AdachiSubalgebraProb X mX} :
    V ≤ U ↔ V.subSigma ≤ U.subSigma ∧
      @Measure.AbsolutelyContinuous X mX
        (@ProbabilityMeasure.toMeasure X mX U.prob)
        (@ProbabilityMeasure.toMeasure X mX V.prob) :=
  Iff.rfl

/-- Characterization of Adachi's preorder `V ≤ U` using `≪` notation when `mX` is an instance. -/
@[simp, grind =]
theorem le_iff {X : Type u} [mX : MeasurableSpace X]
    {V U : AdachiSubalgebraProb X mX} :
    V ≤ U ↔ V.subSigma ≤ U.subSigma ∧ (U.prob : Measure X) ≪ (V.prob : Measure X) :=
  Iff.rfl

/-- Strict order characterization in `AdachiSubalgebraProb X mX`. -/
theorem lt_iff {X : Type u} [mX : MeasurableSpace X]
    {V U : AdachiSubalgebraProb X mX} :
    V < U ↔ V ≤ U ∧ ¬ U ≤ V :=
  _root_.lt_iff_le_not_ge

/-- Reflexivity of Adachi's preorder on `AdachiSubalgebraProb X mX`. -/
theorem le_refl {X : Type u} (mX : MeasurableSpace X)
    (U : AdachiSubalgebraProb X mX) : U ≤ U :=
  _root_.le_refl U

/-- Transitivity of Adachi's preorder on `AdachiSubalgebraProb X mX`. -/
theorem le_trans {X : Type u} (mX : MeasurableSpace X)
    {V U W : AdachiSubalgebraProb X mX} (hVU : V ≤ U) (hUW : U ≤ W) : V ≤ W :=
  _root_.le_trans hVU hUW

/-- Adachi's category `AdachiSubalgebraProb X mX` is thin: every hom-type is a subsingleton. -/
instance instQuiverIsThin (X : Type u) (mX : MeasurableSpace X) :
    Quiver.IsThin (AdachiSubalgebraProb X mX) :=
  fun U V ↦ Preorder.subsingleton_hom U V

/-- Explicit statement that `AdachiSubalgebraProb X mX` is a thin category. -/
theorem isThin (X : Type u) (mX : MeasurableSpace X) :
    Quiver.IsThin (AdachiSubalgebraProb X mX) :=
  instQuiverIsThin X mX

/-- The small category structure on `AdachiSubalgebraProb X mX` induced by
`CategoryTheory.Preorder.smallCategory`. -/
@[instance_reducible]
def category (X : Type u) (mX : MeasurableSpace X) :
    SmallCategory (AdachiSubalgebraProb X mX) :=
  Preorder.smallCategory (AdachiSubalgebraProb X mX)

/-- Existence of a morphism `V ⟶ U` in Adachi's category is equivalent to `V ≤ U`. -/
theorem nonempty_hom_iff {X : Type u} {mX : MeasurableSpace X}
    {V U : AdachiSubalgebraProb X mX} :
    Nonempty (V ⟶ U) ↔ V ≤ U :=
  ⟨fun ⟨f⟩ ↦ f.le, fun h ↦ ⟨homOfLE h⟩⟩

end AdachiSubalgebraProb

section AdachiBoolWitness

/-- Uniform Bernoulli probability measure `(1/2, 1/2)` on `Bool`. -/
def boolHalfProb : ProbabilityMeasure Bool :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true,
    ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
      exact ENNReal.inv_two_add_inv_two⟩⟩

/-- Skewed non-Dirac Bernoulli probability measure `(1/3, 2/3)` on `Bool`. -/
def boolThirdTwoThirdsProb : ProbabilityMeasure Bool :=
  ⟨((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true,
    ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.coe_add]
      norm_num⟩⟩

/-- Witness object `V` on `Bool` with trivial $\sigma$-algebra `⊥` and uniform measure
`(1/2, 1/2)`. -/
def adachiBoolBotHalf : AdachiSubalgebraProb Bool (⊤ : MeasurableSpace Bool) where
  subSigma := ⊥
  le_ambient := bot_le
  prob := boolHalfProb

/-- Witness object `U` on `Bool` with discrete $\sigma$-algebra `⊤` and skewed measure
`(1/3, 2/3)`. -/
def adachiBoolTopThird : AdachiSubalgebraProb Bool (⊤ : MeasurableSpace Bool) where
  subSigma := ⊤
  le_ambient := le_rfl
  prob := boolThirdTwoThirdsProb

/-- Witness object `W` on `Bool` with discrete $\sigma$-algebra `⊤` and Dirac measure at `true`. -/
def adachiBoolTopDiracTrue : AdachiSubalgebraProb Bool (⊤ : MeasurableSpace Bool) where
  subSigma := ⊤
  le_ambient := le_rfl
  prob := ⟨Measure.dirac true, Measure.dirac.isProbabilityMeasure⟩

/-- The two non-Dirac witness measures on `Bool` are distinct. -/
theorem adachiBool_prob_ne : adachiBoolBotHalf.prob ≠ adachiBoolTopThird.prob := by
  intro h
  have hval : (adachiBoolBotHalf.prob : Measure Bool) {true} =
      (adachiBoolTopThird.prob : Measure Bool) {true} :=
    congrArg (fun p : ProbabilityMeasure Bool ↦ (p : Measure Bool) {true}) h
  simp only [adachiBoolBotHalf, adachiBoolTopThird, boolHalfProb, boolThirdTwoThirdsProb,
    ProbabilityMeasure.coe_mk, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem,
    Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true, mul_zero, zero_add,
    mul_one] at hval
  have hreal : (1 / 2 : ℝ≥0∞).toReal = ((2 / 3 : ℝ≥0) : ℝ≥0∞).toReal :=
    congrArg ENNReal.toReal hval
  norm_num at hreal

/-- Strict order `V < U` in `AdachiSubalgebraProb Bool ⊤` between `(⊥, (1/2, 1/2))` and
`(⊤, (1/3, 2/3))`. -/
theorem adachiBoolBotHalf_lt_adachiBoolTopThird :
    adachiBoolBotHalf < adachiBoolTopThird := by
  rw [AdachiSubalgebraProb.lt_iff]
  refine ⟨⟨bot_le, ?_⟩, ?_⟩
  · intro s hs
    have hfalse : (adachiBoolBotHalf.prob : Measure Bool) {false} ≠ 0 := by
      simp [adachiBoolBotHalf, boolHalfProb]
    have htrue : (adachiBoolBotHalf.prob : Measure Bool) {true} ≠ 0 := by
      simp [adachiBoolBotHalf, boolHalfProb]
    have hsub : s = ∅ := by
      ext b
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hb
      have hsing : (adachiBoolBotHalf.prob : Measure Bool) {b} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hb) hs
      cases b
      · exact hfalse hsing
      · exact htrue hsing
    subst hsub
    simp
  · intro hUV
    have hsig : (⊤ : MeasurableSpace Bool) ≤ ⊥ := hUV.1
    have hmeas : MeasurableSet[⊥] ({true} : Set Bool) := hsig _ trivial
    rw [MeasurableSpace.measurableSet_bot_iff] at hmeas
    rcases hmeas with h | h
    · exact Set.singleton_ne_empty true h
    · have : false ∈ ({true} : Set Bool) := h.symm ▸ Set.mem_univ false
      simp at this

/-- Strict order `U < W` in `AdachiSubalgebraProb Bool ⊤` witnessed by strict absolute
continuity between `(⊤, (1/3, 2/3))` and `(⊤, δ_true)`. -/
theorem adachiBoolTopThird_lt_diracTrue :
    adachiBoolTopThird < adachiBoolTopDiracTrue := by
  rw [AdachiSubalgebraProb.lt_iff]
  refine ⟨⟨le_rfl, ?_⟩, ?_⟩
  · intro s hs
    by_cases ht : true ∈ s
    · simp only [adachiBoolTopThird, boolThirdTwoThirdsProb, ProbabilityMeasure.coe_mk,
        add_apply, smul_apply, smul_eq_mul] at hs
      have hpos : (0 : ℝ≥0∞) < ((2 / 3 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s := by
        rw [Measure.dirac_apply_of_mem ht]
        positivity
      have hzero := add_eq_zero.mp hs
      exact absurd hzero.2 hpos.ne'
    · simp [adachiBoolTopDiracTrue, ht]
  · intro hWU
    have hac : (adachiBoolTopThird.prob : Measure Bool) ≪
        (adachiBoolTopDiracTrue.prob : Measure Bool) := hWU.2
    have hdirac_false : (adachiBoolTopDiracTrue.prob : Measure Bool) {false} = 0 := by
      simp [adachiBoolTopDiracTrue]
    have hthird_false := hac hdirac_false
    simp only [adachiBoolTopThird, boolThirdTwoThirdsProb, ProbabilityMeasure.coe_mk,
      add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton false), mul_one,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem,
      Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true, mul_zero, add_zero]
      at hthird_false
    have hreal : (((1 / 3 : ℝ≥0) : ℝ≥0∞).toReal) = 0 := congrArg ENNReal.toReal hthird_false
    norm_num at hreal

/-- There is a morphism `adachiBoolBotHalf ⟶ adachiBoolTopThird` in Adachi's category. -/
theorem adachiBool_nonempty_hom :
    Nonempty (adachiBoolBotHalf ⟶ adachiBoolTopThird) :=
  AdachiSubalgebraProb.nonempty_hom_iff.mpr adachiBoolBotHalf_lt_adachiBoolTopThird.le

/-- There is no reverse morphism `adachiBoolTopThird ⟶ adachiBoolBotHalf` in Adachi's
category. -/
theorem adachiBool_isEmpty_rev_hom :
    IsEmpty (adachiBoolTopThird ⟶ adachiBoolBotHalf) :=
  ⟨fun f ↦ adachiBoolBotHalf_lt_adachiBoolTopThird.not_ge f.le⟩

end AdachiBoolWitness

end AdachiCategory

section BoundedMeasurable

/-- Motoyama–Tanaka bounded measurable function predicate: `f : X → Y` is measurable and admits a
constant `M > 0` such that `μ (f ⁻¹' s) ≤ ENNReal.ofReal M * ν s` for every measurable set
`s : Set Y`. -/
def IsBoundedMeasurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) : Prop :=
  Measurable f ∧
    ∃ M : ℝ, 0 < M ∧ ∀ s : Set Y, MeasurableSet s → μ (f ⁻¹' s) ≤ ENNReal.ofReal M * ν s

/-- Unfolding characterization of `IsBoundedMeasurable`. -/
theorem isBoundedMeasurable_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) :
    IsBoundedMeasurable μ ν f ↔ Measurable f ∧
      ∃ M : ℝ, 0 < M ∧ ∀ s : Set Y, MeasurableSet s → μ (f ⁻¹' s) ≤ ENNReal.ofReal M * ν s :=
  Iff.rfl

/-- A bounded measurable function is measurable. -/
theorem IsBoundedMeasurable.measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : IsBoundedMeasurable μ ν f) :
    Measurable f :=
  hf.1

/-- The identity function is bounded measurable for any measure. -/
@[simp]
theorem isBoundedMeasurable_id {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsBoundedMeasurable μ μ id :=
  ⟨measurable_id, 1, one_pos, fun s _ ↦ by simp⟩

/-- Composition of Motoyama–Tanaka bounded measurable functions is bounded measurable. -/
theorem IsBoundedMeasurable.comp {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
    {g : Y → Z} {f : X → Y}
    (hg : IsBoundedMeasurable ν ξ g) (hf : IsBoundedMeasurable μ ν f) :
    IsBoundedMeasurable μ ξ (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  rcases hg.2 with ⟨M₁, hM₁_pos, hM₁⟩
  rcases hf.2 with ⟨M₂, hM₂_pos, hM₂⟩
  refine ⟨M₂ * M₁, mul_pos hM₂_pos hM₁_pos, fun s hs ↦ ?_⟩
  have h1 : μ ((g ∘ f) ⁻¹' s) ≤ ENNReal.ofReal M₂ * ν (g ⁻¹' s) :=
    hM₂ (g ⁻¹' s) (hg.1 hs)
  have h2 : ν (g ⁻¹' s) ≤ ENNReal.ofReal M₁ * ξ s := hM₁ s hs
  calc
    μ ((g ∘ f) ⁻¹' s)
        ≤ ENNReal.ofReal M₂ * ν (g ⁻¹' s) := h1
    _ ≤ ENNReal.ofReal M₂ * (ENNReal.ofReal M₁ * ξ s) := mul_le_mul_right h2 _
    _ = ENNReal.ofReal (M₂ * M₁) * ξ s := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hM₂_pos.le]

/-- A Motoyama–Tanaka bounded measurable function pushes `μ` forward to a measure absolutely
continuous with respect to `ν`. -/
theorem IsBoundedMeasurable.absolutelyContinuous_map {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : IsBoundedMeasurable μ ν f) : μ.map f ≪ ν := by
  rcases hf.2 with ⟨M, _, hM⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  rw [Measure.map_apply hf.1 hs]
  exact nonpos_iff_eq_zero.mp ((hM s hs).trans (by simp [hνs]))

end BoundedMeasurable

section CMS

/-- Bundled measured space `(X, F_X, μ)` as an object of the Motoyama–Tanaka category `CMS`. -/
structure MeasuredSpaceCat : Type (u + 1) where
  /-- Construct an object of `MeasuredSpaceCat` from a type, measurable space, and measure. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [str : MeasurableSpace carrier]
  /-- The measure equipped on `carrier`. -/
  measure : MeasureTheory.Measure carrier

namespace MeasuredSpaceCat

instance instCoeSortMeasuredSpaceCat : CoeSort MeasuredSpaceCat.{u} (Type u) :=
  ⟨MeasuredSpaceCat.carrier⟩

attribute [coe] MeasuredSpaceCat.carrier

instance instMeasurableSpace (X : MeasuredSpaceCat.{u}) : MeasurableSpace X :=
  X.str

/-- Simplification of the coercion of `MeasuredSpaceCat.of X μ` to `Type u`. -/
@[simp]
theorem coe_of (X : Type u) [MeasurableSpace X] (μ : Measure X) :
    (of X μ : Type u) = X :=
  rfl

end MeasuredSpaceCat

/-- A morphism in `MeasuredSpaceCat` (`CMS`): a Motoyama–Tanaka bounded measurable function between
measured spaces. -/
@[ext]
structure BoundedMeasurableHom (X Y : MeasuredSpaceCat.{u}) : Type u where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Measurability of the underlying function. -/
  measurable_toFun : Measurable toFun
  /-- Existence of a positive Motoyama–Tanaka bound `M > 0`. -/
  exists_bound : ∃ M : ℝ, 0 < M ∧
    ∀ s : Set Y, MeasurableSet s → X.measure (toFun ⁻¹' s) ≤ ENNReal.ofReal M * Y.measure s

namespace BoundedMeasurableHom

instance instFunLikeBoundedMeasurableHom (X Y : MeasuredSpaceCat.{u}) :
    FunLike (BoundedMeasurableHom X Y) X Y where
  coe f := f.toFun
  coe_injective _ _ h := BoundedMeasurableHom.ext h

/-- Coercing a constructed `BoundedMeasurableHom` recovers its underlying function. -/
@[simp]
theorem coe_mk {X Y : MeasuredSpaceCat.{u}} (f : X → Y) (hf : Measurable f)
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ s : Set Y, MeasurableSet s →
      X.measure (f ⁻¹' s) ≤ ENNReal.ofReal M * Y.measure s) :
    ((⟨f, hf, hb⟩ : BoundedMeasurableHom X Y) : X → Y) = f :=
  rfl

/-- `toFun` agrees with the `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe {X Y : MeasuredSpaceCat.{u}} (f : BoundedMeasurableHom X Y) :
    f.toFun = f :=
  rfl

/-- Injectivity of the coercion from `BoundedMeasurableHom X Y` into `X → Y`. -/
theorem coe_injective {X Y : MeasuredSpaceCat.{u}} :
    Function.Injective (fun f : BoundedMeasurableHom X Y ↦ (f : X → Y)) :=
  DFunLike.coe_injective

/-- Every `BoundedMeasurableHom` satisfies `IsBoundedMeasurable`. -/
theorem isBoundedMeasurable {X Y : MeasuredSpaceCat.{u}} (f : BoundedMeasurableHom X Y) :
    IsBoundedMeasurable X.measure Y.measure f :=
  ⟨f.measurable_toFun, f.exists_bound⟩

/-- Construct a `BoundedMeasurableHom` from an `IsBoundedMeasurable` proof. -/
def ofIsBoundedMeasurable {X Y : MeasuredSpaceCat.{u}} (f : X → Y)
    (hf : IsBoundedMeasurable X.measure Y.measure f) : BoundedMeasurableHom X Y where
  toFun := f
  measurable_toFun := hf.1
  exists_bound := hf.2

/-- Coercing `ofIsBoundedMeasurable f hf` recovers `f`. -/
@[simp]
theorem coe_ofIsBoundedMeasurable {X Y : MeasuredSpaceCat.{u}} (f : X → Y)
    (hf : IsBoundedMeasurable X.measure Y.measure f) :
    (ofIsBoundedMeasurable f hf : X → Y) = f :=
  rfl

/-- The identity `BoundedMeasurableHom`. -/
def id (X : MeasuredSpaceCat.{u}) : BoundedMeasurableHom X X :=
  ofIsBoundedMeasurable _root_.id (isBoundedMeasurable_id X.measure)

/-- Composition of `BoundedMeasurableHom`s. -/
def comp {X Y Z : MeasuredSpaceCat.{u}} (g : BoundedMeasurableHom Y Z)
    (f : BoundedMeasurableHom X Y) : BoundedMeasurableHom X Z :=
  ofIsBoundedMeasurable (g ∘ f) (g.isBoundedMeasurable.comp f.isBoundedMeasurable)

/-- Pointwise evaluation of the identity `BoundedMeasurableHom`. -/
@[simp]
theorem id_apply {X : MeasuredSpaceCat.{u}} (x : X) :
    BoundedMeasurableHom.id X x = x :=
  rfl

/-- Pointwise evaluation of the composition of `BoundedMeasurableHom`s. -/
@[simp]
theorem comp_apply {X Y Z : MeasuredSpaceCat.{u}} (g : BoundedMeasurableHom Y Z)
    (f : BoundedMeasurableHom X Y) (x : X) :
    (g.comp f) x = g (f x) :=
  rfl

end BoundedMeasurableHom

namespace MeasuredSpaceCat

instance instLargeCategory : LargeCategory MeasuredSpaceCat.{u} where
  Hom X Y := BoundedMeasurableHom X Y
  id X := BoundedMeasurableHom.id X
  comp f g := g.comp f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

instance instConcreteCategory : ConcreteCategory MeasuredSpaceCat.{u} BoundedMeasurableHom where
  hom f := f
  ofHom f := f
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Characterization of morphisms in `MeasuredSpaceCat` as `BoundedMeasurableHom`. -/
theorem hom_def (X Y : MeasuredSpaceCat.{u}) :
    (X ⟶ Y) = BoundedMeasurableHom X Y :=
  rfl

/-- Rescaling a measured space `X` by a positive scalar `c > 0` yields an isomorphic object
`(X, ENNReal.ofReal c • X.measure)` in `MeasuredSpaceCat`, using bound `c⁻¹ > 0` forward and
`2 * c > 0` for the inverse. -/
def scalingIso (X : MeasuredSpaceCat.{u}) {c : ℝ} (hc : 0 < c) :
    X ≅ ⟨X, ENNReal.ofReal c • X.measure⟩ where
  hom :=
    { toFun := id
      measurable_toFun := measurable_id
      exists_bound := ⟨c⁻¹, inv_pos.mpr hc, fun s _ ↦ by
        simp only [Set.preimage_id_eq, id_eq, smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]⟩ }
  inv :=
    { toFun := id
      measurable_toFun := measurable_id
      exists_bound := ⟨2 * c, mul_pos two_pos hc, fun s _ ↦ by
        simp only [Set.preimage_id_eq, id_eq, smul_apply, smul_eq_mul]
        have hle : ENNReal.ofReal c ≤ ENNReal.ofReal (2 * c) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        exact mul_le_mul_left hle (X.measure s)⟩ }
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

/-- Pointwise action of the forward morphism of `scalingIso`. -/
@[simp, grind =]
theorem scalingIso_hom_apply (X : MeasuredSpaceCat.{u}) {c : ℝ} (hc : 0 < c) (x : X) :
    (scalingIso X hc).hom x = x :=
  rfl

/-- Pointwise action of the inverse morphism of `scalingIso`. -/
@[simp, grind =]
theorem scalingIso_inv_apply (X : MeasuredSpaceCat.{u}) {c : ℝ} (hc : 0 < c) (x : X) :
    (scalingIso X hc).inv x = x :=
  rfl

end MeasuredSpaceCat

end CMS

section CPS

/-- The object property of `MeasuredSpaceCat` selecting probability spaces. -/
def isProbabilityMeasureProp : ObjectProperty MeasuredSpaceCat.{u} :=
  fun X ↦ IsProbabilityMeasure X.measure

/-- Unfolding of `isProbabilityMeasureProp`. -/
theorem isProbabilityMeasureProp_def (X : MeasuredSpaceCat.{u}) :
    isProbabilityMeasureProp X ↔ IsProbabilityMeasure X.measure :=
  Iff.rfl

/-- Simplification of `isProbabilityMeasureProp`. -/
@[simp, grind =]
theorem isProbabilityMeasureProp_iff (X : MeasuredSpaceCat.{u}) :
    isProbabilityMeasureProp X ↔ IsProbabilityMeasure X.measure :=
  Iff.rfl

/-- Bundled probability space `(X, F_X, P_X)` as an object of the category `CPS`. -/
structure ProbSpaceCat : Type (u + 1) where
  /-- Construct an object of `ProbSpaceCat` from a type, measurable space, and probability
  measure. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [str : MeasurableSpace carrier]
  /-- The probability measure on `carrier`. -/
  measure : MeasureTheory.Measure carrier
  [isProb : IsProbabilityMeasure measure]

namespace ProbSpaceCat

instance instCoeSortProbSpaceCat : CoeSort ProbSpaceCat.{u} (Type u) :=
  ⟨ProbSpaceCat.carrier⟩

attribute [coe] ProbSpaceCat.carrier

instance instMeasurableSpace (X : ProbSpaceCat.{u}) : MeasurableSpace X :=
  X.str

instance instIsProbabilityMeasure (X : ProbSpaceCat.{u}) : IsProbabilityMeasure X.measure :=
  X.isProb

/-- Simplification of the coercion of `ProbSpaceCat.of X μ` to `Type u`. -/
@[simp]
theorem coe_of (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (of X μ : Type u) = X :=
  rfl

/-- Underlying measured space of a probability space in `ProbSpaceCat`. -/
abbrev toMeasuredSpaceCat (X : ProbSpaceCat.{u}) : MeasuredSpaceCat.{u} :=
  ⟨X.carrier, X.measure⟩

instance instLargeCategory : LargeCategory ProbSpaceCat.{u} where
  Hom X Y := BoundedMeasurableHom X.toMeasuredSpaceCat Y.toMeasuredSpaceCat
  id X := BoundedMeasurableHom.id X.toMeasuredSpaceCat
  comp f g := g.comp f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

instance instConcreteCategory :
    ConcreteCategory ProbSpaceCat.{u}
      (fun X Y ↦ BoundedMeasurableHom X.toMeasuredSpaceCat Y.toMeasuredSpaceCat) where
  hom f := f
  ofHom f := f
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- In `ProbSpaceCat`, the function-space map `DFunLike.coe : (X ⟶ Y) → (X → Y)` is injective,
witnessing local smallness via embedding into `X → Y`. -/
theorem hom_coe_injective (X Y : ProbSpaceCat.{u}) :
    Function.Injective (fun f : X ⟶ Y ↦ (f : X → Y)) :=
  BoundedMeasurableHom.coe_injective

/-- Explicit embedding `(X ⟶ Y) ↪ (X → Y)` witnessing local smallness of `ProbSpaceCat`. -/
def homEmbedding (X Y : ProbSpaceCat.{u}) : (X ⟶ Y) ↪ (X → Y) where
  toFun f := f
  inj' := BoundedMeasurableHom.coe_injective

/-- Every hom-type `X ⟶ Y` in `ProbSpaceCat.{u}` is `u`-small, directly witnessing local
smallness via the injection into `X → Y`. -/
theorem small_hom (X Y : ProbSpaceCat.{u}) : Small.{u} (X ⟶ Y) :=
  small_of_injective (hom_coe_injective X Y)

end ProbSpaceCat

/-- The canonical inclusion functor from `ProbSpaceCat` (`CPS`) into `MeasuredSpaceCat` (`CMS`). -/
def probSpaceToMeasuredSpace : ProbSpaceCat.{u} ⥤ MeasuredSpaceCat.{u} where
  obj X := X.toMeasuredSpaceCat
  map f := f

/-- Object action of `probSpaceToMeasuredSpace`. -/
@[simp]
theorem probSpaceToMeasuredSpace_obj (X : ProbSpaceCat.{u}) :
    probSpaceToMeasuredSpace.obj X = X.toMeasuredSpaceCat :=
  rfl

/-- Morphism action of `probSpaceToMeasuredSpace`. -/
@[simp]
theorem probSpaceToMeasuredSpace_map {X Y : ProbSpaceCat.{u}} (f : X ⟶ Y) :
    probSpaceToMeasuredSpace.map f = f :=
  rfl

instance instFullProbSpaceToMeasuredSpace : (probSpaceToMeasuredSpace.{u}).Full where
  map_surjective f := ⟨f, rfl⟩

instance instFaithfulProbSpaceToMeasuredSpace : (probSpaceToMeasuredSpace.{u}).Faithful where
  map_injective h := h

instance instHasForget₂ProbSpaceMeasuredSpace :
    HasForget₂ ProbSpaceCat.{u} MeasuredSpaceCat.{u} where
  forget₂ := probSpaceToMeasuredSpace
  forget_comp := rfl

/-- Categorical equivalence between `ProbSpaceCat` (`CPS`) and the full subcategory
`isProbabilityMeasureProp.FullSubcategory` of `MeasuredSpaceCat` (`CMS`). -/
def probSpaceCatEquivFullSubcategory :
    ProbSpaceCat.{u} ≌ isProbabilityMeasureProp.{u}.FullSubcategory where
  functor :=
    { obj := fun X ↦ ⟨X.toMeasuredSpaceCat, X.isProb⟩
      map := fun f ↦ ObjectProperty.homMk f }
  inverse :=
    { obj := fun X ↦
        { carrier := X.obj.carrier
          str := X.obj.str
          measure := X.obj.measure
          isProb := X.property }
      map := fun f ↦ f.hom }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Object action of the forward functor of `probSpaceCatEquivFullSubcategory`. -/
@[simp]
theorem probSpaceCatEquivFullSubcategory_functor_obj (X : ProbSpaceCat.{u}) :
    probSpaceCatEquivFullSubcategory.functor.obj X = ⟨X.toMeasuredSpaceCat, X.isProb⟩ :=
  rfl

/-- Morphism action of the forward functor of `probSpaceCatEquivFullSubcategory`. -/
@[simp]
theorem probSpaceCatEquivFullSubcategory_functor_map {X Y : ProbSpaceCat.{u}} (f : X ⟶ Y) :
    (probSpaceCatEquivFullSubcategory.functor.map f).hom = f :=
  rfl

/-- Object action of the inverse functor of `probSpaceCatEquivFullSubcategory`. -/
@[simp]
theorem probSpaceCatEquivFullSubcategory_inverse_obj
    (X : isProbabilityMeasureProp.{u}.FullSubcategory) :
    (probSpaceCatEquivFullSubcategory.inverse.obj X).toMeasuredSpaceCat = X.obj :=
  rfl

/-- Morphism action of the inverse functor of `probSpaceCatEquivFullSubcategory`. -/
@[simp]
theorem probSpaceCatEquivFullSubcategory_inverse_map
    {X Y : isProbabilityMeasureProp.{u}.FullSubcategory} (f : X ⟶ Y) :
    probSpaceCatEquivFullSubcategory.inverse.map f = f.hom :=
  rfl

end CPS

section ForgetfulAndNormalization

/-- The forgetful functor `U : CPS ⥤ MeasCat` forgetting the probability measure and boundedness
witness while retaining the underlying measurable space and measurable function. -/
def probSpaceForgetToMeasCat : ProbSpaceCat.{u} ⥤ MeasCat.{u} where
  obj X := MeasCat.of X
  map f := ⟨f.toFun, f.measurable_toFun⟩

/-- Object action of `probSpaceForgetToMeasCat`. -/
theorem probSpaceForgetToMeasCat_obj (X : ProbSpaceCat.{u}) :
    probSpaceForgetToMeasCat.obj X = MeasCat.of X :=
  rfl

/-- Morphism action of `probSpaceForgetToMeasCat`. -/
theorem probSpaceForgetToMeasCat_map {X Y : ProbSpaceCat.{u}} (f : X ⟶ Y) :
    (probSpaceForgetToMeasCat.map f : MeasCat.of X ⟶ MeasCat.of Y) =
      ⟨f.toFun, f.measurable_toFun⟩ :=
  rfl

/-- Pointwise morphism action of `probSpaceForgetToMeasCat`. -/
@[simp, grind =]
theorem probSpaceForgetToMeasCat_map_apply {X Y : ProbSpaceCat.{u}} (f : X ⟶ Y) (x : X) :
    probSpaceForgetToMeasCat.map f x = f x :=
  rfl

instance instFaithfulProbSpaceForgetToMeasCat : (probSpaceForgetToMeasCat.{u}).Faithful where
  map_injective h := BoundedMeasurableHom.coe_injective (congrArg Subtype.val h)

instance instHasForget₂ProbSpaceMeasCat : HasForget₂ ProbSpaceCat.{u} MeasCat.{u} where
  forget₂ := probSpaceForgetToMeasCat
  forget_comp := rfl

/-- The forgetful functor `probSpaceForgetToMeasCat` is not full: the constant measurable map
`fun _ ↦ false` from `(Bool, δ_false)` to `(Bool, δ_true)` has no preimage in `ProbSpaceCat`. -/
theorem not_full_probSpaceForgetToMeasCat :
    ¬ ∃ f : ProbSpaceCat.of Bool (Measure.dirac false) ⟶
        ProbSpaceCat.of Bool (Measure.dirac true),
      probSpaceForgetToMeasCat.map f = ⟨fun _ : Bool ↦ false, measurable_const⟩ := by
  rintro ⟨f, hf⟩
  rcases f.exists_bound with ⟨M, _, hM⟩
  have hfn : f.toFun = fun _ ↦ false := congrArg Subtype.val hf
  have hbound := hM {false} (measurableSet_singleton false)
  rw [hfn] at hbound
  simp at hbound

/-- The object property on `MeasuredSpaceCat` selecting nonzero finite measured spaces (`0 < μ univ`
and `μ univ < ⊤`), repairing the domain of the canonical normalization functor. -/
def isFinitePosMeasureProp : ObjectProperty MeasuredSpaceCat.{u} :=
  fun X ↦ IsFiniteMeasure X.measure ∧ NeZero X.measure

/-- Unfolding of `isFinitePosMeasureProp`. -/
theorem isFinitePosMeasureProp_def (X : MeasuredSpaceCat.{u}) :
    isFinitePosMeasureProp X ↔ IsFiniteMeasure X.measure ∧ NeZero X.measure :=
  Iff.rfl

/-- Simplification of `isFinitePosMeasureProp`. -/
@[simp, grind =]
theorem isFinitePosMeasureProp_iff (X : MeasuredSpaceCat.{u}) :
    isFinitePosMeasureProp X ↔ IsFiniteMeasure X.measure ∧ NeZero X.measure :=
  Iff.rfl

/-- Normalizing a nonzero finite measure `μ` by `(μ Set.univ)⁻¹ • μ` produces a probability
measure. -/
theorem normalization_isProbabilityMeasure (X : isFinitePosMeasureProp.{u}.FullSubcategory) :
    IsProbabilityMeasure ((X.obj.measure Set.univ)⁻¹ • X.obj.measure) :=
  @MeasureTheory.isProbabilityMeasureSMul X.obj.carrier X.obj.str X.obj.measure
    X.property.1 X.property.2

/-- Any bounded measurable morphism `f : X ⟶ Y` between nonzero finite measured spaces remains
bounded measurable between their normalizations, with explicit constant
`M₁ = (Y.obj.measure Set.univ).toReal / (X.obj.measure Set.univ).toReal * M > 0`. -/
theorem normalization_isBoundedMeasurable
    {X Y : isFinitePosMeasureProp.{u}.FullSubcategory} (f : X ⟶ Y) :
    IsBoundedMeasurable
      ((X.obj.measure Set.univ)⁻¹ • X.obj.measure)
      ((Y.obj.measure Set.univ)⁻¹ • Y.obj.measure)
      f.hom := by
  refine ⟨f.hom.measurable_toFun, ?_⟩
  rcases f.hom.exists_bound with ⟨M, hM_pos, hM⟩
  have hX_fin : IsFiniteMeasure X.obj.measure := X.property.1
  have hX_nz : NeZero X.obj.measure := X.property.2
  have hY_fin : IsFiniteMeasure Y.obj.measure := Y.property.1
  have hY_nz : NeZero Y.obj.measure := Y.property.2
  have hX_ne_zero : X.obj.measure Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hX_nz.ne
  have hX_ne_top : X.obj.measure Set.univ ≠ ⊤ := measure_ne_top _ _
  have hY_ne_zero : Y.obj.measure Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hY_nz.ne
  have hY_ne_top : Y.obj.measure Set.univ ≠ ⊤ := measure_ne_top _ _
  have ha_pos : 0 < (X.obj.measure Set.univ).toReal :=
    ENNReal.toReal_pos hX_ne_zero hX_ne_top
  have hb_pos : 0 < (Y.obj.measure Set.univ).toReal :=
    ENNReal.toReal_pos hY_ne_zero hY_ne_top
  let M₁ : ℝ := (Y.obj.measure Set.univ).toReal / (X.obj.measure Set.univ).toReal * M
  have hM₁_pos : 0 < M₁ := mul_pos (div_pos hb_pos ha_pos) hM_pos
  refine ⟨M₁, hM₁_pos, fun s hs ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul]
  have hM_step : (X.obj.measure Set.univ)⁻¹ * X.obj.measure (f.hom ⁻¹' s) ≤
      (X.obj.measure Set.univ)⁻¹ * (ENNReal.ofReal M * Y.obj.measure s) :=
    mul_le_mul_right (hM s hs) _
  have hcoeff : ENNReal.ofReal M₁ * (Y.obj.measure Set.univ)⁻¹ =
      (X.obj.measure Set.univ)⁻¹ * ENNReal.ofReal M := by
    have ha_ofReal : ENNReal.ofReal (X.obj.measure Set.univ).toReal = X.obj.measure Set.univ :=
      ENNReal.ofReal_toReal hX_ne_top
    have hb_ofReal : ENNReal.ofReal (Y.obj.measure Set.univ).toReal = Y.obj.measure Set.univ :=
      ENNReal.ofReal_toReal hY_ne_top
    rw [← ha_ofReal, ← hb_ofReal, ← ENNReal.ofReal_inv_of_pos ha_pos,
      ← ENNReal.ofReal_inv_of_pos hb_pos,
      ← ENNReal.ofReal_mul (mul_pos (div_pos hb_pos ha_pos) hM_pos).le,
      ← ENNReal.ofReal_mul (inv_pos.mpr ha_pos).le]
    congr 1
    change (Y.obj.measure Set.univ).toReal / (X.obj.measure Set.univ).toReal * M *
      (Y.obj.measure Set.univ).toReal⁻¹ = (X.obj.measure Set.univ).toReal⁻¹ * M
    field_simp [hb_pos.ne', ha_pos.ne']
  calc
    (X.obj.measure Set.univ)⁻¹ * X.obj.measure (f.hom ⁻¹' s)
        ≤ (X.obj.measure Set.univ)⁻¹ * (ENNReal.ofReal M * Y.obj.measure s) := hM_step
    _ = ((X.obj.measure Set.univ)⁻¹ * ENNReal.ofReal M) * Y.obj.measure s := by
      rw [mul_assoc]
    _ = (ENNReal.ofReal M₁ * (Y.obj.measure Set.univ)⁻¹) * Y.obj.measure s := by
      rw [hcoeff]
    _ = ENNReal.ofReal M₁ * ((Y.obj.measure Set.univ)⁻¹ * Y.obj.measure s) := by
      rw [mul_assoc]

/-- The repaired canonical normalization functor `N : CMSFinitePos ⥤ CPS` sending a nonzero finite
measured space `(X, μ)` to `(X, (μ univ)⁻¹ • μ)`. -/
def normalizationFunctor : isFinitePosMeasureProp.{u}.FullSubcategory ⥤ ProbSpaceCat.{u} where
  obj X :=
    @ProbSpaceCat.of X.obj.carrier X.obj.str ((X.obj.measure Set.univ)⁻¹ • X.obj.measure)
      (normalization_isProbabilityMeasure X)
  map f :=
    BoundedMeasurableHom.ofIsBoundedMeasurable f.hom (normalization_isBoundedMeasurable f)
  map_id _ := BoundedMeasurableHom.ext rfl
  map_comp _ _ := BoundedMeasurableHom.ext rfl

/-- The normalized measure on `normalizationFunctor.obj X` is `(X.obj.measure Set.univ)⁻¹ •
X.obj.measure`. -/
@[simp]
theorem normalizationFunctor_obj_measure (X : isFinitePosMeasureProp.{u}.FullSubcategory) :
    (normalizationFunctor.obj X).measure = (X.obj.measure Set.univ)⁻¹ • X.obj.measure :=
  rfl

/-- Pointwise action of `normalizationFunctor.map f`. -/
@[simp]
theorem normalizationFunctor_map_apply {X Y : isFinitePosMeasureProp.{u}.FullSubcategory}
    (f : X ⟶ Y) (x : X.obj) :
    normalizationFunctor.map f x = f.hom x :=
  rfl

/-- Normalization acts as the identity on objects that already carry a probability measure. -/
theorem normalizationFunctor_obj_of_isProbabilityMeasure
    (X : isFinitePosMeasureProp.{u}.FullSubcategory) [IsProbabilityMeasure X.obj.measure] :
    (normalizationFunctor.obj X).measure = X.obj.measure := by
  rw [normalizationFunctor_obj_measure, measure_univ, inv_one, one_smul]

/-- Scaling a nonzero finite measured space by `c > 0` leaves its normalized probability measure
unchanged. -/
theorem normalizationFunctor_scaling_invariant
    (X : isFinitePosMeasureProp.{u}.FullSubcategory) {c : ℝ} (hc : 0 < c) :
    ((ENNReal.ofReal c • X.obj.measure) Set.univ)⁻¹ • (ENNReal.ofReal c • X.obj.measure) =
      (normalizationFunctor.obj X).measure := by
  have hX_fin : IsFiniteMeasure X.obj.measure := X.property.1
  have hc_ne_zero : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hX_ne_top : X.obj.measure Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [normalizationFunctor_obj_measure, smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl hc_ne_zero) (Or.inl hc_ne_top), smul_smul,
    mul_right_comm, ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top, one_mul]

/-- Erratum obstruction on the zero measure: `(0 : Measure Bool)` is a finite measure with total
mass `0`, and no scalar multiple `c • (0 : Measure Bool)` (`c : ℝ≥0∞`) is a probability
measure. -/
theorem zeroMeasure_normalization_not_isProbabilityMeasure :
    IsFiniteMeasure (0 : Measure Bool) ∧
      (0 : Measure Bool) Set.univ = 0 ∧
      ∀ c : ℝ≥0∞, ¬ IsProbabilityMeasure (c • (0 : Measure Bool)) := by
  refine ⟨inferInstance, rfl, fun c h ↦ ?_⟩
  have h1 : (c • (0 : Measure Bool)) Set.univ = 1 := @measure_univ _ _ _ h
  simp at h1

/-- Erratum obstruction on infinite measures: counting measure on `ℕ` has total mass `⊤`, and no
scalar multiple `c • (Measure.count : Measure ℕ)` (`c : ℝ≥0∞`) is a probability measure (total
mass is `0` when `c = 0` and `⊤` when `c ≠ 0`). -/
theorem countNat_normalization_not_isProbabilityMeasure :
    (Measure.count : Measure ℕ) Set.univ = ⊤ ∧
      ∀ c : ℝ≥0∞, ¬ IsProbabilityMeasure (c • (Measure.count : Measure ℕ)) := by
  have huniv : (Measure.count : Measure ℕ) Set.univ = ⊤ := by
    rw [Measure.count_univ]
    simp
  refine ⟨huniv, fun c h ↦ ?_⟩
  have h1 : (c • (Measure.count : Measure ℕ)) Set.univ = 1 := @measure_univ _ _ _ h
  rw [smul_apply, smul_eq_mul, huniv] at h1
  rcases eq_or_ne c 0 with rfl | hc
  · simp at h1
  · rw [ENNReal.mul_top hc] at h1
    exact ENNReal.top_ne_one h1

section NormalizationBoolWitness

/-- Concrete finite nonzero non-probability measure `2 δ_false + 2 δ_true` on `Bool`. -/
def boolTwoTwoMeasure : Measure Bool :=
  (2 : ℝ≥0∞) • Measure.dirac false + (2 : ℝ≥0∞) • Measure.dirac true

/-- Total mass of `boolTwoTwoMeasure` on `Bool` is `4`. -/
theorem boolTwoTwoMeasure_univ : boolTwoTwoMeasure Set.univ = 4 := by
  simp only [boolTwoTwoMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  norm_num

/-- `boolTwoTwoMeasure` is not already a probability measure. -/
theorem not_isProbabilityMeasure_boolTwoTwo : ¬ IsProbabilityMeasure boolTwoTwoMeasure := by
  intro h
  have h1 : boolTwoTwoMeasure Set.univ = 1 := @measure_univ _ _ _ h
  rw [boolTwoTwoMeasure_univ] at h1
  norm_num at h1

/-- `boolTwoTwoMeasure` is a nonzero finite measure. -/
theorem isFinitePos_boolTwoTwo :
    isFinitePosMeasureProp (MeasuredSpaceCat.of Bool boolTwoTwoMeasure) := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · rw [boolTwoTwoMeasure_univ]
    exact ENNReal.ofNat_lt_top
  · intro h0
    dsimp at h0
    have h4 : boolTwoTwoMeasure Set.univ = 4 := boolTwoTwoMeasure_univ
    rw [h0] at h4
    simp at h4

/-- Bundled witness object `(Bool, 2 δ_false + 2 δ_true)` in
`isFinitePosMeasureProp.FullSubcategory`. -/
def boolTwoTwoFinitePos : isFinitePosMeasureProp.{0}.FullSubcategory :=
  ⟨MeasuredSpaceCat.of Bool boolTwoTwoMeasure, isFinitePos_boolTwoTwo⟩

/-- Normalization of `boolTwoTwoFinitePos` is a probability measure. -/
theorem normalization_boolTwoTwo_isProb :
    IsProbabilityMeasure (normalizationFunctor.obj boolTwoTwoFinitePos).measure :=
  (normalizationFunctor.obj boolTwoTwoFinitePos).isProb

/-- Normalization sends `2 δ_false + 2 δ_true` to mass `1/2` on `{false}`. -/
theorem normalization_boolTwoTwo_false :
    (normalizationFunctor.obj boolTwoTwoFinitePos).measure {false} = 2⁻¹ := by
  rw [normalizationFunctor_obj_measure]
  change (boolTwoTwoMeasure Set.univ)⁻¹ * boolTwoTwoMeasure {false} = 2⁻¹
  rw [boolTwoTwoMeasure_univ]
  simp only [boolTwoTwoMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton false), mul_one,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem,
    Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true, mul_zero, add_zero]
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
    (Or.inl ENNReal.ofNat_ne_top), mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
    ENNReal.ofNat_ne_top, mul_one]

/-- Normalization sends `2 δ_false + 2 δ_true` to mass `1/2` on `{true}`. -/
theorem normalization_boolTwoTwo_true :
    (normalizationFunctor.obj boolTwoTwoFinitePos).measure {true} = 2⁻¹ := by
  rw [normalizationFunctor_obj_measure]
  change (boolTwoTwoMeasure Set.univ)⁻¹ * boolTwoTwoMeasure {true} = 2⁻¹
  rw [boolTwoTwoMeasure_univ]
  simp only [boolTwoTwoMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton true), mul_one,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem,
    Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true, mul_zero, zero_add]
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
    (Or.inl ENNReal.ofNat_ne_top), mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
    ENNReal.ofNat_ne_top, mul_one]

end NormalizationBoolWitness

end ForgetfulAndNormalization

end Papers.arxiv_2111_13837
