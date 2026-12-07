module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussain Rashed, "The Stone's Representation Theorems and compactifications of a discrete space",
arXiv:2112.07821 (v1, 2021-12-14), https://arxiv.org/abs/2112.07821. Original paper copyright (c)
2021 Hussain Rashed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Topology.Compactification.StoneCechChar
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2112_07821.BooleanAlgebras
public import Papers.arxiv_2112_07821.BooleanRingSpectrum
public import Papers.arxiv_2112_07821.StoneRepresentations
public import Papers.arxiv_2112_07821.StoneSpaces

import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval

/-!
# Compactifications of a Discrete Space via Sub-Boolean Algebras

This module formalizes Section 6 (including Subsections 6.1 and 6.2) of Hussain Rashed's paper
*"The Stone's Representation Theorems and compactifications of a discrete space"*
(`arXiv:2112.07821v2`). It covers point ultrafilters `pointUltrafilter ℬ x`, separation of points
`SeparatesPoints`, sharp singleton-membership criteria (`∀ x, {x} ∈ ℬ`) for discreteness and
`IsHausdorffCompactification`, end and one-point compactifications (`commensuratedSubalgebra`,
`finiteCofiniteSubalgebra`, `OnePoint X`), filter convergence and pushforward filters
(`PFilterConverges`, `nhdsPFilter`, `pushforwardPFilter`), Stone--Čech compactifications via
`StoneSpectrum (Set X)`, `homSet (Set X)`, and `PrimeSpectrum (AsBoolRing (Set X))`,
non-metrizability for infinite discrete spaces, classification of totally disconnected
compactifications, domination via literal inclusion `ℬZ ≤ ℬY`, and counterexamples for all seven
source statement discrepancies.

## Main declarations

In namespace `Papers.arxiv_2112_07821`: `pointUltrafilter`,
`denseRange_pointUltrafilter`, `SeparatesPoints`, `injective_pointUltrafilter_iff_separatesPoints`,
`discreteTopology_range_pointUltrafilter_iff_singleton_mem`,
`isHausdorffCompactification_pointUltrafilter_iff`,
`counterexample_separatesPoints_not_discrete_and_not_compactification`, `finiteCofiniteSubalgebra`,
`clopensOnePointOrderIsoFiniteCofinite`, `stoneSpectrumFiniteCofiniteCompactificationEquivOnePoint`,
`counterexample_onePoint_finite_not_compactification`,
`PFilterConverges`, `nhdsPFilter`, `pushforwardPFilter`,
`counterexample_imageFilter_not_upwardClosed`, `continuous_iff_forall_pfilterConverges`,
`stoneSpectrumPowerset_universalProperty`, `stoneSpectrumPowersetCompactificationEquivStoneCech`,
`stoneCechHomeomorphStoneSpectrumPowerset`, `stoneCechHomeomorphHomSetPowerset`,
`stoneCechHomeomorphPrimeSpectrumPowerset`, `totallyDisconnectedSpace_stoneCech_of_discrete`,
`not_metrizableSpace_stoneCech_of_infinite_discrete`,
`counterexample_discrete_compactification_not_totallyDisconnected`,
`exists_subalgebra_compactificationEquiv_of_totallyDisconnected`,
`exists_isHausdorffCompactification_totallyDisconnected_iff`, `Dominates`,
`dominates_stoneSpectrum_iff_le`, `counterexample_isomorphic_subalgebras_not_dominates`.

## Source correspondence

From `main.tex` (Section 6, `arXiv:2112.07821v2`, lines 631–753):

- Lemma 6.1 (`\label{DenseSupOfStone}`, lines 633–638): `pointUltrafilter`,
  `mem_pointUltrafilter_iff`, `denseRange_pointUltrafilter`,
  `counterexample_separatesPoints_not_discrete_and_not_compactification`,
  `discreteTopology_range_pointUltrafilter_of_singleton_mem`,
  `discreteTopology_range_pointUltrafilter_iff_singleton_mem`.
- Definition 6.2 (lines 639–641): `SeparatesPoints`, `separatesPoints_def`, `separatesPoints_iff`.
- Theorem 6.3 (`\label{BooleanThatSepPointsDetrComption}`, lines 642–651):
  `injective_pointUltrafilter_iff_separatesPoints`, `separatesPoints_of_singleton_mem`,
  `counterexample_separatesPoints_not_discrete_and_not_compactification`,
  `isHausdorffCompactification_pointUltrafilter_iff`,
  `isHausdorffCompactification_pointUltrafilter_of_singleton_mem`.
- Example 6.4 (lines 652–654): `separatesPoints_commensuratedSubalgebra`,
  `isHausdorffCompactification_commensuratedSubalgebra`.
- Example 6.5 & Theorem 6.6 (Subsection 6.1, lines 655–665): `finiteCofiniteSubalgebra`,
  `finiteCofiniteSubalgebra_def`, `mem_finiteCofiniteSubalgebra_iff`,
  `singleton_mem_finiteCofiniteSubalgebra`, `separatesPoints_finiteCofiniteSubalgebra`,
  `isHausdorffCompactification_finiteCofinite`, `clopensOnePointOrderIsoFiniteCofinite`,
  `stoneSpectrumFiniteCofiniteCompactificationEquivOnePoint`,
  `counterexample_onePoint_finite_not_compactification`.
- Definition 6.7 & Example 6.8 (lines 669–674): `PFilterConverges`, `pfilterConverges_def`,
  `pfilterConverges_iff`, `pfilterConverges_iff_forall_mem`, `nhdsPFilter`, `mem_nhdsPFilter_iff`,
  `pfilterConverges_nhdsPFilter`, `pfilterConverges_iff_nhdsPFilter_le`.
- Lemma 6.9 & Lemma 6.10 (`\label{CharOfContByFiltersConv}`, lines 675–694):
  `counterexample_imageFilter_not_upwardClosed`, `pushforwardPFilter`, `mem_pushforwardPFilter_iff`,
  `isUltrafilter_pushforwardPFilter`, `coe_pushforwardPFilter_eq_image_of_surjective`,
  `continuous_iff_forall_pfilterConverges`.
- Theorem 6.11 (`\label{StoneChecCompOfDiscSpace}`, lines 695–708):
  `isHausdorffCompactification_principalPowersetUltrafilter`, `sInter_closure_image_eq_singleton`,
  `closure_image_basicSet_eq_closure_image`, `stoneSpectrumPowerset_universalProperty`,
  `stoneSpectrumPowersetCompactificationEquivStoneCech`.
- Corollary 6.12 (`\label{WaysToConsSTCompOfDiscrete}`, lines 709–719):
  `totallyDisconnectedSpace_stoneCech_of_discrete`, `stoneCechHomeomorphStoneSpectrumPowerset`,
  `stoneCechHomeomorphHomSetPowerset`, `stoneCechHomeomorphPrimeSpectrumPowerset`,
  `asBoolRing_powerset_ops`.
- Corollary 6.13, Theorem 6.14, Theorem 6.15,
  and Corollary 6.16 (lines 720–745):
  `counterexample_discrete_compactification_not_totallyDisconnected`,
  `not_metrizableSpace_stoneCech_of_infinite_discrete`,
  `not_metrizableSpace_stoneSpectrum_powerset_of_infinite`,
  `exists_subalgebra_compactificationEquiv_of_totallyDisconnected`,
  `exists_isHausdorffCompactification_totallyDisconnected_iff`.
- Domination definition & Theorem 6.17 (lines 746–753): `Dominates`, `dominates_def`,
  `dominates_iff`, `dominates_stoneSpectrum_iff_le`,
  `counterexample_isomorphic_subalgebras_not_dominates`.

## Formalization Notes

In `main.tex` (`arXiv:2112.07821v2`), Section 6 has seven statement
discrepancies (documented in full in `README.md#formalization-notes`):

1. **Lemma 6.1 (`\label{DenseSupOfStone}`, lines 633–638)**: Implicitly assumes `{x} ∈ ℬ`. For
   `ℬ = clopenSubalgebra (ℕ → Bool)`, `ℬ` separates points yet `{F_x : x ∈ X}` is not discrete
   (`counterexample_separatesPoints_not_discrete_and_not_compactification`). Under
   `SeparatesPoints ℬ`, discreteness holds iff `∀ x, {x} ∈ ℬ`
   (`discreteTopology_range_pointUltrafilter_iff_singleton_mem`).
2. **Theorem 6.3 (`\label{BooleanThatSepPointsDetrComption}`, lines 642–651)**: `SeparatesPoints ℬ`
   does not make `pointUltrafilter ℬ` an open embedding of discrete `X`
   (`counterexample_separatesPoints_not_discrete_and_not_compactification`); the sharp condition
   is `∀ x, {x} ∈ ℬ` (`isHausdorffCompactification_pointUltrafilter_iff`).
3. **Theorem 6.6 (Subsection 6.1, lines 660–665)**: Requires `X` to be infinite (`[Infinite X]`);
   for a finite nonempty discrete space `X`, the adjoined point `∞` in `OnePoint X` is isolated so
   `X` is not dense in `OnePoint X` and `OnePoint X` is not homeomorphic to
   `StoneSpectrum (finiteCofiniteSubalgebra X)`
   (`counterexample_onePoint_finite_not_compactification`).
4. **Lemma 6.9 (lines 675–686)**: `{f(A) : A ∈ F}` fails upward closure when `f` is not
   surjective (`counterexample_imageFilter_not_upwardClosed`). The genuine pushforward is
   `pushforwardPFilter f F`, agreeing with images when `f` is surjective
   (`coe_pushforwardPFilter_eq_image_of_surjective`).
5. **Corollary 6.13 (lines 720–725)**: Quotients of totally disconnected compact Hausdorff spaces
   need not be totally disconnected (witnessed by
   `counterexample_discrete_compactification_not_totallyDisconnected`).
6. **Theorem 6.15 & Corollary 6.16 (lines 734–745)**: Require `Y` to be totally disconnected and
   `∀ x, {x} ∈ ℬ` (`exists_subalgebra_compactificationEquiv_of_totallyDisconnected`,
   `exists_isHausdorffCompactification_totallyDisconnected_iff`).
7. **Theorem 6.17 (lines 747–753)**: Abstract isomorphism of `ℬ_Z` onto a subalgebra of `ℬ_Y`
   does not yield domination fixing `X` (`counterexample_isomorphic_subalgebras_not_dominates`);
   domination holds iff `ℬ_Z ≤ ℬ_Y` (`dominates_stoneSpectrum_iff_le`).
-/

@[expose] public section

namespace Papers.arxiv_2112_07821

open Filter Set Topology

/-! ### Point ultrafilters, separation of points, and Stone compactifications -/

section PointUltrafilters

/-- The point ultrafilter `F_x = {A ∈ ℬ | x ∈ A}` in `StoneSpectrum ℬ`. -/
def pointUltrafilter {X : Type*} (ℬ : BooleanSubalgebra (Set X)) (x : X) : StoneSpectrum ℬ :=
  StoneSpectrum.comap ℬ.subtype (principalPowersetUltrafilter x)

/-- Membership in `pointUltrafilter ℬ x` is equivalent to `x ∈ (A : Set X)`. -/
@[simp, grind =]
theorem mem_pointUltrafilter_iff {X : Type*} {ℬ : BooleanSubalgebra (Set X)} {x : X} {A : ℬ} :
    A ∈ pointUltrafilter ℬ x ↔ x ∈ (A : Set X) :=
  StoneSpectrum.mem_comap.trans mem_principalPowersetUltrafilter_iff

/-- For every sub-Boolean algebra `ℬ` of `Set X`, `{pointUltrafilter ℬ x | x : X}` is dense in
`StoneSpectrum ℬ`. -/
theorem denseRange_pointUltrafilter {X : Type*} (ℬ : BooleanSubalgebra (Set X)) :
    DenseRange (pointUltrafilter ℬ) := fun F ↦ by
  rw [mem_closure_iff]; intro U hU hFU
  obtain ⟨_, ⟨A, rfl⟩, hFA, hAU⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hFU hU
  have hAne : (A : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun hemp ↦ F.bot_notMem ((Subtype.ext hemp : A = ⊥) ▸ hFA)
  obtain ⟨x, hxA⟩ := hAne
  exact ⟨pointUltrafilter ℬ x, hAU (mem_pointUltrafilter_iff.mpr hxA), x, rfl⟩

/-- `ℬ` separates points of `X` if distinct points are separated by some member `A ∈ ℬ`. -/
def SeparatesPoints {X : Type*} (ℬ : BooleanSubalgebra (Set X)) : Prop :=
  ∀ x y : X, x ≠ y → ∃ A ∈ ℬ, x ∈ A ∧ y ∉ A

/-- Definitional unfolding of `SeparatesPoints`. -/
theorem separatesPoints_def {X : Type*} (ℬ : BooleanSubalgebra (Set X)) :
    SeparatesPoints ℬ = ∀ x y : X, x ≠ y → ∃ A ∈ ℬ, x ∈ A ∧ y ∉ A := rfl

/-- Equivalence characterization of `SeparatesPoints`. -/
@[simp, grind =]
theorem separatesPoints_iff {X : Type*} (ℬ : BooleanSubalgebra (Set X)) :
    SeparatesPoints ℬ ↔ ∀ x y : X, x ≠ y → ∃ A ∈ ℬ, x ∈ A ∧ y ∉ A := Iff.rfl

/-- `pointUltrafilter ℬ` is injective if and only if `ℬ` separates points of `X`. -/
theorem injective_pointUltrafilter_iff_separatesPoints {X : Type*}
    (ℬ : BooleanSubalgebra (Set X)) :
    Function.Injective (pointUltrafilter ℬ) ↔ SeparatesPoints ℬ := by
  refine ⟨fun hinj x y hxy ↦ ?_, fun hsep x y hxy ↦ ?_⟩
  · have hne : pointUltrafilter ℬ x ≠ pointUltrafilter ℬ y := fun h ↦ hxy (hinj h)
    by_contra hnone; push Not at hnone
    apply hne; apply SetLike.ext; intro A
    rw [mem_pointUltrafilter_iff, mem_pointUltrafilter_iff]
    refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · by_contra hy; exact hy (hnone A A.2 hx)
    · by_contra hx; have hx' : x ∈ (A : Set X)ᶜ := hx
      exact (hnone (A : Set X)ᶜ (ℬ.compl_mem A.2) hx') hy
  · by_contra hne
    obtain ⟨A, hA, hx, hy⟩ := hsep x y hne
    have hmem : (⟨A, hA⟩ : ℬ) ∈ pointUltrafilter ℬ x := mem_pointUltrafilter_iff.mpr hx
    rw [hxy, mem_pointUltrafilter_iff] at hmem; exact hy hmem

/-- Any sub-Boolean algebra of `Set X` containing all singletons separates points of `X`. -/
theorem separatesPoints_of_singleton_mem {X : Type*} {ℬ : BooleanSubalgebra (Set X)}
    (h : ∀ x : X, ({x} : Set X) ∈ ℬ) : SeparatesPoints ℬ := fun x _ hxy ↦
  ⟨{x}, h x, rfl, fun hy ↦ hxy (Set.mem_singleton_iff.mp hy).symm⟩

private lemma basicSet_singleton_eq {X : Type*} (ℬ : BooleanSubalgebra (Set X)) {x : X}
    (hx : ({x} : Set X) ∈ ℬ) :
    StoneSpectrum.basicSet (⟨{x}, hx⟩ : ℬ) = {pointUltrafilter ℬ x} := by
  ext F; simp only [StoneSpectrum.mem_basicSet, Set.mem_singleton_iff]
  refine ⟨fun hFx ↦ ?_, fun hF ↦ hF ▸ mem_pointUltrafilter_iff.mpr rfl⟩
  apply SetLike.ext; intro A; rw [mem_pointUltrafilter_iff]
  refine ⟨fun hFA ↦ ?_, fun hxA ↦ F.mem_of_le (Set.singleton_subset_iff.mpr hxA) hFx⟩
  have hinter : (⟨{x}, hx⟩ ⊓ A : ℬ) ∈ F := F.inf_mem_iff.mpr ⟨hFx, hFA⟩
  by_contra hxA
  exact F.bot_notMem ((Subtype.ext (Set.singleton_inter_eq_empty.mpr hxA) :
    (⟨{x}, hx⟩ ⊓ A : ℬ) = ⊥) ▸ hinter)

/-- If every singleton `{x}` belongs to `ℬ`, then `Set.range (pointUltrafilter ℬ)` is a dense
discrete subspace of `StoneSpectrum ℬ`. -/
theorem discreteTopology_range_pointUltrafilter_of_singleton_mem {X : Type*}
    {ℬ : BooleanSubalgebra (Set X)} (h : ∀ x : X, ({x} : Set X) ∈ ℬ) :
    DenseRange (pointUltrafilter ℬ) ∧ DiscreteTopology (Set.range (pointUltrafilter ℬ)) := by
  refine ⟨denseRange_pointUltrafilter ℬ, discreteTopology_iff_isOpen_singleton.mpr ?_⟩
  rintro ⟨F, x, rfl⟩; rw [isOpen_induced_iff]
  refine ⟨StoneSpectrum.basicSet (⟨{x}, h x⟩ : ℬ), StoneSpectrum.isOpen_basicSet _, ?_⟩
  ext ⟨G, y, rfl⟩
  rw [Set.mem_preimage, basicSet_singleton_eq ℬ (h x), Set.mem_singleton_iff,
    Set.mem_singleton_iff, Subtype.ext_iff]

/-- Under `SeparatesPoints ℬ`, `Set.range (pointUltrafilter ℬ)` is discrete if and only if every
singleton `{x}` belongs to `ℬ`. -/
theorem discreteTopology_range_pointUltrafilter_iff_singleton_mem {X : Type*}
    {ℬ : BooleanSubalgebra (Set X)} (hsep : SeparatesPoints ℬ) :
    DiscreteTopology (Set.range (pointUltrafilter ℬ)) ↔ ∀ x : X, ({x} : Set X) ∈ ℬ := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ (discreteTopology_range_pointUltrafilter_of_singleton_mem h).2⟩
  have hopen : IsOpen ({(⟨pointUltrafilter ℬ x, Set.mem_range_self x⟩ :
      Set.range (pointUltrafilter ℬ))}) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen; obtain ⟨U, hUopen, hUpre⟩ := hopen
  have hxU : pointUltrafilter ℬ x ∈ U := by
    have hxpre : (⟨pointUltrafilter ℬ x, Set.mem_range_self x⟩ :
        Set.range (pointUltrafilter ℬ)) ∈ Subtype.val ⁻¹' U := hUpre ▸ Set.mem_singleton _
    exact hxpre
  obtain ⟨_, ⟨A, rfl⟩, hxA, hAU⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hxU hUopen
  have hAeq : (A : Set X) = {x} := by
    ext y; refine ⟨fun hyA ↦ ?_, fun hyx ↦ ?_⟩
    · have hyU : (⟨pointUltrafilter ℬ y, Set.mem_range_self y⟩ :
          Set.range (pointUltrafilter ℬ)) ∈ Subtype.val ⁻¹' U :=
        hAU (mem_pointUltrafilter_iff.mpr hyA)
      rw [hUpre, Set.mem_singleton_iff, Subtype.ext_iff] at hyU
      exact (injective_pointUltrafilter_iff_separatesPoints ℬ).mpr hsep hyU
    · rw [Set.mem_singleton_iff.mp hyx]; exact mem_pointUltrafilter_iff.mp hxA
  exact hAeq ▸ A.2

private lemma image_eq_biUnion_singleton {α β : Type*} (f : α → β) (s : Set α) :
    f '' s = ⋃ x ∈ s, {f x} := by
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ Set.mem_iUnion₂.mpr ⟨x, hx, hxy.symm⟩,
    fun h ↦ by obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp h; exact ⟨x, hx, hyx.symm⟩⟩

private lemma separatesPoints_clopenSubalgebra_cantor :
    SeparatesPoints (clopenSubalgebra (ℕ → Bool)) := fun x y hne ↦ by
  obtain ⟨n, hnx⟩ := Function.ne_iff.mp hne
  exact ⟨(fun f : ℕ → Bool ↦ f n) ⁻¹' {x n}, (mem_clopenSubalgebra (ℕ → Bool)).mpr
    ((isClopen_discrete {x n}).preimage (continuous_apply n)), rfl, hnx.symm⟩

private lemma not_singleton_mem_clopenSubalgebra_cantor :
    ¬ ∀ x : ℕ → Bool, ({x} : Set (ℕ → Bool)) ∈ clopenSubalgebra (ℕ → Bool) := by
  intro hsing; let x₀ : ℕ → Bool := fun _ ↦ false
  have hx₀_open : IsOpen ({x₀} : Set (ℕ → Bool)) :=
    ((mem_clopenSubalgebra (ℕ → Bool)).mp (hsing x₀)).isOpen
  rw [isOpen_pi_iff] at hx₀_open; obtain ⟨s, u, hsu⟩ := hx₀_open x₀ rfl
  obtain ⟨n, hns⟩ := Infinite.exists_notMem_finset s
  let y : ℕ → Bool := fun k ↦ if k = n then true else false
  have hy_pi : y ∈ (s : Set ℕ).pi u := fun k hks ↦ by
    have hkn : k ≠ n := fun h ↦ hns (h ▸ hks)
    have hyeq : y k = x₀ k := by simp [y, x₀, hkn]
    exact hyeq ▸ (hsu.1 k hks).2
  have htrue : y n = x₀ n := congrFun (Set.mem_singleton_iff.mp (hsu.2 hy_pi)) n
  simp [y, x₀] at htrue

private lemma not_isHausdorffCompactification_of_not_discrete_range {α β : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β] {f : α → β}
    (hnd : ¬ DiscreteTopology (Set.range f)) : ¬ TopologicalSpace.IsHausdorffCompactification f :=
  fun h ↦ hnd h.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology

/-- Counterexample showing that `SeparatesPoints ℬ` alone implies neither discreteness of
`Set.range (pointUltrafilter ℬ)` nor that `pointUltrafilter ℬ` is a Hausdorff compactification of
discrete `X`: on the Cantor space `ℕ → Bool`, its clopen subalgebra separates points, yet no
singleton is clopen. -/
theorem counterexample_separatesPoints_not_discrete_and_not_compactification :
    ∃ (X : Type) (_ : Nonempty X) (ℬ : BooleanSubalgebra (Set X)),
      SeparatesPoints ℬ ∧
        ¬ DiscreteTopology (Set.range (pointUltrafilter ℬ)) ∧
        ¬ @TopologicalSpace.IsHausdorffCompactification X (StoneSpectrum ℬ) ⊥ _
          (pointUltrafilter ℬ) := by
  let ℬ : BooleanSubalgebra (Set (ℕ → Bool)) := clopenSubalgebra (ℕ → Bool)
  have hsep : SeparatesPoints ℬ := separatesPoints_clopenSubalgebra_cantor
  have hnotDisc : ¬ DiscreteTopology (Set.range (pointUltrafilter ℬ)) := fun hdisc ↦
    not_singleton_mem_clopenSubalgebra_cantor
      ((discreteTopology_range_pointUltrafilter_iff_singleton_mem hsep).mp hdisc)
  exact ⟨ℕ → Bool, inferInstance, ℬ, hsep, hnotDisc,
    @not_isHausdorffCompactification_of_not_discrete_range (ℕ → Bool) (StoneSpectrum ℬ) ⊥
      (discreteTopology_bot _) _ (pointUltrafilter ℬ) hnotDisc⟩

/-- If every singleton `{x}` belongs to `ℬ`, then `pointUltrafilter ℬ` is a Hausdorff
compactification of a discrete space `X`. -/
theorem isHausdorffCompactification_pointUltrafilter_of_singleton_mem {X : Type*}
    [TopologicalSpace X] [DiscreteTopology X] {ℬ : BooleanSubalgebra (Set X)}
    (h : ∀ x : X, ({x} : Set X) ∈ ℬ) :
    TopologicalSpace.IsHausdorffCompactification (pointUltrafilter ℬ) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hinj : Function.Injective (pointUltrafilter ℬ) :=
    (injective_pointUltrafilter_iff_separatesPoints ℬ).mpr (separatesPoints_of_singleton_mem h)
  have hopen : IsOpenMap (pointUltrafilter ℬ) := fun s _ ↦ by
    rw [image_eq_biUnion_singleton]
    refine isOpen_biUnion fun x _ ↦ ?_
    rw [← basicSet_singleton_eq ℬ (h x)]; exact StoneSpectrum.isOpen_basicSet _
  exact { (IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_of_discreteTopology hinj hopen).isEmbedding with
      dense := denseRange_pointUltrafilter ℬ }

/-- Sharp characterization of when `pointUltrafilter ℬ` is a Hausdorff compactification of a
discrete space `X`: `IsHausdorffCompactification (pointUltrafilter ℬ)` iff `∀ x, {x} ∈ ℬ`. -/
theorem isHausdorffCompactification_pointUltrafilter_iff {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (ℬ : BooleanSubalgebra (Set X)) :
    TopologicalSpace.IsHausdorffCompactification (pointUltrafilter ℬ) ↔
      ∀ x : X, ({x} : Set X) ∈ ℬ := by
  refine ⟨fun hcomp ↦ ?_, isHausdorffCompactification_pointUltrafilter_of_singleton_mem⟩
  have hsep : SeparatesPoints ℬ :=
    (injective_pointUltrafilter_iff_separatesPoints ℬ).mp hcomp.injective
  have hdiscRange : DiscreteTopology (Set.range (pointUltrafilter ℬ)) :=
    hcomp.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
  exact (discreteTopology_range_pointUltrafilter_iff_singleton_mem hsep).mp hdiscRange

/-- The `G`-commensurated Boolean subalgebra separates points of any `G`-set `X`. -/
theorem separatesPoints_commensuratedSubalgebra (G : Type*) {X : Type*} [Group G]
    [MulAction G X] : SeparatesPoints (commensuratedSubalgebra G X) :=
  separatesPoints_of_singleton_mem (singleton_mem_commensuratedSubalgebra G X)

/-- For any discrete `G`-set `X`, `pointUltrafilter (commensuratedSubalgebra G X)` yields the end
Hausdorff compactification `StoneSpectrum (commensuratedSubalgebra G X)` of `X`. -/
theorem isHausdorffCompactification_commensuratedSubalgebra (G : Type*) {X : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.IsHausdorffCompactification
      (pointUltrafilter (commensuratedSubalgebra G X)) :=
  isHausdorffCompactification_pointUltrafilter_of_singleton_mem
    (singleton_mem_commensuratedSubalgebra G X)

end PointUltrafilters

/-! ### Subsection 6.1: Finite-cofinite subalgebra and one-point compactification -/

section FiniteCofiniteAndOnePoint

/-- The Boolean subalgebra of finite and cofinite subsets of `X`. -/
def finiteCofiniteSubalgebra (X : Type*) : BooleanSubalgebra (Set X) where
  carrier := {A : Set X | A.Finite ∨ Aᶜ.Finite}
  supClosed' _ hA _ hB := by
    rcases hA with hAf | hAc
    · rcases hB with hBf | hBc
      · exact Or.inl (hAf.union hBf)
      · exact Or.inr (hBc.subset (by rw [Set.compl_union]; exact Set.inter_subset_right))
    · exact Or.inr (hAc.subset (by rw [Set.compl_union]; exact Set.inter_subset_left))
  infClosed' _ hA _ hB := by
    rcases hA with hAf | hAc
    · exact Or.inl (hAf.subset Set.inter_subset_left)
    · rcases hB with hBf | hBc
      · exact Or.inl (hBf.subset Set.inter_subset_right)
      · exact Or.inr (by rw [Set.compl_inter]; exact hAc.union hBc)
  compl_mem' {A} hA := by change Aᶜ.Finite ∨ (Aᶜ)ᶜ.Finite; rw [compl_compl]; exact hA.symm
  bot_mem' := Or.inl Set.finite_empty

/-- Definitional characterization of the carrier of `finiteCofiniteSubalgebra X`. -/
theorem finiteCofiniteSubalgebra_def (X : Type*) :
    (finiteCofiniteSubalgebra X : Set (Set X)) = {A : Set X | A.Finite ∨ Aᶜ.Finite} := rfl

/-- Membership in `finiteCofiniteSubalgebra X` is equivalent to `A.Finite ∨ Aᶜ.Finite`. -/
@[simp, grind =]
theorem mem_finiteCofiniteSubalgebra_iff {X : Type*} {A : Set X} :
    A ∈ finiteCofiniteSubalgebra X ↔ A.Finite ∨ Aᶜ.Finite := Iff.rfl

/-- Every singleton subset belongs to `finiteCofiniteSubalgebra X`. -/
theorem singleton_mem_finiteCofiniteSubalgebra {X : Type*} (x : X) :
    ({x} : Set X) ∈ finiteCofiniteSubalgebra X := Or.inl (Set.finite_singleton x)

/-- `finiteCofiniteSubalgebra X` separates points of `X`. -/
theorem separatesPoints_finiteCofiniteSubalgebra (X : Type*) :
    SeparatesPoints (finiteCofiniteSubalgebra X) :=
  separatesPoints_of_singleton_mem singleton_mem_finiteCofiniteSubalgebra

/-- For any discrete space `X`, `pointUltrafilter (finiteCofiniteSubalgebra X)` is a Hausdorff
compactification of `X`. -/
theorem isHausdorffCompactification_finiteCofinite (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    TopologicalSpace.IsHausdorffCompactification (pointUltrafilter (finiteCofiniteSubalgebra X)) :=
  isHausdorffCompactification_pointUltrafilter_of_singleton_mem
    singleton_mem_finiteCofiniteSubalgebra

/-- Order isomorphism between `TopologicalSpace.Clopens (OnePoint X)` and
`finiteCofiniteSubalgebra X` for any infinite discrete space `X`. -/
noncomputable def clopensOnePointOrderIsoFiniteCofinite {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [Infinite X] :
    TopologicalSpace.Clopens (OnePoint X) ≃o finiteCofiniteSubalgebra X :=
  have : NoncompactSpace X :=
    noncompactSpace_of_neBot (by rw [Filter.cocompact_eq_cofinite]; exact Filter.cofinite_neBot)
  let toSet : Set X → Set (OnePoint X) := fun A ↦
    have := Classical.propDecidable A.Finite
    if A.Finite then ((↑) : X → OnePoint X) '' A else (((↑) : X → OnePoint X) '' Aᶜ)ᶜ
  { toFun := fun U ↦ ⟨((↑) : X → OnePoint X) ⁻¹' (U : Set (OnePoint X)), by
      by_cases hinf : (OnePoint.infty : OnePoint X) ∈ (U : Set (OnePoint X))
      · have hcomp := (OnePoint.isClosed_iff_of_notMem (by simp [hinf])).mp U.isOpen.isClosed_compl
        exact Or.inr (by simpa [Set.preimage_compl, isCompact_iff_finite] using hcomp.2)
      · exact Or.inl (isCompact_iff_finite.mp
          ((OnePoint.isClosed_iff_of_notMem hinf).mp U.isClosed).2)⟩
    invFun := fun A ↦ ⟨toSet A.1, by
      classical
      by_cases hAf : A.1.Finite
      · have hcl : IsClosed (((↑) : X → OnePoint X) '' A.1) :=
          OnePoint.isClosed_image_coe.mpr ⟨isClosed_discrete A.1, hAf.isCompact⟩
        simpa [toSet, hAf] using ⟨hcl, OnePoint.isOpen_image_coe.mpr (isOpen_discrete A.1)⟩
      · have hAc : A.1ᶜ.Finite := (mem_finiteCofiniteSubalgebra_iff.mp A.2).resolve_left hAf
        have hcl : IsClosed (((↑) : X → OnePoint X) '' A.1ᶜ) :=
          OnePoint.isClosed_image_coe.mpr ⟨isClosed_discrete A.1ᶜ, hAc.isCompact⟩
        simpa [toSet, hAf] using IsClopen.compl
          ⟨hcl, OnePoint.isOpen_image_coe.mpr (isOpen_discrete A.1ᶜ)⟩⟩
    left_inv := fun U ↦ TopologicalSpace.Clopens.ext <| by
      classical
      by_cases hinf : (OnePoint.infty : OnePoint X) ∈ (U : Set (OnePoint X))
      · have hAc : (((↑) : X → OnePoint X) ⁻¹' (U : Set (OnePoint X)))ᶜ.Finite := by
          have hcomp := (OnePoint.isClosed_iff_of_notMem (s := (U : Set (OnePoint X))ᶜ)
            (by simp [hinf])).mp U.isOpen.isClosed_compl
          simpa [Set.preimage_compl, isCompact_iff_finite] using hcomp.2
        have hnot : ¬ (((↑) : X → OnePoint X) ⁻¹' (U : Set (OnePoint X))).Finite := fun hf ↦
          Set.infinite_univ ((hf.union hAc).subset (by simp))
        change (if _ then _ else _) = (U : Set (OnePoint X)); split_ifs with hif
        · exact (hnot hif).elim
        · rw [← Set.preimage_compl, Set.image_preimage_eq_iff.mpr ?_, compl_compl]
          intro z hz; rw [Set.mem_compl_iff] at hz; by_contra hnr
          rw [OnePoint.notMem_range_coe_iff] at hnr; exact hz (hnr ▸ hinf)
      · have hAf : (((↑) : X → OnePoint X) ⁻¹' (U : Set (OnePoint X))).Finite :=
          isCompact_iff_finite.mp ((OnePoint.isClosed_iff_of_notMem hinf).mp U.isClosed).2
        change (if _ then _ else _) = (U : Set (OnePoint X)); split_ifs with hif
        · rw [Set.image_preimage_eq_iff.mpr ?_]
          intro z hz; by_contra hnr
          rw [OnePoint.notMem_range_coe_iff] at hnr; exact hinf (hnr ▸ hz)
        · exact (hif hAf).elim
    right_inv := fun A ↦ Subtype.ext <| by
      classical
      by_cases hA : A.1.Finite <;> simp [toSet, hA, OnePoint.coe_injective.preimage_image]
    map_rel_iff' := fun {U V} ↦ by
      refine ⟨fun hUV z hz ↦ ?_, fun hUV x hx ↦ hUV hx⟩; by_contra hzV
      obtain ⟨_, ⟨hzU', hzV'⟩, x, rfl⟩ := OnePoint.denseRange_coe.inter_open_nonempty
        ((U : Set (OnePoint X)) \ V) (U.isOpen.sdiff V.isClosed) ⟨z, hz, hzV⟩
      exact hzV' (hUV hzU') }

/-- Equivalence of Hausdorff compactifications between `StoneSpectrum (finiteCofiniteSubalgebra X)`
and `OnePoint X` for any infinite discrete space `X`. -/
noncomputable def stoneSpectrumFiniteCofiniteCompactificationEquivOnePoint {X : Type*}
    [TopologicalSpace X] [DiscreteTopology X] [Infinite X] :
    TopologicalSpace.CompactificationEquiv
      (pointUltrafilter (finiteCofiniteSubalgebra X)) ((↑) : X → OnePoint X) :=
  let e₁ := stoneSpectrumHomeomorphOfOrderIso (clopensOnePointOrderIsoFiniteCofinite (X := X))
  let e₂ := (stoneRepresentationStoneSpace (OnePoint X)).symm
  { toHomeomorph := e₁.trans e₂
    comp_eq := by
      ext x
      have hx : e₁ (pointUltrafilter (finiteCofiniteSubalgebra X) x) =
          stoneRepresentationStoneSpace (OnePoint X) (x : OnePoint X) := by
        apply SetLike.ext; intro U
        change clopensOnePointOrderIsoFiniteCofinite U ∈
            pointUltrafilter (finiteCofiniteSubalgebra X) x ↔ (x : OnePoint X) ∈ U
        rw [mem_pointUltrafilter_iff]; rfl
      exact (congrArg e₂ hx).trans (e₂.apply_symm_apply _) }

/-- Counterexample showing that the `[Infinite X]` hypothesis in Theorem 6.6 is sharp: for the
finite nonempty discrete space `Unit`, the point at infinity in `OnePoint Unit` is isolated, so
`((↑) : Unit → OnePoint Unit)` is not dense (hence not a Hausdorff compactification),
`Clopens (OnePoint Unit)` is not order-isomorphic to `finiteCofiniteSubalgebra Unit`, and
`OnePoint Unit` is not homeomorphic to `StoneSpectrum (finiteCofiniteSubalgebra Unit)`. -/
theorem counterexample_onePoint_finite_not_compactification :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : DiscreteTopology X) (_ : Nonempty X) (_ : Finite X),
      ¬ TopologicalSpace.IsHausdorffCompactification ((↑) : X → OnePoint X) ∧
        ¬ Nonempty (TopologicalSpace.Clopens (OnePoint X) ≃o finiteCofiniteSubalgebra X) ∧
        ¬ Nonempty (OnePoint X ≃ₜ StoneSpectrum (finiteCofiniteSubalgebra X)) := by
  let _ : TopologicalSpace Unit := ⊥
  have hdisc : DiscreteTopology Unit := ⟨rfl⟩
  have hopen : IsOpen ({(OnePoint.infty : OnePoint Unit)} : Set (OnePoint Unit)) := by
    rw [OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)]
    exact ⟨isClosed_discrete _, (Set.toFinite _).isCompact⟩
  have hnot_dense : ¬ DenseRange ((↑) : Unit → OnePoint Unit) := fun hd ↦ by
    obtain ⟨_, ⟨hmem, x, rfl⟩⟩ :=
      hd.inter_open_nonempty _ hopen ⟨OnePoint.infty, Set.mem_singleton _⟩
    exact OnePoint.coe_ne_infty x (Set.mem_singleton_iff.mp hmem)
  have hsub : Subsingleton (StoneSpectrum (finiteCofiniteSubalgebra Unit)) := by
    refine ⟨fun F G ↦ SetLike.ext fun A ↦ ?_⟩
    rcases Set.eq_empty_or_nonempty A.1 with hemp | ⟨⟨⟩, hx⟩
    · have hbot : A = ⊥ := Subtype.ext hemp
      rw [hbot]; simp
    · have htop : A = ⊤ := Subtype.ext (Set.eq_univ_of_forall fun ⟨⟩ ↦ hx)
      rw [htop]; simp
  have hnot_homeo : ¬ Nonempty (OnePoint Unit ≃ₜ StoneSpectrum (finiteCofiniteSubalgebra Unit)) :=
    fun ⟨e⟩ ↦ OnePoint.coe_ne_infty () (e.injective (Subsingleton.elim _ _))
  have hclop_infty : IsClopen ({(OnePoint.infty : OnePoint Unit)} : Set (OnePoint Unit)) :=
    ⟨isClosed_singleton, hopen⟩
  have hnot_iso :
      ¬ Nonempty (TopologicalSpace.Clopens (OnePoint Unit) ≃o finiteCofiniteSubalgebra Unit) := by
    rintro ⟨e⟩
    let C : TopologicalSpace.Clopens (OnePoint Unit) := ⟨{OnePoint.infty}, hclop_infty⟩
    have hC_ne_bot : C ≠ ⊥ := fun h ↦ by
      have hmem : OnePoint.infty ∈ (⊥ : TopologicalSpace.Clopens (OnePoint Unit)) :=
        h ▸ Set.mem_singleton _
      exact hmem
    have hC_ne_top : C ≠ ⊤ := fun h ↦ by
      have hmem : ((() : Unit) : OnePoint Unit) ∈ C := h.symm ▸ Set.mem_univ _
      exact OnePoint.coe_ne_infty () (Set.mem_singleton_iff.mp hmem)
    rcases Set.eq_empty_or_nonempty (e C).1 with hemp | ⟨⟨⟩, hx⟩
    · exact hC_ne_bot (e.injective
        ((Subtype.ext hemp : e C = ⊥).trans (BotHomClass.map_bot e).symm))
    · exact hC_ne_top (e.injective
        ((Subtype.ext (Set.eq_univ_of_forall fun ⟨⟩ ↦ hx) : e C = ⊤).trans
          (TopHomClass.map_top e).symm))
  exact ⟨Unit, ⊥, hdisc, inferInstance, inferInstance, fun hc ↦ hnot_dense hc.denseRange,
    hnot_iso, hnot_homeo⟩

end FiniteCofiniteAndOnePoint

/-! ### Subsection 6.2: Filter convergence, pushforward filters, and continuity -/

section FilterConvergenceAndPushforward

/-- A filter `F` on `Set X` converges to `x : X` if every `U ∈ 𝓝 x` contains some `A ∈ F`. -/
def PFilterConverges {X : Type*} [TopologicalSpace X] (F : Order.PFilter (Set X)) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ A ∈ F, A ⊆ U

/-- Definitional unfolding of `PFilterConverges`. -/
theorem pfilterConverges_def {X : Type*} [TopologicalSpace X] (F : Order.PFilter (Set X))
    (x : X) : PFilterConverges F x = ∀ U ∈ 𝓝 x, ∃ A ∈ F, A ⊆ U := rfl

/-- Equivalence characterization of `PFilterConverges`. -/
@[simp, grind =]
theorem pfilterConverges_iff {X : Type*} [TopologicalSpace X] (F : Order.PFilter (Set X))
    (x : X) : PFilterConverges F x ↔ ∀ U ∈ 𝓝 x, ∃ A ∈ F, A ⊆ U := Iff.rfl

/-- `F` converges to `x` if and only if it contains every neighborhood of `x`. -/
theorem pfilterConverges_iff_forall_mem {X : Type*} [TopologicalSpace X]
    {F : Order.PFilter (Set X)} {x : X} :
    PFilterConverges F x ↔ ∀ U ∈ 𝓝 x, U ∈ F :=
  ⟨fun h U hU ↦ let ⟨_, hAF, hAU⟩ := h U hU; F.mem_of_le hAU hAF,
    fun h U hU ↦ ⟨U, h U hU, Subset.rfl⟩⟩

/-- The neighborhood order filter `nhdsPFilter x` on `Set X`. -/
def nhdsPFilter {X : Type*} [TopologicalSpace X] (x : X) : Order.PFilter (Set X) :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {U : Set X | U ∈ 𝓝 x}) ⟨Set.univ, Filter.univ_mem⟩
      (fun U hU V hV ↦ ⟨U ∩ V, Filter.inter_mem hU hV, Set.inter_subset_left,
        Set.inter_subset_right⟩)
      (fun hUV hU ↦ Filter.mem_of_superset hU hUV)

/-- Membership in `nhdsPFilter x` is equivalent to membership in `𝓝 x`. -/
@[simp, grind =]
theorem mem_nhdsPFilter_iff {X : Type*} [TopologicalSpace X] {x : X} {U : Set X} :
    U ∈ nhdsPFilter x ↔ U ∈ 𝓝 x := Iff.rfl

/-- The neighborhood filter `nhdsPFilter x` converges to `x`. -/
theorem pfilterConverges_nhdsPFilter {X : Type*} [TopologicalSpace X] (x : X) :
    PFilterConverges (nhdsPFilter x) x := fun U hU ↦ ⟨U, hU, Subset.rfl⟩

/-- A filter `F` on `Set X` converges to `x` if and only if `nhdsPFilter x ≤ F`. -/
theorem pfilterConverges_iff_nhdsPFilter_le {X : Type*} [TopologicalSpace X]
    {F : Order.PFilter (Set X)} {x : X} :
    PFilterConverges F x ↔ nhdsPFilter x ≤ F := pfilterConverges_iff_forall_mem

/-- Counterexample showing that for non-surjective `f : X → Y` and ultrafilter `F` on `Set X`,
`{f '' A | A ∈ F}` need not contain `Set.univ` and fails to be an order filter. -/
theorem counterexample_imageFilter_not_upwardClosed :
    ∃ (X Y : Type) (_ : Nonempty X) (f : X → Y) (F : Order.PFilter (Set X)),
      F.IsUltrafilter ∧
        Set.univ ∉ Set.image f '' (F : Set (Set X)) ∧
        ¬ ∃ G : Order.PFilter (Set Y), (G : Set (Set Y)) = Set.image f '' (F : Set (Set X)) := by
  let f : Unit → Bool := fun _ ↦ true
  let F : Order.PFilter (Set Unit) := (principalPowersetUltrafilter ()).toPFilter
  have hnot : Set.univ ∉ Set.image f '' (F : Set (Set Unit)) := by
    rintro ⟨A, _, hAeq⟩
    have hfalse : false ∈ Set.univ := Set.mem_univ false
    rw [← hAeq] at hfalse; obtain ⟨_, _, htr⟩ := hfalse; exact Bool.false_ne_true htr.symm
  exact ⟨Unit, Bool, inferInstance, f, F, (principalPowersetUltrafilter ()).isPrime.isUltrafilter,
    hnot, fun ⟨G, hG⟩ ↦ hnot (hG ▸ G.top_mem)⟩

/-- The pushforward order filter `pushforwardPFilter f F` on `Set Y` along `f : X → Y`. -/
def pushforwardPFilter {X Y : Type*} (f : X → Y) (F : Order.PFilter (Set X)) :
    Order.PFilter (Set Y) :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {B : Set Y | f ⁻¹' B ∈ F}) ⟨Set.univ, by simpa using F.top_mem⟩
      (fun B₁ hB₁ B₂ hB₂ ↦ ⟨B₁ ∩ B₂, F.inf_mem hB₁ hB₂, Set.inter_subset_left,
        Set.inter_subset_right⟩)
      (fun hB hB₁ ↦ F.mem_of_le (Set.preimage_mono hB) hB₁)

/-- Membership in `pushforwardPFilter f F` is equivalent to `f ⁻¹' B ∈ F`. -/
@[simp, grind =]
theorem mem_pushforwardPFilter_iff {X Y : Type*} {f : X → Y} {F : Order.PFilter (Set X)}
    {B : Set Y} : B ∈ pushforwardPFilter f F ↔ f ⁻¹' B ∈ F := Iff.rfl

/-- The pushforward of an ultrafilter on `Set X` along any `f : X → Y` is an ultrafilter on
`Set Y`. -/
theorem isUltrafilter_pushforwardPFilter {X Y : Type*} (f : X → Y) {F : Order.PFilter (Set X)}
    (hF : F.IsUltrafilter) : (pushforwardPFilter f F).IsUltrafilter := by
  refine ⟨Order.PFilter.isProper_iff_bot_notMem.mpr fun hemp ↦ ?_, fun B ↦ ?_⟩
  · exact Order.PFilter.isProper_iff_bot_notMem.mp hF.isProper hemp
  · simpa [mem_pushforwardPFilter_iff, Set.preimage_compl] using hF.mem_or_compl (f ⁻¹' B)

/-- When `f : X → Y` is surjective, `pushforwardPFilter f F` coincides with
`Set.image f '' (F : Set (Set X))`. -/
theorem coe_pushforwardPFilter_eq_image_of_surjective {X Y : Type*} {f : X → Y}
    (hf : Function.Surjective f) (F : Order.PFilter (Set X)) :
    (pushforwardPFilter f F : Set (Set Y)) = Set.image f '' (F : Set (Set X)) := by
  ext B; refine ⟨fun hB ↦ ⟨f ⁻¹' B, hB, hf.image_preimage B⟩, ?_⟩
  rintro ⟨A, hAF, rfl⟩; exact F.mem_of_le (Set.subset_preimage_image f A) hAF

/-- `f : X → Y` is continuous if and only if for every `x : X` and every `F` converging to `x`,
`pushforwardPFilter f F` converges to `f x`. -/
theorem continuous_iff_forall_pfilterConverges {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    Continuous f ↔
      ∀ (x : X) (F : Order.PFilter (Set X)),
        PFilterConverges F x → PFilterConverges (pushforwardPFilter f F) (f x) := by
  refine ⟨fun hf x F hFx V hV ↦ ?_, fun hconv ↦ continuous_iff_continuousAt.mpr fun x V hV ↦ ?_⟩
  · obtain ⟨A, hAF, hAsub⟩ := hFx (f ⁻¹' V) (hf.continuousAt.preimage_mem_nhds hV)
    exact ⟨V, F.mem_of_le hAsub hAF, Subset.rfl⟩
  · obtain ⟨B, hBf, hBV⟩ := hconv x (nhdsPFilter x) (pfilterConverges_nhdsPFilter x) V hV
    exact Filter.mem_of_superset hBf (Set.preimage_mono hBV)

end FilterConvergenceAndPushforward

/-! ### Subsection 6.2 (continued): Stone–Čech compactification of a discrete space -/

section StoneCechDiscrete

/-- For any discrete space `X`, `principalPowersetUltrafilter : X → StoneSpectrum (Set X)` is a
Hausdorff compactification of `X`. -/
theorem isHausdorffCompactification_principalPowersetUltrafilter (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    TopologicalSpace.IsHausdorffCompactification (principalPowersetUltrafilter :
      X → StoneSpectrum (Set X)) := by
  have hinj : Function.Injective (principalPowersetUltrafilter : X → StoneSpectrum (Set X)) := by
    intro x y hxy
    have hx : ({x} : Set X) ∈ principalPowersetUltrafilter y :=
      hxy ▸ mem_principalPowersetUltrafilter_iff.mpr rfl
    exact (Set.mem_singleton_iff.mp (mem_principalPowersetUltrafilter_iff.mp hx)).symm
  have hdense : DenseRange (principalPowersetUltrafilter : X → StoneSpectrum (Set X)) := fun F ↦ by
    simpa [principalUltrafilterImage_def] using
      (mem_iff_mem_closure_principalUltrafilterImage F Set.univ).mp F.top_mem
  have hopen : IsOpenMap (principalPowersetUltrafilter : X → StoneSpectrum (Set X)) := fun s _ ↦ by
    rw [image_eq_biUnion_singleton]
    refine isOpen_biUnion fun x _ ↦ ?_
    have heq : ({principalPowersetUltrafilter x} : Set (StoneSpectrum (Set X))) =
        StoneSpectrum.basicSet ({x} : Set X) := by
      ext F; exact ⟨fun hF ↦ hF ▸ mem_principalPowersetUltrafilter_iff.mpr rfl,
        fun hF ↦ eq_principalPowersetUltrafilter_of_singleton_mem hF⟩
    rw [heq]; exact StoneSpectrum.isOpen_basicSet ({x} : Set X)
  have hemb : IsEmbedding (principalPowersetUltrafilter : X → StoneSpectrum (Set X)) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      continuous_of_discreteTopology hinj hopen).isEmbedding
  exact ⟨inferInstance, inferInstance, { hemb with dense := hdense }⟩

/-- For any `g : X → K` into a compact Hausdorff space `K` and `F : StoneSpectrum (Set X)`, the
intersection of `closure (g '' A)` over `A ∈ F` is a singleton. -/
theorem sInter_closure_image_eq_singleton {X K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (g : X → K) (F : StoneSpectrum (Set X)) :
    ∃ a : K, (⋂ A ∈ F, closure (g '' A)) = {a} := by
  let ι := {A : Set X // A ∈ F}
  have : Nonempty ι := ⟨⟨Set.univ, F.top_mem⟩⟩
  have hdir : Directed (· ≥ ·) (fun a : ι ↦ closure (g '' a.1)) := fun ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ↦
    ⟨⟨A₁ ∩ A₂, F.inf_mem_iff.mpr ⟨h₁, h₂⟩⟩, closure_mono (Set.image_mono Set.inter_subset_left),
      closure_mono (Set.image_mono Set.inter_subset_right)⟩
  have hne : ∀ a : ι, (closure (g '' a.1)).Nonempty := fun ⟨A, hA⟩ ↦ by
    have hAne : A.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp; rw [← Set.bot_eq_empty] at hemp; exact F.bot_notMem (hemp ▸ hA)
    obtain ⟨x, hxA⟩ := hAne; exact ⟨g x, subset_closure ⟨x, hxA, rfl⟩⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun v : ι ↦ closure (g '' v.1)) hdir hne
    (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  refine ⟨a, Set.Subset.antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)⟩
  · rw [Set.mem_singleton_iff]; by_contra hba
    obtain ⟨U, V, hU, hV, hbU, haV, hdisj⟩ := t2_separation hba
    have hmemU : g ⁻¹' U ∈ F := mem_ultrafilter_of_forall_inf_ne_bot F.isPrime.isUltrafilter
      fun A hAF ↦ by
        obtain ⟨_, hyU, x, hxA, rfl⟩ :=
          mem_closure_iff.mp (Set.mem_iInter₂.mp hb A hAF) U hU hbU
        exact Set.Nonempty.ne_empty ⟨x, hyU, hxA⟩
    have hmemV : g ⁻¹' V ∈ F := mem_ultrafilter_of_forall_inf_ne_bot F.isPrime.isUltrafilter
      fun A hAF ↦ by
        obtain ⟨_, hyV, x, hxA, rfl⟩ :=
          mem_closure_iff.mp (Set.mem_iInter.mp ha ⟨A, hAF⟩) V hV haV
        exact Set.Nonempty.ne_empty ⟨x, hyV, hxA⟩
    have hemp : g ⁻¹' U ∩ g ⁻¹' V = (⊥ : Set X) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.bot_eq_empty,
        Set.mem_empty_iff_false, iff_false]
      exact fun ⟨hxU, hxV⟩ ↦ Set.disjoint_left.mp hdisj hxU hxV
    exact F.bot_notMem (hemp ▸ F.inf_mem_iff.mpr ⟨hmemU, hmemV⟩)
  · rw [Set.mem_singleton_iff.mp hb]
    exact Set.mem_iInter₂.mpr fun A hAF ↦ Set.mem_iInter.mp ha ⟨A, hAF⟩

/-- For any continuous extension `g : StoneSpectrum (Set X) → K` of `f : X → K` along
`principalPowersetUltrafilter`, `closure (g '' StoneSpectrum.basicSet A) = closure (f '' A)`. -/
theorem closure_image_basicSet_eq_closure_image {X K : Type*} [TopologicalSpace K]
    {f : X → K} {g : StoneSpectrum (Set X) → K} (hg : Continuous g)
    (hext : ∀ x : X, g (principalPowersetUltrafilter x) = f x) (A : Set X) :
    closure (g '' StoneSpectrum.basicSet A) = closure (f '' A) := by
  have hbasic_eq : StoneSpectrum.basicSet A = closure (principalUltrafilterImage A) := by
    refine Set.Subset.antisymm
      (fun F hFA ↦ (mem_iff_mem_closure_principalUltrafilterImage F A).mp hFA)
      (closure_minimal ?_ (StoneSpectrum.isClosed_basicSet A))
    rintro _ ⟨x, hxA, rfl⟩; exact mem_principalPowersetUltrafilter_iff.mpr hxA
  have himg : g '' principalUltrafilterImage A = f '' A := by
    ext y; simp only [principalUltrafilterImage_def, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hxA, hx⟩ ↦ ⟨x, hxA, (hext x).symm.trans hx⟩,
      fun ⟨x, hxA, hx⟩ ↦ ⟨x, hxA, (hext x).trans hx⟩⟩
  refine Set.Subset.antisymm ?_ (closure_mono fun y ⟨x, hxA, hy⟩ ↦
    ⟨principalPowersetUltrafilter x, mem_principalPowersetUltrafilter_iff.mpr hxA,
      (hext x).trans hy⟩)
  calc
    closure (g '' StoneSpectrum.basicSet A)
      = closure (g '' closure (principalUltrafilterImage A)) := by rw [hbasic_eq]
    _ ⊆ closure (closure (g '' principalUltrafilterImage A)) :=
        closure_mono (image_closure_subset_closure_image hg)
    _ = closure (f '' A) := by rw [closure_closure, himg]

/-- Universal property of `StoneSpectrum (Set X)`: every `f : X → K` into a compact Hausdorff
space `K` extends uniquely to a continuous map `StoneSpectrum (Set X) → K`. -/
theorem stoneSpectrumPowerset_universalProperty {X K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (f : X → K) :
    ∃! g : StoneSpectrum (Set X) → K,
      Continuous g ∧ ∀ x : X, g (principalPowersetUltrafilter x) = f x := by
  classical
  let g : StoneSpectrum (Set X) → K := fun F ↦
    Classical.choose (sInter_closure_image_eq_singleton f F)
  have hg_spec : ∀ F : StoneSpectrum (Set X), (⋂ A ∈ F, closure (f '' A)) = {g F} :=
    fun F ↦ Classical.choose_spec (sInter_closure_image_eq_singleton f F)
  have hg_ext : ∀ x : X, g (principalPowersetUltrafilter x) = f x := fun x ↦ by
    have hmem : f x ∈ ⋂ A ∈ principalPowersetUltrafilter x, closure (f '' A) :=
      Set.mem_iInter₂.mpr fun A hAx ↦
        subset_closure ⟨x, mem_principalPowersetUltrafilter_iff.mp hAx, rfl⟩
    rw [hg_spec, Set.mem_singleton_iff] at hmem; exact hmem.symm
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro F; rw [ContinuousAt, Filter.tendsto_def]; intro U hU
    obtain ⟨V, hVU, hVopen, hgFV⟩ := mem_nhds_iff.mp hU
    have hex : ∃ A ∈ F, closure (f '' A) ⊆ V := by
      by_contra hno; push Not at hno
      let ι := {A : Set X // A ∈ F}; have : Nonempty ι := ⟨⟨Set.univ, F.top_mem⟩⟩
      have hdir : Directed (· ≥ ·) (fun a : ι ↦ closure (f '' a.1) ∩ Vᶜ) := fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦
        ⟨⟨_ ∩ _, F.inf_mem_iff.mpr ⟨h₁, h₂⟩⟩,
          Set.inter_subset_inter_left _ (closure_mono (Set.image_mono Set.inter_subset_left)),
          Set.inter_subset_inter_left _ (closure_mono (Set.image_mono Set.inter_subset_right))⟩
      have hne : ∀ a : ι, (closure (f '' a.1) ∩ Vᶜ).Nonempty := fun ⟨A, hA⟩ ↦ by
        obtain ⟨y, hycl, hyV⟩ := Set.not_subset.mp (hno A hA); exact ⟨y, hycl, hyV⟩
      obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun a : ι ↦ closure (f '' a.1) ∩ Vᶜ) hdir hne
        (fun _ ↦ (isClosed_closure.inter hVopen.isClosed_compl).isCompact)
        (fun _ ↦ isClosed_closure.inter hVopen.isClosed_compl)
      have hy_int : y ∈ ⋂ A ∈ F, closure (f '' A) :=
        Set.mem_iInter₂.mpr fun A hA ↦ (Set.mem_iInter.mp hy ⟨A, hA⟩).1
      rw [hg_spec, Set.mem_singleton_iff] at hy_int
      exact (Set.mem_iInter.mp hy ⟨Set.univ, F.top_mem⟩).2 (hy_int ▸ hgFV)
    obtain ⟨A, hAF, hAV⟩ := hex
    refine Filter.mem_of_superset ((StoneSpectrum.isOpen_basicSet A).mem_nhds hAF) fun G hGA ↦ ?_
    have hs : g G ∈ ⋂ B ∈ G, closure (f '' B) := by rw [hg_spec]; exact Set.mem_singleton (g G)
    exact hVU (hAV (Set.mem_iInter₂.mp hs A hGA))
  have hdense : DenseRange (principalPowersetUltrafilter : X → StoneSpectrum (Set X)) := fun F ↦ by
    simpa [principalUltrafilterImage_def] using
      (mem_iff_mem_closure_principalUltrafilterImage F Set.univ).mp F.top_mem
  exact ⟨g, ⟨hg_cont, hg_ext⟩, fun g' ⟨hg'cont, hg'ext⟩ ↦ hg'cont.ext_on hdense hg_cont
    (Set.forall_mem_range.mpr fun x ↦ (hg'ext x).trans (hg_ext x).symm)⟩

/-- Equivalence of Hausdorff compactifications between `StoneSpectrum (Set X)` and `StoneCech X`
for any discrete space `X`. -/
noncomputable def stoneSpectrumPowersetCompactificationEquivStoneCech (X : Type*)
    [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.CompactificationEquiv
      (principalPowersetUltrafilter : X → StoneSpectrum (Set X))
      (stoneCechUnit : X → StoneCech X) :=
  TopologicalSpace.compactificationEquivStoneCechOfUnitIntervalExt
    (isHausdorffCompactification_principalPowersetUltrafilter X)
    fun f _ ↦ let ⟨g, hg, _⟩ := stoneSpectrumPowerset_universalProperty f; ⟨g, hg.1, funext hg.2⟩

/-- Homeomorphism between `StoneCech X` and `StoneSpectrum (Set X)` for any discrete space `X`. -/
noncomputable def stoneCechHomeomorphStoneSpectrumPowerset (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : StoneCech X ≃ₜ StoneSpectrum (Set X) :=
  (stoneSpectrumPowersetCompactificationEquivStoneCech X).symm.toHomeomorph

/-- For any discrete space `X`, `StoneCech X` is totally disconnected. -/
theorem totallyDisconnectedSpace_stoneCech_of_discrete (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : TotallyDisconnectedSpace (StoneCech X) :=
  (stoneCechHomeomorphStoneSpectrumPowerset X).symm.totallyDisconnectedSpace

/-- Homeomorphism between `StoneCech X` and `homSet (Set X)` for any discrete space `X`. -/
noncomputable def stoneCechHomeomorphHomSetPowerset (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : StoneCech X ≃ₜ homSet (Set X) :=
  (stoneCechHomeomorphStoneSpectrumPowerset X).trans (homSetHomeomorphStoneSpectrum (Set X)).symm

/-- Homeomorphism between `StoneCech X` and `PrimeSpectrum (AsBoolRing (Set X))` for any discrete
space `X`. -/
noncomputable def stoneCechHomeomorphPrimeSpectrumPowerset (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : StoneCech X ≃ₜ PrimeSpectrum (AsBoolRing (Set X)) :=
  (stoneCechHomeomorphStoneSpectrumPowerset X).trans
    (primeSpectrumAsBoolRingHomeomorphStoneSpectrum (Set X)).symm

/-- Addition and multiplication in `AsBoolRing (Set X)` are `symmDiff A B` and `A ∩ B`. -/
theorem asBoolRing_powerset_ops {X : Type*} (A B : Set X) :
    toBoolRing A + toBoolRing B = toBoolRing (symmDiff A B) ∧
      toBoolRing A * toBoolRing B = toBoolRing (A ∩ B) := by
  refine ⟨(inducedBooleanRing_ops A B).1.trans ?_, (inducedBooleanRing_ops A B).2⟩
  rw [symmDiff_def, Set.sdiff_eq, Set.sdiff_eq]

end StoneCechDiscrete

/-! ### Non-metrizability, totally disconnected characterization, and domination -/

section NonMetrizabilityAndClassification

private noncomputable def avoidPair {X : Type*} [DecidableEq X] (x : ℕ → X)
    (havoid : ∀ (N : ℕ) (S : Finset X), ∃ m ≥ N, x m ∉ S) : ℕ → ℕ × Finset X
  | 0 => (0, {x 0})
  | n + 1 =>
    let prev := avoidPair x havoid n
    let m := Classical.choose (havoid (prev.1 + 1) prev.2)
    (m, insert (x m) prev.2)

private lemma avoidPair_step {X : Type*} [DecidableEq X] (x : ℕ → X)
    (havoid : ∀ (N : ℕ) (S : Finset X), ∃ m ≥ N, x m ∉ S) (n : ℕ) :
    (avoidPair x havoid n).1 + 1 ≤ (avoidPair x havoid (n + 1)).1 ∧
      x (avoidPair x havoid (n + 1)).1 ∉ (avoidPair x havoid n).2 :=
  Classical.choose_spec (havoid ((avoidPair x havoid n).1 + 1) (avoidPair x havoid n).2)

private lemma avoidPair_mem_mono {X : Type*} [DecidableEq X] (x : ℕ → X)
    (havoid : ∀ (N : ℕ) (S : Finset X), ∃ m ≥ N, x m ∉ S) {i j : ℕ} (hij : i ≤ j) :
    x (avoidPair x havoid i).1 ∈ (avoidPair x havoid j).2 := by
  induction hij with
  | refl =>
    cases i with
    | zero => exact Finset.mem_singleton_self _
    | succ => exact Finset.mem_insert_self _ _
  | step _ ih => exact Finset.mem_insert_of_mem ih

/-- For any infinite discrete space `X`, `StoneCech X` is not metrizable. -/
theorem not_metrizableSpace_stoneCech_of_infinite_discrete (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [Infinite X] : ¬ TopologicalSpace.MetrizableSpace (StoneCech X) := by
  intro hmet; classical
  let U : Ultrafilter X := Ultrafilter.of Filter.cofinite
  have hU_not_pure : U ∉ Set.range (pure : X → Ultrafilter X) := by
    rintro ⟨x, hx⟩
    have hemp : ({x} ∩ {x}ᶜ : Set X) ∈ U := U.inter_mem (hx ▸ Ultrafilter.mem_pure.mpr rfl)
      (Ultrafilter.of_le Filter.cofinite (by simp [Filter.mem_cofinite]))
    simp at hemp
  let e := (TopologicalSpace.compactificationEquivStoneCechOfDiscrete (I := X)).toHomeomorph
  let ω : StoneCech X := e U
  have hω_not_range : ω ∉ Set.range (stoneCechUnit : X → StoneCech X) := by
    rintro ⟨x, hx⟩
    have hEq : e U = e (pure x) := by
      change ω = (TopologicalSpace.compactificationEquivStoneCechOfDiscrete (I := X)).toHomeomorph
        (pure x)
      rw [TopologicalSpace.CompactificationEquiv.apply_iota]; exact hx.symm
    exact hU_not_pure ⟨x, (e.injective hEq).symm⟩
  have hω_cl : ω ∈ closure (Set.range (stoneCechUnit : X → StoneCech X)) := by
    rw [denseRange_stoneCechUnit.closure_range]; exact Set.mem_univ ω
  obtain ⟨u, hu_range, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hω_cl
  choose x hx using hu_range
  have hx_tendsto : Tendsto (fun n ↦ stoneCechUnit (x n)) atTop (𝓝 ω) := by
    simpa only [hx] using hu_tendsto
  have havoid : ∀ (N : ℕ) (S : Finset X), ∃ m ≥ N, x m ∉ S := fun N S ↦ by
    have hnhds : (stoneCechUnit '' (S : Set X))ᶜ ∈ 𝓝 ω :=
      (S.finite_toSet.image stoneCechUnit).isClosed.isOpen_compl.mem_nhds
        fun ⟨z, _, hz⟩ ↦ hω_not_range ⟨z, hz⟩
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hx_tendsto hnhds)
    exact ⟨max N M, le_max_left N M,
      fun hxS ↦ hM (max N M) (le_max_right N M) ⟨x (max N M), hxS, rfl⟩⟩
  let y : ℕ → X := fun n ↦ x (avoidPair x havoid n).1
  have hy_lt : ∀ i j : ℕ, i < j → y i ≠ y j := fun i j hij hEq ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
    change x (avoidPair x havoid i).1 = x (avoidPair x havoid (k + 1)).1 at hEq
    exact (avoidPair_step x havoid k).2
      (hEq ▸ avoidPair_mem_mono x havoid (Nat.lt_succ_iff.mp hij))
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hy_lt i j h hij).elim
    · rfl
    · exact (hy_lt j i h hij.symm).elim
  have hy_tendsto : Tendsto (fun n ↦ stoneCechUnit (y n)) atTop (𝓝 ω) :=
    hx_tendsto.comp (strictMono_nat_of_lt_succ fun n ↦ (avoidPair_step x havoid n).1).tendsto_atTop
  let A : Set X := Set.range fun n : ℕ ↦ y (2 * n)
  let χ : X → Bool := fun z ↦ decide (z ∈ A)
  let g : StoneCech X → Bool := stoneCechExtend (continuous_of_discreteTopology (f := χ))
  have hlim_const : ∀ (s : ℕ → ℕ) (b : Bool),
      (∀ n, n ≤ s n) → (∀ n, χ (y (s n)) = b) → g ω = b := fun s b hs hval ↦ by
    have hlim : Tendsto (fun n ↦ g (stoneCechUnit (y (s n)))) atTop (𝓝 (g ω)) :=
      ((continuous_stoneCechExtend _).tendsto ω).comp
        (hy_tendsto.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun a ha ↦ ha.trans (hs a)⟩))
    have hconst : (fun n ↦ g (stoneCechUnit (y (s n)))) = fun _ ↦ b := by
      ext n; change stoneCechExtend _ (stoneCechUnit (y (s n))) = b
      rw [stoneCechExtend_stoneCechUnit, hval n]
    exact (tendsto_const_nhds_iff.mp (hconst ▸ hlim)).symm
  have htrue : g ω = true :=
    hlim_const (2 * ·) true (fun n ↦ by omega) fun n ↦ by simp [χ, A]
  have hfalse : g ω = false :=
    hlim_const (fun n ↦ 2 * n + 1) false (fun n ↦ by omega) fun n ↦ by
      have hnot : y (2 * n + 1) ∉ A := fun ⟨m, hm⟩ ↦ by have := hy_inj hm; omega
      simp [χ, hnot]
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- For any infinite type `X`, `StoneSpectrum (Set X)` is not metrizable. -/
theorem not_metrizableSpace_stoneSpectrum_powerset_of_infinite (X : Type*) [Infinite X] :
    ¬ TopologicalSpace.MetrizableSpace (StoneSpectrum (Set X)) := by
  let _ : TopologicalSpace X := ⊥; have : DiscreteTopology X := ⟨rfl⟩
  intro hmet; exact not_metrizableSpace_stoneCech_of_infinite_discrete X
    (stoneCechHomeomorphStoneSpectrumPowerset X).isEmbedding.metrizableSpace

/-- Counterexample showing that discrete `ℕ` admits a Hausdorff compactification `Y` that is not
totally disconnected and not homeomorphic to `StoneSpectrum ℬ` for any `ℬ`. -/
theorem counterexample_discrete_compactification_not_totallyDisconnected :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (ι : ℕ → Y),
      TopologicalSpace.IsHausdorffCompactification ι ∧
        ¬ TotallyDisconnectedSpace Y ∧
        ¬ ∃ ℬ : BooleanSubalgebra (Set ℕ), Nonempty (Y ≃ₜ StoneSpectrum ℬ) := by
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq unitInterval
  let q : ℕ → unitInterval := fun n ↦ d (Nat.unpair n).1
  let emb₀ : ℕ → unitInterval × unitInterval := fun n ↦
    (q n, ⟨1 / ((n : ℝ) + 2), by positivity,
      div_le_one_of_le₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) (by positivity)⟩)
  let Y : Type := closure (Set.range emb₀)
  let ι : ℕ → Y := fun n ↦ ⟨emb₀ n, subset_closure ⟨n, rfl⟩⟩
  have hcompY : CompactSpace Y := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hdenseY : DenseRange ι := by
    rw [DenseRange, Subtype.dense_iff]
    have himg : Subtype.val '' Set.range ι = Set.range emb₀ := by ext p; simp [ι]
    rw [himg]
  have hinj : Function.Injective ι := fun m n hmn ↦ by
    have hsnd : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := congrArg (fun p : Y ↦ p.1.2.1) hmn
    rw [one_div, one_div, inv_inj] at hsnd; exact Nat.cast_injective (add_right_cancel hsnd)
  have hopen : IsOpenMap ι := fun s _ ↦ by
    rw [image_eq_biUnion_singleton]
    refine isOpen_biUnion fun n _ ↦ ?_
    let W : Set (unitInterval × unitInterval) :=
      {p | (1 : ℝ) / ((n : ℝ) + 3) < p.2.1 ∧ p.2.1 < (1 : ℝ) / ((n : ℝ) + 1)}
    have hW_open : IsOpen W := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
    have hW_inter : W ∩ Set.range emb₀ = {emb₀ n} := by
      ext p; refine ⟨?_, ?_⟩
      · rintro ⟨⟨hlo, hhi⟩, m, rfl⟩
        have h1 : m + 2 < n + 3 := by
          exact_mod_cast (one_div_lt_one_div (by positivity) (by positivity)).mp hlo
        have h2 : n + 1 < m + 2 := by
          exact_mod_cast (one_div_lt_one_div (by positivity) (by positivity)).mp hhi
        have hmn : m = n := by omega
        simp [hmn]
      · rintro rfl
        exact ⟨⟨(one_div_lt_one_div (by positivity) (by positivity)).mpr (by linarith),
          (one_div_lt_one_div (by positivity) (by positivity)).mpr (by linarith)⟩, n, rfl⟩
    have hpre : Subtype.val ⁻¹' W = ({ι n} : Set Y) := by
      ext ⟨p, hp⟩; refine ⟨fun hpW ↦ ?_, fun hpn ↦ ?_⟩
      · have hp_cl : p ∈ closure (W ∩ Set.range emb₀) := hW_open.inter_closure ⟨hpW, hp⟩
        rw [hW_inter, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hp_cl
        exact Set.mem_singleton_iff.mpr (Subtype.ext hp_cl)
      · rw [Set.mem_singleton_iff.mp hpn]; exact (hW_inter ▸ Set.mem_singleton _).1
    exact hpre ▸ hW_open.preimage continuous_subtype_val
  have hembY : IsEmbedding ι := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_of_discreteTopology hinj hopen).isEmbedding
  have hmem_base : ∀ t : unitInterval, (t, (0 : unitInterval)) ∈ closure (Set.range emb₀) := by
    intro t; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd_dense t ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε); let n : ℕ := Nat.pair k m
    have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr (Nat.right_le_pair k m)
    have hinv : (1 : ℝ) / ((n : ℝ) + 2) < ε := by
      have hnε : 1 / ε < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp
        _ < ε * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left hnε hε
    refine ⟨emb₀ n, ⟨n, rfl⟩, ?_⟩; rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, ?_⟩
    · change dist t (q n) < ε
      have hqn : q n = d k := by simp [q, n, Nat.unpair_pair]
      rw [hqn]; exact hk
    · change dist (0 : unitInterval) (emb₀ n).2 < ε
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, zero_sub, abs_neg]
      have hpos : (0 : ℝ) < (emb₀ n).2.1 := by change (0 : ℝ) < 1 / ((n : ℝ) + 2); positivity
      rwa [abs_of_pos hpos]
  have hnot_td : ¬ TotallyDisconnectedSpace Y := fun _ ↦ by
    let γ : unitInterval → Y := fun t ↦ ⟨(t, 0), hmem_base t⟩
    have hpre : IsPreconnected (Set.range γ) := by
      simpa [Set.image_univ] using isPreconnected_univ.image γ
        ((continuous_id.prodMk continuous_const).subtype_mk hmem_base).continuousOn
    exact zero_ne_one (congrArg (fun p : Y ↦ p.1.1)
      (TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) hpre
        ⟨0, rfl⟩ ⟨1, rfl⟩))
  exact ⟨Y, inferInstance, ι, ⟨hcompY, inferInstance, { hembY with dense := hdenseY }⟩,
    hnot_td, fun ⟨ℬ, ⟨e⟩⟩ ↦ hnot_td e.symm.totallyDisconnectedSpace⟩

/-- Every totally disconnected Hausdorff compactification `(Y, ι)` of discrete `X` is equivalent
to `(StoneSpectrum ℬ, pointUltrafilter ℬ)` for some `ℬ` containing all singletons. -/
theorem exists_subalgebra_compactificationEquiv_of_totallyDisconnected {X Y : Type*}
    [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) [TotallyDisconnectedSpace Y] :
    ∃ ℬ : BooleanSubalgebra (Set X),
      (∀ x : X, ({x} : Set X) ∈ ℬ) ∧
        Nonempty (TopologicalSpace.CompactificationEquiv ι (pointUltrafilter ℬ)) := by
  have := hι.compactSpace; have := hι.t2Space
  let φ : BoundedLatticeHom (TopologicalSpace.Clopens Y) (Set X) :=
    { toFun := fun U ↦ ι ⁻¹' (U : Set Y)
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }
  let ℬ : BooleanSubalgebra (Set X) := BooleanSubalgebra.map φ ⊤
  have hsingle : ∀ x : X, ({x} : Set X) ∈ ℬ := fun x ↦ by
    have hopen : IsOpen ({ι x} : Set Y) := by
      simpa only [Set.image_singleton] using
        (hι.isOpenEmbedding_iff_locallyCompactSpace.mpr inferInstance).isOpenMap {x}
          (isOpen_discrete {x})
    refine ⟨⟨{ι x}, isClosed_singleton, hopen⟩, BooleanSubalgebra.mem_top, ?_⟩
    ext z; exact hι.injective.eq_iff
  have hle_iff : ∀ U V : TopologicalSpace.Clopens Y, U ≤ V ↔ φ U ≤ φ V := fun U V ↦ by
    refine ⟨fun hUV x hx ↦ hUV hx, fun hUV y hyU ↦ ?_⟩; by_contra hyV
    obtain ⟨_, ⟨hxU, hxV⟩, x, rfl⟩ := hι.denseRange.inter_open_nonempty
      ((U : Set Y) \ V) (U.isOpen.sdiff V.isClosed) ⟨y, hyU, hyV⟩
    exact hxV (hUV hxU)
  let eAlg : TopologicalSpace.Clopens Y ≃o ℬ :=
    { toFun := fun U ↦ ⟨φ U, U, BooleanSubalgebra.mem_top, rfl⟩
      invFun := fun A ↦ Classical.choose A.2
      left_inv := fun U ↦ by
        have hspec := (Classical.choose_spec
          (⟨U, BooleanSubalgebra.mem_top, rfl⟩ :
            ∃ W ∈ (⊤ : BooleanSubalgebra (TopologicalSpace.Clopens Y)), φ W = φ U)).2
        exact le_antisymm ((hle_iff _ _).mpr hspec.le) ((hle_iff _ _).mpr hspec.ge)
      right_inv := fun A ↦ Subtype.ext (Classical.choose_spec A.2).2
      map_rel_iff' := fun {U V} ↦ (hle_iff U V).symm }
  let eTop : Y ≃ₜ StoneSpectrum ℬ :=
    (stoneRepresentationStoneSpace Y).trans (stoneSpectrumHomeomorphOfOrderIso eAlg).symm
  refine ⟨ℬ, hsingle, ⟨⟨eTop, funext fun x ↦ ?_⟩⟩⟩
  apply SetLike.ext; intro A
  simp only [Function.comp_apply, Homeomorph.trans_apply, eTop, stoneRepresentationStoneSpace_apply,
    stoneSpectrumHomeomorphOfOrderIso_symm_apply, StoneSpectrum.mem_comap,
    mem_clopenPointUltrafilter_iff, mem_pointUltrafilter_iff]
  have hpre : ι ⁻¹' ((eAlg.symm A : TopologicalSpace.Clopens Y) : Set Y) = (A : Set X) := by
    change (eAlg (eAlg.symm A) : Set X) = (A : Set X); rw [eAlg.apply_symm_apply]
  rw [← hpre]; rfl

/-- For discrete `X` and topological space `Y`, `Y` is a totally disconnected Hausdorff
compactification of `X` iff `Y ≃ₜ StoneSpectrum ℬ` for some `ℬ` containing all singletons. -/
theorem exists_isHausdorffCompactification_totallyDisconnected_iff {X Y : Type*}
    [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace Y] :
    (∃ ι : X → Y, TopologicalSpace.IsHausdorffCompactification ι ∧ TotallyDisconnectedSpace Y) ↔
      ∃ ℬ : BooleanSubalgebra (Set X),
        (∀ x : X, ({x} : Set X) ∈ ℬ) ∧ Nonempty (Y ≃ₜ StoneSpectrum ℬ) := by
  refine ⟨fun ⟨ι, hι, _⟩ ↦ ?_, fun ⟨ℬ, hsingle, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨ℬ, hsingle, ⟨he⟩⟩ := exists_subalgebra_compactificationEquiv_of_totallyDisconnected hι
    exact ⟨ℬ, hsingle, ⟨he.toHomeomorph⟩⟩
  · exact ⟨e.symm ∘ pointUltrafilter ℬ,
      (isHausdorffCompactification_pointUltrafilter_of_singleton_mem hsingle).comp_homeomorph
        e.symm,
      e.symm.totallyDisconnectedSpace⟩

/-- `(Y, ιY)` dominates `(Z, ιZ)` if there exists continuous `f : Y → Z` with `f ∘ ιY = ιZ`. -/
def Dominates {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (ιY : X → Y)
    (ιZ : X → Z) : Prop :=
  ∃ f : Y → Z, Continuous f ∧ ∀ x : X, f (ιY x) = ιZ x

/-- Definitional unfolding of `Dominates`. -/
theorem dominates_def {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (ιY : X → Y)
    (ιZ : X → Z) :
    Dominates ιY ιZ = ∃ f : Y → Z, Continuous f ∧ ∀ x : X, f (ιY x) = ιZ x := rfl

/-- Equivalence characterization of `Dominates`. -/
@[simp, grind =]
theorem dominates_iff {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (ιY : X → Y)
    (ιZ : X → Z) :
    Dominates ιY ιZ ↔ ∃ f : Y → Z, Continuous f ∧ ∀ x : X, f (ιY x) = ιZ x := Iff.rfl

/-- `StoneSpectrum ℬY` dominates `StoneSpectrum ℬZ` (relative to `pointUltrafilter`) if and only
if `ℬZ ≤ ℬY` as sub-Boolean algebras of `Set X`. -/
theorem dominates_stoneSpectrum_iff_le {X : Type*} (ℬY ℬZ : BooleanSubalgebra (Set X)) :
    Dominates (pointUltrafilter ℬY) (pointUltrafilter ℬZ) ↔ ℬZ ≤ ℬY := by
  refine ⟨fun ⟨f, hf_cont, hf_comm⟩ A hAZ ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨B, hBeq⟩ := exists_basicSet_eq_of_isClopen
      ((StoneSpectrum.isClopen_basicSet (⟨A, hAZ⟩ : ℬZ)).preimage hf_cont)
    have hBA : (B : Set X) = A := by
      ext x
      have hx : pointUltrafilter ℬY x ∈ StoneSpectrum.basicSet B ↔
          pointUltrafilter ℬY x ∈ f ⁻¹' StoneSpectrum.basicSet (⟨A, hAZ⟩ : ℬZ) := by rw [hBeq]
      simpa [hf_comm x] using hx
    exact hBA ▸ B.2
  · refine ⟨StoneSpectrum.comap (BooleanSubalgebra.inclusion hle),
      (StoneSpectrum.comap _).continuous, fun x ↦ ?_⟩
    apply SetLike.ext; intro A; rfl

private def mod4Swap (n : ℕ) : ℕ :=
  if n % 4 = 1 then n + 1 else if n % 4 = 2 then n - 1 else n

private lemma mod4Swap_involutive : Function.Involutive mod4Swap := fun n ↦ by
  dsimp [mod4Swap]; split_ifs <;> omega

private def mod4SwapEquiv : ℕ ≃ ℕ :=
  ⟨mod4Swap, mod4Swap, mod4Swap_involutive, mod4Swap_involutive⟩

private lemma finite_inter_or_sdiff_union {S R T : Set ℕ}
    (hS : (S ∩ T).Finite ∨ (T \ S).Finite) (hR : (R ∩ T).Finite ∨ (T \ R).Finite) :
    ((S ∪ R) ∩ T).Finite ∨ (T \ (S ∪ R)).Finite := by
  rcases hS with hSf | hSc
  · rcases hR with hRf | hRc
    · exact Or.inl (by rw [Set.union_inter_distrib_right]; exact hSf.union hRf)
    · exact Or.inr (hRc.subset fun _ ⟨hxT, hxSR⟩ ↦ ⟨hxT, fun hxR ↦ hxSR (Or.inr hxR)⟩)
  · exact Or.inr (hSc.subset fun _ ⟨hxT, hxSR⟩ ↦ ⟨hxT, fun hxS ↦ hxSR (Or.inl hxS)⟩)

private lemma finite_inter_or_sdiff_inter {S R T : Set ℕ}
    (hS : (S ∩ T).Finite ∨ (T \ S).Finite) (hR : (R ∩ T).Finite ∨ (T \ R).Finite) :
    ((S ∩ R) ∩ T).Finite ∨ (T \ (S ∩ R)).Finite := by
  rcases hS with hSf | hSc
  · exact Or.inl (hSf.subset fun _ ⟨⟨hxS, _⟩, hxT⟩ ↦ ⟨hxS, hxT⟩)
  · rcases hR with hRf | hRc
    · exact Or.inl (hRf.subset fun _ ⟨⟨_, hxR⟩, hxT⟩ ↦ ⟨hxR, hxT⟩)
    · exact Or.inr (by rw [Set.sdiff_inter]; exact hSc.union hRc)

private def evenOrMod4Subalgebra (T : Set ℕ) : BooleanSubalgebra (Set ℕ) where
  carrier := {S : Set ℕ |
    ((S ∩ T).Finite ∨ (T \ S).Finite) ∧ ((S ∩ Tᶜ).Finite ∨ (Tᶜ \ S).Finite)}
  supClosed' _ hS _ hR :=
    ⟨finite_inter_or_sdiff_union hS.1 hR.1, finite_inter_or_sdiff_union hS.2 hR.2⟩
  infClosed' _ hS _ hR :=
    ⟨finite_inter_or_sdiff_inter hS.1 hR.1, finite_inter_or_sdiff_inter hS.2 hR.2⟩
  compl_mem' {S} hS := by
    have h1 : Sᶜ ∩ T = T \ S := by ext x; simp [and_comm]
    have h2 : T \ Sᶜ = S ∩ T := by ext x; simp [and_comm]
    have h3 : Sᶜ ∩ Tᶜ = Tᶜ \ S := by ext x; simp [and_comm]
    have h4 : Tᶜ \ Sᶜ = S ∩ Tᶜ := by ext x; simp [and_comm]
    change ((Sᶜ ∩ T).Finite ∨ (T \ Sᶜ).Finite) ∧ ((Sᶜ ∩ Tᶜ).Finite ∨ (Tᶜ \ Sᶜ).Finite)
    rw [h1, h2, h3, h4]
    exact ⟨hS.1.symm, hS.2.symm⟩
  bot_mem' := ⟨Or.inl (by simp), Or.inl (by simp)⟩

/-- Counterexample disproving the converse direction of the paper's domination theorem: on `ℕ`,
there exist sub-Boolean algebras `ℬY` and `ℬZ` containing all singletons with `ℬZ ≃o ℬY`, yet
`StoneSpectrum ℬY` does not dominate `StoneSpectrum ℬZ`. -/
theorem counterexample_isomorphic_subalgebras_not_dominates :
    ∃ (ℬY ℬZ : BooleanSubalgebra (Set ℕ)),
      (∀ n : ℕ, ({n} : Set ℕ) ∈ ℬY) ∧
        (∀ n : ℕ, ({n} : Set ℕ) ∈ ℬZ) ∧
        Nonempty (ℬZ ≃o ℬY) ∧
        ¬ Dominates (pointUltrafilter ℬY) (pointUltrafilter ℬZ) := by
  let A : Set ℕ := {n : ℕ | n % 2 = 0}
  let B : Set ℕ := {n : ℕ | n % 4 = 0 ∨ n % 4 = 1}
  let ℬY : BooleanSubalgebra (Set ℕ) := evenOrMod4Subalgebra A
  let ℬZ : BooleanSubalgebra (Set ℕ) := evenOrMod4Subalgebra B
  have hsingle : ∀ (T : Set ℕ) (n : ℕ), ({n} : Set ℕ) ∈ evenOrMod4Subalgebra T := fun T n ↦
    ⟨Or.inl ((Set.finite_singleton n).subset Set.inter_subset_left),
      Or.inl ((Set.finite_singleton n).subset Set.inter_subset_left)⟩
  have hswap_pre : mod4SwapEquiv ⁻¹' A = B := by
    ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, B]
    rw [show mod4SwapEquiv n = mod4Swap n from rfl]; dsimp [mod4Swap]; split_ifs <;> omega
  have hswap_img : mod4SwapEquiv '' B = A := by rw [← hswap_pre, mod4SwapEquiv.image_preimage]
  have hmem_map : ∀ S : Set ℕ, S ∈ ℬZ ↔ mod4SwapEquiv '' S ∈ ℬY := fun S ↦ by
    have hi1 : mod4SwapEquiv '' (S ∩ B) = (mod4SwapEquiv '' S) ∩ A := by
      rw [Set.image_inter mod4SwapEquiv.injective, hswap_img]
    have hi2 : mod4SwapEquiv '' (B \ S) = A \ (mod4SwapEquiv '' S) := by
      rw [Set.image_sdiff mod4SwapEquiv.injective, hswap_img]
    have hi3 : mod4SwapEquiv '' (S ∩ Bᶜ) = (mod4SwapEquiv '' S) ∩ Aᶜ := by
      rw [Set.image_inter mod4SwapEquiv.injective, mod4SwapEquiv.image_compl, hswap_img]
    have hi4 : mod4SwapEquiv '' (Bᶜ \ S) = Aᶜ \ (mod4SwapEquiv '' S) := by
      rw [Set.image_sdiff mod4SwapEquiv.injective, mod4SwapEquiv.image_compl, hswap_img]
    change (((S ∩ B).Finite ∨ (B \ S).Finite) ∧ ((S ∩ Bᶜ).Finite ∨ (Bᶜ \ S).Finite)) ↔
      ((((mod4SwapEquiv '' S) ∩ A).Finite ∨ (A \ (mod4SwapEquiv '' S)).Finite) ∧
        (((mod4SwapEquiv '' S) ∩ Aᶜ).Finite ∨ (Aᶜ \ (mod4SwapEquiv '' S)).Finite))
    rw [← hi1, ← hi2, ← hi3, ← hi4]
    simp only [Set.finite_image_iff mod4SwapEquiv.injective.injOn]
  let eIso : ℬZ ≃o ℬY :=
    { toFun := fun S ↦ ⟨mod4SwapEquiv '' S.1, (hmem_map S.1).mp S.2⟩
      invFun := fun S ↦ ⟨mod4SwapEquiv.symm '' S.1, by
        rw [hmem_map]
        have himg : mod4SwapEquiv '' (mod4SwapEquiv.symm '' S.1) = S.1 := by ext x; simp
        rw [himg]; exact S.2⟩
      left_inv := fun S ↦ Subtype.ext (by simp [Set.image_image])
      right_inv := fun S ↦ Subtype.ext (by simp [Set.image_image])
      map_rel_iff' := fun {S₁ S₂} ↦ Set.image_subset_image_iff mod4SwapEquiv.injective }
  have hB_in_Z : B ∈ ℬZ := ⟨Or.inr (by simp), Or.inl (by simp)⟩
  have hB_not_Y : B ∉ ℬY := fun hBY ↦ hBY.1.elim
    (Set.infinite_of_injective_forall_mem (fun a b (h : 4 * a = 4 * b) ↦ by omega)
      (fun k ↦ ⟨Or.inl (by omega), by change (4 * k) % 2 = 0; omega⟩))
    (Set.infinite_of_injective_forall_mem (fun a b (h : 4 * a + 2 = 4 * b + 2) ↦ by omega)
      (fun k ↦ ⟨by change (4 * k + 2) % 2 = 0; omega,
        fun h ↦ by change (4 * k + 2) % 4 = 0 ∨ (4 * k + 2) % 4 = 1 at h; omega⟩))
  exact ⟨ℬY, ℬZ, hsingle A, hsingle B, ⟨eIso⟩, fun hdom ↦
    hB_not_Y ((dominates_stoneSpectrum_iff_le ℬY ℬZ).mp hdom hB_in_Z)⟩

end NonMetrizabilityAndClassification

end Papers.arxiv_2112_07821
