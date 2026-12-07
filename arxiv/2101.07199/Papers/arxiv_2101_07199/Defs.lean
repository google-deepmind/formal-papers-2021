module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Selectors of discrete
   coarse spaces", arXiv:2101.07199, https://arxiv.org/abs/2101.07199. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Bornology.Base
public import PaperLib.Topology.Coarse.Hyperballean
public import Mathlib.Topology.Order.Bornology

import Mathlib.Order.WellFoundedSet

/-!
# Definitions for Selectors of Discrete Coarse Spaces

This module formalizes the foundational definitions and basic properties from Sections 1 and 2 of
Igor Protasov, *Selectors of discrete coarse spaces* (`arXiv:2101.07199`):

- **Discrete coarse spaces** (`IsDiscreteCoarseSpace`, `discreteEntourage`): a coarse space
  `(X, ℰ)` is discrete if for every controlled entourage `E`, there is a bounded subset `B` of `X`
  outside which all `E`-balls are contained in singletons (`E[x] ⊆ {x}`). For connected coarse
  spaces, discreteness is equivalent to `‹CoarseSpace X› = CoarseSpace.ofBornology X` with respect
  to `CoarseSpace.toBornology X` (`isDiscreteCoarseSpace_iff_eq_ofBornology`).
- **Coarse selectors and 2-selectors** (`IsSelector (boundedFamily X)`,
  `IsSelector (pairFamily X)`): retraction property on singletons
  (`IsSelector.boundedFamilySingleton_apply`) and restriction from selectors to 2-selectors
  (`hasSelector_pairFamily_of_hasSelector_boundedFamily`).
- **Right/left well-ordered and bounded linear orders** (`IsRightWellOrdered`, `IsLeftWellOrdered`,
  `IsRightBoundedOrder`, `IsLeftBoundedOrder`, `IsBoundedLinearOrder`).
- **Interval bornologies and interval bases** (`intervalBase`, `intervalBornology`,
  `HasIntervalBase`, `HasLinearlyOrderedBase`, `IsAntiordinalPlusOrdinal`,
  `HasBoundedExtrIntervalBase`).

## Main declarations

- `Papers.arxiv_2101_07199.discreteEntourage`
- `Papers.arxiv_2101_07199.IsDiscreteCoarseSpace`
- `Papers.arxiv_2101_07199.isDiscreteCoarseSpace_iff_eq_ofBornology`
- `Papers.arxiv_2101_07199.IsRightWellOrdered`
- `Papers.arxiv_2101_07199.IsLeftWellOrdered`
- `Papers.arxiv_2101_07199.IsRightBoundedOrder`
- `Papers.arxiv_2101_07199.IsLeftBoundedOrder`
- `Papers.arxiv_2101_07199.IsBoundedLinearOrder`
- `Papers.arxiv_2101_07199.intervalBase`
- `Papers.arxiv_2101_07199.intervalBornology`
- `Papers.arxiv_2101_07199.HasIntervalBase`
- `Papers.arxiv_2101_07199.HasLinearlyOrderedBase`
- `Papers.arxiv_2101_07199.IsAntiordinalPlusOrdinal`
- `Papers.arxiv_2101_07199.HasBoundedExtrIntervalBase`

## Source correspondence

- `main.tex` (arXiv:2101.07199v3):
  - Section 1, lines 140–159: hyperballean `X^\flat`, selectors, 2-selectors, discrete coarse
    spaces `X_ℬ`, and coincidence of discrete connected coarse spaces with `X_ℬ`.
  - Section 2, lines 167–194: right/left well-ordered and bounded linear orders, interval bornology
    `ℬ_≤`, and bornologies with an interval base.

## Formalization Notes

See `README.md#formalization-notes` for the analysis of the implication `(iii) ⇒ (i)` in
Theorem 1 (`main.tex:199-214, 322-340`).
-/

public section

open CoarseSpace Set

namespace Papers.arxiv_2101_07199

/-! ### 1. Discrete coarse spaces and basic entourages `E_B` -/

section DiscreteCoarseSpace

variable {X : Type*}

/-- For a subset `B ⊆ X`, the basic discrete entourage `E_B = Δ_X ∪ (B × B)` (`main.tex:155-157`),
whose ball `E_B[x]` equals `B` if `x ∈ B` and `{x}` if `x ∈ X \ B`. -/
@[expose]
def discreteEntourage (B : Set X) : SetRel X X :=
  SetRel.id ∪ B ×ˢ B

/-- Unfolding equation for `discreteEntourage`. -/
theorem discreteEntourage_def (B : Set X) :
    discreteEntourage B = SetRel.id ∪ B ×ˢ B := rfl

@[simp]
theorem mem_discreteEntourage_iff {B : Set X} {p : X × X} :
    p ∈ discreteEntourage B ↔ p.1 = p.2 ∨ (p.1 ∈ B ∧ p.2 ∈ B) := by
  rfl

@[simp]
theorem id_subset_discreteEntourage (B : Set X) :
    SetRel.id ⊆ discreteEntourage B :=
  subset_union_left

@[simp]
theorem inv_discreteEntourage (B : Set X) :
    (discreteEntourage B).inv = discreteEntourage B := by
  ext ⟨x, y⟩
  simp [SetRel.inv, eq_comm, and_comm]

@[gcongr]
theorem discreteEntourage_mono {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    discreteEntourage B₁ ⊆ discreteEntourage B₂ :=
  union_subset_union_right SetRel.id (prod_mono h h)

/-- Ball of radius `E_B` centered at `x` (`main.tex:155-157`): `E_B[x] = B` if `x ∈ B`, and
`E_B[x] = {x}` if `x ∉ B`. -/
theorem image_singleton_discreteEntourage_of_mem {B : Set X} {x : X} (hx : x ∈ B) :
    (discreteEntourage B).image {x} = B := by
  ext y
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, mem_discreteEntourage_iff]
  refine ⟨fun h ↦ h.elim (fun hxy ↦ hxy ▸ hx) And.right, fun hy ↦ Or.inr ⟨hx, hy⟩⟩

/-- Outside `B`, the ball `E_B[x]` is the singleton `{x}` (`main.tex:156-157`). -/
theorem image_singleton_discreteEntourage_of_notMem {B : Set X} {x : X} (hx : x ∉ B) :
    (discreteEntourage B).image {x} = {x} := by
  ext y
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, mem_discreteEntourage_iff]
  refine ⟨fun h ↦ h.elim Eq.symm (fun hB ↦ (hx hB.1).elim), fun hy ↦ Or.inl hy.symm⟩

/-- Action of `discreteEntourage B` on a subset `A ⊆ X` when `(A ∩ B).Nonempty`:
`E_B[A] = A ∪ B`. -/
theorem image_discreteEntourage_of_nonempty {B A : Set X} (hAB : (A ∩ B).Nonempty) :
    (discreteEntourage B).image A = A ∪ B := by
  obtain ⟨a₀, ha₀A, ha₀B⟩ := hAB
  ext y
  simp only [SetRel.mem_image, mem_discreteEntourage_iff, mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxA, rfl | ⟨_, hyB⟩⟩
    · exact Or.inl hxA
    · exact Or.inr hyB
  · rintro (hyA | hyB)
    · exact ⟨y, hyA, Or.inl rfl⟩
    · exact ⟨a₀, ha₀A, Or.inr ⟨ha₀B, hyB⟩⟩

/-- Action of `discreteEntourage B` on a subset `A ⊆ X` when `¬ (A ∩ B).Nonempty`:
`E_B[A] = A`. -/
theorem image_discreteEntourage_of_not_nonempty {B A : Set X} (hAB : ¬ (A ∩ B).Nonempty) :
    (discreteEntourage B).image A = A := by
  rw [not_nonempty_iff_eq_empty] at hAB
  ext y
  simp only [SetRel.mem_image, mem_discreteEntourage_iff]
  refine ⟨?_, fun hyA ↦ ⟨y, hyA, Or.inl rfl⟩⟩
  rintro ⟨x, hxA, rfl | ⟨hxB, _⟩⟩
  · exact hxA
  · have hmem : x ∈ A ∩ B := ⟨hxA, hxB⟩
    rw [hAB] at hmem
    exact hmem.elim

/-- Characterization of `(A, A') ∈ E_B^\flat` for the basic discrete entourage `E_B`:
`A \ B = A' \ B` and `(A ∩ B).Nonempty ↔ (A' ∩ B).Nonempty` (`main.tex:144, 334-336`). -/
theorem mem_expRel_discreteEntourage_iff {B : Set X} {A A' : Hyperballean X} :
    (A, A') ∈ expRel (discreteEntourage B) ↔
      (A : Set X) \ B = (A' : Set X) \ B ∧
        (((A : Set X) ∩ B).Nonempty ↔ ((A' : Set X) ∩ B).Nonempty) := by
  rw [mem_expRel_iff]
  constructor
  · rintro ⟨hAA', hA'A⟩
    by_cases hA : ((A : Set X) ∩ B).Nonempty
    · have hA' : ((A' : Set X) ∩ B).Nonempty := by
        by_contra hnot
        rw [image_discreteEntourage_of_not_nonempty hnot] at hAA'
        obtain ⟨x, hxA, hxB⟩ := hA
        exact hnot ⟨x, hAA' hxA, hxB⟩
      rw [image_discreteEntourage_of_nonempty hA] at hA'A
      rw [image_discreteEntourage_of_nonempty hA'] at hAA'
      refine ⟨Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_), ⟨fun _ ↦ hA', fun _ ↦ hA⟩⟩
      · exact ⟨(hAA' hx.1).resolve_right hx.2, hx.2⟩
      · exact ⟨(hA'A hx.1).resolve_right hx.2, hx.2⟩
    · have hA' : ¬ ((A' : Set X) ∩ B).Nonempty := by
        intro hne
        rw [image_discreteEntourage_of_not_nonempty hA] at hA'A
        obtain ⟨x, hxA', hxB⟩ := hne
        exact hA ⟨x, hA'A hxA', hxB⟩
      rw [image_discreteEntourage_of_not_nonempty hA] at hA'A
      rw [image_discreteEntourage_of_not_nonempty hA'] at hAA'
      have heq : (A : Set X) = A' := Subset.antisymm hAA' hA'A
      exact ⟨by rw [heq], ⟨fun h ↦ (hA h).elim, fun h ↦ (hA' h).elim⟩⟩
  · rintro ⟨hdiff, hiff⟩
    by_cases hA : ((A : Set X) ∩ B).Nonempty
    · have hA' : ((A' : Set X) ∩ B).Nonempty := hiff.mp hA
      rw [image_discreteEntourage_of_nonempty hA, image_discreteEntourage_of_nonempty hA']
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases hxB : x ∈ B
        · exact Or.inr hxB
        · have hx' : x ∈ (A' : Set X) \ B := hdiff ▸ ⟨hx, hxB⟩
          exact Or.inl hx'.1
      · by_cases hxB : x ∈ B
        · exact Or.inr hxB
        · have hx' : x ∈ (A : Set X) \ B := hdiff.symm ▸ ⟨hx, hxB⟩
          exact Or.inl hx'.1
    · have hA' : ¬ ((A' : Set X) ∩ B).Nonempty := fun h ↦ hA (hiff.mpr h)
      rw [image_discreteEntourage_of_not_nonempty hA, image_discreteEntourage_of_not_nonempty hA']
      have hAB : (A : Set X) \ B = A := by
        ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun hxB ↦ hA ⟨x, hx, hxB⟩⟩⟩
      have hA'B : (A' : Set X) \ B = A' := by
        ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun hxB ↦ hA' ⟨x, hx, hxB⟩⟩⟩
      have heq : (A : Set X) = A' := by rw [← hAB, ← hA'B, hdiff]
      exact ⟨heq.subset, heq.symm.subset⟩

/-- In `CoarseSpace.ofBornology X`, a relation `E` is controlled iff `E ⊆ discreteEntourage B`
for some bounded set `B` (`main.tex:154-157`). -/
theorem isControlled_ofBornology_iff_discreteEntourage [Bornology X] {E : SetRel X X} :
    @IsControlled X (ofBornology X) E ↔
      ∃ B : Set X, Bornology.IsBounded B ∧ E ⊆ discreteEntourage B :=
  isControlled_ofBornology_iff

/-- Every `discreteEntourage B` of a bounded set `B` is controlled in
`CoarseSpace.ofBornology X`. -/
theorem isControlled_discreteEntourage_ofBornology [Bornology X] {B : Set X}
    (hB : Bornology.IsBounded B) :
    @IsControlled X (ofBornology X) (discreteEntourage B) :=
  isControlled_ofBornology_iff.mpr ⟨B, hB, Subset.rfl⟩

/-- The family `{E_B : B ∈ ℬ}` of basic discrete entourages forms a coarse base for
`CoarseSpace.ofBornology X` (`main.tex:155-157`). -/
theorem isBase_ofBornology_discreteEntourage [Bornology X] :
    @CoarseSpace.IsBase X (ofBornology X)
      {E : SetRel X X | ∃ B : Set X, Bornology.IsBounded B ∧ E = discreteEntourage B} := by
  let _ : CoarseSpace X := ofBornology X
  rw [CoarseSpace.isBase_iff]
  refine ⟨?_, fun E hE ↦ ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact isControlled_discreteEntourage_ofBornology hB
  · obtain ⟨B, hB, hEB⟩ := isControlled_ofBornology_iff.mp hE
    exact ⟨discreteEntourage B, ⟨B, hB, rfl⟩, hEB⟩

/-- A coarse space `(X, ℰ)` is **discrete** (`main.tex:154-155`) if for every controlled entourage
`E ∈ ℰ`, there exists a bounded subset `B` of `(X, ℰ)` such that `E[x] ⊆ {x}` for every
`x ∈ X \ B` (equivalently `E[x] = {x}` whenever `Δ_X ⊆ E`). -/
class IsDiscreteCoarseSpace (X : Type*) [CoarseSpace X] : Prop where
  /-- Outside some bounded set `B`, every `E`-ball is contained in `{x}`. -/
  exists_isBounded_image_singleton_subset (E : SetRel X X) :
    IsControlled E → ∃ B : Set X, IsBounded B ∧ ∀ x ∈ (Bᶜ : Set X), E.image {x} ⊆ {x}

/-- Unfolding characterization of `IsDiscreteCoarseSpace`. -/
theorem isDiscreteCoarseSpace_iff [CoarseSpace X] :
    IsDiscreteCoarseSpace X ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E →
        ∃ B : Set X, IsBounded B ∧ ∀ x ∉ B, E.image {x} ⊆ {x} :=
  ⟨fun h _ hE ↦ h.exists_isBounded_image_singleton_subset _ hE, fun h ↦ ⟨fun _ hE ↦ h hE⟩⟩

/-- For every bornology `ℬ` on `X`, the discrete coarse space `X_ℬ` (`CoarseSpace.ofBornology X`)
is discrete (`main.tex:155-157`). -/
instance instIsDiscreteCoarseSpaceOfBornology [Bornology X] :
    @IsDiscreteCoarseSpace X (ofBornology X) := by
  let _ : CoarseSpace X := ofBornology X
  refine ⟨fun E hE ↦ ?_⟩
  obtain ⟨B, hB, hEB⟩ := isControlled_ofBornology_iff.mp hE
  refine ⟨B, isBounded_ofBornology_iff.mpr hB, fun x hx ↦ ?_⟩
  exact (SetRel.image_subset_image_left hEB).trans
    (image_singleton_discreteEntourage_of_notMem hx).subset

/-- In a connected coarse space `(X, ℰ)`, `discreteEntourage B` is controlled whenever `B` is
bounded. -/
theorem isControlled_discreteEntourage_of_isBounded [CoarseSpace X] [IsConnected X]
    {B : Set X} (hB : IsBounded B) :
    IsControlled (discreteEntourage B) :=
  isControlled_id.union (isBounded_iff_isSmall.mp hB)

/-- Every connected discrete coarse space `(X, ℰ)` coincides with `X_ℬ`
(`CoarseSpace.ofBornology X`), where `ℬ` is the bornology of bounded subsets of `(X, ℰ)`
(`main.tex:157-158`). -/
theorem isDiscreteCoarseSpace_iff_eq_ofBornology [c : CoarseSpace X] [IsConnected X] :
    IsDiscreteCoarseSpace X ↔ c = @ofBornology X (toBornology X) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply le_antisymm
    · rw [le_def]
      intro E hE
      obtain ⟨B₀, hB₀, h_outside⟩ := h.exists_isBounded_image_singleton_subset E hE
      have hB : IsBounded (B₀ ∪ E.image B₀) := hB₀.union (hB₀.image_isControlled hE)
      rw [@isControlled_ofBornology_iff X (toBornology X)]
      refine ⟨B₀ ∪ E.image B₀, isBounded_toBornology_iff.mpr hB, fun ⟨x, y⟩ hxy ↦ ?_⟩
      by_cases hx : x ∈ B₀
      · exact Or.inr ⟨Or.inl hx, Or.inr ⟨x, hx, hxy⟩⟩
      · have hy : y ∈ E.image {x} := ⟨x, rfl, hxy⟩
        have hyx : y = x := mem_singleton_iff.mp (h_outside x hx hy)
        exact Or.inl hyx.symm
    · rw [le_def]
      intro E hE
      rw [@isControlled_ofBornology_iff X (toBornology X)] at hE
      obtain ⟨B, hB, hEB⟩ := hE
      exact (isControlled_discreteEntourage_of_isBounded
        (isBounded_toBornology_iff.mp hB)).mono hEB
  · rw [h]
    exact @instIsDiscreteCoarseSpaceOfBornology X (toBornology X)

end DiscreteCoarseSpace

/-! ### 2. Basic properties of coarse selectors and 2-selectors -/

section PairBuilders

variable {X : Type*}

/-- Constructor for an unordered pair `{x, y} ∈ [X]^2` (`pairFamily X`) from distinct `x ≠ y`. -/
@[expose]
def mkPair {x y : X} (hne : x ≠ y) : pairFamily X :=
  ⟨⟨{x, y}, insert_nonempty x {y}⟩,
    mem_pairFamily_iff_exists_ne.mpr ⟨x, y, hne, rfl⟩⟩

@[simp]
theorem coe_mkPair {x y : X} (hne : x ≠ y) :
    ((mkPair hne).1 : Set X) = {x, y} := rfl

/-- Unordered pairs are symmetric: `mkPair hne = mkPair hne.symm`. -/
theorem mkPair_comm {x y : X} (hne : x ≠ y) :
    mkPair hne = mkPair hne.symm := by
  ext z
  change z ∈ ({x, y} : Set X) ↔ z ∈ ({y, x} : Set X)
  rw [pair_comm]

end PairBuilders

section Selectors

variable {X : Type*} [CoarseSpace X]

/-- Every singleton `{x}` belongs to `boundedFamily X` (`[X]^1 ⊆ X^\flat`, `main.tex:152`). -/
theorem singleton_mem_boundedFamily (x : X) :
    Hyperballean.singleton x ∈ boundedFamily X := by
  rw [mem_boundedFamily_iff, Hyperballean.coe_singleton]
  exact isBounded_singleton x

/-- Canonical inclusion of `X` into `boundedFamily X` via singletons (`main.tex:152`). -/
@[expose]
def boundedFamilySingleton (x : X) : boundedFamily X :=
  ⟨Hyperballean.singleton x, singleton_mem_boundedFamily x⟩

@[simp]
theorem coe_boundedFamilySingleton (x : X) :
    ((boundedFamilySingleton x).1 : Set X) = {x} :=
  rfl

/-- A selector `f : X^\flat → X` is a macro-uniform retraction of `X^\flat` onto `[X]^1`
identified with `X` (`main.tex:152`): `f ({x}) = x` for every `x : X`. -/
theorem IsSelector.boundedFamilySingleton_apply {f : boundedFamily X → X}
    (hf : IsSelector (boundedFamily X) f) (x : X) :
    f (boundedFamilySingleton x) = x :=
  mem_singleton_iff.mp (hf.mem (boundedFamilySingleton x))

/-- A 2-selector `f : [X]^2 → X` chooses one of `x` or `y` on every distinct pair `{x, y}`. -/
theorem IsSelector.mkPair_mem {f : pairFamily X → X}
    (hf : IsSelector (pairFamily X) f) {x y : X} (hne : x ≠ y) :
    f (mkPair hne) = x ∨ f (mkPair hne) = y := by
  simpa using hf.mem (mkPair hne)

/-- Theorem 1 `(i) ⇒ (ii)` (`main.tex:221`): if a coarse space `(X, ℰ)` admits a selector on
`X^\flat` (`boundedFamily X`), then it admits a 2-selector on `[X]^2` (`pairFamily X`). -/
theorem hasSelector_pairFamily_of_hasSelector_boundedFamily
    (h : HasSelector (boundedFamily X)) :
    HasSelector (pairFamily X) :=
  h.mono pairFamily_subset_boundedFamily

end Selectors

/-! ### 3. Order properties and interval bornologies (`main.tex:167-194`) -/

section OrderAndIntervalBornology

variable {X : Type*}

/-- A binary relation `r` on `X` makes `(S, r)` **right well-ordered** (`main.tex:171-172`) if
every nonempty subset `Y ⊆ S` has an `r`-minimal (least) element `m ∈ Y` (`∀ y ∈ Y, r m y`). -/
def IsRightWellOrdered (r : X → X → Prop) (S : Set X) : Prop :=
  (∀ x ∈ S, r x x) ∧
  (∀ x ∈ S, ∀ y ∈ S, r x y → r y x → x = y) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z) ∧
  ∀ Y ⊆ S, Y.Nonempty → ∃ m ∈ Y, ∀ y ∈ Y, r m y

/-- Unfolding characterization of `IsRightWellOrdered`. -/
theorem isRightWellOrdered_iff {r : X → X → Prop} {S : Set X} :
    IsRightWellOrdered r S ↔
      (∀ x ∈ S, r x x) ∧
      (∀ x ∈ S, ∀ y ∈ S, r x y → r y x → x = y) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z) ∧
      ∀ Y ⊆ S, Y.Nonempty → ∃ m ∈ Y, ∀ y ∈ Y, r m y :=
  Iff.rfl

/-- A binary relation `r` on `X` makes `(S, r)` **left well-ordered** (`main.tex:171-172`) if
every nonempty subset `Y ⊆ S` has an `r`-maximal (greatest) element `m ∈ Y` (`∀ y ∈ Y, r y m`). -/
def IsLeftWellOrdered (r : X → X → Prop) (S : Set X) : Prop :=
  IsRightWellOrdered (fun x y ↦ r y x) S

/-- Duality between `IsLeftWellOrdered` and `IsRightWellOrdered`. -/
theorem isLeftWellOrdered_def (r : X → X → Prop) (S : Set X) :
    IsLeftWellOrdered r S ↔ IsRightWellOrdered (fun x y ↦ r y x) S :=
  Iff.rfl

/-- Unfolding characterization of `IsLeftWellOrdered`. -/
theorem isLeftWellOrdered_iff {r : X → X → Prop} {S : Set X} :
    IsLeftWellOrdered r S ↔
      (∀ x ∈ S, r x x) ∧
      (∀ x ∈ S, ∀ y ∈ S, r x y → r y x → x = y) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z) ∧
      ∀ Y ⊆ S, Y.Nonempty → ∃ m ∈ Y, ∀ y ∈ Y, r y m := by
  refine ⟨fun h ↦ ⟨h.1, fun x hx y hy hxy hyx ↦ h.2.1 x hx y hy hyx hxy,
    fun x hx y hy z hz hxy hyz ↦ h.2.2.1 z hz y hy x hx hyz hxy, h.2.2.2⟩,
    fun h ↦ ⟨h.1, fun x hx y hy hxy hyx ↦ h.2.1 x hx y hy hyx hxy,
    fun x hx y hy z hz hxy hyz ↦ h.2.2.1 z hz y hy x hx hyz hxy, h.2.2.2⟩⟩

/-- In a right well-ordered set `(S, r)`, any two elements of `S` are `r`-comparable. -/
theorem IsRightWellOrdered.total {r : X → X → Prop} {S : Set X}
    (hS : IsRightWellOrdered r S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    r x y ∨ r y x := by
  have hsub : ({x, y} : Set X) ⊆ S := pair_subset hx hy
  obtain ⟨m, hm, hmin⟩ := hS.2.2.2 {x, y} hsub (insert_nonempty x {y})
  rcases mem_insert_iff.mp hm with rfl | hmy
  · exact Or.inl (hmin y (mem_insert_of_mem m rfl))
  · rw [mem_singleton_iff] at hmy
    subst hmy
    exact Or.inr (hmin x (mem_insert x {m}))

/-- In a right well-ordered set `(S, r)`, the least element of a nonempty subset `Y ⊆ S` is
unique. -/
theorem IsRightWellOrdered.least_unique {r : X → X → Prop} {S Y : Set X}
    (hS : IsRightWellOrdered r S) (hYS : Y ⊆ S) {m₁ m₂ : X}
    (hm₁ : m₁ ∈ Y) (h₁ : ∀ y ∈ Y, r m₁ y) (hm₂ : m₂ ∈ Y) (h₂ : ∀ y ∈ Y, r m₂ y) :
    m₁ = m₂ :=
  hS.2.1 m₁ (hYS hm₁) m₂ (hYS hm₂) (h₁ m₂ hm₂) (h₂ m₁ hm₁)

/-- A linear order `(X, ≤)` is **right bounded** (`main.tex:176-177`) if `X` has a maximal
(greatest) element whenever `X` is nonempty. -/
def IsRightBoundedOrder (X : Type*) [LE X] : Prop :=
  IsEmpty X ∨ ∃ m : X, ∀ x : X, x ≤ m

/-- Unfolding characterization of `IsRightBoundedOrder`. -/
theorem isRightBoundedOrder_iff [LE X] :
    IsRightBoundedOrder X ↔ IsEmpty X ∨ ∃ m : X, ∀ x : X, x ≤ m :=
  Iff.rfl

/-- A linear order `(X, ≤)` is **left bounded** (`main.tex:176-177`) if `X` has a minimal
(least) element whenever `X` is nonempty. -/
def IsLeftBoundedOrder (X : Type*) [LE X] : Prop :=
  IsEmpty X ∨ ∃ m : X, ∀ x : X, m ≤ x

/-- Unfolding characterization of `IsLeftBoundedOrder`. -/
theorem isLeftBoundedOrder_iff [LE X] :
    IsLeftBoundedOrder X ↔ IsEmpty X ∨ ∃ m : X, ∀ x : X, m ≤ x :=
  Iff.rfl

/-- A linear order `(X, ≤)` is **bounded** (`main.tex:182`) if it is both left and right
bounded. -/
def IsBoundedLinearOrder (X : Type*) [LE X] : Prop :=
  IsLeftBoundedOrder X ∧ IsRightBoundedOrder X

theorem isBoundedLinearOrder_iff [LE X] :
    IsBoundedLinearOrder X ↔ IsLeftBoundedOrder X ∧ IsRightBoundedOrder X :=
  Iff.rfl

/-- The family `{[a, b] : a, b ∈ X, a ≤ b}` of closed intervals of `(X, ≤)`
(`main.tex:189-190`). -/
@[expose]
def intervalBase (X : Type*) [Preorder X] : Set (Set X) :=
  {s : Set X | ∃ a b : X, a ≤ b ∧ s = Icc a b}

theorem intervalBase_def (X : Type*) [Preorder X] :
    intervalBase X = {s : Set X | ∃ a b : X, a ≤ b ∧ s = Icc a b} := rfl

@[simp]
theorem mem_intervalBase_iff [Preorder X] {s : Set X} :
    s ∈ intervalBase X ↔ ∃ a b : X, a ≤ b ∧ s = Icc a b := Iff.rfl

/-- The interval bornology `ℬ_≤` defined by a linear order `≤` on `X` (`main.tex:189-190`), whose
bounded sets are those contained in some closed interval `[a, b]` with `a ≤ b` (together with `∅`
when `X` is empty). -/
@[instance_reducible]
def intervalBornology (X : Type*) [LinearOrder X] : Bornology X :=
  Bornology.ofBounded
    {s : Set X | s = ∅ ∨ ∃ a b : X, a ≤ b ∧ s ⊆ Icc a b}
    (Or.inl rfl)
    (fun _ hs t hts ↦ hs.elim
      (fun h0 ↦ Or.inl (subset_empty_iff.mp (h0 ▸ hts)))
      (fun ⟨a, b, hab, hsub⟩ ↦ Or.inr ⟨a, b, hab, hts.trans hsub⟩))
    (fun _ hs₁ _ hs₂ ↦ by
      rcases hs₁ with rfl | ⟨a₁, b₁, hab₁, hsub₁⟩
      · simpa using hs₂
      · rcases hs₂ with rfl | ⟨a₂, b₂, hab₂, hsub₂⟩
        · simpa using Or.inr ⟨a₁, b₁, hab₁, hsub₁⟩
        · refine Or.inr ⟨min a₁ a₂, max b₁ b₂,
            (min_le_left a₁ a₂).trans (hab₁.trans (le_max_left b₁ b₂)),
            union_subset (hsub₁.trans (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
              (hsub₂.trans (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))⟩)
    (fun x ↦ Or.inr ⟨x, x, le_rfl, fun y hy ↦ by
      rw [mem_singleton_iff.mp hy]; exact ⟨le_rfl, le_rfl⟩⟩)

/-- Characterization of bounded sets in `intervalBornology X`. -/
@[simp]
theorem isBounded_intervalBornology_iff [LinearOrder X] {s : Set X} :
    @Bornology.IsBounded X (intervalBornology X) s ↔
      s = ∅ ∨ ∃ a b : X, a ≤ b ∧ s ⊆ Icc a b :=
  Bornology.isBounded_ofBounded_iff _

/-- On a nonempty linear order `(X, ≤)`, a set is bounded in `intervalBornology X` iff it is
contained in some interval `[a, b]` with `a ≤ b`. -/
theorem isBounded_intervalBornology_iff_nonempty [LinearOrder X] [Nonempty X] {s : Set X} :
    @Bornology.IsBounded X (intervalBornology X) s ↔
      ∃ a b : X, a ≤ b ∧ s ⊆ Icc a b := by
  rw [isBounded_intervalBornology_iff]
  refine ⟨fun h ↦ h.elim (fun hs ↦ ?_) id, Or.inr⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨x₀, x₀, le_rfl, hs.symm ▸ empty_subset _⟩

/-- On a nonempty linear order `(X, ≤)`, the closed intervals `{[a, b] : a, b ∈ X, a ≤ b}` form a
bornology base (`Bornology.IsBase`) for `intervalBornology X` (`main.tex:189-190`). -/
theorem isBase_intervalBase [LinearOrder X] [Nonempty X] :
    @Bornology.IsBase X (intervalBornology X) (intervalBase X) := by
  rw [@Bornology.isBase_iff_isBounded_iff X (intervalBornology X)]
  intro s
  rw [isBounded_intervalBornology_iff_nonempty]
  refine ⟨fun ⟨a, b, hab, hsub⟩ ↦ ⟨Icc a b, ⟨a, b, hab, rfl⟩, hsub⟩, ?_⟩
  rintro ⟨_, ⟨a, b, hab, rfl⟩, hsub⟩
  exact ⟨a, b, hab, hsub⟩

/-- On a nonempty linear order `(X, ≤)`, `intervalBornology X` coincides with Mathlib's
`orderBornology` (`BddBelow s ∧ BddAbove s`). -/
theorem intervalBornology_eq_orderBornology [LinearOrder X] [Nonempty X] :
    intervalBornology X = orderBornology := by
  rw [Bornology.ext_iff_isBounded]
  intro s
  rw [isBounded_intervalBornology_iff_nonempty, orderBornology_isBounded]
  refine ⟨fun ⟨a, b, _, hsub⟩ ↦
    ⟨⟨a, fun x hx ↦ (hsub hx).1⟩, ⟨b, fun x hx ↦ (hsub hx).2⟩⟩, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨min a b, max a b, min_le_max, fun x hx ↦
    ⟨(min_le_left a b).trans (ha hx), (hb hx).trans (le_max_right a b)⟩⟩

/-- `intervalBornology X` also equals `Bornology.generateFrom (intervalBase X)`. -/
theorem intervalBornology_eq_generateFrom [LinearOrder X] :
    intervalBornology X = Bornology.generateFrom (intervalBase X) := by
  apply le_antisymm
  · rw [Bornology.le_iff_isBounded]
    intro s hs
    rcases isBounded_intervalBornology_iff.mp hs with rfl | ⟨a, b, hab, hsub⟩
    · exact @Bornology.isBounded_empty X (Bornology.generateFrom (intervalBase X))
    · have hmem : Icc a b ∈ intervalBase X := ⟨a, b, hab, rfl⟩
      exact (Bornology.isBounded_generateFrom_of_mem hmem).subset hsub
  · rw [Bornology.generateFrom_le_iff]
    rintro _ ⟨a, b, hab, rfl⟩
    exact isBounded_intervalBornology_iff.mpr (Or.inr ⟨a, b, hab, Subset.rfl⟩)

/-- `X ∈ ℬ_≤` if and only if `(X, ≤)` is bounded (`main.tex:190`: "Clearly, `X ∈ ℬ_≤` if and only
if `(X, ≤)` is bounded"). -/
theorem isBounded_univ_intervalBornology_iff [LinearOrder X] :
    @Bornology.IsBounded X (intervalBornology X) univ ↔ IsBoundedLinearOrder X := by
  rw [isBounded_intervalBornology_iff, isBoundedLinearOrder_iff,
    IsLeftBoundedOrder, IsRightBoundedOrder]
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · simp [eq_empty_of_isEmpty (univ : Set X), hEmpty]
  · have huniv : (univ : Set X) ≠ ∅ := univ_nonempty.ne_empty
    simp only [huniv, false_or, not_isEmpty_of_nonempty X]
    refine ⟨fun ⟨a, b, _, hsub⟩ ↦
      ⟨⟨a, fun x ↦ (hsub (mem_univ x)).1⟩, ⟨b, fun x ↦ (hsub (mem_univ x)).2⟩⟩, ?_⟩
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨x₀⟩ := hNe
    exact ⟨a, b, (ha x₀).trans (hb x₀), fun x _ ↦ ⟨ha x, hb x⟩⟩

/-- A bornology `ℬ` on a set `X` **has an interval base** (`main.tex:192-194`) if there exists a
linear order `≤` on `X` such that `ℬ = ℬ_≤` (`intervalBornology X`). -/
def HasIntervalBase (X : Type*) [b : Bornology X] : Prop :=
  ∃ (inst : LinearOrder X), b = @intervalBornology X inst

theorem hasIntervalBase_def (X : Type*) [b : Bornology X] :
    HasIntervalBase X ↔ ∃ (inst : LinearOrder X), b = @intervalBornology X inst :=
  Iff.rfl

/-- On a nonempty type `X`, `HasIntervalBase X` holds iff there exists a linear order on `X` whose
closed intervals `{[a, b] : a ≤ b}` form a `Bornology.IsBase`. -/
theorem hasIntervalBase_iff_exists_isBase [b : Bornology X] [Nonempty X] :
    HasIntervalBase X ↔
      ∃ (inst : LinearOrder X), @Bornology.IsBase X b (@intervalBase X inst.toPreorder) := by
  refine ⟨fun ⟨inst, h⟩ ↦ ⟨inst, h ▸ @isBase_intervalBase X inst ‹_›⟩,
    fun ⟨inst, hB⟩ ↦ ⟨inst, Bornology.IsBase.eq_of_isBase hB (@isBase_intervalBase X inst ‹_›)⟩⟩

/-- A bornology `ℬ` on a set `X` has a **base linearly ordered by inclusion** (`main.tex:358-359`)
if there exists a bornology base `ℬ' ⊆ ℬ` that is a chain under `⊆`. -/
def HasLinearlyOrderedBase (X : Type*) [Bornology X] : Prop :=
  ∃ ℬ : Set (Set X), Bornology.IsBase ℬ ∧ IsChain (· ⊆ ·) ℬ

theorem hasLinearlyOrderedBase_def (X : Type*) [Bornology X] :
    HasLinearlyOrderedBase X ↔ ∃ ℬ : Set (Set X), Bornology.IsBase ℬ ∧ IsChain (· ⊆ ·) ℬ :=
  Iff.rfl

/-- A linearly ordered set `(X, ≤)` is the **ordinal sum of an antiordinal and an ordinal**
(`main.tex:344-354`) if `X` decomposes into disjoint subsets `X_l` and `X_r` with `X_l < X_r`
such that `X_l` is left well-ordered by `≤` (an antiordinal) and `X_r` is right well-ordered by `≤`
(an ordinal). -/
def IsAntiordinalPlusOrdinal (X : Type*) [LinearOrder X] : Prop :=
  ∃ X_l X_r : Set X,
    X_l ∪ X_r = univ ∧
    Disjoint X_l X_r ∧
    (∀ x ∈ X_l, ∀ y ∈ X_r, x < y) ∧
    IsLeftWellOrdered (· ≤ ·) X_l ∧
    IsRightWellOrdered (· ≤ ·) X_r

/-- Unfolding characterization of `IsAntiordinalPlusOrdinal`. -/
theorem isAntiordinalPlusOrdinal_iff [LinearOrder X] :
    IsAntiordinalPlusOrdinal X ↔
      ∃ X_l X_r : Set X,
        X_l ∪ X_r = univ ∧
        Disjoint X_l X_r ∧
        (∀ x ∈ X_l, ∀ y ∈ X_r, x < y) ∧
        IsLeftWellOrdered (· ≤ ·) X_l ∧
        IsRightWellOrdered (· ≤ ·) X_r :=
  Iff.rfl

/-- A bornology `ℬ` on `X` has a **boundedly extremal interval base** if `ℬ = ℬ_≤` for a linear
order `≤` on `X` in which either every nonempty `ℬ`-bounded set has a `≤`-least element or every
nonempty `ℬ`-bounded set has a `≤`-greatest element. This is the sharp condition under which the
selector proof in `main.tex:326-340` applies without cross-cut jump discontinuity. -/
def HasBoundedExtrIntervalBase (X : Type*) [b : Bornology X] : Prop :=
  ∃ (inst : LinearOrder X),
    b = @intervalBornology X inst ∧
    ((∀ Y : Set X, Bornology.IsBounded Y → Y.Nonempty → ∃ m ∈ Y, ∀ y ∈ Y, @LE.le X inst.toLE m y) ∨
     (∀ Y : Set X, Bornology.IsBounded Y → Y.Nonempty → ∃ m ∈ Y, ∀ y ∈ Y, @LE.le X inst.toLE y m))

/-- Unfolding characterization of `HasBoundedExtrIntervalBase`. -/
theorem hasBoundedExtrIntervalBase_iff [b : Bornology X] :
    HasBoundedExtrIntervalBase X ↔
      ∃ (inst : LinearOrder X),
        b = @intervalBornology X inst ∧
        ((∀ Y : Set X, Bornology.IsBounded Y → Y.Nonempty →
            ∃ m ∈ Y, ∀ y ∈ Y, @LE.le X inst.toLE m y) ∨
         (∀ Y : Set X, Bornology.IsBounded Y → Y.Nonempty →
            ∃ m ∈ Y, ∀ y ∈ Y, @LE.le X inst.toLE y m)) :=
  Iff.rfl

theorem HasBoundedExtrIntervalBase.hasIntervalBase [Bornology X]
    (h : HasBoundedExtrIntervalBase X) : HasIntervalBase X :=
  let ⟨inst, hb, _⟩ := h
  ⟨inst, hb⟩

end OrderAndIntervalBornology

end Papers.arxiv_2101_07199
