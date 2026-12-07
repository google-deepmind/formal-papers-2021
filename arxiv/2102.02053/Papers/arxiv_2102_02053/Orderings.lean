module

public import Papers.arxiv_2102_02053.Hyperballean

import Mathlib.SetTheory.Ordinal.Family

/-!
# Compatible Linear Orderings and Selectors of Coarse Spaces

This module formalizes compatible linear orderings on coarse spaces, the stability
characterization of $2$-selectors, selectors induced by compatible linear orders and well-orders,
passage of $2$-selectors to associated discrete bornological coarse spaces, coarse-embedding
descent and coarse invariance of selectors, and the interval-base characterization of discrete
coarse spaces admitting $2$-selectors from Igor Protasov, *Selectors and orderings of coarse spaces*
(`main.tex`, arXiv:2102.02053v3).

## Main declarations

- `Papers.arxiv_2102_02053.IsCompatibleOrder`,
  `Papers.arxiv_2102_02053.IsCoarseEmbedding.isCompatibleOrder`,
  `Papers.arxiv_2102_02053.IsCompatibleOrder.subtype`: compatible linear orders and
  subspace/embedding pullback.
- `Papers.arxiv_2102_02053.prop1_isSelector_pairFamily_iff`: stability characterization of
  $2$-selectors.
- `Papers.arxiv_2102_02053.minTwoSelectorFun`,
  `Papers.arxiv_2102_02053.IsCompatibleOrder.isSelector_minTwoSelectorFun`,
  `Papers.arxiv_2102_02053.IsCompatibleOrder.admitsTwoSelector`,
  `Papers.arxiv_2102_02053.IsCompatibleOrder.exists_controlled_minTwoSelectorFun`,
  `Papers.arxiv_2102_02053.IsCompatibleOrder.isBounded_Icc`,
  `Papers.arxiv_2102_02053.IsCompatibleOrder.isSmall_Icc`: minimum $2$-selectors and boundedness
  of closed intervals under compatible orders.
- `Papers.arxiv_2102_02053.wellOrderMinSelector`,
  `Papers.arxiv_2102_02053.IsCompatibleOrder.isGlobalSelector_wellOrderMinSelector`,
  `Papers.arxiv_2102_02053.IsCompatibleOrder.admitsGlobalSelector`: global minimum selector of a
  compatible well-order.
- `Papers.arxiv_2102_02053.IsSelector.ofBornology_toBornology`,
  `Papers.arxiv_2102_02053.AdmitsTwoSelector.ofBornology_toBornology`: persistence of
  $2$-selectors on `@ofBornology X (toBornology X)`.
- `Papers.arxiv_2102_02053.IsCoarseEmbedding.admitsGlobalSelector`,
  `Papers.arxiv_2102_02053.IsCoarseEmbedding.admitsBornologousSelector`,
  `Papers.arxiv_2102_02053.IsCoarseEmbedding.admitsTwoSelector`,
  `Papers.arxiv_2102_02053.IsCoarselyEquivalent.admitsGlobalSelector_iff`,
  `Papers.arxiv_2102_02053.IsCoarselyEquivalent.admitsBornologousSelector_iff`,
  `Papers.arxiv_2102_02053.IsCoarselyEquivalent.admitsTwoSelector_iff`: descent along coarse
  embeddings and coarse equivalence invariance.
- `Papers.arxiv_2102_02053.isCompatibleOrder_ofBornology_of_isBase_Icc`,
  `Papers.arxiv_2102_02053.admitsTwoSelector_ofBornology_iff_exists_interval_isBase`:
  characterization of $2$-selectors on nonempty discrete coarse spaces $X_{\mathcal{B}}$ via
  interval bases.
- `Papers.arxiv_2102_02053.isCompatibleOrder_ofPseudoMetricSpace_real`,
  `Papers.arxiv_2102_02053.admitsTwoSelector_ofPseudoMetricSpace_real`,
  `Papers.arxiv_2102_02053.isCompatibleOrder_ofPseudoMetricSpace_int`,
  `Papers.arxiv_2102_02053.admitsTwoSelector_ofPseudoMetricSpace_int`,
  `Papers.arxiv_2102_02053.isCompatibleOrder_ofPseudoMetricSpace_nat`,
  `Papers.arxiv_2102_02053.admitsGlobalSelector_ofPseudoMetricSpace_nat`,
  `Papers.arxiv_2102_02053.exists_not_isCompatibleOrder_ofPseudoMetricSpace_nat`: metric witnesses
  on `ℝ`, `ℤ`, and `ℕ`.
- `Papers.arxiv_2102_02053.isBase_Icc_bot_nat`,
  `Papers.arxiv_2102_02053.admitsTwoSelector_ofBornology_bot_nat_via_thm1`,
  `Papers.arxiv_2102_02053.admitsTwoSelector_ofBornology_toBornology_real`,
  `Papers.arxiv_2102_02053.admitsTwoSelector_int_iff_real`: witnesses for Theorem 1,
  Proposition 4, and Proposition 5 on `ℕ`, `ℤ`, and `ℝ`.

## Source correspondence

- Specification file: `main.tex` (arXiv:2102.02053v3):
  - Section 1, Theorem 1 [8]:
    `Papers.arxiv_2102_02053.isCompatibleOrder_ofBornology_of_isBase_Icc`,
    `Papers.arxiv_2102_02053.admitsTwoSelector_ofBornology_iff_exists_interval_isBase`.
  - Section 2, Proposition 1: `Papers.arxiv_2102_02053.prop1_isSelector_pairFamily_iff`.
  - Section 2, compatible linear orders: `Papers.arxiv_2102_02053.IsCompatibleOrder`,
    `Papers.arxiv_2102_02053.IsCoarseEmbedding.isCompatibleOrder`,
    `Papers.arxiv_2102_02053.IsCompatibleOrder.subtype`.
  - Section 2, Proposition 2 (i)–(iii): `Papers.arxiv_2102_02053.minTwoSelectorFun`,
    `Papers.arxiv_2102_02053.IsCompatibleOrder.isSelector_minTwoSelectorFun`,
    `Papers.arxiv_2102_02053.IsCompatibleOrder.admitsTwoSelector`,
    `Papers.arxiv_2102_02053.IsCompatibleOrder.exists_controlled_minTwoSelectorFun`,
    `Papers.arxiv_2102_02053.IsCompatibleOrder.isBounded_Icc`,
    `Papers.arxiv_2102_02053.IsCompatibleOrder.isSmall_Icc`.
  - Section 2, Proposition 3: `Papers.arxiv_2102_02053.wellOrderMinSelector`,
    `Papers.arxiv_2102_02053.IsCompatibleOrder.isGlobalSelector_wellOrderMinSelector`,
    `Papers.arxiv_2102_02053.IsCompatibleOrder.admitsGlobalSelector`.
  - Section 2, Proposition 4: `Papers.arxiv_2102_02053.IsSelector.ofBornology_toBornology`,
    `Papers.arxiv_2102_02053.AdmitsTwoSelector.ofBornology_toBornology`.
  - Section 2, Proposition 5: `Papers.arxiv_2102_02053.IsCoarseEmbedding.admitsGlobalSelector`,
    `Papers.arxiv_2102_02053.IsCoarseEmbedding.admitsBornologousSelector`,
    `Papers.arxiv_2102_02053.IsCoarseEmbedding.admitsTwoSelector`,
    `Papers.arxiv_2102_02053.IsCoarselyEquivalent.admitsGlobalSelector_iff`,
    `Papers.arxiv_2102_02053.IsCoarselyEquivalent.admitsBornologousSelector_iff`,
    `Papers.arxiv_2102_02053.IsCoarselyEquivalent.admitsTwoSelector_iff`.

## Formalization notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2102_02053

open Set Function
open scoped SetRel
open CoarseSpace

section CompatibleOrder

/-- A linear order on a coarse space `X` is **compatible** with the coarse structure if for every
controlled entourage `E` there exists a controlled superset `F ⊇ E` such that whenever
`y ∉ F.image {x}`, every `x' ∈ E.image {x}` lies on the same side of `y` as `x`. -/
class IsCompatibleOrder (X : Type*) [CoarseSpace X] [LinearOrder X] : Prop where
  /-- Existence of a controlled order-preserving thickening `F ⊇ E` for every controlled `E`. -/
  compatible : ∀ ⦃E : SetRel X X⦄, IsControlled E →
    ∃ F : SetRel X X, IsControlled F ∧ E ⊆ F ∧ ∀ ⦃x y : X⦄, y ∉ F.image {x} →
      (x < y → ∀ x' ∈ E.image {x}, x' < y) ∧ (y < x → ∀ x' ∈ E.image {x}, y < x')

section Basic
variable {X Y : Type*} [CoarseSpace X] [LinearOrder X]

variable (X) in
theorem isCompatibleOrder_def :
    IsCompatibleOrder X ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E →
      ∃ F : SetRel X X, IsControlled F ∧ E ⊆ F ∧ ∀ ⦃x y : X⦄, y ∉ F.image {x} →
        (x < y → ∀ x' ∈ E.image {x}, x' < y) ∧ (y < x → ∀ x' ∈ E.image {x}, y < x') :=
  ⟨fun h ↦ h.compatible, fun h ↦ ⟨h⟩⟩
theorem isCompatibleOrder_iff :
    IsCompatibleOrder X ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E →
      ∃ F : SetRel X X, IsControlled F ∧ E ⊆ F ∧ ∀ ⦃x y : X⦄, y ∉ F.image {x} →
        (x < y → ∀ x' ∈ E.image {x}, x' < y) ∧ (y < x → ∀ x' ∈ E.image {x}, y < x') :=
  isCompatibleOrder_def X
/-- Every controlled entourage in a coarse space with a compatible linear order admits a
controlled superset preserving strict inequalities toward exterior points. -/
theorem IsCompatibleOrder.exists_superset [IsCompatibleOrder X] {E : SetRel X X}
    (hE : IsControlled E) :
    ∃ F : SetRel X X, IsControlled F ∧ E ⊆ F ∧ ∀ ⦃x y : X⦄, y ∉ F.image {x} →
      (x < y → ∀ x' ∈ E.image {x}, x' < y) ∧ (y < x → ∀ x' ∈ E.image {x}, y < x') :=
  IsCompatibleOrder.compatible hE
/-- Compatibility of a linear order pulls back along any strictly monotone coarse embedding. -/
theorem IsCoarseEmbedding.isCompatibleOrder [CoarseSpace Y] [LinearOrder Y] [IsCompatibleOrder Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) (hmono : StrictMono f) : IsCompatibleOrder X where
  compatible E hE := by
    rcases IsCompatibleOrder.exists_superset (hf.isBornologous hE) with ⟨F', hF', hEF', hord⟩
    refine ⟨Prod.map f f ⁻¹' F', hf.preimage_isControlled hF',
      (subset_preimage_image _ _).trans (preimage_mono hEF'), fun x y hyF ↦ ?_⟩
    have hyF' : f y ∉ F'.image {f x} := fun ⟨_, hz, hzy⟩ ↦
      hyF ⟨x, mem_singleton x, by rwa [mem_singleton_iff.mp hz] at hzy⟩
    rcases hord hyF' with ⟨hlt, hgt⟩
    refine ⟨fun hxy x' ⟨_, hz, hzx'⟩ ↦ ?_, fun hyx x' ⟨_, hz, hzx'⟩ ↦ ?_⟩
    · rw [mem_singleton_iff.mp hz] at hzx'
      exact hmono.lt_iff_lt.mp (hlt (hmono hxy) (f x') ⟨f x, mem_singleton _, ⟨(x, x'), hzx', rfl⟩⟩)
    · rw [mem_singleton_iff.mp hz] at hzx'
      exact hmono.lt_iff_lt.mp (hgt (hmono hyx) (f x') ⟨f x, mem_singleton _, ⟨(x, x'), hzx', rfl⟩⟩)
/-- Every coarse subspace of a coarse space with a compatible linear order inherits a compatible
linear order. -/
instance IsCompatibleOrder.subtype [IsCompatibleOrder X] {p : X → Prop} :
    IsCompatibleOrder (Subtype p) :=
  IsCoarseEmbedding.isCompatibleOrder isCoarseEmbedding_subtypeVal (Subtype.strictMono_coe p)
end Basic
end CompatibleOrder

section TwoSelectorCharacterization
variable {X : Type*}

private lemma exists_eq_pair_of_mem_pairFamily {A : pairFamily X} {x : X}
    (hx : x ∈ (A.1 : Set X)) : ∃ y : X, x ≠ y ∧ A.1 = pairSet x y := by
  rcases mem_pairFamily_iff_exists_ne.mp A.2 with ⟨a, b, hab, hEq⟩
  rcases (by simpa only [hEq, mem_insert_iff, mem_singleton_iff] using hx : x = a ∨ x = b) with
    rfl | rfl
  · exact ⟨b, hab, Hyperballean.coe_injective hEq⟩
  · exact ⟨a, hab.symm, Hyperballean.coe_injective (by rw [hEq, coe_pairSet, pair_comm])⟩

private lemma pair_subtype_comm {x y : X} (hne : x ≠ y) :
    (⟨pairSet x y, pairSet_mem_pairFamily hne⟩ : pairFamily X) =
      ⟨pairSet y x, pairSet_mem_pairFamily hne.symm⟩ :=
  Subtype.ext (pairSet_comm x y)

private lemma prop1_contradiction_aux {f : pairFamily X → X}
    (hfmem : ∀ A : pairFamily X, f A ∈ (A.1 : Set X)) {E F₀ : SetRel X X} (hEsymm : E.IsSymm)
    (hEF₀ : E ⊆ F₀)
    (hstab : ∀ ⦃x y : X⦄ (hne : x ≠ y), y ∉ F₀.image {x} →
      f ⟨pairSet x y, pairSet_mem_pairFamily hne⟩ = x →
      ∀ x' ∈ E.image {x}, ∀ hne' : x' ≠ y,
        f ⟨pairSet x' y, pairSet_mem_pairFamily hne'⟩ = x')
    {A A' : pairFamily X} (hsub : (A.1 : Set X) ⊆ E.image (A'.1 : Set X))
    (hxx' : f A ≠ f A') (hnotF₀ : f A' ∉ F₀.image {f A})
    (hQ : f ⟨pairSet (f A) (f A'), pairSet_mem_pairFamily hxx'⟩ = f A) : False := by
  rcases exists_eq_pair_of_mem_pairFamily (hfmem A') with ⟨y', hx'y', hA'eq⟩
  rcases hsub (hfmem A) with ⟨w', hw'A', hw'x⟩
  have hxw' : (f A, w') ∈ E := hEsymm.symm w' (f A) hw'x
  rcases (by simpa only [hA'eq, coe_pairSet, mem_insert_iff, mem_singleton_iff]
      using hw'A' : w' = f A' ∨ w' = y') with hw'eq | hw'eq
  · exact hnotF₀ ⟨f A, mem_singleton _, hw'eq ▸ hEF₀ hxw'⟩
  · subst hw'eq
    have hy'x' : w' ≠ f A' := hx'y'.symm
    have hfy' : f ⟨pairSet w' (f A'), pairSet_mem_pairFamily hy'x'⟩ = w' :=
      hstab hxx' hnotF₀ hQ w' ⟨f A, mem_singleton _, hxw'⟩ hy'x'
    have hA'pair : A' = ⟨pairSet w' (f A'), pairSet_mem_pairFamily hy'x'⟩ :=
      Subtype.ext (hA'eq.trans (pairSet_comm (f A') w'))
    exact hx'y' (by conv_lhs => rw [hA'pair]; exact hfy')

/-- A choice function `f : pairFamily X → X` with `f A ∈ A` is a $2$-selector if and only if
every controlled entourage `E` is contained in a controlled entourage `F` outside which `f` is
locally constant in the `E`-ball of the first point. -/
theorem prop1_isSelector_pairFamily_iff [CoarseSpace X] {f : pairFamily X → X}
    (hfmem : ∀ A : pairFamily X, f A ∈ (A.1 : Set X)) :
    IsSelector (pairFamily X) f ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E →
      ∃ F : SetRel X X, IsControlled F ∧ E ⊆ F ∧ ∀ ⦃x y : X⦄ (hne : x ≠ y), y ∉ F.image {x} →
        (f ⟨pairSet x y, pairSet_mem_pairFamily hne⟩ = x →
          ∀ x' ∈ E.image {x}, ∀ hne' : x' ≠ y,
            f ⟨pairSet x' y, pairSet_mem_pairFamily hne'⟩ = x') ∧
        (f ⟨pairSet x y, pairSet_mem_pairFamily hne⟩ = y →
          ∀ x' ∈ E.image {x}, ∀ hne' : x' ≠ y,
            f ⟨pairSet x' y, pairSet_mem_pairFamily hne'⟩ = y) := by
  refine ⟨fun hf E hE ↦ ?_, fun hstab ↦ ⟨fun R hR ↦ ?_, hfmem⟩⟩
  · let E₁ : SetRel X X := SetRel.id ∪ E ∪ E.inv
    have hE₁ : IsControlled E₁ := hE.symm_refl_superset
    have hEE₁ : E ⊆ E₁ := subset_union_right.trans subset_union_left
    let R₀ : SetRel (pairFamily X) (pairFamily X) :=
      Prod.map Subtype.val Subtype.val ⁻¹' expRel E₁
    let F₀ : SetRel X X := Prod.map f f '' R₀
    have hF₀ : IsControlled F₀ :=
      hf.isBornologous (isControlled_comap_preimage (isControlled_expRel hE₁))
    refine ⟨E₁ ∪ F₀ ∪ (E₁ ○ F₀.inv), (hE₁.union hF₀).union (hE₁.comp hF₀.inv),
      hEE₁.trans (subset_union_left.trans subset_union_left), fun x y hne hyF ↦ ?_⟩
    have hstep : ∀ {x' : X} (hx' : x' ∈ E.image {x}) (hne' : x' ≠ y),
        (f ⟨pairSet x y, pairSet_mem_pairFamily hne⟩,
          f ⟨pairSet x' y, pairSet_mem_pairFamily hne'⟩) ∈ F₀ := by
      rintro x' ⟨_, hz, hxx'⟩ hne'
      rw [mem_singleton_iff.mp hz] at hxx'
      refine ⟨(⟨pairSet x y, pairSet_mem_pairFamily hne⟩,
        ⟨pairSet x' y, pairSet_mem_pairFamily hne'⟩), mem_expRel_iff.mpr ⟨?_, ?_⟩, rfl⟩
      · intro w hw; rcases mem_insert_iff.mp hw with rfl | hwy
        · exact ⟨x', mem_insert x' {y}, Or.inr hxx'⟩
        · exact ⟨y, mem_insert_of_mem x' (mem_singleton y),
            mem_singleton_iff.mp hwy ▸ Or.inl (Or.inl rfl)⟩
      · intro w hw; rcases mem_insert_iff.mp hw with rfl | hwy
        · exact ⟨x, mem_insert x {y}, hEE₁ hxx'⟩
        · exact ⟨y, mem_insert_of_mem x (mem_singleton y),
            mem_singleton_iff.mp hwy ▸ Or.inl (Or.inl rfl)⟩
    refine ⟨fun hfx x' hx' hne' ↦ ?_, fun hfy x' hx' hne' ↦ ?_⟩
    · let P' : pairFamily X := ⟨pairSet x' y, pairSet_mem_pairFamily hne'⟩
      have hpair : (x, f P') ∈ F₀ := hfx ▸ hstep hx' hne'
      rcases mem_insert_iff.mp (hfmem P') with hfx' | hfy'
      · exact hfx'
      · rw [mem_singleton_iff.mp hfy'] at hpair
        exact (hyF ⟨x, mem_singleton x, Or.inl (Or.inr hpair)⟩).elim
    · let P' : pairFamily X := ⟨pairSet x' y, pairSet_mem_pairFamily hne'⟩
      have hpair : (y, f P') ∈ F₀ := hfy ▸ hstep hx' hne'
      rcases hx' with ⟨_, hz, hxx'⟩; rw [mem_singleton_iff.mp hz] at hxx'
      rcases mem_insert_iff.mp (hfmem P') with hfx' | hfy'
      · rw [hfx'] at hpair
        exact (hyF ⟨x, mem_singleton x, Or.inr ⟨x', hEE₁ hxx', hpair⟩⟩).elim
      · exact mem_singleton_iff.mp hfy'
  · rw [isControlled_subtype_iff] at hR
    rcases isControlled_hyperballean_iff_refl_symm.mp hR with ⟨E, hE, _, hEsymm, hRE⟩
    rcases hstab hE with ⟨F₀, hF₀, hEF₀, hF₀stab⟩
    refine hF₀.symm_refl_superset.mono ?_
    rintro _ ⟨⟨A, A'⟩, hAA', rfl⟩
    rcases mem_expRel_iff.mp (hRE ⟨(A, A'), hAA', rfl⟩) with ⟨hAA'E, hA'AE⟩
    by_contra hnotF
    have hxx' : f A ≠ f A' := fun heq ↦ hnotF (Or.inl (Or.inl heq))
    let Q : pairFamily X := ⟨pairSet (f A) (f A'), pairSet_mem_pairFamily hxx'⟩
    rcases mem_insert_iff.mp (hfmem Q) with hQx | hQx'
    · exact prop1_contradiction_aux hfmem hEsymm hEF₀ (fun _ _ hne hy ↦ (hF₀stab hne hy).1)
        hAA'E hxx'
        (fun ⟨_, hz, hzx'⟩ ↦ hnotF (Or.inl (Or.inr (by rwa [mem_singleton_iff.mp hz] at hzx'))))
        hQx
    · refine prop1_contradiction_aux hfmem hEsymm hEF₀ (fun _ _ hne hy ↦ (hF₀stab hne hy).1)
        hA'AE hxx'.symm
        (fun ⟨_, hz, hzx⟩ ↦ hnotF (Or.inr (by rwa [mem_singleton_iff.mp hz] at hzx))) ?_
      rw [← pair_subtype_comm hxx']; exact mem_singleton_iff.mp hQx'
end TwoSelectorCharacterization

section CompatibleOrderSelectors
section LinearOrder
variable {X : Type*} [LinearOrder X]

variable (X) in
/-- The minimum element of a $2$-element subset `A : pairFamily X` with respect to a linear
order on `X`. -/
noncomputable def minTwoSelectorFun (A : pairFamily X) : X :=
  (Set.finite_of_encard_eq_coe A.2).toFinset.min'
    ((Set.Finite.toFinset_nonempty _).mpr A.1.nonempty)
theorem minTwoSelectorFun_def (A : pairFamily X) :
    minTwoSelectorFun X A = (Set.finite_of_encard_eq_coe A.2).toFinset.min'
      ((Set.Finite.toFinset_nonempty _).mpr A.1.nonempty) := rfl
/-- `minTwoSelectorFun X A` belongs to the underlying pair `A`. -/
theorem minTwoSelectorFun_mem (A : pairFamily X) : minTwoSelectorFun X A ∈ (A.1 : Set X) :=
  (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ _)
/-- `minTwoSelectorFun X A` is a lower bound for all elements of `A`. -/
theorem minTwoSelectorFun_le {A : pairFamily X} {x : X} (hx : x ∈ (A.1 : Set X)) :
    minTwoSelectorFun X A ≤ x :=
  Finset.min'_le _ x ((Set.Finite.mem_toFinset _).mpr hx)
@[simp, grind =] theorem minTwoSelectorFun_pair {x y : X} (hne : x ≠ y) :
    minTwoSelectorFun X ⟨pairSet x y, pairSet_mem_pairFamily hne⟩ = min x y := by
  let P : pairFamily X := ⟨pairSet x y, pairSet_mem_pairFamily hne⟩
  refine le_antisymm ?_ ?_
  · rcases min_choice x y with hmin | hmin <;> rw [hmin]
    · exact minTwoSelectorFun_le (mem_insert x {y})
    · exact minTwoSelectorFun_le (mem_insert_of_mem x (mem_singleton y))
  · rcases mem_insert_iff.mp (minTwoSelectorFun_mem P) with hmem | hmem
    · rw [hmem]; exact min_le_left x y
    · rw [mem_singleton_iff.mp hmem]; exact min_le_right x y
end LinearOrder

section CompatibleTwoSelector
variable {X : Type*} [CoarseSpace X] [LinearOrder X] [IsCompatibleOrder X]

/-- If `X` carries a linear order compatible with its coarse structure, then `minTwoSelectorFun X`
is a $2$-selector on `X`. -/
theorem IsCompatibleOrder.isSelector_minTwoSelectorFun :
    IsSelector (pairFamily X) (minTwoSelectorFun X) := by
  refine (prop1_isSelector_pairFamily_iff minTwoSelectorFun_mem).mpr fun E hE ↦ ?_
  rcases IsCompatibleOrder.exists_superset hE with ⟨F, hF, hEF, hord⟩
  refine ⟨F, hF, hEF, fun x y hne hyF ↦ ?_⟩
  rcases hord hyF with ⟨hlt, hgt⟩
  refine ⟨fun hmin x' hx' hne' ↦ ?_, fun hmin x' hx' hne' ↦ ?_⟩
  · rw [minTwoSelectorFun_pair hne] at hmin
    rw [minTwoSelectorFun_pair hne',
      min_eq_left (hlt (lt_of_le_of_ne (hmin ▸ min_le_right x y) hne) x' hx').le]
  · rw [minTwoSelectorFun_pair hne] at hmin
    rw [minTwoSelectorFun_pair hne',
      min_eq_right (hgt (lt_of_le_of_ne (hmin ▸ min_le_left x y) hne.symm) x' hx').le]
/-- Every coarse space equipped with a compatible linear order admits a $2$-selector. -/
theorem IsCompatibleOrder.admitsTwoSelector : AdmitsTwoSelector X :=
  ⟨minTwoSelectorFun X, IsCompatibleOrder.isSelector_minTwoSelectorFun⟩
/-- For every controlled entourage `E` under a compatible linear order, there exists a controlled
superset `H ⊇ E` containing `(min A, min A')` whenever `(A, A') ∈ expRel E`. -/
theorem IsCompatibleOrder.exists_controlled_minTwoSelectorFun {E : SetRel X X}
    (hE : IsControlled E) :
    ∃ H : SetRel X X, IsControlled H ∧ E ⊆ H ∧ ∀ ⦃A A' : pairFamily X⦄,
      (A.1, A'.1) ∈ expRel E → (minTwoSelectorFun X A, minTwoSelectorFun X A') ∈ H := by
  let R : SetRel (pairFamily X) (pairFamily X) :=
    Prod.map Subtype.val Subtype.val ⁻¹' expRel E
  have hH₀ : IsControlled (Prod.map (minTwoSelectorFun X) (minTwoSelectorFun X) '' R) :=
    IsCompatibleOrder.isSelector_minTwoSelectorFun.isBornologous
      (isControlled_comap_preimage (isControlled_expRel hE))
  exact ⟨E ∪ Prod.map (minTwoSelectorFun X) (minTwoSelectorFun X) '' R, hE.union hH₀,
    subset_union_left, fun A A' hAA' ↦ Or.inr ⟨(A, A'), hAA', rfl⟩⟩
/-- In a connected coarse space with a compatible linear order, every closed order interval
`Set.Icc a b` is finitely coarsely bounded. -/
theorem IsCompatibleOrder.isBounded_Icc [IsConnected X] (a b : X) :
    IsBounded (Set.Icc a b) := by
  rcases IsCompatibleOrder.exists_superset (IsConnected.isControlled_pair a b) with
    ⟨F, hF, _, hord⟩
  refine ⟨{a}, finite_singleton a, SetRel.id ∪ F, isControlled_id.union hF, fun c ⟨hac, hcb⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hac with rfl | hlt
  · exact ⟨a, mem_singleton a, Or.inl rfl⟩
  · by_contra hcnot
    have hcF : c ∉ F.image {a} := fun ⟨_, hz, hzc⟩ ↦
      hcnot ⟨a, mem_singleton a, Or.inr (mem_singleton_iff.mp hz ▸ hzc)⟩
    exact ((hord hcF).1 hlt b ⟨a, mem_singleton a, mem_singleton (a, b)⟩).not_ge hcb
/-- In a connected coarse space with a compatible linear order, every closed order interval
`Set.Icc a b` is coarsely small. -/
theorem IsCompatibleOrder.isSmall_Icc [IsConnected X] (a b : X) : IsSmall (Set.Icc a b) :=
  isBounded_iff_isSmall.mp (IsCompatibleOrder.isBounded_Icc a b)
end CompatibleTwoSelector

section WellOrderFun
variable {X : Type*} [LinearOrder X] [WellFoundedLT X]

variable (X) in
/-- The global minimum selector `A ↦ min A` associated to a well-order on `X`. -/
noncomputable def wellOrderMinSelector (A : Hyperballean X) : X :=
  WellFounded.min wellFounded_lt (A : Set X) A.nonempty
theorem wellOrderMinSelector_def (A : Hyperballean X) :
    wellOrderMinSelector X A = WellFounded.min wellFounded_lt (A : Set X) A.nonempty := rfl
/-- `wellOrderMinSelector X A` belongs to `A`. -/
theorem wellOrderMinSelector_mem (A : Hyperballean X) : wellOrderMinSelector X A ∈ (A : Set X) :=
  WellFounded.min_mem wellFounded_lt (A : Set X) A.nonempty
/-- `wellOrderMinSelector X A` is less than or equal to every element of `A`. -/
theorem wellOrderMinSelector_le {A : Hyperballean X} {x : X} (hx : x ∈ (A : Set X)) :
    wellOrderMinSelector X A ≤ x :=
  le_of_not_gt (WellFounded.not_lt_min wellFounded_lt (A : Set X) hx)
end WellOrderFun

section WellOrderCompatible
variable {X : Type*} [CoarseSpace X] [LinearOrder X] [WellFoundedLT X] [IsCompatibleOrder X]

/-- If a well-order on `X` is compatible with `CoarseSpace X`, then `wellOrderMinSelector X` is a
global selector on `X`. -/
theorem IsCompatibleOrder.isGlobalSelector_wellOrderMinSelector :
    IsGlobalSelector (wellOrderMinSelector X) := by
  refine isGlobalSelector_iff.mpr ⟨fun R hR ↦ ?_, wellOrderMinSelector_mem⟩
  rcases isControlled_hyperballean_iff_refl_symm.mp hR with ⟨E, hE, _, hEsymm, hRE⟩
  rcases IsCompatibleOrder.exists_superset hE with ⟨F₀, hF₀, _, hord⟩
  refine hF₀.symm_refl_superset.mono ?_
  rintro _ ⟨⟨A, B⟩, hAB, rfl⟩
  rcases mem_expRel_iff.mp (hRE hAB) with ⟨hABE, hBAE⟩
  let a : X := wellOrderMinSelector X A
  let b : X := wellOrderMinSelector X B
  rcases lt_trichotomy a b with hab | heq | hba
  · refine Or.inl (Or.inr ?_); by_contra hnot
    have hbF₀ : b ∉ F₀.image {a} := fun ⟨_, hz, hzb⟩ ↦
      hnot (by rwa [mem_singleton_iff.mp hz] at hzb)
    rcases hABE (wellOrderMinSelector_mem A) with ⟨y, hyB, hya⟩
    exact ((hord hbF₀).1 hab y ⟨a, mem_singleton a, hEsymm.symm y a hya⟩).not_ge
      (wellOrderMinSelector_le hyB)
  · exact Or.inl (Or.inl heq)
  · refine Or.inr ?_; by_contra hnot
    have haF₀ : a ∉ F₀.image {b} := fun ⟨_, hz, hza⟩ ↦
      hnot (by rwa [mem_singleton_iff.mp hz] at hza)
    rcases hBAE (wellOrderMinSelector_mem B) with ⟨x, hxA, hxb⟩
    exact ((hord haF₀).1 hba x ⟨b, mem_singleton b, hEsymm.symm x b hxb⟩).not_ge
      (wellOrderMinSelector_le hxA)
/-- Every coarse space admitting a compatible well-order admits a global selector. -/
theorem IsCompatibleOrder.admitsGlobalSelector : AdmitsGlobalSelector X :=
  admitsGlobalSelector_iff.mpr
    ⟨wellOrderMinSelector X, IsCompatibleOrder.isGlobalSelector_wellOrderMinSelector⟩
end WellOrderCompatible
end CompatibleOrderSelectors

section DiscreteTwoSelector
variable {X : Type*} [CoarseSpace X] [IsConnected X]

/-- Every $2$-selector of a connected coarse space `X` remains a $2$-selector of the discrete
coarse space `@ofBornology X (toBornology X)` associated to its covering bornology. -/
theorem IsSelector.ofBornology_toBornology {f : pairFamily X → X}
    (hf : IsSelector (pairFamily X) f) :
    @IsSelector X (@ofBornology X (toBornology X)) (pairFamily X) f := by
  refine (@prop1_isSelector_pairFamily_iff X (@ofBornology X (toBornology X)) f hf.mem).mpr
    fun E hE ↦ ?_
  rcases (@isControlled_ofBornology_iff X (toBornology X) E).mp hE with ⟨B, hB, hEB⟩
  have hBbdd : IsBounded B := isBounded_toBornology_iff.mp hB
  let EB : SetRel X X := SetRel.id ∪ B ×ˢ B
  have hEB_ctrl : IsControlled EB := isControlled_id.union (isBounded_iff_isSmall.mp hBbdd)
  rcases (prop1_isSelector_pairFamily_iff hf.mem).mp hf hEB_ctrl with ⟨Fc, hFc, _, hstab⟩
  let B' : Set X := B ∪ Fc.image B
  have hB'bdd : IsBounded B' := hBbdd.union (hBbdd.image_isControlled hFc)
  let FB : SetRel X X := SetRel.id ∪ B' ×ˢ B'
  have hFB_ctrl : @IsControlled X (@ofBornology X (toBornology X)) FB :=
    (@isControlled_ofBornology_iff X (toBornology X) FB).mpr
      ⟨B', isBounded_toBornology_iff.mpr hB'bdd, Subset.rfl⟩
  refine ⟨FB, hFB_ctrl, hEB.trans
    (union_subset_union_right SetRel.id (prod_mono subset_union_left subset_union_left)),
    fun x y hne hyFB ↦ ?_⟩
  by_cases hxB : x ∈ B
  · have hyB' : y ∉ B' := fun hy ↦ hyFB ⟨x, mem_singleton x, Or.inr ⟨Or.inl hxB, hy⟩⟩
    have hyFc : y ∉ Fc.image {x} := fun ⟨_, hz, hzy⟩ ↦
      hyB' (Or.inr ⟨x, hxB, mem_singleton_iff.mp hz ▸ hzy⟩)
    rcases hstab hne hyFc with ⟨h₁, h₂⟩
    exact ⟨fun hfx x' hx' hne' ↦ h₁ hfx x' (SetRel.image_subset_image_left hEB hx') hne',
      fun hfy x' hx' hne' ↦ h₂ hfy x' (SetRel.image_subset_image_left hEB hx') hne'⟩
  · have heq : ∀ x' ∈ E.image {x}, x' = x := by
      rintro x' ⟨_, hz, hzx'⟩; rw [mem_singleton_iff.mp hz] at hzx'
      exact (hEB hzx').elim (fun hid ↦ (SetRel.mem_id.mp hid).symm) fun ⟨hxB', _⟩ ↦ (hxB hxB').elim
    exact ⟨fun hfx x' hx' _ ↦ by obtain rfl := heq x' hx'; exact hfx,
      fun hfy x' hx' _ ↦ by obtain rfl := heq x' hx'; exact hfy⟩

/-- If a connected coarse space `X` admits a $2$-selector, then `@ofBornology X (toBornology X)`
admits a $2$-selector. -/
theorem AdmitsTwoSelector.ofBornology_toBornology (h : AdmitsTwoSelector X) :
    @AdmitsTwoSelector X (@ofBornology X (toBornology X)) :=
  let ⟨f, hf⟩ := h; ⟨f, IsSelector.ofBornology_toBornology hf⟩
end DiscreteTwoSelector

section CoarseInvariance
private def atMostTwoSubsets (Y : Type*) : Set (Hyperballean Y) :=
  {B : Hyperballean Y | (B : Set Y).encard ≤ 2}
private lemma subsingleton_of_mem_atMostTwo_of_not_pair {Z : Type*} {B : Hyperballean Z}
    (hB : B ∈ atMostTwoSubsets Z) (hnot : B ∉ pairFamily Z) : (B : Set Z).Subsingleton := by
  refine Set.encard_le_one_iff_subsingleton.mp ?_
  have hlt : (B : Set Z).encard < 2 := lt_of_le_of_ne hB hnot
  rcases h : (B : Set Z).encard with _ | n
  · rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  · rw [h] at hlt; exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp hlt))

section Pullback
variable {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]

private lemma exists_isSelector_of_isCoarseEmbedding {f : X → Y} (hf : IsCoarseEmbedding f)
    {ℱX : Set (Hyperballean X)} {ℱY : Set (Hyperballean Y)}
    (hmap : ∀ A ∈ ℱX, Hyperballean.map f A ∈ ℱY) {sY : ℱY → Y} (hsY : IsSelector ℱY sY) :
    ∃ sX : ℱX → X, IsSelector ℱX sX := by
  classical
  let imgF : ℱX → ℱY := fun A ↦ ⟨Hyperballean.map f A.1, hmap A.1 A.2⟩
  have himgF : IsBornologous imgF := fun R hR ↦ by
    rw [isControlled_subtype_iff] at hR ⊢
    have heq :
        Prod.map (Subtype.val : ℱY → Hyperballean Y) Subtype.val '' (Prod.map imgF imgF '' R) =
          Prod.map (Hyperballean.map f) (Hyperballean.map f) ''
            (Prod.map (Subtype.val : ℱX → Hyperballean X) Subtype.val '' R) := by
      rw [image_image, image_image]; rfl
    rw [heq]; exact hf.isBornologous.hyperballeanMap hR
  let sX : ℱX → X := fun A ↦ Classical.choose (hsY.mem (imgF A))
  have hsX_spec : ∀ A : ℱX, sX A ∈ (A.1 : Set X) ∧ f (sX A) = sY (imgF A) :=
    fun A ↦ Classical.choose_spec (hsY.mem (imgF A))
  have hsX_born : IsBornologous sX := fun R hR ↦ by
    rw [← hf.isControlled_image_iff, image_image]
    have hmap_eq : (fun p : ℱX × ℱX ↦ Prod.map f f (Prod.map sX sX p)) =
        Prod.map (sY ∘ imgF) (sY ∘ imgF) := by
      funext ⟨A, B⟩; exact Prod.ext (hsX_spec A).2 (hsX_spec B).2
    rw [hmap_eq]; exact (hsY.isBornologous.comp himgF) hR
  exact ⟨sX, hsX_born, fun A ↦ (hsX_spec A).1⟩

private lemma exists_isSelector_atMostTwoSubsets {s' : pairFamily Y → Y}
    (hs' : IsSelector (pairFamily Y) s') :
    ∃ sExt : atMostTwoSubsets Y → Y, IsSelector (atMostTwoSubsets Y) sExt := by
  classical
  let sExt : atMostTwoSubsets Y → Y := fun B ↦
    if hB : B.1 ∈ pairFamily Y then s' ⟨B.1, hB⟩ else Classical.choose B.1.nonempty
  have hmem : ∀ B : atMostTwoSubsets Y, sExt B ∈ (B.1 : Set Y) := fun B ↦ by
    dsimp only [sExt]; split_ifs with hB
    · exact hs'.mem ⟨B.1, hB⟩
    · exact Classical.choose_spec B.1.nonempty
  refine ⟨sExt, fun R hR ↦ ?_, hmem⟩
  rw [isControlled_subtype_iff] at hR
  rcases isControlled_hyperballean_iff_refl_symm.mp hR with ⟨E, hE, _, hEsymm, hRE⟩
  let R₂ : SetRel (pairFamily Y) (pairFamily Y) :=
    Prod.map Subtype.val Subtype.val ⁻¹' expRel E
  have hF₂ : IsControlled (Prod.map s' s' '' R₂) :=
    hs'.isBornologous (isControlled_comap_preimage (isControlled_expRel hE))
  refine (hE.union hF₂).mono ?_
  rintro _ ⟨⟨B₁, B₂⟩, hB₁₂, rfl⟩
  have hexp : (B₁.1, B₂.1) ∈ expRel E := hRE ⟨(B₁, B₂), hB₁₂, rfl⟩
  rcases mem_expRel_iff.mp hexp with ⟨h₁₂, h₂₁⟩
  by_cases h₁ : B₁.1 ∈ pairFamily Y
  · by_cases h₂ : B₂.1 ∈ pairFamily Y
    · refine Or.inr ⟨(⟨B₁.1, h₁⟩, ⟨B₂.1, h₂⟩), hexp, ?_⟩
      simp only [Prod.map_apply, sExt, h₁, h₂, ↓reduceDIte]
    · rcases h₁₂ (hmem B₁) with ⟨w, hwB₂, hw⟩
      rw [subsingleton_of_mem_atMostTwo_of_not_pair B₂.2 h₂ hwB₂ (hmem B₂)] at hw
      exact Or.inl (hEsymm.symm _ _ hw)
  · rcases h₂₁ (hmem B₂) with ⟨w, hwB₁, hw⟩
    rw [subsingleton_of_mem_atMostTwo_of_not_pair B₁.2 h₁ hwB₁ (hmem B₁)] at hw
    exact Or.inl hw

/-- Descent of global selectors along coarse embeddings: if `f : X → Y` is a coarse embedding and
`Y` admits a global selector, then `X` admits a global selector. -/
theorem IsCoarseEmbedding.admitsGlobalSelector {f : X → Y} (hf : IsCoarseEmbedding f)
    (hY : AdmitsGlobalSelector Y) : AdmitsGlobalSelector X := by
  rw [admitsGlobalSelector_iff_hasSelector_univ] at hY ⊢
  rcases hY with ⟨sY, hsY⟩
  exact exists_isSelector_of_isCoarseEmbedding hf (fun _ _ ↦ mem_univ _) hsY
/-- Descent of bornologous selectors along coarse embeddings: if `f : X → Y` is a coarse embedding
and `Y` admits a bornologous selector, then `X` admits a bornologous selector. -/
theorem IsCoarseEmbedding.admitsBornologousSelector {f : X → Y} (hf : IsCoarseEmbedding f)
    (hY : AdmitsBornologousSelector Y) : AdmitsBornologousSelector X :=
  let ⟨_, hsY⟩ := hY
  exists_isSelector_of_isCoarseEmbedding hf (fun _ hA ↦ hf.isBornologous.isBounded_image hA) hsY
/-- Descent of $2$-selectors along coarse embeddings: if `f : X → Y` is a coarse embedding and `Y`
admits a $2$-selector, then `X` admits a $2$-selector. -/
theorem IsCoarseEmbedding.admitsTwoSelector {f : X → Y} (hf : IsCoarseEmbedding f)
    (hY : AdmitsTwoSelector Y) : AdmitsTwoSelector X :=
  let ⟨_, hs'⟩ := hY
  let ⟨_, hsExt⟩ := exists_isSelector_atMostTwoSubsets hs'
  exists_isSelector_of_isCoarseEmbedding hf
    (fun A hA ↦ (Set.encard_image_le f (A : Set X)).trans_eq hA) hsExt
/-- Existence of a global selector is invariant under coarse equivalence. -/
theorem IsCoarselyEquivalent.admitsGlobalSelector_iff (h : IsCoarselyEquivalent X Y) :
    AdmitsGlobalSelector X ↔ AdmitsGlobalSelector Y :=
  ⟨fun hX ↦ let ⟨_, hg⟩ := h.symm; IsCoarseEmbedding.admitsGlobalSelector hg.isCoarseEmbedding hX,
    fun hY ↦ let ⟨_, hf⟩ := h; IsCoarseEmbedding.admitsGlobalSelector hf.isCoarseEmbedding hY⟩
/-- Existence of a bornologous selector is invariant under coarse equivalence. -/
theorem IsCoarselyEquivalent.admitsBornologousSelector_iff (h : IsCoarselyEquivalent X Y) :
    AdmitsBornologousSelector X ↔ AdmitsBornologousSelector Y :=
  ⟨fun hX ↦ let ⟨_, hg⟩ := h.symm
    IsCoarseEmbedding.admitsBornologousSelector hg.isCoarseEmbedding hX,
    fun hY ↦ let ⟨_, hf⟩ := h; IsCoarseEmbedding.admitsBornologousSelector hf.isCoarseEmbedding hY⟩
/-- Existence of a $2$-selector is invariant under coarse equivalence. -/
theorem IsCoarselyEquivalent.admitsTwoSelector_iff (h : IsCoarselyEquivalent X Y) :
    AdmitsTwoSelector X ↔ AdmitsTwoSelector Y :=
  ⟨fun hX ↦ let ⟨_, hg⟩ := h.symm; IsCoarseEmbedding.admitsTwoSelector hg.isCoarseEmbedding hX,
    fun hY ↦ let ⟨_, hf⟩ := h; IsCoarseEmbedding.admitsTwoSelector hf.isCoarseEmbedding hY⟩
end Pullback
end CoarseInvariance

section BornologyIntervalBase

/-- If the closed intervals `Set.Icc a b` (`a ≤ b`) of a linear order on `X` form a base for
`Bornology X`, then that linear order is compatible with `ofBornology X`. -/
theorem isCompatibleOrder_ofBornology_of_isBase_Icc {X : Type*} [Bornology X] [LinearOrder X]
    (hBase : Bornology.IsBase {s : Set X | ∃ a b : X, a ≤ b ∧ s = Set.Icc a b}) :
    @IsCompatibleOrder X (ofBornology X) _ := by
  refine @IsCompatibleOrder.mk X (ofBornology X) _ fun E hE ↦ ?_
  rcases (@isControlled_ofBornology_iff X _ E).mp hE with ⟨B, hB, hEB⟩
  rcases hBase.exists_subset hB with ⟨_, ⟨a, b, hab, rfl⟩, hBIcc⟩
  have hIcc_bdd : Bornology.IsBounded (Set.Icc a b) := hBase.isBounded ⟨a, b, hab, rfl⟩
  let F : SetRel X X := SetRel.id ∪ Set.Icc a b ×ˢ Set.Icc a b
  have hEF : E ⊆ F := hEB.trans (union_subset_union_right SetRel.id (prod_mono hBIcc hBIcc))
  refine ⟨F, (@isControlled_ofBornology_iff X _ F).mpr ⟨Set.Icc a b, hIcc_bdd, Subset.rfl⟩,
    hEF, fun x y hyF ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc a b
  · have hy : y ∉ Set.Icc a b := fun hyIcc ↦ hyF ⟨x, mem_singleton x, Or.inr ⟨hx, hyIcc⟩⟩
    have himg : ∀ x' ∈ E.image {x}, x' ∈ Set.Icc a b := by
      rintro x' ⟨_, hz, hzx'⟩; rw [mem_singleton_iff.mp hz] at hzx'
      exact (hEF hzx').elim (fun hid ↦ (SetRel.mem_id.mp hid) ▸ hx) fun ⟨_, hx'Icc⟩ ↦ hx'Icc
    exact ⟨fun hxy x' hx' ↦ (himg x' hx').2.trans_lt
        (lt_of_not_ge fun hyb ↦ hy ⟨hx.1.trans hxy.le, hyb⟩),
      fun hyx x' hx' ↦ (lt_of_not_ge fun hay ↦ hy ⟨hay, hyx.le.trans hx.2⟩).trans_le
        (himg x' hx').1⟩
  · have heq : ∀ x' ∈ E.image {x}, x' = x := by
      rintro x' ⟨_, hz, hzx'⟩; rw [mem_singleton_iff.mp hz] at hzx'
      exact (hEF hzx').elim (fun hid ↦ (SetRel.mem_id.mp hid).symm) fun ⟨hxI, _⟩ ↦ (hx hxI).elim
    exact ⟨fun hxy x' hx' ↦ (heq x' hx').symm ▸ hxy, fun hyx x' hx' ↦ (heq x' hx').symm ▸ hyx⟩

private def twoSelectorRel {X : Type*} (f : pairFamily X → X) (x y : X) : Prop :=
  ∃ hne : x ≠ y, f ⟨pairSet x y, pairSet_mem_pairFamily hne⟩ = x
private lemma twoSelectorRel_irrefl {X : Type*} (f : pairFamily X → X) (x : X) :
    ¬ twoSelectorRel f x x := fun ⟨hne, _⟩ ↦ hne rfl
private lemma twoSelectorRel_asymm {X : Type*} {f : pairFamily X → X} {x y : X}
    (hxy : twoSelectorRel f x y) : ¬ twoSelectorRel f y x := by
  rcases hxy with ⟨hne, hx⟩; rintro ⟨_, hy⟩
  rw [pair_subtype_comm hne] at hx; exact hne (hx.symm.trans hy)
private lemma twoSelectorRel_or_symm {X : Type*} {f : pairFamily X → X}
    (hfmem : ∀ A : pairFamily X, f A ∈ (A.1 : Set X)) {x y : X} (hne : x ≠ y) :
    twoSelectorRel f x y ∨ twoSelectorRel f y x := by
  rcases mem_insert_iff.mp (hfmem ⟨pairSet x y, pairSet_mem_pairFamily hne⟩) with hfx | hfy
  · exact Or.inl ⟨hne, hfx⟩
  · exact Or.inr ⟨hne.symm, by rw [pair_subtype_comm hne.symm]; exact mem_singleton_iff.mp hfy⟩

private lemma exists_isBounded_twoSelectorRel_stable {X : Type*} [Bornology X]
    {f : pairFamily X → X} (hf : @IsSelector X (ofBornology X) (pairFamily X) f)
    {B : Set X} (hB : Bornology.IsBounded B) :
    ∃ B' : Set X, Bornology.IsBounded B' ∧ B ⊆ B' ∧
      ∀ ⦃x x' : X⦄, x ∈ B → x' ∈ B → ∀ ⦃y : X⦄, y ∉ B' →
        (twoSelectorRel f x y → twoSelectorRel f x' y) ∧
        (twoSelectorRel f y x → twoSelectorRel f y x') := by
  let EB : SetRel X X := SetRel.id ∪ B ×ˢ B
  have hEB : @IsControlled X (ofBornology X) EB :=
    (@isControlled_ofBornology_iff X _ EB).mpr ⟨B, hB, Subset.rfl⟩
  rcases (@prop1_isSelector_pairFamily_iff X (ofBornology X) f hf.2).mp hf hEB with
    ⟨F, hF, _, hstab⟩
  rcases (@isControlled_ofBornology_iff X _ F).mp hF with ⟨B₁, hB₁, hFB₁⟩
  refine ⟨B ∪ B₁, hB.union hB₁, subset_union_left, fun x x' hxB hx'B y hyB' ↦ ?_⟩
  have hxy : x ≠ y := fun h ↦ hyB' (Or.inl (h ▸ hxB))
  have hx'y : x' ≠ y := fun h ↦ hyB' (Or.inl (h ▸ hx'B))
  have hyF : y ∉ F.image {x} := by
    rintro ⟨_, hz, hzy⟩; rw [mem_singleton_iff.mp hz] at hzy
    exact (hFB₁ hzy).elim (fun hid ↦ hxy (SetRel.mem_id.mp hid)) fun ⟨_, hyB₁⟩ ↦ hyB' (Or.inr hyB₁)
  have hx'EB : x' ∈ EB.image {x} := ⟨x, mem_singleton x, Or.inr ⟨hxB, hx'B⟩⟩
  rcases hstab hxy hyF with ⟨h₁, h₂⟩
  refine ⟨fun ⟨_, hfx⟩ ↦ ⟨hx'y, h₁ hfx x' hx'EB hx'y⟩, fun ⟨_, hfy⟩ ↦ ⟨hx'y.symm, ?_⟩⟩
  rw [pair_subtype_comm hx'y.symm]; rw [pair_subtype_comm hxy.symm] at hfy
  exact h₂ hfy x' hx'EB hx'y

private noncomputable def rayStep {Y : Type u} (r : Y → Y → Prop)
    (α : Ordinal.{u}) (prev : ∀ β < α, Set Y) : Set Y := by
  classical
  let U : Set Y := ⋃ β : {β : Ordinal.{u} // β < α}, prev β.1 β.2
  let H : Set Y := {y : Y | ¬ ∀ x ∈ U, r x y}
  exact if h : (U ∪ H)ᶜ.Nonempty then U ∪ H ∪ {Classical.choose h} else Set.univ
private noncomputable def raySeq {Y : Type u} (r : Y → Y → Prop) (α : Ordinal.{u}) : Set Y :=
  Ordinal.lt_wf.fix (rayStep r) α
private noncomputable def rayPref {Y : Type u} (r : Y → Y → Prop) (α : Ordinal.{u}) : Set Y :=
  ⋃ β : {β : Ordinal.{u} // β < α}, raySeq r β.1
private lemma raySeq_eq {Y : Type u} (r : Y → Y → Prop) (α : Ordinal.{u}) :
    raySeq r α = rayStep r α (fun β _ ↦ raySeq r β) :=
  WellFounded.fix_eq Ordinal.lt_wf (rayStep r) α
private lemma raySeq_of_nonempty {Y : Type u} {r : Y → Y → Prop} {α : Ordinal.{u}}
    (h : (rayPref r α ∪ {y : Y | ¬ ∀ x ∈ rayPref r α, r x y})ᶜ.Nonempty) :
    raySeq r α =
      rayPref r α ∪ {y : Y | ¬ ∀ x ∈ rayPref r α, r x y} ∪ {Classical.choose h} := by
  classical
  rw [raySeq_eq]
  change (if h' : (rayPref r α ∪ {y : Y | ¬ ∀ x ∈ rayPref r α, r x y})ᶜ.Nonempty then
    rayPref r α ∪ {y : Y | ¬ ∀ x ∈ rayPref r α, r x y} ∪ {Classical.choose h'}
    else Set.univ) = _
  simp only [h, ↓reduceDIte]
private lemma rayPref_subset_raySeq {Y : Type u} (r : Y → Y → Prop) (α : Ordinal.{u}) :
    rayPref r α ⊆ raySeq r α := by
  classical
  rw [raySeq_eq]; dsimp only [rayStep]; split_ifs
  · exact subset_union_left.trans subset_union_left
  · exact subset_univ _
private lemma raySeq_mono {Y : Type u} (r : Y → Y → Prop) {β α : Ordinal.{u}} (hβα : β ≤ α) :
    raySeq r β ⊆ raySeq r α := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact Subset.rfl
  · exact (subset_iUnion (fun ξ : {ξ : Ordinal.{u} // ξ < α} ↦ raySeq r ξ.1) ⟨β, hlt⟩).trans
      (rayPref_subset_raySeq r α)

private lemma raySeq_step_bdd {Y : Type u} [Bornology Y] {r : Y → Y → Prop}
    (hY_univ : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hP : ∀ u : Y, Bornology.IsBounded {x : Y | r x u})
    (hH : ∀ ⦃S : Set Y⦄, Bornology.IsBounded S →
      Bornology.IsBounded {y : Y | ¬ ∀ x ∈ S, r x y})
    (α : Ordinal.{u}) (hne_univ : rayPref r α ≠ Set.univ) :
    Bornology.IsBounded (rayPref r α) ∧
      ((rayPref r α ∪ {y : Y | ¬ ∀ x ∈ rayPref r α, r x y})ᶜ).Nonempty ∧
      Bornology.IsBounded (raySeq r α) := by
  let H : Set Y → Set Y := fun S ↦ {y : Y | ¬ ∀ x ∈ S, r x y}
  revert hne_univ
  refine WellFounded.induction Ordinal.lt_wf α (C := fun α ↦ rayPref r α ≠ Set.univ →
    Bornology.IsBounded (rayPref r α) ∧ ((rayPref r α ∪ H (rayPref r α))ᶜ).Nonempty ∧
      Bornology.IsBounded (raySeq r α)) fun α ih hne_univ ↦ ?_
  have hU_bdd : Bornology.IsBounded (rayPref r α) := by
    by_cases hsucc : ∃ ξ < α, α ≤ Order.succ ξ
    · rcases hsucc with ⟨ξ, hξα, hαsucc⟩
      have hξ_ne : rayPref r ξ ≠ Set.univ := fun hEq ↦
        hne_univ (univ_subset_iff.mp (hEq ▸ (rayPref_subset_raySeq r ξ).trans
          (subset_iUnion (fun β : {β : Ordinal.{u} // β < α} ↦ raySeq r β.1) ⟨ξ, hξα⟩)))
      exact (ih ξ hξα hξ_ne).2.2.subset
        (iUnion_subset fun β ↦ raySeq_mono r (Order.lt_succ_iff.mp (β.2.trans_le hαsucc)))
    · push Not at hsucc
      obtain ⟨y₀, hy₀⟩ := nonempty_compl.mpr hne_univ
      refine (hP y₀).subset fun x hx ↦ ?_
      rcases mem_iUnion.mp hx with ⟨⟨ξ, hξα⟩, hxξ⟩
      have hy₀_not_seq : y₀ ∉ raySeq r (Order.succ ξ) := fun hy ↦
        hy₀ (mem_iUnion.mpr ⟨⟨Order.succ ξ, hsucc ξ hξα⟩, hy⟩)
      have hξ1_ne : rayPref r (Order.succ ξ) ≠ Set.univ := fun heq ↦
        hy₀_not_seq (rayPref_subset_raySeq r (Order.succ ξ) (heq ▸ mem_univ y₀))
      have hne_ξ1 := (ih (Order.succ ξ) (hsucc ξ hξα) hξ1_ne).2.1
      have hy₀_not_H : y₀ ∉ H (rayPref r (Order.succ ξ)) := fun hmem ↦
        hy₀_not_seq (raySeq_of_nonempty hne_ξ1 ▸ Or.inl (Or.inr hmem))
      have hall : ∀ w ∈ rayPref r (Order.succ ξ), r w y₀ := by
        simpa only [H, Set.mem_ofPred_eq, not_not] using hy₀_not_H
      exact hall x (mem_iUnion.mpr ⟨⟨ξ, Order.lt_succ ξ⟩, hxξ⟩)
  have hUH_bdd : Bornology.IsBounded (rayPref r α ∪ H (rayPref r α)) := hU_bdd.union (hH hU_bdd)
  have hUH_ne : (rayPref r α ∪ H (rayPref r α))ᶜ.Nonempty :=
    nonempty_compl.mpr fun heq ↦ hY_univ (heq ▸ hUH_bdd)
  exact ⟨hU_bdd, hUH_ne, raySeq_of_nonempty hUH_ne ▸ hUH_bdd.union Bornology.isBounded_singleton⟩
private lemma exists_ray_embedding {Y : Type u} [Bornology Y] (r : Y → Y → Prop)
    (hasymm : ∀ ⦃x y : Y⦄, r x y → ¬ r y x)
    (hP : ∀ u : Y, Bornology.IsBounded {x : Y | r x u})
    (hH : ∀ ⦃S : Set Y⦄, Bornology.IsBounded S →
      Bornology.IsBounded {y : Y | ¬ ∀ x ∈ S, r x y}) :
    ∃ ρ : Y → Ordinal.{u} ×ₗ Cardinal.{u}, Function.Injective ρ ∧
      (∀ b : Y, Bornology.IsBounded {y : Y | ρ y ≤ ρ b}) ∧
      (∀ ⦃S : Set Y⦄, Bornology.IsBounded S → Nonempty Y → ∃ b : Y, ∀ s ∈ S, ρ s ≤ ρ b) := by
  classical
  by_cases hY_univ : Bornology.IsBounded (Set.univ : Set Y)
  · by_cases hneY : Nonempty Y
    · let topY : Y := Classical.choice hneY
      let ρ : Y → Ordinal.{u} ×ₗ Cardinal.{u} := fun y ↦
        toLex (if y = topY then 1 else 0, embeddingToCardinal y)
      refine ⟨ρ, fun x y h ↦ embeddingToCardinal.injective (Prod.ext_iff.mp (ofLex_inj.mp h)).2,
        fun _ ↦ hY_univ.subset (subset_univ _), fun _ _ _ ↦ ⟨topY, fun s _ ↦ ?_⟩⟩
      by_cases hs : s = topY
      · rw [hs]
      · exact (show ρ s < ρ topY from
          Prod.Lex.left _ _ (by simp only [hs, ↓reduceIte]; exact zero_lt_one)).le
    · exact ⟨fun y ↦ (hneY ⟨y⟩).elim, fun y ↦ (hneY ⟨y⟩).elim,
        fun b ↦ (hneY ⟨b⟩).elim, fun _ _ h ↦ (hneY h).elim⟩
  · let H : Set Y → Set Y := fun S ↦ {y : Y | ¬ ∀ x ∈ S, r x y}
    have hex_univ : ({α : Ordinal.{u} | rayPref r α = Set.univ}).Nonempty := by
      by_contra hall
      have hne_all : ∀ α : Ordinal.{u}, rayPref r α ≠ Set.univ := fun α heq ↦ hall ⟨α, heq⟩
      let z : Ordinal.{u} → Y := fun α ↦
        Classical.choose (raySeq_step_bdd hY_univ hP hH α (hne_all α)).2.1
      have hz_mem : ∀ α : Ordinal.{u}, z α ∈ raySeq r α ∧ z α ∉ rayPref r α := fun α ↦ by
        have hne := (raySeq_step_bdd hY_univ hP hH α (hne_all α)).2.1
        exact ⟨raySeq_of_nonempty hne ▸ Or.inr (mem_singleton (z α)),
          fun hU ↦ Classical.choose_spec hne (Or.inl hU)⟩
      refine not_injective_of_ordinal z fun α β hαβ ↦ ?_
      rcases lt_trichotomy α β with hlt | heq | hgt
      · exact ((hz_mem β).2 (hαβ ▸ mem_iUnion.mpr ⟨⟨α, hlt⟩, (hz_mem α).1⟩)).elim
      · exact heq
      · exact ((hz_mem α).2 (hαβ.symm ▸ mem_iUnion.mpr ⟨⟨β, hgt⟩, (hz_mem β).1⟩)).elim
    let γ : Ordinal.{u} := sInf {α : Ordinal.{u} | rayPref r α = Set.univ}
    have hγ_mem : rayPref r γ = Set.univ := Set.mem_ofPred_eq.mp (csInf_mem hex_univ)
    have hlt_γ_ne : ∀ α < γ, rayPref r α ≠ Set.univ :=
      fun α hα heq ↦ hα.not_ge (csInf_le' (s := {α : Ordinal.{u} | rayPref r α = Set.univ}) heq)
    have hsucc_lt_γ : ∀ α < γ, Order.succ α < γ := fun α hα ↦
      lt_of_le_of_ne (Order.succ_le_of_lt hα) fun heq ↦
        hY_univ ((raySeq_step_bdd hY_univ hP hH α (hlt_γ_ne α hα)).2.2.subset <| by
          rw [← hγ_mem, ← heq]
          exact iUnion_subset fun β ↦ raySeq_mono r (Order.lt_succ_iff.mp β.2))
    let rank : Y → Ordinal.{u} := fun y ↦ sInf {α : Ordinal.{u} | y ∈ raySeq r α}
    have hrank_spec : ∀ y : Y, y ∈ raySeq r (rank y) ∧ rank y < γ := fun y ↦ by
      rcases mem_iUnion.mp (hγ_mem ▸ mem_univ y) with ⟨⟨β, hβ⟩, hyβ⟩
      exact ⟨Set.mem_ofPred_eq.mp (csInf_mem (s := {α : Ordinal.{u} | y ∈ raySeq r α}) ⟨β, hyβ⟩),
        (csInf_le' (s := {α : Ordinal.{u} | y ∈ raySeq r α}) hyβ).trans_lt hβ⟩
    let ρ : Y → Ordinal.{u} ×ₗ Cardinal.{u} := fun y ↦ toLex (rank y, embeddingToCardinal y)
    have hρ_inj : Function.Injective ρ := fun x y h ↦
      embeddingToCardinal.injective (Prod.ext_iff.mp (ofLex_inj.mp h)).2
    have hrank_le : ∀ {x y : Y}, ρ x ≤ ρ y → rank x ≤ rank y := fun {x y} hle ↦ by
      by_contra! hgt; exact not_lt_of_ge hle (show ρ y < ρ x from Prod.Lex.left _ _ hgt)
    refine ⟨ρ, hρ_inj, fun b ↦ (raySeq_step_bdd hY_univ hP hH (rank b)
      (hlt_γ_ne (rank b) (hrank_spec b).2)).2.2.subset
        (fun y hy ↦ raySeq_mono r (hrank_le hy) (hrank_spec y).1), fun S hS _ ↦ ?_⟩
    obtain ⟨w, hw⟩ : (H S)ᶜ.Nonempty := nonempty_compl.mpr fun heq ↦ hY_univ (heq ▸ hH hS)
    have hwS : ∀ s ∈ S, r s w := by
      simpa only [H, mem_compl_iff, Set.mem_ofPred_eq, not_not] using hw
    let β : Ordinal.{u} := rank w
    have hβ1γ : Order.succ β < γ := hsucc_lt_γ β (hrank_spec w).2
    have hne_β2 := (raySeq_step_bdd hY_univ hP hH (Order.succ (Order.succ β))
      (hlt_γ_ne (Order.succ (Order.succ β)) (hsucc_lt_γ (Order.succ β) hβ1γ))).2.1
    let b : Y := Classical.choose hne_β2
    have hb_in : b ∈ raySeq r (Order.succ (Order.succ β)) :=
      raySeq_of_nonempty hne_β2 ▸ Or.inr (mem_singleton b)
    have hrank_b : Order.succ (Order.succ β) ≤ rank b := by
      refine le_csInf (s := {α : Ordinal.{u} | b ∈ raySeq r α})
        ⟨Order.succ (Order.succ β), hb_in⟩ fun ξ hξ ↦ ?_
      by_contra! hlt
      exact Classical.choose_spec hne_β2 (Or.inl (mem_iUnion.mpr ⟨⟨ξ, hlt⟩, hξ⟩))
    refine ⟨b, fun s hs ↦ ?_⟩
    have hs_in : s ∈ raySeq r (Order.succ β) := by
      by_contra hs_not
      have hne_β1 := (raySeq_step_bdd hY_univ hP hH (Order.succ β)
        (hlt_γ_ne (Order.succ β) hβ1γ)).2.1
      have hs_not_H : s ∉ H (rayPref r (Order.succ β)) := fun hmem ↦
        hs_not (raySeq_of_nonempty hne_β1 ▸ Or.inl (Or.inr hmem))
      have hall : ∀ u ∈ rayPref r (Order.succ β), r u s := by
        simpa only [H, Set.mem_ofPred_eq, not_not] using hs_not_H
      exact hasymm (hwS s hs) (hall w (mem_iUnion.mpr ⟨⟨β, Order.lt_succ β⟩, (hrank_spec w).1⟩))
    exact (show ρ s < ρ b from Prod.Lex.left _ _
      (((csInf_le' (s := {α : Ordinal.{u} | s ∈ raySeq r α}) hs_in).trans_lt
        (Order.lt_succ (Order.succ β))).trans_le hrank_b)).le
private lemma exists_ray_embedding_of_stable {X : Type u} [Bornology X] (x₀ : X)
    (g : X → X → Prop) (hasymm : ∀ ⦃x y : X⦄, g x y → ¬ g y x)
    (hstab : ∀ ⦃B : Set X⦄, Bornology.IsBounded B →
      ∃ B' : Set X, Bornology.IsBounded B' ∧ ∀ ⦃x x' : X⦄, x ∈ B → x' ∈ B →
        ∀ ⦃y : X⦄, y ∉ B' → g x y → g x' y) :
    ∃ ρ : {x : X | g x₀ x} → Ordinal.{u} ×ₗ Cardinal.{u}, Function.Injective ρ ∧
      (∀ b : {x : X | g x₀ x}, Bornology.IsBounded {y : {x : X | g x₀ x} | ρ y ≤ ρ b}) ∧
      (∀ ⦃S : Set {x : X | g x₀ x}⦄, Bornology.IsBounded S → Nonempty {x : X | g x₀ x} →
        ∃ b : {x : X | g x₀ x}, ∀ s ∈ S, ρ s ≤ ρ b) := by
  let Y := {x : X | g x₀ x}
  let r : Y → Y → Prop := fun x y ↦ g x.1 y.1
  have hr_P : ∀ u : Y, Bornology.IsBounded {x : Y | r x u} := fun u ↦ by
    rcases hstab ((Bornology.isBounded_singleton (x := u.1)).insert x₀) with ⟨B', hB', hst⟩
    refine Bornology.isBounded_induced.mpr (hB'.subset ?_)
    rintro _ ⟨x, hx, rfl⟩; by_contra hxB'
    exact hasymm hx (hst (mem_insert x₀ {u.1}) (mem_insert_of_mem x₀ (mem_singleton u.1)) hxB' x.2)
  have hr_H : ∀ ⦃S : Set Y⦄, Bornology.IsBounded S →
      Bornology.IsBounded {y : Y | ¬ ∀ x ∈ S, r x y} := fun S hS ↦ by
    rcases hstab ((Bornology.isBounded_induced.mp hS).insert x₀) with ⟨B', hB', hst⟩
    refine Bornology.isBounded_induced.mpr (hB'.subset ?_)
    rintro _ ⟨y, hy, rfl⟩; by_contra hyB'
    exact hy fun x hxS ↦ hst (mem_insert x₀ _) (mem_insert_of_mem x₀ ⟨x, hxS, rfl⟩) hyB' y.2
  exact exists_ray_embedding r (fun _ _ h ↦ hasymm h) hr_P hr_H

/-- A nonempty discrete coarse space `ofBornology X` admits a $2$-selector if and only if `X`
carries a linear order whose closed intervals `Set.Icc a b` (`a ≤ b`) form a bornology base. -/
theorem admitsTwoSelector_ofBornology_iff_exists_interval_isBase (X : Type u) [Bornology X]
    [Nonempty X] :
    @AdmitsTwoSelector X (ofBornology X) ↔
      ∃ (_ : LinearOrder X), Bornology.IsBase {s : Set X | ∃ a b : X, a ≤ b ∧ s = Set.Icc a b} := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨lo, hBase⟩ ↦
    @IsCompatibleOrder.admitsTwoSelector X (ofBornology X) lo
      (@isCompatibleOrder_ofBornology_of_isBase_Icc X _ lo hBase)⟩
  let x₀ : X := Classical.arbitrary X
  let L : Set X := {x : X | twoSelectorRel f x x₀}
  let R : Set X := {x : X | twoSelectorRel f x₀ x}
  have hdisj : Disjoint L R := Set.disjoint_left.mpr fun _ hxL hxR ↦ twoSelectorRel_asymm hxL hxR
  have htri : ∀ x : X, x ∈ L ∨ x = x₀ ∨ x ∈ R := fun x ↦
    if hx : x = x₀ then Or.inr (Or.inl hx) else (twoSelectorRel_or_symm hf.2 hx).imp id Or.inr
  rcases exists_ray_embedding_of_stable x₀ (twoSelectorRel f) (fun _ _ ↦ twoSelectorRel_asymm)
    (fun B hB ↦ let ⟨B', hB', _, hst⟩ := exists_isBounded_twoSelectorRel_stable hf hB
      ⟨B', hB', fun _ _ hx hx' _ hy ↦ (hst hx hx' hy).1⟩) with ⟨ρR, hρR_inj, hρR_Iic, hρR_ub⟩
  rcases exists_ray_embedding_of_stable x₀ (fun x y ↦ twoSelectorRel f y x)
    (fun _ _ ↦ twoSelectorRel_asymm)
    (fun B hB ↦ let ⟨B', hB', _, hst⟩ := exists_isBounded_twoSelectorRel_stable hf hB
      ⟨B', hB', fun _ _ hx hx' _ hy ↦ (hst hx hx' hy).2⟩) with ⟨ρL, hρL_inj, hρL_Iic, hρL_ub⟩
  let W := Ordinal.{u} ×ₗ Cardinal.{u}
  let Φ : X → Wᵒᵈ ⊕ₗ PUnit.{1} ⊕ₗ W := fun x ↦
    if hxL : x ∈ L then Sum.inlₗ (OrderDual.toDual (ρL ⟨x, hxL⟩))
    else if hxR : x ∈ R then Sum.inrₗ (Sum.inrₗ (ρR ⟨x, hxR⟩))
    else Sum.inrₗ (Sum.inlₗ PUnit.unit)
  have hΦ_x₀ : Φ x₀ = Sum.inrₗ (Sum.inlₗ PUnit.unit) := by
    have hx₀L : x₀ ∉ L := twoSelectorRel_irrefl f x₀
    have hx₀R : x₀ ∉ R := twoSelectorRel_irrefl f x₀
    simp only [Φ, hx₀L, hx₀R, ↓reduceDIte]
  have hΦ_L : ∀ (x) (hx : x ∈ L), Φ x = Sum.inlₗ (OrderDual.toDual (ρL ⟨x, hx⟩)) :=
    fun x hx ↦ by simp only [Φ, hx, ↓reduceDIte]
  have hΦ_R : ∀ (x) (hx : x ∈ R), Φ x = Sum.inrₗ (Sum.inrₗ (ρR ⟨x, hx⟩)) :=
    fun x hx ↦ by simp only [Φ, Set.disjoint_right.mp hdisj hx, hx, ↓reduceDIte]
  have hL_lt : ∀ x ∈ L, Φ x < Φ x₀ := fun x hx ↦
    by rw [hΦ_L x hx, hΦ_x₀]; exact Sum.Lex.inl_lt_inr _ _
  have hR_gt : ∀ x ∈ R, Φ x₀ < Φ x := fun x hx ↦
    by rw [hΦ_x₀, hΦ_R x hx, Sum.Lex.inr_lt_inr_iff]; exact Sum.Lex.inl_lt_inr _ _
  have hnotL_ge : ∀ {x : X}, x ∉ L → Φ x₀ ≤ Φ x := fun {x} hx ↦
    ((htri x).resolve_left hx).elim (fun h ↦ h ▸ le_rfl) fun hxR ↦ (hR_gt x hxR).le
  have hnotR_le : ∀ {x : X}, x ∉ R → Φ x ≤ Φ x₀ := fun {x} hx ↦
    (htri x).elim (fun hxL ↦ (hL_lt x hxL).le) fun h ↦ (h.resolve_right hx) ▸ le_rfl
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
    rcases htri x with hxL | rfl | hxR <;> rcases htri y with hyL | rfl | hyR
    · rw [hΦ_L x hxL, hΦ_L y hyL] at hxy
      exact congrArg Subtype.val
        (hρL_inj (OrderDual.toDual.injective <| Sum.inl.inj <| ofLex_inj.mp hxy))
    · exact ((hL_lt x hxL).ne hxy).elim
    · exact (((hL_lt x hxL).trans (hR_gt y hyR)).ne hxy).elim
    · exact ((hL_lt y hyL).ne hxy.symm).elim
    · rfl
    · exact ((hR_gt y hyR).ne hxy).elim
    · exact (((hL_lt y hyL).trans (hR_gt x hxR)).ne hxy.symm).elim
    · exact ((hR_gt x hxR).ne hxy.symm).elim
    · rw [hΦ_R x hxR, hΦ_R y hyR] at hxy
      exact congrArg Subtype.val
        (hρR_inj (Sum.inr.inj <| ofLex_inj.mp <| Sum.inr.inj <| ofLex_inj.mp hxy))
  let loX : LinearOrder X := LinearOrder.lift' Φ hΦ_inj
  refine ⟨loX, ?_, fun S hS ↦ ?_⟩
  · rintro _ ⟨a, b, _, rfl⟩
    have hL_part : Bornology.IsBounded {z : X | Φ a ≤ Φ z ∧ z ∈ L} := by
      by_cases haL : a ∈ L
      · refine (Bornology.isBounded_induced.mp (hρL_Iic ⟨a, haL⟩)).subset fun z ⟨haz, hzL⟩ ↦
          ⟨⟨z, hzL⟩, ?_, rfl⟩
        rwa [hΦ_L a haL, hΦ_L z hzL, Sum.Lex.inl_le_inl_iff, OrderDual.toDual_le_toDual] at haz
      · exact Bornology.isBounded_empty.subset fun z ⟨haz, hzL⟩ ↦
          ((hL_lt z hzL).not_ge ((hnotL_ge haL).trans haz)).elim
    have hR_part : Bornology.IsBounded {z : X | Φ z ≤ Φ b ∧ z ∈ R} := by
      by_cases hbR : b ∈ R
      · refine (Bornology.isBounded_induced.mp (hρR_Iic ⟨b, hbR⟩)).subset fun z ⟨hzb, hzR⟩ ↦
          ⟨⟨z, hzR⟩, ?_, rfl⟩
        rwa [hΦ_R z hzR, hΦ_R b hbR, Sum.Lex.inr_le_inr_iff, Sum.Lex.inr_le_inr_iff] at hzb
      · exact Bornology.isBounded_empty.subset fun z ⟨hzb, hzR⟩ ↦
          ((hR_gt z hzR).not_ge (hzb.trans (hnotR_le hbR))).elim
    refine ((hL_part.union (Bornology.isBounded_singleton (x := x₀))).union hR_part).subset ?_
    rintro z ⟨haz, hzb⟩
    exact (htri z).elim (fun hzL ↦ Or.inl (Or.inl ⟨haz, hzL⟩))
      (·.elim (fun hz0 ↦ Or.inl (Or.inr (mem_singleton_iff.mpr hz0))) fun hzR ↦ Or.inr ⟨hzb, hzR⟩)
  · have hSL : Bornology.IsBounded ((Subtype.val : L → X) ⁻¹' S) :=
      Bornology.isBounded_induced.mpr (hS.subset (image_preimage_subset Subtype.val S))
    have hSR : Bornology.IsBounded ((Subtype.val : R → X) ⁻¹' S) :=
      Bornology.isBounded_induced.mpr (hS.subset (image_preimage_subset Subtype.val S))
    have ha_ex : ∃ a : X, Φ a ≤ Φ x₀ ∧ ∀ z ∈ S, Φ a ≤ Φ z := by
      by_cases hneL : Nonempty L
      · rcases hρL_ub hSL hneL with ⟨aL, haL⟩
        refine ⟨aL.1, (hL_lt aL.1 aL.2).le, fun z hzS ↦ ?_⟩
        by_cases hzL : z ∈ L
        · rw [hΦ_L aL.1 aL.2, hΦ_L z hzL, Sum.Lex.inl_le_inl_iff, OrderDual.toDual_le_toDual]
          exact haL ⟨z, hzL⟩ hzS
        · exact (hL_lt aL.1 aL.2).le.trans (hnotL_ge hzL)
      · exact ⟨x₀, le_rfl, fun z _ ↦ hnotL_ge fun hzL ↦ hneL ⟨⟨z, hzL⟩⟩⟩
    have hb_ex : ∃ b : X, Φ x₀ ≤ Φ b ∧ ∀ z ∈ S, Φ z ≤ Φ b := by
      by_cases hneR : Nonempty R
      · rcases hρR_ub hSR hneR with ⟨bR, hbR⟩
        refine ⟨bR.1, (hR_gt bR.1 bR.2).le, fun z hzS ↦ ?_⟩
        by_cases hzR : z ∈ R
        · rw [hΦ_R z hzR, hΦ_R bR.1 bR.2, Sum.Lex.inr_le_inr_iff, Sum.Lex.inr_le_inr_iff]
          exact hbR ⟨z, hzR⟩ hzS
        · exact (hnotR_le hzR).trans (hR_gt bR.1 bR.2).le
      · exact ⟨x₀, le_rfl, fun z _ ↦ hnotR_le fun hzR ↦ hneR ⟨⟨z, hzR⟩⟩⟩
    rcases ha_ex with ⟨a, hax₀, haS⟩; rcases hb_ex with ⟨b, hx₀b, hbS⟩
    exact ⟨@Set.Icc X loX.toPreorder a b, ⟨a, b, hax₀.trans hx₀b, rfl⟩,
      fun z hzS ↦ ⟨haS z hzS, hbS z hzS⟩⟩
end BornologyIntervalBase

section Witnesses
private lemma isCoarseEmbedding_of_dist_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hdist : ∀ a b : X, dist (f a) (f b) = dist a b) :
    @IsCoarseEmbedding X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f := by
  refine ⟨fun E hE ↦ ?_, fun F hF ↦ ?_⟩
  · rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hR⟩
    refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, ?_⟩
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩; dsimp only [Prod.map_apply]; rw [hdist]; exact hR (a, b) hab
  · rcases isControlled_ofPseudoMetricSpace_iff.mp hF with ⟨R, hR₀, hR⟩
    refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun ⟨a, b⟩ hab ↦ ?_⟩
    rw [← hdist]; exact hR (f a, f b) hab

/-- The standard linear order on `ℝ` is compatible with the metric coarse structure
`ofPseudoMetricSpace ℝ`. -/
theorem isCompatibleOrder_ofPseudoMetricSpace_real :
    @IsCompatibleOrder ℝ (ofPseudoMetricSpace ℝ) _ := by
  refine @IsCompatibleOrder.mk ℝ (ofPseudoMetricSpace ℝ) _ fun E hE ↦ ?_
  rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hER⟩
  let F : SetRel ℝ ℝ := {p : ℝ × ℝ | dist p.1 p.2 ≤ R}
  refine ⟨F, isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hp ↦ hp⟩,
    fun p hp ↦ hER p hp, fun x y hyF ↦ ?_⟩
  have hgtR : R < dist x y := lt_of_not_ge fun hle ↦ hyF ⟨x, mem_singleton x, hle⟩
  refine ⟨fun hxy x' ⟨_, hz, hzx'⟩ ↦ ?_, fun hyx x' ⟨_, hz, hzx'⟩ ↦ ?_⟩
  · rw [mem_singleton_iff.mp hz] at hzx'
    have hxx' : |x - x'| ≤ R := by simpa only [Real.dist_eq] using hER (x, x') hzx'
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxy)] at hgtR
    linarith [(abs_sub_comm x x' ▸ le_abs_self (x' - x)).trans hxx']
  · rw [mem_singleton_iff.mp hz] at hzx'
    have hxx' : |x - x'| ≤ R := by simpa only [Real.dist_eq] using hER (x, x') hzx'
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyx)] at hgtR
    linarith [(le_abs_self (x - x')).trans hxx']
/-- `(ℝ, ofPseudoMetricSpace ℝ)` admits a $2$-selector. -/
theorem admitsTwoSelector_ofPseudoMetricSpace_real :
    @AdmitsTwoSelector ℝ (ofPseudoMetricSpace ℝ) :=
  @IsCompatibleOrder.admitsTwoSelector ℝ (ofPseudoMetricSpace ℝ) _
    isCompatibleOrder_ofPseudoMetricSpace_real
/-- The standard linear order on `ℤ` is compatible with the metric coarse structure
`ofPseudoMetricSpace ℤ`. -/
theorem isCompatibleOrder_ofPseudoMetricSpace_int :
    @IsCompatibleOrder ℤ (ofPseudoMetricSpace ℤ) _ :=
  @IsCoarseEmbedding.isCompatibleOrder ℤ ℝ (ofPseudoMetricSpace ℤ) _ (ofPseudoMetricSpace ℝ) _
    isCompatibleOrder_ofPseudoMetricSpace_real Int.cast
    (isCoarseEmbedding_of_dist_eq Int.dist_cast_real) Int.cast_strictMono
/-- `(ℤ, ofPseudoMetricSpace ℤ)` admits a $2$-selector. -/
theorem admitsTwoSelector_ofPseudoMetricSpace_int :
    @AdmitsTwoSelector ℤ (ofPseudoMetricSpace ℤ) :=
  @IsCompatibleOrder.admitsTwoSelector ℤ (ofPseudoMetricSpace ℤ) _
    isCompatibleOrder_ofPseudoMetricSpace_int
/-- The standard well-order on `ℕ` is compatible with the metric coarse structure
`ofPseudoMetricSpace ℕ`. -/
theorem isCompatibleOrder_ofPseudoMetricSpace_nat :
    @IsCompatibleOrder ℕ (ofPseudoMetricSpace ℕ) _ :=
  @IsCoarseEmbedding.isCompatibleOrder ℕ ℝ (ofPseudoMetricSpace ℕ) _ (ofPseudoMetricSpace ℝ) _
    isCompatibleOrder_ofPseudoMetricSpace_real Nat.cast
    (isCoarseEmbedding_of_dist_eq Nat.dist_cast_real) (fun _ _ h ↦ Nat.cast_lt.mpr h)
/-- `(ℕ, ofPseudoMetricSpace ℕ)` admits a global selector. -/
theorem admitsGlobalSelector_ofPseudoMetricSpace_nat :
    @AdmitsGlobalSelector ℕ (ofPseudoMetricSpace ℕ) :=
  @IsCompatibleOrder.admitsGlobalSelector ℕ (ofPseudoMetricSpace ℕ) _ _
    isCompatibleOrder_ofPseudoMetricSpace_nat
/-- Negative witness: there exists a linear order on `ℕ` (placing `0` above all positive natural
numbers) that is not compatible with `ofPseudoMetricSpace ℕ`. -/
theorem exists_not_isCompatibleOrder_ofPseudoMetricSpace_nat :
    ∃ lo : LinearOrder ℕ, ¬ @IsCompatibleOrder ℕ (ofPseudoMetricSpace ℕ) lo := by
  let ψ : ℕ → Bool ×ₗ ℕ := fun n ↦ toLex (decide (n = 0), n)
  let lo : LinearOrder ℕ := LinearOrder.lift' ψ fun a b h ↦ (Prod.ext_iff.mp (ofLex_inj.mp h)).2
  refine ⟨lo, fun hcomp ↦ ?_⟩
  have hbdd := @IsCompatibleOrder.isBounded_Icc ℕ (ofPseudoMetricSpace ℕ) lo hcomp
    (isConnected_ofPseudoMetricSpace ℕ) 1 0
  have huniv : @Set.Icc ℕ lo.toPreorder 1 0 = Set.univ := eq_univ_of_forall fun n ↦ by
    change ψ 1 ≤ ψ n ∧ ψ n ≤ ψ 0
    rcases n with _ | _ | k
    · exact ⟨(show ψ 1 < ψ 0 from Prod.Lex.left _ _ Bool.false_lt_true).le, le_rfl⟩
    · exact ⟨le_rfl, (show ψ 1 < ψ 0 from Prod.Lex.left _ _ Bool.false_lt_true).le⟩
    · exact ⟨(show ψ 1 < ψ (k + 2) from Prod.Lex.right _ (Nat.succ_lt_succ (Nat.succ_pos k))).le,
        (show ψ (k + 2) < ψ 0 from Prod.Lex.left _ _ Bool.false_lt_true).le⟩
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℕ)).mp
    (isBounded_ofPseudoMetricSpace_iff.mp (huniv ▸ hbdd)) with ⟨r, hr⟩
  obtain ⟨m, hm⟩ := exists_nat_gt r
  have hm_le : dist m (0 : ℕ) ≤ r := Metric.mem_closedBall.mp (hr (mem_univ m))
  rw [Nat.dist_eq, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg m)] at hm_le
  exact hm.not_ge hm_le
/-- Positive witness for Theorem 1: the closed intervals `Set.Icc a b` (`a ≤ b`) form a base for
the discrete bornology `⊥` on `ℕ`. -/
theorem isBase_Icc_bot_nat :
    @Bornology.IsBase ℕ ⊥ {s : Set ℕ | ∃ a b : ℕ, a ≤ b ∧ s = Set.Icc a b} := by
  refine ⟨?_, fun S hS ↦ ?_⟩
  · rintro _ ⟨a, b, _, rfl⟩
    exact (@Bornology.isBounded_bot_iff ℕ (Set.Icc a b)).mpr (Set.finite_Icc a b)
  · have hSfin : S.Finite := (@Bornology.isBounded_bot_iff ℕ S).mp hS
    by_cases hne : S.Nonempty
    · refine ⟨Set.Icc 0 (hSfin.toFinset.max' (hSfin.toFinset_nonempty.mpr hne)),
        ⟨0, _, Nat.zero_le _, rfl⟩, fun x hx ↦
        ⟨Nat.zero_le x, Finset.le_max' _ x (hSfin.mem_toFinset.mpr hx)⟩⟩
    · exact ⟨Set.Icc 0 0, ⟨0, 0, le_rfl, rfl⟩, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
/-- Positive witness for Theorem 1: `(ℕ, @ofBornology ℕ ⊥)` admits a $2$-selector via its
interval bornology base. -/
theorem admitsTwoSelector_ofBornology_bot_nat_via_thm1 :
    @AdmitsTwoSelector ℕ (@ofBornology ℕ ⊥) :=
  (@admitsTwoSelector_ofBornology_iff_exists_interval_isBase ℕ ⊥ inferInstance).mpr
    ⟨inferInstance, isBase_Icc_bot_nat⟩
/-- Positive witness for Proposition 4: the discrete bornological coarse space
`@ofBornology ℝ (@toBornology ℝ (ofPseudoMetricSpace ℝ))` admits a $2$-selector. -/
theorem admitsTwoSelector_ofBornology_toBornology_real :
    @AdmitsTwoSelector ℝ (@ofBornology ℝ (@toBornology ℝ (ofPseudoMetricSpace ℝ))) :=
  @AdmitsTwoSelector.ofBornology_toBornology ℝ (ofPseudoMetricSpace ℝ)
    (isConnected_ofPseudoMetricSpace ℝ) admitsTwoSelector_ofPseudoMetricSpace_real
/-- Positive witness for Proposition 5: `(ℤ, ofPseudoMetricSpace ℤ)` admits a $2$-selector if
and only if `(ℝ, ofPseudoMetricSpace ℝ)` admits a $2$-selector. -/
theorem admitsTwoSelector_int_iff_real :
    @AdmitsTwoSelector ℤ (ofPseudoMetricSpace ℤ) ↔ @AdmitsTwoSelector ℝ (ofPseudoMetricSpace ℝ) :=
  @IsCoarselyEquivalent.admitsTwoSelector_iff ℤ ℝ (ofPseudoMetricSpace ℤ)
    (ofPseudoMetricSpace ℝ) CoarseSpace.isCoarselyEquivalent_int_real
end Witnesses
end Papers.arxiv_2102_02053
