module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Bordg, Lawrence Paulson, Wenda Li,
   "Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent Types",
   arXiv:2104.09366, https://arxiv.org/abs/2104.09366, DOI:
   https://doi.org/10.1080/10586458.2022.2062073. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Limits
public import Papers.arxiv_2104_09366.MathlibSpecBridge
public import Papers.arxiv_2104_09366.Scheme

/-!
# Canonical Mathlib `Scheme`, Affine-Scheme, and Non-Affine Scheme Bridges

This module connects Mathlib's `AlgebraicGeometry.Scheme` and `AlgebraicGeometry.IsAffine` to
the explicit-carrier `IsAffineSchemeIn` and `IsSchemeIn` predicates from Anthony Bordg, Lawrence
Paulson, and Wenda Li (`arXiv:2104.09366v3`), and proves that the countable disjoint union
`∐_{n : ℕ} Spec ℤ` satisfies `IsSchemeIn` while failing `IsAffineSchemeIn`.

## Main declarations

- `mathlibScheme_isSchemeIn`: every Mathlib `X : AlgebraicGeometry.Scheme.{u}` satisfies
  `IsSchemeIn` on `(Set.univ : Set X.toTopCat)` over
  `(Set.univ : Set (MathlibSheafSection X.sheaf))`.
- `mathlibAffineScheme_isAffineSchemeIn`: every nonempty affine Mathlib scheme satisfies
  `IsAffineSchemeIn` over `(Set.univ : Set (MathlibSheafSection X.sheaf))`.
- `compactSpace_of_mathlibScheme_isAffineSchemeIn`: converse quasi-compactness obstruction.
- `nonAffineScheme_countableSpecInt_isSchemeIn_and_not_isAffineSchemeIn`: countable disjoint
  union `∐_{n : ℕ} Spec ℤ` satisfying `IsSchemeIn` and `¬ IsAffineSchemeIn ... univ` for every
  ambient ring-carrier set `univ`.

## Source correspondence

- Complements Section 3 (*Schemes*) of `arXiv:2104.09366v3`
  (`article.tex`, `\label{sec:schemes}`, lines 1193–1261).
-/

public section

namespace Papers.arxiv_2104_09366

universe u w

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

/-- Every Mathlib `X : AlgebraicGeometry.Scheme.{u}` satisfies `IsSchemeIn` on
`(Set.univ : Set X.toTopCat)` with coordinate-ring carrier ambient set
`(Set.univ : Set (MathlibSheafSection X.sheaf))` in the same universe `u`. -/
theorem mathlibScheme_isSchemeIn (X : AlgebraicGeometry.Scheme.{u}) :
    IsSchemeIn (Set.univ : Set X.toTopCat) IsOpen
      (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf) (mathlibSheafBot X.sheaf)
      (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
      (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf)
      (Set.univ : Set (MathlibSheafSection X.sheaf)) := by
  refine isSchemeIn_iff_forall_isAffineSchemeIn.mpr
    ⟨mathlibLocallyRingedSpace_isLocallyRingedSpace X.toLocallyRingedSpace, fun x _ ↦ ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤)
    (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨U.1, hxU, U.2, ?_⟩
  let Rset := mathlibSheafCarrier X.sheaf U.1
  let addR := mathlibSheafAdd X.sheaf U.1
  let mulR := mathlibSheafMul X.sheaf U.1
  let zeroR := mathlibSheafZero X.sheaf U.1
  let oneR := mathlibSheafOne X.sheaf U.1
  have hRset : IsCommRing Rset addR mulR zeroR oneR := mathlibSheaf_isCommRing X.sheaf U.2
  -- Step 1: Induced locally ringed space on `U.1` ≅ `U.toScheme`
  obtain ⟨_, hIso₁⟩ := indSheaf_openSubscheme_isLocallyRingedSpaceIso U hxU
  -- Step 2: `U.toScheme` ≅ `Spec Γ(X, U)` as locally ringed spaces
  let eScheme : U.toScheme ≅ AlgebraicGeometry.Spec Γ(X, U) := hU.isoSpec
  let eLRS₂ : U.toScheme.toLocallyRingedSpace ≅
      (AlgebraicGeometry.Spec Γ(X, U)).toLocallyRingedSpace :=
    Scheme.forgetToLocallyRingedSpace.mapIso eScheme
  have hIso₂ := mathlibLRSIso_isLocallyRingedSpaceIso eLRS₂
  -- Step 3: `Spec Γ(X, U)` ≅ `Spec (CommRingCat.of ↥Rset)` via `mathlibSheafCarrierRingEquiv`
  let _ : _root_.CommRing ↥Rset := hRset.toCommRing
  let eRing : ↥Rset ≃+* Γ(X, U) := mathlibSheafCarrierRingEquiv X.sheaf U.2
  let eCommRing : CommRingCat.of ↥Rset ≅ Γ(X, U) := eRing.toCommRingCatIso
  let eLRS₃ : (AlgebraicGeometry.Spec Γ(X, U)).toLocallyRingedSpace ≅
      AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥Rset) :=
    AlgebraicGeometry.Spec.toLocallyRingedSpace.mapIso eCommRing.op
  have hIso₃ := mathlibLRSIso_isLocallyRingedSpaceIso eLRS₃
  -- Step 4: `Spec (CommRingCat.of ↥Rset)` ≅ `(specCarrier Rset, isZariskiOpen Rset, ...)`
  have hNonemptySpec : Nonempty (@PrimeSpectrum ↥Rset hRset.toCommRing.toCommSemiring) :=
    ⟨(eLRS₃.hom.toHom.base (eLRS₂.hom.toHom.base (⟨x, hxU⟩ : ↥U)) :
      @PrimeSpectrum ↥Rset hRset.toCommRing.toCommSemiring)⟩
  have hIso₄ := mathlibSpec_isLocallyRingedSpaceIso_spec hRset hNonemptySpec
  have hComp₁₂ := hIso₂.comp hIso₁
  have hComp₁₂₃ := hIso₃.comp hComp₁₂
  have hComp₁₂₃₄ := hIso₄.comp hComp₁₂₃
  exact ⟨Rset, addR, mulR, zeroR, oneR, _, _, Set.subset_univ Rset,
    ⟨hRset, hIso₁.isLocallyRingedSpaceHom.source, hComp₁₂₃₄⟩⟩

/-- Every nonempty affine Mathlib scheme `X : AlgebraicGeometry.Scheme.{u}` (`[IsAffine X]`,
`[Nonempty X]`) satisfies `IsAffineSchemeIn` on `(Set.univ : Set X.toTopCat)` inside
`(Set.univ : Set (MathlibSheafSection X.sheaf))`. -/
theorem mathlibAffineScheme_isAffineSchemeIn (X : AlgebraicGeometry.Scheme.{u})
    [IsAffine X] [Nonempty X] :
    IsAffineSchemeIn (Set.univ : Set X.toTopCat) IsOpen
      (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf) (mathlibSheafBot X.sheaf)
      (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
      (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf)
      (Set.univ : Set (MathlibSheafSection X.sheaf)) := by
  let x₀ : X := Classical.arbitrary X
  have hTop : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  let Rset := mathlibSheafCarrier X.sheaf (⊤ : X.Opens).1
  let addR := mathlibSheafAdd X.sheaf (⊤ : X.Opens).1
  let mulR := mathlibSheafMul X.sheaf (⊤ : X.Opens).1
  let zeroR := mathlibSheafZero X.sheaf (⊤ : X.Opens).1
  let oneR := mathlibSheafOne X.sheaf (⊤ : X.Opens).1
  have hRset : IsCommRing Rset addR mulR zeroR oneR :=
    mathlibSheaf_isCommRing X.sheaf (⊤ : X.Opens).2
  have hX := mathlibLocallyRingedSpace_isLocallyRingedSpace X.toLocallyRingedSpace
  have hIso₀ := (indSheaf_self_isLocallyRingedSpaceIso hX).1
  obtain ⟨_, hIso₁⟩ := indSheaf_openSubscheme_isLocallyRingedSpaceIso (⊤ : X.Opens)
    (x₀ := x₀) (show x₀ ∈ (⊤ : X.Opens) from trivial)
  let eLRS₂ : (⊤ : X.Opens).toScheme.toLocallyRingedSpace ≅
      (AlgebraicGeometry.Spec Γ(X, ⊤)).toLocallyRingedSpace :=
    Scheme.forgetToLocallyRingedSpace.mapIso hTop.isoSpec
  have hIso₂ := mathlibLRSIso_isLocallyRingedSpaceIso eLRS₂
  let _ : _root_.CommRing ↥Rset := hRset.toCommRing
  let eRing : ↥Rset ≃+* Γ(X, ⊤) := mathlibSheafCarrierRingEquiv X.sheaf (⊤ : X.Opens).2
  let eLRS₃ : (AlgebraicGeometry.Spec Γ(X, ⊤)).toLocallyRingedSpace ≅
      AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥Rset) :=
    AlgebraicGeometry.Spec.toLocallyRingedSpace.mapIso eRing.toCommRingCatIso.op
  have hIso₃ := mathlibLRSIso_isLocallyRingedSpaceIso eLRS₃
  have hNonemptySpec : Nonempty (@PrimeSpectrum ↥Rset hRset.toCommRing.toCommSemiring) :=
    ⟨(eLRS₃.hom.toHom.base (eLRS₂.hom.toHom.base (⟨x₀, trivial⟩ : ↥(⊤ : X.Opens))) :
      @PrimeSpectrum ↥Rset hRset.toCommRing.toCommSemiring)⟩
  have hIso₄ := mathlibSpec_isLocallyRingedSpaceIso_spec hRset hNonemptySpec
  have hAll := hIso₄.comp (hIso₃.comp (hIso₂.comp (hIso₁.comp hIso₀)))
  exact ⟨Rset, addR, mulR, zeroR, oneR, _, _, Set.subset_univ Rset, ⟨hRset, hX, hAll⟩⟩

/-- Converse quasi-compactness obstruction: if the carrier-set representation of a Mathlib scheme
`X` satisfies `IsAffineSchemeIn` over any ambient ring-carrier set `univ`, then `X` is
quasi-compact (`CompactSpace X`). -/
theorem compactSpace_of_mathlibScheme_isAffineSchemeIn (X : AlgebraicGeometry.Scheme.{u})
    {γ : Type w} {univ : Set γ}
    (hAff : IsAffineSchemeIn (Set.univ : Set X.toTopCat) IsOpen
      (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf) (mathlibSheafBot X.sheaf)
      (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
      (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf) univ) :
    CompactSpace X := by
  have hSub : @CompactSpace ↥(Set.univ : Set X.toTopCat)
      (isTopSpace_univ X.toTopCat).toTopologicalSpace :=
    hAff.compactSpace_subtype (isTopSpace_univ X.toTopCat)
  have hCont : @Continuous ↥(Set.univ : Set X.toTopCat) X
      (isTopSpace_univ X.toTopCat).toTopologicalSpace _ Subtype.val := by
    rw [@continuous_def ↥(Set.univ : Set X.toTopCat) X
      (isTopSpace_univ X.toTopCat).toTopologicalSpace _ Subtype.val]
    intro U hU
    exact ((isTopSpace_univ X.toTopCat).isOpen_iff_preimage (Set.subset_univ U)).mp hU
  have hRange : Set.range (Subtype.val : ↥(Set.univ : Set X.toTopCat) → X) = Set.univ := by
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [← isCompact_univ_iff, ← hRange]
  exact @isCompact_range ↥(Set.univ : Set X.toTopCat) X
    (isTopSpace_univ X.toTopCat).toTopologicalSpace _ hSub Subtype.val hCont

/-- Concrete non-affine scheme benchmark: the countable disjoint union
`X = ∐ (fun _ : ℕ ↦ AlgebraicGeometry.Spec (CommRingCat.of ℤ))` satisfies `IsSchemeIn` over
`(Set.univ : Set (MathlibSheafSection X.sheaf))`, is nonempty, and is **not** an affine scheme
(`¬ IsAffineSchemeIn ... univ`) over any ring-carrier ambient set `univ : Set γ`. -/
theorem nonAffineScheme_countableSpecInt_isSchemeIn_and_not_isAffineSchemeIn :
    let X : AlgebraicGeometry.Scheme.{0} :=
      Limits.sigmaObj (fun _ : ℕ ↦ AlgebraicGeometry.Spec (CommRingCat.of ℤ))
    IsSchemeIn (Set.univ : Set X.toTopCat) IsOpen
      (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf) (mathlibSheafBot X.sheaf)
      (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
      (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf)
      (Set.univ : Set (MathlibSheafSection X.sheaf)) ∧
      Nonempty X ∧
      ∀ {γ : Type w} (univ : Set γ),
        ¬ IsAffineSchemeIn (Set.univ : Set X.toTopCat) IsOpen
          (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf) (mathlibSheafBot X.sheaf)
          (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
          (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf) univ := by
  intro X
  let g : ℕ → AlgebraicGeometry.Scheme.{0} :=
    fun _ ↦ AlgebraicGeometry.Spec (CommRingCat.of ℤ)
  let p₀ : PrimeSpectrum ℤ := Classical.arbitrary (PrimeSpectrum ℤ)
  refine ⟨mathlibScheme_isSchemeIn X,
    ⟨AlgebraicGeometry.sigmaMk g ⟨0, p₀⟩⟩, fun univ hAff ↦ ?_⟩
  have hCompX : CompactSpace X := compactSpace_of_mathlibScheme_isAffineSchemeIn X hAff
  have hCompSigma : CompactSpace (Σ i : ℕ, g i) :=
    @Homeomorph.compactSpace X (Σ i : ℕ, g i) _ _ hCompX (AlgebraicGeometry.sigmaMk g).symm
  let proj : (Σ i : ℕ, g i) → ℕ := Sigma.fst
  have hContProj : Continuous proj := continuous_sigma fun _ ↦ continuous_const
  have hRangeProj : Set.range proj = (Set.univ : Set ℕ) := by
    ext n; exact ⟨fun _ ↦ Set.mem_univ n, fun _ ↦ ⟨⟨n, p₀⟩, rfl⟩⟩
  have hCompNat : IsCompact (Set.univ : Set ℕ) := by
    rw [← hRangeProj]
    exact @isCompact_range _ _ _ _ hCompSigma proj hContProj
  exact Set.infinite_univ hCompNat.finite_of_discrete

end Papers.arxiv_2104_09366
