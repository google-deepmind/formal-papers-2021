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

public import Papers.arxiv_2104_09366.LocallyRingedSpace

/-!
# Affine Schemes and Grothendieck's Schemes on Explicit Carriers

This module formalizes explicit-carrier affine schemes (`IsAffineSchemeWith`, `IsAffineSchemeIn`)
and Grothendieck schemes (`IsSchemeIn`) from Section 3 (*Schemes*) of Anthony Bordg, Lawrence
Paulson, and Wenda Li, *Simple Type Theory is not too Simple: Grothendieck's Schemes without
Dependent Types* (`arXiv:2104.09366v3`).

## Main declarations

- `identityOn`: domain-restricted identity map matching Isabelle's `identity S`.
- `IsAffineSchemeWith`, `IsAffineSchemeIn`, `spec_isAffineSchemeWith`,
  `spec_isAffineSchemeWith_identityOn`, `IsAffineSchemeWith.compactSpace_subtype`: affine schemes,
  proof that `Spec R` is an affine scheme, isomorphism invariance, and quasi-compactness.
- `IsSchemeIn`, `isSchemeIn_iff_forall_isAffineSchemeIn`, `IsAffineSchemeWith.isSchemeIn_univ`,
  `IsAffineSchemeIn.isSchemeIn`, `spec_isSchemeIn_univ`, `IsLocallyRingedSpaceIso.isSchemeIn`:
  schemes, benchmark theorem that every affine scheme is a scheme, and isomorphism invariance.
- `empty_scheme_isLocallyRingedSpace`, `empty_scheme_isAffineSchemeWith_zeroRing`,
  `empty_scheme_isSchemeIn_identityOn`, `empty_scheme_isSchemeIn`: the empty scheme over `{0}` as a
  locally ringed space, affine scheme over the zero ring, and scheme.
- `spec_int_isSchemeIn_univ`: concrete non-degenerate `Spec ℤ` scheme benchmark.

## Source correspondence

- `article.tex`, `\label{sec:schemes}`:
  - `locale affine_scheme` (lines 1195–1209): `IsAffineSchemeWith`, `IsAffineSchemeIn`.
  - `lemma spec_is_affine_scheme` (lines 1214–1220): `spec_isAffineSchemeWith`,
    `spec_isAffineSchemeWith_identityOn`.
  - `locale scheme` (lines 1222–1242): `IsSchemeIn`.
  - `lemma affine_scheme_is_scheme` (lines 1249–1253): `IsAffineSchemeWith.isSchemeIn_univ`,
    `IsAffineSchemeIn.isSchemeIn`.
  - `lemma empty_scheme_is_scheme` and zero-ring prose witness (lines 1246–1247, 1256–1261):
    `empty_scheme_isAffineSchemeWith_zeroRing`, `empty_scheme_isSchemeIn_identityOn`,
    `empty_scheme_isSchemeIn`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u v w z u₁

/-! ### 1. Domain-restricted identity helper -/

/-- Domain-restricted identity map sending `x ∈ S` to `x` and `x ∉ S` to `dflt`, corresponding to
Isabelle's `identity S` with explicit default outside `S`. -/
noncomputable def identityOn {α : Type u} (S : Set α) (dflt : α) (x : α) : α :=
  @dite α (x ∈ S) (Classical.propDecidable _) (fun _ ↦ x) (fun _ ↦ dflt)

/-- Definitional unfolding of `identityOn`. -/
theorem identityOn_def {α : Type u} (S : Set α) (dflt : α) (x : α) :
    identityOn S dflt x =
      @dite α (x ∈ S) (Classical.propDecidable _) (fun _ ↦ x) (fun _ ↦ dflt) := rfl

/-- Inside `S`, `identityOn S dflt` acts as the identity. -/
@[simp, grind =]
theorem identityOn_of_mem {α : Type u} {S : Set α} {dflt x : α} (hx : x ∈ S) :
    identityOn S dflt x = x :=
  dite_eq_left_of_eq_true (eq_true hx)

/-- Outside `S`, `identityOn S dflt` returns `dflt`. -/
@[simp, grind =]
theorem identityOn_of_notMem {α : Type u} {S : Set α} {dflt x : α} (hx : x ∉ S) :
    identityOn S dflt x = dflt :=
  dite_eq_right_of_eq_false (eq_false hx)

/-! ### 2. Affine schemes -/

/-- Explicit-carrier affine scheme witness: `(X, isOpen, 𝒪X, ...)` is a locally ringed space
equipped with an explicit `IsLocallyRingedSpaceIso` `(f, φf)` to the prime spectrum `(specCarrier R,
isZariskiOpen R, sheafSpec R)` of a carrier-set commutative ring `(R, add, mul, zero, one)`. -/
def IsAffineSchemeWith {γ : Type w} {α : Type u} {β : Type v}
    (R : Set γ) (add mul : γ → γ → γ) (zero one : γ)
    (X : Set α) (isOpen : Set α → Prop) (𝒪X : Set α → Set β)
    (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (f : α → Set γ) (φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β) : Prop :=
  IsCommRing R add mul zero one ∧
    IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
    IsLocallyRingedSpaceIso X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr
      (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one) f φf

/-- Existential affine-scheme predicate with ring carrier contained in `univ : Set γ`: `(X, 𝒪X)` is
isomorphic as a locally ringed space to `Spec R` for some commutative ring `R ⊆ univ`. -/
def IsAffineSchemeIn {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop) (𝒪X : Set α → Set β)
    (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (univ : Set γ) : Prop :=
  ∃ (R : Set γ) (add mul : γ → γ → γ) (zero one : γ)
    (f : α → Set γ) (φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β),
    R ⊆ univ ∧
      IsAffineSchemeWith R add mul zero one
        X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf

section AffineSchemeDefs

variable {γ : Type w} {α : Type u} {β : Type v}
  (R : Set γ) (add mul : γ → γ → γ) (zero one : γ)
  (X : Set α) (isOpen : Set α → Prop) (𝒪X : Set α → Set β)
  (ρ : Set α → Set α → β → β) (b : β)
  (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
  (f : α → Set γ) (φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β) (univ : Set γ)

/-- Definitional unfolding of `IsAffineSchemeWith`. -/
theorem isAffineSchemeWith_def :
    IsAffineSchemeWith R add mul zero one X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf =
      (IsCommRing R add mul zero one ∧
        IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
        IsLocallyRingedSpaceIso X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr
          (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
          (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
          (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
          (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one) f φf) := rfl

/-- Logical characterization of `IsAffineSchemeWith`. -/
theorem isAffineSchemeWith_iff :
    IsAffineSchemeWith R add mul zero one X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf ↔
      IsCommRing R add mul zero one ∧
        IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
        IsLocallyRingedSpaceIso X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr
          (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
          (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
          (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
          (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one) f φf := Iff.rfl

/-- Definitional unfolding of `IsAffineSchemeIn`. -/
theorem isAffineSchemeIn_def :
    IsAffineSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ =
      ∃ (R : Set γ) (add mul : γ → γ → γ) (zero one : γ)
        (f : α → Set γ) (φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β),
        R ⊆ univ ∧
          IsAffineSchemeWith R add mul zero one
            X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf := rfl

/-- Logical characterization of `IsAffineSchemeIn`. -/
theorem isAffineSchemeIn_iff :
    IsAffineSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ ↔
      ∃ (R : Set γ) (add mul : γ → γ → γ) (zero one : γ)
        (f : α → Set γ) (φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β),
        R ⊆ univ ∧
          IsAffineSchemeWith R add mul zero one
            X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf := Iff.rfl

end AffineSchemeDefs

section AffineSchemeAPI

variable {γ : Type w} {α : Type u} {β : Type v} {δ : Type z} {ε : Type u₁}

/-- Underlying `IsCommRing` projection from `IsAffineSchemeWith`. -/
theorem IsAffineSchemeWith.isCommRing {R : Set γ} {add mul : γ → γ → γ} {zero one : γ}
    {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
    {f : α → Set γ} {φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β}
    (h : IsAffineSchemeWith R add mul zero one X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf) :
    IsCommRing R add mul zero one := h.1

/-- Underlying `IsLocallyRingedSpace` projection from `IsAffineSchemeWith`. -/
theorem IsAffineSchemeWith.isLocallyRingedSpace {R : Set γ} {add mul : γ → γ → γ} {zero one : γ}
    {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
    {f : α → Set γ} {φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β}
    (h : IsAffineSchemeWith R add mul zero one X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf) :
    IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr := h.2.1

/-- Underlying `IsLocallyRingedSpaceIso` projection from `IsAffineSchemeWith`. -/
theorem IsAffineSchemeWith.isLocallyRingedSpaceIso {R : Set γ} {add mul : γ → γ → γ} {zero one : γ}
    {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
    {f : α → Set γ} {φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β}
    (h : IsAffineSchemeWith R add mul zero one X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf) :
    IsLocallyRingedSpaceIso X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr
      (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one) f φf := h.2.2

/-- Every `IsAffineSchemeWith` witness yields `IsAffineSchemeIn ... (Set.univ : Set γ)`. -/
theorem IsAffineSchemeWith.isAffineSchemeIn_univ {R : Set γ} {add mul : γ → γ → γ} {zero one : γ}
    {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
    {f : α → Set γ} {φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β}
    (h : IsAffineSchemeWith R add mul zero one X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf) :
    IsAffineSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr (Set.univ : Set γ) :=
  ⟨R, add, mul, zero, one, f, φf, Set.subset_univ R, h⟩

/-- Precomposing an `IsAffineSchemeWith` witness along an `IsLocallyRingedSpaceIso` yields an
`IsAffineSchemeWith` witness on the source space. -/
theorem IsLocallyRingedSpaceIso.isAffineSchemeWith {R : Set γ} {add mul : γ → γ → γ} {zero one : γ}
    {X : Set α} {isOpenX : Set α → Prop} {𝒪X : Set α → Set β}
    {ρX : Set α → Set α → β → β} {bX : β}
    {addX mulX : Set α → β → β → β} {zeroX oneX : Set α → β}
    {Y : Set δ} {isOpenY : Set δ → Prop} {𝒪Y : Set δ → Set ε}
    {ρY : Set δ → Set δ → ε → ε} {bY : ε}
    {addY mulY : Set δ → ε → ε → ε} {zeroY oneY : Set δ → ε}
    {g : α → δ} {φg : Set δ → ε → β}
    {f : δ → Set γ} {φf : Set (Set γ) → (Set γ → Set (γ × γ)) → ε}
    (hg : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY g φg)
    (hY : IsAffineSchemeWith R add mul zero one Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsAffineSchemeWith R add mul zero one X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      (f ∘ g) (compRingedSheafHom Y f φg φf) :=
  ⟨hY.isCommRing, hg.isLocallyRingedSpaceHom.source, hY.isLocallyRingedSpaceIso.comp hg⟩

/-- `IsAffineSchemeIn` is invariant under precomposition by an `IsLocallyRingedSpaceIso`. -/
theorem IsLocallyRingedSpaceIso.isAffineSchemeIn {X : Set α} {isOpenX : Set α → Prop}
    {𝒪X : Set α → Set β} {ρX : Set α → Set α → β → β} {bX : β}
    {addX mulX : Set α → β → β → β} {zeroX oneX : Set α → β}
    {Y : Set δ} {isOpenY : Set δ → Prop} {𝒪Y : Set δ → Set ε}
    {ρY : Set δ → Set δ → ε → ε} {bY : ε}
    {addY mulY : Set δ → ε → ε → ε} {zeroY oneY : Set δ → ε}
    {g : α → δ} {φg : Set δ → ε → β} {univ : Set γ}
    (hg : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY g φg)
    (hY : IsAffineSchemeIn Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY univ) :
    IsAffineSchemeIn X isOpenX 𝒪X ρX bX addX mulX zeroX oneX univ := by
  rcases hY with ⟨R, add, mul, zero, one, f, φf, hR_sub, hAff⟩
  exact ⟨R, add, mul, zero, one, f ∘ g, compRingedSheafHom Y f φg φf, hR_sub,
    hg.isAffineSchemeWith hAff⟩

/-- Every affine scheme has a quasi-compact underlying carrier `↥X` with respect to
`h.isLocallyRingedSpace.isTopSpace.toTopologicalSpace`. -/
theorem IsAffineSchemeWith.compactSpace_subtype {R : Set γ} {add mul : γ → γ → γ} {zero one : γ}
    {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
    {f : α → Set γ} {φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β}
    (h : IsAffineSchemeWith R add mul zero one X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf) :
    @CompactSpace ↥X h.isLocallyRingedSpace.isTopSpace.toTopologicalSpace := by
  let e₁ := h.isLocallyRingedSpaceIso.isHomeomorphism.toHomeomorph
  let e₂ := specHomeomorphPrimeSpectrum h.isCommRing
  let e : @Homeomorph ↥X (@PrimeSpectrum ↥R h.isCommRing.toCommRing.toCommSemiring)
      h.isLocallyRingedSpace.isTopSpace.toTopologicalSpace
      (@PrimeSpectrum.zariskiTopology ↥R h.isCommRing.toCommRing.toCommSemiring) :=
    @Homeomorph.trans ↥X ↥(specCarrier R add mul zero one)
      (@PrimeSpectrum ↥R h.isCommRing.toCommRing.toCommSemiring)
      h.isLocallyRingedSpace.isTopSpace.toTopologicalSpace
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      (@PrimeSpectrum.zariskiTopology ↥R h.isCommRing.toCommRing.toCommSemiring) e₁ e₂
  have helper : ∀ {A : Type u} {B : Type w} [TopologicalSpace A] [TopologicalSpace B]
      [CompactSpace B] (φ : A ≃ₜ B), CompactSpace A :=
    fun φ ↦ φ.symm.compactSpace
  exact @helper ↥X (@PrimeSpectrum ↥R h.isCommRing.toCommRing.toCommSemiring)
    h.isLocallyRingedSpace.isTopSpace.toTopologicalSpace
    (@PrimeSpectrum.zariskiTopology ↥R h.isCommRing.toCommRing.toCommSemiring)
    (@PrimeSpectrum.compactSpace ↥R h.isCommRing.toCommRing.toCommSemiring) e

/-- Every `IsAffineSchemeIn` has a quasi-compact underlying carrier `↥X`. -/
theorem IsAffineSchemeIn.compactSpace_subtype {X : Set α} {isOpen : Set α → Prop}
    {𝒪X : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
    {univ : Set γ} (hX : IsTopSpace X isOpen)
    (h : IsAffineSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ) :
    @CompactSpace ↥X hX.toTopologicalSpace := by
  rcases h with ⟨R, add, mul, zero, one, f, φf, _, hAff⟩
  exact hAff.compactSpace_subtype

/-- The spectrum `(specCarrier R, isZariskiOpen R, sheafSpec R)` of any carrier-set commutative ring
is an affine scheme via `(_root_.id, fun _ ↦ _root_.id)`. -/
theorem spec_isAffineSchemeWith {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    IsAffineSchemeWith R add mul zero one
      (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one)
      _root_.id (fun _ ↦ _root_.id) :=
  ⟨hR, spec_isLocallyRingedSpace hR, IsLocallyRingedSpaceIso.id (spec_isLocallyRingedSpace hR)⟩

/-- `spec_isAffineSchemeWith` stated with explicit domain-restricted identity maps `identityOn`,
matching `(identity Spec)` and `(λU. identity (𝒪 U))` in the Isabelle formalization. -/
theorem spec_isAffineSchemeWith_identityOn {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    IsAffineSchemeWith R add mul zero one
      (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one)
      (identityOn (specCarrier R add mul zero one) ∅)
      (fun U ↦ identityOn (sheafSpec R add mul zero one U) sheafSpecBot) :=
  ⟨hR, spec_isLocallyRingedSpace hR,
    (IsLocallyRingedSpaceIso.id (spec_isLocallyRingedSpace hR)).congr
      (fun _ h𝔭 ↦ identityOn_of_mem h𝔭) (fun _ _ _ hs ↦ identityOn_of_mem hs)⟩

/-- `Spec R` satisfies `IsAffineSchemeIn` inside `(Set.univ : Set α)`. -/
theorem spec_isAffineSchemeIn_univ {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    IsAffineSchemeIn (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one)
      (Set.univ : Set α) :=
  (spec_isAffineSchemeWith hR).isAffineSchemeIn_univ

end AffineSchemeAPI

/-! ### 3. Grothendieck schemes (`IsSchemeIn`) and `affine_scheme_is_scheme` -/

/-- Explicit-carrier scheme with affine coordinate-ring ambient set `univ : Set γ`: a locally ringed
space `(X, isOpen, 𝒪X, ...)` in which every point `x ∈ X` has an open neighborhood `U` whose
induced locally ringed space `(U, indIsOpen X isOpen U, indSheaf 𝒪X U)` is an affine scheme for some
carrier-set commutative ring `R ⊆ univ`. -/
def IsSchemeIn {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop) (𝒪X : Set α → Set β)
    (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (univ : Set γ) : Prop :=
  IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
    ∀ x ∈ X, ∃ U : Set α, x ∈ U ∧ isOpen U ∧
      ∃ (R : Set γ) (add mul : γ → γ → γ) (zero one : γ)
        (f : α → Set γ) (φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β),
        R ⊆ univ ∧ IsCommRing R add mul zero one ∧
          IsAffineSchemeWith R add mul zero one
            U (indIsOpen X isOpen U) (indSheaf 𝒪X U) (indRingMorphisms ρ U) b
            (indAddStr addStr U) (indMulStr mulStr U)
            (indZeroStr zeroStr U) (indOneStr oneStr U) f φf

/-- Definitional unfolding of `IsSchemeIn`. -/
theorem isSchemeIn_def {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop) (𝒪X : Set α → Set β)
    (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (univ : Set γ) :
    IsSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ =
      (IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
        ∀ x ∈ X, ∃ U : Set α, x ∈ U ∧ isOpen U ∧
          ∃ (R : Set γ) (add mul : γ → γ → γ) (zero one : γ)
            (f : α → Set γ) (φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β),
            R ⊆ univ ∧ IsCommRing R add mul zero one ∧
              IsAffineSchemeWith R add mul zero one
                U (indIsOpen X isOpen U) (indSheaf 𝒪X U) (indRingMorphisms ρ U) b
                (indAddStr addStr U) (indMulStr mulStr U)
                (indZeroStr zeroStr U) (indOneStr oneStr U) f φf) := rfl

/-- Logical characterization of `IsSchemeIn`. -/
theorem isSchemeIn_iff {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop) (𝒪X : Set α → Set β)
    (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (univ : Set γ) :
    IsSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ ↔
      IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
        ∀ x ∈ X, ∃ U : Set α, x ∈ U ∧ isOpen U ∧
          ∃ (R : Set γ) (add mul : γ → γ → γ) (zero one : γ)
            (f : α → Set γ) (φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β),
            R ⊆ univ ∧ IsCommRing R add mul zero one ∧
              IsAffineSchemeWith R add mul zero one
                U (indIsOpen X isOpen U) (indSheaf 𝒪X U) (indRingMorphisms ρ U) b
                (indAddStr addStr U) (indMulStr mulStr U)
                (indZeroStr zeroStr U) (indOneStr oneStr U) f φf := Iff.rfl

section SchemeAPI

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z} {ε : Type u₁}

/-- Underlying `IsLocallyRingedSpace` projection from `IsSchemeIn`. -/
theorem IsSchemeIn.isLocallyRingedSpace {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β} {univ : Set γ}
    (h : IsSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ) :
    IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr := h.1

/-- Equivalence between `IsSchemeIn` and point-local `IsAffineSchemeIn` on open neighborhoods. -/
theorem isSchemeIn_iff_forall_isAffineSchemeIn {X : Set α} {isOpen : Set α → Prop}
    {𝒪X : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β} {univ : Set γ} :
    IsSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ ↔
      IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
        ∀ x ∈ X, ∃ U : Set α, x ∈ U ∧ isOpen U ∧
          IsAffineSchemeIn U (indIsOpen X isOpen U) (indSheaf 𝒪X U) (indRingMorphisms ρ U) b
            (indAddStr addStr U) (indMulStr mulStr U)
            (indZeroStr zeroStr U) (indOneStr oneStr U) univ := by
  refine ⟨fun ⟨hX, hcov⟩ ↦ ⟨hX, fun x hx ↦ ?_⟩, fun ⟨hX, hcov⟩ ↦ ⟨hX, fun x hx ↦ ?_⟩⟩
  · obtain ⟨U, hxU, hU, R, add, mul, zero, one, f, φf, hR_sub, _, hAff⟩ := hcov x hx
    exact ⟨U, hxU, hU, R, add, mul, zero, one, f, φf, hR_sub, hAff⟩
  · obtain ⟨U, hxU, hU, R, add, mul, zero, one, f, φf, hR_sub, hAff⟩ := hcov x hx
    exact ⟨U, hxU, hU, R, add, mul, zero, one, f, φf, hR_sub, hAff.isCommRing, hAff⟩

/-- Monotonicity of `IsSchemeIn` in the ambient ring-carrier set `univ`. -/
theorem IsSchemeIn.mono_univ {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
    {univ₁ univ₂ : Set γ} (hsub : univ₁ ⊆ univ₂)
    (h : IsSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ₁) :
    IsSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ₂ := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  obtain ⟨U, hxU, hU, R, add, mul, zero, one, f, φf, hR_sub, hR, hAff⟩ := h.2 x hx
  exact ⟨U, hxU, hU, R, add, mul, zero, one, f, φf, hR_sub.trans hsub, hR, hAff⟩

/-- Every affine scheme is a scheme (`lemma affine_scheme_is_scheme`). -/
theorem IsAffineSchemeWith.isSchemeIn_univ {R : Set γ} {add mul : γ → γ → γ} {zero one : γ}
    {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
    {f : α → Set γ} {φf : Set (Set γ) → (Set γ → Set (γ × γ)) → β}
    (h : IsAffineSchemeWith R add mul zero one X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr f φf) :
    IsSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr (Set.univ : Set γ) := by
  have hX := h.isLocallyRingedSpace
  have hself := (indSheaf_self_isLocallyRingedSpaceIso hX).2
  have hAff_ind := hself.isAffineSchemeWith h
  exact ⟨hX, fun x hx ↦ ⟨X, hx, hX.isTopSpace.isOpen_carrier, R, add, mul, zero, one,
    f ∘ _root_.id, compRingedSheafHom X f (fun _ ↦ _root_.id) φf,
    Set.subset_univ R, h.isCommRing, hAff_ind⟩⟩

/-- Every `IsAffineSchemeIn` over `univ` is an `IsSchemeIn` over `univ`. -/
theorem IsAffineSchemeIn.isSchemeIn {X : Set α} {isOpen : Set α → Prop} {𝒪X : Set α → Set β}
    {ρ : Set α → Set α → β → β} {b : β}
    {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β} {univ : Set γ}
    (h : IsAffineSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ) :
    IsSchemeIn X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr univ := by
  rcases h with ⟨R, add, mul, zero, one, f, φf, hR_sub, hAff⟩
  have hX := hAff.isLocallyRingedSpace
  have hself := (indSheaf_self_isLocallyRingedSpaceIso hX).2
  exact ⟨hX, fun x hx ↦ ⟨X, hx, hX.isTopSpace.isOpen_carrier, R, add, mul, zero, one,
    f ∘ _root_.id, compRingedSheafHom X f (fun _ ↦ _root_.id) φf,
    hR_sub, hAff.isCommRing, hself.isAffineSchemeWith hAff⟩⟩

/-- For every carrier-set commutative ring `(R, add, mul, zero, one)`, `Spec R` is a scheme. -/
theorem spec_isSchemeIn_univ {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    IsSchemeIn (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one)
      (Set.univ : Set α) :=
  (spec_isAffineSchemeWith hR).isSchemeIn_univ

/-- Restricting an `IsLocallyRingedSpaceIso` `(f, φf) : X ≅ Y` to an open subset `V` of `Y` and its
preimage `preimageIn X f V` yields an `IsLocallyRingedSpaceIso` on induced locally ringed spaces. -/
theorem IsLocallyRingedSpaceIso.indSheaf_preimageIn
    {X : Set α} {isOpenX : Set α → Prop} {𝒪X : Set α → Set β}
    {ρX : Set α → Set α → β → β} {bX : β}
    {addX mulX : Set α → β → β → β} {zeroX oneX : Set α → β}
    {Y : Set δ} {isOpenY : Set δ → Prop} {𝒪Y : Set δ → Set ε}
    {ρY : Set δ → Set δ → ε → ε} {bY : ε}
    {addY mulY : Set δ → ε → ε → ε} {zeroY oneY : Set δ → ε}
    {f : α → δ} {φf : Set δ → ε → β}
    (h : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {V : Set δ} (hV : isOpenY V) :
    let U := preimageIn X f V
    IsLocallyRingedSpaceIso
      U (indIsOpen X isOpenX U) (indSheaf 𝒪X U) (indRingMorphisms ρX U) bX
      (indAddStr addX U) (indMulStr mulX U) (indZeroStr zeroX U) (indOneStr oneX U)
      V (indIsOpen Y isOpenY V) (indSheaf 𝒪Y V) (indRingMorphisms ρY V) bY
      (indAddStr addY V) (indMulStr mulY V) (indZeroStr zeroY V) (indOneStr oneY V)
      f (fun W ↦ φf (V ∩ W)) := by
  intro U
  have hX := h.isLocallyRingedSpaceHom.source
  have hY := h.isLocallyRingedSpaceHom.target
  have hU : isOpenX U := h.isHomeomorphism.isContinuousMap.isOpen_preimageIn hV
  have hindU := indSheaf_isLocallyRingedSpace hX hU
  have hindV := indSheaf_isLocallyRingedSpace hY hV
  obtain ⟨fInv, ψ, hinv_iso, hleft, hright, hcomp_X, hcomp_Y⟩ := h.exists_symm
  have hf_maps : Set.MapsTo f U V := fun x hx ↦ hx.2
  have hg_maps : Set.MapsTo fInv V U := fun y hy ↦
    ⟨hinv_iso.isHomeomorphism.isContinuousMap.mapsTo (hY.isTopSpace.subset_carrier hV hy),
      (hright y (hY.isTopSpace.subset_carrier hV hy)).symm ▸ hy⟩
  have hpre_f : ∀ {W : Set δ}, W ⊆ V → preimageIn U f W = preimageIn X f W := fun {W} hWV ↦ by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩, fun hx ↦ ⟨⟨hx.1, hWV hx.2⟩, hx.2⟩⟩
  have hpre_g : ∀ {Z : Set α}, Z ⊆ U → preimageIn V fInv Z = preimageIn Y fInv Z := fun {Z} hZU ↦ by
    ext y
    refine ⟨fun hy ↦ ⟨hY.isTopSpace.subset_carrier hV hy.1, hy.2⟩, fun hy ↦ ⟨?_, hy.2⟩⟩
    have hfy : f (fInv y) = y := hright y hy.1
    exact hfy ▸ (hZU hy.2).2
  have hf_cont : IsContinuousMap U (indIsOpen X isOpenX U) V (indIsOpen Y isOpenY V) f := by
    refine ⟨hindU.isTopSpace, hindV.isTopSpace, hf_maps, fun W hW ↦ ?_⟩
    obtain ⟨hWV, hWo⟩ := (indIsOpen_iff_of_isOpen hY.isTopSpace hV).mp hW
    rw [hpre_f hWV]
    exact (indIsOpen_iff_of_isOpen hX.isTopSpace hU).mpr
      ⟨preimageIn_mono hWV, h.isHomeomorphism.isContinuousMap.isOpen_preimageIn hWo⟩
  have hg_cont : IsContinuousMap V (indIsOpen Y isOpenY V) U (indIsOpen X isOpenX U) fInv := by
    refine ⟨hindV.isTopSpace, hindU.isTopSpace, hg_maps, fun Z hZ ↦ ?_⟩
    obtain ⟨hZU, hZo⟩ := (indIsOpen_iff_of_isOpen hX.isTopSpace hU).mp hZ
    rw [hpre_g hZU]
    exact (indIsOpen_iff_of_isOpen hY.isTopSpace hV).mpr
      ⟨fun y hy ↦ (hright y hy.1) ▸ (hZU hy.2).2,
        hinv_iso.isHomeomorphism.isContinuousMap.isOpen_preimageIn hZo⟩
  have hf_rh : IsRingedSpaceHom U (indIsOpen X isOpenX U) (indSheaf 𝒪X U) (indRingMorphisms ρX U) bX
      (indAddStr addX U) (indMulStr mulX U) (indZeroStr zeroX U) (indOneStr oneX U)
      V (indIsOpen Y isOpenY V) (indSheaf 𝒪Y V) (indRingMorphisms ρY V) bY
      (indAddStr addY V) (indMulStr mulY V) (indZeroStr zeroY V) (indOneStr oneY V)
      f (fun W ↦ φf (V ∩ W)) := by
    refine ⟨hindU.isRingedSpace, hindV.isRingedSpace, hf_cont, hindV.isSheafOfRings,
      imSheaf_isSheaf hindU.isSheafOfRings hf_cont, hindV.isPresheafOfRings,
      imSheaf_isPresheafOfRings hindU.isPresheafOfRings hf_cont,
      fun W hW ↦ ?_, fun W₁ W₂ s hW₁ hW₂ hsub hs ↦ ?_⟩
    · obtain ⟨hWV, hWo⟩ := (indIsOpen_iff_of_isOpen hY.isTopSpace hV).mp hW
      have hVW : V ∩ W = W := Set.inter_eq_right.mpr hWV
      have hUW : U ∩ preimageIn U f W = preimageIn X f W := by
        rw [hpre_f hWV, Set.inter_eq_right.mpr (preimageIn_mono hWV)]
      dsimp only
      have himS : imSheaf (indSheaf 𝒪X U) U f W = imSheaf 𝒪X X f W := by
        rw [imSheaf_def, indSheaf_def, hUW, imSheaf_def]
      have himA : imAddStr (indAddStr addX U) U f W = imAddStr addX X f W := by
        rw [imAddStr_def, indAddStr_def, hUW, imAddStr_def]
      have himM : imMulStr (indMulStr mulX U) U f W = imMulStr mulX X f W := by
        rw [imMulStr_def, indMulStr_def, hUW, imMulStr_def]
      have himZ : imZeroStr (indZeroStr zeroX U) U f W = imZeroStr zeroX X f W := by
        rw [imZeroStr_def, indZeroStr_def, hUW, imZeroStr_def]
      have himO : imOneStr (indOneStr oneX U) U f W = imOneStr oneX X f W := by
        rw [imOneStr_def, indOneStr_def, hUW, imOneStr_def]
      rw [indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def,
        himS, himA, himM, himZ, himO, hVW]
      exact h.isRingedSpaceIso.isRingedSpaceHom.isSheafHom.isPresheafHom.isRingHom hWo
    · obtain ⟨hW₁V, hW₁o⟩ := (indIsOpen_iff_of_isOpen hY.isTopSpace hV).mp hW₁
      obtain ⟨hW₂V, hW₂o⟩ := (indIsOpen_iff_of_isOpen hY.isTopSpace hV).mp hW₂
      have hVW₁ : V ∩ W₁ = W₁ := Set.inter_eq_right.mpr hW₁V
      have hVW₂ : V ∩ W₂ = W₂ := Set.inter_eq_right.mpr hW₂V
      have hs' : s ∈ 𝒪Y W₁ := by rwa [indSheaf_def, hVW₁] at hs
      dsimp only
      rw [imSheafMorphisms_def, indRingMorphisms_def, indRingMorphisms_def, hVW₁, hVW₂,
        hpre_f hW₁V, hpre_f hW₂V, Set.inter_eq_right.mpr (preimageIn_mono hW₁V),
        Set.inter_eq_right.mpr (preimageIn_mono hW₂V)]
      exact h.isRingedSpaceIso.isRingedSpaceHom.isSheafHom.isPresheafHom.comm hW₁o hW₂o hsub hs'
  have hg_rh : IsRingedSpaceHom V (indIsOpen Y isOpenY V) (indSheaf 𝒪Y V) (indRingMorphisms ρY V) bY
      (indAddStr addY V) (indMulStr mulY V) (indZeroStr zeroY V) (indOneStr oneY V)
      U (indIsOpen X isOpenX U) (indSheaf 𝒪X U) (indRingMorphisms ρX U) bX
      (indAddStr addX U) (indMulStr mulX U) (indZeroStr zeroX U) (indOneStr oneX U)
      fInv (fun Z ↦ ψ (U ∩ Z)) := by
    refine ⟨hindV.isRingedSpace, hindU.isRingedSpace, hg_cont, hindU.isSheafOfRings,
      imSheaf_isSheaf hindV.isSheafOfRings hg_cont, hindU.isPresheafOfRings,
      imSheaf_isPresheafOfRings hindV.isPresheafOfRings hg_cont,
      fun Z hZ ↦ ?_, fun Z₁ Z₂ s hZ₁ hZ₂ hsub hs ↦ ?_⟩
    · obtain ⟨hZU, hZo⟩ := (indIsOpen_iff_of_isOpen hX.isTopSpace hU).mp hZ
      have hUZ : U ∩ Z = Z := Set.inter_eq_right.mpr hZU
      have hVZ : V ∩ preimageIn V fInv Z = preimageIn Y fInv Z := by
        rw [hpre_g hZU, Set.inter_eq_right.mpr
          (fun y (hy : y ∈ preimageIn Y fInv Z) ↦ (hright y hy.1) ▸ (hZU hy.2).2)]
      dsimp only
      have himS : imSheaf (indSheaf 𝒪Y V) V fInv Z = imSheaf 𝒪Y Y fInv Z := by
        rw [imSheaf_def, indSheaf_def, hVZ, imSheaf_def]
      have himA : imAddStr (indAddStr addY V) V fInv Z = imAddStr addY Y fInv Z := by
        rw [imAddStr_def, indAddStr_def, hVZ, imAddStr_def]
      have himM : imMulStr (indMulStr mulY V) V fInv Z = imMulStr mulY Y fInv Z := by
        rw [imMulStr_def, indMulStr_def, hVZ, imMulStr_def]
      have himZ : imZeroStr (indZeroStr zeroY V) V fInv Z = imZeroStr zeroY Y fInv Z := by
        rw [imZeroStr_def, indZeroStr_def, hVZ, imZeroStr_def]
      have himO : imOneStr (indOneStr oneY V) V fInv Z = imOneStr oneY Y fInv Z := by
        rw [imOneStr_def, indOneStr_def, hVZ, imOneStr_def]
      rw [indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def,
        himS, himA, himM, himZ, himO, hUZ]
      exact hinv_iso.isRingedSpaceIso.isRingedSpaceHom.isSheafHom.isPresheafHom.isRingHom hZo
    · obtain ⟨hZ₁U, hZ₁o⟩ := (indIsOpen_iff_of_isOpen hX.isTopSpace hU).mp hZ₁
      obtain ⟨hZ₂U, hZ₂o⟩ := (indIsOpen_iff_of_isOpen hX.isTopSpace hU).mp hZ₂
      have hUZ₁ : U ∩ Z₁ = Z₁ := Set.inter_eq_right.mpr hZ₁U
      have hUZ₂ : U ∩ Z₂ = Z₂ := Set.inter_eq_right.mpr hZ₂U
      have hs' : s ∈ 𝒪X Z₁ := by rwa [indSheaf_def, hUZ₁] at hs
      dsimp only
      rw [imSheafMorphisms_def, indRingMorphisms_def, indRingMorphisms_def, hUZ₁, hUZ₂,
        hpre_g hZ₁U, hpre_g hZ₂U,
        Set.inter_eq_right.mpr
          (fun y (hy : y ∈ preimageIn Y fInv Z₁) ↦ (hright y hy.1) ▸ (hZ₁U hy.2).2),
        Set.inter_eq_right.mpr
          (fun y (hy : y ∈ preimageIn Y fInv Z₂) ↦ (hright y hy.1) ▸ (hZ₂U hy.2).2)]
      exact hinv_iso.isRingedSpaceIso.isRingedSpaceHom.isSheafHom.isPresheafHom.comm
        hZ₁o hZ₂o hsub hs'
  refine isLocallyRingedSpaceIso_of_isRingedSpaceIso hindU hindV
    (isRingedSpaceIso_iff_exists_inv.mpr ⟨hf_rh, fInv, fun Z ↦ ψ (U ∩ Z), hg_rh,
      fun x hx ↦ hleft x hx.1, fun y hy ↦ hright y (hY.isTopSpace.subset_carrier hV hy),
      fun Z hZ s hs ↦ ?_, fun W hW t ht ↦ ?_⟩)
  · obtain ⟨hZU, hZo⟩ := (indIsOpen_iff_of_isOpen hX.isTopSpace hU).mp hZ
    have hs' : s ∈ 𝒪X Z := by rwa [indSheaf_def, Set.inter_eq_right.mpr hZU] at hs
    have hV_pre : V ∩ preimageIn Y fInv Z = preimageIn Y fInv Z :=
      Set.inter_eq_right.mpr
        (fun y (hy : y ∈ preimageIn Y fInv Z) ↦ (hright y hy.1) ▸ (hZU hy.2).2)
    rw [compRingedSheafHom_apply, Set.inter_eq_right.mpr hZU, hpre_g hZU, hV_pre]
    simpa only [compRingedSheafHom_apply] using hcomp_X hZo s hs'
  · obtain ⟨hWV, hWo⟩ := (indIsOpen_iff_of_isOpen hY.isTopSpace hV).mp hW
    have ht' : t ∈ 𝒪Y W := by rwa [indSheaf_def, Set.inter_eq_right.mpr hWV] at ht
    have hU_pre : U ∩ preimageIn X f W = preimageIn X f W :=
      Set.inter_eq_right.mpr (preimageIn_mono hWV)
    rw [compRingedSheafHom_apply, Set.inter_eq_right.mpr hWV, hpre_f hWV, hU_pre]
    simpa only [compRingedSheafHom_apply] using hcomp_Y hWo t ht'

/-- `IsSchemeIn` is invariant under precomposition by an `IsLocallyRingedSpaceIso`. -/
theorem IsLocallyRingedSpaceIso.isSchemeIn {X : Set α} {isOpenX : Set α → Prop}
    {𝒪X : Set α → Set β} {ρX : Set α → Set α → β → β} {bX : β}
    {addX mulX : Set α → β → β → β} {zeroX oneX : Set α → β}
    {Y : Set δ} {isOpenY : Set δ → Prop} {𝒪Y : Set δ → Set ε}
    {ρY : Set δ → Set δ → ε → ε} {bY : ε}
    {addY mulY : Set δ → ε → ε → ε} {zeroY oneY : Set δ → ε}
    {f : α → δ} {φf : Set δ → ε → β} {univ : Set γ}
    (h : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    (hY : IsSchemeIn Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY univ) :
    IsSchemeIn X isOpenX 𝒪X ρX bX addX mulX zeroX oneX univ := by
  refine isSchemeIn_iff_forall_isAffineSchemeIn.mpr
    ⟨h.isLocallyRingedSpaceHom.source, fun x hx ↦ ?_⟩
  have hfx := h.isHomeomorphism.isContinuousMap.mapsTo hx
  obtain ⟨V, hfxV, hVo, hAffV⟩ := (isSchemeIn_iff_forall_isAffineSchemeIn.mp hY).2 (f x) hfx
  refine ⟨preimageIn X f V, ⟨hx, hfxV⟩,
    h.isHomeomorphism.isContinuousMap.isOpen_preimageIn hVo, ?_⟩
  exact (h.indSheaf_preimageIn hVo).isAffineSchemeIn hAffV

end SchemeAPI

/-! ### 4. The empty scheme and concrete `Spec ℤ` scheme witness -/

section EmptyAndIntSchemes

private lemma zeroRing_singleton_nat :
    IsCommRing ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 :=
  ⟨⟨⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun _ ha ↦ ha.symm, fun _ _ ↦ ⟨0, rfl, rfl⟩⟩,
    ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ ha ↦ ha.symm, fun _ ha ↦ ha.symm⟩,
    fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩, fun _ _ _ _ ↦ rfl⟩

private lemma specCarrier_zeroRing_singleton_nat_eq_empty :
    specCarrier ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 = ∅ := by
  ext I
  simp only [mem_specCarrier_iff, Set.mem_empty_iff_false, iff_false]
  intro hI
  rw [isPrimeIdeal_def, isIdeal_def, isAddSubgroup_def] at hI
  exact hI.2.2.1 (Set.Subset.antisymm hI.2.1.2.1.2.1 fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx; subst hx; exact hI.2.1.2.1.2.2.1)

private lemma isZariskiOpen_zeroRing_singleton_nat_iff (U : Set (Set ℕ)) :
    isZariskiOpen ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 U ↔ U = ∅ := by
  refine ⟨fun hU ↦ Set.subset_empty_iff.mp ?_, fun hU ↦ hU ▸
    (zariski_isTopSpace ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0).isOpen_empty⟩
  rw [← specCarrier_zeroRing_singleton_nat_eq_empty]
  exact (zariski_isTopSpace ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0).subset_carrier hU

/-- The empty ringed space `(∅, (· = ∅), fun _ ↦ {0}, ...)` with `identityOn {0} 0` restrictions
and zero ring operations is a locally ringed space. -/
theorem empty_scheme_isLocallyRingedSpace {α : Type u} :
    IsLocallyRingedSpace (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ identityOn {(0 : ℕ)} 0) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have htop : IsTopSpace (∅ : Set α) (fun U ↦ U = ∅) := isTopSpace_empty α
  have hzr : IsRing ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 :=
    zeroRing_singleton_nat.1
  have hpsh : IsPresheafOfRings (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ identityOn {(0 : ℕ)} 0) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨htop,
      fun _ _ _ _ _ ↦ ⟨hzr, hzr, fun _ hx ↦ by
          dsimp only at hx ⊢; rw [identityOn_of_mem hx]; exact hx,
        fun _ _ _ _ ↦ by simp, by simp, fun _ _ _ _ ↦ by simp, by simp⟩,
      rfl,
      fun _ _ _ hx ↦ identityOn_of_mem hx,
      fun _ _ _ _ _ _ _ _ _ hx ↦ by
        dsimp only at hx ⊢; rw [identityOn_of_mem hx, identityOn_of_mem hx]⟩
  have hsh : IsSheafOfRings (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ identityOn {(0 : ℕ)} 0) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨hpsh, fun _ _ _ _ s _ _ hs _ ↦ Set.mem_singleton_iff.mp hs,
      fun _ _ _ _ _ _ hmem _ ↦ ⟨0, Set.mem_singleton 0, fun i hi ↦ by
        dsimp only
        rw [identityOn_of_mem (Set.mem_singleton 0)]
        exact (Set.mem_singleton_iff.mp (hmem i hi).2).symm⟩⟩
  exact isLocallyRingedSpace_iff_forall_mem.mpr ⟨hsh, fun _ hx ↦ False.elim hx⟩

/-- For any inhabited ambient type `α`, the empty locally ringed space `(∅ : Set α, ...)` is an
affine scheme over the zero ring `{(0 : ℕ)}` (`Spec {0} = ∅`). -/
theorem empty_scheme_isAffineSchemeWith_zeroRing {α : Type u} [Nonempty α] :
    IsAffineSchemeWith ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0
      (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ identityOn {(0 : ℕ)} 0) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ ∅) (fun _ _ ↦ 0) := by
  have h0 := zeroRing_singleton_nat
  have hemp := empty_scheme_isLocallyRingedSpace (α := α)
  have hspec := spec_isLocallyRingedSpace h0
  have hS_eq := specCarrier_zeroRing_singleton_nat_eq_empty
  let a₀ : α := Classical.arbitrary α
  have hf_cont : IsContinuousMap (∅ : Set α) (fun U ↦ U = ∅)
      (specCarrier ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (isZariskiOpen ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (fun _ ↦ ∅) :=
    ⟨hemp.isTopSpace, hspec.isTopSpace, fun _ hx ↦ False.elim hx, fun _ _ ↦ by
      ext x; simp [mem_preimageIn_iff]⟩
  have hg_cont : IsContinuousMap
      (specCarrier ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (isZariskiOpen ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ a₀) :=
    ⟨hspec.isTopSpace, hemp.isTopSpace,
      fun _ hy ↦ False.elim (by rwa [hS_eq] at hy),
      fun _ _ ↦ (isZariskiOpen_zeroRing_singleton_nat_iff _).mpr <| by
        ext y; simp [mem_preimageIn_iff, hS_eq]⟩
  have hzr : IsRing ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 := h0.1
  have hf_rh : IsRingedSpaceHom
      (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ identityOn {(0 : ℕ)} 0) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (specCarrier ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (isZariskiOpen ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (sheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (sheafSpecMorphisms ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0) sheafSpecBot
      (addSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0)
      (mulSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0)
      (zeroSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (oneSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (fun _ ↦ ∅) (fun _ _ ↦ 0) := by
    refine ⟨hemp.isRingedSpace, hspec.isRingedSpace, hf_cont, hspec.isSheafOfRings,
      imSheaf_isSheaf hemp.isSheafOfRings hf_cont, hspec.isPresheafOfRings,
      imSheaf_isPresheafOfRings hemp.isPresheafOfRings hf_cont,
      fun V hV ↦ ?_, fun V₁ V₂ s hV₁ hV₂ _ _ ↦ ?_⟩
    · have hVe := (isZariskiOpen_zeroRing_singleton_nat_iff V).mp hV
      subst hVe
      rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def]
      exact ⟨sheafSpec_isRing h0 hV, hzr, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, rfl,
        fun _ _ _ _ ↦ rfl, rfl⟩
    · rw [imSheafMorphisms_def, identityOn_of_mem (Set.mem_singleton 0)]
  have hg_rh : IsRingedSpaceHom
      (specCarrier ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (isZariskiOpen ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (sheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (sheafSpecMorphisms ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0) sheafSpecBot
      (addSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0)
      (mulSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0)
      (zeroSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (oneSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
      (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ identityOn {(0 : ℕ)} 0) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ a₀) (fun _ _ ↦ sheafSpecBot) := by
    have hpre_emp : ∀ U : Set α,
        preimageIn (specCarrier ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
          (fun _ ↦ a₀) U = ∅ := fun U ↦ by
      ext y; simp [mem_preimageIn_iff, hS_eq]
    have hbot_zero : zeroSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 ∅ =
        sheafSpecBot := by funext 𝔭; simp
    have hbot_one : oneSheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 ∅ =
        sheafSpecBot := by funext 𝔭; simp
    refine ⟨hspec.isRingedSpace, hemp.isRingedSpace, hg_cont, hemp.isSheafOfRings,
      imSheaf_isSheaf hspec.isSheafOfRings hg_cont, hemp.isPresheafOfRings,
      imSheaf_isPresheafOfRings hspec.isPresheafOfRings hg_cont,
      fun U hU ↦ ?_, fun U₁ U₂ s _ _ _ _ ↦ ?_⟩
    · subst hU
      rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def, hpre_emp ∅]
      have h0_open := hspec.isTopSpace.isOpen_empty
      refine ⟨hzr, sheafSpec_isRing h0 h0_open,
        fun _ _ ↦ by rw [sheafSpec_empty]; exact Set.mem_singleton sheafSpecBot,
        fun _ _ _ _ ↦ ?_, hbot_zero.symm, fun _ _ _ _ ↦ ?_, hbot_one.symm⟩
      · funext 𝔭; simp
      · funext 𝔭; simp
    · rw [imSheafMorphisms_def, hpre_emp U₁, hpre_emp U₂]
      have hbot_mem : sheafSpecBot ∈
          sheafSpec ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 ∅ := by
        rw [sheafSpec_empty]; exact Set.mem_singleton sheafSpecBot
      rw [sheafSpecMorphisms_of_mem hbot_mem, restrictSection_empty]
  refine ⟨h0, hemp, isLocallyRingedSpaceIso_of_isRingedSpaceIso hemp hspec
    (isRingedSpaceIso_iff_exists_inv.mpr ⟨hf_rh, fun _ ↦ a₀, fun _ _ ↦ sheafSpecBot, hg_rh,
      fun _ hx ↦ False.elim hx,
      fun _ hy ↦ False.elim (by rwa [hS_eq] at hy),
      fun _ _ s hs ↦ Set.mem_singleton_iff.mp hs ▸ rfl,
      fun V hV t ht ↦ ?_⟩)⟩
  have hVe := (isZariskiOpen_zeroRing_singleton_nat_iff V).mp hV
  subst hVe
  rw [sheafSpec_empty, Set.mem_singleton_iff] at ht
  exact ht.symm

/-- The empty locally ringed space `(∅, (· = ∅), fun _ ↦ {0}, ...)` with `identityOn {0} 0`
restrictions is a scheme (`lemma empty_scheme_is_scheme`). -/
theorem empty_scheme_isSchemeIn_identityOn {α : Type u} :
    IsSchemeIn (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ identityOn {(0 : ℕ)} 0) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (Set.univ : Set ℕ) :=
  ⟨empty_scheme_isLocallyRingedSpace, fun _ hx ↦ False.elim hx⟩

/-- The empty locally ringed space with `_root_.id` restrictions is a scheme over any ring-carrier
ambient set `univ`. -/
theorem empty_scheme_isSchemeIn {α : Type u} {γ : Type w} (univ : Set γ) :
    IsSchemeIn (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ _root_.id) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) univ := by
  have htop : IsTopSpace (∅ : Set α) (fun U ↦ U = ∅) := isTopSpace_empty α
  have hzr : IsRing ({(0 : ℕ)} : Set ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 :=
    zeroRing_singleton_nat.1
  have hpsh : IsPresheafOfRings (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ _root_.id) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨htop,
      fun _ _ _ _ _ ↦ IsRingHom.id hzr,
      rfl,
      fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ _ _ _ _ _ _ ↦ rfl⟩
  have hsh : IsSheafOfRings (∅ : Set α) (fun U ↦ U = ∅) (fun _ ↦ {(0 : ℕ)})
      (fun _ _ ↦ _root_.id) 0
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨hpsh, fun _ _ _ _ _ _ _ hs _ ↦ Set.mem_singleton_iff.mp hs,
      fun _ _ _ _ _ _ hmem _ ↦ ⟨0, Set.mem_singleton 0, fun i hi ↦
        (Set.mem_singleton_iff.mp (hmem i hi).2).symm⟩⟩
  exact ⟨isLocallyRingedSpace_iff_forall_mem.mpr ⟨hsh, fun _ hx ↦ False.elim hx⟩,
    fun _ hx ↦ False.elim hx⟩

/-- Concrete non-degenerate affine scheme and scheme benchmark: `Spec ℤ` satisfies `IsSchemeIn`
inside `(Set.univ : Set ℤ)` and contains distinct prime ideals `(0)` and `(2)`. -/
theorem spec_int_isSchemeIn_univ :
    IsSchemeIn
      (specCarrier (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (isZariskiOpen (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (sheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (sheafSpecMorphisms (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1) sheafSpecBot
      (addSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0)
      (mulSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0)
      (zeroSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (oneSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (Set.univ : Set ℤ) ∧
      {(0 : ℤ)} ∈ specCarrier (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1 ∧
      {k : ℤ | (2 : ℤ) ∣ k} ∈ specCarrier (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1 ∧
      ({(0 : ℤ)} : Set ℤ) ≠ {k : ℤ | (2 : ℤ) ∣ k} := by
  have hp0 : IsPrimeIdeal (Set.univ : Set ℤ) {(0 : ℤ)} (· + ·) (· * ·) 0 1 := by
    refine ⟨isCommRing_univ ℤ, ideal_singleton_zero (isRing_univ ℤ),
      fun heq ↦ ?_, fun x y _ _ hxy ↦ ?_⟩
    · have h1 : (1 : ℤ) ∈ ({(0 : ℤ)} : Set ℤ) := heq ▸ Set.mem_univ 1
      have := Set.mem_singleton_iff.mp h1
      omega
    · simpa using mul_eq_zero.mp hxy
  have hp2 : IsPrimeIdeal (Set.univ : Set ℤ) {k : ℤ | (2 : ℤ) ∣ k} (· + ·) (· * ·) 0 1 :=
    int_basicOpen_two_constFrac_benchmark.2.2.1.1
  refine ⟨spec_isSchemeIn_univ (isCommRing_univ ℤ), hp0, hp2, fun heq ↦ ?_⟩
  have h2 : (2 : ℤ) ∈ ({(0 : ℤ)} : Set ℤ) := heq.symm ▸ ⟨1, by ring⟩
  have := Set.mem_singleton_iff.mp h2
  omega

end EmptyAndIntSchemes

end Papers.arxiv_2104_09366
