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

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Papers.arxiv_2104_09366.MathlibLocallyRingedSpaceBridge

/-!
# Canonical Mathlib `Spec` Sheaf and Forward Ringed-Space Bridge

This module builds the forward bridge from the explicit-carrier prime spectrum
`(specCarrier R, isZariskiOpen R, sheafSpec R)` of Anthony Bordg, Lawrence Paulson, and Wenda Li
(`arXiv:2104.09366v3`) to Mathlib's
`AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)`.

## Main declarations

- `mathlibSpecBase`, `mathlibSpecBase_apply`, `mathlibSpecBase_mem`,
  `isOpen_preimageIn_mathlibSpecBase`: base continuous map from Mathlib's `Spec` to
  `specCarrier R` and Zariski-open preimage compatibility.
- `localRingAtEquivStructureSheafLoc`, `localRingAtEquivStructureSheafLoc_frac`: bundled fiber
  `RingEquiv` between `localRingAtCarrier` and `StructureSheaf.Localizations`, with fraction
  evaluation.
- `nonempty_primeSpectrum_iff_zero_ne_one`: nonemptiness of `PrimeSpectrum ↥R` iff `zero ≠ one`.
- `mathlibSpecSectionOf`, `mathlibSpecSectionOf_val`, `mathlibSpecSheafHom`,
  `mathlibSpecSheafHom_of_mem`, `mathlibSpec_isRingedSpaceHom`: construction of regular sections on
  Mathlib's `Spec` structure sheaf and proof of the forward `IsRingedSpaceHom`.

## Source correspondence

- Complements Section 3 (*The Spectrum of a Ring* and *Schemes*) of `arXiv:2104.09366v3`
  (`article.tex`, `\label{sec:schemes}`, lines 745–805, 1193–1261).
-/

public section

namespace Papers.arxiv_2104_09366

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

/-! ### 1. Base point maps and structure-sheaf helpers -/

private def specTopToPrimeSpectrum {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat) :
    PrimeSpectrum A :=
  P

private lemma continuous_specTopToPrimeSpectrum {A : Type u} [_root_.CommRing A] :
    Continuous (@specTopToPrimeSpectrum A _) :=
  continuous_id

private def toCommRingCatCarrier {A : Type u} [_root_.CommRing A] (a : A) :
    CommRingCat.of A :=
  a

private lemma mem_specTop_asIdeal_iff {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat)
    (a : A) :
    toCommRingCatCarrier a ∈ P.asIdeal ↔ a ∈ (specTopToPrimeSpectrum P).asIdeal :=
  Iff.rfl

private lemma specStructureSheaf_ext {A : Type u} [_root_.CommRing A]
    {Uo : Opens (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat}
    {s₁ s₂ :
      (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).sheaf.obj.obj (op Uo)}
    (h : ∀ x : Uo, s₁.1 x = s₂.1 x) : s₁ = s₂ :=
  Subtype.ext (funext h)

private lemma localRingAt_submonoid_eq_primeCompl {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (𝔭 : ↥(specCarrier R add mul zero one))
    (P₀ : @PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
    (h𝔭 : 𝔭 = (specEquivPrimeSpectrum hR).symm P₀) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    @Eq (@Submonoid ↥R hR.toCommRing.toMonoid.toMulOneClass)
      (𝔭.2.isSubmonoid_diff.toSubmonoid hR.1)
      (@Ideal.primeCompl ↥R hR.toCommRing.toSemiring P₀.asIdeal P₀.isPrime) := by
  intro instR
  subst h𝔭
  have extSub : ∀ {A : Type u} [_root_.CommRing A] (M₁ M₂ : Submonoid A),
      (∀ x : A, x ∈ M₁ ↔ x ∈ M₂) → M₁ = M₂ := fun _ _ h ↦ SetLike.ext h
  exact @extSub ↥R instR _ _ fun x ↦ by
    have hxmem : (x.1 ∈ R ∧ x.1 ∉ ((specEquivPrimeSpectrum hR).symm P₀).1) ↔ x ∉ P₀.asIdeal := by
      rw [← mem_coe_specEquivPrimeSpectrum_symm_apply hR P₀ x]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩
    exact hxmem

private def localizationEquivStructureSheafLoc {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat) :
    Localization.AtPrime (specTopToPrimeSpectrum P).asIdeal ≃+*
      StructureSheaf.Localizations (CommRingCat.of A) P where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma localizationEquivStructureSheafLoc_mk {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat)
    (r s : A) (hs : s ∉ (specTopToPrimeSpectrum P).asIdeal) :
    localizationEquivStructureSheafLoc P
        (@Localization.mk A _ (specTopToPrimeSpectrum P).asIdeal.primeCompl r ⟨s, hs⟩) =
      (LocalizedModule.mk (toCommRingCatCarrier r)
        ⟨toCommRingCatCarrier s, (mem_specTop_asIdeal_iff P s).not.mpr hs⟩ :
        StructureSheaf.Localizations (CommRingCat.of A) P) :=
  rfl

private noncomputable def ringEquivToStructureSheafLoc {A : Type u} [instA : _root_.CommRing A]
    {X : Type u} [_root_.Ring X]
    (M₀ : Submonoid A)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat)
    (hM : M₀ = (specTopToPrimeSpectrum P).asIdeal.primeCompl)
    (e : @RingEquiv X (Localization M₀) _
      (@localizationCommRing A instA M₀).toMul _
      (@localizationCommRing A instA M₀).toAdd) :
    X ≃+* StructureSheaf.Localizations (CommRingCat.of A) P := by
  subst hM
  exact e.trans (localizationEquivStructureSheafLoc P)

private lemma ringEquivToStructureSheafLoc_mk {A : Type u} [instA : _root_.CommRing A]
    {X : Type u} [_root_.Ring X]
    (M₀ : Submonoid A)
    (Q : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat)
    (hM : M₀ = (specTopToPrimeSpectrum Q).asIdeal.primeCompl)
    (e₀ : @RingEquiv X (Localization M₀) _
      (@localizationCommRing A instA M₀).toMul _
      (@localizationCommRing A instA M₀).toAdd)
    (x : X) (a b : A) (hb₀ : b ∈ M₀)
    (hbQ : toCommRingCatCarrier b ∉ Q.asIdeal)
    (hx : e₀ x = Localization.mk a ⟨b, hb₀⟩) :
    ringEquivToStructureSheafLoc M₀ Q hM e₀ x =
      (LocalizedModule.mk (toCommRingCatCarrier a)
        ⟨toCommRingCatCarrier b, hbQ⟩ :
        StructureSheaf.Localizations (CommRingCat.of A) Q) := by
  subst hM
  dsimp only [ringEquivToStructureSheafLoc, RingEquiv.trans_apply]
  rw [hx]
  exact localizationEquivStructureSheafLoc_mk Q a b hb₀

private lemma toCommRingCatCarrier_notMem_iff {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat) (a : A) :
    toCommRingCatCarrier a ∉ P.asIdeal ↔ a ∉ (specTopToPrimeSpectrum P).asIdeal :=
  (mem_specTop_asIdeal_iff P a).not

private lemma specCarrier_cont_aux {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    @Continuous LRS.toTopCat ↥(specCarrier R add mul zero one)
      _ (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      (fun P ↦
        (specEquivPrimeSpectrum hR).symm (specTopToPrimeSpectrum P)) := by
  intro instR LRS
  let _ : TopologicalSpace ↥(specCarrier R add mul zero one) :=
    (zariski_isTopSpace R add mul zero one).toTopologicalSpace
  let _ : TopologicalSpace (PrimeSpectrum ↥R) := PrimeSpectrum.zariskiTopology
  exact (specHomeomorphPrimeSpectrum hR).continuous_invFun.comp continuous_specTopToPrimeSpectrum

/-! ### 2. Base map and fiber `RingEquiv` -/

/-- Base map from `AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)` to
`specCarrier R add mul zero one`. -/
noncomputable def mathlibSpecBase {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    (AlgebraicGeometry.Spec.locallyRingedSpaceObj (@CommRingCat.of ↥R hR.toCommRing)).toTopCat →
      Set α :=
  let _ : _root_.CommRing ↥R := hR.toCommRing
  fun P ↦ ((specEquivPrimeSpectrum hR).symm (specTopToPrimeSpectrum P)).1

/-- Evaluation of `mathlibSpecBase` on `P : Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)`. -/
@[simp]
theorem mathlibSpecBase_apply {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    mathlibSpecBase hR P =
      ((specEquivPrimeSpectrum hR).symm (P : PrimeSpectrum ↥R)).1 := by
  unfold mathlibSpecBase
  rfl

/-- Every value of `mathlibSpecBase hR` lies in `specCarrier R add mul zero one`. -/
theorem mathlibSpecBase_mem {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat) :
    mathlibSpecBase hR P ∈ specCarrier R add mul zero one :=
  let _ : _root_.CommRing ↥R := hR.toCommRing
  ((specEquivPrimeSpectrum hR).symm (specTopToPrimeSpectrum P)).2

/-- Bundled fiber `RingEquiv` between the explicit localization `localRingAtCarrier` and Mathlib's
fiber `StructureSheaf.Localizations (CommRingCat.of ↥R) P` at `P`. -/
noncomputable def localRingAtEquivStructureSheafLoc {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    @RingEquiv ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
      (StructureSheaf.Localizations (CommRingCat.of ↥R) P)
      (localRingAt_isCommRing (mathlibSpecBase_mem hR P)).toCommRing.toMul _
      (localRingAt_isCommRing (mathlibSpecBase_mem hR P)).toCommRing.toAdd _ :=
  let instR : _root_.CommRing ↥R := hR.toCommRing
  let P₀ : PrimeSpectrum ↥R := specTopToPrimeSpectrum P
  let 𝔭 := (specEquivPrimeSpectrum hR).symm P₀
  let hsub := localRingAt_submonoid_eq_primeCompl hR 𝔭 P₀ rfl
  @ringEquivToStructureSheafLoc ↥R instR
    ↥(localRingAtCarrier R 𝔭.1 add mul zero)
    (localRingAt_isCommRing 𝔭.2).1.toRing (𝔭.2.isSubmonoid_diff.toSubmonoid hR.1)
    P hsub (locRingEquivLocalization hR 𝔭.2.isSubmonoid_diff)

private lemma localRingAtEquivStructureSheafLoc_add {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)
    {x₁ x₂ x₁₂ : Set (α × α)}
    (hx₁ : x₁ ∈ localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (hx₂ : x₂ ∈ localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (hx₁₂ : x₁₂ ∈ localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (heq : x₁₂ = localRingAtAdd R (mathlibSpecBase hR P) add mul zero x₁ x₂) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    localRingAtEquivStructureSheafLoc hR P ⟨x₁₂, hx₁₂⟩ =
      localRingAtEquivStructureSheafLoc hR P ⟨x₁, hx₁⟩ +
        localRingAtEquivStructureSheafLoc hR P ⟨x₂, hx₂⟩ := by
  intro instR
  let hmem := mathlibSpecBase_mem hR P
  have hsub : (⟨x₁₂, hx₁₂⟩ : ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (localRingAt_isCommRing hmem).1.toRing.toAdd)
        ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ :=
    Subtype.ext (heq.trans ((localRingAt_isCommRing hmem).1.coe_add ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).symm)
  have helper : ∀ {A B : Type u} [_root_.Ring A] [_root_.Ring B] (e : A ≃+* B) (a b : A),
      e (a + b) = e a + e b := fun e a b ↦ map_add e a b
  exact (congrArg (localRingAtEquivStructureSheafLoc hR P) hsub).trans
    (@helper ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
      (StructureSheaf.Localizations (CommRingCat.of ↥R) P)
      (localRingAt_isCommRing hmem).1.toRing _
      (localRingAtEquivStructureSheafLoc hR P) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)

private lemma localRingAtEquivStructureSheafLoc_zero {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)
    {x₀ : Set (α × α)}
    (hx₀ : x₀ ∈ localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (heq : x₀ = localRingAtZero R (mathlibSpecBase hR P) add mul zero one) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    localRingAtEquivStructureSheafLoc hR P ⟨x₀, hx₀⟩ = 0 := by
  intro instR
  let hmem := mathlibSpecBase_mem hR P
  have hsub : (⟨x₀, hx₀⟩ : ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)) =
      @Zero.zero _ (localRingAt_isCommRing hmem).1.toRing.toZero :=
    Subtype.ext (heq.trans (localRingAt_isCommRing hmem).1.coe_zero.symm)
  have helper : ∀ {A B : Type u} [_root_.Ring A] [_root_.Ring B] (e : A ≃+* B),
      e 0 = 0 := fun e ↦ map_zero e
  exact (congrArg (localRingAtEquivStructureSheafLoc hR P) hsub).trans
    (@helper ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
      (StructureSheaf.Localizations (CommRingCat.of ↥R) P)
      (localRingAt_isCommRing hmem).1.toRing _
      (localRingAtEquivStructureSheafLoc hR P))

private lemma localRingAtEquivStructureSheafLoc_mul {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)
    {x₁ x₂ x₁₂ : Set (α × α)}
    (hx₁ : x₁ ∈ localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (hx₂ : x₂ ∈ localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (hx₁₂ : x₁₂ ∈ localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (heq : x₁₂ = localRingAtMul R (mathlibSpecBase hR P) add mul zero x₁ x₂) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    localRingAtEquivStructureSheafLoc hR P ⟨x₁₂, hx₁₂⟩ =
      localRingAtEquivStructureSheafLoc hR P ⟨x₁, hx₁⟩ *
        localRingAtEquivStructureSheafLoc hR P ⟨x₂, hx₂⟩ := by
  intro instR
  let hmem := mathlibSpecBase_mem hR P
  have hsub : (⟨x₁₂, hx₁₂⟩ : ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)) =
      @HMul.hMul _ _ _ (@instHMul _ (localRingAt_isCommRing hmem).1.toRing.toMul)
        ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ :=
    Subtype.ext (heq.trans ((localRingAt_isCommRing hmem).1.coe_mul ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).symm)
  have helper : ∀ {A B : Type u} [_root_.Ring A] [_root_.Ring B] (e : A ≃+* B) (a b : A),
      e (a * b) = e a * e b := fun e a b ↦ map_mul e a b
  exact (congrArg (localRingAtEquivStructureSheafLoc hR P) hsub).trans
    (@helper ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
      (StructureSheaf.Localizations (CommRingCat.of ↥R) P)
      (localRingAt_isCommRing hmem).1.toRing _
      (localRingAtEquivStructureSheafLoc hR P) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)

private lemma localRingAtEquivStructureSheafLoc_one {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)
    {x₁ : Set (α × α)}
    (hx₁ : x₁ ∈ localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (heq : x₁ = localRingAtOne R (mathlibSpecBase hR P) add mul zero one) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    localRingAtEquivStructureSheafLoc hR P ⟨x₁, hx₁⟩ = 1 := by
  intro instR
  let hmem := mathlibSpecBase_mem hR P
  have hsub : (⟨x₁, hx₁⟩ : ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)) =
      @One.one _ (localRingAt_isCommRing hmem).1.toRing.toOne :=
    Subtype.ext (heq.trans (localRingAt_isCommRing hmem).1.coe_one.symm)
  have helper : ∀ {A B : Type u} [_root_.Ring A] [_root_.Ring B] (e : A ≃+* B),
      e 1 = 1 := fun e ↦ map_one e
  exact (congrArg (localRingAtEquivStructureSheafLoc hR P) hsub).trans
    (@helper ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
      (StructureSheaf.Localizations (CommRingCat.of ↥R) P)
      (localRingAt_isCommRing hmem).1.toRing _
      (localRingAtEquivStructureSheafLoc hR P))

/-- Evaluation of `localRingAtEquivStructureSheafLoc` on a fraction `r / f`. -/
theorem localRingAtEquivStructureSheafLoc_frac {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)
    (r f : ↥R) (hfP : f.1 ∉ mathlibSpecBase hR P)
    (hf_mem : localRingAtFrac R (mathlibSpecBase hR P) add mul zero r.1 f.1 ∈
      localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (hf_notMem : let _ : _root_.CommRing ↥R := hR.toCommRing
      (@id (CommRingCat.of ↥R) f) ∉ P.asIdeal) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    localRingAtEquivStructureSheafLoc hR P
      ⟨localRingAtFrac R (mathlibSpecBase hR P) add mul zero r.1 f.1, hf_mem⟩ =
      (LocalizedModule.mk (@id (CommRingCat.of ↥R) r)
        ⟨@id (CommRingCat.of ↥R) f, hf_notMem⟩ :
        StructureSheaf.Localizations (CommRingCat.of ↥R) P) := by
  intro instR
  let P₀ : PrimeSpectrum ↥R := specTopToPrimeSpectrum P
  let 𝔭 := (specEquivPrimeSpectrum hR).symm P₀
  have hsub := localRingAt_submonoid_eq_primeCompl hR 𝔭 P₀ rfl
  have hmk₁ : locRingEquivLocalization hR 𝔭.2.isSubmonoid_diff
      ⟨localRingAtFrac R 𝔭.1 add mul zero r.1 f.1, hf_mem⟩ =
      @Localization.mk ↥R instR.toCommMonoid (𝔭.2.isSubmonoid_diff.toSubmonoid hR.1)
        r ⟨f, ⟨f.2, hfP⟩⟩ := by
    change locCarrierEquivLocalization hR 𝔭.2.isSubmonoid_diff
      ⟨locFrac R add mul zero (R \ 𝔭.1) r.1 f.1, hf_mem⟩ = _
    exact (locFrac_eq_iff_mk hR 𝔭.2.isSubmonoid_diff hf_mem.choose_spec.1
      hf_mem.choose_spec.2.choose_spec.1 r.2 ⟨f.2, hfP⟩).mp
      hf_mem.choose_spec.2.choose_spec.2.symm
  exact @ringEquivToStructureSheafLoc_mk ↥R instR
    ↥(localRingAtCarrier R 𝔭.1 add mul zero)
    (localRingAt_isCommRing 𝔭.2).1.toRing (𝔭.2.isSubmonoid_diff.toSubmonoid hR.1)
    P hsub (locRingEquivLocalization hR 𝔭.2.isSubmonoid_diff)
    ⟨localRingAtFrac R 𝔭.1 add mul zero r.1 f.1, hf_mem⟩ r f ⟨f.2, hfP⟩ hf_notMem hmk₁

/-- `PrimeSpectrum ↥R` is nonempty if and only if `zero ≠ one` in the carrier-set commutative ring
`R`. -/
theorem nonempty_primeSpectrum_iff_zero_ne_one {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring) ↔ zero ≠ one := by
  let _ : _root_.CommRing ↥R := hR.toCommRing
  constructor
  · rintro ⟨P⟩ h01
    have h01' : (⟨zero, hR.1.1.1⟩ : ↥R) = ⟨one, hR.1.2.1.1⟩ := Subtype.ext h01
    have hzeroMem : (⟨zero, hR.1.1.1⟩ : ↥R) ∈ P.asIdeal := P.asIdeal.zero_mem
    have honeMem : (⟨one, hR.1.2.1.1⟩ : ↥R) ∈ P.asIdeal := h01' ▸ hzeroMem
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr honeMem)
  · intro hne
    have hnt : @Nontrivial ↥R :=
      ⟨⟨⟨zero, hR.1.1.1⟩, ⟨one, hR.1.2.1.1⟩, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
    exact PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt

/-- Preimage of a Zariski open subset of `specCarrier R` under `mathlibSpecBase hR` is open in
`AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)`. -/
theorem isOpen_preimageIn_mathlibSpecBase {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) {V : Set (Set α)}
    (hV : isZariskiOpen R add mul zero one V) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    IsOpen (preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V) := by
  intro instR LRS
  have heq : preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V =
      (fun P ↦ (specEquivPrimeSpectrum hR).symm (specTopToPrimeSpectrum P)) ⁻¹'
        (Subtype.val ⁻¹' V) := by
    ext P
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.mem_univ P, h⟩⟩
  rw [heq]
  have hsubV : @IsOpen ↥(specCarrier R add mul zero one)
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      (Subtype.val ⁻¹' V) :=
    ((zariski_isTopSpace R add mul zero one).isOpen_iff_preimage
      ((zariski_isTopSpace R add mul zero one).subset_carrier hV)).mp hV
  exact @IsOpen.preimage LRS.toTopCat ↥(specCarrier R add mul zero one)
    _ (zariski_isTopSpace R add mul zero one).toTopologicalSpace
    (fun P : LRS.toTopCat ↦ (specEquivPrimeSpectrum hR).symm (specTopToPrimeSpectrum P))
    (specCarrier_cont_aux hR) (Subtype.val ⁻¹' V) hsubV

/-! ### 3. Forward sheaf and ringed-space morphism -/

/-- Section of Mathlib's `Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)` structure sheaf
induced by an explicit regular section `t ∈ sheafSpec R V`. -/
noncomputable def mathlibSpecSectionOf {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V : Set (Set α)} (hV : isZariskiOpen R add mul zero one V)
    {t : Set α → Set (α × α)} (ht : t ∈ sheafSpec R add mul zero one V) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    LRS.sheaf.obj.obj (op ⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V,
      isOpen_preimageIn_mathlibSpecBase hR hV⟩) :=
  let _ : _root_.CommRing ↥R := hR.toCommRing
  let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
  let Uo : Opens LRS.toTopCat :=
    ⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V,
      isOpen_preimageIn_mathlibSpecBase hR hV⟩
  ⟨fun x ↦ localRingAtEquivStructureSheafLoc hR x.1
      ⟨t (mathlibSpecBase hR x.1), ht.1.1 (mathlibSpecBase hR x.1) x.2.2⟩,
    fun x ↦ by
      obtain ⟨W, hWo, hWV, hxW, r, hr, f₀, hf₀, hfrac⟩ :=
        ht.2 (mathlibSpecBase hR x.1) x.2.2
      let Wo : Opens LRS.toTopCat :=
        ⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) W,
          isOpen_preimageIn_mathlibSpecBase hR hWo⟩
      have hxWo : x.1 ∈ Wo := ⟨Set.mem_univ x.1, hxW⟩
      have hWU : Wo ≤ Uo := preimageIn_mono hWV
      refine ⟨Wo, hxWo, CategoryTheory.homOfLE hWU,
        toCommRingCatCarrier ⟨r, hr⟩, toCommRingCatCarrier ⟨f₀, hf₀⟩, fun y ↦ ?_⟩
      obtain ⟨hfy, hty⟩ := hfrac (mathlibSpecBase hR y.1) y.2.2
      have hnotMem₀ : (⟨f₀, hf₀⟩ : ↥R) ∉ (specTopToPrimeSpectrum y.1).asIdeal := by
        intro hmem
        apply hfy
        change f₀ ∈ ((specEquivPrimeSpectrum hR).symm (specTopToPrimeSpectrum y.1)).1
        exact (mem_coe_specEquivPrimeSpectrum_symm_apply hR
          (specTopToPrimeSpectrum y.1) ⟨f₀, hf₀⟩).mpr hmem
      have hnotMem : (@id (CommRingCat.of ↥R) ⟨f₀, hf₀⟩) ∉ y.1.asIdeal :=
        (toCommRingCatCarrier_notMem_iff y.1 ⟨f₀, hf₀⟩).mpr hnotMem₀
      refine ⟨hnotMem, ?_⟩
      have hsub_eq : (⟨t (mathlibSpecBase hR y.1),
            ht.1.1 (mathlibSpecBase hR y.1) (hWV y.2.2)⟩ :
          ↥(localRingAtCarrier R (mathlibSpecBase hR y.1) add mul zero)) =
          ⟨localRingAtFrac R (mathlibSpecBase hR y.1) add mul zero r f₀,
            locFrac_mem_locCarrier hr ⟨hf₀, hfy⟩⟩ := Subtype.ext hty
      exact (congrArg (fun z ↦ localRingAtEquivStructureSheafLoc hR y.1 z) hsub_eq).trans
        (localRingAtEquivStructureSheafLoc_frac hR y.1 ⟨r, hr⟩ ⟨f₀, hf₀⟩ hfy
          (locFrac_mem_locCarrier hr ⟨hf₀, hfy⟩) hnotMem)⟩

/-- Pointwise evaluation of `mathlibSpecSectionOf`. -/
theorem mathlibSpecSectionOf_val {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V : Set (Set α)} (hV : isZariskiOpen R add mul zero one V)
    {t : Set α → Set (α × α)} (ht : t ∈ sheafSpec R add mul zero one V)
    (x : (⟨preimageIn (Set.univ : Set (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat) (mathlibSpecBase hR) V,
      isOpen_preimageIn_mathlibSpecBase hR hV⟩ :
      Opens (AlgebraicGeometry.Spec.locallyRingedSpaceObj
        (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)) :
    (mathlibSpecSectionOf hR hV ht).1 x =
      localRingAtEquivStructureSheafLoc hR x.1
        ⟨t (mathlibSpecBase hR x.1), ht.1.1 (mathlibSpecBase hR x.1) x.2.2⟩ := by
  unfold mathlibSpecSectionOf
  rfl

private lemma mathlibSpecSectionOf_add {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V : Set (Set α)} (hV : isZariskiOpen R add mul zero one V)
    {t₁ t₂ : Set α → Set (α × α)}
    (ht₁ : t₁ ∈ sheafSpec R add mul zero one V)
    (ht₂ : t₂ ∈ sheafSpec R add mul zero one V)
    (ht₁₂ : addSheafSpec R add mul zero V t₁ t₂ ∈ sheafSpec R add mul zero one V) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    mathlibSpecSectionOf hR hV ht₁₂ =
      mathlibSpecSectionOf hR hV ht₁ + mathlibSpecSectionOf hR hV ht₂ := by
  intro instR
  exact @specStructureSheaf_ext ↥R instR _ _ _ fun x ↦
    localRingAtEquivStructureSheafLoc_add hR x.1
      (ht₁.1.1 (mathlibSpecBase hR x.1) x.2.2) (ht₂.1.1 (mathlibSpecBase hR x.1) x.2.2)
      (ht₁₂.1.1 (mathlibSpecBase hR x.1) x.2.2) (addSheafSpec_of_mem x.2.2)

private lemma mathlibSpecSectionOf_zero {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V : Set (Set α)} (hV : isZariskiOpen R add mul zero one V)
    (h0 : zeroSheafSpec R add mul zero one V ∈ sheafSpec R add mul zero one V) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    mathlibSpecSectionOf hR hV h0 = 0 := by
  intro instR
  exact @specStructureSheaf_ext ↥R instR _ _ _ fun x ↦
    localRingAtEquivStructureSheafLoc_zero hR x.1
      (h0.1.1 (mathlibSpecBase hR x.1) x.2.2) (zeroSheafSpec_of_mem x.2.2)

private lemma mathlibSpecSectionOf_mul {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V : Set (Set α)} (hV : isZariskiOpen R add mul zero one V)
    {t₁ t₂ : Set α → Set (α × α)}
    (ht₁ : t₁ ∈ sheafSpec R add mul zero one V)
    (ht₂ : t₂ ∈ sheafSpec R add mul zero one V)
    (ht₁₂ : mulSheafSpec R add mul zero V t₁ t₂ ∈ sheafSpec R add mul zero one V) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    mathlibSpecSectionOf hR hV ht₁₂ =
      mathlibSpecSectionOf hR hV ht₁ * mathlibSpecSectionOf hR hV ht₂ := by
  intro instR
  exact @specStructureSheaf_ext ↥R instR _ _ _ fun x ↦
    localRingAtEquivStructureSheafLoc_mul hR x.1
      (ht₁.1.1 (mathlibSpecBase hR x.1) x.2.2) (ht₂.1.1 (mathlibSpecBase hR x.1) x.2.2)
      (ht₁₂.1.1 (mathlibSpecBase hR x.1) x.2.2) (mulSheafSpec_of_mem x.2.2)

private lemma mathlibSpecSectionOf_one {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V : Set (Set α)} (hV : isZariskiOpen R add mul zero one V)
    (h1 : oneSheafSpec R add mul zero one V ∈ sheafSpec R add mul zero one V) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    mathlibSpecSectionOf hR hV h1 = 1 := by
  intro instR
  exact @specStructureSheaf_ext ↥R instR _ _ _ fun x ↦
    localRingAtEquivStructureSheafLoc_one hR x.1
      (h1.1.1 (mathlibSpecBase hR x.1) x.2.2) (oneSheafSpec_of_mem x.2.2)

private lemma mathlibSpecSectionOf_res {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V₁ V₂ : Set (Set α)} (hV₁ : isZariskiOpen R add mul zero one V₁)
    (hV₂ : isZariskiOpen R add mul zero one V₂) (hsub : V₂ ⊆ V₁)
    {t : Set α → Set (α × α)} (ht : t ∈ sheafSpec R add mul zero one V₁)
    (ht₂ : sheafSpecMorphisms R add mul zero one V₁ V₂ t ∈ sheafSpec R add mul zero one V₂) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    LRS.sheaf.obj.map (CategoryTheory.homOfLE (preimageIn_mono hsub :
      (⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V₂,
        isOpen_preimageIn_mathlibSpecBase hR hV₂⟩ : Opens LRS.toTopCat) ≤
      ⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V₁,
        isOpen_preimageIn_mathlibSpecBase hR hV₁⟩)).op
      (mathlibSpecSectionOf hR hV₁ ht) = mathlibSpecSectionOf hR hV₂ ht₂ := by
  intro instR LRS
  refine @specStructureSheaf_ext ↥R instR _ _ _ fun x ↦ ?_
  have hval_eq : t (mathlibSpecBase hR x.1) =
      sheafSpecMorphisms R add mul zero one V₁ V₂ t (mathlibSpecBase hR x.1) := by
    rw [sheafSpecMorphisms_of_mem ht, restrictSection_of_mem x.2.2]
  have hsub_eq :
      (⟨t (mathlibSpecBase hR x.1), ht.1.1 (mathlibSpecBase hR x.1) (hsub x.2.2)⟩ :
        ↥(localRingAtCarrier R (mathlibSpecBase hR x.1) add mul zero)) =
      ⟨sheafSpecMorphisms R add mul zero one V₁ V₂ t (mathlibSpecBase hR x.1),
        ht₂.1.1 (mathlibSpecBase hR x.1) x.2.2⟩ :=
    Subtype.ext hval_eq
  exact congrArg (localRingAtEquivStructureSheafLoc hR x.1) hsub_eq

/-- Sheaf morphism component from `sheafSpec R` to the carrier-set sheaf of
`AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)`. -/
noncomputable def mathlibSpecSheafHom {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    Set (Set α) → (Set α → Set (α × α)) → MathlibSheafSection LRS.sheaf := by
  intro instR LRS V t
  exact @dite (MathlibSheafSection LRS.sheaf)
    (isZariskiOpen R add mul zero one V ∧ t ∈ sheafSpec R add mul zero one V)
    (Classical.propDecidable _)
    (fun h ↦
      ⟨⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V,
        isOpen_preimageIn_mathlibSpecBase hR h.1⟩,
        mathlibSpecSectionOf hR h.1 h.2⟩)
    (fun _ ↦ mathlibSheafBot LRS.sheaf)

/-- Evaluation of `mathlibSpecSheafHom` on an open set `V` and section `t ∈ sheafSpec R V`. -/
@[simp]
theorem mathlibSpecSheafHom_of_mem {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V : Set (Set α)} (hV : isZariskiOpen R add mul zero one V)
    {t : Set α → Set (α × α)} (ht : t ∈ sheafSpec R add mul zero one V) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    mathlibSpecSheafHom hR V t =
      (⟨⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V,
        isOpen_preimageIn_mathlibSpecBase hR hV⟩,
        mathlibSpecSectionOf hR hV ht⟩ : MathlibSheafSection LRS.sheaf) := by
  intro instR LRS
  have hc : isZariskiOpen R add mul zero one V ∧ t ∈ sheafSpec R add mul zero one V := ⟨hV, ht⟩
  dsimp only [mathlibSpecSheafHom]
  exact dite_eq_left_of_eq_true (eq_true hc)

/-- Forward ringed-space morphism from
`AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)` to
`(specCarrier R, isZariskiOpen R, sheafSpec R)`. -/
theorem mathlibSpec_isRingedSpaceHom {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    IsRingedSpaceHom
      (Set.univ : Set LRS.toTopCat) IsOpen
      (mathlibSheafCarrier LRS.sheaf) (mathlibSheafRes LRS.sheaf) (mathlibSheafBot LRS.sheaf)
      (mathlibSheafAdd LRS.sheaf) (mathlibSheafMul LRS.sheaf)
      (mathlibSheafZero LRS.sheaf) (mathlibSheafOne LRS.sheaf)
      (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one)
      (mathlibSpecBase hR) (mathlibSpecSheafHom hR) := by
  intro instR LRS
  have hLRS := mathlibLocallyRingedSpace_isLocallyRingedSpace LRS
  have hSpec := spec_isLocallyRingedSpace hR
  have hg_cont : IsContinuousMap (Set.univ : Set LRS.toTopCat) IsOpen
      (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one) (mathlibSpecBase hR) :=
    ⟨isTopSpace_univ LRS.toTopCat, hSpec.isTopSpace,
      fun P _ ↦ mathlibSpecBase_mem hR P,
      fun _ hV ↦ isOpen_preimageIn_mathlibSpecBase hR hV⟩
  refine ⟨hLRS.isRingedSpace, hSpec.isRingedSpace, hg_cont, hSpec.isSheafOfRings,
    imSheaf_isSheaf hLRS.isSheafOfRings hg_cont, hSpec.isPresheafOfRings,
    imSheaf_isPresheafOfRings hLRS.isPresheafOfRings hg_cont,
    fun V hV ↦ ?_, fun V₁ V₂ t hV₁ hV₂ hsub ht ↦ ?_⟩
  · let Uo : Opens LRS.toTopCat :=
      ⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V,
        isOpen_preimageIn_mathlibSpecBase hR hV⟩
    rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def]
    refine ⟨sheafSpec_isRing hR hV, mathlibSheaf_isRing LRS.sheaf Uo.2,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; change (mathlibSpecSheafHom hR V t).1.1 = Uo.1
      rw [mathlibSpecSheafHom_of_mem hR hV ht]
    · intro t₁ t₂ ht₁ ht₂
      have ht₁₂ := (sheafSpec_isRing hR hV).1.2.1 ht₁ ht₂
      change mathlibSpecSheafHom hR V (addSheafSpec R add mul zero V t₁ t₂) =
        mathlibSheafAdd LRS.sheaf Uo.1 (mathlibSpecSheafHom hR V t₁) (mathlibSpecSheafHom hR V t₂)
      rw [mathlibSpecSheafHom_of_mem hR hV ht₁₂, mathlibSpecSheafHom_of_mem hR hV ht₁,
        mathlibSpecSheafHom_of_mem hR hV ht₂, mathlibSheaf_add_eq]
      exact congrArg (fun a ↦ (⟨Uo, a⟩ : MathlibSheafSection LRS.sheaf))
        (mathlibSpecSectionOf_add hR hV ht₁ ht₂ ht₁₂)
    · have h0_mem := (sheafSpec_isRing hR hV).1.1
      change mathlibSpecSheafHom hR V (zeroSheafSpec R add mul zero one V) =
        mathlibSheafZero LRS.sheaf Uo.1
      rw [mathlibSpecSheafHom_of_mem hR hV h0_mem, mathlibSheaf_zero_eq]
      exact congrArg (fun a ↦ (⟨Uo, a⟩ : MathlibSheafSection LRS.sheaf))
        (mathlibSpecSectionOf_zero hR hV h0_mem)
    · intro t₁ t₂ ht₁ ht₂
      have ht₁₂ := (sheafSpec_isRing hR hV).2.1.2.1 ht₁ ht₂
      change mathlibSpecSheafHom hR V (mulSheafSpec R add mul zero V t₁ t₂) =
        mathlibSheafMul LRS.sheaf Uo.1 (mathlibSpecSheafHom hR V t₁) (mathlibSpecSheafHom hR V t₂)
      rw [mathlibSpecSheafHom_of_mem hR hV ht₁₂, mathlibSpecSheafHom_of_mem hR hV ht₁,
        mathlibSpecSheafHom_of_mem hR hV ht₂, mathlibSheaf_mul_eq]
      exact congrArg (fun a ↦ (⟨Uo, a⟩ : MathlibSheafSection LRS.sheaf))
        (mathlibSpecSectionOf_mul hR hV ht₁ ht₂ ht₁₂)
    · have h1_mem := (sheafSpec_isRing hR hV).2.1.1
      change mathlibSpecSheafHom hR V (oneSheafSpec R add mul zero one V) =
        mathlibSheafOne LRS.sheaf Uo.1
      rw [mathlibSpecSheafHom_of_mem hR hV h1_mem, mathlibSheaf_one_eq]
      exact congrArg (fun a ↦ (⟨Uo, a⟩ : MathlibSheafSection LRS.sheaf))
        (mathlibSpecSectionOf_one hR hV h1_mem)
  · let U₁o : Opens LRS.toTopCat :=
      ⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V₁,
        isOpen_preimageIn_mathlibSpecBase hR hV₁⟩
    let U₂o : Opens LRS.toTopCat :=
      ⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V₂,
        isOpen_preimageIn_mathlibSpecBase hR hV₂⟩
    have hU₂₁ : U₂o ≤ U₁o := preimageIn_mono hsub
    have ht₂ := hSpec.isPresheafOfRings.res_mem hV₁ hV₂ hsub ht
    rw [imSheafMorphisms_def]
    change mathlibSheafRes LRS.sheaf U₁o.1 U₂o.1 (mathlibSpecSheafHom hR V₁ t) =
      mathlibSpecSheafHom hR V₂ (sheafSpecMorphisms R add mul zero one V₁ V₂ t)
    rw [mathlibSpecSheafHom_of_mem hR hV₁ ht, mathlibSpecSheafHom_of_mem hR hV₂ ht₂,
      mathlibSheaf_res_eq LRS.sheaf hU₂₁]
    exact congrArg (fun a ↦ (⟨U₂o, a⟩ : MathlibSheafSection LRS.sheaf))
      (mathlibSpecSectionOf_res hR hV₁ hV₂ hsub ht ht₂)

end Papers.arxiv_2104_09366
