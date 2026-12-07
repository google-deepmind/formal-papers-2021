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

public import Papers.arxiv_2104_09366.MathlibSpecSheafBridge

/-!
# Canonical Mathlib `Spec` Locally Ringed Space Isomorphism Bridge

This module completes the explicit locally ringed space isomorphism between
`(specCarrier R, isZariskiOpen R, sheafSpec R)` from Anthony Bordg, Lawrence Paulson, and Wenda Li
(`arXiv:2104.09366v3`) and Mathlib's `AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of
↥R)` for every carrier-set commutative ring with `zero ≠ one`, together with the empty-spectrum
characterization in the degenerate case `zero = one`.

## Main declarations

- `mathlibSpec_isLocallyRingedSpaceIso_spec`, `spec_isLocallyRingedSpaceIso_mathlibSpec`:
  bidirectional `IsLocallyRingedSpaceIso` between `(specCarrier R, isZariskiOpen R, sheafSpec R)`
  and `AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)` when `zero ≠ one`.
- `specCarrier_eq_empty_and_isEmpty_primeSpectrum_of_zero_eq_one`: when `zero = one`, both
  `specCarrier R` and `PrimeSpectrum ↥R` are empty.

## Source correspondence

- Complements Section 3 (*The Spectrum of a Ring* and *Schemes*) of `arXiv:2104.09366v3`
  (`article.tex`, `\label{sec:schemes}`, lines 1059–1261).
-/

public section

namespace Papers.arxiv_2104_09366

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

/-! ### 1. Local inverse-map and structure-sheaf helpers -/

private def specTopToPrimeSpectrum {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat) :
    PrimeSpectrum A :=
  P

private def primeSpectrumToSpecTop {A : Type u} [_root_.CommRing A]
    (P : PrimeSpectrum A) :
    (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat :=
  P

private lemma continuous_primeSpectrumToSpecTop {A : Type u} [_root_.CommRing A] :
    Continuous (@primeSpectrumToSpecTop A _) :=
  continuous_id

private def toCommRingCatCarrier {A : Type u} [_root_.CommRing A] (a : A) :
    CommRingCat.of A :=
  a

private def fromCommRingCatCarrier {A : Type u} [_root_.CommRing A]
    (a : CommRingCat.of A) : A :=
  a

private lemma mem_specTop_asIdeal_iff {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat)
    (a : A) :
    toCommRingCatCarrier a ∈ P.asIdeal ↔ a ∈ (specTopToPrimeSpectrum P).asIdeal :=
  Iff.rfl

private lemma mem_fromCommRingCatCarrier_asIdeal_iff {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat)
    (a : A) :
    a ∈ P.asIdeal ↔ fromCommRingCatCarrier a ∈ (specTopToPrimeSpectrum P).asIdeal :=
  Iff.rfl

private lemma mk_fromCommRingCatCarrier {A : Type u} [_root_.CommRing A]
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat)
    (r s : CommRingCat.of A)
    (hs₁ : toCommRingCatCarrier (fromCommRingCatCarrier s) ∉ P.asIdeal)
    (hs₂ : s ∉ P.asIdeal) :
    (LocalizedModule.mk (toCommRingCatCarrier (fromCommRingCatCarrier r))
      ⟨toCommRingCatCarrier (fromCommRingCatCarrier s), hs₁⟩ :
      StructureSheaf.Localizations (CommRingCat.of A) P) =
      LocalizedModule.mk r ⟨s, hs₂⟩ :=
  rfl

private lemma specStructureSheaf_ext {A : Type u} [_root_.CommRing A]
    {Uo : Opens (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat}
    {s₁ s₂ :
      (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).sheaf.obj.obj (op Uo)}
    (h : ∀ x : Uo, s₁.1 x = s₂.1 x) : s₁ = s₂ :=
  Subtype.ext (funext h)

private lemma specCarrier_cont_inv_aux {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    @Continuous ↥(specCarrier R add mul zero one) LRS.toTopCat
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace _
      (fun x ↦ primeSpectrumToSpecTop (specEquivPrimeSpectrum hR x)) := by
  intro instR LRS
  let _ : TopologicalSpace ↥(specCarrier R add mul zero one) :=
    (zariski_isTopSpace R add mul zero one).toTopologicalSpace
  let _ : TopologicalSpace (PrimeSpectrum ↥R) := PrimeSpectrum.zariskiTopology
  exact continuous_primeSpectrumToSpecTop.comp (specHomeomorphPrimeSpectrum hR).continuous_toFun

private lemma sigma_opens_ext' {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X)
    {U₁ U₂ : Opens X} (hU : U₁ = U₂)
    {a₁ : F.obj.obj (op U₁)} {a₂ : F.obj.obj (op U₂)}
    (ha : F.obj.map (CategoryTheory.eqToHom hU.symm).op a₁ = a₂) :
    (⟨U₁, a₁⟩ : MathlibSheafSection F) = ⟨U₂, a₂⟩ := by
  subst hU
  have hid : F.obj.map (CategoryTheory.eqToHom (rfl : U₁ = U₁)).op a₁ = a₁ := by
    change F.obj.map (𝟙 (op U₁)) a₁ = a₁
    simp
  rw [← ha, hid]

private noncomputable def localRingAtEquivStructureSheafLocSymm {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    @RingEquiv (StructureSheaf.Localizations (CommRingCat.of ↥R) P)
      ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
      _ (localRingAt_isCommRing (mathlibSpecBase_mem hR P)).toCommRing.toMul
      _ (localRingAt_isCommRing (mathlibSpecBase_mem hR P)).toCommRing.toAdd :=
  let _ : _root_.CommRing ↥R := hR.toCommRing
  @RingEquiv.symm ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero)
    (StructureSheaf.Localizations (CommRingCat.of ↥R) P)
    (localRingAt_isCommRing (mathlibSpecBase_mem hR P)).toCommRing.toMul _
    (localRingAt_isCommRing (mathlibSpecBase_mem hR P)).toCommRing.toAdd _
    (localRingAtEquivStructureSheafLoc hR P)

private lemma localRingAtEquivStructureSheafLocSymm_ops {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (P : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    (∀ x y : StructureSheaf.Localizations (CommRingCat.of ↥R) P,
      (localRingAtEquivStructureSheafLocSymm hR P (x + y)).1 =
        localRingAtAdd R (mathlibSpecBase hR P) add mul zero
          (localRingAtEquivStructureSheafLocSymm hR P x).1
          (localRingAtEquivStructureSheafLocSymm hR P y).1) ∧
    (localRingAtEquivStructureSheafLocSymm hR P 0).1 =
      localRingAtZero R (mathlibSpecBase hR P) add mul zero one ∧
    (∀ x y : StructureSheaf.Localizations (CommRingCat.of ↥R) P,
      (localRingAtEquivStructureSheafLocSymm hR P (x * y)).1 =
        localRingAtMul R (mathlibSpecBase hR P) add mul zero
          (localRingAtEquivStructureSheafLocSymm hR P x).1
          (localRingAtEquivStructureSheafLocSymm hR P y).1) ∧
    (localRingAtEquivStructureSheafLocSymm hR P 1).1 =
      localRingAtOne R (mathlibSpecBase hR P) add mul zero one := by
  intro instR
  have helper : ∀ {A B : Type u} [_root_.Ring A] [_root_.Ring B] (e : A ≃+* B),
      (∀ a b, e (a + b) = e a + e b) ∧ e 0 = 0 ∧ (∀ a b, e (a * b) = e a * e b) ∧ e 1 = 1 :=
    fun e ↦ ⟨map_add e, map_zero e, map_mul e, map_one e⟩
  let hmem := mathlibSpecBase_mem hR P
  obtain ⟨ha, hz, hm, ho⟩ := @helper (StructureSheaf.Localizations (CommRingCat.of ↥R) P)
    ↥(localRingAtCarrier R (mathlibSpecBase hR P) add mul zero) _
    (localRingAt_isCommRing hmem).1.toRing (localRingAtEquivStructureSheafLocSymm hR P)
  have hring := (localRingAt_isCommRing hmem).1
  exact ⟨fun x y ↦ (congrArg Subtype.val (ha x y)).trans (hring.coe_add _ _),
    (congrArg Subtype.val hz).trans hring.coe_zero,
    fun x y ↦ (congrArg Subtype.val (hm x y)).trans (hring.coe_mul _ _),
    (congrArg Subtype.val ho).trans hring.coe_one⟩

/-! ### 2. Inverse ringed-space morphism and isomorphism proofs -/

private noncomputable def mathlibSpecInvBase {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    Set α → LRS.toTopCat :=
  let _ : _root_.CommRing ↥R := hR.toCommRing
  let P₀ := primeSpectrumToSpecTop (Classical.choice hP₀)
  fun 𝔭 ↦
    @dite _ (𝔭 ∈ specCarrier R add mul zero one) (Classical.propDecidable _)
      (fun h𝔭 ↦ primeSpectrumToSpecTop (specEquivPrimeSpectrum hR ⟨𝔭, h𝔭⟩))
      (fun _ ↦ P₀)

private lemma mathlibSpecInvBase_of_mem {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring))
    {𝔭 : Set α} (h𝔭 : 𝔭 ∈ specCarrier R add mul zero one) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    mathlibSpecInvBase hR hP₀ 𝔭 =
      primeSpectrumToSpecTop (specEquivPrimeSpectrum hR ⟨𝔭, h𝔭⟩) :=
  dite_eq_left_of_eq_true (eq_true h𝔭)

private lemma mathlibSpecInvBase_left_inv {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    ∀ P : LRS.toTopCat, mathlibSpecInvBase hR hP₀ (mathlibSpecBase hR P) = P := by
  intro instR LRS P
  have hgP : mathlibSpecBase hR P ∈ specCarrier R add mul zero one := mathlibSpecBase_mem hR P
  rw [mathlibSpecInvBase_of_mem hR hP₀ hgP]
  have hsub : (⟨mathlibSpecBase hR P, hgP⟩ : ↥(specCarrier R add mul zero one)) =
      (specEquivPrimeSpectrum hR).symm (specTopToPrimeSpectrum P) :=
    Subtype.ext (mathlibSpecBase_apply hR P)
  have h₁ : specEquivPrimeSpectrum hR ⟨mathlibSpecBase hR P, hgP⟩ = specTopToPrimeSpectrum P := by
    rw [hsub]
    exact (specEquivPrimeSpectrum hR).apply_symm_apply (specTopToPrimeSpectrum P)
  rw [h₁]
  rfl

private lemma mathlibSpecInvBase_right_inv {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    ∀ 𝔭 ∈ specCarrier R add mul zero one,
      mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭) = 𝔭 := by
  intro 𝔭 h𝔭
  let _ : _root_.CommRing ↥R := hR.toCommRing
  rw [mathlibSpecBase_apply hR (mathlibSpecInvBase hR hP₀ 𝔭),
    mathlibSpecInvBase_of_mem hR hP₀ h𝔭]
  exact congrArg Subtype.val ((specEquivPrimeSpectrum hR).symm_apply_apply ⟨𝔭, h𝔭⟩)

private lemma mathlibSpecInvBase_isContinuous {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    IsContinuousMap (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (Set.univ : Set LRS.toTopCat) IsOpen (mathlibSpecInvBase hR hP₀) := by
  intro instR LRS
  have hSpec := spec_isLocallyRingedSpace hR
  refine ⟨hSpec.isTopSpace, isTopSpace_univ LRS.toTopCat, fun _ _ ↦ Set.mem_univ _, fun U hU ↦ ?_⟩
  have hsubOpen : @IsOpen ↥(specCarrier R add mul zero one)
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      ((fun x ↦ primeSpectrumToSpecTop (specEquivPrimeSpectrum hR x)) ⁻¹' U) :=
    @IsOpen.preimage ↥(specCarrier R add mul zero one) LRS.toTopCat
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace _
      (fun x ↦ primeSpectrumToSpecTop (specEquivPrimeSpectrum hR x))
      (specCarrier_cont_inv_aux hR) U hU
  have hW : isZariskiOpen R add mul zero one
      (Subtype.val '' ((fun x ↦ primeSpectrumToSpecTop (specEquivPrimeSpectrum hR x)) ⁻¹' U)) :=
    hSpec.isTopSpace.isOpen_toTopologicalSpace_iff.mp hsubOpen
  have heq : preimageIn (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀) U =
      Subtype.val '' ((fun x ↦ primeSpectrumToSpecTop (specEquivPrimeSpectrum hR x)) ⁻¹' U) := by
    ext 𝔭; constructor
    · rintro ⟨h𝔭, h𝔭U⟩; rw [mathlibSpecInvBase_of_mem hR hP₀ h𝔭] at h𝔭U; exact ⟨⟨𝔭, h𝔭⟩, h𝔭U, rfl⟩
    · rintro ⟨⟨𝔭, h𝔭⟩, h𝔭U, rfl⟩; refine ⟨h𝔭, ?_⟩
      rw [mathlibSpecInvBase_of_mem hR hP₀ h𝔭]; exact h𝔭U
  rwa [heq]

private noncomputable def mathlibSpecInvSheafHom {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    Set LRS.toTopCat → MathlibSheafSection LRS.sheaf → (Set α → Set (α × α)) :=
  let _ : _root_.CommRing ↥R := hR.toCommRing
  let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
  fun U s ↦
    @dite (Set α → Set (α × α)) (s.1.1 = U ∧ IsOpen U) (Classical.propDecidable _)
      (fun h ↦
        let Uo : Opens LRS.toTopCat := ⟨U, h.2⟩
        let aU : LRS.sheaf.obj.obj (op Uo) :=
          LRS.sheaf.obj.map (CategoryTheory.eqToHom (Opens.ext h.1).symm).op s.2
        fun 𝔭 ↦
          @dite (Set (α × α))
            (𝔭 ∈ preimageIn (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀) U)
            (Classical.propDecidable _)
            (fun h𝔭 ↦
              ((localRingAtEquivStructureSheafLocSymm hR (mathlibSpecInvBase hR hP₀ 𝔭))
                (aU.1 ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭.2⟩)).1)
            (fun _ ↦ ∅))
      (fun _ ↦ sheafSpecBot)

private lemma mathlibSpecInvSheafHom_apply {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring))
    (Uo : Opens (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)
    (a : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).sheaf.obj.obj (op Uo))
    (𝔭 : Set α) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a⟩ 𝔭 =
      @dite (Set (α × α))
        (𝔭 ∈ preimageIn (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀) Uo.1)
        (Classical.propDecidable _)
        (fun h𝔭 ↦
          ((localRingAtEquivStructureSheafLocSymm hR (mathlibSpecInvBase hR hP₀ 𝔭))
            (a.1 ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭.2⟩)).1)
        (fun _ ↦ ∅) := by
  intro instR
  let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
  have hcond : (⟨Uo, a⟩ : MathlibSheafSection LRS.sheaf).1.1 = Uo.1 ∧ IsOpen Uo.1 := ⟨rfl, Uo.2⟩
  have hid : LRS.sheaf.obj.map (CategoryTheory.eqToHom (rfl : Uo = Uo)).op a = a := by
    change LRS.sheaf.obj.map (𝟙 (op Uo)) a = a; simp
  dsimp only [mathlibSpecInvSheafHom]
  rw [dite_eq_left_of_eq_true (eq_true hcond), hid]

private lemma mathlibSpecInvSheafHom_mem_sheafSpec {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring))
    (Uo : Opens (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)
    (a : (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).sheaf.obj.obj (op Uo)) :
    mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a⟩ ∈
      sheafSpec R add mul zero one
        (preimageIn (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀) Uo.1) := by
  let _ : _root_.CommRing ↥R := hR.toCommRing
  let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
  let fInv := mathlibSpecInvBase hR hP₀
  let g := mathlibSpecBase hR
  let hfInv_cont := mathlibSpecInvBase_isContinuous hR hP₀
  let Vset := preimageIn (specCarrier R add mul zero one) fInv Uo.1
  refine ⟨⟨fun 𝔭 h𝔭 ↦ ?_, fun 𝔭 h𝔭 ↦ ?_⟩, fun 𝔭 h𝔭 ↦ ?_⟩
  · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo a 𝔭, dite_eq_left_of_eq_true (eq_true h𝔭)]
    have hgf : g (fInv 𝔭) = 𝔭 := mathlibSpecInvBase_right_inv hR hP₀ 𝔭 h𝔭.1
    let v : Set (α × α) :=
      ((localRingAtEquivStructureSheafLocSymm hR (fInv 𝔭)) (a.1 ⟨fInv 𝔭, h𝔭.2⟩)).1
    change v ∈ localRingAtCarrier R 𝔭 add mul zero
    rw [← hgf]
    exact ((localRingAtEquivStructureSheafLocSymm hR (fInv 𝔭)) (a.1 ⟨fInv 𝔭, h𝔭.2⟩)).2
  · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo a 𝔭, dite_eq_right_of_eq_false (eq_false h𝔭)]
  · obtain ⟨Wo, hxWo, iWU, r, f₀, hw⟩ := a.2 ⟨fInv 𝔭, h𝔭.2⟩
    let r' : ↥R := fromCommRingCatCarrier r
    let f₀' : ↥R := fromCommRingCatCarrier f₀
    let Wset := preimageIn (specCarrier R add mul zero one) fInv Wo.1
    refine ⟨Wset, hfInv_cont.isOpen_preimageIn Wo.2, preimageIn_mono iWU.le,
      ⟨h𝔭.1, hxWo⟩, r'.1, r'.2, f₀'.1, f₀'.2, fun 𝔮 h𝔮 ↦ ?_⟩
    obtain ⟨hf₀q, haq⟩ := hw ⟨fInv 𝔮, h𝔮.2⟩
    have hgf : g (fInv 𝔮) = 𝔮 := mathlibSpecInvBase_right_inv hR hP₀ 𝔮 h𝔮.1
    have hf₀'_notMem_ideal : f₀' ∉ (specTopToPrimeSpectrum (fInv 𝔮)).asIdeal :=
      (mem_fromCommRingCatCarrier_asIdeal_iff (fInv 𝔮) f₀).not.mp hf₀q
    have hf₀'_not_g : f₀'.1 ∉ g (fInv 𝔮) := by
      change f₀'.1 ∉ mathlibSpecBase hR (fInv 𝔮)
      rw [mathlibSpecBase_apply, mem_coe_specEquivPrimeSpectrum_symm_apply hR
        (fInv 𝔮 : PrimeSpectrum ↥R) f₀']
      exact hf₀'_notMem_ideal
    refine ⟨hgf ▸ hf₀'_not_g, ?_⟩
    have h𝔮V : 𝔮 ∈ Vset := preimageIn_mono iWU.le h𝔮
    rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo a 𝔮, dite_eq_left_of_eq_true (eq_true h𝔮V)]
    let tFrac : ↥(localRingAtCarrier R (g (fInv 𝔮)) add mul zero) :=
      ⟨localRingAtFrac R (g (fInv 𝔮)) add mul zero r'.1 f₀'.1,
        locFrac_mem_locCarrier r'.2 ⟨f₀'.2, hf₀'_not_g⟩⟩
    have hf₀'_notMem_cat : toCommRingCatCarrier f₀' ∉ (fInv 𝔮).asIdeal :=
      (mem_specTop_asIdeal_iff (fInv 𝔮) f₀').not.mpr hf₀'_notMem_ideal
    have hfrac_eq : localRingAtEquivStructureSheafLoc hR (fInv 𝔮) tFrac =
        (LocalizedModule.mk r ⟨f₀, hf₀q⟩ :
          StructureSheaf.Localizations (CommRingCat.of ↥R) (fInv 𝔮)) :=
      (localRingAtEquivStructureSheafLoc_frac hR (fInv 𝔮) r' f₀' hf₀'_not_g
        tFrac.2 hf₀'_notMem_cat).trans
        (mk_fromCommRingCatCarrier (fInv 𝔮) r f₀ hf₀'_notMem_cat hf₀q)
    have ha_loc : a.1 ⟨fInv 𝔮, h𝔮V.2⟩ = localRingAtEquivStructureSheafLoc hR (fInv 𝔮) tFrac :=
      (haq : a.1 ⟨fInv 𝔮, h𝔮V.2⟩ = _).trans hfrac_eq.symm
    have hval₁ : ((localRingAtEquivStructureSheafLocSymm hR (fInv 𝔮))
        (a.1 ⟨fInv 𝔮, h𝔮V.2⟩)).1 =
        ((localRingAtEquivStructureSheafLocSymm hR (fInv 𝔮))
          (localRingAtEquivStructureSheafLoc hR (fInv 𝔮) tFrac)).1 :=
      congrArg (fun z ↦ ((localRingAtEquivStructureSheafLocSymm hR (fInv 𝔮)) z).1) ha_loc
    have hval₂ : ((localRingAtEquivStructureSheafLocSymm hR (fInv 𝔮))
        (localRingAtEquivStructureSheafLoc hR (fInv 𝔮) tFrac)).1 =
        localRingAtFrac R (g (fInv 𝔮)) add mul zero r'.1 f₀'.1 :=
      congrArg Subtype.val ((localRingAtEquivStructureSheafLoc hR (fInv 𝔮)).left_inv tFrac)
    exact (hval₁.trans hval₂).trans
      (congrArg (fun I ↦ localRingAtFrac R I add mul zero r'.1 f₀'.1) hgf)

private lemma mathlibSpecInv_isRingedSpaceHom {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    IsRingedSpaceHom
      (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one)
      (Set.univ : Set LRS.toTopCat) IsOpen
      (mathlibSheafCarrier LRS.sheaf) (mathlibSheafRes LRS.sheaf) (mathlibSheafBot LRS.sheaf)
      (mathlibSheafAdd LRS.sheaf) (mathlibSheafMul LRS.sheaf)
      (mathlibSheafZero LRS.sheaf) (mathlibSheafOne LRS.sheaf)
      (mathlibSpecInvBase hR hP₀) (mathlibSpecInvSheafHom hR hP₀) := by
  intro instR LRS
  have hLRS := mathlibLocallyRingedSpace_isLocallyRingedSpace LRS
  have hSpec := spec_isLocallyRingedSpace hR
  have hfInv_cont := mathlibSpecInvBase_isContinuous hR hP₀
  refine ⟨hSpec.isRingedSpace, hLRS.isRingedSpace, hfInv_cont, hLRS.isSheafOfRings,
    imSheaf_isSheaf hSpec.isSheafOfRings hfInv_cont, hLRS.isPresheafOfRings,
    imSheaf_isPresheafOfRings hSpec.isPresheafOfRings hfInv_cont,
    fun U hU ↦ ?_, fun U₁ U₂ s hU₁ hU₂ hsub hs ↦ ?_⟩
  · let Uo : Opens LRS.toTopCat := ⟨U, hU⟩
    let Vset := preimageIn (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀) Uo.1
    have hVo : isZariskiOpen R add mul zero one Vset := hfInv_cont.isOpen_preimageIn hU
    rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def]
    refine ⟨mathlibSheaf_isRing LRS.sheaf hU, sheafSpec_isRing hR hVo, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨U', a⟩ ha
      have hU' : U' = Uo := Opens.ext ha
      subst hU'
      exact mathlibSpecInvSheafHom_mem_sheafSpec hR hP₀ Uo a
    · rintro ⟨U₁', a₁⟩ ⟨U₂', a₂⟩ ha₁ ha₂
      have h₁ : U₁' = Uo := Opens.ext ha₁
      have h₂ : U₂' = Uo := Opens.ext ha₂
      subst h₁; subst h₂
      change mathlibSpecInvSheafHom hR hP₀ Uo.1
          (mathlibSheafAdd LRS.sheaf Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) =
        addSheafSpec R add mul zero Vset
          (mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a₁⟩)
          (mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a₂⟩)
      rw [mathlibSheaf_add_eq]
      funext 𝔭
      by_cases h𝔭 : 𝔭 ∈ Vset
      · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo (a₁ + a₂) 𝔭,
          dite_eq_left_of_eq_true (eq_true h𝔭), addSheafSpec_of_mem h𝔭,
          mathlibSpecInvSheafHom_apply hR hP₀ Uo a₁ 𝔭, dite_eq_left_of_eq_true (eq_true h𝔭),
          mathlibSpecInvSheafHom_apply hR hP₀ Uo a₂ 𝔭, dite_eq_left_of_eq_true (eq_true h𝔭)]
        have hgf : mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭) = 𝔭 :=
          mathlibSpecInvBase_right_inv hR hP₀ 𝔭 h𝔭.1
        have hval :=
          (localRingAtEquivStructureSheafLocSymm_ops hR (mathlibSpecInvBase hR hP₀ 𝔭)).1
            (a₁.1 ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭.2⟩)
            (a₂.1 ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭.2⟩)
        exact hval.trans (congrArg (fun I ↦ localRingAtAdd R I add mul zero _ _) hgf)
      · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo (a₁ + a₂) 𝔭,
          dite_eq_right_of_eq_false (eq_false h𝔭), addSheafSpec_of_notMem h𝔭]
    · change mathlibSpecInvSheafHom hR hP₀ Uo.1 (mathlibSheafZero LRS.sheaf Uo.1) =
        zeroSheafSpec R add mul zero one Vset
      rw [mathlibSheaf_zero_eq]; funext 𝔭
      by_cases h𝔭 : 𝔭 ∈ Vset
      · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo 0 𝔭, dite_eq_left_of_eq_true (eq_true h𝔭),
          zeroSheafSpec_of_mem h𝔭]
        have hgf : mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭) = 𝔭 :=
          mathlibSpecInvBase_right_inv hR hP₀ 𝔭 h𝔭.1
        exact (localRingAtEquivStructureSheafLocSymm_ops hR
            (mathlibSpecInvBase hR hP₀ 𝔭)).2.1.trans
          (congrArg (fun I ↦ localRingAtZero R I add mul zero one) hgf)
      · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo 0 𝔭,
          dite_eq_right_of_eq_false (eq_false h𝔭), zeroSheafSpec_of_notMem h𝔭]
    · rintro ⟨U₁', a₁⟩ ⟨U₂', a₂⟩ ha₁ ha₂
      have h₁ : U₁' = Uo := Opens.ext ha₁
      have h₂ : U₂' = Uo := Opens.ext ha₂
      subst h₁; subst h₂
      change mathlibSpecInvSheafHom hR hP₀ Uo.1
          (mathlibSheafMul LRS.sheaf Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) =
        mulSheafSpec R add mul zero Vset
          (mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a₁⟩)
          (mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a₂⟩)
      rw [mathlibSheaf_mul_eq]; funext 𝔭
      by_cases h𝔭 : 𝔭 ∈ Vset
      · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo (a₁ * a₂) 𝔭,
          dite_eq_left_of_eq_true (eq_true h𝔭), mulSheafSpec_of_mem h𝔭,
          mathlibSpecInvSheafHom_apply hR hP₀ Uo a₁ 𝔭, dite_eq_left_of_eq_true (eq_true h𝔭),
          mathlibSpecInvSheafHom_apply hR hP₀ Uo a₂ 𝔭, dite_eq_left_of_eq_true (eq_true h𝔭)]
        have hgf : mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭) = 𝔭 :=
          mathlibSpecInvBase_right_inv hR hP₀ 𝔭 h𝔭.1
        have hval :=
          (localRingAtEquivStructureSheafLocSymm_ops hR (mathlibSpecInvBase hR hP₀ 𝔭)).2.2.1
            (a₁.1 ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭.2⟩)
            (a₂.1 ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭.2⟩)
        exact hval.trans (congrArg (fun I ↦ localRingAtMul R I add mul zero _ _) hgf)
      · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo (a₁ * a₂) 𝔭,
          dite_eq_right_of_eq_false (eq_false h𝔭), mulSheafSpec_of_notMem h𝔭]
    · change mathlibSpecInvSheafHom hR hP₀ Uo.1 (mathlibSheafOne LRS.sheaf Uo.1) =
        oneSheafSpec R add mul zero one Vset
      rw [mathlibSheaf_one_eq]; funext 𝔭
      by_cases h𝔭 : 𝔭 ∈ Vset
      · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo 1 𝔭, dite_eq_left_of_eq_true (eq_true h𝔭),
          oneSheafSpec_of_mem h𝔭]
        have hgf : mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭) = 𝔭 :=
          mathlibSpecInvBase_right_inv hR hP₀ 𝔭 h𝔭.1
        exact (localRingAtEquivStructureSheafLocSymm_ops hR
            (mathlibSpecInvBase hR hP₀ 𝔭)).2.2.2.trans
          (congrArg (fun I ↦ localRingAtOne R I add mul zero one) hgf)
      · rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo 1 𝔭,
          dite_eq_right_of_eq_false (eq_false h𝔭), oneSheafSpec_of_notMem h𝔭]
  · rcases s with ⟨U₁', a⟩
    let U₁o : Opens LRS.toTopCat := ⟨U₁, hU₁⟩
    let U₂o : Opens LRS.toTopCat := ⟨U₂, hU₂⟩
    have h₁ : U₁' = U₁o := Opens.ext hs
    subst h₁
    have hU₂₁ : U₂o ≤ U₁o := hsub
    rw [imSheafMorphisms_def]
    change sheafSpecMorphisms R add mul zero one
        (preimageIn (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀) U₁o.1)
        (preimageIn (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀) U₂o.1)
        (mathlibSpecInvSheafHom hR hP₀ U₁o.1 ⟨U₁o, a⟩) =
      mathlibSpecInvSheafHom hR hP₀ U₂o.1 (mathlibSheafRes LRS.sheaf U₁o.1 U₂o.1 ⟨U₁o, a⟩)
    rw [mathlibSheaf_res_eq LRS.sheaf hU₂₁ a,
      sheafSpecMorphisms_of_mem (mathlibSpecInvSheafHom_mem_sheafSpec hR hP₀ U₁o a)]
    funext 𝔭
    by_cases h𝔭 : 𝔭 ∈ preimageIn (specCarrier R add mul zero one)
        (mathlibSpecInvBase hR hP₀) U₂o.1
    · have h𝔭₁ := preimageIn_mono hsub h𝔭
      rw [restrictSection_of_mem h𝔭, mathlibSpecInvSheafHom_apply hR hP₀ U₁o a 𝔭,
        dite_eq_left_of_eq_true (eq_true h𝔭₁),
        mathlibSpecInvSheafHom_apply hR hP₀ U₂o
          (LRS.sheaf.obj.map (CategoryTheory.homOfLE hU₂₁).op a) 𝔭,
        dite_eq_left_of_eq_true (eq_true h𝔭)]
      rfl
    · rw [restrictSection_of_notMem h𝔭,
        mathlibSpecInvSheafHom_apply hR hP₀ U₂o
          (LRS.sheaf.obj.map (CategoryTheory.homOfLE hU₂₁).op a) 𝔭,
        dite_eq_right_of_eq_false (eq_false h𝔭)]

private lemma specSheaf_eqToHom_apply {A : Type u} [_root_.CommRing A]
    {U₁ U₂ : Opens (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).toTopCat}
    (hU : U₁ = U₂)
    (a : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).sheaf.obj.obj (op U₁))
    (x : U₂) :
    ((AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).sheaf.obj.map
      (CategoryTheory.eqToHom hU.symm).op a).1 x =
      a.1 ⟨x.1, hU.symm.le x.2⟩ := by
  subst hU
  have hid : (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).sheaf.obj.map
      (CategoryTheory.eqToHom (rfl : U₁ = U₁)).op a = a := by
    change (AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of A)).sheaf.obj.map
      (𝟙 (op U₁)) a = a
    simp
  rw [hid]
  rfl

private lemma mathlibSpec_comp_left_id_res_apply {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    {V : Set (Set α)} (hV : isZariskiOpen R add mul zero one V)
    {t : Set α → Set (α × α)} (ht : t ∈ sheafSpec R add mul zero one V)
    {Uo : Opens (AlgebraicGeometry.Spec.locallyRingedSpaceObj
      (@CommRingCat.of ↥R hR.toCommRing)).toTopCat}
    (hUo : (⟨preimageIn (Set.univ : Set (AlgebraicGeometry.Spec.locallyRingedSpaceObj
        (@CommRingCat.of ↥R hR.toCommRing)).toTopCat) (mathlibSpecBase hR) V,
        isOpen_preimageIn_mathlibSpecBase hR hV⟩ :
      Opens (AlgebraicGeometry.Spec.locallyRingedSpaceObj
        (@CommRingCat.of ↥R hR.toCommRing)).toTopCat) = Uo)
    (x : Uo) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    (LRS.sheaf.obj.map (CategoryTheory.eqToHom hUo.symm).op (mathlibSpecSectionOf hR hV ht)).1 x =
      localRingAtEquivStructureSheafLoc hR x.1
        ⟨t (mathlibSpecBase hR x.1), ht.1.1 (mathlibSpecBase hR x.1) (hUo.symm.le x.2).2⟩ := by
  intro instR LRS
  exact (specSheaf_eqToHom_apply hUo (mathlibSpecSectionOf hR hV ht) x).trans
    (mathlibSpecSectionOf_val hR hV ht ⟨x.1, hUo.symm.le x.2⟩)

private lemma mathlibSpec_comp_left_id {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    ∀ ⦃U : Set LRS.toTopCat⦄, IsOpen U → ∀ s ∈ mathlibSheafCarrier LRS.sheaf U,
      compRingedSheafHom (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀)
        (mathlibSpecSheafHom hR) (mathlibSpecInvSheafHom hR hP₀) U s = s := by
  intro instR LRS U hU s hs
  rcases s with ⟨U', a⟩
  let Uo : Opens LRS.toTopCat := ⟨U, hU⟩
  have hU' : U' = Uo := Opens.ext hs
  subst hU'
  let Vset := preimageIn (specCarrier R add mul zero one) (mathlibSpecInvBase hR hP₀) Uo.1
  have hVo : isZariskiOpen R add mul zero one Vset :=
    (mathlibSpecInvBase_isContinuous hR hP₀).isOpen_preimageIn hU
  have ht := mathlibSpecInvSheafHom_mem_sheafSpec hR hP₀ Uo a
  have hpre_eq : preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) Vset = Uo.1 := by
    ext P; constructor
    · intro h
      have hp : mathlibSpecInvBase hR hP₀ (mathlibSpecBase hR P) ∈ Uo.1 := h.2.2
      rwa [mathlibSpecInvBase_left_inv hR hP₀ P] at hp
    · intro hP
      refine ⟨Set.mem_univ P, mathlibSpecBase_mem hR P, ?_⟩
      change mathlibSpecInvBase hR hP₀ (mathlibSpecBase hR P) ∈ Uo.1
      rwa [mathlibSpecInvBase_left_inv hR hP₀ P]
  have hUo_eq : (⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) Vset,
      isOpen_preimageIn_mathlibSpecBase hR hVo⟩ : Opens LRS.toTopCat) = Uo := Opens.ext hpre_eq
  rw [compRingedSheafHom_apply]
  change mathlibSpecSheafHom hR Vset (mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a⟩) = ⟨Uo, a⟩
  rw [mathlibSpecSheafHom_of_mem hR hVo ht]
  refine sigma_opens_ext' LRS.sheaf hUo_eq (@specStructureSheaf_ext ↥R instR Uo _ _ fun x ↦ ?_)
  have hxg : mathlibSpecBase hR x.1 ∈ Vset :=
    ⟨mathlibSpecBase_mem hR x.1,
      by change mathlibSpecInvBase hR hP₀ (mathlibSpecBase hR x.1) ∈ Uo.1
         rw [mathlibSpecInvBase_left_inv hR hP₀ x.1]; exact x.2⟩
  have h1 := mathlibSpec_comp_left_id_res_apply hR hVo ht hUo_eq x
  have hval_eq : mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a⟩ (mathlibSpecBase hR x.1) =
      (localRingAtEquivStructureSheafLocSymm hR (mathlibSpecInvBase hR hP₀ (mathlibSpecBase hR x.1))
        (a.1 ⟨mathlibSpecInvBase hR hP₀ (mathlibSpecBase hR x.1), hxg.2⟩)).1 := by
    rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo a (mathlibSpecBase hR x.1),
      dite_eq_left_of_eq_true (eq_true hxg)]
  have hx_eq : (⟨mathlibSpecInvBase hR hP₀ (mathlibSpecBase hR x.1), hxg.2⟩ : ↥Uo) = x :=
    Subtype.ext (mathlibSpecInvBase_left_inv hR hP₀ x.1)
  have hc : ∀ (y₁ y₂ : ↥Uo), y₁ = y₂ →
      (localRingAtEquivStructureSheafLocSymm hR y₁.1 (a.1 y₁)).1 =
        (localRingAtEquivStructureSheafLocSymm hR y₂.1 (a.1 y₂)).1 :=
    fun {y₁ y₂} h ↦ by subst h; rfl
  have hsub_eq : (⟨mathlibSpecInvSheafHom hR hP₀ Uo.1 ⟨Uo, a⟩ (mathlibSpecBase hR x.1),
        ht.1.1 (mathlibSpecBase hR x.1) (hUo_eq.symm.le x.2).2⟩ :
      ↥(localRingAtCarrier R (mathlibSpecBase hR x.1) add mul zero)) =
      localRingAtEquivStructureSheafLocSymm hR x.1 (a.1 x) :=
    Subtype.ext (hval_eq.trans (hc ⟨mathlibSpecInvBase hR hP₀ (mathlibSpecBase hR x.1), hxg.2⟩
      x hx_eq))
  have h2 := congrArg (fun z ↦ localRingAtEquivStructureSheafLoc hR x.1 z) hsub_eq
  have hright : (localRingAtEquivStructureSheafLoc hR x.1)
      (localRingAtEquivStructureSheafLocSymm hR x.1 (a.1 x)) = a.1 x :=
    (localRingAtEquivStructureSheafLoc hR x.1).right_inv (a.1 x)
  exact (h1.trans h2).trans hright

private lemma mathlibSpec_comp_right_id {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    ∀ ⦃V : Set (Set α)⦄, isZariskiOpen R add mul zero one V →
      ∀ t ∈ sheafSpec R add mul zero one V,
        compRingedSheafHom
          (Set.univ : Set (AlgebraicGeometry.Spec.locallyRingedSpaceObj
            (@CommRingCat.of ↥R hR.toCommRing)).toTopCat)
          (mathlibSpecBase hR) (mathlibSpecInvSheafHom hR hP₀)
          (mathlibSpecSheafHom hR) V t = t := by
  let _ : _root_.CommRing ↥R := hR.toCommRing
  let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
  have hSpec := spec_isLocallyRingedSpace hR
  intro V hV t ht
  let Uo : Opens LRS.toTopCat :=
    ⟨preimageIn (Set.univ : Set LRS.toTopCat) (mathlibSpecBase hR) V,
      isOpen_preimageIn_mathlibSpecBase hR hV⟩
  have hpre_eq : preimageIn (specCarrier R add mul zero one)
      (mathlibSpecInvBase hR hP₀) Uo.1 = V := by
    ext 𝔭; constructor
    · rintro ⟨h𝔭, -, h𝔭V⟩
      have hgf := mathlibSpecInvBase_right_inv hR hP₀ 𝔭 h𝔭
      exact hgf ▸ h𝔭V
    · intro h𝔭V
      have h𝔭 := hSpec.isTopSpace.subset_carrier hV h𝔭V
      have hgf := mathlibSpecInvBase_right_inv hR hP₀ 𝔭 h𝔭
      exact ⟨h𝔭, Set.mem_univ _, show mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭) ∈ V from
        hgf.symm ▸ h𝔭V⟩
  rw [compRingedSheafHom_apply]
  change mathlibSpecInvSheafHom hR hP₀ Uo.1 (mathlibSpecSheafHom hR V t) = t
  rw [mathlibSpecSheafHom_of_mem hR hV ht]
  funext 𝔭
  by_cases h𝔭V : 𝔭 ∈ V
  · have h𝔭_pre : 𝔭 ∈ preimageIn (specCarrier R add mul zero one)
        (mathlibSpecInvBase hR hP₀) Uo.1 := hpre_eq.symm ▸ h𝔭V
    rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo (mathlibSpecSectionOf hR hV ht) 𝔭,
      dite_eq_left_of_eq_true (eq_true h𝔭_pre)]
    have hgf : mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭) = 𝔭 :=
      mathlibSpecInvBase_right_inv hR hP₀ 𝔭 (hSpec.isTopSpace.subset_carrier hV h𝔭V)
    have hmem_g : mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭) ∈ V := hgf.symm ▸ h𝔭V
    have hsec : (mathlibSpecSectionOf hR hV ht).1 ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭_pre.2⟩ =
        localRingAtEquivStructureSheafLoc hR (mathlibSpecInvBase hR hP₀ 𝔭)
          ⟨t (mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭)), ht.1.1 _ hmem_g⟩ :=
      mathlibSpecSectionOf_val hR hV ht ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭_pre.2⟩
    have hleft : localRingAtEquivStructureSheafLocSymm hR (mathlibSpecInvBase hR hP₀ 𝔭)
        (localRingAtEquivStructureSheafLoc hR (mathlibSpecInvBase hR hP₀ 𝔭)
          ⟨t (mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭)), ht.1.1 _ hmem_g⟩) =
        ⟨t (mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭)), ht.1.1 _ hmem_g⟩ :=
      (localRingAtEquivStructureSheafLoc hR (mathlibSpecInvBase hR hP₀ 𝔭)).left_inv _
    have hsymm : (localRingAtEquivStructureSheafLocSymm hR (mathlibSpecInvBase hR hP₀ 𝔭)
        ((mathlibSpecSectionOf hR hV ht).1 ⟨mathlibSpecInvBase hR hP₀ 𝔭, h𝔭_pre.2⟩)).1 =
        t (mathlibSpecBase hR (mathlibSpecInvBase hR hP₀ 𝔭)) :=
      (congrArg (fun z ↦ (localRingAtEquivStructureSheafLocSymm hR
          (mathlibSpecInvBase hR hP₀ 𝔭) z).1) hsec).trans (congrArg Subtype.val hleft)
    exact hsymm.trans (congrArg t hgf)
  · have h𝔭_pre : 𝔭 ∉ preimageIn (specCarrier R add mul zero one)
        (mathlibSpecInvBase hR hP₀) Uo.1 := by rwa [hpre_eq]
    rw [mathlibSpecInvSheafHom_apply hR hP₀ Uo (mathlibSpecSectionOf hR hV ht) 𝔭,
      dite_eq_right_of_eq_false (eq_false h𝔭_pre), ht.1.2 𝔭 h𝔭V]

/-! ### 3. Public locally ringed space isomorphisms and empty zero-ring spectrum -/

/-- Explicit `IsLocallyRingedSpaceIso` from the carrier-set representation of Mathlib's
`AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)` to
`(specCarrier R, isZariskiOpen R, sheafSpec R)` for any carrier-set commutative ring with nonempty
spectrum (`zero ≠ one`). -/
theorem mathlibSpec_isLocallyRingedSpaceIso_spec {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one)
    (hP₀ : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    IsLocallyRingedSpaceIso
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
  exact isLocallyRingedSpaceIso_of_isRingedSpaceIso hLRS hSpec
    (isRingedSpaceIso_iff_exists_inv.mpr
      ⟨mathlibSpec_isRingedSpaceHom hR,
        mathlibSpecInvBase hR hP₀, mathlibSpecInvSheafHom hR hP₀,
        mathlibSpecInv_isRingedSpaceHom hR hP₀,
        fun P _ ↦ mathlibSpecInvBase_left_inv hR hP₀ P,
        mathlibSpecInvBase_right_inv hR hP₀,
        mathlibSpec_comp_left_id hR hP₀,
        mathlibSpec_comp_right_id hR hP₀⟩)

/-- Symmetric explicit `IsLocallyRingedSpaceIso` from `(specCarrier R, isZariskiOpen R,
sheafSpec R)` to the carrier-set representation of `AlgebraicGeometry.Spec.locallyRingedSpaceObj`
whenever `zero ≠ one` in `R`. -/
theorem spec_isLocallyRingedSpaceIso_mathlibSpec {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) (hne : zero ≠ one) :
    let _ : _root_.CommRing ↥R := hR.toCommRing
    let LRS := AlgebraicGeometry.Spec.locallyRingedSpaceObj (CommRingCat.of ↥R)
    ∃ (f : Set α → LRS.toTopCat)
      (φf : Set LRS.toTopCat → MathlibSheafSection LRS.sheaf → (Set α → Set (α × α))),
      IsLocallyRingedSpaceIso
        (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
        (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
        (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
        (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one)
        (Set.univ : Set LRS.toTopCat) IsOpen
        (mathlibSheafCarrier LRS.sheaf) (mathlibSheafRes LRS.sheaf) (mathlibSheafBot LRS.sheaf)
        (mathlibSheafAdd LRS.sheaf) (mathlibSheafMul LRS.sheaf)
        (mathlibSheafZero LRS.sheaf) (mathlibSheafOne LRS.sheaf)
        f φf := by
  intro _ LRS
  have hP₀ := (nonempty_primeSpectrum_iff_zero_ne_one hR).mpr hne
  obtain ⟨f, φf, hfIso, -⟩ := (mathlibSpec_isLocallyRingedSpaceIso_spec hR hP₀).exists_symm
  exact ⟨f, φf, hfIso⟩

/-- In the degenerate zero-ring case `zero = one`, both `specCarrier R` and Mathlib's
`PrimeSpectrum ↥R` are empty. -/
theorem specCarrier_eq_empty_and_isEmpty_primeSpectrum_of_zero_eq_one {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) (h01 : zero = one) :
    specCarrier R add mul zero one = ∅ ∧
      IsEmpty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring) := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun I hI ↦ ?_,
    not_nonempty_iff.mp fun hP ↦ (nonempty_primeSpectrum_iff_zero_ne_one hR).mp hP h01⟩
  have hP : Nonempty (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring) :=
    ⟨specEquivPrimeSpectrum hR ⟨I, hI⟩⟩
  exact (nonempty_primeSpectrum_iff_zero_ne_one hR).mp hP h01

end Papers.arxiv_2104_09366
