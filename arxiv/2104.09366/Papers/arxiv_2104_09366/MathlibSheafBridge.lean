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

public import Mathlib.Topology.Sheaves.CommRingCat
public import Papers.arxiv_2104_09366.PresheafAndSheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Canonical Mathlib `TopCat.Sheaf CommRingCat` Bridge

This module constructs the canonical explicit-carrier sheaf of rings associated to any Mathlib
sheaf of commutative rings `F : TopCat.Sheaf CommRingCat.{u} X` on a topological space
`X`, proves that it satisfies `IsSheafOfRings` on `(Set.univ : Set X)`, and exhibits for every open
set `U : Set X` the bundled ring isomorphism
`↥(mathlibSheafCarrier F U) ≃+* F.obj.obj (Opposite.op ⟨U, hU⟩)`.

## Main declarations

- `MathlibSheafSection`: non-dependent ambient section type
  `Sigma fun U : TopologicalSpace.Opens X ↦ (F.obj.obj (Opposite.op U) : Type u)`.
- `mathlibSheafBot`, `mathlibSheafCarrier`, `mathlibSheafRes`, `mathlibSheafAdd`,
  `mathlibSheafMul`, `mathlibSheafZero`, `mathlibSheafOne`: explicit-carrier presheaf data and
  operations induced by `F`.
- `mathlibSheaf_isRing`, `mathlibSheaf_isPresheafOfRings`, `mathlibSheaf_isSheafOfRings`: proofs
  that the carrier-set representation is a sheaf of rings on `(Set.univ : Set X)`.
- `mathlibSheafCarrierRingEquiv`: bundled ring isomorphism
  `↥(mathlibSheafCarrier F U) ≃+* F.obj.obj (op ⟨U, hU⟩)` for every open `U : Set X`.

## Source correspondence

- Complements Section 3 (*Sheaves of Rings*) of `arXiv:2104.09366v3`
  (`article.tex`, `\label{sec:schemes}`) by bridging
  `IsSheafOfRings` with Mathlib's `TopCat.Sheaf CommRingCat`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u

open CategoryTheory TopologicalSpace Opposite

/-- Ambient non-dependent section type `Σ U : Opens X, F.obj.obj (op U)` used to represent a
Mathlib sheaf `F : TopCat.Sheaf CommRingCat.{u} X` as an explicit-carrier sheaf. -/
abbrev MathlibSheafSection {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) : Type u :=
  Sigma fun U : Opens X ↦ (F.obj.obj (Opposite.op U) : Type u)

/-- Canonical default section `⟨⊥, 0⟩` over `∅` for
`F : TopCat.Sheaf CommRingCat.{u} X`. -/
noncomputable def mathlibSheafBot {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) : MathlibSheafSection F :=
  ⟨⊥, 0⟩

/-- Explicit carrier set over `U : Set X`: sections of `F` over `U`. -/
noncomputable def mathlibSheafCarrier {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (U : Set X) :
    Set (MathlibSheafSection F) :=
  {s : MathlibSheafSection F | (s.1 : Set X) = U}

/-- Explicit-carrier restriction maps induced by a Mathlib sheaf `F`. -/
noncomputable def mathlibSheafRes {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (U V : Set X)
    (s : MathlibSheafSection F) : MathlibSheafSection F :=
  @dite (MathlibSheafSection F) ((s.1 : Set X) = U ∧ V ⊆ U ∧ IsOpen V) (Classical.propDecidable _)
    (fun h ↦
      let hle : (⟨V, h.2.2⟩ : Opens X) ≤ s.1 := fun x hx ↦ by
        have hxU : x ∈ U := h.2.1 hx
        rwa [← h.1] at hxU
      ⟨⟨V, h.2.2⟩, F.obj.map (CategoryTheory.homOfLE hle).op s.2⟩)
    (fun _ ↦ mathlibSheafBot F)

/-- Explicit-carrier addition induced by a Mathlib sheaf `F`. -/
noncomputable def mathlibSheafAdd {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (U : Set X)
    (s t : MathlibSheafSection F) : MathlibSheafSection F :=
  @dite (MathlibSheafSection F) ((s.1 : Set X) = U) (Classical.propDecidable _)
    (fun hs ↦
      @dite (MathlibSheafSection F) ((t.1 : Set X) = U) (Classical.propDecidable _)
        (fun ht ↦
          let hts : t.1 = s.1 := Opens.ext (ht.trans hs.symm)
          ⟨s.1, s.2 + F.obj.map (CategoryTheory.eqToHom hts.symm).op t.2⟩)
        (fun _ ↦ mathlibSheafBot F))
    (fun _ ↦ mathlibSheafBot F)

/-- Explicit-carrier multiplication induced by a Mathlib sheaf `F`. -/
noncomputable def mathlibSheafMul {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (U : Set X)
    (s t : MathlibSheafSection F) : MathlibSheafSection F :=
  @dite (MathlibSheafSection F) ((s.1 : Set X) = U) (Classical.propDecidable _)
    (fun hs ↦
      @dite (MathlibSheafSection F) ((t.1 : Set X) = U) (Classical.propDecidable _)
        (fun ht ↦
          let hts : t.1 = s.1 := Opens.ext (ht.trans hs.symm)
          ⟨s.1, s.2 * F.obj.map (CategoryTheory.eqToHom hts.symm).op t.2⟩)
        (fun _ ↦ mathlibSheafBot F))
    (fun _ ↦ mathlibSheafBot F)

/-- Explicit-carrier additive identity over `U : Set X`. -/
noncomputable def mathlibSheafZero {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (U : Set X) :
    MathlibSheafSection F :=
  @dite (MathlibSheafSection F) (IsOpen U) (Classical.propDecidable _)
    (fun hU ↦ ⟨⟨U, hU⟩, 0⟩) (fun _ ↦ mathlibSheafBot F)

/-- Explicit-carrier multiplicative identity over `U : Set X`. -/
noncomputable def mathlibSheafOne {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (U : Set X) :
    MathlibSheafSection F :=
  @dite (MathlibSheafSection F) (IsOpen U) (Classical.propDecidable _)
    (fun hU ↦ ⟨⟨U, hU⟩, 1⟩) (fun _ ↦ mathlibSheafBot F)

/-- Membership in `mathlibSheafCarrier F U` holds iff the section's open domain is `U`. -/
@[simp, grind =]
theorem mem_mathlibSheafCarrier_iff {X : TopCat.{u}}
    {F : TopCat.Sheaf CommRingCat.{u} X} {U : Set X} {s : MathlibSheafSection F} :
    s ∈ mathlibSheafCarrier F U ↔ (s.1 : Set X) = U :=
  Iff.rfl

/-- Restricting `⟨U, a⟩` along `V ≤ U` applies `F.obj.map (homOfLE hVU).op`. -/
theorem mathlibSheaf_res_eq {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X)
    {U V : Opens X} (hVU : V ≤ U) (a : F.obj.obj (op U)) :
    mathlibSheafRes F U.1 V.1 ⟨U, a⟩ =
      ⟨V, F.obj.map (CategoryTheory.homOfLE hVU).op a⟩ := by
  classical
  have hcond : ((⟨U, a⟩ : MathlibSheafSection F).1 : Set X) = U.1 ∧ V.1 ⊆ U.1 ∧ IsOpen V.1 :=
    ⟨rfl, hVU, V.2⟩
  exact dite_eq_left_of_eq_true (eq_true hcond)

/-- Adding two sections `⟨U, a⟩` and `⟨U, b⟩` over `U.1` yields `⟨U, a + b⟩`. -/
theorem mathlibSheaf_add_eq {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X)
    {U : Opens X} (a b : F.obj.obj (op U)) :
    mathlibSheafAdd F U.1 ⟨U, a⟩ ⟨U, b⟩ = ⟨U, a + b⟩ := by
  classical
  simp [mathlibSheafAdd]

/-- Multiplying two sections `⟨U, a⟩` and `⟨U, b⟩` over `U.1` yields `⟨U, a * b⟩`. -/
theorem mathlibSheaf_mul_eq {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X)
    {U : Opens X} (a b : F.obj.obj (op U)) :
    mathlibSheafMul F U.1 ⟨U, a⟩ ⟨U, b⟩ = ⟨U, a * b⟩ := by
  classical
  simp [mathlibSheafMul]

/-- The explicit-carrier zero section over an open `U : Opens X` is `⟨U, 0⟩`. -/
theorem mathlibSheaf_zero_eq {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (U : Opens X) :
    mathlibSheafZero F U.1 = ⟨U, 0⟩ := by
  classical
  exact dite_eq_left_of_eq_true (eq_true U.2)

/-- The explicit-carrier unit section over an open `U : Opens X` is `⟨U, 1⟩`. -/
theorem mathlibSheaf_one_eq {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (U : Opens X) :
    mathlibSheafOne F U.1 = ⟨U, 1⟩ := by
  classical
  exact dite_eq_left_of_eq_true (eq_true U.2)

/-- For every open set `U : Set X`, `mathlibSheafCarrier F U` together with its explicit-carrier
operations forms a carrier-set ring `IsRing`. -/
theorem mathlibSheaf_isRing {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) {U : Set X} (hU : IsOpen U) :
    IsRing (mathlibSheafCarrier F U) (mathlibSheafAdd F U) (mathlibSheafMul F U)
      (mathlibSheafZero F U) (mathlibSheafOne F U) := by
  let Uo : Opens X := ⟨U, hU⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change (mathlibSheafZero F Uo.1).1.1 = Uo.1
    rw [mathlibSheaf_zero_eq]
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ha₁ ha₂
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    subst hU₁; subst hU₂
    change (mathlibSheafAdd F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩).1.1 = Uo.1
    rw [mathlibSheaf_add_eq]
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ⟨U₃, a₃⟩ ha₁ ha₂ ha₃
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    have hU₃ : U₃ = Uo := Opens.ext ha₃
    subst hU₁; subst hU₂; subst hU₃
    change mathlibSheafAdd F Uo.1 (mathlibSheafAdd F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) ⟨Uo, a₃⟩ =
      mathlibSheafAdd F Uo.1 ⟨Uo, a₁⟩ (mathlibSheafAdd F Uo.1 ⟨Uo, a₂⟩ ⟨Uo, a₃⟩)
    simp only [mathlibSheaf_add_eq]
    rw [add_assoc]
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ha₁ ha₂
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    subst hU₁; subst hU₂
    change mathlibSheafAdd F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩ =
      mathlibSheafAdd F Uo.1 ⟨Uo, a₂⟩ ⟨Uo, a₁⟩
    simp only [mathlibSheaf_add_eq]
    rw [add_comm]
  · rintro ⟨U₁, a₁⟩ ha₁
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    subst hU₁
    change mathlibSheafAdd F Uo.1 (mathlibSheafZero F Uo.1) ⟨Uo, a₁⟩ = ⟨Uo, a₁⟩
    rw [mathlibSheaf_zero_eq, mathlibSheaf_add_eq, zero_add]
  · rintro ⟨U₁, a₁⟩ ha₁
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    subst hU₁
    exact ⟨⟨Uo, -a₁⟩, rfl, by
      change mathlibSheafAdd F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, -a₁⟩ = mathlibSheafZero F Uo.1
      rw [mathlibSheaf_add_eq, mathlibSheaf_zero_eq, add_neg_cancel]⟩
  · change (mathlibSheafOne F Uo.1).1.1 = Uo.1
    rw [mathlibSheaf_one_eq]
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ha₁ ha₂
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    subst hU₁; subst hU₂
    change (mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩).1.1 = Uo.1
    rw [mathlibSheaf_mul_eq]
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ⟨U₃, a₃⟩ ha₁ ha₂ ha₃
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    have hU₃ : U₃ = Uo := Opens.ext ha₃
    subst hU₁; subst hU₂; subst hU₃
    change mathlibSheafMul F Uo.1 (mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) ⟨Uo, a₃⟩ =
      mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ (mathlibSheafMul F Uo.1 ⟨Uo, a₂⟩ ⟨Uo, a₃⟩)
    simp only [mathlibSheaf_mul_eq]
    rw [mul_assoc]
  · rintro ⟨U₁, a₁⟩ ha₁
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    subst hU₁
    change mathlibSheafMul F Uo.1 (mathlibSheafOne F Uo.1) ⟨Uo, a₁⟩ = ⟨Uo, a₁⟩
    rw [mathlibSheaf_one_eq, mathlibSheaf_mul_eq, one_mul]
  · rintro ⟨U₁, a₁⟩ ha₁
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    subst hU₁
    change mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ (mathlibSheafOne F Uo.1) = ⟨Uo, a₁⟩
    rw [mathlibSheaf_one_eq, mathlibSheaf_mul_eq, mul_one]
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ⟨U₃, a₃⟩ ha₁ ha₂ ha₃
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    have hU₃ : U₃ = Uo := Opens.ext ha₃
    subst hU₁; subst hU₂; subst hU₃
    change mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ (mathlibSheafAdd F Uo.1 ⟨Uo, a₂⟩ ⟨Uo, a₃⟩) =
      mathlibSheafAdd F Uo.1 (mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩)
        (mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₃⟩)
    simp only [mathlibSheaf_add_eq, mathlibSheaf_mul_eq]
    rw [mul_add]
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ⟨U₃, a₃⟩ ha₁ ha₂ ha₃
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    have hU₃ : U₃ = Uo := Opens.ext ha₃
    subst hU₁; subst hU₂; subst hU₃
    change mathlibSheafMul F Uo.1 (mathlibSheafAdd F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) ⟨Uo, a₃⟩ =
      mathlibSheafAdd F Uo.1 (mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₃⟩)
        (mathlibSheafMul F Uo.1 ⟨Uo, a₂⟩ ⟨Uo, a₃⟩)
    simp only [mathlibSheaf_add_eq, mathlibSheaf_mul_eq]
    rw [add_mul]

/-- The explicit-carrier representation of a Mathlib sheaf
`F : TopCat.Sheaf CommRingCat X` is a carrier-set presheaf of rings on
`(Set.univ : Set X)`. -/
theorem mathlibSheaf_isPresheafOfRings {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) :
    IsPresheafOfRings (Set.univ : Set X) IsOpen
      (mathlibSheafCarrier F) (mathlibSheafRes F) (mathlibSheafBot F)
      (mathlibSheafAdd F) (mathlibSheafMul F) (mathlibSheafZero F) (mathlibSheafOne F) := by
  refine ⟨isTopSpace_univ X, ?_, ?_, ?_, ?_⟩
  · intro U V hU hV hVU
    let Uo : Opens X := ⟨U, hU⟩
    let Vo : Opens X := ⟨V, hV⟩
    refine ⟨mathlibSheaf_isRing F hU, mathlibSheaf_isRing F hV, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨U₁, a₁⟩ ha₁
      have hU₁ : U₁ = Uo := Opens.ext ha₁
      subst hU₁
      change (mathlibSheafRes F Uo.1 Vo.1 ⟨Uo, a₁⟩).1.1 = Vo.1
      rw [mathlibSheaf_res_eq F hVU]
    · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ha₁ ha₂
      have hU₁ : U₁ = Uo := Opens.ext ha₁
      have hU₂ : U₂ = Uo := Opens.ext ha₂
      subst hU₁; subst hU₂
      change mathlibSheafRes F Uo.1 Vo.1 (mathlibSheafAdd F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) =
        mathlibSheafAdd F Vo.1 (mathlibSheafRes F Uo.1 Vo.1 ⟨Uo, a₁⟩)
          (mathlibSheafRes F Uo.1 Vo.1 ⟨Uo, a₂⟩)
      rw [mathlibSheaf_add_eq, mathlibSheaf_res_eq F hVU, mathlibSheaf_res_eq F hVU,
        mathlibSheaf_res_eq F hVU, mathlibSheaf_add_eq, map_add]
    · change mathlibSheafRes F Uo.1 Vo.1 (mathlibSheafZero F Uo.1) = mathlibSheafZero F Vo.1
      rw [mathlibSheaf_zero_eq, mathlibSheaf_zero_eq, mathlibSheaf_res_eq F hVU, map_zero]
    · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ha₁ ha₂
      have hU₁ : U₁ = Uo := Opens.ext ha₁
      have hU₂ : U₂ = Uo := Opens.ext ha₂
      subst hU₁; subst hU₂
      change mathlibSheafRes F Uo.1 Vo.1 (mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) =
        mathlibSheafMul F Vo.1 (mathlibSheafRes F Uo.1 Vo.1 ⟨Uo, a₁⟩)
          (mathlibSheafRes F Uo.1 Vo.1 ⟨Uo, a₂⟩)
      rw [mathlibSheaf_mul_eq, mathlibSheaf_res_eq F hVU, mathlibSheaf_res_eq F hVU,
        mathlibSheaf_res_eq F hVU, mathlibSheaf_mul_eq, map_mul]
    · change mathlibSheafRes F Uo.1 Vo.1 (mathlibSheafOne F Uo.1) = mathlibSheafOne F Vo.1
      rw [mathlibSheaf_one_eq, mathlibSheaf_one_eq, mathlibSheaf_res_eq F hVU, map_one]
  · have hsub : Subsingleton (F.obj.obj (op (⊥ : Opens X))) :=
      CommRingCat.subsingleton_of_isTerminal F.isTerminalOfEmpty
    ext ⟨U₁, a₁⟩
    simp only [mem_mathlibSheafCarrier_iff, Set.mem_singleton_iff]
    constructor
    · intro h₁
      have hU₁ : U₁ = (⊥ : Opens X) := Opens.ext h₁
      subst hU₁
      have ha₁ : a₁ = 0 := Subsingleton.elim a₁ 0
      subst ha₁
      rfl
    · intro hbot
      have hU₁ : U₁ = (⊥ : Opens X) := congrArg Sigma.fst hbot
      rw [hU₁]
      rfl
  · intro U hU ⟨U₁, a₁⟩ ha₁
    let Uo : Opens X := ⟨U, hU⟩
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    subst hU₁
    change mathlibSheafRes F Uo.1 Uo.1 ⟨Uo, a₁⟩ = ⟨Uo, a₁⟩
    rw [mathlibSheaf_res_eq F (le_refl Uo)]
    have hid : F.obj.map (CategoryTheory.homOfLE (le_refl Uo)).op a₁ = a₁ := by
      change F.obj.map (𝟙 (op Uo)) a₁ = a₁
      simp
    rw [hid]
  · intro U V W ⟨U₁, a₁⟩ hU hV hW hVU hWV ha₁
    let Uo : Opens X := ⟨U, hU⟩
    let Vo : Opens X := ⟨V, hV⟩
    let Wo : Opens X := ⟨W, hW⟩
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    subst hU₁
    have hWVo : Wo ≤ Vo := hWV
    have hVUo : Vo ≤ Uo := hVU
    change mathlibSheafRes F Uo.1 Wo.1 ⟨Uo, a₁⟩ =
      mathlibSheafRes F Vo.1 Wo.1 (mathlibSheafRes F Uo.1 Vo.1 ⟨Uo, a₁⟩)
    rw [mathlibSheaf_res_eq F (hWVo.trans hVUo), mathlibSheaf_res_eq F hVUo,
      mathlibSheaf_res_eq F hWVo]
    have hcomp : F.obj.map (CategoryTheory.homOfLE (hWVo.trans hVUo)).op a₁ =
        F.obj.map (CategoryTheory.homOfLE hWVo).op
          (F.obj.map (CategoryTheory.homOfLE hVUo).op a₁) := by
      have hhom : (CategoryTheory.homOfLE (hWVo.trans hVUo)).op =
          (CategoryTheory.homOfLE hVUo).op ≫ (CategoryTheory.homOfLE hWVo).op := rfl
      rw [hhom, F.obj.map_comp]
      rfl
    rw [hcomp]

/-- The explicit-carrier representation of a Mathlib sheaf
`F : TopCat.Sheaf CommRingCat X` satisfies `IsSheafOfRings` on `(Set.univ : Set X)`. -/
theorem mathlibSheaf_isSheafOfRings {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) :
    IsSheafOfRings (Set.univ : Set X) IsOpen
      (mathlibSheafCarrier F) (mathlibSheafRes F) (mathlibSheafBot F)
      (mathlibSheafAdd F) (mathlibSheafMul F) (mathlibSheafZero F) (mathlibSheafOne F) := by
  have hpres := mathlibSheaf_isPresheafOfRings F
  refine ⟨hpres, ?_, ?_⟩
  · intro ι U I V ⟨U₁, a₁⟩ hcov hsub hs hzero
    let Uo : Opens X := ⟨U, hcov.isOpen_subset⟩
    change U₁.1 = U at hs
    have hU₁ : U₁ = Uo := Opens.ext hs
    subst hU₁
    change ⟨Uo, a₁⟩ = mathlibSheafZero F Uo.1
    rw [mathlibSheaf_zero_eq]
    congr 1
    let Vo : ↥I → Opens X := fun i ↦ ⟨V i.1, hcov.isOpen_cover i.2⟩
    have hcover : Uo ≤ iSup Vo := by
      intro x hx
      rcases Set.mem_iUnion₂.mp (hcov.subset_biUnion hx) with ⟨i, hi, hxi⟩
      exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hxi⟩
    refine F.eq_of_locally_eq' Vo Uo
      (fun i ↦ CategoryTheory.homOfLE (show Vo i ≤ Uo from hsub i.1 i.2)) hcover a₁ 0 fun i ↦ ?_
    have hz := hzero i.1 i.2
    change mathlibSheafRes F Uo.1 (Vo i).1 ⟨Uo, a₁⟩ = mathlibSheafZero F (Vo i).1 at hz
    rw [mathlibSheaf_res_eq F (show Vo i ≤ Uo from hsub i.1 i.2), mathlibSheaf_zero_eq] at hz
    have hres_zero : F.obj.map (CategoryTheory.homOfLE (show Vo i ≤ Uo from hsub i.1 i.2)).op a₁ =
        (0 : F.obj.obj (op (Vo i))) :=
      eq_of_heq (Sigma.ext_iff.mp hz).2
    rw [hres_zero, map_zero]
  · intro ι U I V s hcov hmem hcompat
    let Uo : Opens X := ⟨U, hcov.isOpen_subset⟩
    let Vo : ↥I → Opens X := fun i ↦ ⟨V i.1, hcov.isOpen_cover i.2⟩
    have hcover : Uo ≤ iSup Vo := by
      intro x hx
      rcases Set.mem_iUnion₂.mp (hcov.subset_biUnion hx) with ⟨i, hi, hxi⟩
      exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hxi⟩
    let sf : ∀ i : ↥I, F.obj.obj (op (Vo i)) := fun i ↦
      F.obj.map (CategoryTheory.eqToHom (Opens.ext (hmem i.1 i.2).2.symm)).op (s i.1).2
    have hs_eq : ∀ i : ↥I, s i.1 = ⟨Vo i, sf i⟩ := by
      intro i
      have hVi : (s i.1).1 = Vo i := Opens.ext (hmem i.1 i.2).2
      refine Sigma.ext hVi ?_
      have hs1 : s i.1 = ⟨(s i.1).1, (s i.1).2⟩ := rfl
      have htrans : ∀ {U₁ U₂ : Opens X} (h : U₁ = U₂) (a : F.obj.obj (op U₁)),
          (⟨U₁, a⟩ : MathlibSheafSection F) =
            ⟨U₂, F.obj.map (CategoryTheory.eqToHom h.symm).op a⟩ := by
        rintro U₁ _ rfl a
        change (⟨U₁, a⟩ : MathlibSheafSection F) = ⟨U₁, F.obj.map (𝟙 (op U₁)) a⟩
        simp
      have heq := htrans hVi (s i.1).2
      exact (Sigma.ext_iff.mp heq).2
    have hsf_compat : TopCat.Presheaf.IsCompatible F.1 Vo sf := by
      intro i j
      have hc := hcompat i.1 i.2 j.1 j.2
      change mathlibSheafRes F (Vo i).1 (Vo i ⊓ Vo j).1 (s i.1) =
        mathlibSheafRes F (Vo j).1 (Vo i ⊓ Vo j).1 (s j.1) at hc
      rw [hs_eq i, hs_eq j,
        mathlibSheaf_res_eq F (show Vo i ⊓ Vo j ≤ Vo i from inf_le_left),
        mathlibSheaf_res_eq F (show Vo i ⊓ Vo j ≤ Vo j from inf_le_right)] at hc
      exact eq_of_heq (Sigma.ext_iff.mp hc).2
    obtain ⟨t, ht_spec, -⟩ := F.existsUnique_gluing' Vo Uo
      (fun i ↦ CategoryTheory.homOfLE (hmem i.1 i.2).1) hcover sf hsf_compat
    refine ⟨⟨Uo, t⟩, rfl, fun i hi ↦ ?_⟩
    change mathlibSheafRes F Uo.1 (Vo ⟨i, hi⟩).1 ⟨Uo, t⟩ = s i
    rw [mathlibSheaf_res_eq F (hmem i hi).1, ht_spec ⟨i, hi⟩, ← hs_eq ⟨i, hi⟩]

/-- Canonical ring isomorphism between the explicit-carrier ring `↥(mathlibSheafCarrier F U)` and
the Mathlib ring `F.obj.obj (op ⟨U, hU⟩)` for any open subset `U : Set X`. -/
noncomputable def mathlibSheafCarrierRingEquiv {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X)
    {U : Set X} (hU : IsOpen U) :
    @RingEquiv ↥(mathlibSheafCarrier F U) (F.obj.obj (op ⟨U, hU⟩))
      (mathlibSheaf_isRing F hU).toRing.toMul _
      (mathlibSheaf_isRing F hU).toRing.toAdd _ := by
  let _instR : _root_.Ring ↥(mathlibSheafCarrier F U) := (mathlibSheaf_isRing F hU).toRing
  classical
  let Uo : Opens X := ⟨U, hU⟩
  exact
    @RingEquiv.mk ↥(mathlibSheafCarrier F U) (F.obj.obj (op Uo))
      _instR.toMul _ _instR.toAdd _
      { toFun := fun s ↦ F.obj.map (CategoryTheory.eqToHom (Opens.ext s.2.symm)).op s.1.2
        invFun := fun a ↦ ⟨⟨Uo, a⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨U₁, a₁⟩, h₁⟩
          have hU₁ : U₁ = Uo := Opens.ext h₁
          subst hU₁
          apply Subtype.ext
          simp
        right_inv := fun a ↦ by simp }
      (by
        rintro ⟨⟨U₁, a₁⟩, h₁⟩ ⟨⟨U₂, a₂⟩, h₂⟩
        have hU₁ : U₁ = Uo := Opens.ext h₁
        have hU₂ : U₂ = Uo := Opens.ext h₂
        subst hU₁; subst hU₂
        have hmul :
            (@HMul.hMul ↥(mathlibSheafCarrier F Uo.1) ↥(mathlibSheafCarrier F Uo.1)
              ↥(mathlibSheafCarrier F Uo.1) (@instHMul _ _instR.toMul)
              ⟨⟨Uo, a₁⟩, rfl⟩ ⟨⟨Uo, a₂⟩, rfl⟩) =
              ⟨⟨Uo, a₁ * a₂⟩, rfl⟩ := by
          apply Subtype.ext
          change ((@HMul.hMul ↥(mathlibSheafCarrier F Uo.1) ↥(mathlibSheafCarrier F Uo.1)
            ↥(mathlibSheafCarrier F Uo.1) (@instHMul _ (mathlibSheaf_isRing F hU).toRing.toMul)
            ⟨⟨Uo, a₁⟩, rfl⟩ ⟨⟨Uo, a₂⟩, rfl⟩) : MathlibSheafSection F) = ⟨Uo, a₁ * a₂⟩
          rw [(mathlibSheaf_isRing F hU).coe_mul]
          exact mathlibSheaf_mul_eq F a₁ a₂
        rw [hmul]
        simp)
      (by
        rintro ⟨⟨U₁, a₁⟩, h₁⟩ ⟨⟨U₂, a₂⟩, h₂⟩
        have hU₁ : U₁ = Uo := Opens.ext h₁
        have hU₂ : U₂ = Uo := Opens.ext h₂
        subst hU₁; subst hU₂
        have hadd :
            (@HAdd.hAdd ↥(mathlibSheafCarrier F Uo.1) ↥(mathlibSheafCarrier F Uo.1)
              ↥(mathlibSheafCarrier F Uo.1) (@instHAdd _ _instR.toAdd)
              ⟨⟨Uo, a₁⟩, rfl⟩ ⟨⟨Uo, a₂⟩, rfl⟩) =
              ⟨⟨Uo, a₁ + a₂⟩, rfl⟩ := by
          apply Subtype.ext
          change ((@HAdd.hAdd ↥(mathlibSheafCarrier F Uo.1) ↥(mathlibSheafCarrier F Uo.1)
            ↥(mathlibSheafCarrier F Uo.1) (@instHAdd _ (mathlibSheaf_isRing F hU).toRing.toAdd)
            ⟨⟨Uo, a₁⟩, rfl⟩ ⟨⟨Uo, a₂⟩, rfl⟩) : MathlibSheafSection F) = ⟨Uo, a₁ + a₂⟩
          rw [(mathlibSheaf_isRing F hU).coe_add]
          exact mathlibSheaf_add_eq F a₁ a₂
        rw [hadd]
        simp)

/-- Forward evaluation of `mathlibSheafCarrierRingEquiv`. -/
@[simp, grind =]
theorem mathlibSheafCarrierRingEquiv_apply {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X)
    {U : Set X} (hU : IsOpen U) (s : ↥(mathlibSheafCarrier F U)) :
    @DFunLike.coe _ ↥(mathlibSheafCarrier F U) (fun _ ↦ F.obj.obj (op ⟨U, hU⟩))
      (@EquivLike.toFunLike _ ↥(mathlibSheafCarrier F U) (F.obj.obj (op ⟨U, hU⟩))
        (@RingEquiv.instEquivLike ↥(mathlibSheafCarrier F U) (F.obj.obj (op ⟨U, hU⟩))
          (mathlibSheaf_isRing F hU).toRing.toMul _
          (mathlibSheaf_isRing F hU).toRing.toAdd _))
      (mathlibSheafCarrierRingEquiv F hU) s =
      F.obj.map (CategoryTheory.eqToHom (Opens.ext s.2.symm)).op s.1.2 :=
  rfl

/-- Inverse evaluation of `mathlibSheafCarrierRingEquiv`. -/
@[simp]
theorem mathlibSheafCarrierRingEquiv_symm_apply {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X)
    {U : Set X} (hU : IsOpen U) (a : F.obj.obj (op ⟨U, hU⟩)) :
    ((@RingEquiv.symm ↥(mathlibSheafCarrier F U) (F.obj.obj (op ⟨U, hU⟩))
      (mathlibSheaf_isRing F hU).toRing.toMul _
      (mathlibSheaf_isRing F hU).toRing.toAdd _
      (mathlibSheafCarrierRingEquiv F hU) a : ↥(mathlibSheafCarrier F U)) :
        MathlibSheafSection F) = ⟨⟨U, hU⟩, a⟩ :=
  rfl

/-- For every open set `U : Set X`, `mathlibSheafCarrier F U` is a commutative carrier-set ring. -/
theorem mathlibSheaf_isCommRing {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) {U : Set X} (hU : IsOpen U) :
    IsCommRing (mathlibSheafCarrier F U) (mathlibSheafAdd F U) (mathlibSheafMul F U)
      (mathlibSheafZero F U) (mathlibSheafOne F U) := by
  refine ⟨mathlibSheaf_isRing F hU, ?_⟩
  let Uo : Opens X := ⟨U, hU⟩
  rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ha₁ ha₂
  have hU₁ : U₁ = Uo := Opens.ext ha₁
  have hU₂ : U₂ = Uo := Opens.ext ha₂
  subst hU₁; subst hU₂
  change mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩ = mathlibSheafMul F Uo.1 ⟨Uo, a₂⟩ ⟨Uo, a₁⟩
  simp only [mathlibSheaf_mul_eq]
  rw [mul_comm]

end Papers.arxiv_2104_09366
