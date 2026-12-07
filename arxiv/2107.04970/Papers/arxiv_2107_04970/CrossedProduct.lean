module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Agore, G. Militaru, "Unified products
   for Jordan algebras. Applications", arXiv:2107.04970v4, https://arxiv.org/abs/2107.04970, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107268. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Papers.arxiv_2107_04970.ExtendingStructures

/-!
# Crossed Systems, Crossed Products, and Ideal Reconstruction for Jordan Algebras

Formalization of crossed systems, crossed products, functoriality, and complement-based ideal
reconstruction for commutative Jordan algebras from the first part of Section 3 of A. L. Agore and
G. Militaru, *Unified products for Jordan algebras. Applications* (`arXiv:2107.04970v4`), proved
under standard Lean axioms:

1. **Crossed systems and crossed products**: specialization of `(E1)`–`(E8)` to trivial right
   actions (`isJordanExtendingStruct_of_rightAct_eq_zero_iff`), crossed systems `(CP1)`–`(CP5)`
   (`PreCrossedSystem`, `IsCrossedSystem`, `isCrossedSystem_iff_CP1_to_CP5`, `CrossedSystem`),
   crossed products `CrossedProd C`, canonical inclusion `CrossedProd.iA`, projection
   `CrossedProd.piV`, range ideal `CrossedProd.idealA`, and left/right functoriality along
   isomorphisms (`CrossedSystem.mapLeftEquiv`, `CrossedSystem.mapRightEquiv`).
2. **Ideal reconstruction**: bundled subalgebras for Jordan ideals (`jordanIdealSubalgebra`) and
   complement-based ideal reconstruction (`retractionExtendingDatum_rightAct_eq_zero_of_ideal`,
   `exists_crossedProd_equiv_of_ideal_compl`, `exists_crossedProd_equiv_of_ideal`), showing that
   any commutative Jordan algebra `E` containing `A` as a Jordan ideal is isomorphic via an
   `A`-stabilizing isomorphism to a crossed product over any linear complement equipped with the
   projected multiplication.

## Main declarations

- **Crossed systems & products**: `isJordanExtendingStruct_of_rightAct_eq_zero_iff`,
  `PreCrossedSystem`, `PreCrossedSystem.SatisfiesCP1`–`SatisfiesCP5`, `IsCrossedSystem`,
  `isCrossedSystem_iff_CP1_to_CP5`, `CrossedSystem`, `CrossedProd`, `CrossedProd.iA`,
  `CrossedProd.piV`, `CrossedProd.idealA`, `CrossedSystem.mapLeftEquiv`,
  `CrossedProd.mapLeftEquiv`, `CrossedSystem.mapRightEquiv`, `CrossedProd.mapRightEquiv`
- **Ideal reconstruction**: `JordanAlgOn`, `jordanIdealSubalgebra`,
  `retractionExtendingDatum_rightAct_eq_zero_of_ideal`, `exists_crossedProd_equiv_of_ideal_compl`,
  `exists_crossedProd_equiv_of_ideal`

## Source correspondence

- `main.tex` (Section 3, ``):
  - ``, `` —
    `isJordanExtendingStruct_of_rightAct_eq_zero_iff`, `PreCrossedSystem`, `IsCrossedSystem`,
    `isCrossedSystem_iff_CP1_to_CP5`, `CrossedSystem`, `CrossedProd`, `CrossedProd.idealA`
  - `` — `retractionExtendingDatum_rightAct_eq_zero_of_ideal`,
    `exists_crossedProd_equiv_of_ideal_compl`, `exists_crossedProd_equiv_of_ideal`

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan

/-! ### 1. Crossed systems and crossed products of Jordan algebras -/

section CrossedSystems

/-- When `Ω.rightAct = 0`, an extending datum `Ω` of a commutative Jordan algebra `A` through `V`
is a Jordan extending structure if and only if `Ω.mulV` is commutative and satisfies the Jordan
identity and the five crossed-system conditions `(CP1)`–`(CP5)` hold. -/
theorem isJordanExtendingStruct_of_rightAct_eq_zero_iff {k A V : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A] [AddCommGroup V] [Module k V]
    (Ω : ExtendingDatum k A V) (h0 : Ω.rightAct = 0) :
    IsJordanExtendingStruct Ω ↔
      (∀ x y : V, Ω.mulV x y = Ω.mulV y x) ∧
      (∀ x y : V, Ω.mulV (Ω.mulV (Ω.mulV x x) y) x = Ω.mulV (Ω.mulV x x) (Ω.mulV y x)) ∧
      (∀ x y : V, Ω.cocycle x y = Ω.cocycle y x) ∧
      (∀ (a : A) (x : V), a * Ω.leftAct x (a * a) = a * a * Ω.leftAct x a) ∧
      (∀ (a : A) (x : V),
        Ω.leftAct x (Ω.cocycle x x * a) + Ω.leftAct x (Ω.leftAct (Ω.mulV x x) a) =
          Ω.cocycle x x * Ω.leftAct x a + Ω.leftAct (Ω.mulV x x) (Ω.leftAct x a)) ∧
      (∀ x y : V,
        Ω.leftAct x (Ω.leftAct y (Ω.cocycle x x)) + Ω.leftAct x (Ω.cocycle (Ω.mulV x x) y) +
            Ω.cocycle (Ω.mulV (Ω.mulV x x) y) x =
          Ω.cocycle x x * Ω.cocycle x y + Ω.leftAct (Ω.mulV x x) (Ω.cocycle x y) +
            Ω.leftAct (Ω.mulV x y) (Ω.cocycle x x) + Ω.cocycle (Ω.mulV x x) (Ω.mulV x y)) ∧
      Ω.SatisfiesE8 := by
  rw [isJordanExtendingStruct_iff_E1_to_E8]
  simp only [ExtendingDatum.satisfiesE1_iff, ExtendingDatum.satisfiesE2_iff,
    CommJordan.isRightAction_iff, ExtendingDatum.satisfiesE3_def, ExtendingDatum.satisfiesE4_def,
    ExtendingDatum.satisfiesE5_def, ExtendingDatum.satisfiesE6_def,
    ExtendingDatum.satisfiesE7_def, h0, LinearMap.zero_apply, map_zero, zero_add, add_zero]
  constructor
  · rintro ⟨⟨hcoc, hcommV⟩, -, h3, h4, -, h6, h7, h8⟩
    refine ⟨hcommV, fun x y ↦ ?_, hcoc, h3, h4, h6, h8⟩
    simpa [hcommV x y] using h7 x y
  · rintro ⟨hcommV, hjordV, hcoc, h3, h4, h6, h8⟩
    refine ⟨⟨hcoc, hcommV⟩, fun _ _ ↦ trivial, h3, h4, fun _ _ ↦ trivial, h6, fun x y ↦ ?_, h8⟩
    simpa [hcommV x y] using hjordV x y

/-- Unverified bilinear datum `(▷, f)` for a crossed product of two `k`-modules `A` and `V`. -/
@[ext]
structure PreCrossedSystem (k A V : Type*) [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup V] [Module k V] where
  /-- Left action `▷ : V × A → A`. -/
  leftAct : V →ₗ[k] A →ₗ[k] A
  /-- Non-abelian cocycle `f : V × V → A`. -/
  cocycle : V →ₗ[k] V →ₗ[k] A

namespace PreCrossedSystem

section Datum
variable {k A V : Type*} [CommRing k] [AddCommGroup A] [Module k A]
  [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]

/-- Underlying extending datum `(0, ▷, f, ·_V)` associated to `P : PreCrossedSystem k A V`. -/
def toExtendingDatum (P : PreCrossedSystem k A V) : ExtendingDatum k A V :=
  ⟨0, P.leftAct, P.cocycle, LinearMap.mul k V⟩

@[simp, grind =] theorem toExtendingDatum_rightAct (P : PreCrossedSystem k A V) :
    P.toExtendingDatum.rightAct = 0 := rfl
@[simp, grind =] theorem toExtendingDatum_leftAct (P : PreCrossedSystem k A V) :
    P.toExtendingDatum.leftAct = P.leftAct := rfl
@[simp, grind =] theorem toExtendingDatum_cocycle (P : PreCrossedSystem k A V) :
    P.toExtendingDatum.cocycle = P.cocycle := rfl
@[simp, grind =] theorem toExtendingDatum_mulV (P : PreCrossedSystem k A V) (x y : V) :
    P.toExtendingDatum.mulV x y = x * y := rfl
end Datum

section AxiomsCP14

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [NonUnitalNonAssocCommRing V] [Module k V] (P : PreCrossedSystem k A V)

/-- Crossed-system axiom `(CP1)`: symmetry of `f`. -/
def SatisfiesCP1 : Prop :=
  ∀ x y : V, P.cocycle x y = P.cocycle y x

/-- Crossed-system axiom `(CP2)`: `a * (x ▷ a^2) = a^2 * (x ▷ a)`. -/
def SatisfiesCP2 : Prop :=
  ∀ (a : A) (x : V), a * P.leftAct x (a * a) = a * a * P.leftAct x a

/-- Crossed-system axiom `(CP3)`:
`x ▷ (f(x, x) * a) + x ▷ (x^2 ▷ a) = f(x, x) * (x ▷ a) + x^2 ▷ (x ▷ a)`. -/
def SatisfiesCP3 : Prop :=
  ∀ (a : A) (x : V),
    P.leftAct x (P.cocycle x x * a) + P.leftAct x (P.leftAct (x * x) a) =
      P.cocycle x x * P.leftAct x a + P.leftAct (x * x) (P.leftAct x a)

/-- Crossed-system axiom `(CP4)`:
`x ▷ (y ▷ f(x, x)) + x ▷ f(x^2, y) + f(x^2 * y, x) =
  f(x, x) * f(x, y) + x^2 ▷ f(x, y) + (x * y) ▷ f(x, x) + f(x^2, x * y)`. -/
def SatisfiesCP4 : Prop :=
  ∀ x y : V,
    P.leftAct x (P.leftAct y (P.cocycle x x)) + P.leftAct x (P.cocycle (x * x) y) +
        P.cocycle (x * x * y) x =
      P.cocycle x x * P.cocycle x y + P.leftAct (x * x) (P.cocycle x y) +
        P.leftAct (x * y) (P.cocycle x x) + P.cocycle (x * x) (x * y)

theorem satisfiesCP1_def : P.SatisfiesCP1 ↔ ∀ x y : V, P.cocycle x y = P.cocycle y x := Iff.rfl

theorem satisfiesCP2_def :
    P.SatisfiesCP2 ↔ ∀ (a : A) (x : V), a * P.leftAct x (a * a) = a * a * P.leftAct x a := Iff.rfl

theorem satisfiesCP3_def :
    P.SatisfiesCP3 ↔ ∀ (a : A) (x : V),
      P.leftAct x (P.cocycle x x * a) + P.leftAct x (P.leftAct (x * x) a) =
        P.cocycle x x * P.leftAct x a + P.leftAct (x * x) (P.leftAct x a) := Iff.rfl

theorem satisfiesCP4_def :
    P.SatisfiesCP4 ↔ ∀ x y : V,
      P.leftAct x (P.leftAct y (P.cocycle x x)) + P.leftAct x (P.cocycle (x * x) y) +
          P.cocycle (x * x * y) x =
        P.cocycle x x * P.cocycle x y + P.leftAct (x * x) (P.cocycle x y) +
          P.leftAct (x * y) (P.cocycle x x) + P.cocycle (x * x) (x * y) := Iff.rfl

end AxiomsCP14

section AxiomCP5

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
  (P : PreCrossedSystem k A V)

/-- Crossed-system axiom `(CP5)`: the polarization missing relations on `P.toExtendingDatum`. -/
def SatisfiesCP5 : Prop :=
  P.toExtendingDatum.SatisfiesE8

theorem satisfiesCP5_def : P.SatisfiesCP5 ↔ P.toExtendingDatum.SatisfiesE8 := Iff.rfl

end AxiomCP5

end PreCrossedSystem

/-- A pre-crossed system `P` is a *crossed system* if its extending datum `(0, ▷, f, ·_V)` is a
Jordan extending structure. -/
def IsCrossedSystem {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    (P : PreCrossedSystem k A V) : Prop :=
  IsJordanExtendingStruct P.toExtendingDatum

theorem isCrossedSystem_def {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    (P : PreCrossedSystem k A V) :
    IsCrossedSystem P = IsJordanExtendingStruct P.toExtendingDatum := rfl

@[simp, grind =]
theorem isCrossedSystem_iff {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    (P : PreCrossedSystem k A V) :
    IsCrossedSystem P ↔ IsJordanExtendingStruct P.toExtendingDatum := Iff.rfl

/-- Over commutative Jordan algebras `A` and `V`, a pair `(▷, f)` is a crossed system if and only if
conditions `(CP1)`–`(CP5)` hold. -/
theorem isCrossedSystem_iff_CP1_to_CP5 {k A V : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] (P : PreCrossedSystem k A V) :
    IsCrossedSystem P ↔
      P.SatisfiesCP1 ∧ P.SatisfiesCP2 ∧ P.SatisfiesCP3 ∧ P.SatisfiesCP4 ∧ P.SatisfiesCP5 := by
  rw [isCrossedSystem_iff,
    isJordanExtendingStruct_of_rightAct_eq_zero_iff P.toExtendingDatum rfl]
  simp only [PreCrossedSystem.toExtendingDatum_mulV, PreCrossedSystem.toExtendingDatum_cocycle,
    PreCrossedSystem.toExtendingDatum_leftAct]
  exact ⟨fun ⟨_, _, h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨mul_comm, jordan_eq_of_isCommJordan, h1, h2, h3, h4, h5⟩⟩

/-- Bundled crossed system `(▷, f)` of two commutative Jordan `k`-algebras `A` and `V`. -/
@[ext]
structure CrossedSystem (k A V : Type*) [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] extends PreCrossedSystem k A V where
  /-- Proof that `(0, ▷, f, ·_V)` is a Jordan extending structure. -/
  isCrossed : IsCrossedSystem toPreCrossedSystem

namespace CrossedSystem

variable {k A V : Type*} [CommRing k]
  [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
  [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
  [IsCommJordan V]

/-- Canonical `JordanExtendingStruct k A V` underlying `C : CrossedSystem k A V`. -/
def toJordanExtendingStruct (C : CrossedSystem k A V) : JordanExtendingStruct k A V where
  toDatum := C.toExtendingDatum
  isJordan := C.isCrossed

@[simp, grind =]
theorem toJordanExtendingStruct_toDatum (C : CrossedSystem k A V) :
    C.toJordanExtendingStruct.toDatum = C.toExtendingDatum := rfl

/-- Trivial crossed system `(0, 0)` corresponding to the direct product Jordan algebra `A × V`. -/
def trivial : CrossedSystem k A V where
  leftAct := 0
  cocycle := 0
  isCrossed := by
    refine ⟨fun u v ↦ UnifiedProd.ext (by simp [mul_comm]) (by simp [mul_comm]),
      fun u v ↦ UnifiedProd.ext ?_ ?_⟩
    · simp only [UnifiedProd.mul_fst, PreCrossedSystem.toExtendingDatum_leftAct,
        PreCrossedSystem.toExtendingDatum_cocycle, LinearMap.zero_apply, add_zero]
      exact jordan_eq_of_isCommJordan u.fst v.fst
    · simp only [UnifiedProd.mul_snd, PreCrossedSystem.toExtendingDatum_rightAct,
        PreCrossedSystem.toExtendingDatum_mulV, LinearMap.zero_apply, zero_add]
      exact jordan_eq_of_isCommJordan u.snd v.snd

/-- Default inhabited instance on `CrossedSystem k A V` via `CrossedSystem.trivial`. -/
instance instInhabited : Inhabited (CrossedSystem k A V) := ⟨trivial⟩

end CrossedSystem

/-- The crossed product `A #_▷^f V` of two commutative Jordan `k`-algebras associated to
`C : CrossedSystem k A V`. -/
abbrev CrossedProd {k A V : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] (C : CrossedSystem k A V) : Type _ :=
  JordanUnifiedProd C.toJordanExtendingStruct

namespace CrossedProd

variable {k A V : Type*} [CommRing k]
  [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
  [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
  [IsCommJordan V]

/-- Construct an element `(a, x)` of `CrossedProd C`. -/
def mk' {C : CrossedSystem k A V} (a : A) (x : V) : CrossedProd C :=
  JordanUnifiedProd.mk' a x

@[simp, grind =]
theorem mk'_fst {C : CrossedSystem k A V} (a : A) (x : V) :
    (mk' (C := C) a x).fst = a := rfl

@[simp, grind =]
theorem mk'_snd {C : CrossedSystem k A V} (a : A) (x : V) :
    (mk' (C := C) a x).snd = x := rfl

/-- Explicit multiplication formula `(a, x) * (b, y) = (a * b + x ▷ b + y ▷ a + f(x, y), x * y)`
on `CrossedProd C`. -/
@[simp, grind =]
theorem mk'_mul_mk' {C : CrossedSystem k A V} (a b : A) (x y : V) :
    mk' (C := C) a x * mk' b y =
      mk' (a * b + C.leftAct x b + C.leftAct y a + C.cocycle x y) (x * y) :=
  JordanUnifiedProd.ext_fst_snd rfl (by simp)

/-- Canonical injective Jordan algebra inclusion `i_A : A →ₙₐ[k] CrossedProd C` sending
`a ↦ (a, 0)`. -/
def iA (C : CrossedSystem k A V) : A →ₙₐ[k] CrossedProd C :=
  JordanUnifiedProd.iA C.toJordanExtendingStruct

@[simp, grind =]
theorem iA_fst (C : CrossedSystem k A V) (a : A) : (iA C a).fst = a := rfl

@[simp, grind =]
theorem iA_snd (C : CrossedSystem k A V) (a : A) : (iA C a).snd = 0 := rfl

/-- `CrossedProd.iA C` is injective. -/
theorem iA_injective (C : CrossedSystem k A V) : Function.Injective (iA C) :=
  JordanUnifiedProd.iA_injective

/-- Canonical surjective Jordan algebra projection `π_V : CrossedProd C →ₙₐ[k] V` sending
`(a, x) ↦ x`. -/
def piV (C : CrossedSystem k A V) : CrossedProd C →ₙₐ[k] V where
  toFun u := u.snd
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' u v := by simp

@[simp, grind =]
theorem piV_apply (C : CrossedSystem k A V) (u : CrossedProd C) :
    piV C u = u.snd := rfl

/-- `CrossedProd.piV C` is surjective. -/
theorem piV_surjective (C : CrossedSystem k A V) : Function.Surjective (piV C) :=
  fun x ↦ ⟨mk' 0 x, rfl⟩

/-- Exactness of `0 → A → CrossedProd C → V → 0`: `piV C u = 0 ↔ u ∈ Set.range (iA C)`. -/
theorem piV_eq_zero_iff (C : CrossedSystem k A V) (u : CrossedProd C) :
    piV C u = 0 ↔ u ∈ Set.range (iA C) := by
  constructor
  · intro h
    exact ⟨u.fst, JordanUnifiedProd.ext_fst_snd rfl h.symm⟩
  · rintro ⟨a, rfl⟩
    rfl

/-- The embedded copy `A × {0}` is a bundled Jordan ideal of `CrossedProd C`. -/
def idealA (C : CrossedSystem k A V) : JordanIdeal k (CrossedProd C) :=
  ⟨LinearMap.range (iA C : A →ₗ[k] CrossedProd C),
    isJordanIdeal_iff.mpr fun u _ ⟨a, ha⟩ ↦ by
      subst ha
      exact ⟨u.fst * a + C.leftAct u.snd a,
        JordanUnifiedProd.ext_fst_snd (by simp) (by simp)⟩⟩

@[simp, grind =]
theorem mem_idealA_iff (C : CrossedSystem k A V) (u : CrossedProd C) :
    u ∈ idealA C ↔ u.snd = 0 := by
  change u ∈ Set.range (iA C) ↔ u.snd = 0
  exact (piV_eq_zero_iff C u).symm

end CrossedProd

section MapEquiv

variable {k A A' V V' : Type*} [CommRing k]
  [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
  [NonUnitalNonAssocCommRing A'] [Module k A'] [IsCommJordan A']
  [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
  [IsCommJordan V]
  [NonUnitalNonAssocCommRing V'] [Module k V'] [SMulCommClass k V' V'] [IsScalarTower k V' V']
  [IsCommJordan V']

/-- Pull back a crossed system `C : CrossedSystem k A V` along a Jordan algebra isomorphism
`e : A' ≃ₙₐ[k] A`. -/
def CrossedSystem.mapLeftEquiv (C : CrossedSystem k A V) (e : A' ≃ₙₐ[k] A) :
    CrossedSystem k A' V where
  leftAct :=
    { toFun := fun x ↦
        e.symm.toLinearEquiv.toLinearMap.comp ((C.leftAct x).comp e.toLinearEquiv.toLinearMap)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  cocycle :=
    { toFun := fun x ↦ e.symm.toLinearEquiv.toLinearMap.comp (C.cocycle x)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  isCrossed := by
    let ψ : UnifiedProd
        (PreCrossedSystem.mk
          { toFun := fun x ↦ e.symm.toLinearEquiv.toLinearMap.comp
              ((C.leftAct x).comp e.toLinearEquiv.toLinearMap)
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
            map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
          { toFun := fun x ↦ e.symm.toLinearEquiv.toLinearMap.comp (C.cocycle x)
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
            map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }).toExtendingDatum →
        UnifiedProd C.toExtendingDatum := fun u ↦ ⟨e u.fst, u.snd⟩
    have hψ_inj : Function.Injective ψ := fun u v h ↦
      UnifiedProd.ext (e.injective (congrArg (UnifiedProd.fst (Ω := C.toExtendingDatum)) h))
        (congrArg (UnifiedProd.snd (Ω := C.toExtendingDatum)) h)
    have hψ_mul : ∀ u v, ψ (u * v) = ψ u * ψ v := fun u v ↦
      UnifiedProd.ext (by simp [ψ, map_add, map_mul]) (by simp [ψ])
    exact ⟨fun u v ↦ hψ_inj (by rw [hψ_mul, hψ_mul, C.isCrossed.1]),
      fun u v ↦ hψ_inj (by simp only [hψ_mul]; exact C.isCrossed.2 (ψ u) (ψ v))⟩

@[simp, grind =]
theorem CrossedSystem.mapLeftEquiv_leftAct (C : CrossedSystem k A V) (e : A' ≃ₙₐ[k] A)
    (x : V) (a' : A') : (C.mapLeftEquiv e).leftAct x a' = e.symm (C.leftAct x (e a')) := rfl

@[simp, grind =]
theorem CrossedSystem.mapLeftEquiv_cocycle (C : CrossedSystem k A V) (e : A' ≃ₙₐ[k] A)
    (x y : V) : (C.mapLeftEquiv e).cocycle x y = e.symm (C.cocycle x y) := rfl

/-- Canonical Jordan algebra isomorphism `CrossedProd (C.mapLeftEquiv e) ≃ₙₐ[k] CrossedProd C`
sending `(a', x) ↦ (e a', x)`. -/
def CrossedProd.mapLeftEquiv (C : CrossedSystem k A V) (e : A' ≃ₙₐ[k] A) :
    CrossedProd (C.mapLeftEquiv e) ≃ₙₐ[k] CrossedProd C where
  toFun u := mk' (e u.fst) u.snd
  invFun w := mk' (e.symm w.fst) w.snd
  left_inv u := JordanUnifiedProd.ext_fst_snd (e.symm_apply_apply u.fst) rfl
  right_inv w := JordanUnifiedProd.ext_fst_snd (e.apply_symm_apply w.fst) rfl
  map_mul' u v := JordanUnifiedProd.ext_fst_snd
    (by
      change e (u * v).fst = (mk' (C := C) (e u.fst) u.snd * mk' (e v.fst) v.snd).fst
      simp [JordanUnifiedProd.mul_fst, map_add, map_mul])
    (by
      change (u * v).snd = (mk' (C := C) (e u.fst) u.snd * mk' (e v.fst) v.snd).snd
      simp [JordanUnifiedProd.mul_snd])
  map_add' u v := JordanUnifiedProd.ext_fst_snd (map_add e u.fst v.fst) rfl
  map_smul' r u := JordanUnifiedProd.ext_fst_snd (map_smul e r u.fst) rfl

@[simp, grind =]
theorem CrossedProd.mapLeftEquiv_fst (C : CrossedSystem k A V) (e : A' ≃ₙₐ[k] A)
    (u : CrossedProd (C.mapLeftEquiv e)) : (mapLeftEquiv C e u).fst = e u.fst := rfl

@[simp, grind =]
theorem CrossedProd.mapLeftEquiv_snd (C : CrossedSystem k A V) (e : A' ≃ₙₐ[k] A)
    (u : CrossedProd (C.mapLeftEquiv e)) : (mapLeftEquiv C e u).snd = u.snd := rfl

/-- Push forward a crossed system `C : CrossedSystem k A V` along a Jordan algebra isomorphism
`e : V ≃ₙₐ[k] V'`. -/
def CrossedSystem.mapRightEquiv (C : CrossedSystem k A V) (e : V ≃ₙₐ[k] V') :
    CrossedSystem k A V' where
  leftAct := C.leftAct.comp e.symm.toLinearEquiv.toLinearMap
  cocycle :=
    { toFun := fun x' ↦
        (C.cocycle (e.symm x')).comp e.symm.toLinearEquiv.toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  isCrossed := by
    let ψ : UnifiedProd
        (PreCrossedSystem.mk (C.leftAct.comp e.symm.toLinearEquiv.toLinearMap)
          { toFun := fun x' ↦ (C.cocycle (e.symm x')).comp e.symm.toLinearEquiv.toLinearMap
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
            map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }).toExtendingDatum →
        UnifiedProd C.toExtendingDatum := fun u ↦ ⟨u.fst, e.symm u.snd⟩
    have hψ_inj : Function.Injective ψ := fun u v h ↦
      UnifiedProd.ext (congrArg (UnifiedProd.fst (Ω := C.toExtendingDatum)) h)
        (e.symm.injective (congrArg (UnifiedProd.snd (Ω := C.toExtendingDatum)) h))
    have hψ_mul : ∀ u v, ψ (u * v) = ψ u * ψ v := fun u v ↦
      UnifiedProd.ext (by simp [ψ]) (by simp [ψ, map_mul])
    exact ⟨fun u v ↦ hψ_inj (by rw [hψ_mul, hψ_mul, C.isCrossed.1]),
      fun u v ↦ hψ_inj (by simp only [hψ_mul]; exact C.isCrossed.2 (ψ u) (ψ v))⟩

@[simp, grind =]
theorem CrossedSystem.mapRightEquiv_leftAct (C : CrossedSystem k A V) (e : V ≃ₙₐ[k] V')
    (x' : V') (a : A) : (C.mapRightEquiv e).leftAct x' a = C.leftAct (e.symm x') a := rfl

@[simp, grind =]
theorem CrossedSystem.mapRightEquiv_cocycle (C : CrossedSystem k A V) (e : V ≃ₙₐ[k] V')
    (x' y' : V') : (C.mapRightEquiv e).cocycle x' y' = C.cocycle (e.symm x') (e.symm y') := rfl

/-- Canonical `A`-stabilizing Jordan algebra isomorphism
`CrossedProd C ≃ₙₐ[k] CrossedProd (C.mapRightEquiv e)` sending `(a, x) ↦ (a, e x)`. -/
def CrossedProd.mapRightEquiv (C : CrossedSystem k A V) (e : V ≃ₙₐ[k] V') :
    CrossedProd C ≃ₙₐ[k] CrossedProd (C.mapRightEquiv e) where
  toFun u := mk' u.fst (e u.snd)
  invFun w := mk' w.fst (e.symm w.snd)
  left_inv u := JordanUnifiedProd.ext_fst_snd rfl (e.symm_apply_apply u.snd)
  right_inv w := JordanUnifiedProd.ext_fst_snd rfl (e.apply_symm_apply w.snd)
  map_mul' u v := JordanUnifiedProd.ext_fst_snd
    (by
      change (u * v).fst = (mk' (C := C.mapRightEquiv e) u.fst (e u.snd) * mk' v.fst (e v.snd)).fst
      simp [JordanUnifiedProd.mul_fst])
    (by
      change e (u * v).snd =
        (mk' (C := C.mapRightEquiv e) u.fst (e u.snd) * mk' v.fst (e v.snd)).snd
      simp [JordanUnifiedProd.mul_snd, map_mul])
  map_add' u v := JordanUnifiedProd.ext_fst_snd rfl (map_add e u.snd v.snd)
  map_smul' r u := JordanUnifiedProd.ext_fst_snd rfl (map_smul e r u.snd)

@[simp, grind =]
theorem CrossedProd.mapRightEquiv_iA (C : CrossedSystem k A V) (e : V ≃ₙₐ[k] V') (a : A) :
    mapRightEquiv C e (iA C a) = iA (C.mapRightEquiv e) a :=
  JordanUnifiedProd.ext_fst_snd rfl (map_zero e)

end MapEquiv

end CrossedSystems

/-! ### 2. Ideal reconstruction via crossed products -/

section IdealReconstruction

/-- A commutative Jordan `k`-algebra structure defined directly on an ambient `k`-module `W`. -/
@[ext]
structure JordanAlgOn (k W : Type*) [CommRing k] [AddCommGroup W] [Module k W] where
  /-- Bilinear multiplication on `W`. -/
  mul : W →ₗ[k] W →ₗ[k] W
  /-- Commutativity of `mul`. -/
  mul_comm' : ∀ x y : W, mul x y = mul y x
  /-- Jordan identity on `mul`. -/
  jordan' : ∀ x y : W, mul (mul (mul x x) y) x = mul (mul x x) (mul y x)

namespace JordanAlgOn

variable {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W]

/-- Carrier type equipping `W` with the commutative Jordan algebra structure
`s : JordanAlgOn k W`. -/
@[ext]
structure Carrier (s : JordanAlgOn k W) where
  /-- Underlying `LinearMap.BilinAlg s.mul` element. -/
  toBilin : LinearMap.BilinAlg s.mul

namespace Carrier

variable {s : JordanAlgOn k W}

/-- Underlying vector in `W`. -/
def val (x : s.Carrier) : W := x.toBilin.val

/-- Bijection with `LinearMap.BilinAlg s.mul`. -/
def equivBilin : s.Carrier ≃ LinearMap.BilinAlg s.mul :=
  ⟨toBilin, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group instance on `s.Carrier`. -/
instance instAddCommGroup : AddCommGroup s.Carrier := equivBilin.addCommGroup
/-- `Module k` instance on `s.Carrier`. -/
instance instModule : Module k s.Carrier := (equivBilin.addEquiv).module k
/-- Multiplication on `s.Carrier`. -/
instance instMul : Mul s.Carrier := ⟨fun x y ↦ ⟨x.toBilin * y.toBilin⟩⟩
/-- Inhabited instance on `s.Carrier`. -/
instance instInhabited : Inhabited s.Carrier := ⟨0⟩

@[simp, grind =] theorem zero_val : (0 : s.Carrier).val = 0 := rfl
@[simp, grind =] theorem add_val (x y : s.Carrier) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val (x : s.Carrier) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val (x y : s.Carrier) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem smul_val (r : k) (x : s.Carrier) : (r • x).val = r • x.val := rfl
@[simp, grind =] theorem mul_val (x y : s.Carrier) : (x * y).val = s.mul x.val y.val := rfl

/-- Commutative nonassociative ring instance on `s.Carrier`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing s.Carrier :=
  { instAddCommGroup with
    left_distrib := fun _ _ _ ↦ Carrier.ext (left_distrib _ _ _)
    right_distrib := fun _ _ _ ↦ Carrier.ext (right_distrib _ _ _)
    zero_mul := fun _ ↦ Carrier.ext (zero_mul _)
    mul_zero := fun _ ↦ Carrier.ext (mul_zero _)
    mul_comm := fun x y ↦ Carrier.ext (LinearMap.BilinAlg.ext (s.mul_comm' x.val y.val)) }

/-- Right scalar commutativity on `s.Carrier`. -/
instance instSMulCommClass : SMulCommClass k s.Carrier s.Carrier :=
  ⟨fun r x y ↦ Carrier.ext (smul_comm r x.toBilin y.toBilin)⟩

/-- Left scalar tower compatibility on `s.Carrier`. -/
instance instIsScalarTower : IsScalarTower k s.Carrier s.Carrier :=
  ⟨fun r x y ↦ Carrier.ext (smul_assoc r x.toBilin y.toBilin)⟩

/-- Commutative Jordan identity on `s.Carrier`. -/
instance instIsCommJordan : IsCommJordan s.Carrier :=
  isCommJordan_of_jordan_eq fun x y ↦
    Carrier.ext (LinearMap.BilinAlg.ext (s.jordan' x.val y.val))

end Carrier

/-- Canonical `k`-linear equivalence `W ≃ₗ[k] s.Carrier`. -/
def toCarrier (s : JordanAlgOn k W) : W ≃ₗ[k] s.Carrier where
  toFun w := ⟨⟨w⟩⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toCarrier_val (s : JordanAlgOn k W) (w : W) : (s.toCarrier w).val = w := rfl

@[simp, grind =]
theorem toCarrier_symm_apply (s : JordanAlgOn k W) (x : s.Carrier) :
    s.toCarrier.symm x = x.val := rfl

end JordanAlgOn

/-- Bundled `NonUnitalSubalgebra k E` associated to a Jordan ideal `I : JordanIdeal k E`. -/
def jordanIdealSubalgebra {k E : Type*} [CommRing k] [NonUnitalNonAssocCommRing E] [Module k E]
    (I : JordanIdeal k E) : NonUnitalSubalgebra k E where
  toSubmodule := I.1
  mul_mem' ha _ := I.mul_mem_right ha _

@[simp, grind =]
theorem mem_jordanIdealSubalgebra_iff {k E : Type*} [CommRing k] [NonUnitalNonAssocCommRing E]
    [Module k E] (I : JordanIdeal k E) {x : E} :
    x ∈ jordanIdealSubalgebra I ↔ x ∈ I := Iff.rfl

/-- Canonical `k`-linear equivalence `(jordanIdealSubalgebra I) ≃ₗ[k] I.1`. -/
def jordanIdealSubalgebraLinearEquiv {k E : Type*} [CommRing k] [NonUnitalNonAssocCommRing E]
    [Module k E] (I : JordanIdeal k E) :
    jordanIdealSubalgebra I ≃ₗ[k] I.1 where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When the image of `ι : A →ₙₐ[k] E` is a Jordan ideal of `E`, the right action `◁_p` of the
retraction extending datum vanishes identically for any linear retraction `p` of `ι`. -/
theorem retractionExtendingDatum_rightAct_eq_zero_of_ideal {k A E : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A]
    [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
    (ι : A →ₙₐ[k] E) (p : E →ₗ[k] A) (hp : ∀ a : A, p (ι a) = a)
    (hIdeal : IsJordanIdeal (LinearMap.range (ι : A →ₗ[k] E))) :
    (retractionExtendingDatum ι p hp).rightAct = 0 := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun a ↦ Subtype.ext ?_
  change x.1 * ι a - ι (p (x.1 * ι a)) = 0
  obtain ⟨b, hb⟩ := hIdeal.mul_mem_left x.1 ⟨a, rfl⟩
  have hb' : ι b = x.1 * ι a := hb
  rw [← hb', hp b, sub_self]

/-- Fixed-complement ideal reconstruction: if `ι : A →ₙₐ[k] E` is injective and its range is a
Jordan ideal of `E`, then for any complement `W : Submodule k E` of `LinearMap.range ι`, the
projected multiplication makes `W` a commutative Jordan algebra `s.Carrier` with a crossed system
`C : CrossedSystem k A s.Carrier` and an `A`-stabilizing isomorphism `φ : CrossedProd C ≃ₙₐ[k] E`
satisfying `φ (a, w) = ι a + w`. -/
theorem exists_crossedProd_equiv_of_ideal_compl {k A E : Type*} [Field k]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
    [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
    [IsCommJordan E]
    (ι : A →ₙₐ[k] E) (hι : Function.Injective ι)
    (hIdeal : IsJordanIdeal (LinearMap.range (ι : A →ₗ[k] E)))
    {W : Submodule k E} (hW : IsCompl (LinearMap.range (ι : A →ₗ[k] E)) W) :
    ∃ (s : JordanAlgOn k W) (C : CrossedSystem k A s.Carrier) (φ : CrossedProd C ≃ₙₐ[k] E),
      ∀ (a : A) (w : W), φ (CrossedProd.mk' a (s.toCarrier w)) = ι a + w.1 := by
  obtain ⟨p, hp, hker⟩ := retractionOfCompl (ι : A →ₗ[k] E) hι hW
  let eW : LinearMap.ker p ≃ₗ[k] W := LinearEquiv.ofEq (LinearMap.ker p) W hker
  let Ω₀ := retractionJordanStruct ι p hp
  let Ω := Ω₀.mapEquiv eW
  have h0₀ : Ω₀.toDatum.rightAct = 0 :=
    retractionExtendingDatum_rightAct_eq_zero_of_ideal ι p hp hIdeal
  have h0 : Ω.toDatum.rightAct = 0 := by
    refine LinearMap.ext fun w ↦ LinearMap.ext fun a ↦ ?_
    change eW (Ω₀.toDatum.rightAct (eW.symm w) a) = 0
    rw [h0₀, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have hJ := (isJordanExtendingStruct_of_rightAct_eq_zero_iff Ω.toDatum h0).mp Ω.isJordan
  let s : JordanAlgOn k W := ⟨Ω.toDatum.mulV, hJ.1, hJ.2.1⟩
  let Ωs : JordanExtendingStruct k A s.Carrier := Ω.mapEquiv s.toCarrier
  let P : PreCrossedSystem k A s.Carrier :=
    ⟨Ωs.toDatum.leftAct, Ωs.toDatum.cocycle⟩
  have hP_datum : P.toExtendingDatum = Ωs.toDatum := by
    refine ExtendingDatum.ext ?_ rfl rfl ?_
    · refine LinearMap.ext fun x ↦ LinearMap.ext fun a ↦ ?_
      change (0 : s.Carrier) = s.toCarrier (Ω.toDatum.rightAct (s.toCarrier.symm x) a)
      rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ rfl
  let C : CrossedSystem k A s.Carrier :=
    ⟨P, (isCrossedSystem_iff P).mpr (hP_datum.symm ▸ Ωs.isJordan)⟩
  let eProd : CrossedProd C ≃ₙₐ[k] JordanUnifiedProd Ωs :=
    { toFun := fun u ↦ JordanUnifiedProd.mk' u.fst u.snd
      invFun := fun u ↦ JordanUnifiedProd.mk' u.fst u.snd
      left_inv := fun _ ↦ JordanUnifiedProd.ext_fst_snd rfl rfl
      right_inv := fun _ ↦ JordanUnifiedProd.ext_fst_snd rfl rfl
      map_mul' := fun u v ↦ JordanUnifiedProd.ext_fst_snd rfl
        (by simp [JordanUnifiedProd.mul_snd, ← hP_datum])
      map_add' := fun _ _ ↦ JordanUnifiedProd.ext_fst_snd rfl rfl
      map_smul' := fun _ _ ↦ JordanUnifiedProd.ext_fst_snd rfl rfl }
  let φ : CrossedProd C ≃ₙₐ[k] E :=
    ((eProd.trans (JordanUnifiedProd.mapEquiv Ω s.toCarrier).symm).trans
      (JordanUnifiedProd.mapEquiv Ω₀ eW).symm).trans (retractionUnifiedProdEquiv ι p hp)
  refine ⟨s, C, φ, fun a w ↦ ?_⟩
  simp only [φ, eProd, NonUnitalAlgEquiv.trans_apply]
  rfl

/-- Existential ideal reconstruction: any commutative Jordan algebra `E` over a field `k`
containing `A` as a Jordan ideal via `ι : A →ₙₐ[k] E` is isomorphic via an `A`-stabilizing
isomorphism to a crossed product `CrossedProd C` over a complement subspace `W : Submodule k E`. -/
theorem exists_crossedProd_equiv_of_ideal {k A E : Type*} [Field k]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
    [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
    [IsCommJordan E]
    (ι : A →ₙₐ[k] E) (hι : Function.Injective ι)
    (hIdeal : IsJordanIdeal (LinearMap.range (ι : A →ₗ[k] E))) :
    ∃ (W : Submodule k E) (_ : IsCompl (LinearMap.range (ι : A →ₗ[k] E)) W)
      (s : JordanAlgOn k W) (C : CrossedSystem k A s.Carrier) (φ : CrossedProd C ≃ₙₐ[k] E),
        ∀ a : A, φ (CrossedProd.iA C a) = ι a := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (ι : A →ₗ[k] E))
  obtain ⟨s, C, φ, hφ⟩ := exists_crossedProd_equiv_of_ideal_compl ι hι hIdeal hW
  refine ⟨W, hW, s, C, φ, fun a ↦ ?_⟩
  have h0 : CrossedProd.iA C a = CrossedProd.mk' a (s.toCarrier 0) :=
    JordanUnifiedProd.ext_fst_snd rfl (map_zero s.toCarrier).symm
  rw [h0, hφ a 0, Submodule.coe_zero, add_zero]

end IdealReconstruction

end Papers.arxiv_2107_04970
