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

public import PaperLib.Algebra.AlbertAlgebra.JordanIdeal
public import PaperLib.Algebra.Jordan.Bimodule
public import PaperLib.Algebra.Jordan.MatchedPair
public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Papers.arxiv_2107_04970.Preliminaries

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Unified Products, Spin Factors, and Matched Pairs of Jordan Algebras

Formalization of the first part of Section 2 of A. L. Agore and G. Militaru, *Unified products for
Jordan algebras. Applications* (`arXiv:2107.04970v4`):

1. **Jordan structures containing `A`**: `JordanStructOn`, `JordanStructOn.Alg`,
   `JordanStructOn.Equiv`, and `Jext`.
2. **Extending data and unified products**: `ExtendingDatum`, `UnifiedProd`,
   `IsJordanExtendingStruct`, `JordanExtendingStruct`, and `JordanUnifiedProd`.
3. **Characterization `(E1)`–`(E8)`**: `ExtendingDatum.SatisfiesE1`–`SatisfiesE8` and
   `isJordanExtendingStruct_iff_E1_to_E8`.
4. **Spin factors and matched pairs**: `spinFactorUnifiedProdEquiv`, `spinFactor_isSpecial`,
   `spinFactor_simple`, and the canonical bicrossed-product equivalence with
   `CommJordan.IsMatchedPair` and `CommJordan.Bicrossed`.

## Main declarations

- **Jordan structures**: `JordanStructOn`, `JordanStructOn.Alg`, `JordanStructOn.toAlg`,
  `JordanStructOn.incl`, `JordanStructOn.ofAlg`, `JordanStructOn.Equiv`, `JordanStructOn.setoid`,
  `Jext`
- **Unified products**: `ExtendingDatum`, `UnifiedProd`, `UnifiedProd.inl`, `UnifiedProd.inr`,
  `IsJordanExtendingStruct`, `JordanExtendingStruct`, `JordanExtendingStruct.trivial`,
  `JordanUnifiedProd`, `JordanUnifiedProd.iA`, `JordanUnifiedProd.toUnifiedProd`
- **Characterization & examples**: `ExtendingDatum.SatisfiesE1`–`SatisfiesE8`,
  `isJordanExtendingStruct_iff_E1_to_E8`, `spinFactorExtendingDatum`, `spinFactorJordanStruct`,
  `spinFactorUnifiedProdEquiv`, `spinFactor_isSpecial`, `spinFactor_simple`,
  `isJordanExtendingStruct_of_cocycle_eq_zero_iff`,
  `isJordanExtendingStruct_iff_isCommJordan_and_isMatchedPair`,
  `jordanUnifiedProdBicrossedEquiv`

## Source correspondence

- `main.tex` (Section 2, ``):
  - `` — `JordanStructOn`, `JordanStructOn.Equiv`, `Jext`
  - ``, ``, ``, `` —
    `ExtendingDatum`, `UnifiedProd`, `IsJordanExtendingStruct`, `JordanExtendingStruct`,
    `JordanUnifiedProd`
  - `` — `spinFactorExtendingDatum`, `spinFactorJordanStruct`,
    `spinFactorUnifiedProdEquiv`, `spinFactor_isSpecial`, `spinFactor_simple`
  - ``, `` — `ExtendingDatum.SatisfiesE1`–`SatisfiesE8`,
    `isJordanExtendingStruct_iff_E1_to_E8`
  - `` — `isJordanExtendingStruct_of_cocycle_eq_zero_iff`,
    `isJordanExtendingStruct_iff_isCommJordan_and_isMatchedPair`,
    `jordanUnifiedProdBicrossedEquiv` (on canonical `CommJordan.IsMatchedPair` and
    `CommJordan.Bicrossed`)

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan
open PaperLib (NormSymAlg)
open PaperLib.CommJordan

/-- Standard Jordan identity `x * x * y * x = x * x * (y * x)` in a commutative Jordan ring. -/
theorem jordan_eq_of_isCommJordan {R : Type*} [NonUnitalNonAssocCommRing R] [IsCommJordan R]
    (x y : R) : x * x * y * x = x * x * (y * x) := by
  have h := IsCommJordan.lmul_comm_rmul_rmul x y
  calc x * x * y * x = x * (y * (x * x)) := by rw [mul_comm (x * x * y) x, mul_comm (x * x) y]
    _ = x * y * (x * x) := h.symm
    _ = x * x * (y * x) := by rw [mul_comm (x * y), mul_comm x y]

/-- Build `IsCommJordan R` from `x * x * y * x = x * x * (y * x)`. -/
theorem isCommJordan_of_jordan_eq {R : Type*} [NonUnitalNonAssocCommRing R]
    (h : ∀ x y : R, x * x * y * x = x * x * (y * x)) : IsCommJordan R :=
  ⟨fun x y ↦ by
    calc x * y * (x * x) = x * x * (y * x) := by rw [mul_comm (x * y), mul_comm x y]
      _ = x * x * y * x := (h x y).symm
      _ = x * (y * (x * x)) := by rw [mul_comm (x * x * y) x, mul_comm (x * x) y]⟩

/-! ### 1. Jordan algebra structures on a module containing `A` -/

section JordanStructOn

variable {k A E : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup E] [Module k E]

/-- A commutative Jordan `k`-algebra structure on a `k`-module `E` extending `ι : A →ₗ[k] E`. -/
@[ext]
structure JordanStructOn (ι : A →ₗ[k] E) where
  /-- The `k`-bilinear multiplication on `E`. -/
  mul : E →ₗ[k] E →ₗ[k] E
  /-- Commutativity of `mul`. -/
  mul_comm' : ∀ x y : E, mul x y = mul y x
  /-- Jordan identity `((x * x) * y) * x = (x * x) * (y * x)`. -/
  jordan' : ∀ x y : E, mul (mul (mul x x) y) x = mul (mul x x) (mul y x)
  /-- `ι` preserves multiplication from `A`. -/
  map_mul' : ∀ a b : A, mul (ι a) (ι b) = ι (a * b)

namespace JordanStructOn

variable {ι : A →ₗ[k] E}

/-- Type wrapper equipping `E` with the commutative Jordan `k`-algebra structure `s`. -/
@[ext]
structure Alg (s : JordanStructOn ι) where
  /-- Underlying `LinearMap.BilinAlg s.mul` carrier. -/
  toBilin : LinearMap.BilinAlg s.mul

namespace Alg
variable {s : JordanStructOn ι}

/-- Underlying vector in `E`. -/
def val (x : s.Alg) : E := x.toBilin.val

/-- Underlying bijection `s.Alg ≃ LinearMap.BilinAlg s.mul`. -/
def algEquivBilin : s.Alg ≃ LinearMap.BilinAlg s.mul := ⟨toBilin, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup : AddCommGroup s.Alg := algEquivBilin.addCommGroup
instance instModule : Module k s.Alg := (algEquivBilin.addEquiv).module k
instance instMul : Mul s.Alg := ⟨fun x y ↦ ⟨x.toBilin * y.toBilin⟩⟩
instance instInhabited : Inhabited s.Alg := ⟨0⟩

@[simp, grind =] theorem zero_val : (0 : s.Alg).val = 0 := rfl
@[simp, grind =] theorem add_val (x y : s.Alg) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val (x : s.Alg) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val (x y : s.Alg) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem smul_val (r : k) (x : s.Alg) : (r • x).val = r • x.val := rfl
@[simp, grind =] theorem mul_val (x y : s.Alg) : (x * y).val = s.mul x.val y.val := rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing s.Alg :=
  { instAddCommGroup with
    left_distrib := fun _ _ _ ↦ Alg.ext (left_distrib _ _ _)
    right_distrib := fun _ _ _ ↦ Alg.ext (right_distrib _ _ _)
    zero_mul := fun _ ↦ Alg.ext (zero_mul _)
    mul_zero := fun _ ↦ Alg.ext (mul_zero _)
    mul_comm := fun x y ↦ Alg.ext (LinearMap.BilinAlg.ext (s.mul_comm' x.val y.val)) }
instance instSMulCommClass : SMulCommClass k s.Alg s.Alg :=
  ⟨fun r x y ↦ Alg.ext (smul_comm r x.toBilin y.toBilin)⟩
instance instIsScalarTower : IsScalarTower k s.Alg s.Alg :=
  ⟨fun r x y ↦ Alg.ext (smul_assoc r x.toBilin y.toBilin)⟩
instance instIsCommJordan : IsCommJordan s.Alg :=
  isCommJordan_of_jordan_eq fun x y ↦ Alg.ext (LinearMap.BilinAlg.ext (s.jordan' x.val y.val))

end Alg

/-- Canonical `k`-linear equivalence `E ≃ₗ[k] s.Alg`. -/
def toAlg (s : JordanStructOn ι) : E ≃ₗ[k] s.Alg :=
  ⟨⟨⟨fun e ↦ ⟨⟨e⟩⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, Alg.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem toAlg_val (s : JordanStructOn ι) (e : E) : (s.toAlg e).val = e := rfl
@[simp, grind =] theorem toAlg_symm_apply (s : JordanStructOn ι) (x : s.Alg) :
    s.toAlg.symm x = x.val := rfl

/-- Canonical inclusion `A →ₙₐ[k] s.Alg` sending `a ↦ toAlg (ι a)`. -/
def incl (s : JordanStructOn ι) : A →ₙₐ[k] s.Alg :=
  { toFun := fun a ↦ s.toAlg (ι a), map_zero' := Alg.ext (LinearMap.BilinAlg.ext (map_zero ι)),
    map_smul' := fun r a ↦ Alg.ext (LinearMap.BilinAlg.ext (map_smul ι r a)),
    map_add' := fun a b ↦ Alg.ext (LinearMap.BilinAlg.ext (map_add ι a b)),
    map_mul' := fun a b ↦ Alg.ext (LinearMap.BilinAlg.ext (s.map_mul' a b).symm) }
@[simp, grind =] theorem incl_apply (s : JordanStructOn ι) (a : A) : s.incl a = s.toAlg (ι a) := rfl

section OfAlg
variable {E' : Type*} [NonUnitalNonAssocCommRing E'] [Module k E']
  [SMulCommClass k E' E'] [IsScalarTower k E' E'] [IsCommJordan E']

/-- Given a commutative Jordan `k`-algebra `E'` and `ι' : A →ₙₐ[k] E'`, build `JordanStructOn`. -/
def ofAlg (ι' : A →ₙₐ[k] E') : JordanStructOn (ι' : A →ₗ[k] E') :=
  ⟨LinearMap.mul k E', mul_comm, jordan_eq_of_isCommJordan, fun a b ↦ (map_mul ι' a b).symm⟩

/-- Canonical isomorphism `(ofAlg ι').Alg ≃ₙₐ[k] E'` stabilizing `A`. -/
def ofAlgEquiv (ι' : A →ₙₐ[k] E') : (ofAlg ι').Alg ≃ₙₐ[k] E' :=
  { toFun := Alg.val, invFun := fun e ↦ ⟨⟨e⟩⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem ofAlgEquiv_apply (ι' : A →ₙₐ[k] E') (x : (ofAlg ι').Alg) :
    ofAlgEquiv ι' x = x.val := rfl
@[simp, grind =] theorem ofAlgEquiv_incl (ι' : A →ₙₐ[k] E') (a : A) :
    ofAlgEquiv ι' ((ofAlg ι').incl a) = ι' a := rfl

/-- Transfer a Jordan algebra structure from `E'` along `e : E ≃ₗ[k] E'` matching `ι` with `ι'`. -/
def ofLinearEquiv (e : E ≃ₗ[k] E') (ι' : A →ₙₐ[k] E') (hι : ∀ a : A, e (ι a) = ι' a) :
    JordanStructOn ι where
  mul :=
    { toFun := fun x ↦ e.symm.toLinearMap.comp ((LinearMap.mul k E' (e x)).comp e.toLinearMap)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.mul_apply',
          map_add, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.mul_apply',
          map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  mul_comm' x y := by change e.symm (e x * e y) = e.symm (e y * e x); rw [mul_comm]
  jordan' x y := by
    change e.symm (e (e.symm (e (e.symm (e x * e x)) * e y)) * e x) =
      e.symm (e (e.symm (e x * e x)) * e (e.symm (e y * e x)))
    simp only [LinearEquiv.apply_symm_apply]
    exact congrArg e.symm (jordan_eq_of_isCommJordan (e x) (e y))
  map_mul' a b := by
    change e.symm (e (ι a) * e (ι b)) = ι (a * b)
    rw [hι a, hι b, ← map_mul ι', ← hι (a * b), LinearEquiv.symm_apply_apply]

/-- Canonical algebra equivalence `(ofLinearEquiv e ι' hι).Alg ≃ₙₐ[k] E'` stabilizing `A`. -/
def ofLinearEquivAlgEquiv (e : E ≃ₗ[k] E') (ι' : A →ₙₐ[k] E') (hι : ∀ a : A, e (ι a) = ι' a) :
    (ofLinearEquiv e ι' hι).Alg ≃ₙₐ[k] E' :=
  { toFun := fun x ↦ e x.val, invFun := fun y ↦ ⟨⟨e.symm y⟩⟩
    left_inv := fun x ↦ Alg.ext (LinearMap.BilinAlg.ext (e.symm_apply_apply x.val))
    right_inv := e.apply_symm_apply, map_mul' := fun x y ↦ e.apply_symm_apply (e x.val * e y.val)
    map_add' := fun x y ↦ map_add e x.val y.val, map_smul' := fun r x ↦ map_smul e r x.val }
@[simp, grind =] theorem ofLinearEquivAlgEquiv_apply (e : E ≃ₗ[k] E') (ι' : A →ₙₐ[k] E')
    (hι : ∀ a : A, e (ι a) = ι' a) (x : (ofLinearEquiv e ι' hι).Alg) :
    ofLinearEquivAlgEquiv e ι' hι x = e x.val := rfl
@[grind =] theorem ofLinearEquivAlgEquiv_incl (e : E ≃ₗ[k] E') (ι' : A →ₙₐ[k] E')
    (hι : ∀ a : A, e (ι a) = ι' a) (a : A) :
    ofLinearEquivAlgEquiv e ι' hι ((ofLinearEquiv e ι' hι).incl a) = ι' a := hι a
end OfAlg

/-- Two Jordan structures `s₁, s₂ : JordanStructOn ι` are *equivalent* if there exists an
`A`-stabilizing isomorphism `φ : s₁.Alg ≃ₙₐ[k] s₂.Alg`. -/
def Equiv (s₁ s₂ : JordanStructOn ι) : Prop :=
  ∃ φ : s₁.Alg ≃ₙₐ[k] s₂.Alg, ∀ a : A, φ (s₁.incl a) = s₂.incl a
/-- Definitional unfolding of `JordanStructOn.Equiv`. -/
theorem equiv_def (s₁ s₂ : JordanStructOn ι) :
    Equiv s₁ s₂ = ∃ φ : s₁.Alg ≃ₙₐ[k] s₂.Alg, ∀ a : A, φ (s₁.incl a) = s₂.incl a := rfl
@[simp, grind =] theorem equiv_iff (s₁ s₂ : JordanStructOn ι) :
    Equiv s₁ s₂ ↔ ∃ φ : s₁.Alg ≃ₙₐ[k] s₂.Alg, ∀ a : A, φ (s₁.incl a) = s₂.incl a := Iff.rfl
theorem equivalence_equiv (ι : A →ₗ[k] E) : Equivalence (Equiv (ι := ι)) :=
  ⟨fun s ↦ ⟨NonUnitalAlgEquiv.refl k s.Alg, fun _ ↦ rfl⟩,
   fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, fun a ↦ by rw [← hφ a, φ.symm_apply_apply]⟩,
   fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨φ.trans ψ, fun a ↦ by simp only [NonUnitalAlgEquiv.trans_apply, hφ, hψ]⟩⟩
/-- Setoid of equivalent Jordan algebra structures on `E` extending `ι : A →ₗ[k] E`. -/
def setoid (ι : A →ₗ[k] E) : Setoid (JordanStructOn ι) := ⟨Equiv, equivalence_equiv ι⟩
end JordanStructOn

/-- The classifying set `Jext(E, A)` of equivalence classes of commutative Jordan `k`-algebra
structures on `E` containing `A` via `ι : A →ₗ[k] E`. -/
def Jext (ι : A →ₗ[k] E) : Type _ := Quotient (JordanStructOn.setoid ι)
end JordanStructOn

/-! ### 2. Extending data and unified products -/

/-- An *extending datum* `Ω = (◁, ▷, f, ·_V)` of `A` through `V` consists of four `k`-bilinear
maps `rightAct`, `leftAct`, `cocycle`, and `mulV`. -/
@[ext]
structure ExtendingDatum (k A V : Type*) [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup V] [Module k V] where
  /-- Right action `◁ : V × A → V`. -/
  rightAct : V →ₗ[k] A →ₗ[k] V
  /-- Left action `▷ : V × A → A`. -/
  leftAct : V →ₗ[k] A →ₗ[k] A
  /-- Non-abelian cocycle `f : V × V → A`. -/
  cocycle : V →ₗ[k] V →ₗ[k] A
  /-- Bilinear product `·_V : V × V → V`. -/
  mulV : V →ₗ[k] V →ₗ[k] V

/-- The ambient product `A × V` equipped with the bilinear multiplication of `Ω`. -/
@[ext]
structure UnifiedProd {k A V : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup V] [Module k V] (Ω : ExtendingDatum k A V) where
  /-- First component in `A`. -/
  fst : A
  /-- Second component in `V`. -/
  snd : V

namespace UnifiedProd

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V] {Ω : ExtendingDatum k A V}

/-- Underlying bijection `UnifiedProd Ω ≃ A × V`. -/
def toProd : UnifiedProd Ω ≃ A × V :=
  ⟨fun u ↦ (u.fst, u.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup : AddCommGroup (UnifiedProd Ω) := toProd.addCommGroup
instance instModule : Module k (UnifiedProd Ω) := (toProd.addEquiv).module k
instance instInhabited : Inhabited (UnifiedProd Ω) := ⟨0⟩
instance instMul : Mul (UnifiedProd Ω) :=
  ⟨fun u v ↦
    ⟨u.fst * v.fst + Ω.leftAct u.snd v.fst + Ω.leftAct v.snd u.fst + Ω.cocycle u.snd v.snd,
      Ω.rightAct u.snd v.fst + Ω.rightAct v.snd u.fst + Ω.mulV u.snd v.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : UnifiedProd Ω).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : UnifiedProd Ω).snd = 0 := rfl
@[simp, grind =] theorem add_fst (u v : UnifiedProd Ω) : (u + v).fst = u.fst + v.fst := rfl
@[simp, grind =] theorem add_snd (u v : UnifiedProd Ω) : (u + v).snd = u.snd + v.snd := rfl
@[simp, grind =] theorem neg_fst (u : UnifiedProd Ω) : (-u).fst = -u.fst := rfl
@[simp, grind =] theorem neg_snd (u : UnifiedProd Ω) : (-u).snd = -u.snd := rfl
@[simp, grind =] theorem sub_fst (u v : UnifiedProd Ω) : (u - v).fst = u.fst - v.fst := rfl
@[simp, grind =] theorem sub_snd (u v : UnifiedProd Ω) : (u - v).snd = u.snd - v.snd := rfl
@[simp, grind =] theorem smul_fst (r : k) (u : UnifiedProd Ω) : (r • u).fst = r • u.fst := rfl
@[simp, grind =] theorem smul_snd (r : k) (u : UnifiedProd Ω) : (r • u).snd = r • u.snd := rfl
@[simp, grind =] theorem mul_fst (u v : UnifiedProd Ω) :
    (u * v).fst =
      u.fst * v.fst + Ω.leftAct u.snd v.fst + Ω.leftAct v.snd u.fst + Ω.cocycle u.snd v.snd := rfl
@[simp, grind =] theorem mul_snd (u v : UnifiedProd Ω) :
    (u * v).snd = Ω.rightAct u.snd v.fst + Ω.rightAct v.snd u.fst + Ω.mulV u.snd v.snd := rfl

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (UnifiedProd Ω) where
  __ := instAddCommGroup
  left_distrib _ _ _ := UnifiedProd.ext
    (by simp only [mul_fst, add_fst, add_snd, mul_add, map_add, LinearMap.add_apply]; abel)
    (by simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel)
  right_distrib _ _ _ := UnifiedProd.ext
    (by simp only [mul_fst, add_fst, add_snd, add_mul, map_add, LinearMap.add_apply]; abel)
    (by simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel)
  zero_mul _ := UnifiedProd.ext (by simp) (by simp)
  mul_zero _ := UnifiedProd.ext (by simp) (by simp)
instance instSMulCommClass [SMulCommClass k A A] :
    SMulCommClass k (UnifiedProd Ω) (UnifiedProd Ω) :=
  ⟨fun r u v ↦ UnifiedProd.ext
    (by change r • (u * v).fst = (u * (r • v)).fst
        simp only [mul_fst, smul_fst, smul_snd, mul_smul_comm, map_smul, LinearMap.smul_apply,
          smul_add])
    (by change r • (u * v).snd = (u * (r • v)).snd
        simp only [mul_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add])⟩
instance instIsScalarTower [IsScalarTower k A A] :
    IsScalarTower k (UnifiedProd Ω) (UnifiedProd Ω) :=
  ⟨fun r u v ↦ UnifiedProd.ext
    (by change ((r • u) * v).fst = r • (u * v).fst
        simp only [mul_fst, smul_fst, smul_snd, smul_mul_assoc, map_smul, LinearMap.smul_apply,
          smul_add])
    (by change ((r • u) * v).snd = r • (u * v).snd
        simp only [mul_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add])⟩

variable (Ω) in
/-- Canonical `k`-linear inclusion `a ↦ (a, 0)` of `A` into `UnifiedProd Ω`. -/
def inl : A →ₗ[k] UnifiedProd Ω :=
  ⟨⟨fun a ↦ ⟨a, 0⟩, fun _ _ ↦ UnifiedProd.ext rfl (add_zero 0).symm⟩,
    fun _ _ ↦ UnifiedProd.ext rfl (smul_zero _).symm⟩
variable (Ω) in
/-- Canonical `k`-linear inclusion `x ↦ (0, x)` of `V` into `UnifiedProd Ω`. -/
def inr : V →ₗ[k] UnifiedProd Ω :=
  ⟨⟨fun x ↦ ⟨0, x⟩, fun _ _ ↦ UnifiedProd.ext (add_zero 0).symm rfl⟩,
    fun _ _ ↦ UnifiedProd.ext (smul_zero _).symm rfl⟩

@[simp, grind =] theorem inl_fst (a : A) : (inl Ω a).fst = a := rfl
@[simp, grind =] theorem inl_snd (a : A) : (inl Ω a).snd = 0 := rfl
@[simp, grind =] theorem inr_fst (x : V) : (inr Ω x).fst = 0 := rfl
@[simp, grind =] theorem inr_snd (x : V) : (inr Ω x).snd = x := rfl
theorem eq_inl_add_inr (u : UnifiedProd Ω) : u = inl Ω u.fst + inr Ω u.snd :=
  UnifiedProd.ext (add_zero u.fst).symm (zero_add u.snd).symm
/-- Left multiplication of `(a, 0)` on `(b, y)`: `(a, 0) ∘ (b, y) = (a * b + y ▷ a, y ◁ a)`. -/
theorem inl_mul (a b : A) (y : V) :
    inl Ω a * (⟨b, y⟩ : UnifiedProd Ω) = ⟨a * b + Ω.leftAct y a, Ω.rightAct y a⟩ :=
  UnifiedProd.ext (by simp) (by simp)
/-- Left multiplication of `(0, x)` on `(b, y)`:
`(0, x) ∘ (b, y) = (x ▷ b + f(x, y), x ◁ b + x ·_V y)`. -/
theorem inr_mul (x : V) (b : A) (y : V) :
    inr Ω x * (⟨b, y⟩ : UnifiedProd Ω) =
      ⟨Ω.leftAct x b + Ω.cocycle x y, Ω.rightAct x b + Ω.mulV x y⟩ :=
  UnifiedProd.ext (by simp) (by simp)
@[simp] theorem inl_mul_inl (a b : A) : inl Ω a * inl Ω b = inl Ω (a * b) :=
  UnifiedProd.ext (by simp) (by simp)
theorem inl_mul_inr (a : A) (x : V) : inl Ω a * inr Ω x = ⟨Ω.leftAct x a, Ω.rightAct x a⟩ :=
  UnifiedProd.ext (by simp) (by simp)
theorem inr_mul_inl (x : V) (a : A) : inr Ω x * inl Ω a = ⟨Ω.leftAct x a, Ω.rightAct x a⟩ :=
  UnifiedProd.ext (by simp) (by simp)
theorem inr_mul_inr (x y : V) : inr Ω x * inr Ω y = ⟨Ω.cocycle x y, Ω.mulV x y⟩ :=
  UnifiedProd.ext (by simp) (by simp)
end UnifiedProd

section IsJordanExtendingStruct
variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- An extending datum `Ω` is a *Jordan extending structure* if `UnifiedProd Ω` is commutative
and satisfies `(u^2 * v) * u = u^2 * (v * u)`. -/
def IsJordanExtendingStruct (Ω : ExtendingDatum k A V) : Prop :=
  (∀ u v : UnifiedProd Ω, u * v = v * u) ∧ (∀ u v : UnifiedProd Ω, u * u * v * u = u * u * (v * u))
/-- Definitional unfolding of `IsJordanExtendingStruct`. -/
theorem isJordanExtendingStruct_def (Ω : ExtendingDatum k A V) :
    IsJordanExtendingStruct Ω = ((∀ u v : UnifiedProd Ω, u * v = v * u) ∧
      (∀ u v : UnifiedProd Ω, u * u * v * u = u * u * (v * u))) := rfl
@[simp, grind =] theorem isJordanExtendingStruct_iff (Ω : ExtendingDatum k A V) :
    IsJordanExtendingStruct Ω ↔ (∀ u v : UnifiedProd Ω, u * v = v * u) ∧
      (∀ u v : UnifiedProd Ω, u * u * v * u = u * u * (v * u)) := Iff.rfl
end IsJordanExtendingStruct

/-- A bundled Jordan extending structure of `A` through `V` (element of `JES(A, V)`). -/
@[ext]
structure JordanExtendingStruct (k A V : Type*) [CommRing k] [NonUnitalNonAssocCommRing A]
    [Module k A] [AddCommGroup V] [Module k V] where
  /-- Underlying extending datum `(◁, ▷, f, ·_V)`. -/
  toDatum : ExtendingDatum k A V
  /-- Proof that `UnifiedProd toDatum` is a commutative Jordan algebra. -/
  isJordan : IsJordanExtendingStruct toDatum

namespace JordanExtendingStruct
variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- The trivial Jordan extending structure with all four maps zero (direct product of `A` and
`CommJordan.Abelian V`). -/
def trivial [IsCommJordan A] : JordanExtendingStruct k A V :=
  ⟨⟨0, 0, 0, 0⟩,
   ⟨fun _ _ ↦ UnifiedProd.ext (by simp [mul_comm]) (by simp),
    fun u v ↦ UnifiedProd.ext (by
      simp only [UnifiedProd.mul_fst, LinearMap.zero_apply, add_zero]
      exact jordan_eq_of_isCommJordan u.fst v.fst) (by simp)⟩⟩

@[simp, grind =] theorem trivial_toDatum [IsCommJordan A] :
    (trivial (k := k) (A := A) (V := V)).toDatum = ⟨0, 0, 0, 0⟩ := rfl
@[simp, grind =] theorem trivial_rightAct [IsCommJordan A] :
    (trivial (k := k) (A := A) (V := V)).toDatum.rightAct = 0 := rfl
@[simp, grind =] theorem trivial_leftAct [IsCommJordan A] :
    (trivial (k := k) (A := A) (V := V)).toDatum.leftAct = 0 := rfl
@[simp, grind =] theorem trivial_cocycle [IsCommJordan A] :
    (trivial (k := k) (A := A) (V := V)).toDatum.cocycle = 0 := rfl
@[simp, grind =] theorem trivial_mulV [IsCommJordan A] :
    (trivial (k := k) (A := A) (V := V)).toDatum.mulV = 0 := rfl

instance instInhabited [IsCommJordan A] : Inhabited (JordanExtendingStruct k A V) := ⟨trivial⟩
end JordanExtendingStruct

/-- The unified product `A ♮_Ω V` associated to `Ω : JordanExtendingStruct k A V`, carrying
genuine `NonUnitalNonAssocCommRing` and `IsCommJordan` instances. -/
@[ext]
structure JordanUnifiedProd {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    [AddCommGroup V] [Module k V] (Ω : JordanExtendingStruct k A V) where
  /-- Underlying element in `UnifiedProd Ω.toDatum`. -/
  toUnified : UnifiedProd Ω.toDatum

namespace JordanUnifiedProd

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V] {Ω : JordanExtendingStruct k A V}

/-- First component in `A`. -/
def fst (u : JordanUnifiedProd Ω) : A := u.toUnified.fst
/-- Second component in `V`. -/
def snd (u : JordanUnifiedProd Ω) : V := u.toUnified.snd
/-- Construct a `JordanUnifiedProd Ω` element from `(a, x)`. -/
def mk' (a : A) (x : V) : JordanUnifiedProd Ω := ⟨⟨a, x⟩⟩

theorem ext_fst_snd {u v : JordanUnifiedProd Ω} (hf : u.fst = v.fst) (hs : u.snd = v.snd) :
    u = v := JordanUnifiedProd.ext (UnifiedProd.ext hf hs)

/-- Underlying bijection `JordanUnifiedProd Ω ≃ UnifiedProd Ω.toDatum`. -/
def equivUnified : JordanUnifiedProd Ω ≃ UnifiedProd Ω.toDatum :=
  ⟨toUnified, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup : AddCommGroup (JordanUnifiedProd Ω) := equivUnified.addCommGroup
instance instModule : Module k (JordanUnifiedProd Ω) := (equivUnified.addEquiv).module k
instance instInhabited : Inhabited (JordanUnifiedProd Ω) := ⟨0⟩
instance instMul : Mul (JordanUnifiedProd Ω) := ⟨fun u v ↦ ⟨u.toUnified * v.toUnified⟩⟩

@[simp, grind =] theorem mk'_fst (a : A) (x : V) : (mk' (Ω := Ω) a x).fst = a := rfl
@[simp, grind =] theorem mk'_snd (a : A) (x : V) : (mk' (Ω := Ω) a x).snd = x := rfl
@[simp, grind =] theorem zero_fst : (0 : JordanUnifiedProd Ω).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : JordanUnifiedProd Ω).snd = 0 := rfl
@[simp, grind =] theorem add_fst (u v : JordanUnifiedProd Ω) : (u + v).fst = u.fst + v.fst := rfl
@[simp, grind =] theorem add_snd (u v : JordanUnifiedProd Ω) : (u + v).snd = u.snd + v.snd := rfl
@[simp, grind =] theorem neg_fst (u : JordanUnifiedProd Ω) : (-u).fst = -u.fst := rfl
@[simp, grind =] theorem neg_snd (u : JordanUnifiedProd Ω) : (-u).snd = -u.snd := rfl
@[simp, grind =] theorem sub_fst (u v : JordanUnifiedProd Ω) : (u - v).fst = u.fst - v.fst := rfl
@[simp, grind =] theorem sub_snd (u v : JordanUnifiedProd Ω) : (u - v).snd = u.snd - v.snd := rfl
@[simp, grind =] theorem smul_fst (r : k) (u : JordanUnifiedProd Ω) : (r • u).fst = r • u.fst := rfl
@[simp, grind =] theorem smul_snd (r : k) (u : JordanUnifiedProd Ω) : (r • u).snd = r • u.snd := rfl
@[simp, grind =] theorem mul_fst (u v : JordanUnifiedProd Ω) :
    (u * v).fst =
      u.fst * v.fst + Ω.toDatum.leftAct u.snd v.fst + Ω.toDatum.leftAct v.snd u.fst +
        Ω.toDatum.cocycle u.snd v.snd := rfl
@[simp, grind =] theorem mul_snd (u v : JordanUnifiedProd Ω) :
    (u * v).snd =
      Ω.toDatum.rightAct u.snd v.fst + Ω.toDatum.rightAct v.snd u.fst +
        Ω.toDatum.mulV u.snd v.snd := rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (JordanUnifiedProd Ω) :=
  { instAddCommGroup with
    left_distrib := fun _ _ _ ↦ JordanUnifiedProd.ext (left_distrib _ _ _)
    right_distrib := fun _ _ _ ↦ JordanUnifiedProd.ext (right_distrib _ _ _)
    zero_mul := fun _ ↦ JordanUnifiedProd.ext (zero_mul _)
    mul_zero := fun _ ↦ JordanUnifiedProd.ext (mul_zero _)
    mul_comm := fun u v ↦ JordanUnifiedProd.ext (Ω.isJordan.1 u.toUnified v.toUnified) }
instance instSMulCommClass [SMulCommClass k A A] :
    SMulCommClass k (JordanUnifiedProd Ω) (JordanUnifiedProd Ω) :=
  ⟨fun r u v ↦ JordanUnifiedProd.ext (smul_comm r u.toUnified v.toUnified)⟩
instance instIsScalarTower [IsScalarTower k A A] :
    IsScalarTower k (JordanUnifiedProd Ω) (JordanUnifiedProd Ω) :=
  ⟨fun r u v ↦ JordanUnifiedProd.ext (smul_assoc r u.toUnified v.toUnified)⟩
instance instIsCommJordan : IsCommJordan (JordanUnifiedProd Ω) :=
  isCommJordan_of_jordan_eq fun u v ↦ JordanUnifiedProd.ext (Ω.isJordan.2 u.toUnified v.toUnified)

variable (Ω) in
/-- Canonical `k`-algebra isomorphism `JordanUnifiedProd Ω ≃ₙₐ[k] UnifiedProd Ω.toDatum`. -/
def toUnifiedProd : JordanUnifiedProd Ω ≃ₙₐ[k] UnifiedProd Ω.toDatum :=
  { toFun := toUnified, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem toUnifiedProd_fst (u : JordanUnifiedProd Ω) :
    (toUnifiedProd Ω u).fst = u.fst := rfl
@[simp, grind =] theorem toUnifiedProd_snd (u : JordanUnifiedProd Ω) :
    (toUnifiedProd Ω u).snd = u.snd := rfl
@[simp, grind =] theorem toUnifiedProd_symm_fst (u : UnifiedProd Ω.toDatum) :
    ((toUnifiedProd Ω).symm u).fst = u.fst := rfl
@[simp, grind =] theorem toUnifiedProd_symm_snd (u : UnifiedProd Ω.toDatum) :
    ((toUnifiedProd Ω).symm u).snd = u.snd := rfl

variable (Ω) in
/-- Canonical injective Jordan algebra morphism `i_A : A →ₙₐ[k] JordanUnifiedProd Ω`. -/
def iA : A →ₙₐ[k] JordanUnifiedProd Ω :=
  { toFun := fun a ↦ mk' a 0, map_smul' := fun _ _ ↦ ext_fst_snd rfl (smul_zero _).symm,
    map_zero' := rfl, map_add' := fun _ _ ↦ ext_fst_snd rfl (add_zero 0).symm,
    map_mul' := fun _ _ ↦ ext_fst_snd (by simp) (by simp) }
@[simp, grind =] theorem iA_fst (a : A) : (iA Ω a).fst = a := rfl
@[simp, grind =] theorem iA_snd (a : A) : (iA Ω a).snd = 0 := rfl
/-- The canonical embedding `iA Ω : A →ₙₐ[k] JordanUnifiedProd Ω` is injective. -/
theorem iA_injective : Function.Injective (iA Ω) := fun _ _ h ↦ congrArg fst h
end JordanUnifiedProd

/-! ### 3. Characterization via `(E1)`–`(E8)` -/

section CharacterizationE1E8

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

namespace ExtendingDatum
variable (Ω : ExtendingDatum k A V)

/-- Condition `(E1)`: both `Ω.cocycle` and `Ω.mulV` are symmetric bilinear maps. -/
def SatisfiesE1 : Prop :=
  (∀ x y : V, Ω.cocycle x y = Ω.cocycle y x) ∧ (∀ x y : V, Ω.mulV x y = Ω.mulV y x)
/-- Condition `(E2)`: `Ω.rightAct` is a right Jordan action `CommJordan.IsRightAction`. -/
def SatisfiesE2 : Prop := CommJordan.IsRightAction Ω.rightAct
/-- Condition `(E3)`: `a * (x ▷ a^2) + (x ◁ a^2) ▷ a = a^2 * (x ▷ a) + (x ◁ a) ▷ a^2`. -/
def SatisfiesE3 : Prop :=
  ∀ (a : A) (x : V),
    a * Ω.leftAct x (a * a) + Ω.leftAct (Ω.rightAct x (a * a)) a =
      a * a * Ω.leftAct x a + Ω.leftAct (Ω.rightAct x a) (a * a)
/-- Condition `(E4)` (with `x^2 = Ω.mulV x x`): first component of Jordan on `((0, x), (a, 0))`. -/
def SatisfiesE4 : Prop :=
  ∀ (a : A) (x : V),
    Ω.leftAct x (Ω.cocycle x x * a) + Ω.leftAct x (Ω.leftAct (Ω.mulV x x) a) +
        Ω.cocycle (Ω.rightAct (Ω.mulV x x) a) x =
      Ω.cocycle x x * Ω.leftAct x a + Ω.leftAct (Ω.mulV x x) (Ω.leftAct x a) +
        Ω.leftAct (Ω.rightAct x a) (Ω.cocycle x x) + Ω.cocycle (Ω.mulV x x) (Ω.rightAct x a)
/-- Condition `(E5)` (with `x^2 = Ω.mulV x x`): second component of Jordan on `((0, x), (a, 0))`. -/
def SatisfiesE5 : Prop :=
  ∀ (a : A) (x : V),
    Ω.rightAct x (Ω.cocycle x x * a) + Ω.rightAct x (Ω.leftAct (Ω.mulV x x) a) +
        Ω.mulV (Ω.rightAct (Ω.mulV x x) a) x =
      Ω.rightAct (Ω.mulV x x) (Ω.leftAct x a) + Ω.rightAct (Ω.rightAct x a) (Ω.cocycle x x) +
        Ω.mulV (Ω.mulV x x) (Ω.rightAct x a)
/-- Condition `(E6)` (with `x^2 = Ω.mulV x x`): first component of Jordan on `((0, x), (0, y))`. -/
def SatisfiesE6 : Prop :=
  ∀ (x y : V),
    Ω.leftAct x (Ω.leftAct y (Ω.cocycle x x)) + Ω.leftAct x (Ω.cocycle (Ω.mulV x x) y) +
        Ω.cocycle (Ω.rightAct y (Ω.cocycle x x) + Ω.mulV (Ω.mulV x x) y) x =
      Ω.cocycle x x * Ω.cocycle x y + Ω.leftAct (Ω.mulV x x) (Ω.cocycle x y) +
        Ω.leftAct (Ω.mulV x y) (Ω.cocycle x x) + Ω.cocycle (Ω.mulV x x) (Ω.mulV x y)
/-- Condition `(E7)` (with `x^2 = Ω.mulV x x`): second component of Jordan on `((0, x), (0, y))`. -/
def SatisfiesE7 : Prop :=
  ∀ (x y : V),
    Ω.rightAct x (Ω.leftAct y (Ω.cocycle x x)) + Ω.rightAct x (Ω.cocycle (Ω.mulV x x) y) +
        Ω.mulV (Ω.rightAct y (Ω.cocycle x x)) x + Ω.mulV (Ω.mulV (Ω.mulV x x) y) x =
      Ω.rightAct (Ω.mulV x x) (Ω.cocycle x y) + Ω.rightAct (Ω.mulV x y) (Ω.cocycle x x) +
        Ω.mulV (Ω.mulV x x) (Ω.mulV x y)
/-- Condition `(E8)` (the *missing relations*):
`P(a, b, x) + P(x, b, a) + P(a, y, x) + P(x, y, a) = 0` in `UnifiedProd Ω`. -/
def SatisfiesE8 : Prop :=
  ∀ (a b : A) (x y : V),
    polarizationMap (UnifiedProd.inl Ω a) (UnifiedProd.inl Ω b) (UnifiedProd.inr Ω x) +
      polarizationMap (UnifiedProd.inr Ω x) (UnifiedProd.inl Ω b) (UnifiedProd.inl Ω a) +
      polarizationMap (UnifiedProd.inl Ω a) (UnifiedProd.inr Ω y) (UnifiedProd.inr Ω x) +
      polarizationMap (UnifiedProd.inr Ω x) (UnifiedProd.inr Ω y) (UnifiedProd.inl Ω a) = 0

@[simp, grind =] theorem satisfiesE1_iff :
    Ω.SatisfiesE1 ↔
      (∀ x y : V, Ω.cocycle x y = Ω.cocycle y x) ∧ (∀ x y : V, Ω.mulV x y = Ω.mulV y x) := Iff.rfl
@[simp, grind =] theorem satisfiesE2_iff :
    Ω.SatisfiesE2 ↔ CommJordan.IsRightAction Ω.rightAct := Iff.rfl
theorem satisfiesE3_def : Ω.SatisfiesE3 ↔ ∀ (a : A) (x : V),
    a * Ω.leftAct x (a * a) + Ω.leftAct (Ω.rightAct x (a * a)) a =
      a * a * Ω.leftAct x a + Ω.leftAct (Ω.rightAct x a) (a * a) := Iff.rfl
theorem satisfiesE4_def : Ω.SatisfiesE4 ↔ ∀ (a : A) (x : V),
    Ω.leftAct x (Ω.cocycle x x * a) + Ω.leftAct x (Ω.leftAct (Ω.mulV x x) a) +
        Ω.cocycle (Ω.rightAct (Ω.mulV x x) a) x =
      Ω.cocycle x x * Ω.leftAct x a + Ω.leftAct (Ω.mulV x x) (Ω.leftAct x a) +
        Ω.leftAct (Ω.rightAct x a) (Ω.cocycle x x) + Ω.cocycle (Ω.mulV x x) (Ω.rightAct x a) :=
  Iff.rfl
theorem satisfiesE5_def : Ω.SatisfiesE5 ↔ ∀ (a : A) (x : V),
    Ω.rightAct x (Ω.cocycle x x * a) + Ω.rightAct x (Ω.leftAct (Ω.mulV x x) a) +
        Ω.mulV (Ω.rightAct (Ω.mulV x x) a) x =
      Ω.rightAct (Ω.mulV x x) (Ω.leftAct x a) + Ω.rightAct (Ω.rightAct x a) (Ω.cocycle x x) +
        Ω.mulV (Ω.mulV x x) (Ω.rightAct x a) := Iff.rfl
theorem satisfiesE6_def : Ω.SatisfiesE6 ↔ ∀ (x y : V),
    Ω.leftAct x (Ω.leftAct y (Ω.cocycle x x)) + Ω.leftAct x (Ω.cocycle (Ω.mulV x x) y) +
        Ω.cocycle (Ω.rightAct y (Ω.cocycle x x) + Ω.mulV (Ω.mulV x x) y) x =
      Ω.cocycle x x * Ω.cocycle x y + Ω.leftAct (Ω.mulV x x) (Ω.cocycle x y) +
        Ω.leftAct (Ω.mulV x y) (Ω.cocycle x x) + Ω.cocycle (Ω.mulV x x) (Ω.mulV x y) := Iff.rfl
theorem satisfiesE7_def : Ω.SatisfiesE7 ↔ ∀ (x y : V),
    Ω.rightAct x (Ω.leftAct y (Ω.cocycle x x)) + Ω.rightAct x (Ω.cocycle (Ω.mulV x x) y) +
        Ω.mulV (Ω.rightAct y (Ω.cocycle x x)) x + Ω.mulV (Ω.mulV (Ω.mulV x x) y) x =
      Ω.rightAct (Ω.mulV x x) (Ω.cocycle x y) + Ω.rightAct (Ω.mulV x y) (Ω.cocycle x x) +
        Ω.mulV (Ω.mulV x x) (Ω.mulV x y) := Iff.rfl
theorem satisfiesE8_def : Ω.SatisfiesE8 ↔ ∀ (a b : A) (x y : V),
    polarizationMap (UnifiedProd.inl Ω a) (UnifiedProd.inl Ω b) (UnifiedProd.inr Ω x) +
      polarizationMap (UnifiedProd.inr Ω x) (UnifiedProd.inl Ω b) (UnifiedProd.inl Ω a) +
      polarizationMap (UnifiedProd.inl Ω a) (UnifiedProd.inr Ω y) (UnifiedProd.inr Ω x) +
      polarizationMap (UnifiedProd.inr Ω x) (UnifiedProd.inr Ω y) (UnifiedProd.inl Ω a) = 0 :=
  Iff.rfl
end ExtendingDatum

private lemma unifiedProd_mul_comm_iff (Ω : ExtendingDatum k A V) :
    (∀ u v : UnifiedProd Ω, u * v = v * u) ↔ Ω.SatisfiesE1 :=
  ⟨fun hc ↦ ⟨fun x y ↦ by
      simpa [UnifiedProd.inr_mul_inr] using congrArg UnifiedProd.fst (hc (.inr Ω x) (.inr Ω y)),
    fun x y ↦ by
      simpa [UnifiedProd.inr_mul_inr] using congrArg UnifiedProd.snd (hc (.inr Ω x) (.inr Ω y))⟩,
   fun ⟨hf, hV⟩ u v ↦ UnifiedProd.ext
     (by simp only [UnifiedProd.mul_fst, mul_comm u.fst v.fst, hf u.snd v.snd]; abel)
     (by simp only [UnifiedProd.mul_snd, hV u.snd v.snd]; abel)⟩

private lemma jordan_inl_inr_iff (Ω : ExtendingDatum k A V) :
    (∀ (a : A) (x : V),
        UnifiedProd.inl Ω a * UnifiedProd.inl Ω a * UnifiedProd.inr Ω x * UnifiedProd.inl Ω a =
          UnifiedProd.inl Ω a * UnifiedProd.inl Ω a *
            (UnifiedProd.inr Ω x * UnifiedProd.inl Ω a)) ↔
      Ω.SatisfiesE2 ∧ Ω.SatisfiesE3 := by
  simp only [UnifiedProd.ext_iff, UnifiedProd.inl_mul_inl, UnifiedProd.inl_mul_inr,
    UnifiedProd.inr_mul_inl, UnifiedProd.mul_fst, UnifiedProd.mul_snd, UnifiedProd.inl_fst,
    UnifiedProd.inl_snd, map_zero, LinearMap.zero_apply, add_zero, zero_add,
    mul_comm (Ω.leftAct _ _) _]
  exact ⟨fun h ↦ ⟨fun x a ↦ (h a x).2, fun a x ↦ (h a x).1⟩, fun ⟨h2, h3⟩ a x ↦ ⟨h3 a x, h2 x a⟩⟩

private lemma jordan_inr_inl_iff (Ω : ExtendingDatum k A V) :
    (∀ (a : A) (x : V),
        UnifiedProd.inr Ω x * UnifiedProd.inr Ω x * UnifiedProd.inl Ω a * UnifiedProd.inr Ω x =
          UnifiedProd.inr Ω x * UnifiedProd.inr Ω x *
            (UnifiedProd.inl Ω a * UnifiedProd.inr Ω x)) ↔
      Ω.SatisfiesE4 ∧ Ω.SatisfiesE5 := by
  simp only [UnifiedProd.ext_iff, UnifiedProd.inr_mul_inr, UnifiedProd.inl_mul_inr,
    UnifiedProd.mul_fst, UnifiedProd.mul_snd, UnifiedProd.inl_fst, UnifiedProd.inl_snd,
    UnifiedProd.inr_fst, UnifiedProd.inr_snd, map_zero, LinearMap.zero_apply, mul_zero,
    add_zero, zero_add, map_add]
  exact ⟨fun h ↦ ⟨fun a x ↦ (h a x).1, fun a x ↦ (h a x).2⟩, fun ⟨h4, h5⟩ a x ↦ ⟨h4 a x, h5 a x⟩⟩

private lemma jordan_inr_inr_iff (Ω : ExtendingDatum k A V) (h1 : Ω.SatisfiesE1) :
    (∀ x y : V,
        UnifiedProd.inr Ω x * UnifiedProd.inr Ω x * UnifiedProd.inr Ω y * UnifiedProd.inr Ω x =
          UnifiedProd.inr Ω x * UnifiedProd.inr Ω x *
            (UnifiedProd.inr Ω y * UnifiedProd.inr Ω x)) ↔
      Ω.SatisfiesE6 ∧ Ω.SatisfiesE7 := by
  have hcomp (x y : V) :
      (UnifiedProd.inr Ω x * UnifiedProd.inr Ω x * UnifiedProd.inr Ω y * UnifiedProd.inr Ω x =
        UnifiedProd.inr Ω x * UnifiedProd.inr Ω x * (UnifiedProd.inr Ω y * UnifiedProd.inr Ω x)) ↔
      (Ω.leftAct x (Ω.leftAct y (Ω.cocycle x x)) + Ω.leftAct x (Ω.cocycle (Ω.mulV x x) y) +
          Ω.cocycle (Ω.rightAct y (Ω.cocycle x x) + Ω.mulV (Ω.mulV x x) y) x =
        Ω.cocycle x x * Ω.cocycle x y + Ω.leftAct (Ω.mulV x x) (Ω.cocycle x y) +
          Ω.leftAct (Ω.mulV x y) (Ω.cocycle x x) + Ω.cocycle (Ω.mulV x x) (Ω.mulV x y) ∧
      Ω.rightAct x (Ω.leftAct y (Ω.cocycle x x)) + Ω.rightAct x (Ω.cocycle (Ω.mulV x x) y) +
          Ω.mulV (Ω.rightAct y (Ω.cocycle x x)) x + Ω.mulV (Ω.mulV (Ω.mulV x x) y) x =
        Ω.rightAct (Ω.mulV x x) (Ω.cocycle x y) + Ω.rightAct (Ω.mulV x y) (Ω.cocycle x x) +
          Ω.mulV (Ω.mulV x x) (Ω.mulV x y)) := by
    rw [UnifiedProd.ext_iff]
    simp only [UnifiedProd.inr_mul_inr, UnifiedProd.mul_fst, UnifiedProd.mul_snd,
      UnifiedProd.inr_fst, UnifiedProd.inr_snd, map_zero, mul_zero, add_zero, zero_add,
      map_add, LinearMap.add_apply, add_assoc, h1.1 y x, h1.2 y x]
  exact ⟨fun h ↦ ⟨fun x y ↦ ((hcomp x y).mp (h x y)).1, fun x y ↦ ((hcomp x y).mp (h x y)).2⟩,
    fun ⟨h6, h7⟩ x y ↦ (hcomp x y).mpr ⟨h6 x y, h7 x y⟩⟩

/-- An extending datum `Ω` of a commutative Jordan algebra `A` through `V` is a Jordan extending
structure if and only if `(E1)`–`(E8)` hold. -/
theorem isJordanExtendingStruct_iff_E1_to_E8 [IsCommJordan A] (Ω : ExtendingDatum k A V) :
    IsJordanExtendingStruct Ω ↔
      Ω.SatisfiesE1 ∧ Ω.SatisfiesE2 ∧ Ω.SatisfiesE3 ∧ Ω.SatisfiesE4 ∧
        Ω.SatisfiesE5 ∧ Ω.SatisfiesE6 ∧ Ω.SatisfiesE7 ∧ Ω.SatisfiesE8 := by
  have hsup : LinearMap.range (UnifiedProd.inl Ω) ⊔ LinearMap.range (UnifiedProd.inr Ω) = ⊤ :=
    eq_top_iff.mpr fun u _ ↦ u.eq_inl_add_inr ▸ Submodule.add_mem_sup ⟨u.fst, rfl⟩ ⟨u.snd, rfl⟩
  constructor
  · rintro ⟨hcomm, hjordan⟩
    have h1 := (unifiedProd_mul_comm_iff Ω).mp hcomm
    have ⟨h2, h3⟩ := (jordan_inl_inr_iff Ω).mp fun a x ↦ hjordan _ _
    have ⟨h4, h5⟩ := (jordan_inr_inl_iff Ω).mp fun a x ↦ hjordan _ _
    have ⟨h6, h7⟩ := (jordan_inr_inr_iff Ω h1).mp fun x y ↦ hjordan _ _
    let : NonUnitalNonAssocCommRing (UnifiedProd Ω) :=
      { (inferInstance : NonUnitalNonAssocRing (UnifiedProd Ω)) with mul_comm := hcomm }
    have h8_all := (isCommJordan_iff_polarizationMap_sum_eq_zero hsup
      (fun α _ β _ ↦ sub_eq_zero.mpr (hjordan α β))).mp (isCommJordan_of_jordan_eq hjordan)
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun a b x y ↦
      h8_all (.inl Ω a) ⟨a, rfl⟩ (.inl Ω b) ⟨b, rfl⟩ (.inr Ω x) ⟨x, rfl⟩ (.inr Ω y) ⟨y, rfl⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hcomm := (unifiedProd_mul_comm_iff Ω).mpr h1
    let : NonUnitalNonAssocCommRing (UnifiedProd Ω) :=
      { (inferInstance : NonUnitalNonAssocRing (UnifiedProd Ω)) with mul_comm := hcomm }
    have h23 := (jordan_inl_inr_iff Ω).mpr ⟨h2, h3⟩
    have h45 := (jordan_inr_inl_iff Ω).mpr ⟨h4, h5⟩
    have h67 := (jordan_inr_inr_iff Ω h1).mpr ⟨h6, h7⟩
    have hJ : ∀ α ∈ (LinearMap.range (UnifiedProd.inl Ω) : Set (UnifiedProd Ω)) ∪
        (LinearMap.range (UnifiedProd.inr Ω) : Set (UnifiedProd Ω)),
        ∀ β ∈ (LinearMap.range (UnifiedProd.inl Ω) : Set (UnifiedProd Ω)) ∪
        (LinearMap.range (UnifiedProd.inr Ω) : Set (UnifiedProd Ω)),
        associator (α * α) β α = 0 := by
      rintro α (⟨a, rfl⟩ | ⟨x, rfl⟩) β (⟨b, rfl⟩ | ⟨y, rfl⟩)
      · exact sub_eq_zero.mpr (by
          simp only [UnifiedProd.inl_mul_inl]
          exact congrArg (UnifiedProd.inl Ω) (jordan_eq_of_isCommJordan a b))
      · exact sub_eq_zero.mpr (h23 a y)
      · exact sub_eq_zero.mpr (h45 b x)
      · exact sub_eq_zero.mpr (h67 x y)
    have : IsCommJordan (UnifiedProd Ω) :=
      (isCommJordan_iff_polarizationMap_sum_eq_zero hsup hJ).mpr
        fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ _ ⟨x, hx⟩ _ ⟨y, hy⟩ ↦ ha ▸ hb ▸ hx ▸ hy ▸ h8 a b x y
    exact ⟨hcomm, fun u v ↦ jordan_eq_of_isCommJordan u v⟩

end CharacterizationE1E8

/-! ### 4. Spin factors and bicrossed products (matched pairs) -/

section SpinFactorExample

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Extending datum of `k` through `V` for `B`: `x ◁ a = a • x`, `▷ = 0`, `f = B`, `·_V = 0`. -/
def spinFactorExtendingDatum (B : LinearMap.BilinForm k V) : ExtendingDatum k k V where
  rightAct :=
    { toFun := fun x ↦ ⟨⟨fun a ↦ a • x, fun a b ↦ add_smul a b x⟩, fun r a ↦ mul_smul r a x⟩
      map_add' := fun x y ↦ LinearMap.ext fun a ↦ smul_add a x y
      map_smul' := fun r x ↦ LinearMap.ext fun a ↦ smul_comm a r x }
  leftAct := 0
  cocycle := B
  mulV := 0

@[simp, grind =] theorem spinFactorExtendingDatum_rightAct (B : LinearMap.BilinForm k V)
    (x : V) (a : k) : (spinFactorExtendingDatum B).rightAct x a = a • x := rfl
@[simp, grind =] theorem spinFactorExtendingDatum_leftAct (B : LinearMap.BilinForm k V) :
    (spinFactorExtendingDatum B).leftAct = 0 := rfl
@[simp, grind =] theorem spinFactorExtendingDatum_cocycle (B : LinearMap.BilinForm k V) :
    (spinFactorExtendingDatum B).cocycle = B := rfl
@[simp, grind =] theorem spinFactorExtendingDatum_mulV (B : LinearMap.BilinForm k V) :
    (spinFactorExtendingDatum B).mulV = 0 := rfl

/-- When `B` is symmetric, `spinFactorExtendingDatum B` is a Jordan extending structure of `k`
through `V`. -/
def spinFactorJordanStruct (B : LinearMap.BilinForm k V) (hB : B.IsSymm) :
    JordanExtendingStruct k k V where
  toDatum := spinFactorExtendingDatum B
  isJordan := by
    have : Fact B.IsSymm := ⟨hB⟩
    let φ : UnifiedProd (spinFactorExtendingDatum B) ≃ SpinFactor B :=
      ⟨fun u ↦ ⟨u.fst, u.snd⟩, fun x ↦ ⟨x.scalar, x.vec⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hmul : ∀ u v : UnifiedProd (spinFactorExtendingDatum B), φ (u * v) = φ u * φ v :=
      fun u v ↦ SpinFactor.ext (by simp [φ]) (by
        simp only [φ, Equiv.coe_fn_mk, UnifiedProd.mul_snd, spinFactorExtendingDatum_rightAct,
          spinFactorExtendingDatum_mulV, LinearMap.zero_apply, add_zero, SpinFactor.mul_vec]
        exact add_comm _ _)
    exact ⟨fun u v ↦ φ.injective (by rw [hmul, hmul, mul_comm]),
      fun u v ↦ φ.injective (by simp only [hmul]; exact jordan_eq_of_isCommJordan (φ u) (φ v))⟩

/-- Canonical isomorphism `JordanUnifiedProd (spinFactorJordanStruct B hB) ≃ₙₐ[k] SpinFactor B`. -/
def spinFactorUnifiedProdEquiv (B : LinearMap.BilinForm k V) (hB : B.IsSymm) :
    JordanUnifiedProd (spinFactorJordanStruct B hB) ≃ₙₐ[k] SpinFactor B :=
  { toFun := fun u ↦ ⟨u.fst, u.snd⟩, invFun := fun x ↦ .mk' x.scalar x.vec,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun u v ↦ SpinFactor.ext
      (by change u.fst * v.fst + 0 + 0 + B u.snd v.snd = u.fst * v.fst + B u.snd v.snd; simp)
      (by change v.fst • u.snd + u.fst • v.snd + 0 = u.fst • v.snd + v.fst • u.snd
          rw [add_zero, add_comm]),
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem spinFactorUnifiedProdEquiv_scalar (B : LinearMap.BilinForm k V)
    (hB : B.IsSymm) (u : JordanUnifiedProd (spinFactorJordanStruct B hB)) :
    (spinFactorUnifiedProdEquiv B hB u).scalar = u.fst := rfl
@[simp, grind =] theorem spinFactorUnifiedProdEquiv_vec (B : LinearMap.BilinForm k V)
    (hB : B.IsSymm) (u : JordanUnifiedProd (spinFactorJordanStruct B hB)) :
    (spinFactorUnifiedProdEquiv B hB u).vec = u.snd := rfl

/-- Speciality of the spin factor Jordan algebra: when `2` is invertible in `k`,
`SpinFactor B` embeds injectively into `NormSymAlg k (CliffordAlgebra B.toQuadraticMap)`. -/
theorem spinFactor_isSpecial [Invertible (2 : k)] (B : LinearMap.BilinForm k V) (hB : B.IsSymm) :
    ∃ φ : SpinFactor B →ₙₐ[k] NormSymAlg k (CliffordAlgebra B.toQuadraticMap),
      Function.Injective φ := by
  let Q := B.toQuadraticMap
  let φ : SpinFactor B →ₙₐ[k] NormSymAlg k (CliffordAlgebra Q) :=
    { toFun := fun x ↦ NormSymAlg.toNormSym k (algebraMap k _ x.scalar + CliffordAlgebra.ι Q x.vec)
      map_smul' := fun r x ↦ NormSymAlg.ext <| by
        simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_smul,
          SpinFactor.smul_scalar, SpinFactor.smul_vec, smul_eq_mul, map_mul, map_smul,
          Algebra.smul_def, mul_add, MonoidHom.id_apply]
      map_zero' := NormSymAlg.ext (by simp)
      map_add' := fun x y ↦ NormSymAlg.ext <| by
        simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_add,
          SpinFactor.add_scalar, SpinFactor.add_vec, map_add]; abel
      map_mul' := fun x y ↦ NormSymAlg.ext <| by
        simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_mul,
          SpinFactor.mul_scalar, SpinFactor.mul_vec, map_add, map_mul, map_smul]
        have hι : CliffordAlgebra.ι Q x.vec * CliffordAlgebra.ι Q y.vec +
            CliffordAlgebra.ι Q y.vec * CliffordAlgebra.ι Q x.vec =
            algebraMap k (CliffordAlgebra Q) (B x.vec y.vec) +
              algebraMap k (CliffordAlgebra Q) (B x.vec y.vec) := by
          rw [CliffordAlgebra.ι_mul_ι_add_swap, LinearMap.BilinMap.polar_toQuadraticMap,
            hB.eq y.vec x.vec, map_add]
        have hsum :
            (algebraMap k (CliffordAlgebra Q) x.scalar + CliffordAlgebra.ι Q x.vec) *
              (algebraMap k (CliffordAlgebra Q) y.scalar + CliffordAlgebra.ι Q y.vec) +
            (algebraMap k (CliffordAlgebra Q) y.scalar + CliffordAlgebra.ι Q y.vec) *
              (algebraMap k (CliffordAlgebra Q) x.scalar + CliffordAlgebra.ι Q x.vec) =
            (2 : k) • (algebraMap k (CliffordAlgebra Q) x.scalar *
              algebraMap k (CliffordAlgebra Q) y.scalar +
              algebraMap k (CliffordAlgebra Q) (B x.vec y.vec) +
              (x.scalar • CliffordAlgebra.ι Q y.vec + y.scalar • CliffordAlgebra.ι Q x.vec)) := by
          rw [two_smul]
          simp only [add_mul, mul_add, Algebra.smul_def,
            Algebra.commutes y.scalar (algebraMap k (CliffordAlgebra Q) x.scalar),
            Algebra.commutes x.scalar (CliffordAlgebra.ι Q y.vec),
            Algebra.commutes y.scalar (CliffordAlgebra.ι Q x.vec)]
          have h0 : (algebraMap k (CliffordAlgebra Q) (B x.vec y.vec) +
              algebraMap k (CliffordAlgebra Q) (B x.vec y.vec)) -
              (CliffordAlgebra.ι Q x.vec * CliffordAlgebra.ι Q y.vec +
                CliffordAlgebra.ι Q y.vec * CliffordAlgebra.ι Q x.vec) = 0 :=
            sub_eq_zero.mpr hι.symm
          exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h0]; abel)
        rw [hsum, smul_smul, invOf_mul_self, one_smul] }
  refine ⟨φ, fun x y hxy ↦ ?_⟩
  have hcl : algebraMap k (CliffordAlgebra Q) x.scalar + CliffordAlgebra.ι Q x.vec =
      algebraMap k (CliffordAlgebra Q) y.scalar + CliffordAlgebra.ι Q y.vec :=
    congrArg NormSymAlg.ofNormSym hxy
  have hExt :
      algebraMap k (ExteriorAlgebra k V) x.scalar + ExteriorAlgebra.ι k x.vec =
        algebraMap k (ExteriorAlgebra k V) y.scalar + ExteriorAlgebra.ι k y.vec := by
    have h := congrArg (CliffordAlgebra.equivExterior Q) hcl
    rw [map_add, map_add] at h
    have h1 : ∀ c : k, CliffordAlgebra.equivExterior Q (algebraMap k _ c) =
        algebraMap k (ExteriorAlgebra k V) c :=
      CliffordAlgebra.changeForm_algebraMap CliffordAlgebra.changeForm.associated_neg_proof
    have h2 : ∀ v : V, CliffordAlgebra.equivExterior Q (CliffordAlgebra.ι Q v) =
        ExteriorAlgebra.ι k v :=
      CliffordAlgebra.changeForm_ι CliffordAlgebra.changeForm.associated_neg_proof
    rwa [h1 x.scalar, h1 y.scalar, h2 x.vec, h2 y.vec] at h
  have hdiff : ExteriorAlgebra.ι k (x.vec - y.vec) =
      algebraMap k (ExteriorAlgebra k V) (y.scalar - x.scalar) := by
    rw [map_sub, map_sub]; exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hExt]; abel)
  obtain ⟨hv, hs⟩ := (ExteriorAlgebra.ι_eq_algebraMap_iff (x.vec - y.vec) (y.scalar - x.scalar)).mp
    hdiff
  exact SpinFactor.ext (sub_eq_zero.mp hs).symm (sub_eq_zero.mp hv)

/-- Simplicity of the spin factor Jordan algebra: over a field `K`, if `B` is symmetric and
nondegenerate and `1 < Module.rank K V`, then every Jordan ideal of `SpinFactor B` is either `⊥` or
`⊤`. -/
theorem spinFactor_simple {K : Type*} [Field K] [Module K V]
    (B : LinearMap.BilinForm K V) [Fact B.IsSymm] (hnd : B.Nondegenerate)
    (hdim : 1 < Module.rank K V) (I : JordanIdeal K (SpinFactor B)) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have hI1 : I.1 ≠ ⊥ := fun h ↦ hI (JordanIdeal.val_inj.mp h)
    have hnot : ¬ (Module.rank K V ≤ 1) := not_le.mpr hdim
    rw [rank_le_one_iff] at hnot
    push Not at hnot
    obtain ⟨u₁, hu₁⟩ := hnot 0
    have hu1_ne : u₁ ≠ 0 := fun h0 ↦ hu₁ 0 (by rw [smul_zero, h0])
    obtain ⟨u₂, hu₂⟩ := hnot u₁
    have hli : LinearIndependent K ![u₁, u₂] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        exact hu₂ (-(g 1)⁻¹ * g 0) (by
          have h'' := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
          simpa [smul_smul, inv_mul_cancel₀ h1, neg_mul, smul_neg] using h''.symm)
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hg; exact (smul_eq_zero.mp hg).resolve_right hu1_ne
      fin_cases i <;> assumption
    exact JordanIdeal.val_inj.mp
      (SpinFactor.ideal_eq_top_of_ne_bot hnd.1 ⟨u₁, u₂, hli⟩ hI1 fun x hx y ↦ I.mul_mem_right hx y)

end SpinFactorExample

section BicrossedExample
variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- Transport `Ω.rightAct : V →ₗ[k] A →ₗ[k] V` to the bilinear algebra
`LinearMap.BilinAlg Ω.mulV`. -/
def ExtendingDatum.bilinRightAct (Ω : ExtendingDatum k A V) :
    LinearMap.BilinAlg Ω.mulV →ₗ[k] A →ₗ[k] LinearMap.BilinAlg Ω.mulV where
  toFun x :=
    { toFun := fun a ↦ ⟨Ω.rightAct x.val a⟩
      map_add' := fun a b ↦ LinearMap.BilinAlg.ext (map_add (Ω.rightAct x.val) a b)
      map_smul' := fun r a ↦ LinearMap.BilinAlg.ext (map_smul (Ω.rightAct x.val) r a) }
  map_add' x y := LinearMap.ext fun a ↦ LinearMap.BilinAlg.ext <| by
    change Ω.rightAct (x.val + y.val) a = Ω.rightAct x.val a + Ω.rightAct y.val a
    rw [map_add, LinearMap.add_apply]
  map_smul' r x := LinearMap.ext fun a ↦ LinearMap.BilinAlg.ext <| by
    change Ω.rightAct (r • x.val) a = r • Ω.rightAct x.val a
    rw [map_smul, LinearMap.smul_apply]

/-- Transport `Ω.leftAct : V →ₗ[k] A →ₗ[k] A` to `LinearMap.BilinAlg Ω.mulV`. -/
def ExtendingDatum.bilinLeftAct (Ω : ExtendingDatum k A V) :
    LinearMap.BilinAlg Ω.mulV →ₗ[k] A →ₗ[k] A where
  toFun x := Ω.leftAct x.val
  map_add' x y := by
    change Ω.leftAct (x.val + y.val) = Ω.leftAct x.val + Ω.leftAct y.val
    exact map_add Ω.leftAct x.val y.val
  map_smul' r x := by
    change Ω.leftAct (r • x.val) = r • Ω.leftAct x.val
    exact map_smul Ω.leftAct r x.val

@[simp, grind =] theorem ExtendingDatum.bilinRightAct_apply (Ω : ExtendingDatum k A V)
    (x : LinearMap.BilinAlg Ω.mulV) (a : A) :
    (Ω.bilinRightAct x a).val = Ω.rightAct x.val a := rfl

@[simp, grind =] theorem ExtendingDatum.bilinLeftAct_apply (Ω : ExtendingDatum k A V)
    (x : LinearMap.BilinAlg Ω.mulV) (a : A) :
    Ω.bilinLeftAct x a = Ω.leftAct x.val a := rfl

/-- Commutative nonassociative ring structure on `LinearMap.BilinAlg mulV` when `mulV` is
symmetric. -/
@[instance_reducible]
def bilinAlgCommRingOfSymm (mulV : V →ₗ[k] V →ₗ[k] V)
    (hcomm : ∀ x y : V, mulV x y = mulV y x) :
    NonUnitalNonAssocCommRing (LinearMap.BilinAlg mulV) where
  __ := (inferInstance : NonUnitalNonAssocRing (LinearMap.BilinAlg mulV))
  mul_comm x y := LinearMap.BilinAlg.ext (hcomm x.val y.val)

/-- When `Ω.cocycle = 0` and `(V, Ω.mulV)` is symmetric, `UnifiedProd Ω` is multiplicatively and
linearly equivalent to `CommJordan.Bicrossed Ω.bilinRightAct Ω.bilinLeftAct`. -/
private def unifiedProdEquivBicrossedBilin (Ω : ExtendingDatum k A V) (hf : Ω.cocycle = 0)
    (hcomm : ∀ x y : V, Ω.mulV x y = Ω.mulV y x) :
    let _ := bilinAlgCommRingOfSymm Ω.mulV hcomm
    UnifiedProd Ω ≃ₙₐ[k] CommJordan.Bicrossed Ω.bilinRightAct Ω.bilinLeftAct :=
  let _ := bilinAlgCommRingOfSymm Ω.mulV hcomm
  { toFun := fun u ↦ ⟨u.fst, ⟨u.snd⟩⟩
    invFun := fun w ↦ ⟨w.fst, w.snd.val⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun u v ↦ Bicrossed.ext
      (by simp [UnifiedProd.mul_fst, Bicrossed.mul_fst, hf])
      (LinearMap.BilinAlg.ext (by
        simp [UnifiedProd.mul_snd, Bicrossed.mul_snd, LinearMap.BilinAlg.mul_val]))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Example `\exlabel{bicrossed}` (general `mulV` form): when `Ω.cocycle = 0`, `Ω` is a Jordan
extending structure of `A` through `V` if and only if `Ω.mulV` makes `LinearMap.BilinAlg Ω.mulV`
a commutative Jordan algebra and `(bilinRightAct, bilinLeftAct)` is a canonical
`CommJordan.IsMatchedPair`. -/
theorem isJordanExtendingStruct_of_cocycle_eq_zero_iff [IsCommJordan A]
    (Ω : ExtendingDatum k A V) (hf : Ω.cocycle = 0) :
    IsJordanExtendingStruct Ω ↔
      ∃ hcomm : (∀ x y : V, Ω.mulV x y = Ω.mulV y x),
        let _ := bilinAlgCommRingOfSymm Ω.mulV hcomm
        IsCommJordan (LinearMap.BilinAlg Ω.mulV) ∧
          CommJordan.IsMatchedPair Ω.bilinRightAct Ω.bilinLeftAct := by
  constructor
  · intro hΩ
    have hE := (isJordanExtendingStruct_iff_E1_to_E8 Ω).mp hΩ
    have hcomm : ∀ x y : V, Ω.mulV x y = Ω.mulV y x := hE.1.2
    let _ := bilinAlgCommRingOfSymm Ω.mulV hcomm
    have hjV : IsCommJordan (LinearMap.BilinAlg Ω.mulV) :=
      isCommJordan_of_jordan_eq fun x y ↦ LinearMap.BilinAlg.ext <| by
        simpa [hf, hcomm y.val x.val] using hE.2.2.2.2.2.2.1 x.val y.val
    let e := unifiedProdEquivBicrossedBilin Ω hf hcomm
    have hjB : IsCommJordan (CommJordan.Bicrossed Ω.bilinRightAct Ω.bilinLeftAct) :=
      isCommJordan_of_jordan_eq fun u v ↦ by
        rw [← e.apply_symm_apply u, ← e.apply_symm_apply v]
        simpa only [map_mul] using congrArg e (hΩ.2 (e.symm u) (e.symm v))
    exact ⟨hcomm, hjV, (CommJordan.isMatchedPair_iff_isCommJordan_bicrossed).mpr hjB⟩
  · rintro ⟨hcomm, hjV, hMP⟩
    let _ := bilinAlgCommRingOfSymm Ω.mulV hcomm
    have hjB : IsCommJordan (CommJordan.Bicrossed Ω.bilinRightAct Ω.bilinLeftAct) :=
      (CommJordan.isMatchedPair_iff_isCommJordan_bicrossed).mp hMP
    let e := unifiedProdEquivBicrossedBilin Ω hf hcomm
    refine ⟨fun u v ↦ e.injective (by rw [map_mul, map_mul, mul_comm]),
      fun u v ↦ e.injective ?_⟩
    simp only [map_mul]
    exact jordan_eq_of_isCommJordan (e u) (e v)

end BicrossedExample

section BicrossedAlgV
variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [NonUnitalNonAssocCommRing V] [Module k V]

/-- Example `\exlabel{bicrossed}` (bundled Jordan algebra `V` form): when `V` carries a
`NonUnitalNonAssocCommRing` structure, `Ω.cocycle = 0`, and `Ω.mulV = LinearMap.mul k V`, `Ω` is a
Jordan extending structure iff `V` is a commutative Jordan algebra and
`(Ω.rightAct, Ω.leftAct)` is a canonical `CommJordan.IsMatchedPair`. -/
theorem isJordanExtendingStruct_iff_isCommJordan_and_isMatchedPair [IsCommJordan A]
    [IsScalarTower k V V] [SMulCommClass k V V]
    (Ω : ExtendingDatum k A V) (hf : Ω.cocycle = 0) (hmul : Ω.mulV = LinearMap.mul k V) :
    IsJordanExtendingStruct Ω ↔
      IsCommJordan V ∧ CommJordan.IsMatchedPair Ω.rightAct Ω.leftAct := by
  let e : UnifiedProd Ω ≃ₙₐ[k] CommJordan.Bicrossed Ω.rightAct Ω.leftAct :=
    { toFun := fun u ↦ ⟨u.fst, u.snd⟩
      invFun := fun w ↦ ⟨w.fst, w.snd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun u v ↦ Bicrossed.ext
        (by simp [UnifiedProd.mul_fst, Bicrossed.mul_fst, hf])
        (by simp [UnifiedProd.mul_snd, Bicrossed.mul_snd, hmul])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  constructor
  · intro hΩ
    have hE := (isJordanExtendingStruct_iff_E1_to_E8 Ω).mp hΩ
    have hjV : IsCommJordan V := isCommJordan_of_jordan_eq fun x y ↦ by
      simpa [hf, hmul, mul_comm y x] using hE.2.2.2.2.2.2.1 x y
    have hjB : IsCommJordan (CommJordan.Bicrossed Ω.rightAct Ω.leftAct) :=
      isCommJordan_of_jordan_eq fun u v ↦ by
        rw [← e.apply_symm_apply u, ← e.apply_symm_apply v]
        simpa only [map_mul] using congrArg e (hΩ.2 (e.symm u) (e.symm v))
    exact ⟨hjV, (CommJordan.isMatchedPair_iff_isCommJordan_bicrossed).mpr hjB⟩
  · rintro ⟨hjV, hMP⟩
    have hjB : IsCommJordan (CommJordan.Bicrossed Ω.rightAct Ω.leftAct) :=
      (CommJordan.isMatchedPair_iff_isCommJordan_bicrossed).mp hMP
    refine ⟨fun u v ↦ e.injective (by rw [map_mul, map_mul, mul_comm]),
      fun u v ↦ e.injective ?_⟩
    simp only [map_mul]
    exact jordan_eq_of_isCommJordan (e u) (e v)

/-- Canonical `A`-stabilizing isomorphism between a zero-cocycle unified product and
`CommJordan.Bicrossed Ω.toDatum.rightAct Ω.toDatum.leftAct`. -/
def jordanUnifiedProdBicrossedEquiv [IsScalarTower k V V] [SMulCommClass k V V]
    (Ω : JordanExtendingStruct k A V) (hf : Ω.toDatum.cocycle = 0)
    (hmul : Ω.toDatum.mulV = LinearMap.mul k V) :
    JordanUnifiedProd Ω ≃ₙₐ[k] CommJordan.Bicrossed Ω.toDatum.rightAct Ω.toDatum.leftAct where
  toFun u := ⟨u.fst, u.snd⟩
  invFun w := JordanUnifiedProd.mk' w.fst w.snd
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' u v := Bicrossed.ext
    (by simp [JordanUnifiedProd.mul_fst, Bicrossed.mul_fst, hf])
    (by simp [JordanUnifiedProd.mul_snd, Bicrossed.mul_snd, hmul])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem jordanUnifiedProdBicrossedEquiv_iA [IsScalarTower k V V]
    [SMulCommClass k V V] (Ω : JordanExtendingStruct k A V)
    (hf : Ω.toDatum.cocycle = 0) (hmul : Ω.toDatum.mulV = LinearMap.mul k V) (a : A) :
    jordanUnifiedProdBicrossedEquiv Ω hf hmul (JordanUnifiedProd.iA Ω a) =
      CommJordan.Bicrossed.inl Ω.toDatum.rightAct Ω.toDatum.leftAct a := rfl

end BicrossedAlgV

end Papers.arxiv_2107_04970
