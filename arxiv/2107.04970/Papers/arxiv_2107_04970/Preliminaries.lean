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

public import PaperLib.Algebra.Jordan.Bimodule
public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import PaperLib.Algebra.NonAssociative.Division

/-!
# Preliminaries for Unified Products and Extensions of Jordan Algebras

Foundational definitions and preliminary results from Section 1 of A. L. Agore and G. Militaru,
*Unified products for Jordan algebras. Applications* (`arXiv:2107.04970v4`):

1. **Polarization map and sum criterion**: the polarization map
   `P(x, y, z) = (x^2, y, z) + 2 • (x * z, y, x)`, its vanishing in commutative Jordan algebras
   when `2` is invertible, and the characterization of the Jordan identity on a sum of two
   submodules `A ⊔ V = ⊤`.
2. **Jordan actions**: equivalence of canonical `CommJordan.IsLeftAction` /
   `CommJordan.IsRightAction` (from `PaperLib.Algebra.Jordan.Bimodule`) with Jacobson
   representations into `Module.End k V`, and induced left actions from morphisms into
   `NormSymAlg k (Module.End k V)`.
3. **Extensions of Jordan algebras**: bundled short exact sequences `0 → A → E → V → 0`
   (`JordanExtension`), cohomologous extensions, the Short Five Lemma upgrading any commuting
   morphism to a `NonUnitalAlgEquiv`, and the classifying quotient `JordanExt`.

## Main declarations

- **Polarization**: `polarizationMap`, `polarizationMap_def`, `polarizationMap_apply`,
  `two_nsmul_polarizationMap_eq_zero`, `polarizationMap_eq_zero`,
  `polarizationMap_eq_zero_of_two_ne_zero`, `isCommJordan_iff_polarizationMap_sum_eq_zero`
- **Jordan actions**: `leftJordanActionEquivJacobsonRep`, `rightJordanActionEquivJacobsonRep`,
  `normSymAlgHom_mul_apply`, `normSymAlgHom_mul_self_apply`,
  `isLeftAction_of_normSymAlgHom` (building on canonical `CommJordan.IsRightAction`,
  `CommJordan.IsLeftAction`, `CommJordan.regLeftAction`, `CommJordan.dualLeftAction`)
- **Extensions**: `bijective_of_exact_comm`, `JordanExtension`, `JordanExtension.Cohomologous`,
  `JordanExtension.equivOfComm`, `JordanExtension.setoid`, `JordanExt`

## Source correspondence

- `main.tex` (Section 1, ``):
  - ``, `` — `polarizationMap`,
    `two_nsmul_polarizationMap_eq_zero`, `polarizationMap_eq_zero`,
    `polarizationMap_eq_zero_of_two_ne_zero`
  - ``, `` —
    `isCommJordan_iff_polarizationMap_sum_eq_zero`
  - ``, ``, `` —
    `CommJordan.IsRightAction`, `CommJordan.IsLeftAction`
  - `` — `CommJordan.regLeftAction`,
    `CommJordan.isLeftAction_regLeftAction`, `CommJordan.dualLeftAction`,
    `CommJordan.isLeftAction_dualLeftAction`
  - `` — `CommJordan.isRightAction_iff_isLeftAction_flip`,
    `leftJordanActionEquivJacobsonRep`, `rightJordanActionEquivJacobsonRep`,
    `normSymAlgHom_mul_apply`, `normSymAlgHom_mul_self_apply`,
    `isLeftAction_of_normSymAlgHom`
  - ``, `` — `JordanExtension`,
    `JordanExtension.Cohomologous`, `bijective_of_exact_comm`, `JordanExtension.equivOfComm`,
    `JordanExtension.setoid`, `JordanExt`

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

/-! ### 1. Polarization map and Jordan identity on a sum of submodules -/

section Polarization

/-- The polarization map `P(x, y, z) = (x^2, y, z) + 2 • (x * z, y, x)` of a nonassociative
ring `A`. -/
def polarizationMap {A : Type*} [NonUnitalNonAssocRing A] (x y z : A) : A :=
  associator (x * x) y z + (2 : ℕ) • associator (x * z) y x

/-- Definitional equation for `polarizationMap`. -/
theorem polarizationMap_def {A : Type*} [NonUnitalNonAssocRing A] (x y z : A) :
    polarizationMap x y z = associator (x * x) y z + (2 : ℕ) • associator (x * z) y x := rfl

/-- Evaluation formula for `polarizationMap` in terms of associators. -/
@[simp, grind =]
theorem polarizationMap_apply {A : Type*} [NonUnitalNonAssocRing A] (x y z : A) :
    polarizationMap x y z = associator (x * x) y z + (2 : ℕ) • associator (x * z) y x := rfl

private lemma jordan_associator_eq_zero {A : Type*} [NonUnitalNonAssocCommRing A] [IsCommJordan A]
    (a b : A) : associator (a * a) b a = 0 := by
  rw [associator_apply, sub_eq_zero]
  have h := IsCommJordan.lmul_comm_rmul_rmul a b
  rw [mul_comm (a * b) (a * a), mul_comm a b, mul_comm b (a * a), mul_comm a (a * a * b)] at h
  exact h.symm

private lemma isCommJordan_of_associator_eq_zero {A : Type*} [NonUnitalNonAssocCommRing A]
    (h : ∀ a b : A, associator (a * a) b a = 0) : IsCommJordan A where
  lmul_comm_rmul_rmul a b := by
    have h0 := sub_eq_zero.mp (h a b)
    calc a * b * (a * a) = a * a * (b * a) := by rw [mul_comm (a * b) (a * a), mul_comm a b]
      _ = a * a * b * a := h0.symm
      _ = a * (b * (a * a)) := by rw [mul_comm (a * a * b) a, mul_comm (a * a) b]

private lemma associator_sq_add {A : Type*} [NonUnitalNonAssocCommRing A] (a x y : A) :
    associator ((a + x) * (a + x)) y (a + x) =
      associator (a * a) y a + associator (x * x) y x +
        polarizationMap a y x + polarizationMap x y a := by
  simp only [polarizationMap_def, associator_apply, add_mul, mul_add, two_nsmul]
  rw [mul_comm x a]
  abel

private lemma associator_sq_sub {A : Type*} [NonUnitalNonAssocCommRing A] (a x y : A) :
    associator ((a - x) * (a - x)) y (a - x) =
      associator (a * a) y a - associator (x * x) y x -
        polarizationMap a y x + polarizationMap x y a := by
  have h := associator_sq_add a (-x) y
  rw [← sub_eq_add_neg] at h
  rw [h]
  simp only [polarizationMap_def, associator_apply, neg_mul, mul_neg, neg_neg, two_nsmul]
  abel

/-- In any commutative Jordan ring, `2 • P(x, y, z) = 0`. -/
theorem two_nsmul_polarizationMap_eq_zero {A : Type*} [NonUnitalNonAssocCommRing A]
    [IsCommJordan A] (x y z : A) : (2 : ℕ) • polarizationMap x y z = 0 := by
  have hadd := associator_sq_add x z y
  have hsub := associator_sq_sub x z y
  rw [jordan_associator_eq_zero (x + z) y, jordan_associator_eq_zero x y,
    jordan_associator_eq_zero z y, zero_add, zero_add] at hadd
  rw [jordan_associator_eq_zero (x - z) y, jordan_associator_eq_zero x y,
    jordan_associator_eq_zero z y, sub_zero, zero_sub] at hsub
  have hdiff : polarizationMap x y z + polarizationMap z y x -
      (-polarizationMap x y z + polarizationMap z y x) = 0 := by
    rw [← hadd, ← hsub, sub_self]
  rw [two_nsmul]
  calc polarizationMap x y z + polarizationMap x y z
      = polarizationMap x y z + polarizationMap z y x -
          (-polarizationMap x y z + polarizationMap z y x) := by abel
    _ = 0 := hdiff

/-- In a commutative Jordan algebra over a commutative ring `k` with `Invertible (2 : k)`,
the polarization map vanishes identically: `(x^2, y, z) + 2 • (x * z, y, x) = 0`. -/
theorem polarizationMap_eq_zero {k A : Type*} [CommRing k] [Invertible (2 : k)]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A] (x y z : A) :
    polarizationMap x y z = 0 := by
  have h := congrArg (⅟(2 : k) • ·) (two_nsmul_polarizationMap_eq_zero x y z)
  simpa [← Nat.cast_smul_eq_nsmul k, smul_smul] using h

/-- Over a field `k` with `(2 : k) ≠ 0`, the polarization map of any commutative Jordan `k`-algebra
vanishes identically. -/
theorem polarizationMap_eq_zero_of_two_ne_zero {k A : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A] (x y z : A) :
    polarizationMap x y z = 0 := by
  have : Invertible (2 : k) := invertibleOfNonzero h2
  exact polarizationMap_eq_zero (k := k) x y z

private lemma polarizationMap_add_mid {A : Type*} [NonUnitalNonAssocRing A] (x y₁ y₂ z : A) :
    polarizationMap x (y₁ + y₂) z = polarizationMap x y₁ z + polarizationMap x y₂ z := by
  simp only [polarizationMap_def, associator_apply, mul_add, add_mul, two_nsmul]
  abel

/-- Let `W` be a commutative nonassociative `k`-algebra written as a sum `A ⊔ V = ⊤` of two
submodules such that the Jordan identity `(α^2, β, α) = 0` holds for all `α, β ∈ A ∪ V`. Then `W`
is a commutative Jordan algebra if and only if
`P(a, b, x) + P(x, b, a) + P(a, y, x) + P(x, y, a) = 0` for all `a, b ∈ A` and `x, y ∈ V`. -/
theorem isCommJordan_iff_polarizationMap_sum_eq_zero {k W : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing W] [Module k W] {A V : Submodule k W} (hAV : A ⊔ V = ⊤)
    (hJ : ∀ α ∈ (A : Set W) ∪ (V : Set W), ∀ β ∈ (A : Set W) ∪ (V : Set W),
      associator (α * α) β α = 0) :
    IsCommJordan W ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ V, ∀ y ∈ V,
        polarizationMap a b x + polarizationMap x b a +
          polarizationMap a y x + polarizationMap x y a = 0 := by
  have hsum : ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ V, ∀ y ∈ V,
      associator ((a + x) * (a + x)) (b + y) (a + x) =
        polarizationMap a b x + polarizationMap x b a +
          polarizationMap a y x + polarizationMap x y a := by
    intro a ha b hb x hx y hy
    have h1 := associator_sq_add a x (b + y)
    have haa : associator (a * a) (b + y) a = 0 := by
      have hba := hJ a (Or.inl ha) b (Or.inl hb)
      have hya := hJ a (Or.inl ha) y (Or.inr hy)
      simp only [associator_apply, mul_add, add_mul] at hba hya ⊢
      calc a * a * b * a + a * a * y * a - (a * a * (b * a) + a * a * (y * a))
          = (a * a * b * a - a * a * (b * a)) + (a * a * y * a - a * a * (y * a)) := by abel
        _ = 0 + 0 := by rw [hba, hya]
        _ = 0 := add_zero 0
    have hxx : associator (x * x) (b + y) x = 0 := by
      have hbx := hJ x (Or.inr hx) b (Or.inl hb)
      have hyx := hJ x (Or.inr hx) y (Or.inr hy)
      simp only [associator_apply, mul_add, add_mul] at hbx hyx ⊢
      calc x * x * b * x + x * x * y * x - (x * x * (b * x) + x * x * (y * x))
          = (x * x * b * x - x * x * (b * x)) + (x * x * y * x - x * x * (y * x)) := by abel
        _ = 0 + 0 := by rw [hbx, hyx]
        _ = 0 := add_zero 0
    rw [haa, hxx, zero_add, zero_add, polarizationMap_add_mid, polarizationMap_add_mid] at h1
    rw [h1]
    abel
  constructor
  · intro hW a ha b hb x hx y hy
    rw [← hsum a ha b hb x hx y hy]
    exact jordan_associator_eq_zero (a + x) (b + y)
  · intro hP
    refine isCommJordan_of_associator_eq_zero fun X Y ↦ ?_
    have hX : X ∈ A ⊔ V := hAV ▸ Submodule.mem_top
    have hY : Y ∈ A ⊔ V := hAV ▸ Submodule.mem_top
    obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp hY
    rw [hsum a ha b hb x hx y hy]
    exact hP a ha b hb x hx y hy

end Polarization

/-! ### 2. Jordan actions and Jacobson representations -/

section JordanActions

open PaperLib

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- Bijection between left Jordan actions `CommJordan.IsLeftAction` of `A` on `V` and Jacobson
representations `φ : A →ₗ[k] Module.End k V` satisfying
`φ a * φ (a * a) = φ (a * a) * φ a`. -/
def leftJordanActionEquivJacobsonRep :
    { act : A →ₗ[k] V →ₗ[k] V // CommJordan.IsLeftAction act } ≃
      { φ : A →ₗ[k] Module.End k V // ∀ a : A, φ a * φ (a * a) = φ (a * a) * φ a } where
  toFun act := ⟨act.1, fun a ↦ LinearMap.ext fun x ↦ act.2 a x⟩
  invFun φ := ⟨φ.1, fun a x ↦ DFunLike.congr_fun (φ.2 a) x⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem leftJordanActionEquivJacobsonRep_apply
    (act : { act : A →ₗ[k] V →ₗ[k] V // CommJordan.IsLeftAction act }) :
    (leftJordanActionEquivJacobsonRep act).1 = act.1 := rfl

@[simp, grind =]
theorem leftJordanActionEquivJacobsonRep_symm_apply
    (φ : { φ : A →ₗ[k] Module.End k V // ∀ a : A, φ a * φ (a * a) = φ (a * a) * φ a }) :
    (leftJordanActionEquivJacobsonRep.symm φ).1 = φ.1 := rfl

/-- Bijection between right Jordan actions `CommJordan.IsRightAction` of `A` on `V` and Jacobson
representations `φ : A →ₗ[k] Module.End k V` satisfying
`φ a * φ (a * a) = φ (a * a) * φ a`. -/
def rightJordanActionEquivJacobsonRep :
    { act : V →ₗ[k] A →ₗ[k] V // CommJordan.IsRightAction act } ≃
      { φ : A →ₗ[k] Module.End k V // ∀ a : A, φ a * φ (a * a) = φ (a * a) * φ a } where
  toFun act := ⟨act.1.flip, fun a ↦ LinearMap.ext fun x ↦ act.2 x a⟩
  invFun φ := ⟨φ.1.flip, fun x a ↦ DFunLike.congr_fun (φ.2 a) x⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem rightJordanActionEquivJacobsonRep_apply
    (act : { act : V →ₗ[k] A →ₗ[k] V // CommJordan.IsRightAction act }) :
    (rightJordanActionEquivJacobsonRep act).1 = act.1.flip := rfl

@[simp, grind =]
theorem rightJordanActionEquivJacobsonRep_symm_apply
    (φ : { φ : A →ₗ[k] Module.End k V // ∀ a : A, φ a * φ (a * a) = φ (a * a) * φ a }) :
    (rightJordanActionEquivJacobsonRep.symm φ).1 = φ.1.flip := rfl

/-- Explicit action identity for a Jordan morphism `φ : A →ₙₐ[k] NormSymAlg k (Module.End k V)`:
`(a * b) ▷ x = ⅟(2 : k) • (a ▷ (b ▷ x) + b ▷ (a ▷ x))`. -/
theorem normSymAlgHom_mul_apply [Invertible (2 : k)]
    (φ : A →ₙₐ[k] NormSymAlg k (Module.End k V)) (a b : A) (x : V) :
    NormSymAlg.ofNormSym (φ (a * b)) x =
      ⅟(2 : k) • (NormSymAlg.ofNormSym (φ a) (NormSymAlg.ofNormSym (φ b) x) +
        NormSymAlg.ofNormSym (φ b) (NormSymAlg.ofNormSym (φ a) x)) := by
  rw [map_mul, NormSymAlg.mul_def]
  rfl

/-- Specialization of `normSymAlgHom_mul_apply` to squares: `(a * a) ▷ x = a ▷ (a ▷ x)`. -/
theorem normSymAlgHom_mul_self_apply [Invertible (2 : k)]
    (φ : A →ₙₐ[k] NormSymAlg k (Module.End k V)) (a : A) (x : V) :
    NormSymAlg.ofNormSym (φ (a * a)) x =
      NormSymAlg.ofNormSym (φ a) (NormSymAlg.ofNormSym (φ a) x) := by
  rw [map_mul, NormSymAlg.ofNormSym_mul_self]
  rfl

/-- Any non-unital algebra homomorphism `φ : A →ₙₐ[k] NormSymAlg k (Module.End k V)` induces a
left Jordan action `CommJordan.IsLeftAction` of `A` on `V` via `a ↦ NormSymAlg.ofNormSym (φ a)`. -/
theorem isLeftAction_of_normSymAlgHom [Invertible (2 : k)]
    (φ : A →ₙₐ[k] NormSymAlg k (Module.End k V)) :
    CommJordan.IsLeftAction
      ((NormSymAlg.linearEquiv k (A := Module.End k V)).symm.toLinearMap.comp
        (φ : A →ₗ[k] NormSymAlg k (Module.End k V))) := by
  intro a x
  change NormSymAlg.ofNormSym (φ a) (NormSymAlg.ofNormSym (φ (a * a)) x) =
    NormSymAlg.ofNormSym (φ (a * a)) (NormSymAlg.ofNormSym (φ a) x)
  simp only [normSymAlgHom_mul_self_apply]

end JordanActions

/-! ### 3. Extensions of Jordan algebras and Short Five Lemma -/

section Extensions

universe w u

/-- Short Five Lemma for exact sequences of non-unital algebras: any morphism `φ : E₁ →ₙₐ[k] E₂`
between exact sequences `0 → A → E₁ → V → 0` and `0 → A → E₂ → V → 0` that stabilizes `A` and
co-stabilizes `V` is bijective. -/
theorem bijective_of_exact_comm {k A V E₁ E₂ : Type*} [CommRing k]
    [NonUnitalNonAssocRing A] [Module k A]
    [NonUnitalNonAssocRing V] [Module k V]
    [NonUnitalNonAssocRing E₁] [Module k E₁]
    [NonUnitalNonAssocRing E₂] [Module k E₂]
    {i₁ : A →ₙₐ[k] E₁} {p₁ : E₁ →ₙₐ[k] V}
    {i₂ : A →ₙₐ[k] E₂} {p₂ : E₂ →ₙₐ[k] V}
    (hp₁ : Function.Surjective p₁)
    (hex₁ : ∀ e, p₁ e = 0 ↔ e ∈ Set.range i₁)
    (hi₂ : Function.Injective i₂)
    (hex₂ : ∀ e, p₂ e = 0 ↔ e ∈ Set.range i₂)
    (φ : E₁ →ₙₐ[k] E₂) (hleft : ∀ a, φ (i₁ a) = i₂ a) (hright : ∀ e, p₂ (φ e) = p₁ e) :
    Function.Bijective φ := by
  constructor
  · intro x y hxy
    have hp : p₁ (x - y) = 0 := by
      rw [← hright, map_sub, hxy, sub_self, map_zero]
    obtain ⟨a, ha⟩ := (hex₁ (x - y)).mp hp
    have hi2a : i₂ a = 0 := by
      rw [← hleft a, ha, map_sub, hxy, sub_self]
    have ha0 : a = 0 := hi₂ (hi2a.trans (map_zero i₂).symm)
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  · intro y
    obtain ⟨x, hx⟩ := hp₁ (p₂ y)
    have hdiff : p₂ (y - φ x) = 0 := by
      rw [map_sub, hright, hx, sub_self]
    obtain ⟨a, ha⟩ := (hex₂ (y - φ x)).mp hdiff
    refine ⟨x + i₁ a, ?_⟩
    rw [map_add, hleft, ha]
    abel

/-- An extension of a commutative Jordan `k`-algebra `V` by a commutative Jordan `k`-algebra `A`,
consisting of a commutative Jordan `k`-algebra `carrier` fitting into a short exact sequence
`0 → A → carrier → V → 0`. -/
structure JordanExtension (k : Type w) [Field k] (A V : Type u)
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] where
  /-- Underlying carrier type of the extension algebra. -/
  carrier : Type u
  /-- Commutative nonassociative ring structure on `carrier`. -/
  ring : NonUnitalNonAssocCommRing carrier
  /-- `k`-module structure on `carrier`. -/
  mod : Module k carrier
  /-- Right scalar commutativity on `carrier`. -/
  smulComm : SMulCommClass k carrier carrier
  /-- Left scalar tower compatibility on `carrier`. -/
  scalarTower : IsScalarTower k carrier carrier
  /-- Commutative Jordan identity on `carrier`. -/
  jordan : IsCommJordan carrier
  /-- Injective algebra morphism `i : A →ₙₐ[k] carrier`. -/
  inl : A →ₙₐ[k] carrier
  /-- Surjective algebra morphism `p : carrier →ₙₐ[k] V`. -/
  proj : carrier →ₙₐ[k] V
  /-- `inl` is injective. -/
  inl_injective : Function.Injective inl
  /-- `proj` is surjective. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness at the middle term: `ker proj = range inl`. -/
  exact : ∀ e : carrier, proj e = 0 ↔ e ∈ Set.range inl

attribute [instance] JordanExtension.ring JordanExtension.mod JordanExtension.smulComm
  JordanExtension.scalarTower JordanExtension.jordan

namespace JordanExtension

variable {k : Type w} [Field k] {A V : Type u}
  [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
  [IsCommJordan A]
  [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
  [IsCommJordan V]

/-- Two extensions `E₁` and `E₂` of `V` by `A` are *cohomologous* if there exists a morphism
`φ : E₁.carrier →ₙₐ[k] E₂.carrier` stabilizing `A` and co-stabilizing `V`. -/
def Cohomologous (E₁ E₂ : JordanExtension k A V) : Prop :=
  ∃ φ : E₁.carrier →ₙₐ[k] E₂.carrier,
    (∀ a : A, φ (E₁.inl a) = E₂.inl a) ∧ (∀ x : E₁.carrier, E₂.proj (φ x) = E₁.proj x)

/-- Definitional unfolding of `JordanExtension.Cohomologous`. -/
theorem cohomologous_def (E₁ E₂ : JordanExtension k A V) :
    Cohomologous E₁ E₂ =
      ∃ φ : E₁.carrier →ₙₐ[k] E₂.carrier,
        (∀ a : A, φ (E₁.inl a) = E₂.inl a) ∧ (∀ x : E₁.carrier, E₂.proj (φ x) = E₁.proj x) := rfl

/-- Characterization of `JordanExtension.Cohomologous`. -/
@[simp, grind =]
theorem cohomologous_iff (E₁ E₂ : JordanExtension k A V) :
    Cohomologous E₁ E₂ ↔
      ∃ φ : E₁.carrier →ₙₐ[k] E₂.carrier,
        (∀ a : A, φ (E₁.inl a) = E₂.inl a) ∧ (∀ x : E₁.carrier, E₂.proj (φ x) = E₁.proj x) :=
  Iff.rfl

/-- Any algebra morphism `φ : E₁.carrier →ₙₐ[k] E₂.carrier` stabilizing `A` and co-stabilizing `V`
upgrades to a non-unital algebra equivalence `E₁.carrier ≃ₙₐ[k] E₂.carrier`. -/
noncomputable def equivOfComm {E₁ E₂ : JordanExtension k A V}
    (φ : E₁.carrier →ₙₐ[k] E₂.carrier)
    (hleft : ∀ a : A, φ (E₁.inl a) = E₂.inl a)
    (hright : ∀ x : E₁.carrier, E₂.proj (φ x) = E₁.proj x) :
    E₁.carrier ≃ₙₐ[k] E₂.carrier :=
  let e := Equiv.ofBijective φ
    (bijective_of_exact_comm E₁.proj_surjective E₁.exact
      E₂.inl_injective E₂.exact φ hleft hright)
  { e with
    map_mul' := map_mul φ
    map_add' := map_add φ
    map_smul' := map_smul φ }

@[simp, grind =]
theorem equivOfComm_apply {E₁ E₂ : JordanExtension k A V}
    (φ : E₁.carrier →ₙₐ[k] E₂.carrier)
    (hleft : ∀ a : A, φ (E₁.inl a) = E₂.inl a)
    (hright : ∀ x : E₁.carrier, E₂.proj (φ x) = E₁.proj x) (x : E₁.carrier) :
    equivOfComm φ hleft hright x = φ x := rfl

/-- Cohomology of Jordan algebra extensions is reflexive. -/
theorem cohomologous_refl (E : JordanExtension k A V) : Cohomologous E E :=
  ⟨NonUnitalAlgHom.id k E.carrier, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Cohomology of Jordan algebra extensions is symmetric. -/
theorem cohomologous_symm {E₁ E₂ : JordanExtension k A V} (h : Cohomologous E₁ E₂) :
    Cohomologous E₂ E₁ := by
  obtain ⟨φ, hleft, hright⟩ := h
  let e := equivOfComm φ hleft hright
  refine ⟨e.symm.toNonUnitalAlgHom, fun a ↦ ?_, fun y ↦ ?_⟩
  · simp only [NonUnitalAlgEquiv.toNonUnitalAlgHom_apply]
    rw [← hleft a, ← equivOfComm_apply φ hleft hright, e.symm_apply_apply]
  · simp only [NonUnitalAlgEquiv.toNonUnitalAlgHom_apply]
    rw [← hright (e.symm y), ← equivOfComm_apply φ hleft hright, e.apply_symm_apply]

/-- Cohomology of Jordan algebra extensions is transitive. -/
theorem cohomologous_trans {E₁ E₂ E₃ : JordanExtension k A V}
    (h₁₂ : Cohomologous E₁ E₂) (h₂₃ : Cohomologous E₂ E₃) :
    Cohomologous E₁ E₃ := by
  obtain ⟨φ, hl₁, hr₁⟩ := h₁₂
  obtain ⟨ψ, hl₂, hr₂⟩ := h₂₃
  refine ⟨ψ.comp φ, fun a ↦ ?_, fun x ↦ ?_⟩
  · simp only [NonUnitalAlgHom.comp_apply, hl₁, hl₂]
  · simp only [NonUnitalAlgHom.comp_apply, hr₂, hr₁]

/-- Cohomology of extensions is an equivalence relation on `JordanExtension k A V`. -/
theorem equivalence_cohomologous : Equivalence (Cohomologous (k := k) (A := A) (V := V)) :=
  ⟨cohomologous_refl, cohomologous_symm, cohomologous_trans⟩

variable (k A V) in
/-- Setoid of cohomologous extensions of `V` by `A`. -/
def setoid : Setoid (JordanExtension k A V) where
  r := Cohomologous
  iseqv := equivalence_cohomologous

end JordanExtension

/-- The classifying set `Ext(V, A)` of cohomology classes of Jordan algebra extensions of `V`
by `A`. -/
def JordanExt (k : Type w) [Field k] (V A : Type u)
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] : Type (max (u + 1) w) :=
  Quotient (JordanExtension.setoid k A V)

end Extensions

end Papers.arxiv_2107_04970
