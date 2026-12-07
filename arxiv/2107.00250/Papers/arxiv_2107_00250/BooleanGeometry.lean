module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Mundici, "De Finetti for
   mathematics undergraduates", arXiv:2107.00250, https://arxiv.org/abs/2107.00250. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.Atomic
public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_00250.Defs

import Mathlib.Tactic.FinCases

/-!
# Boolean Algebras, Euclidean Cube Geometry, and Free Generators

Formalizes Sections 1.1–1.3 of Daniele Mundici's *"De Finetti for mathematics undergraduates"*
(`arXiv:2107.00250v2`) under standard Lean axioms:
1. **§1.1**: `IsBoolHom`, `IsBoolIso`, equivalence with `BoundedLatticeHom` and `OrderIso`, atomic
   and complement laws (`exists_atom_le`, `atom_le_xor_le_compl`, `le_iff_inf_compl_eq_bot`,
   `isGreatest_disjoint_compl`), and powerset representation (`powersetAtomOrderIso`).
2. **§1.2**: `CubeVertex n = {0, 1}^n` in `EuclideanSpace ℝ (Fin n)` with product order, Boolean
   algebra structure, basis atoms `cubeBasis i`, `geomIso : A ≃o CubeVertex n`, `{0, 1}`-valued
   homomorphisms (`atomEquivBoolHom`, `basisEquivBoolHom`), and inner product evaluation.
3. **§1.3**: the `2^n` miniterm atoms of `FreeBooleanAlgebra (Fin n)`, cardinality maximality
   among `n`-generated Boolean algebras, and the 3-generator FIFA World Cup example (`16 < 256`).

## Main declarations

- `Papers.arxiv_2107_00250.IsBoolHom`, `IsBoolIso`, `boundedLatticeHomEquivBoolHom`,
  `isBoolIso_iff_surjective_and_le_iff`: Boolean homomorphisms and isomorphisms.
- `Papers.arxiv_2107_00250.exists_atom_le`, `atom_le_xor_le_compl`, `le_iff_inf_compl_eq_bot`,
  `powersetAtomOrderIso`, `isBoolIso_powersetAtom`: atomic laws and powerset representation.
- `Papers.arxiv_2107_00250.CubeVertex`, `cubeBasis`, `geomIso`, `atomEquivBoolHom`,
  `basisEquivBoolHom`, `boolToReal_cubeAtomBoolHom_eq_inner`: cube geometry and homomorphisms.
- `Papers.arxiv_2107_00250.freeMiniterm`, `freeMinitermEquivAtom`,
  `natCard_le_freeBooleanAlgebra_of_closure_eq_top`, `fifaEvent_properties`: free generators and
  the 16-element FIFA Club World Cup Boolean algebra.

## Source correspondence

- `main.tex` (`arXiv:2107.00250v2`):
  - ``, ``,
    ``: §1.1 Boolean homomorphisms and powerset representation.
  - ``, ``,
    ``, ``: §1.2 cube representation.
  - ``, ``: §1.3 miniterms and FIFA algebra.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00250

open scoped BigOperators InnerProductSpace

/-! ### §1.1 Boolean algebras, homomorphisms, and powerset representation -/

section Hom
variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- `η : A → B` is a **Boolean homomorphism** if it preserves complements, meets, and joins. -/
def IsBoolHom (η : A → B) : Prop :=
  (∀ x : A, η xᶜ = (η x)ᶜ) ∧ (∀ x y : A, η (x ⊓ y) = η x ⊓ η y) ∧
    (∀ x y : A, η (x ⊔ y) = η x ⊔ η y)
lemma isBoolHom_iff {η : A → B} :
    IsBoolHom η ↔ (∀ x : A, η xᶜ = (η x)ᶜ) ∧ (∀ x y : A, η (x ⊓ y) = η x ⊓ η y) ∧
      (∀ x y : A, η (x ⊔ y) = η x ⊔ η y) := Iff.rfl

lemma IsBoolHom.map_bot {η : A → B} (hη : IsBoolHom η) : η ⊥ = ⊥ := by
  calc η ⊥ = η (⊥ ⊓ ⊥ᶜ) := by simp
    _ = ⊥ := by rw [hη.2.1, hη.1, inf_compl_eq_bot]
lemma IsBoolHom.map_top {η : A → B} (hη : IsBoolHom η) : η ⊤ = ⊤ := by
  calc η ⊤ = η (⊤ ⊔ ⊤ᶜ) := by simp
    _ = ⊤ := by rw [hη.2.2, hη.1, sup_compl_eq_top]
lemma isBoolHom_of_boundedLatticeHom (f : BoundedLatticeHom A B) : IsBoolHom f :=
  ⟨map_compl f, map_inf f, map_sup f⟩

/-- Bundle a Boolean homomorphism `η : A → B` as a `BoundedLatticeHom A B`. -/
def boundedLatticeHomOfIsBoolHom (η : A → B) (hη : IsBoolHom η) : BoundedLatticeHom A B :=
  { toFun := η, map_sup' := hη.2.2, map_inf' := hη.2.1,
    map_top' := hη.map_top, map_bot' := hη.map_bot }
@[simp, grind =] lemma boundedLatticeHomOfIsBoolHom_apply (η : A → B) (hη : IsBoolHom η) (x : A) :
    boundedLatticeHomOfIsBoolHom η hη x = η x := by rfl

/-- `φ : A → B` is a **Boolean isomorphism** if it admits a Boolean homomorphism inverse. -/
def IsBoolIso (φ : A → B) : Prop :=
  IsBoolHom φ ∧ ∃ ψ : B → A, IsBoolHom ψ ∧ Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ
lemma isBoolIso_iff {φ : A → B} :
    IsBoolIso φ ↔ IsBoolHom φ ∧
      ∃ ψ : B → A, IsBoolHom ψ ∧ Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ := Iff.rfl
lemma isBoolIso_of_orderIso (e : A ≃o B) : IsBoolIso e :=
  ⟨⟨map_compl e, map_inf e, map_sup e⟩, e.symm,
    ⟨map_compl e.symm, map_inf e.symm, map_sup e.symm⟩, e.left_inv, e.right_inv⟩

/-- Construct an `OrderIso` from a surjective map satisfying `x ≤ y ↔ φ x ≤ φ y`. -/
noncomputable def orderIsoOfSurjectiveAndLeIff {φ : A → B} (hsurj : Function.Surjective φ)
    (hle : ∀ x y : A, x ≤ y ↔ φ x ≤ φ y) : A ≃o B :=
  OrderIso.ofSurjective
    ⟨⟨φ, fun x y hxy ↦ le_antisymm ((hle x y).mpr hxy.le) ((hle y x).mpr hxy.ge)⟩,
      (hle _ _).symm⟩ hsurj
@[simp, grind =] lemma orderIsoOfSurjectiveAndLeIff_apply {φ : A → B}
    (hsurj : Function.Surjective φ) (hle : ∀ x y : A, x ≤ y ↔ φ x ≤ φ y) (x : A) :
    orderIsoOfSurjectiveAndLeIff hsurj hle x = φ x := by rfl

/-- `φ : A → B` is a Boolean isomorphism iff `φ` is surjective and `∀ x y, x ≤ y ↔ φ x ≤ φ y`. -/
theorem isBoolIso_iff_surjective_and_le_iff {φ : A → B} :
    IsBoolIso φ ↔ Function.Surjective φ ∧ ∀ x y : A, x ≤ y ↔ φ x ≤ φ y := by
  refine ⟨fun ⟨hφ, ψ, hψ, hleft, hright⟩ ↦ ⟨hright.surjective, fun x y ↦ ?_⟩,
    fun ⟨hsurj, hle⟩ ↦ isBoolIso_of_orderIso (orderIsoOfSurjectiveAndLeIff hsurj hle)⟩
  simp_rw [← inf_eq_left]
  refine ⟨fun hxy ↦ by rw [← hφ.2.1, hxy], fun hφxy ↦ ?_⟩
  calc x ⊓ y = ψ (φ x ⊓ φ y) := by rw [hψ.2.1, hleft, hleft]
    _ = x := by rw [hφxy, hleft]
end Hom

/-- Canonical equivalence between `BoundedLatticeHom A B` and `{η : A → B // IsBoolHom η}`. -/
def boundedLatticeHomEquivBoolHom (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] :
    BoundedLatticeHom A B ≃ {η : A → B // IsBoolHom η} :=
  ⟨fun f ↦ ⟨f, isBoolHom_of_boundedLatticeHom f⟩, fun η ↦ boundedLatticeHomOfIsBoolHom η.1 η.2,
    fun _ ↦ by ext; rfl, fun _ ↦ by rfl⟩
@[simp, grind =] lemma coe_boundedLatticeHomEquivBoolHom_apply {A B : Type*} [BooleanAlgebra A]
    [BooleanAlgebra B] (f : BoundedLatticeHom A B) :
    ((boundedLatticeHomEquivBoolHom A B f : {η : A → B // IsBoolHom η}) : A → B) = f := by rfl
@[simp, grind =] lemma boundedLatticeHomEquivBoolHom_symm_apply {A B : Type*} [BooleanAlgebra A]
    [BooleanAlgebra B] (η : {η : A → B // IsBoolHom η}) (x : A) :
    (boundedLatticeHomEquivBoolHom A B).symm η x = η.1 x := by rfl

section AtomicLaws
variable {A : Type*} [BooleanAlgebra A]

/-- Any nonzero element in a finite Boolean algebra dominates at least one atom. -/
theorem exists_atom_le [Finite A] {x : A} (hx : x ≠ ⊥) : ∃ b : A, IsAtom b ∧ b ≤ x :=
  (IsAtomic.eq_bot_or_exists_atom_le x).resolve_left hx

/-- For every atom `a` and `x : A`, exactly one of `a ≤ x` or `a ≤ xᶜ` holds. -/
theorem atom_le_xor_le_compl {a : A} (ha : IsAtom a) (x : A) : Xor (a ≤ x) (a ≤ xᶜ) := by
  have hor := (BooleanAlgebra.isAtom_iff_le_or_le_compl.mp ha).2 x
  have hnot : ¬ (a ≤ x ∧ a ≤ xᶜ) := fun ⟨h1, h2⟩ ↦
    ha.ne_bot (le_bot_iff.mp ((le_inf h1 h2).trans inf_compl_eq_bot.le))
  exact hor.elim (fun h ↦ Or.inl ⟨h, fun hc ↦ hnot ⟨h, hc⟩⟩)
    (fun h ↦ Or.inr ⟨h, fun hx ↦ hnot ⟨hx, h⟩⟩)

/-- In any Boolean algebra, `x ≤ y` if and only if `x ⊓ yᶜ = ⊥`. -/
theorem le_iff_inf_compl_eq_bot {x y : A} : x ≤ y ↔ x ⊓ yᶜ = ⊥ := by
  rw [← disjoint_iff, ← le_compl_iff_disjoint_right, compl_compl]

/-- If `x < y` in a Boolean algebra, then `y ⊓ xᶜ ≠ ⊥`. -/
theorem inf_compl_ne_bot_of_lt {x y : A} (hxy : x < y) : y ⊓ xᶜ ≠ ⊥ :=
  fun hbot ↦ hxy.not_ge (le_iff_inf_compl_eq_bot.mpr hbot)

/-- The complement `xᶜ` is the greatest element incompatible (disjoint) with `x`. -/
theorem isGreatest_disjoint_compl (x : A) : IsGreatest {z : A | Disjoint x z} xᶜ :=
  ⟨disjoint_compl_right, fun _ hz ↦ Disjoint.le_compl_left hz⟩

/-- Symmetrically, `xᶜ` is the smallest element `z` satisfying `x ⊔ z = ⊤`. -/
theorem isLeast_sup_eq_top_compl (x : A) : IsLeast {z : A | x ⊔ z = ⊤} xᶜ :=
  ⟨sup_compl_eq_top, fun z (hz : x ⊔ z = ⊤) ↦ by
    calc xᶜ = xᶜ ⊓ (x ⊔ z) := by rw [hz, inf_top_eq]
      _ = xᶜ ⊓ z := by rw [inf_sup_left, inf_comm xᶜ x, inf_compl_eq_bot, bot_sup_eq]
      _ ≤ z := inf_le_right⟩

/-- In a finite Boolean algebra `A`, the set of atoms below `y` is empty iff `y = ⊥`. -/
theorem atomsBelow_eq_empty_iff [Finite A] {y : A} :
    BooleanAlgebra.atomsBelow y = ∅ ↔ y = ⊥ := by
  rw [← BooleanAlgebra.atomsBelow_bot (B := A), BooleanAlgebra.atomsBelow_inj]

/-- Every element `x` of a finite Boolean algebra equals the supremum of all atoms below `x`. -/
theorem eq_sup_atomsBelow [Finite A] (x : A) :
    x = (BooleanAlgebra.atomsBelow x).sup Subtype.val := (BooleanAlgebra.sup_atomsBelow x).symm
end AtomicLaws

/-- Finite-set atom representation `A ≃o Finset {a : A // IsAtom a}` of a finite algebra `A`. -/
noncomputable def finsetAtomOrderIso (A : Type*) [BooleanAlgebra A] [Finite A] :
    A ≃o Finset {a : A // IsAtom a} := BooleanAlgebra.finsetAtomOrderIso A

/-- Powerset representation of a finite Boolean algebra `A` onto `Set {a : A // IsAtom a}`. -/
noncomputable def powersetAtomOrderIso (A : Type*) [BooleanAlgebra A] [Finite A] :
    A ≃o Set {a : A // IsAtom a} := BooleanAlgebra.setAtomOrderIso A
@[simp, grind =] lemma mem_powersetAtomOrderIso_iff {A : Type*} [BooleanAlgebra A] [Finite A]
    {x : A} {a : {a : A // IsAtom a}} : a ∈ powersetAtomOrderIso A x ↔ a.1 ≤ x := by
  change a ∈ BooleanAlgebra.setAtomOrderIso A x ↔ a.1 ≤ x; simp

/-- The powerset atom map `x ↦ {a ∈ at(A) | a ≤ x}` is a Boolean isomorphism. -/
theorem isBoolIso_powersetAtom (A : Type*) [BooleanAlgebra A] [Finite A] :
    IsBoolIso (powersetAtomOrderIso A : A → Set {a : A // IsAtom a}) :=
  isBoolIso_of_orderIso (powersetAtomOrderIso A)

/-! ### §1.2 Geometry of finite Boolean algebras in `ℝ^n` -/

/-- Vertices `{0, 1}^n` of the unit `n`-cube `[0, 1]^n` inside `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure CubeVertex (n : ℕ) where
  /-- Underlying Euclidean vector in `ℝ^n`. -/
  val : EuclideanSpace ℝ (Fin n)
  /-- Each coordinate is `0` or `1`. -/
  mem_zero_one : ∀ i : Fin n, val i = 0 ∨ val i = 1

namespace CubeVertex
variable {n : ℕ}

lemma ext_coord {x y : CubeVertex n} (h : ∀ i : Fin n, x.val i = y.val i) : x = y :=
  CubeVertex.ext (PiLp.ext h)
lemma coord_nonneg (v : CubeVertex n) (i : Fin n) : 0 ≤ v.val i := by
  rcases v.mem_zero_one i with h | h <;> linarith
lemma coord_le_one (v : CubeVertex n) (i : Fin n) : v.val i ≤ 1 := by
  rcases v.mem_zero_one i with h | h <;> linarith
lemma coord_eq_zero_iff_ne_one (v : CubeVertex n) (i : Fin n) : v.val i = 0 ↔ v.val i ≠ 1 := by
  rcases v.mem_zero_one i with h | h <;> rw [h] <;> norm_num

/-- Convert a Boolean tuple `σ : Fin n → Bool` into a vertex of the unit cube in `ℝ^n`. -/
noncomputable def ofBoolFun (σ : Fin n → Bool) : CubeVertex n :=
  ⟨WithLp.toLp 2 (fun i ↦ State.boolToReal (σ i)), fun i ↦ State.boolToReal_mem_zero_one (σ i)⟩
@[simp, grind =] lemma ofBoolFun_coord (σ : Fin n → Bool) (i : Fin n) :
    (ofBoolFun σ).val i = State.boolToReal (σ i) := by rfl

/-- Extract the Boolean indicator tuple `Fin n → Bool` from a cube vertex `v : CubeVertex n`. -/
noncomputable def toBoolFun (v : CubeVertex n) : Fin n → Bool :=
  fun i ↦ @decide (v.val i = 1) (Classical.propDecidable _)
@[simp, grind =] lemma toBoolFun_eq_true_iff (v : CubeVertex n) (i : Fin n) :
    toBoolFun v i = true ↔ v.val i = 1 := by classical simp [toBoolFun]
@[simp, grind =] lemma toBoolFun_eq_false_iff (v : CubeVertex n) (i : Fin n) :
    toBoolFun v i = false ↔ v.val i = 0 := by
  classical simp [toBoolFun, coord_eq_zero_iff_ne_one v i]
@[simp] lemma ofBoolFun_toBoolFun (v : CubeVertex n) : ofBoolFun (toBoolFun v) = v :=
  ext_coord fun i ↦ by
    rcases v.mem_zero_one i with h | h
    · rw [ofBoolFun_coord, (toBoolFun_eq_false_iff v i).mpr h, State.boolToReal_false, h]
    · rw [ofBoolFun_coord, (toBoolFun_eq_true_iff v i).mpr h, State.boolToReal_true, h]
@[simp] lemma toBoolFun_ofBoolFun (σ : Fin n → Bool) : toBoolFun (ofBoolFun σ) = σ := by
  ext i; cases h : σ i
  · exact (toBoolFun_eq_false_iff (ofBoolFun σ) i).mpr (by simp [h])
  · exact (toBoolFun_eq_true_iff (ofBoolFun σ) i).mpr (by simp [h])

/-- Product order on `{0, 1}^n`: `x ≤ y` iff `∀ i, x_i = 1 → y_i = 1`. -/
instance instPartialOrder : PartialOrder (CubeVertex n) where
  le x y := ∀ i : Fin n, x.val i = 1 → y.val i = 1
  le_refl _ _ h := h
  le_trans _ _ _ hxy hyz i hx := hyz i (hxy i hx)
  le_antisymm x y hxy hyx := ext_coord fun i ↦ by
    rcases x.mem_zero_one i with hx0 | hx1
    · rcases y.mem_zero_one i with hy0 | hy1 <;> [rw [hx0, hy0]; rw [hyx i hy1, hy1]]
    · rw [hx1, hxy i hx1]

lemma le_def {x y : CubeVertex n} : x ≤ y ↔ ∀ i : Fin n, x.val i = 1 → y.val i = 1 := Iff.rfl
lemma le_iff_coord_le {x y : CubeVertex n} : x ≤ y ↔ ∀ i : Fin n, x.val i ≤ y.val i := by
  rw [le_def]
  refine ⟨fun h i ↦ ?_, fun h i hx1 ↦ le_antisymm (coord_le_one y i) (hx1 ▸ h i)⟩
  rcases x.mem_zero_one i with hx0 | hx1 <;> [exact hx0 ▸ coord_nonneg y i; rw [hx1, h i hx1]]

instance instBot : Bot (CubeVertex n) := ⟨⟨0, fun _ ↦ Or.inl rfl⟩⟩
instance instTop : Top (CubeVertex n) := ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ Or.inr rfl⟩⟩
instance instCompl : Compl (CubeVertex n) := ⟨fun x ↦ ⟨WithLp.toLp 2 (fun i ↦ 1 - x.val i),
  fun i ↦ by
    change 1 - x.val i = 0 ∨ 1 - x.val i = 1; rcases x.2 i with h | h <;> rw [h] <;> norm_num⟩⟩
instance instSup : Max (CubeVertex n) := ⟨fun x y ↦
  ⟨WithLp.toLp 2 (fun i ↦ max (x.val i) (y.val i)), fun i ↦ by
    change max (x.val i) (y.val i) = 0 ∨ max (x.val i) (y.val i) = 1
    rcases max_choice (x.val i) (y.val i) with h | h <;> rw [h] <;> [exact x.2 i; exact y.2 i]⟩⟩
instance instInf : Min (CubeVertex n) := ⟨fun x y ↦
  ⟨WithLp.toLp 2 (fun i ↦ min (x.val i) (y.val i)), fun i ↦ by
    change min (x.val i) (y.val i) = 0 ∨ min (x.val i) (y.val i) = 1
    rcases min_choice (x.val i) (y.val i) with h | h <;> rw [h] <;> [exact x.2 i; exact y.2 i]⟩⟩
instance instSDiff : SDiff (CubeVertex n) := ⟨fun x y ↦ x ⊓ yᶜ⟩
instance instHImp : HImp (CubeVertex n) := ⟨fun x y ↦ y ⊔ xᶜ⟩

@[simp, grind =] lemma bot_val : (⊥ : CubeVertex n).val = 0 := by rfl
lemma bot_coord (i : Fin n) : (⊥ : CubeVertex n).val i = 0 := by rfl
@[simp, grind =] lemma top_coord (i : Fin n) : (⊤ : CubeVertex n).val i = 1 := by rfl
@[simp, grind =] lemma compl_coord (x : CubeVertex n) (i : Fin n) :
    (xᶜ).val i = 1 - x.val i := by rfl
@[simp, grind =] lemma sup_coord (x y : CubeVertex n) (i : Fin n) :
    (x ⊔ y).val i = max (x.val i) (y.val i) := by rfl
@[simp, grind =] lemma inf_coord (x y : CubeVertex n) (i : Fin n) :
    (x ⊓ y).val i = min (x.val i) (y.val i) := by rfl

/-- Boolean algebra structure on `CubeVertex n` (`{0, 1}^n`). -/
instance instBooleanAlgebra : BooleanAlgebra (CubeVertex n) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left x y := le_iff_coord_le.mpr fun i ↦ le_max_left (x.val i) (y.val i)
  le_sup_right x y := le_iff_coord_le.mpr fun i ↦ le_max_right (x.val i) (y.val i)
  sup_le _ _ _ hxz hyz := le_iff_coord_le.mpr fun i ↦
    max_le (le_iff_coord_le.mp hxz i) (le_iff_coord_le.mp hyz i)
  inf_le_left x y := le_iff_coord_le.mpr fun i ↦ min_le_left (x.val i) (y.val i)
  inf_le_right x y := le_iff_coord_le.mpr fun i ↦ min_le_right (x.val i) (y.val i)
  le_inf _ _ _ hxy hxz := le_iff_coord_le.mpr fun i ↦
    le_min (le_iff_coord_le.mp hxy i) (le_iff_coord_le.mp hxz i)
  le_sup_inf x y z := le_iff_coord_le.mpr fun i ↦ by
    rw [inf_coord, sup_coord, sup_coord, sup_coord, inf_coord, ← max_min_distrib_left]
  le_top _ := le_def.mpr fun i _ ↦ top_coord i
  bot_le x := le_iff_coord_le.mpr fun i ↦ coord_nonneg x i
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  inf_compl_le_bot x := le_iff_coord_le.mpr fun i ↦ by
    rw [inf_coord, compl_coord, bot_coord]; rcases x.2 i with h | h <;> rw [h] <;> norm_num
  top_le_sup_compl x := le_iff_coord_le.mpr fun i ↦ by
    rw [top_coord, sup_coord, compl_coord]; rcases x.2 i with h | h <;> rw [h] <;> norm_num

/-- Order isomorphism between `(Fin n → Bool)` and `CubeVertex n`. -/
noncomputable def boolFunOrderIso (n : ℕ) : (Fin n → Bool) ≃o CubeVertex n :=
  ⟨⟨ofBoolFun, toBoolFun, toBoolFun_ofBoolFun, ofBoolFun_toBoolFun⟩, by
    intro σ τ; change ofBoolFun σ ≤ ofBoolFun τ ↔ σ ≤ τ; rw [le_def]
    refine ⟨fun h i ↦ ?_, fun h i hσ1 ↦ ?_⟩
    · cases hσ : σ i <;> [exact Bool.false_le _; skip]
      have hτ1 := h i (by simp [hσ]); cases hτ : τ i <;> [simp [hτ] at hτ1; exact le_rfl]
    · have hle := h i; cases hσ : σ i <;> [simp [hσ] at hσ1; simp [eq_top_iff.mpr (hσ ▸ hle)]]⟩

instance instFinite : Finite (CubeVertex n) :=
  Finite.of_equiv (Fin n → Bool) (boolFunOrderIso n).toEquiv
noncomputable instance instFintype : Fintype (CubeVertex n) :=
  Fintype.ofEquiv (Fin n → Bool) (boolFunOrderIso n).toEquiv
end CubeVertex

section GeomIso
variable {A : Type*} [BooleanAlgebra A] {n : ℕ}

/-- The `i`-th standard basis vector `e_i` of `ℝ^n` viewed as an element of `CubeVertex n`. -/
noncomputable def cubeBasis (i : Fin n) : CubeVertex n where
  val := EuclideanSpace.single i 1
  mem_zero_one j := by
    by_cases hji : j = i
    · subst hji; exact Or.inr (by simp [EuclideanSpace.single])
    · exact Or.inl (by simp [EuclideanSpace.single, hji])
@[simp, grind =] lemma cubeBasis_val (i : Fin n) :
    (cubeBasis i).val = EuclideanSpace.single i (1 : ℝ) := by rfl
lemma cubeBasis_coord (i j : Fin n) :
    (cubeBasis i).val j = if j = i then 1 else 0 := by simp [EuclideanSpace.single]

@[simp, grind =] lemma cubeBasis_le_iff {i : Fin n} {v : CubeVertex n} :
    cubeBasis i ≤ v ↔ v.val i = 1 := by
  rw [CubeVertex.le_def]
  refine ⟨fun h ↦ h i (by simp [EuclideanSpace.single]), fun h j hj ↦ ?_⟩
  rw [cubeBasis_coord] at hj; split_ifs at hj with hji <;> [exact hji ▸ h; norm_num at hj]

lemma cubeBasis_injective : Function.Injective (cubeBasis (n := n)) := by
  intro i j hij
  have h := congrArg (fun v : CubeVertex n ↦ v.val i) hij
  simp only [cubeBasis_coord, ↓reduceIte] at h
  by_contra hne; rw [ite_eq_right_iff.mpr fun h' ↦ (hne h').elim] at h; norm_num at h

/-- Every standard basis vector `e_i` is an atom of `CubeVertex n`. -/
theorem isAtom_cubeBasis (i : Fin n) : IsAtom (cubeBasis i) := by
  refine BooleanAlgebra.isAtom_iff_le_or_le_compl.mpr ⟨fun hbot ↦ ?_, fun v ↦ ?_⟩
  · have h := congrArg (fun w : CubeVertex n ↦ w.val i) hbot
    rw [cubeBasis_coord, CubeVertex.bot_coord] at h; simp at h
  · rcases v.mem_zero_one i with hv0 | hv1
    · exact Or.inr (cubeBasis_le_iff.mpr (by simp [hv0]))
    · exact Or.inl (cubeBasis_le_iff.mpr hv1)

/-- Every supremum of standard basis vectors in `CubeVertex n` equals their Euclidean sum. -/
theorem cubeVertex_sup_eq_sum (s : Finset (Fin n)) :
    (s.sup cubeBasis).val = ∑ i ∈ s, (cubeBasis i).val := by
  ext j
  have hsup : (s.sup cubeBasis).val j = 1 ↔ j ∈ s := by
    rw [← cubeBasis_le_iff, BooleanAlgebra.isAtom_le_finset_sup_iff (isAtom_cubeBasis j)]
    refine ⟨fun ⟨i, his, hji⟩ ↦ ?_, fun hjs ↦ ⟨j, hjs, le_rfl⟩⟩
    have heq := ((isAtom_cubeBasis i).le_iff_eq (isAtom_cubeBasis j).ne_bot).mp hji
    rwa [cubeBasis_injective heq]
  have hsum : (∑ i ∈ s, (cubeBasis i).val).ofLp j = if j ∈ s then 1 else 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ x ∈ s, (cubeBasis x).val j) = if j ∈ s then 1 else 0; simp [@eq_comm _ j]
  change (s.sup cubeBasis).val j = (∑ i ∈ s, (cubeBasis i).val).ofLp j
  rw [hsum]; split_ifs with hjs
  · exact hsup.mpr hjs
  · exact (CubeVertex.coord_eq_zero_iff_ne_one _ j).mpr (mt hsup.mp hjs)

/-- The atoms of `CubeVertex n` are precisely the standard basis vectors `e_1, ..., e_n`. -/
theorem isAtom_cubeVertex_iff {v : CubeVertex n} : IsAtom v ↔ ∃ i : Fin n, v = cubeBasis i := by
  refine ⟨fun hv ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isAtom_cubeBasis i⟩
  have hex : ∃ i : Fin n, v.val i = 1 := by
    by_contra hall; push Not at hall
    exact hv.ne_bot (CubeVertex.ext_coord fun i ↦
      (CubeVertex.coord_eq_zero_iff_ne_one v i).mpr (hall i))
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, ((hv.le_iff_eq (isAtom_cubeBasis i).ne_bot).mp (cubeBasis_le_iff.mpr hi)).symm⟩

/-- Canonical bijection `Fin n ≃ {v : CubeVertex n // IsAtom v}` sending `i ↦ e_i`. -/
noncomputable def finEquivCubeAtom (n : ℕ) : Fin n ≃ {v : CubeVertex n // IsAtom v} :=
  ⟨fun i ↦ ⟨cubeBasis i, isAtom_cubeBasis i⟩, fun a ↦ (isAtom_cubeVertex_iff.mp a.2).choose,
    fun i ↦ cubeBasis_injective (isAtom_cubeVertex_iff.mp (isAtom_cubeBasis i)).choose_spec.symm,
    fun a ↦ Subtype.ext (isAtom_cubeVertex_iff.mp a.2).choose_spec.symm⟩
@[simp, grind =] lemma finEquivCubeAtom_apply (i : Fin n) :
    (finEquivCubeAtom n i).1 = cubeBasis i := by rfl

/-- Given an enumeration `a : Fin n ≃ {x : A // IsAtom x}` of the atoms of `A`, `geomMap a` sends
`x` to `⨆ {e_i | a_i ≤ x}` in `CubeVertex n`. -/
noncomputable def geomMap (a : Fin n ≃ {x : A // IsAtom x}) (x : A) : CubeVertex n :=
  (Finset.univ.filter fun i : Fin n ↦ @decide ((a i).1 ≤ x) (Classical.propDecidable _)).sup
    cubeBasis

/-- In `ℝ^n`, `(geomMap a x).val` equals the Euclidean vector sum `∑ {e_i | a_i ≤ x}`. -/
theorem geomMap_val_eq_sum (a : Fin n ≃ {x : A // IsAtom x}) (x : A) :
    (geomMap a x).val = ∑ i : Fin n,
      if @decide ((a i).1 ≤ x) (Classical.propDecidable _) then (cubeBasis i).val else 0 := by
  classical
  change ((Finset.univ.filter fun i : Fin n ↦ decide ((a i).1 ≤ x) = true).sup cubeBasis).val = _
  rw [cubeVertex_sup_eq_sum, Finset.sum_filter]

@[simp, grind =] theorem geomMap_coord (a : Fin n ≃ {x : A // IsAtom x}) (x : A) (i : Fin n) :
    (geomMap a x).val i =
      if @decide ((a i).1 ≤ x) (Classical.propDecidable _) then 1 else 0 := by
  classical
  rw [geomMap_val_eq_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hcongr :
      (∑ j : Fin n, (if decide ((a j).1 ≤ x) = true then (cubeBasis j).val else 0).ofLp i) =
        ∑ j : Fin n, if j = i then (if (a j).1 ≤ x then (1 : ℝ) else 0) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : (a j).1 ≤ x <;> [skip; simp [hj]]
      simp only [hj, decide_true, ↓reduceIte]
      change (cubeBasis j).val i = if j = i then 1 else 0; simp [@eq_comm _ i]
  change (∑ j : Fin n,
    (if decide ((a j).1 ≤ x) = true then (cubeBasis j).val else 0).ofLp i) = _
  rw [hcongr, Finset.sum_ite_eq']; simp

theorem cubeBasis_le_geomMap_iff (a : Fin n ≃ {x : A // IsAtom x}) (x : A) (i : Fin n) :
    cubeBasis i ≤ geomMap a x ↔ (a i).1 ≤ x := by
  classical rw [cubeBasis_le_iff, geomMap_coord]; by_cases h : (a i).1 ≤ x <;> simp [h]

private lemma geomMap_surjective [Finite A] (a : Fin n ≃ {x : A // IsAtom x}) :
    Function.Surjective (geomMap a) := by
  intro v; classical
  let s := (Finset.univ.filter fun i : Fin n ↦ v.val i = 1).map a.toEmbedding
  refine ⟨s.sup Subtype.val, CubeVertex.ext_coord fun i ↦ ?_⟩
  have hmem : (a i).1 ≤ s.sup Subtype.val ↔ v.val i = 1 := by
    rw [← BooleanAlgebra.mem_atomsBelow, BooleanAlgebra.atomsBelow_sup_coe]; simp [s]
  rw [geomMap_coord]; by_cases hv : v.val i = 1
  · simp [hmem.mpr hv, hv]
  · simp [mt hmem.mp hv, (CubeVertex.coord_eq_zero_iff_ne_one v i).mpr hv]

private lemma geomMap_le_iff [Finite A] (a : Fin n ≃ {x : A // IsAtom x}) (x y : A) :
    x ≤ y ↔ geomMap a x ≤ geomMap a y := by
  rw [← BooleanAlgebra.atomsBelow_le_atomsBelow_iff, Finset.subset_iff, CubeVertex.le_def]
  simp_rw [← cubeBasis_le_iff, cubeBasis_le_geomMap_iff, ← BooleanAlgebra.mem_atomsBelow]
  exact ⟨fun h i hi ↦ h hi, fun h b hb ↦ by simpa using h (a.symm b) (by simpa using hb)⟩

/-- Geometric representation of finite Boolean algebras in `ℝ^n`: `A ≃o CubeVertex n`. -/
noncomputable def geomIso [Finite A] (a : Fin n ≃ {x : A // IsAtom x}) : A ≃o CubeVertex n :=
  orderIsoOfSurjectiveAndLeIff (geomMap_surjective a) (geomMap_le_iff a)
@[simp, grind =] lemma geomIso_apply [Finite A] (a : Fin n ≃ {x : A // IsAtom x}) (x : A) :
    geomIso a x = geomMap a x := by rfl

/-- `geomMap a` is a Boolean isomorphism. -/
theorem isBoolIso_geomMap [Finite A] (a : Fin n ≃ {x : A // IsAtom x}) : IsBoolIso (geomMap a) :=
  isBoolIso_of_orderIso (geomIso a)

/-- The `{0, 1}`-valued Boolean homomorphism `η_a` associated to an atom `a` of `A`. -/
noncomputable def atomBoolHom (a : {a : A // IsAtom a}) : BoundedLatticeHom A Bool where
  toFun x := @decide (a.1 ≤ x) (Classical.propDecidable _)
  map_sup' _ _ := by
    classical simp [Bool.max_eq_or, ← Bool.decide_or, BooleanAlgebra.isAtom_le_sup_iff a.2]
  map_inf' _ _ := by classical simp [Bool.min_eq_and, ← Bool.decide_and, le_inf_iff]
  map_top' := by classical simp
  map_bot' := by classical simp [a.2.ne_bot]
@[simp, grind =] lemma atomBoolHom_eq_true_iff (a : {a : A // IsAtom a}) (x : A) :
    atomBoolHom a x = true ↔ a.1 ≤ x := by classical simp [atomBoolHom]
@[simp, grind =] lemma atomBoolHom_eq_false_iff (a : {a : A // IsAtom a}) (x : A) :
    atomBoolHom a x = false ↔ ¬ a.1 ≤ x := by classical simp [atomBoolHom]

/-- Every `η : BoundedLatticeHom A Bool` on finite `A` evaluates to `true` at a unique atom. -/
theorem existsUnique_atom_eval_true [Finite A] (η : BoundedLatticeHom A Bool) :
    ∃! a : {a : A // IsAtom a}, η a.1 = true := by
  classical
  have hex : ∃ a : {a : A // IsAtom a}, η a.1 = true := by
    by_contra hall; push Not at hall
    have htop : η ⊤ ≤ false := by
      rw [eq_sup_atomsBelow (⊤ : A), map_finset_sup]
      exact Finset.sup_le fun a _ ↦ by change η a.1 ≤ false; rw [Bool.eq_false_iff.mpr (hall a)]
    rw [map_top η] at htop; exact Bool.false_ne_true (le_bot_iff.mp htop).symm
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hba
  have hdisj := BooleanAlgebra.disjoint_coe_atom_iff_ne.mpr hba
  have hmono : η b.1 ≤ η a.1ᶜ := OrderHomClass.mono η (Disjoint.le_compl_right hdisj)
  rw [map_compl, ha, hb] at hmono; exact Bool.false_ne_true (le_bot_iff.mp hmono).symm
end GeomIso

/-- Bijection `{a : A // IsAtom a} ≃ BoundedLatticeHom A Bool` on a finite Boolean algebra `A`. -/
noncomputable def atomEquivBoolHom (A : Type*) [BooleanAlgebra A] [Finite A] :
    {a : A // IsAtom a} ≃ BoundedLatticeHom A Bool where
  toFun := atomBoolHom
  invFun η := (existsUnique_atom_eval_true η).choose
  left_inv a := ((existsUnique_atom_eval_true (atomBoolHom a)).choose_spec.2 a
    ((atomBoolHom_eq_true_iff a a.1).mpr le_rfl)).symm
  right_inv η := by
    let a := (existsUnique_atom_eval_true η).choose
    have ha : η a.1 = true := (existsUnique_atom_eval_true η).choose_spec.1
    ext x; refine Bool.eq_iff_iff.mpr ⟨fun hx ↦ ?_, fun hηx ↦ ?_⟩
    · have hm := OrderHomClass.mono η ((atomBoolHom_eq_true_iff a x).mp hx)
      rw [ha] at hm; exact eq_top_iff.mpr hm
    · rw [atomBoolHom_eq_true_iff]; by_contra hna
      have hc := ((BooleanAlgebra.isAtom_iff_le_or_le_compl.mp a.2).2 x).resolve_left hna
      have hm := OrderHomClass.mono η hc; rw [ha, map_compl, hηx] at hm
      exact Bool.false_ne_true (le_bot_iff.mp hm).symm
@[simp, grind =] lemma atomEquivBoolHom_apply {A : Type*} [BooleanAlgebra A] [Finite A]
    (a : {a : A // IsAtom a}) : atomEquivBoolHom A a = atomBoolHom a := by rfl
@[simp, grind =] lemma atomEquivBoolHom_symm_eval_true {A : Type*} [BooleanAlgebra A] [Finite A]
    (η : BoundedLatticeHom A Bool) : η ((atomEquivBoolHom A).symm η).1 = true :=
  (existsUnique_atom_eval_true η).choose_spec.1

/-- The `{0, 1}`-homomorphism `θ_{e_i}` on `CubeVertex n` corresponding to basis atom `e_i`. -/
noncomputable def cubeAtomBoolHom {n : ℕ} (i : Fin n) : BoundedLatticeHom (CubeVertex n) Bool :=
  atomBoolHom ⟨cubeBasis i, isAtom_cubeBasis i⟩
@[simp, grind =] lemma cubeAtomBoolHom_eq_true_iff {n : ℕ} (i : Fin n) (v : CubeVertex n) :
    cubeAtomBoolHom i v = true ↔ cubeBasis i ≤ v :=
  atomBoolHom_eq_true_iff ⟨cubeBasis i, isAtom_cubeBasis i⟩ v

/-- Bijection `{e : CubeVertex n // IsAtom e} ≃ BoundedLatticeHom (CubeVertex n) Bool`. -/
noncomputable def cubeAtomEquivBoolHom (n : ℕ) :
    {e : CubeVertex n // IsAtom e} ≃ BoundedLatticeHom (CubeVertex n) Bool :=
  atomEquivBoolHom (CubeVertex n)

/-- Indexed bijection `Fin n ≃ BoundedLatticeHom (CubeVertex n) Bool` sending `i ↦ θ_{e_i}`. -/
noncomputable def basisEquivBoolHom (n : ℕ) : Fin n ≃ BoundedLatticeHom (CubeVertex n) Bool :=
  (finEquivCubeAtom n).trans (cubeAtomEquivBoolHom n)
@[simp, grind =] lemma basisEquivBoolHom_apply {n : ℕ} (i : Fin n) :
    basisEquivBoolHom n i = cubeAtomBoolHom i := by rfl

/-- `θ_e` is the unique `{0, 1}`-homomorphism on `CubeVertex n` sending `e` to `true`. -/
theorem eq_cubeAtomEquivBoolHom_iff {n : ℕ} (e : {e : CubeVertex n // IsAtom e})
    (θ : BoundedLatticeHom (CubeVertex n) Bool) :
    θ = cubeAtomEquivBoolHom n e ↔ θ e.1 = true := by
  refine ⟨fun h ↦ h ▸ (atomBoolHom_eq_true_iff e e.1).mpr le_rfl, fun h ↦ ?_⟩
  have hsymm : (cubeAtomEquivBoolHom n).symm θ = e :=
    ((existsUnique_atom_eval_true θ).choose_spec.2 e h).symm
  exact ((cubeAtomEquivBoolHom n).eq_symm_apply.mp hsymm.symm).symm

/-- Scalar product identity on `{0, 1}^n`: `θ_{e_i}(v)` equals `⟪e_i, v⟫_ℝ` and `v_i`. -/
theorem boolToReal_cubeAtomBoolHom_eq_inner {n : ℕ} (i : Fin n) (v : CubeVertex n) :
    State.boolToReal (cubeAtomBoolHom i v) = ⟪(cubeBasis i).val, v.val⟫_ℝ ∧
      ⟪(cubeBasis i).val, v.val⟫_ℝ = v.val i := by
  have hinner : ⟪(cubeBasis i).val, v.val⟫_ℝ = v.val i := by
    simp [cubeBasis_val, EuclideanSpace.inner_single_left]
  refine ⟨hinner.symm ▸ ?_, hinner⟩
  rcases v.mem_zero_one i with hv0 | hv1
  · have hf : cubeAtomBoolHom i v = false := by
      rw [Bool.eq_false_iff, Ne, cubeAtomBoolHom_eq_true_iff, cubeBasis_le_iff]; linarith
    rw [hf, State.boolToReal_false, hv0]
  · rw [(cubeAtomBoolHom_eq_true_iff i v).mpr (cubeBasis_le_iff.mpr hv1),
      State.boolToReal_true, hv1]

/-! ### §1.3 Events, atomic events, free Boolean algebras, and possible worlds -/

section FreeEvents
variable {n : ℕ}

/-- Miniterm `X_1^{β_1} ∧ ... ∧ X_n^{β_n}` in `FreeBooleanAlgebra (Fin n)`. -/
def freeMiniterm (β : Fin n → Bool) : FreeBooleanAlgebra (Fin n) :=
  BooleanAlgebra.minterm FreeBooleanAlgebra.of β
lemma freeMiniterm_def (β : Fin n → Bool) :
    freeMiniterm β = BooleanAlgebra.minterm FreeBooleanAlgebra.of β := by rfl

/-- Truth-table evaluation of a miniterm: `eval σ (freeMiniterm β) = true ↔ σ = β`. -/
@[simp, grind =] theorem eval_freeMiniterm_eq_true_iff (σ β : Fin n → Bool) :
    FreeBooleanAlgebra.eval σ (freeMiniterm β) = true ↔ σ = β := by
  rw [← FreeBooleanAlgebra.lift_bool_apply, freeMiniterm_def, BooleanAlgebra.map_minterm]
  have hcomp : (FreeBooleanAlgebra.lift σ ∘ FreeBooleanAlgebra.of) = σ := funext fun i ↦ by simp
  rw [hcomp, BooleanAlgebra.minterm_def, show (true : Bool) = ⊤ from rfl, Finset.inf_eq_top_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by subst h; cases σ i <;> rfl⟩
  have hi : BooleanAlgebra.polarize (σ i) (β i) = true := h i (Finset.mem_univ i)
  cases hσ : σ i <;> cases hβ : β i <;> simp [BooleanAlgebra.polarize_def, hσ, hβ] at hi ⊢

theorem freeMiniterm_ne_bot (β : Fin n → Bool) : freeMiniterm β ≠ ⊥ :=
  BooleanAlgebra.isIndepFamily_fin_iff.mp (FreeBooleanAlgebra.isIndepFamily_of (Fin n)) β

lemma freeMiniterm_le_iff {β : Fin n → Bool} {x : FreeBooleanAlgebra (Fin n)} :
    freeMiniterm β ≤ x ↔ FreeBooleanAlgebra.eval β x = true := by
  rw [FreeBooleanAlgebra.le_iff_forall_eval]
  refine ⟨fun h ↦ ?_, fun hx σ ↦ ?_⟩
  · have hm := h β; rw [(eval_freeMiniterm_eq_true_iff β β).mpr rfl] at hm
    exact eq_top_iff.mpr hm
  · cases hσ : FreeBooleanAlgebra.eval σ (freeMiniterm β) <;>
      [simp; (rcases (eval_freeMiniterm_eq_true_iff σ β).mp hσ with rfl; simp [hx])]

/-- Every miniterm `freeMiniterm β` is an atom of `FreeBooleanAlgebra (Fin n)`. -/
theorem isAtom_freeMiniterm (β : Fin n → Bool) : IsAtom (freeMiniterm β) := by
  refine BooleanAlgebra.isAtom_iff_le_or_le_compl.mpr ⟨freeMiniterm_ne_bot β, fun x ↦ ?_⟩
  simp_rw [freeMiniterm_le_iff, FreeBooleanAlgebra.eval_compl]
  cases FreeBooleanAlgebra.eval β x <;> simp

/-- Every atom of `FreeBooleanAlgebra (Fin n)` is a miniterm `freeMiniterm β`. -/
theorem isAtom_freeBooleanAlgebra_iff {a : FreeBooleanAlgebra (Fin n)} :
    IsAtom a ↔ ∃ β : Fin n → Bool, a = freeMiniterm β := by
  refine ⟨fun ha ↦ ?_, fun ⟨β, hβ⟩ ↦ hβ ▸ isAtom_freeMiniterm β⟩
  obtain ⟨β, hβ⟩ : ∃ β, FreeBooleanAlgebra.eval β a = true := by
    by_contra! h
    exact ha.ne_bot (FreeBooleanAlgebra.ext fun β ↦ by
      rw [FreeBooleanAlgebra.eval_bot]; exact Bool.eq_false_iff.mpr (h β))
  exact ⟨β, ((ha.le_iff_eq (freeMiniterm_ne_bot β)).mp (freeMiniterm_le_iff.mpr hβ)).symm⟩

theorem freeMiniterm_injective : Function.Injective (freeMiniterm (n := n)) := by
  intro β₁ β₂ h
  have hev := congrArg (FreeBooleanAlgebra.eval β₁) h
  rwa [(eval_freeMiniterm_eq_true_iff β₁ β₁).mpr rfl, eq_comm,
    eval_freeMiniterm_eq_true_iff] at hev

/-- Bijection `(Fin n → Bool) ≃ {a : FreeBooleanAlgebra (Fin n) // IsAtom a}` via miniterms. -/
noncomputable def freeMinitermEquivAtom (n : ℕ) :
    (Fin n → Bool) ≃ {a : FreeBooleanAlgebra (Fin n) // IsAtom a} :=
  ⟨fun β ↦ ⟨freeMiniterm β, isAtom_freeMiniterm β⟩,
    fun a ↦ (isAtom_freeBooleanAlgebra_iff.mp a.2).choose,
    fun β ↦ freeMiniterm_injective
      (isAtom_freeBooleanAlgebra_iff.mp (isAtom_freeMiniterm β)).choose_spec.symm,
    fun a ↦ Subtype.ext (isAtom_freeBooleanAlgebra_iff.mp a.2).choose_spec.symm⟩
@[simp, grind =] lemma freeMinitermEquivAtom_apply (β : Fin n → Bool) :
    (freeMinitermEquivAtom n β).1 = freeMiniterm β := by rfl

/-- `FreeBooleanAlgebra (Fin n)` has `2 ^ n` atoms. -/
theorem natCard_atoms_freeBooleanAlgebra (n : ℕ) :
    Nat.card {a : FreeBooleanAlgebra (Fin n) // IsAtom a} = 2 ^ n := by
  rw [Nat.card_congr (freeMinitermEquivAtom n).symm]; simp [Nat.card_eq_fintype_card]

/-- `FreeBooleanAlgebra (Fin n)` is generated by `{X_1, ..., X_n}`. -/
theorem closure_range_of_freeBooleanAlgebra (n : ℕ) :
    BooleanSubalgebra.closure (Set.range (FreeBooleanAlgebra.of (κ := Fin n))) = ⊤ := by
  rw [eq_top_iff]; rintro x -; obtain ⟨t, rfl⟩ := FreeBooleanAlgebra.mk_surjective x
  let C := BooleanSubalgebra.closure (Set.range (FreeBooleanAlgebra.of (κ := Fin n)))
  induction t with
  | var i => exact BooleanSubalgebra.subset_closure ⟨i, (FreeBooleanAlgebra.of_def i).symm⟩
  | bot => rw [FreeBooleanAlgebra.mk_bot]; exact C.bot_mem
  | top => rw [FreeBooleanAlgebra.mk_top]; exact C.top_mem
  | inf _ _ ih1 ih2 => rw [FreeBooleanAlgebra.mk_inf]; exact C.inf_mem ih1 ih2
  | sup _ _ ih1 ih2 => rw [FreeBooleanAlgebra.mk_sup]; exact C.sup_mem ih1 ih2
  | compl _ ih => rw [FreeBooleanAlgebra.mk_compl]; exact C.compl_mem ih

/-- If `F` is generated by `g : Fin n → F`, `FreeBooleanAlgebra.lift g` is surjective. -/
theorem lift_surjective_of_closure_eq_top {F : Type*} [BooleanAlgebra F] (g : Fin n → F)
    (hg : BooleanSubalgebra.closure (Set.range g) = ⊤) :
    Function.Surjective (FreeBooleanAlgebra.lift g) := by
  have hsub : (⊤ : BooleanSubalgebra F) ≤
      (⊤ : BooleanSubalgebra (FreeBooleanAlgebra (Fin n))).map (FreeBooleanAlgebra.lift g) := by
    rw [← hg]; refine BooleanSubalgebra.closure_le.mpr ?_
    rintro _ ⟨i, rfl⟩; exact ⟨FreeBooleanAlgebra.of i, trivial, FreeBooleanAlgebra.lift_of g i⟩
  intro y; obtain ⟨x, -, rfl⟩ := hsub (show y ∈ (⊤ : BooleanSubalgebra F) from trivial)
  exact ⟨x, rfl⟩

/-- Maximality of `F_n`: for any `F` generated by `g : Fin n → F`, `Nat.card F ≤ 2 ^ (2 ^ n)`. -/
theorem natCard_le_freeBooleanAlgebra_of_closure_eq_top {F : Type*} [BooleanAlgebra F]
    (g : Fin n → F) (hg : BooleanSubalgebra.closure (Set.range g) = ⊤) :
    Nat.card F ≤ Nat.card (FreeBooleanAlgebra (Fin n)) ∧
      Nat.card (FreeBooleanAlgebra (Fin n)) = 2 ^ (2 ^ n) := by
  refine ⟨Nat.card_le_card_of_surjective _ (lift_surjective_of_closure_eq_top g hg), ?_⟩
  rw [FreeBooleanAlgebra.natCard_eq (Fin n)]; simp [Nat.card_eq_fintype_card]

/-! ### FIFA Club World Cup 3-generator example -/

/-- The four possible outcomes in the FIFA Club World Cup example. -/
inductive FifaOutcome : Type
  | brazil | spain | france | other
  deriving DecidableEq
instance instFintypeFifaOutcome : Fintype FifaOutcome :=
  ⟨{.brazil, .spain, .france, .other}, fun x ↦ by cases x <;> simp⟩
@[simp] lemma card_fifaOutcome : Fintype.card FifaOutcome = 4 := by rfl

/-- Generating events `X_1, X_2, X_3` ("Brazil wins", "Spain wins", "France wins"). -/
def fifaEvent : Fin 3 → Set FifaOutcome
  | ⟨0, _⟩ => {.brazil} | ⟨1, _⟩ => {.spain} | ⟨2, _⟩ => {.france}
@[simp, grind =] lemma fifaEvent_zero : fifaEvent 0 = {.brazil} := by rfl
@[simp, grind =] lemma fifaEvent_one : fifaEvent 1 = {.spain} := by rfl
@[simp, grind =] lemma fifaEvent_two : fifaEvent 2 = {.france} := by rfl

/-- Properties of the 3-generator FIFA World Cup Boolean algebra `Set FifaOutcome`. -/
theorem fifaEvent_properties :
    Pairwise (Function.onFun Disjoint fifaEvent) ∧
    (fifaEvent 0)ᶜ ⊓ (fifaEvent 1)ᶜ ⊓ (fifaEvent 2)ᶜ = ({.other} : Set FifaOutcome) ∧
    BooleanSubalgebra.closure (Set.range fifaEvent) = ⊤ ∧
    Nat.card {a : Set FifaOutcome // IsAtom a} = 4 ∧
    Nat.card (Set FifaOutcome) = 16 ∧
    Nat.card (Set FifaOutcome) < Nat.card (FreeBooleanAlgebra (Fin 3)) ∧
    (fifaEvent 0)ᶜ =
      ((fifaEvent 0)ᶜ ⊓ (fifaEvent 1)ᶜ ⊓ fifaEvent 2) ⊔
      ((fifaEvent 0)ᶜ ⊓ fifaEvent 1 ⊓ (fifaEvent 2)ᶜ) ⊔
      ((fifaEvent 0)ᶜ ⊓ (fifaEvent 1)ᶜ ⊓ (fifaEvent 2)ᶜ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
  · ext w; cases w <;> simp
  · classical
    rw [eq_top_iff]; intro S _
    let C := BooleanSubalgebra.closure (Set.range fifaEvent)
    have hw : ∀ w : FifaOutcome, ({w} : Set FifaOutcome) ∈ C := by
      rintro (_ | _ | _ | _)
      · exact BooleanSubalgebra.subset_closure ⟨0, rfl⟩
      · exact BooleanSubalgebra.subset_closure ⟨1, rfl⟩
      · exact BooleanSubalgebra.subset_closure ⟨2, rfl⟩
      · have heq : ({.other} : Set FifaOutcome) = ({.brazil} : Set FifaOutcome)ᶜ ⊓
            ({.spain} : Set FifaOutcome)ᶜ ⊓ ({.france} : Set FifaOutcome)ᶜ := by
          ext x; cases x <;> simp
        rw [heq]; exact C.inf_mem (C.inf_mem
          (C.compl_mem (BooleanSubalgebra.subset_closure ⟨0, rfl⟩))
          (C.compl_mem (BooleanSubalgebra.subset_closure ⟨1, rfl⟩)))
          (C.compl_mem (BooleanSubalgebra.subset_closure ⟨2, rfl⟩))
    have hS : S = S.toFinset.sup fun w ↦ ({w} : Set FifaOutcome) := by ext w; simp
    rw [hS]; refine S.toFinset.induction_on (by rw [Finset.sup_empty]; exact C.bot_mem) ?_
    intro w s _ ih; rw [Finset.sup_insert]; exact C.sup_mem (hw w) ih
  · have hpow := BooleanAlgebra.natCard_eq_two_pow_natCard_atoms (Set FifaOutcome)
    have hcard : Nat.card (Set FifaOutcome) = 2 ^ 4 := by simp [Nat.card_eq_fintype_card]
    rw [hcard] at hpow; exact Nat.pow_right_injective (by norm_num) hpow.symm
  · simp [Nat.card_eq_fintype_card]
  · rw [FreeBooleanAlgebra.natCard_eq (Fin 3)]; simp [Nat.card_eq_fintype_card]
  · ext w; cases w <;> simp
end FreeEvents

end Papers.arxiv_2107_00250
