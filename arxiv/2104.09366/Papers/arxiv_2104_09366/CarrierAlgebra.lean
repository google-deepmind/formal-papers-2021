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

public import PaperLib.RingTheory.LocalRing.Noncommutative

/-!
# Carrier-Set Algebra and Noncommutative Local Rings

This module formalizes the carrier-set algebraic foundations of `arXiv:2104.09366v3` (monoids,
submonoids, additive abelian groups, rings, commutative rings, ring homomorphisms, ideals, prime
and maximal ideals, noncommutative local rings, and local homomorphisms) together with bidirectional
bridges to Mathlib's bundled `Ring`, `CommRing`, `Submonoid`, `RingHom`, `RingEquiv`, `Ideal`,
`IsLocalRing`, and `IsLocalHom`.

## Main declarations

* `IsMonoid`, `IsSubmonoid`, `IsAddAbGroup`, `IsAddSubgroup`, `IsRing`, `IsCommRing`, `negOn`,
  `subOn`, `IsRing.toRing`, `IsCommRing.toCommRing`, `IsSubmonoid.toSubmonoid`.
* `IsRingHom`, `IsExtMap`, `IsRingIso`, `IsRingHom.toRingHom`, `IsRingIso.toRingEquiv`,
  `ringHomExtend`.
* `IsIdeal`, `addSubgroupGenerated`, `idealGenByProd`, `idealSum`, `IsPrimeIdeal`, `IsMaxIdeal`,
  `IsIdeal.toIdeal`, `IsMaxIdeal.isPrimeIdeal`.
* `IsLeftIdeal`, `IsMaxLeftIdeal`, `IsRightIdeal`, `IsMaxRightIdeal`, `IsLocalCarrierRing`,
  `IsLocalCarrierRingHom`, `isLocalCarrierRing_iff_isLocalRing`,
  `isLocalCarrierRing_iff_unique_maxRightIdeal`, `isLocalCarrierRing_quaternion_real`.

## Source correspondence

* `article.tex` lines 241–362, 439–459, 986–1056, 1103–1110.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u v w

/-! ### Carrier-set monoids, additive abelian groups, and rings -/

/-- Carrier-set multiplicative monoid `(R, mul, one)`. -/
def IsMonoid {α : Type u} (R : Set α) (mul : α → α → α) (one : α) : Prop :=
  one ∈ R ∧ (∀ ⦃a b : α⦄, a ∈ R → b ∈ R → mul a b ∈ R) ∧
    (∀ ⦃a b c : α⦄, a ∈ R → b ∈ R → c ∈ R → mul (mul a b) c = mul a (mul b c)) ∧
    (∀ ⦃a : α⦄, a ∈ R → mul one a = a) ∧ (∀ ⦃a : α⦄, a ∈ R → mul a one = a)

theorem isMonoid_def {α : Type u} (R : Set α) (mul : α → α → α) (one : α) :
    IsMonoid R mul one ↔ one ∈ R ∧ (∀ ⦃a b : α⦄, a ∈ R → b ∈ R → mul a b ∈ R) ∧
      (∀ ⦃a b c : α⦄, a ∈ R → b ∈ R → c ∈ R → mul (mul a b) c = mul a (mul b c)) ∧
      (∀ ⦃a : α⦄, a ∈ R → mul one a = a) ∧ (∀ ⦃a : α⦄, a ∈ R → mul a one = a) := Iff.rfl

/-- Carrier-set submonoid `S` of `(R, mul, one)`. -/
def IsSubmonoid {α : Type u} (S R : Set α) (mul : α → α → α) (one : α) : Prop :=
  IsMonoid R mul one ∧ S ⊆ R ∧ (∀ ⦃a b : α⦄, a ∈ S → b ∈ S → mul a b ∈ S) ∧ one ∈ S

theorem isSubmonoid_def {α : Type u} (S R : Set α) (mul : α → α → α) (one : α) :
    IsSubmonoid S R mul one ↔
      IsMonoid R mul one ∧ S ⊆ R ∧ (∀ ⦃a b : α⦄, a ∈ S → b ∈ S → mul a b ∈ S) ∧ one ∈ S :=
  Iff.rfl

/-- Carrier-set additive abelian group `(R, add, zero)`. -/
def IsAddAbGroup {α : Type u} (R : Set α) (add : α → α → α) (zero : α) : Prop :=
  zero ∈ R ∧ (∀ ⦃a b : α⦄, a ∈ R → b ∈ R → add a b ∈ R) ∧
    (∀ ⦃a b c : α⦄, a ∈ R → b ∈ R → c ∈ R → add (add a b) c = add a (add b c)) ∧
    (∀ ⦃a b : α⦄, a ∈ R → b ∈ R → add a b = add b a) ∧
    (∀ ⦃a : α⦄, a ∈ R → add zero a = a) ∧ (∀ a ∈ R, ∃ b ∈ R, add a b = zero)

theorem isAddAbGroup_def {α : Type u} (R : Set α) (add : α → α → α) (zero : α) :
    IsAddAbGroup R add zero ↔
      zero ∈ R ∧ (∀ ⦃a b : α⦄, a ∈ R → b ∈ R → add a b ∈ R) ∧
        (∀ ⦃a b c : α⦄, a ∈ R → b ∈ R → c ∈ R → add (add a b) c = add a (add b c)) ∧
        (∀ ⦃a b : α⦄, a ∈ R → b ∈ R → add a b = add b a) ∧
        (∀ ⦃a : α⦄, a ∈ R → add zero a = a) ∧ (∀ a ∈ R, ∃ b ∈ R, add a b = zero) := Iff.rfl

/-- Carrier-set additive subgroup `I` of `(R, add, zero)`. -/
def IsAddSubgroup {α : Type u} (I R : Set α) (add : α → α → α) (zero : α) : Prop :=
  IsAddAbGroup R add zero ∧ I ⊆ R ∧ zero ∈ I ∧
    (∀ ⦃a b : α⦄, a ∈ I → b ∈ I → add a b ∈ I) ∧
    (∀ ⦃a b : α⦄, a ∈ I → b ∈ R → add a b = zero → b ∈ I)

theorem isAddSubgroup_def {α : Type u} (I R : Set α) (add : α → α → α) (zero : α) :
    IsAddSubgroup I R add zero ↔
      IsAddAbGroup R add zero ∧ I ⊆ R ∧ zero ∈ I ∧
        (∀ ⦃a b : α⦄, a ∈ I → b ∈ I → add a b ∈ I) ∧
        (∀ ⦃a b : α⦄, a ∈ I → b ∈ R → add a b = zero → b ∈ I) := Iff.rfl

/-- Carrier-set associative unital ring `(R, add, mul, zero, one)`. -/
def IsRing {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsAddAbGroup R add zero ∧ IsMonoid R mul one ∧
    (∀ ⦃a b c : α⦄, a ∈ R → b ∈ R → c ∈ R → mul a (add b c) = add (mul a b) (mul a c)) ∧
    (∀ ⦃a b c : α⦄, a ∈ R → b ∈ R → c ∈ R → mul (add a b) c = add (mul a c) (mul b c))

theorem isRing_def {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) :
    IsRing R add mul zero one ↔
      IsAddAbGroup R add zero ∧ IsMonoid R mul one ∧
        (∀ ⦃a b c : α⦄, a ∈ R → b ∈ R → c ∈ R → mul a (add b c) = add (mul a b) (mul a c)) ∧
        (∀ ⦃a b c : α⦄, a ∈ R → b ∈ R → c ∈ R → mul (add a b) c = add (mul a c) (mul b c)) :=
  Iff.rfl

/-- Carrier-set commutative ring `(R, add, mul, zero, one)`. -/
def IsCommRing {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsRing R add mul zero one ∧ ∀ ⦃a b : α⦄, a ∈ R → b ∈ R → mul a b = mul b a

theorem isCommRing_def {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) :
    IsCommRing R add mul zero one ↔
      IsRing R add mul zero one ∧ ∀ ⦃a b : α⦄, a ∈ R → b ∈ R → mul a b = mul b a := Iff.rfl

/-- Additive inverse operation on a carrier `R : Set α`, defaulting to `zero` when none exists. -/
noncomputable def negOn {α : Type u} (R : Set α) (add : α → α → α) (zero a : α) : α :=
  @dite α (∃ b ∈ R, add a b = zero) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ zero)

/-- Carrier-set subtraction `add a (negOn R add zero b)`. -/
noncomputable def subOn {α : Type u} (R : Set α) (add : α → α → α) (zero a b : α) : α :=
  add a (negOn R add zero b)

theorem subOn_def {α : Type u} (R : Set α) (add : α → α → α) (zero a b : α) :
    subOn R add zero a b = add a (negOn R add zero b) := rfl

section BasicProjections

variable {α : Type u} {S I R : Set α} {add mul : α → α → α} {zero one : α}

theorem IsSubmonoid.isMonoid_self (h : IsSubmonoid S R mul one) : IsMonoid S mul one :=
  ⟨h.2.2.2, fun _ _ ha hb ↦ h.2.2.1 ha hb,
    fun _ _ _ ha hb hc ↦ h.1.2.2.1 (h.2.1 ha) (h.2.1 hb) (h.2.1 hc),
    fun _ ha ↦ h.1.2.2.2.1 (h.2.1 ha), fun _ ha ↦ h.1.2.2.2.2 (h.2.1 ha)⟩

private lemma add_zero_of_group (h : IsAddAbGroup R add zero) {a : α} (ha : a ∈ R) :
    add a zero = a := by rw [h.2.2.2.1 ha h.1, h.2.2.2.2.1 ha]

private lemma negOn_mem_of_group (h : IsAddAbGroup R add zero) {a : α} (ha : a ∈ R) :
    negOn R add zero a ∈ R := by
  classical
  have hex := h.2.2.2.2.2 a ha
  simpa [negOn, hex] using hex.choose_spec.1

private lemma add_negOn_of_group (h : IsAddAbGroup R add zero) {a : α} (ha : a ∈ R) :
    add a (negOn R add zero a) = zero := by
  classical
  have hex := h.2.2.2.2.2 a ha
  simpa [negOn, hex] using hex.choose_spec.2

private lemma negOn_add_of_group (h : IsAddAbGroup R add zero) {a : α} (ha : a ∈ R) :
    add (negOn R add zero a) a = zero := by
  rw [h.2.2.2.1 (negOn_mem_of_group h ha) ha, add_negOn_of_group h ha]

theorem IsAddAbGroup.eq_negOn_of_add_eq_zero (h : IsAddAbGroup R add zero) {a b : α}
    (ha : a ∈ R) (hb : b ∈ R) (hab : add a b = zero) : b = negOn R add zero a := by
  calc b = add zero b := (h.2.2.2.2.1 hb).symm
    _ = add (add (negOn R add zero a) a) b := by rw [negOn_add_of_group h ha]
    _ = add (negOn R add zero a) (add a b) := h.2.2.1 (negOn_mem_of_group h ha) ha hb
    _ = add (negOn R add zero a) zero := by rw [hab]
    _ = negOn R add zero a := add_zero_of_group h (negOn_mem_of_group h ha)

theorem IsAddSubgroup.negOn_mem (h : IsAddSubgroup I R add zero) {a : α} (ha : a ∈ I) :
    negOn R add zero a ∈ I :=
  h.2.2.2.2 ha (negOn_mem_of_group h.1 (h.2.1 ha)) (add_negOn_of_group h.1 (h.2.1 ha))

theorem IsAddSubgroup.isAddAbGroup_self (h : IsAddSubgroup I R add zero) :
    IsAddAbGroup I add zero :=
  ⟨h.2.2.1, fun _ _ ha hb ↦ h.2.2.2.1 ha hb,
    fun _ _ _ ha hb hc ↦ h.1.2.2.1 (h.2.1 ha) (h.2.1 hb) (h.2.1 hc),
    fun _ _ ha hb ↦ h.1.2.2.2.1 (h.2.1 ha) (h.2.1 hb),
    fun _ ha ↦ h.1.2.2.2.2.1 (h.2.1 ha),
    fun a ha ↦ ⟨negOn R add zero a, h.negOn_mem ha, add_negOn_of_group h.1 (h.2.1 ha)⟩⟩

end BasicProjections

/-! ### Canonical Mathlib subtype instances and ring identities -/

/-- `Set.univ : Set α` for any Mathlib `Ring α` is a carrier-set ring. -/
theorem isRing_univ (α : Type u) [_root_.Ring α] :
    IsRing (Set.univ : Set α) (· + ·) (· * ·) 0 1 :=
  ⟨⟨Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ _ _ ↦ add_assoc _ _ _,
      fun _ _ _ _ ↦ add_comm _ _, fun _ _ ↦ zero_add _,
      fun a _ ↦ ⟨-a, Set.mem_univ _, add_neg_cancel a⟩⟩,
    ⟨Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ _ _ ↦ mul_assoc _ _ _,
      fun _ _ ↦ one_mul _, fun _ _ ↦ mul_one _⟩,
    fun _ _ _ _ _ _ ↦ mul_add _ _ _, fun _ _ _ _ _ _ ↦ add_mul _ _ _⟩

/-- `Set.univ : Set α` for any Mathlib `CommRing α` is a carrier-set commutative ring. -/
theorem isCommRing_univ (α : Type u) [_root_.CommRing α] :
    IsCommRing (Set.univ : Set α) (· + ·) (· * ·) 0 1 :=
  ⟨isRing_univ α, fun _ _ _ _ ↦ mul_comm _ _⟩

@[simp, grind =]
theorem negOn_univ {α : Type u} [_root_.Ring α] (a : α) :
    negOn (Set.univ : Set α) (· + ·) 0 a = -a :=
  ((isRing_univ α).1.eq_negOn_of_add_eq_zero (Set.mem_univ a) (Set.mem_univ (-a))
    (add_neg_cancel a)).symm

@[simp, grind =]
theorem subOn_univ {α : Type u} [_root_.Ring α] (a b : α) :
    subOn (Set.univ : Set α) (· + ·) 0 a b = a - b := by
  rw [subOn_def, negOn_univ, sub_eq_add_neg]

/-- Any singleton `{b}` with constant operations forms the zero carrier-set ring. -/
theorem isRing_singleton {α : Type u} (b : α) :
    IsRing ({b} : Set α) (fun _ _ ↦ b) (fun _ _ ↦ b) b b := by
  refine ⟨⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, ?_,
    fun _ _ ↦ ⟨b, rfl, rfl⟩⟩, ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩,
    fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ <;> exact fun _ ha ↦ ha.symm

/-- Any singleton `{b}` with constant operations forms the zero carrier-set commutative ring. -/
theorem isCommRing_singleton {α : Type u} (b : α) :
    IsCommRing ({b} : Set α) (fun _ _ ↦ b) (fun _ _ ↦ b) b b :=
  ⟨isRing_singleton b, fun _ _ _ _ ↦ rfl⟩

theorem IsRing.add_zero_of_mem {α : Type u} {R : Set α} {add mul : α → α → α} {zero one : α}
    (h : IsRing R add mul zero one) {a : α} (ha : a ∈ R) : add a zero = a :=
  add_zero_of_group h.1 ha

theorem IsRing.negOn_mem_of_mem {α : Type u} {R : Set α} {add mul : α → α → α} {zero one : α}
    (h : IsRing R add mul zero one) {a : α} (ha : a ∈ R) : negOn R add zero a ∈ R :=
  negOn_mem_of_group h.1 ha

private lemma mulZeroAux {α : Type u} {R : Set α} {add mul : α → α → α} {zero one : α}
    (h : IsRing R add mul zero one) {a : α} (ha : a ∈ R) : mul a zero = zero := by
  have haz : mul a zero ∈ R := h.2.1.2.1 ha h.1.1
  calc mul a zero = add (mul a zero) zero := (add_zero_of_group h.1 haz).symm
    _ = add (mul a zero) (add (mul a zero) (negOn R add zero (mul a zero))) := by
        rw [add_negOn_of_group h.1 haz]
    _ = add (add (mul a zero) (mul a zero)) (negOn R add zero (mul a zero)) :=
        (h.1.2.2.1 haz haz (negOn_mem_of_group h.1 haz)).symm
    _ = add (mul a (add zero zero)) (negOn R add zero (mul a zero)) := by
        rw [← h.2.2.1 ha h.1.1 h.1.1]
    _ = add (mul a zero) (negOn R add zero (mul a zero)) := by rw [h.1.2.2.2.2.1 h.1.1]
    _ = zero := add_negOn_of_group h.1 haz

private lemma zeroMulAux {α : Type u} {R : Set α} {add mul : α → α → α} {zero one : α}
    (h : IsRing R add mul zero one) {a : α} (ha : a ∈ R) : mul zero a = zero := by
  have hza : mul zero a ∈ R := h.2.1.2.1 h.1.1 ha
  calc mul zero a = add (mul zero a) zero := (add_zero_of_group h.1 hza).symm
    _ = add (mul zero a) (add (mul zero a) (negOn R add zero (mul zero a))) := by
        rw [add_negOn_of_group h.1 hza]
    _ = add (add (mul zero a) (mul zero a)) (negOn R add zero (mul zero a)) :=
        (h.1.2.2.1 hza hza (negOn_mem_of_group h.1 hza)).symm
    _ = add (mul (add zero zero) a) (negOn R add zero (mul zero a)) := by
        rw [← h.2.2.2 h.1.1 h.1.1 ha]
    _ = add (mul zero a) (negOn R add zero (mul zero a)) := by rw [h.1.2.2.2.2.1 h.1.1]
    _ = zero := add_negOn_of_group h.1 hza

/-- Canonical Mathlib `Ring ↥R` induced by `IsRing R add mul zero one`. -/
@[instance_reducible]
noncomputable def IsRing.toRing {α : Type u} {R : Set α} {add mul : α → α → α} {zero one : α}
    (h : IsRing R add mul zero one) : _root_.Ring ↥R where
  add x y := ⟨add x.1 y.1, h.1.2.1 x.2 y.2⟩
  add_assoc x y z := Subtype.ext (h.1.2.2.1 x.2 y.2 z.2)
  zero := ⟨zero, h.1.1⟩
  zero_add x := Subtype.ext (h.1.2.2.2.2.1 x.2)
  add_zero x := Subtype.ext (h.add_zero_of_mem x.2)
  nsmul := @nsmulRec ↥R ⟨⟨zero, h.1.1⟩⟩ ⟨fun x y ↦ ⟨add x.1 y.1, h.1.2.1 x.2 y.2⟩⟩
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  neg x := ⟨negOn R add zero x.1, h.negOn_mem_of_mem x.2⟩
  sub x y := ⟨subOn R add zero x.1 y.1, h.1.2.1 x.2 (h.negOn_mem_of_mem y.2)⟩
  sub_eq_add_neg _ _ := rfl
  zsmul := @zsmulRec ↥R ⟨⟨zero, h.1.1⟩⟩ ⟨fun x y ↦ ⟨add x.1 y.1, h.1.2.1 x.2 y.2⟩⟩
    ⟨fun x ↦ ⟨negOn R add zero x.1, h.negOn_mem_of_mem x.2⟩⟩
    (@nsmulRec ↥R ⟨⟨zero, h.1.1⟩⟩ ⟨fun x y ↦ ⟨add x.1 y.1, h.1.2.1 x.2 y.2⟩⟩)
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  neg_add_cancel x := by exact Subtype.ext (negOn_add_of_group h.1 x.2)
  add_comm x y := Subtype.ext (h.1.2.2.2.1 x.2 y.2)
  mul x y := ⟨mul x.1 y.1, h.2.1.2.1 x.2 y.2⟩
  left_distrib x y z := Subtype.ext (h.2.2.1 x.2 y.2 z.2)
  right_distrib x y z := Subtype.ext (h.2.2.2 x.2 y.2 z.2)
  zero_mul x := by exact Subtype.ext (zeroMulAux h x.2)
  mul_zero x := by exact Subtype.ext (mulZeroAux h x.2)
  mul_assoc x y z := Subtype.ext (h.2.1.2.2.1 x.2 y.2 z.2)
  one := ⟨one, h.2.1.1⟩
  one_mul x := Subtype.ext (h.2.1.2.2.2.1 x.2)
  mul_one x := Subtype.ext (h.2.1.2.2.2.2 x.2)

/-- Canonical Mathlib `CommRing ↥R` induced by `IsCommRing R add mul zero one`. -/
@[instance_reducible]
noncomputable def IsCommRing.toCommRing {α : Type u} {R : Set α} {add mul : α → α → α}
    {zero one : α} (h : IsCommRing R add mul zero one) : _root_.CommRing ↥R :=
  { h.1.toRing with mul_comm := fun x y ↦ Subtype.ext (h.2 x.2 y.2) }

section SubtypeSimp

variable {α : Type u} {S R : Set α} {add mul : α → α → α} {zero one : α}

theorem IsRing.coe_zero (h : IsRing R add mul zero one) :
    ((@Zero.zero ↥R h.toRing.toZero : ↥R) : α) = zero := rfl
theorem IsRing.coe_one (h : IsRing R add mul zero one) :
    ((@One.one ↥R h.toRing.toOne : ↥R) : α) = one := rfl
theorem IsRing.coe_add (h : IsRing R add mul zero one) (x y : ↥R) :
    ((@HAdd.hAdd ↥R ↥R ↥R (@instHAdd ↥R h.toRing.toAdd) x y : ↥R) : α) = add x.1 y.1 := rfl
theorem IsRing.coe_mul (h : IsRing R add mul zero one) (x y : ↥R) :
    ((@HMul.hMul ↥R ↥R ↥R (@instHMul ↥R h.toRing.toMul) x y : ↥R) : α) = mul x.1 y.1 := rfl
theorem IsRing.coe_neg (h : IsRing R add mul zero one) (x : ↥R) :
    ((@Neg.neg ↥R h.toRing.toNeg x : ↥R) : α) = negOn R add zero x.1 := rfl
theorem IsRing.coe_sub (h : IsRing R add mul zero one) (x y : ↥R) :
    ((@HSub.hSub ↥R ↥R ↥R (@instHSub ↥R h.toRing.toSub) x y : ↥R) : α) =
      subOn R add zero x.1 y.1 := rfl

theorem IsRing.mul_zero (h : IsRing R add mul zero one) {a : α} (ha : a ∈ R) :
    mul a zero = zero := by
  have k : ∀ {A : Type u} [_root_.Ring A] (x : A), x * 0 = 0 := MulZeroClass.mul_zero
  exact congrArg Subtype.val (@k ↥R h.toRing ⟨a, ha⟩)

theorem IsRing.zero_mul (h : IsRing R add mul zero one) {a : α} (ha : a ∈ R) :
    mul zero a = zero := by
  have k : ∀ {A : Type u} [_root_.Ring A] (x : A), 0 * x = 0 := MulZeroClass.zero_mul
  exact congrArg Subtype.val (@k ↥R h.toRing ⟨a, ha⟩)

theorem IsRing.subOn_self (h : IsRing R add mul zero one) {a : α} (ha : a ∈ R) :
    subOn R add zero a a = zero := by
  have k : ∀ {A : Type u} [_root_.Ring A] (x : A), x - x = 0 := sub_self
  exact congrArg Subtype.val (@k ↥R h.toRing ⟨a, ha⟩)

theorem IsRing.subOn_eq_zero_iff (h : IsRing R add mul zero one) {a b : α}
    (ha : a ∈ R) (hb : b ∈ R) : subOn R add zero a b = zero ↔ a = b :=
  have k : ∀ {A : Type u} [_root_.Ring A] (x y : A), x - y = 0 ↔ x = y := fun _ _ ↦ sub_eq_zero
  ⟨fun hz ↦ congrArg Subtype.val ((@k ↥R h.toRing ⟨a, ha⟩ ⟨b, hb⟩).mp (Subtype.ext hz)),
    fun hab ↦ hab ▸ h.subOn_self ha⟩

theorem IsRing.negOn_zero (h : IsRing R add mul zero one) : negOn R add zero zero = zero := by
  have k : ∀ {A : Type u} [_root_.Ring A], -(0 : A) = 0 := neg_zero
  exact congrArg Subtype.val (@k ↥R h.toRing)

theorem IsRing.negOn_negOn (h : IsRing R add mul zero one) {a : α} (ha : a ∈ R) :
    negOn R add zero (negOn R add zero a) = a := by
  have k : ∀ {A : Type u} [_root_.Ring A] (x : A), -(-x) = x := neg_neg
  exact congrArg Subtype.val (@k ↥R h.toRing ⟨a, ha⟩)

theorem IsRing.mul_negOn (h : IsRing R add mul zero one) {a b : α} (ha : a ∈ R) (hb : b ∈ R) :
    mul a (negOn R add zero b) = negOn R add zero (mul a b) := by
  have k : ∀ {A : Type u} [_root_.Ring A] (x y : A), x * (-y) = -(x * y) := mul_neg
  exact congrArg Subtype.val (@k ↥R h.toRing ⟨a, ha⟩ ⟨b, hb⟩)

theorem IsRing.negOn_mul (h : IsRing R add mul zero one) {a b : α} (ha : a ∈ R) (hb : b ∈ R) :
    mul (negOn R add zero a) b = negOn R add zero (mul a b) := by
  have k : ∀ {A : Type u} [_root_.Ring A] (x y : A), (-x) * y = -(x * y) := neg_mul
  exact congrArg Subtype.val (@k ↥R h.toRing ⟨a, ha⟩ ⟨b, hb⟩)

theorem IsRing.mul_subOn (h : IsRing R add mul zero one) {a b c : α}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) :
    mul a (subOn R add zero b c) = subOn R add zero (mul a b) (mul a c) := by
  have k : ∀ {A : Type u} [_root_.Ring A] (x y z : A), x * (y - z) = x * y - x * z := mul_sub
  exact congrArg Subtype.val (@k ↥R h.toRing ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)

theorem IsRing.subOn_mul (h : IsRing R add mul zero one) {a b c : α}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) :
    mul (subOn R add zero a b) c = subOn R add zero (mul a c) (mul b c) := by
  have k : ∀ {A : Type u} [_root_.Ring A] (x y z : A), (x - y) * z = x * z - y * z := sub_mul
  exact congrArg Subtype.val (@k ↥R h.toRing ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)

/-- Canonical Mathlib `Submonoid ↥R` induced by `IsSubmonoid S R mul one`. -/
noncomputable def IsSubmonoid.toSubmonoid (hS : IsSubmonoid S R mul one)
    (hR : IsRing R add mul zero one) : @Submonoid ↥R hR.toRing.toMulOneClass :=
  @Submonoid.mk ↥R hR.toRing.toMulOneClass
    (@Subsemigroup.mk ↥R hR.toRing.toMul (Subtype.val ⁻¹' S) fun ha hb ↦ hS.2.2.1 ha hb) hS.2.2.2

@[simp, grind =]
theorem IsSubmonoid.mem_toSubmonoid_iff (hS : IsSubmonoid S R mul one)
    (hR : IsRing R add mul zero one) (x : ↥R) :
    @Membership.mem ↥R (@Submonoid ↥R hR.toRing.toMulOneClass)
      (@SetLike.instMembership (@Submonoid ↥R hR.toRing.toMulOneClass) ↥R
        (@Submonoid.instSetLike ↥R hR.toRing.toMulOneClass)) (hS.toSubmonoid hR) x ↔ x.1 ∈ S :=
  Iff.rfl

end SubtypeSimp

/-! ### Carrier-set ring homomorphisms, extensional maps, and ring isomorphisms -/

/-- Carrier-set ring homomorphism from `(R, add, mul, zero, one)` to
`(R', add', mul', zero', one')`. -/
def IsRingHom {α : Type u} {β : Type v} (η : α → β)
    (R : Set α) (add mul : α → α → α) (zero one : α)
    (R' : Set β) (add' mul' : β → β → β) (zero' one' : β) : Prop :=
  IsRing R add mul zero one ∧ IsRing R' add' mul' zero' one' ∧ Set.MapsTo η R R' ∧
    (∀ ⦃x y : α⦄, x ∈ R → y ∈ R → η (add x y) = add' (η x) (η y)) ∧ η zero = zero' ∧
    (∀ ⦃x y : α⦄, x ∈ R → y ∈ R → η (mul x y) = mul' (η x) (η y)) ∧ η one = one'

theorem isRingHom_def {α : Type u} {β : Type v} (η : α → β)
    (R : Set α) (add mul : α → α → α) (zero one : α)
    (R' : Set β) (add' mul' : β → β → β) (zero' one' : β) :
    IsRingHom η R add mul zero one R' add' mul' zero' one' ↔
      IsRing R add mul zero one ∧ IsRing R' add' mul' zero' one' ∧ Set.MapsTo η R R' ∧
        (∀ ⦃x y : α⦄, x ∈ R → y ∈ R → η (add x y) = add' (η x) (η y)) ∧ η zero = zero' ∧
        (∀ ⦃x y : α⦄, x ∈ R → y ∈ R → η (mul x y) = mul' (η x) (η y)) ∧ η one = one' := Iff.rfl

/-- Extensional carrier map sending `R` into `R'` and taking default value `dflt` off `R`. -/
def IsExtMap {α : Type u} {β : Type v} (η : α → β) (R : Set α) (R' : Set β) (dflt : β) : Prop :=
  Set.MapsTo η R R' ∧ ∀ x ∉ R, η x = dflt

theorem isExtMap_def {α : Type u} {β : Type v} (η : α → β) (R : Set α) (R' : Set β) (dflt : β) :
    IsExtMap η R R' dflt ↔ Set.MapsTo η R R' ∧ ∀ x ∉ R, η x = dflt := Iff.rfl

/-- Carrier-set ring isomorphism admitting a two-sided inverse ring homomorphism on `R`, `R'`. -/
def IsRingIso {α : Type u} {β : Type v} (η : α → β)
    (R : Set α) (add mul : α → α → α) (zero one : α)
    (R' : Set β) (add' mul' : β → β → β) (zero' one' : β) : Prop :=
  IsRingHom η R add mul zero one R' add' mul' zero' one' ∧
    ∃ ξ : β → α, IsRingHom ξ R' add' mul' zero' one' R add mul zero one ∧
      (∀ x ∈ R, ξ (η x) = x) ∧ (∀ y ∈ R', η (ξ y) = y)

theorem isRingIso_def {α : Type u} {β : Type v} (η : α → β)
    (R : Set α) (add mul : α → α → α) (zero one : α)
    (R' : Set β) (add' mul' : β → β → β) (zero' one' : β) :
    IsRingIso η R add mul zero one R' add' mul' zero' one' ↔
      IsRingHom η R add mul zero one R' add' mul' zero' one' ∧
        ∃ ξ : β → α, IsRingHom ξ R' add' mul' zero' one' R add mul zero one ∧
          (∀ x ∈ R, ξ (η x) = x) ∧ (∀ y ∈ R', η (ξ y) = y) := Iff.rfl

section RingHomAPI

variable {α : Type u} {β : Type v} {γ : Type w} {η η₁ : α → β} {ξ : β → γ}
  {R : Set α} {add mul : α → α → α} {zero one : α}
  {R' : Set β} {add' mul' : β → β → β} {zero' one' : β}
  {R'' : Set γ} {add'' mul'' : γ → γ → γ} {zero'' one'' : γ}

theorem IsRingHom.congr (h : IsRingHom η R add mul zero one R' add' mul' zero' one')
    (heq : ∀ x ∈ R, η₁ x = η x) :
    IsRingHom η₁ R add mul zero one R' add' mul' zero' one' :=
  ⟨h.1, h.2.1, fun x hx ↦ heq x hx ▸ h.2.2.1 hx,
    fun x y hx hy ↦ by rw [heq (add x y) (h.1.1.2.1 hx hy), heq x hx, heq y hy, h.2.2.2.1 hx hy],
    by rw [heq zero h.1.1.1, h.2.2.2.2.1],
    fun x y hx hy ↦ by rw [heq (mul x y) (h.1.2.1.2.1 hx hy), heq x hx, heq y hy,
      h.2.2.2.2.2.1 hx hy],
    by rw [heq one h.1.2.1.1, h.2.2.2.2.2.2]⟩

theorem IsExtMap.ext_iff {dflt : β} (hη : IsExtMap η R R' dflt) (hη₁ : IsExtMap η₁ R R' dflt) :
    η = η₁ ↔ ∀ x ∈ R, η x = η₁ x :=
  ⟨fun h x _ ↦ congrFun h x, fun h ↦ funext fun x ↦ by
    by_cases hx : x ∈ R; exacts [h x hx, by rw [hη.2 x hx, hη₁.2 x hx]]⟩

theorem IsRingHom.id (hR : IsRing R add mul zero one) :
    IsRingHom _root_.id R add mul zero one R add mul zero one :=
  ⟨hR, hR, Set.mapsTo_id R, fun _ _ _ _ ↦ rfl, rfl, fun _ _ _ _ ↦ rfl, rfl⟩

theorem IsRingHom.comp (hξ : IsRingHom ξ R' add' mul' zero' one' R'' add'' mul'' zero'' one'')
    (hη : IsRingHom η R add mul zero one R' add' mul' zero' one') :
    IsRingHom (ξ ∘ η) R add mul zero one R'' add'' mul'' zero'' one'' :=
  ⟨hη.1, hξ.2.1, hξ.2.2.1.comp hη.2.2.1,
    fun _ _ hx hy ↦ by simp only [Function.comp_apply, hη.2.2.2.1 hx hy,
      hξ.2.2.2.1 (hη.2.2.1 hx) (hη.2.2.1 hy)],
    by simp only [Function.comp_apply, hη.2.2.2.2.1, hξ.2.2.2.2.1],
    fun _ _ hx hy ↦ by simp only [Function.comp_apply, hη.2.2.2.2.2.1 hx hy,
      hξ.2.2.2.2.2.1 (hη.2.2.1 hx) (hη.2.2.1 hy)],
    by simp only [Function.comp_apply, hη.2.2.2.2.2.2, hξ.2.2.2.2.2.2]⟩

theorem IsRingHom.map_negOn (h : IsRingHom η R add mul zero one R' add' mul' zero' one')
    {x : α} (hx : x ∈ R) : η (negOn R add zero x) = negOn R' add' zero' (η x) := by
  refine h.2.1.1.eq_negOn_of_add_eq_zero (h.2.2.1 hx) (h.2.2.1 (negOn_mem_of_group h.1.1 hx)) ?_
  rw [← h.2.2.2.1 hx (negOn_mem_of_group h.1.1 hx), add_negOn_of_group h.1.1 hx, h.2.2.2.2.1]

theorem IsRingHom.map_subOn (h : IsRingHom η R add mul zero one R' add' mul' zero' one')
    {x y : α} (hx : x ∈ R) (hy : y ∈ R) :
    η (subOn R add zero x y) = subOn R' add' zero' (η x) (η y) := by
  rw [subOn_def, subOn_def, h.2.2.2.1 hx (negOn_mem_of_group h.1.1 hy), h.map_negOn hy]

theorem IsRingIso.id (hR : IsRing R add mul zero one) :
    IsRingIso _root_.id R add mul zero one R add mul zero one :=
  ⟨IsRingHom.id hR, _root_.id, IsRingHom.id hR, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem IsRingIso.symm_of_inv {ξ' : β → α}
    (hη : IsRingHom η R add mul zero one R' add' mul' zero' one')
    (hξ : IsRingHom ξ' R' add' mul' zero' one' R add mul zero one)
    (hleft : ∀ x ∈ R, ξ' (η x) = x) (hright : ∀ y ∈ R', η (ξ' y) = y) :
    IsRingIso ξ' R' add' mul' zero' one' R add mul zero one := ⟨hξ, η, hη, hright, hleft⟩

theorem IsRingIso.comp (hξ : IsRingIso ξ R' add' mul' zero' one' R'' add'' mul'' zero'' one'')
    (hη : IsRingIso η R add mul zero one R' add' mul' zero' one') :
    IsRingIso (ξ ∘ η) R add mul zero one R'' add'' mul'' zero'' one'' := by
  obtain ⟨hξ_hom, ψ, hψ_hom, hξ_left, hξ_right⟩ := hξ
  obtain ⟨hη_hom, φ, hφ_hom, hη_left, hη_right⟩ := hη
  exact ⟨hξ_hom.comp hη_hom, φ ∘ ψ, hφ_hom.comp hψ_hom,
    fun x hx ↦ by simp only [Function.comp_apply, hξ_left (η x) (hη_hom.2.2.1 hx), hη_left x hx],
    fun z hz ↦ by simp only [Function.comp_apply, hη_right (ψ z) (hψ_hom.2.2.1 hz), hξ_right z hz]⟩

/-- A map is a carrier-set ring isomorphism iff it is a ring homomorphism restricting to a
bijection `Set.BijOn η R R'`. -/
theorem isRingIso_iff_bijOn :
    IsRingIso η R add mul zero one R' add' mul' zero' one' ↔
      IsRingHom η R add mul zero one R' add' mul' zero' one' ∧ Set.BijOn η R R' := by
  constructor
  · rintro ⟨hη, ζ, hζ, hleft, hright⟩
    refine ⟨hη, hη.2.2.1, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_,
      fun y hy ↦ ⟨ζ y, hζ.2.2.1 hy, hright y hy⟩⟩
    rw [← hleft x₁ hx₁, ← hleft x₂ hx₂, heq]
  · rintro ⟨hη, hbij⟩
    classical
    let ζ : β → α := fun y ↦ if h : ∃ x ∈ R, η x = y then h.choose else zero
    have hζ_left : ∀ x ∈ R, ζ (η x) = x := fun x hx ↦ by
      have hex : ∃ x' ∈ R, η x' = η x := ⟨x, hx, rfl⟩
      rw [show ζ (η x) = hex.choose from dite_eq_left_of_eq_true (eq_true hex)]
      exact hbij.injOn hex.choose_spec.1 hx hex.choose_spec.2
    have hζ_mem : ∀ y ∈ R', ζ y ∈ R ∧ η (ζ y) = y := fun y hy ↦ by
      have hex : ∃ x ∈ R, η x = y := hbij.surjOn hy
      rw [show ζ y = hex.choose from dite_eq_left_of_eq_true (eq_true hex)]
      exact hex.choose_spec
    refine ⟨hη, ζ, ⟨hη.2.1, hη.1, fun y hy ↦ (hζ_mem y hy).1,
      fun y₁ y₂ hy₁ hy₂ ↦ ?_, ?_, fun y₁ y₂ hy₁ hy₂ ↦ ?_, ?_⟩,
      hζ_left, fun y hy ↦ (hζ_mem y hy).2⟩
    · obtain ⟨hx₁, heq₁⟩ := hζ_mem y₁ hy₁; obtain ⟨hx₂, heq₂⟩ := hζ_mem y₂ hy₂
      calc ζ (add' y₁ y₂) = ζ (add' (η (ζ y₁)) (η (ζ y₂))) := by rw [heq₁, heq₂]
        _ = ζ (η (add (ζ y₁) (ζ y₂))) := by rw [← hη.2.2.2.1 hx₁ hx₂]
        _ = add (ζ y₁) (ζ y₂) := hζ_left _ (hη.1.1.2.1 hx₁ hx₂)
    · rw [← hη.2.2.2.2.1]; exact hζ_left zero hη.1.1.1
    · obtain ⟨hx₁, heq₁⟩ := hζ_mem y₁ hy₁; obtain ⟨hx₂, heq₂⟩ := hζ_mem y₂ hy₂
      calc ζ (mul' y₁ y₂) = ζ (mul' (η (ζ y₁)) (η (ζ y₂))) := by rw [heq₁, heq₂]
        _ = ζ (η (mul (ζ y₁) (ζ y₂))) := by rw [← hη.2.2.2.2.2.1 hx₁ hx₂]
        _ = mul (ζ y₁) (ζ y₂) := hζ_left _ (hη.1.2.1.2.1 hx₁ hx₂)
    · rw [← hη.2.2.2.2.2.2]; exact hζ_left one hη.1.2.1.1

/-- Canonical bundled `RingHom` `↥R →+* ↥R'` induced by `IsRingHom`. -/
noncomputable def IsRingHom.toRingHom
    (h : IsRingHom η R add mul zero one R' add' mul' zero' one') :
    @RingHom ↥R ↥R' h.1.toRing.toNonAssocSemiring h.2.1.toRing.toNonAssocSemiring :=
  @RingHom.mk ↥R ↥R' h.1.toRing.toNonAssocSemiring h.2.1.toRing.toNonAssocSemiring
    (@MonoidHom.mk ↥R ↥R' h.1.toRing.toMulOneClass.toMulOne h.2.1.toRing.toMulOneClass.toMulOne
      (@OneHom.mk ↥R ↥R' h.1.toRing.toOne h.2.1.toRing.toOne
        (fun x ↦ ⟨η x.1, h.2.2.1 x.2⟩) (Subtype.ext h.2.2.2.2.2.2))
      fun x y ↦ Subtype.ext (h.2.2.2.2.2.1 x.2 y.2))
    (Subtype.ext h.2.2.2.2.1) (fun x y ↦ Subtype.ext (h.2.2.2.1 x.2 y.2))

@[simp, grind =]
theorem IsRingHom.toRingHom_apply
    (h : IsRingHom η R add mul zero one R' add' mul' zero' one') (x : ↥R) :
    (@DFunLike.coe _ ↥R (fun _ ↦ ↥R') (@RingHom.instFunLike ↥R ↥R'
      h.1.toRing.toNonAssocSemiring h.2.1.toRing.toNonAssocSemiring) h.toRingHom x) =
      ⟨η x.1, h.2.2.1 x.2⟩ := rfl

/-- Canonical bundled `RingEquiv` `↥R ≃+* ↥R'` induced by `IsRingIso`. -/
noncomputable def IsRingIso.toRingEquiv
    (h : IsRingIso η R add mul zero one R' add' mul' zero' one') :
    @RingEquiv ↥R ↥R' h.1.1.toRing.toMul h.1.2.1.toRing.toMul
      h.1.1.toRing.toAdd h.1.2.1.toRing.toAdd :=
  @RingEquiv.mk ↥R ↥R' h.1.1.toRing.toMul h.1.2.1.toRing.toMul
    h.1.1.toRing.toAdd h.1.2.1.toRing.toAdd (isRingIso_iff_bijOn.mp h).2.equiv
    (fun x y ↦ Subtype.ext (h.1.2.2.2.2.2.1 x.2 y.2))
    (fun x y ↦ Subtype.ext (h.1.2.2.2.1 x.2 y.2))

@[simp, grind =]
theorem IsRingIso.toRingEquiv_apply
    (h : IsRingIso η R add mul zero one R' add' mul' zero' one') (x : ↥R) :
    (@DFunLike.coe _ ↥R (fun _ ↦ ↥R') (@EquivLike.toFunLike _ ↥R ↥R'
      (@RingEquiv.instEquivLike ↥R ↥R' h.1.1.toRing.toMul h.1.2.1.toRing.toMul
        h.1.1.toRing.toAdd h.1.2.1.toRing.toAdd)) h.toRingEquiv x) =
      ⟨η x.1, h.1.2.2.1 x.2⟩ := rfl

/-- Extensional lift of `↥R →+* ↥R'` to `α → β` taking value `zero'` outside `R`. -/
noncomputable def ringHomExtend (hR : IsRing R add mul zero one)
    (hR' : IsRing R' add' mul' zero' one')
    (f : @RingHom ↥R ↥R' hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring)
    (a : α) : β :=
  @dite β (a ∈ R) (Classical.propDecidable _)
    (fun ha ↦ (@DFunLike.coe _ ↥R (fun _ ↦ ↥R') (@RingHom.instFunLike ↥R ↥R'
      hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring) f ⟨a, ha⟩).1)
    (fun _ ↦ zero')

@[simp, grind =]
theorem ringHomExtend_of_mem (hR : IsRing R add mul zero one)
    (hR' : IsRing R' add' mul' zero' one')
    (f : @RingHom ↥R ↥R' hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring)
    {a : α} (ha : a ∈ R) :
    ringHomExtend hR hR' f a = (@DFunLike.coe _ ↥R (fun _ ↦ ↥R') (@RingHom.instFunLike ↥R ↥R'
      hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring) f ⟨a, ha⟩).1 :=
  dite_eq_left_of_eq_true (eq_true ha)

theorem ringHomExtend_of_notMem (hR : IsRing R add mul zero one)
    (hR' : IsRing R' add' mul' zero' one')
    (f : @RingHom ↥R ↥R' hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring)
    {a : α} (ha : a ∉ R) : ringHomExtend hR hR' f a = zero' :=
  dite_eq_right_of_eq_false (eq_false ha)

theorem isExtMap_ringHomExtend (hR : IsRing R add mul zero one)
    (hR' : IsRing R' add' mul' zero' one')
    (f : @RingHom ↥R ↥R' hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring) :
    IsExtMap (ringHomExtend hR hR' f) R R' zero' :=
  ⟨fun _ ha ↦ by rw [ringHomExtend_of_mem hR hR' f ha]; exact Subtype.prop _,
    fun _ ha ↦ ringHomExtend_of_notMem hR hR' f ha⟩

theorem isRingHom_ringHomExtend (hR : IsRing R add mul zero one)
    (hR' : IsRing R' add' mul' zero' one')
    (f : @RingHom ↥R ↥R' hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring) :
    IsRingHom (ringHomExtend hR hR' f) R add mul zero one R' add' mul' zero' one' := by
  have helper : ∀ {A : Type u} {B : Type v} [_root_.Ring A] [_root_.Ring B] (g : A →+* B),
      (∀ x y : A, g (x + y) = g x + g y) ∧ g 0 = 0 ∧
        (∀ x y : A, g (x * y) = g x * g y) ∧ g 1 = 1 :=
    fun g ↦ ⟨map_add g, map_zero g, map_mul g, map_one g⟩
  obtain ⟨hadd, hzero, hmul, hone⟩ := @helper ↥R ↥R' hR.toRing hR'.toRing f
  refine ⟨hR, hR', (isExtMap_ringHomExtend hR hR' f).1, fun x y hx hy ↦ ?_, ?_,
    fun x y hx hy ↦ ?_, ?_⟩
  · rw [ringHomExtend_of_mem hR hR' f (hR.1.2.1 hx hy),
      ringHomExtend_of_mem hR hR' f hx, ringHomExtend_of_mem hR hR' f hy]
    exact congrArg Subtype.val (hadd ⟨x, hx⟩ ⟨y, hy⟩)
  · rw [ringHomExtend_of_mem hR hR' f hR.1.1]; exact congrArg Subtype.val hzero
  · rw [ringHomExtend_of_mem hR hR' f (hR.2.1.2.1 hx hy),
      ringHomExtend_of_mem hR hR' f hx, ringHomExtend_of_mem hR hR' f hy]
    exact congrArg Subtype.val (hmul ⟨x, hx⟩ ⟨y, hy⟩)
  · rw [ringHomExtend_of_mem hR hR' f hR.2.1.1]; exact congrArg Subtype.val hone

/-- Extending `↥R ≃+* ↥R'` yields a carrier-set ring isomorphism `IsRingIso`. -/
theorem isRingIso_ringEquivExtend (hR : IsRing R add mul zero one)
    (hR' : IsRing R' add' mul' zero' one')
    (e : @RingEquiv ↥R ↥R' hR.toRing.toMul hR'.toRing.toMul hR.toRing.toAdd hR'.toRing.toAdd) :
    IsRingIso (ringHomExtend hR hR' (@RingEquiv.toRingHom ↥R ↥R' hR.toRing.toNonAssocSemiring
      hR'.toRing.toNonAssocSemiring e)) R add mul zero one R' add' mul' zero' one' := by
  let f := @RingEquiv.toRingHom ↥R ↥R' hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring e
  let g := @RingEquiv.toRingHom ↥R' ↥R hR'.toRing.toNonAssocSemiring hR.toRing.toNonAssocSemiring
    (@RingEquiv.symm ↥R ↥R' hR.toRing.toMul hR'.toRing.toMul hR.toRing.toAdd hR'.toRing.toAdd e)
  have helper : ∀ {A : Type u} {B : Type v} [_root_.Ring A] [_root_.Ring B] (φ : A ≃+* B),
      (∀ x : A, (φ.symm : B →+* A) ((φ : A →+* B) x) = x) ∧
      (∀ y : B, (φ : A →+* B) ((φ.symm : B →+* A) y) = y) :=
    fun φ ↦ ⟨fun x ↦ φ.symm_apply_apply x, fun y ↦ φ.apply_symm_apply y⟩
  have invs := @helper ↥R ↥R' hR.toRing hR'.toRing e
  refine ⟨isRingHom_ringHomExtend hR hR' f, ringHomExtend hR' hR g,
    isRingHom_ringHomExtend hR' hR g, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hmem := (isExtMap_ringHomExtend hR hR' f).1 hx
    rw [ringHomExtend_of_mem hR' hR g hmem, show (⟨ringHomExtend hR hR' f x, hmem⟩ : ↥R') =
      @DFunLike.coe _ ↥R (fun _ ↦ ↥R') (@RingHom.instFunLike ↥R ↥R'
        hR.toRing.toNonAssocSemiring hR'.toRing.toNonAssocSemiring) f ⟨x, hx⟩ from
      Subtype.ext (ringHomExtend_of_mem hR hR' f hx)]
    exact congrArg Subtype.val (invs.1 ⟨x, hx⟩)
  · have hmem := (isExtMap_ringHomExtend hR' hR g).1 hy
    rw [ringHomExtend_of_mem hR hR' f hmem, show (⟨ringHomExtend hR' hR g y, hmem⟩ : ↥R) =
      @DFunLike.coe _ ↥R' (fun _ ↦ ↥R) (@RingHom.instFunLike ↥R' ↥R
        hR'.toRing.toNonAssocSemiring hR.toRing.toNonAssocSemiring) g ⟨y, hy⟩ from
      Subtype.ext (ringHomExtend_of_mem hR' hR g hy)]
    exact congrArg Subtype.val (invs.2 ⟨y, hy⟩)

theorem exists_isRingIso_of_ringEquiv (hR : IsRing R add mul zero one)
    (hR' : IsRing R' add' mul' zero' one')
    (e : @RingEquiv ↥R ↥R' hR.toRing.toMul hR'.toRing.toMul hR.toRing.toAdd hR'.toRing.toAdd) :
    ∃ η : α → β,
      IsRingIso η R add mul zero one R' add' mul' zero' one' ∧ IsExtMap η R R' zero' :=
  ⟨_, isRingIso_ringEquivExtend hR hR' e, isExtMap_ringHomExtend hR hR' _⟩

end RingHomAPI

/-! ### Ideals, products, sums, prime ideals, and maximal ideals -/

/-- Two-sided carrier-set ideal `I` of `(R, add, mul, zero, one)`. -/
def IsIdeal {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsRing R add mul zero one ∧ IsAddSubgroup I R add zero ∧
    (∀ ⦃a b : α⦄, a ∈ R → b ∈ I → mul a b ∈ I) ∧
    (∀ ⦃a b : α⦄, a ∈ R → b ∈ I → mul b a ∈ I)

theorem isIdeal_def {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) :
    IsIdeal I R add mul zero one ↔ IsRing R add mul zero one ∧ IsAddSubgroup I R add zero ∧
      (∀ ⦃a b : α⦄, a ∈ R → b ∈ I → mul a b ∈ I) ∧
      (∀ ⦃a b : α⦄, a ∈ R → b ∈ I → mul b a ∈ I) := Iff.rfl

/-- Additive subgroup of `R` generated by `G`. -/
def addSubgroupGenerated {α : Type u} (R : Set α) (add : α → α → α) (zero : α)
    (G : Set α) : Set α :=
  {x ∈ R | ∀ H : Set α, IsAddSubgroup H R add zero → G ⊆ H → x ∈ H}

/-- Product ideal `idealGenByProd R add mul zero 𝔞 𝖇`. -/
def idealGenByProd {α : Type u} (R : Set α) (add mul : α → α → α) (zero : α)
    (𝔞 𝖇 : Set α) : Set α :=
  addSubgroupGenerated R add zero {x | ∃ a ∈ 𝔞, ∃ b ∈ 𝖇, x = mul a b}

/-- Sum `∑ i ∈ s, 𝔞 i` as the additive subgroup generated by `⋃ i ∈ s, 𝔞 i`. -/
def idealSum {α : Type u} {ι : Type v} (R : Set α) (add : α → α → α) (zero : α)
    (s : Set ι) (𝔞 : ι → Set α) : Set α :=
  addSubgroupGenerated R add zero (⋃ i ∈ s, 𝔞 i)

/-- Prime ideal of a carrier-set commutative ring `(R, add, mul, zero, one)`. -/
def IsPrimeIdeal {α : Type u} (R I : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsCommRing R add mul zero one ∧ IsIdeal I R add mul zero one ∧ I ≠ R ∧
    ∀ ⦃x y : α⦄, x ∈ R → y ∈ R → mul x y ∈ I → x ∈ I ∨ y ∈ I

theorem isPrimeIdeal_def {α : Type u} (R I : Set α) (add mul : α → α → α) (zero one : α) :
    IsPrimeIdeal R I add mul zero one ↔
      IsCommRing R add mul zero one ∧ IsIdeal I R add mul zero one ∧ I ≠ R ∧
        ∀ ⦃x y : α⦄, x ∈ R → y ∈ R → mul x y ∈ I → x ∈ I ∨ y ∈ I := Iff.rfl

/-- Maximal ideal of a carrier-set commutative ring `(R, add, mul, zero, one)`. -/
def IsMaxIdeal {α : Type u} (R I : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsCommRing R add mul zero one ∧ IsIdeal I R add mul zero one ∧ I ≠ R ∧
    ∀ ⦃𝔞 : Set α⦄, IsIdeal 𝔞 R add mul zero one → 𝔞 ≠ R → I ⊆ 𝔞 → I = 𝔞

theorem isMaxIdeal_def {α : Type u} (R I : Set α) (add mul : α → α → α) (zero one : α) :
    IsMaxIdeal R I add mul zero one ↔
      IsCommRing R add mul zero one ∧ IsIdeal I R add mul zero one ∧ I ≠ R ∧
        ∀ ⦃𝔞 : Set α⦄, IsIdeal 𝔞 R add mul zero one → 𝔞 ≠ R → I ⊆ 𝔞 → I = 𝔞 := Iff.rfl

section IdealAPI

variable {α : Type u} {I J 𝔞 𝖇 R : Set α} {add mul : α → α → α} {zero one : α}

/-- Every carrier-set ring is an ideal of itself (`article.tex` line 263). -/
theorem ideal_self (hR : IsRing R add mul zero one) : IsIdeal R R add mul zero one :=
  ⟨hR, ⟨hR.1, Set.Subset.rfl, hR.1.1, fun _ _ ha hb ↦ hR.1.2.1 ha hb, fun _ _ _ hb _ ↦ hb⟩,
    fun _ _ ha hb ↦ hR.2.1.2.1 ha hb, fun _ _ ha hb ↦ hR.2.1.2.1 hb ha⟩

/-- `{zero}` is an ideal of any carrier-set ring (`article.tex` line 267). -/
theorem ideal_singleton_zero (hR : IsRing R add mul zero one) :
    IsIdeal ({zero} : Set α) R add mul zero one := by
  refine ⟨hR, ⟨hR.1, Set.singleton_subset_iff.mpr hR.1.1, rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro a b ha hb; rw [Set.mem_singleton_iff] at ha hb ⊢; rw [ha, hb, hR.1.2.2.2.2.1 hR.1.1]
  · intro a b ha hb hab; rw [Set.mem_singleton_iff] at ha ⊢; rwa [ha, hR.1.2.2.2.2.1 hb] at hab
  · intro a b ha hb; rw [Set.mem_singleton_iff] at hb ⊢; rw [hb, hR.mul_zero ha]
  · intro a b ha hb; rw [Set.mem_singleton_iff] at hb ⊢; rw [hb, hR.zero_mul ha]

theorem mem_addSubgroupGenerated_of_mem {G : Set α} (hG : G ⊆ R) {x : α} (hx : x ∈ G) :
    x ∈ addSubgroupGenerated R add zero G := ⟨hG hx, fun _ _ hsub ↦ hsub hx⟩

theorem isAddSubgroup_addSubgroupGenerated (hG : IsAddAbGroup R add zero) (G : Set α) :
    IsAddSubgroup (addSubgroupGenerated R add zero G) R add zero :=
  ⟨hG, fun _ hx ↦ hx.1, ⟨hG.1, fun _ hH _ ↦ hH.2.2.1⟩,
    fun _ _ ha hb ↦ ⟨hG.2.1 ha.1 hb.1, fun H hH hGH ↦ hH.2.2.2.1 (ha.2 H hH hGH)
      (hb.2 H hH hGH)⟩,
    fun _ _ ha hb hab ↦ ⟨hb, fun H hH hGH ↦ hH.2.2.2.2 (ha.2 H hH hGH) hb hab⟩⟩

theorem addSubgroupGenerated_eq_sInter (hG : IsAddAbGroup R add zero) {G : Set α} (hGR : G ⊆ R) :
    addSubgroupGenerated R add zero G = ⋂₀ {H : Set α | IsAddSubgroup H R add zero ∧ G ⊆ H} :=
  Set.Subset.antisymm (fun _ hx H hH ↦ hx.2 H hH.1 hH.2)
    (fun _ hx ↦ ⟨hx R ⟨⟨hG, Set.Subset.rfl, hG.1, fun _ _ ha hb ↦ hG.2.1 ha hb,
      fun _ _ _ hb _ ↦ hb⟩, hGR⟩, fun H hH hGH ↦ hx H ⟨hH, hGH⟩⟩)

private lemma foldr_mem_of_mem {R : Set α} {add : α → α → α} {zero : α}
    (hR : IsAddAbGroup R add zero) {P : α → Prop} (hPR : ∀ y, P y → y ∈ R) :
    ∀ l : List α, (∀ y ∈ l, P y) → l.foldr add zero ∈ R
  | [], _ => hR.1
  | y :: ys, hl => hR.2.1 (hPR y (hl y List.mem_cons_self))
      (foldr_mem_of_mem hR hPR ys fun w hw ↦ hl w (List.mem_cons_of_mem y hw))

/-- Inductive finite-sum characterization of `addSubgroupGenerated` when `G ⊆ R`. -/
theorem mem_addSubgroupGenerated_iff_exists_list (hR : IsAddAbGroup R add zero) {G : Set α}
    (hGR : G ⊆ R) {x : α} :
    x ∈ addSubgroupGenerated R add zero G ↔
      ∃ l : List α, (∀ y ∈ l, y ∈ G ∨ ∃ g ∈ G, y = negOn R add zero g) ∧
        x = l.foldr add zero := by
  let P : α → Prop := fun y ↦ y ∈ G ∨ ∃ g ∈ G, y = negOn R add zero g
  have hPR : ∀ y, P y → y ∈ R := by
    rintro y (hyG | ⟨g, hgG, rfl⟩); exacts [hGR hyG, negOn_mem_of_group hR (hGR hgG)]
  let H : Set α := {z | ∃ l : List α, (∀ y ∈ l, P y) ∧ z = l.foldr add zero}
  have hH_sub_R : H ⊆ R := fun z ⟨l, hl, hz⟩ ↦ hz ▸ foldr_mem_of_mem hR hPR l hl
  have hfold_append : ∀ l₁ l₂ : List α, (∀ y ∈ l₁, P y) → (∀ y ∈ l₂, P y) →
      (l₁ ++ l₂).foldr add zero = add (l₁.foldr add zero) (l₂.foldr add zero) := by
    intro l₁ l₂ hl₁ hl₂
    induction l₁ with
    | nil => simp [hR.2.2.2.2.1 (foldr_mem_of_mem hR hPR l₂ hl₂)]
    | cons a as iha =>
        have has : ∀ w ∈ as, P w := fun w hw ↦ hl₁ w (List.mem_cons_of_mem a hw)
        simp only [List.cons_append, List.foldr_cons]
        rw [iha has, hR.2.2.1 (hPR a (hl₁ a List.mem_cons_self))
          (foldr_mem_of_mem hR hPR as has) (foldr_mem_of_mem hR hPR l₂ hl₂)]
  have hH_add : IsAddSubgroup H R add zero := by
    refine ⟨hR, hH_sub_R, ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩,
      fun _ _ ⟨l₁, hl₁, ha⟩ ⟨l₂, hl₂, hb⟩ ↦ ha ▸ hb ▸ ⟨l₁ ++ l₂,
        fun y hy ↦ (List.mem_append.mp hy).elim (hl₁ y) (hl₂ y),
        (hfold_append l₁ l₂ hl₁ hl₂).symm⟩, ?_⟩
    rintro a b ⟨l, hl, rfl⟩ hb hab
    have hb_eq := hR.eq_negOn_of_add_eq_zero (hH_sub_R ⟨l, hl, rfl⟩) hb hab
    suffices negOn R add zero (l.foldr add zero) ∈ H from hb_eq ▸ this
    clear hb hab hb_eq
    induction l with
    | nil =>
        have h0 := (hR.eq_negOn_of_add_eq_zero hR.1 hR.1 (hR.2.2.2.2.1 hR.1)).symm
        exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp [h0]⟩
    | cons y ys ih =>
        have hys : ∀ w ∈ ys, P w := fun w hw ↦ hl w (List.mem_cons_of_mem y hw)
        have hyR := hPR y (hl y List.mem_cons_self)
        have hys_fold := hH_sub_R ⟨ys, hys, rfl⟩
        have hy_neg_mem : negOn R add zero y ∈ H := by
          rcases hl y List.mem_cons_self with hyG | ⟨g, hgG, rfl⟩
          · exact ⟨[negOn R add zero y], fun w hw ↦ List.mem_singleton.mp hw ▸
              Or.inr ⟨y, hyG, rfl⟩, (add_zero_of_group hR (negOn_mem_of_group hR hyR)).symm⟩
          · have hgR := hGR hgG
            have hnn := (hR.eq_negOn_of_add_eq_zero (negOn_mem_of_group hR hgR) hgR
              (negOn_add_of_group hR hgR)).symm
            exact ⟨[g], fun w hw ↦ List.mem_singleton.mp hw ▸ Or.inl hgG,
              by rw [List.foldr_cons, List.foldr_nil, add_zero_of_group hR hgR, hnn]⟩
        have hsum_eq : negOn R add zero (add y (ys.foldr add zero)) =
            add (negOn R add zero y) (negOn R add zero (ys.foldr add zero)) := by
          refine (hR.eq_negOn_of_add_eq_zero (hR.2.1 hyR hys_fold)
            (hR.2.1 (negOn_mem_of_group hR hyR) (negOn_mem_of_group hR hys_fold)) ?_).symm
          calc add (add y (ys.foldr add zero))
                (add (negOn R add zero y) (negOn R add zero (ys.foldr add zero)))
              = add y (add (ys.foldr add zero)
                  (add (negOn R add zero y) (negOn R add zero (ys.foldr add zero)))) :=
                hR.2.2.1 hyR hys_fold
                  (hR.2.1 (negOn_mem_of_group hR hyR) (negOn_mem_of_group hR hys_fold))
            _ = add y (add (add (ys.foldr add zero) (negOn R add zero y))
                  (negOn R add zero (ys.foldr add zero))) := by
                rw [hR.2.2.1 hys_fold (negOn_mem_of_group hR hyR) (negOn_mem_of_group hR hys_fold)]
            _ = add y (add (add (negOn R add zero y) (ys.foldr add zero))
                  (negOn R add zero (ys.foldr add zero))) := by
                rw [hR.2.2.2.1 hys_fold (negOn_mem_of_group hR hyR)]
            _ = add y (add (negOn R add zero y)
                  (add (ys.foldr add zero) (negOn R add zero (ys.foldr add zero)))) := by
                rw [← hR.2.2.1 (negOn_mem_of_group hR hyR) hys_fold
                  (negOn_mem_of_group hR hys_fold)]
            _ = add y (negOn R add zero y) := by
                rw [add_negOn_of_group hR hys_fold,
                  add_zero_of_group hR (negOn_mem_of_group hR hyR)]
            _ = zero := add_negOn_of_group hR hyR
        obtain ⟨l₁, hl₁, heq₁⟩ := hy_neg_mem; obtain ⟨l₂, hl₂, heq₂⟩ := ih hys
        rw [List.foldr_cons, hsum_eq, heq₁, heq₂]
        exact ⟨l₁ ++ l₂, fun w hw ↦ (List.mem_append.mp hw).elim (hl₁ w) (hl₂ w),
          (hfold_append l₁ l₂ hl₁ hl₂).symm⟩
  have hGH : G ⊆ H := fun g hg ↦
    ⟨[g], fun y hy ↦ Or.inl (List.mem_singleton.mp hy ▸ hg),
      by rw [List.foldr_cons, List.foldr_nil, add_zero_of_group hR (hGR hg)]⟩
  refine ⟨fun hx ↦ hx.2 H hH_add hGH, ?_⟩
  rintro ⟨l, hl, rfl⟩
  induction l with
  | nil => exact (isAddSubgroup_addSubgroupGenerated hR G).2.2.1
  | cons y ys ih =>
      have hy_mem : y ∈ addSubgroupGenerated R add zero G := by
        rcases hl y List.mem_cons_self with hyG | ⟨g, hgG, rfl⟩
        · exact mem_addSubgroupGenerated_of_mem hGR hyG
        · exact (isAddSubgroup_addSubgroupGenerated hR G).negOn_mem
            (mem_addSubgroupGenerated_of_mem hGR hgG)
      exact (isAddSubgroup_addSubgroupGenerated hR G).2.2.2.1 hy_mem
        (ih fun w hw ↦ hl w (List.mem_cons_of_mem y hw))

private lemma addSubgroupGenerated_mul_closed_aux (hR : IsRing R add mul zero one)
    {G : Set α} (hGR : G ⊆ R)
    (hleft : ∀ ⦃r g : α⦄, r ∈ R → g ∈ G → mul r g ∈ addSubgroupGenerated R add zero G)
    (hright : ∀ ⦃r g : α⦄, r ∈ R → g ∈ G → mul g r ∈ addSubgroupGenerated R add zero G) :
    IsIdeal (addSubgroupGenerated R add zero G) R add mul zero one := by
  let P : α → Prop := fun y ↦ y ∈ G ∨ ∃ g ∈ G, y = negOn R add zero g
  have hPR : ∀ y, P y → y ∈ R := by
    rintro y (hyG | ⟨g, hgG, rfl⟩); exacts [hGR hyG, negOn_mem_of_group hR.1 (hGR hgG)]
  have step : ∀ {f : α → α}, (∀ {u v : α}, u ∈ R → v ∈ R → f (add u v) = add (f u) (f v)) →
      f zero = zero → (∀ {g : α}, g ∈ G → f (negOn R add zero g) = negOn R add zero (f g)) →
      (∀ {g : α}, g ∈ G → f g ∈ addSubgroupGenerated R add zero G) →
      ∀ {x : α}, x ∈ addSubgroupGenerated R add zero G →
        f x ∈ addSubgroupGenerated R add zero G := by
    intro f hf_add hf_zero hf_neg hf_G x hx
    rw [mem_addSubgroupGenerated_iff_exists_list hR.1 hGR] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    induction l with
    | nil =>
        rw [List.foldr_nil, hf_zero]
        exact (isAddSubgroup_addSubgroupGenerated hR.1 G).2.2.1
    | cons y ys ih =>
        have hys : ∀ w ∈ ys, P w := fun w hw ↦ hl w (List.mem_cons_of_mem y hw)
        have hfy : f y ∈ addSubgroupGenerated R add zero G := by
          rcases hl y List.mem_cons_self with hyG | ⟨g, hgG, rfl⟩
          · exact hf_G hyG
          · rw [hf_neg hgG]
            exact (isAddSubgroup_addSubgroupGenerated hR.1 G).negOn_mem (hf_G hgG)
        rw [List.foldr_cons, hf_add (hPR y (hl y List.mem_cons_self))
          (foldr_mem_of_mem hR.1 hPR ys hys)]
        exact (isAddSubgroup_addSubgroupGenerated hR.1 G).2.2.2.1 hfy (ih hys)
  refine ⟨hR, isAddSubgroup_addSubgroupGenerated hR.1 G,
    fun r _ hr hx ↦ @step (mul r ·) (fun hu hv ↦ hR.2.2.1 hr hu hv) (hR.mul_zero hr)
      (fun hg ↦ hR.mul_negOn hr (hGR hg)) (fun hg ↦ hleft hr hg) _ hx,
    fun r _ hr hx ↦ @step (fun z ↦ mul z r) (fun hu hv ↦ hR.2.2.2 hu hv hr) (hR.zero_mul hr)
      (fun hg ↦ hR.negOn_mul (hGR hg) hr) (fun hg ↦ hright hr hg) _ hx⟩

/-- Product of two ideals `𝔞`, `𝖇` is an ideal of `R` (`article.tex` lines 291–294). -/
theorem ideal_idealGenByProd (h𝔞 : IsIdeal 𝔞 R add mul zero one)
    (h𝖇 : IsIdeal 𝖇 R add mul zero one) :
    IsIdeal (idealGenByProd R add mul zero 𝔞 𝖇) R add mul zero one := by
  have hGR : {x | ∃ a ∈ 𝔞, ∃ b ∈ 𝖇, x = mul a b} ⊆ R := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact h𝔞.1.2.1.2.1 (h𝔞.2.1.2.1 ha) (h𝖇.2.1.2.1 hb)
  refine addSubgroupGenerated_mul_closed_aux h𝔞.1 hGR ?_ ?_
  · rintro r _ hr ⟨a, ha, b, hb, rfl⟩
    rw [← h𝔞.1.2.1.2.2.1 hr (h𝔞.2.1.2.1 ha) (h𝖇.2.1.2.1 hb)]
    exact mem_addSubgroupGenerated_of_mem hGR ⟨mul r a, h𝔞.2.2.1 hr ha, b, hb, rfl⟩
  · rintro r _ hr ⟨a, ha, b, hb, rfl⟩
    rw [h𝔞.1.2.1.2.2.1 (h𝔞.2.1.2.1 ha) (h𝖇.2.1.2.1 hb) hr]
    exact mem_addSubgroupGenerated_of_mem hGR ⟨a, ha, mul b r, h𝖇.2.2.2 hr hb, rfl⟩

/-- Intersection characterization of `idealGenByProd` (`article.tex` lines 302–306). -/
theorem idealGenByProd_eq_sInter (h𝔞 : IsIdeal 𝔞 R add mul zero one)
    (h𝖇 : IsIdeal 𝖇 R add mul zero one) :
    idealGenByProd R add mul zero 𝔞 𝖇 =
      ⋂₀ {I : Set α | IsIdeal I R add mul zero one ∧
        {x | ∃ a ∈ 𝔞, ∃ b ∈ 𝖇, x = mul a b} ⊆ I} := by
  refine Set.Subset.antisymm (fun _ hx I ⟨hI, hsub⟩ ↦ hx.2 I hI.2.1 hsub)
    (Set.sInter_subset_of_mem ⟨ideal_idealGenByProd h𝔞 h𝖇, fun _ hx ↦
      mem_addSubgroupGenerated_of_mem ?_ hx⟩)
  rintro _ ⟨a, ha, b, hb, rfl⟩; exact h𝔞.1.2.1.2.1 (h𝔞.2.1.2.1 ha) (h𝖇.2.1.2.1 hb)

/-- Sum of an indexed family of ideals is an ideal of `R` (`article.tex` lines 308–313). -/
theorem ideal_idealSum {ι : Type v} (hR : IsRing R add mul zero one) {s : Set ι}
    {𝔞 : ι → Set α} (h𝔞 : ∀ i ∈ s, IsIdeal (𝔞 i) R add mul zero one) :
    IsIdeal (idealSum R add zero s 𝔞) R add mul zero one := by
  have hGR : (⋃ i ∈ s, 𝔞 i) ⊆ R := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx; exact (h𝔞 i hi).2.1.2.1 hxi
  refine addSubgroupGenerated_mul_closed_aux hR hGR ?_ ?_
  · intro r x hr hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact mem_addSubgroupGenerated_of_mem hGR (Set.mem_iUnion₂.mpr ⟨i, hi, (h𝔞 i hi).2.2.1 hr hxi⟩)
  · intro r x hr hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact mem_addSubgroupGenerated_of_mem hGR (Set.mem_iUnion₂.mpr ⟨i, hi, (h𝔞 i hi).2.2.2 hr hxi⟩)

/-- Finite-sum characterization of `idealSum` (`article.tex` line 310). -/
theorem mem_idealSum_iff_exists_list {ι : Type v} (hR : IsRing R add mul zero one) {s : Set ι}
    {𝔞 : ι → Set α} (h𝔞 : ∀ i ∈ s, IsIdeal (𝔞 i) R add mul zero one) {x : α} :
    x ∈ idealSum R add zero s 𝔞 ↔
      ∃ l : List α, (∀ y ∈ l, ∃ i ∈ s, y ∈ 𝔞 i) ∧ x = l.foldr add zero := by
  have hGR : (⋃ i ∈ s, 𝔞 i) ⊆ R := fun y hy ↦ by
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy; exact (h𝔞 i hi).2.1.2.1 hyi
  rw [idealSum, mem_addSubgroupGenerated_iff_exists_list hR.1 hGR]
  refine ⟨fun ⟨l, hl, hx⟩ ↦ ⟨l, fun y hy ↦ ?_, hx⟩, fun ⟨l, hl, hx⟩ ↦ ⟨l, fun y hy ↦
    Or.inl (Set.mem_iUnion₂.mpr (by obtain ⟨i, hi, hyi⟩ := hl y hy; exact ⟨i, hi, hyi⟩)), hx⟩⟩
  rcases hl y hy with hyU | ⟨g, hgU, rfl⟩
  · obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hyU; exact ⟨i, hi, hyi⟩
  · obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp hgU; exact ⟨i, hi, (h𝔞 i hi).2.1.negOn_mem hgi⟩

/-- In a prime ideal `I` of `R`, `one ∉ I` (`article.tex` line 343). -/
theorem IsPrimeIdeal.one_notMem (h : IsPrimeIdeal R I add mul zero one) : one ∉ I := by
  intro h1; apply h.2.2.1
  refine Set.Subset.antisymm h.2.1.2.1.2.1 fun x hx ↦ ?_
  rw [← h.1.1.2.1.2.2.2.2 hx]; exact h.2.1.2.2.1 hx h1

/-- Complement `R \ I` of a prime ideal is a multiplicative submonoid
(`article.tex` lines 358, 706). -/
theorem IsPrimeIdeal.isSubmonoid_diff (h : IsPrimeIdeal R I add mul zero one) :
    IsSubmonoid (R \ I) R mul one :=
  ⟨h.1.1.2.1, Set.sdiff_subset, fun _ _ ⟨haR, haI⟩ ⟨hbR, hbI⟩ ↦
    ⟨h.1.1.2.1.2.1 haR hbR, fun hab ↦ (h.2.2.2 haR hbR hab).elim haI hbI⟩,
    ⟨h.1.1.2.1.1, h.one_notMem⟩⟩

/-- Canonical bundled `Ideal ↥R` induced by `IsIdeal I R add mul zero one`. -/
noncomputable def IsIdeal.toIdeal {I R : Set α} {add mul : α → α → α} {zero one : α}
    (hI : IsIdeal I R add mul zero one) : @Ideal ↥R hI.1.toRing.toSemiring :=
  have mkIdeal : ∀ {A : Type u} [_root_.Ring A] (S : Set A),
      (0 : A) ∈ S → (∀ {x y : A}, x ∈ S → y ∈ S → x + y ∈ S) →
      (∀ (c : A) {x : A}, x ∈ S → c * x ∈ S) → Ideal A := fun S h0 hadd hsmul ↦
    { carrier := S, zero_mem' := h0, add_mem' := hadd, smul_mem' := fun c _ hx ↦ hsmul c hx }
  @mkIdeal ↥R hI.1.toRing (Subtype.val ⁻¹' I) hI.2.1.2.2.1
    (fun ha hb ↦ hI.2.1.2.2.2.1 ha hb) (fun c _ hx ↦ hI.2.2.1 c.2 hx)

@[simp, grind =]
theorem IsIdeal.mem_toIdeal_iff (hI : IsIdeal I R add mul zero one) (x : ↥R) :
    @Membership.mem ↥R (@Ideal ↥R hI.1.toRing.toSemiring)
      (@SetLike.instMembership (@Ideal ↥R hI.1.toRing.toSemiring) ↥R
        (@Submodule.setLike ↥R ↥R hI.1.toRing.toSemiring
          hI.1.toRing.toAddCommGroup.toAddCommMonoid
          (@Semiring.toModule ↥R hI.1.toRing.toSemiring))) hI.toIdeal x ↔ x.1 ∈ I := Iff.rfl

private lemma ideal_ext_ring {A : Type u} [_root_.Ring A] {K₁ K₂ : Ideal A}
    (h : ∀ x : A, x ∈ K₁ ↔ x ∈ K₂) : K₁ = K₂ := SetLike.ext h

private lemma leftIdeal_coe_image_aux (hR : IsRing R add mul zero one)
    (J : @Ideal ↥R hR.toRing.toSemiring) :
    IsAddSubgroup (Subtype.val '' (J : Set ↥R)) R add zero ∧
      ∀ ⦃a b : α⦄, a ∈ R → b ∈ Subtype.val '' (J : Set ↥R) →
        mul a b ∈ Subtype.val '' (J : Set ↥R) := by
  have helper : ∀ {A : Type u} [_root_.Ring A] (K : Ideal A),
      (0 : A) ∈ K ∧ (∀ a b : A, a ∈ K → b ∈ K → a + b ∈ K) ∧
      (∀ a : A, a ∈ K → -a ∈ K) ∧ (∀ c a : A, a ∈ K → c * a ∈ K) :=
    fun K ↦ ⟨K.zero_mem, fun _ _ ha hb ↦ K.add_mem ha hb, fun _ ha ↦ K.neg_mem ha,
      fun c _ ha ↦ K.mul_mem_left c ha⟩
  obtain ⟨h0, hadd, hneg, hmul⟩ := @helper ↥R hR.toRing J
  refine ⟨⟨hR.1, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2, ⟨⟨zero, hR.1.1⟩, h0, rfl⟩,
    fun _ _ ⟨a, haJ, ha⟩ ⟨b, hbJ, hb⟩ ↦ ha ▸ hb ▸
      ⟨⟨add a.1 b.1, hR.1.2.1 a.2 b.2⟩, hadd a b haJ hbJ, rfl⟩,
    fun _ b ⟨a, haJ, ha⟩ hbR hab ↦ ⟨⟨b, hbR⟩, ?_, rfl⟩⟩, ?_⟩
  · have hneg_eq : (⟨b, hbR⟩ : ↥R) = @Neg.neg ↥R hR.toRing.toNeg a :=
      Subtype.ext (hR.1.eq_negOn_of_add_eq_zero a.2 hbR (ha ▸ hab))
    exact hneg_eq ▸ hneg a haJ
  · rintro a _ haR ⟨b, hbJ, rfl⟩
    exact ⟨⟨mul a b.1, hR.2.1.2.1 haR b.2⟩, hmul ⟨a, haR⟩ b hbJ, rfl⟩

/-- Canonical carrier-set ideal `Subtype.val '' J` in `R` for a carrier-set commutative ring. -/
theorem isIdeal_coe_image (hR : IsCommRing R add mul zero one)
    (J : @Ideal ↥R hR.toCommRing.toSemiring) :
    IsIdeal (Subtype.val '' (J : Set ↥R)) R add mul zero one := by
  obtain ⟨hsub, hleft⟩ := leftIdeal_coe_image_aux hR.1 J
  refine ⟨hR.1, hsub, hleft, fun a _ haR ⟨b, hbJ, hba⟩ ↦ ?_⟩
  rw [← hba, hR.2 b.2 haR]
  exact hleft haR ⟨b, hbJ, rfl⟩

theorem isIdeal_iff_exists_ideal (hR : IsCommRing R add mul zero one) :
    IsIdeal I R add mul zero one ↔
      ∃ J : @Ideal ↥R hR.toCommRing.toSemiring, I = Subtype.val '' (J : Set ↥R) :=
  ⟨fun hI ↦ ⟨hI.toIdeal, Set.ext fun x ↦ ⟨fun hx ↦ ⟨⟨x, hI.2.1.2.1 hx⟩, hx, rfl⟩,
      fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩⟩,
    fun ⟨_, hJ⟩ ↦ by subst hJ; exact isIdeal_coe_image hR _⟩

theorem isPrimeIdeal_iff_isPrime (hR : IsCommRing R add mul zero one) :
    IsPrimeIdeal R I add mul zero one ↔
      ∃ hI : IsIdeal I R add mul zero one,
        @Ideal.IsPrime ↥R hR.toCommRing.toSemiring hI.toIdeal := by
  have helper : ∀ {A : Type u} [_root_.CommRing A] (K : Ideal A),
      K.IsPrime ↔ K ≠ ⊤ ∧ ∀ x y : A, x * y ∈ K → x ∈ K ∨ y ∈ K :=
    fun K ↦ ⟨fun h ↦ ⟨h.ne_top, fun _ _ hxy ↦ h.mem_or_mem hxy⟩,
      fun h ↦ ⟨h.1, fun {x y} hxy ↦ h.2 x y hxy⟩⟩
  constructor
  · intro hp
    refine ⟨hp.2.1, (@helper ↥R hR.toCommRing hp.2.1.toIdeal).mpr ⟨fun htop ↦ ?_,
      fun x y hxy ↦ hp.2.2.2 x.2 y.2 hxy⟩⟩
    refine hp.2.2.1 (Set.Subset.antisymm hp.2.1.2.1.2.1 fun x hx ↦ ?_)
    have hxtop : (⟨x, hx⟩ : ↥R) ∈ (⊤ : @Ideal ↥R hR.toCommRing.toSemiring) := trivial
    rwa [← htop] at hxtop
  · rintro ⟨hI, hp⟩
    rw [@helper ↥R hR.toCommRing hI.toIdeal] at hp
    refine ⟨hR, hI, fun heq ↦ hp.1 (@ideal_ext_ring ↥R hR.toCommRing.toRing hI.toIdeal ⊤ fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ heq ▸ x.2⟩), fun x y hx hy hxy ↦ hp.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy⟩

theorem isMaxIdeal_iff_isMaximal (hR : IsCommRing R add mul zero one) :
    IsMaxIdeal R I add mul zero one ↔
      ∃ hI : IsIdeal I R add mul zero one,
        @Ideal.IsMaximal ↥R hR.toCommRing.toSemiring hI.toIdeal := by
  have helper : ∀ {A : Type u} [_root_.CommRing A] (K : Ideal A),
      K.IsMaximal ↔ K ≠ ⊤ ∧ ∀ J : Ideal A, J ≠ ⊤ → K ≤ J → K = J :=
    fun K ↦ ⟨fun h ↦ ⟨h.ne_top, fun _ hJt hKJ ↦ h.eq_of_le hJt hKJ⟩,
      fun ⟨hKt, hmax⟩ ↦ ⟨⟨hKt, fun J hKJ ↦ by_contra fun hJt ↦ hKJ.ne (hmax J hJt hKJ.le)⟩⟩⟩
  constructor
  · intro hm
    refine ⟨hm.2.1, (@helper ↥R hR.toCommRing hm.2.1.toIdeal).mpr ⟨fun htop ↦ ?_,
      fun J hJt hle ↦ ?_⟩⟩
    · refine hm.2.2.1 (Set.Subset.antisymm hm.2.1.2.1.2.1 fun x hx ↦ ?_)
      have hxtop : (⟨x, hx⟩ : ↥R) ∈ (⊤ : @Ideal ↥R hR.toCommRing.toSemiring) := trivial
      rwa [← htop] at hxtop
    · have hJ_ne : Subtype.val '' (J : Set ↥R) ≠ R := fun heq ↦ hJt <|
        @ideal_ext_ring ↥R hR.1.toRing J ⊤ fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
          have hx' : x ∈ Subtype.val '' (J : Set ↥R) := by rw [heq]; exact hx
          obtain ⟨y, hyJ, hyx⟩ := hx'; exact (Subtype.ext hyx.symm : (⟨x, hx⟩ : ↥R) = y) ▸ hyJ⟩
      have heq_set : I = Subtype.val '' (J : Set ↥R) := hm.2.2.2 (isIdeal_coe_image hR J)
        hJ_ne fun x hx ↦ ⟨⟨x, hm.2.1.2.1.2.1 hx⟩, hle hx, rfl⟩
      refine @ideal_ext_ring ↥R hR.1.toRing hm.2.1.toIdeal J fun ⟨x, hx⟩ ↦
        ⟨fun hxI ↦ ?_, fun hxJ ↦ ?_⟩
      · have hx' : x ∈ Subtype.val '' (J : Set ↥R) := by rw [← heq_set]; exact hxI
        obtain ⟨y, hyJ, hyx⟩ := hx'; exact (Subtype.ext hyx.symm : (⟨x, hx⟩ : ↥R) = y) ▸ hyJ
      · exact heq_set ▸ ⟨⟨x, hx⟩, hxJ, rfl⟩
  · rintro ⟨hI, hm⟩
    rw [@helper ↥R hR.toCommRing hI.toIdeal] at hm
    refine ⟨hR, hI, fun heq ↦ hm.1 (@ideal_ext_ring ↥R hR.1.toRing hI.toIdeal ⊤ fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ heq ▸ x.2⟩), fun 𝔞 h𝔞 h𝔞_ne hle ↦ ?_⟩
    have h𝔞_top : h𝔞.toIdeal ≠ (⊤ : @Ideal ↥R hR.toCommRing.toSemiring) := fun htop ↦
      h𝔞_ne (Set.Subset.antisymm h𝔞.2.1.2.1 fun x hx ↦ by
        have hxtop : (⟨x, hx⟩ : ↥R) ∈ (⊤ : @Ideal ↥R hR.toCommRing.toSemiring) := trivial
        rwa [← htop] at hxtop)
    have heq_ideal := hm.2 h𝔞.toIdeal h𝔞_top fun _ hx ↦ hle hx
    ext x
    exact ⟨fun hx ↦ hle hx, fun hx ↦ (heq_ideal ▸ hx : (⟨x, h𝔞.2.1.2.1 hx⟩ : ↥R) ∈ hI.toIdeal)⟩

/-- Every maximal ideal of a carrier-set commutative ring is prime (`article.tex` line 1006). -/
theorem IsMaxIdeal.isPrimeIdeal (h : IsMaxIdeal R I add mul zero one) :
    IsPrimeIdeal R I add mul zero one := by
  have helper : ∀ {A : Type u} [_root_.CommRing A] {K : Ideal A}, K.IsMaximal → K.IsPrime :=
    fun hK ↦ Ideal.IsMaximal.isPrime hK
  obtain ⟨hI, hm⟩ := (isMaxIdeal_iff_isMaximal h.1).mp h
  exact (isPrimeIdeal_iff_isPrime h.1).mpr ⟨hI, @helper ↥R h.1.toCommRing _ hm⟩

end IdealAPI

/-! ### Noncommutative local rings and local homomorphisms -/

/-- Left ideal `I` of a carrier-set ring `(R, add, mul, zero, one)`. -/
def IsLeftIdeal {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsRing R add mul zero one ∧ IsAddSubgroup I R add zero ∧
    ∀ ⦃a b : α⦄, a ∈ R → b ∈ I → mul a b ∈ I

theorem isLeftIdeal_def {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) :
    IsLeftIdeal I R add mul zero one ↔ IsRing R add mul zero one ∧ IsAddSubgroup I R add zero ∧
      ∀ ⦃a b : α⦄, a ∈ R → b ∈ I → mul a b ∈ I := Iff.rfl

/-- Maximal proper left ideal `I` of `(R, add, mul, zero, one)`. -/
def IsMaxLeftIdeal {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsLeftIdeal I R add mul zero one ∧ I ≠ R ∧
    ∀ ⦃J : Set α⦄, IsLeftIdeal J R add mul zero one → J ≠ R → I ⊆ J → I = J

theorem isMaxLeftIdeal_def {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) :
    IsMaxLeftIdeal I R add mul zero one ↔
      IsLeftIdeal I R add mul zero one ∧ I ≠ R ∧
        ∀ ⦃J : Set α⦄, IsLeftIdeal J R add mul zero one → J ≠ R → I ⊆ J → I = J := Iff.rfl

/-- Right ideal `I` of a carrier-set ring `(R, add, mul, zero, one)`. -/
def IsRightIdeal {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsRing R add mul zero one ∧ IsAddSubgroup I R add zero ∧
    ∀ ⦃a b : α⦄, a ∈ R → b ∈ I → mul b a ∈ I

theorem isRightIdeal_def {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) :
    IsRightIdeal I R add mul zero one ↔ IsRing R add mul zero one ∧ IsAddSubgroup I R add zero ∧
      ∀ ⦃a b : α⦄, a ∈ R → b ∈ I → mul b a ∈ I := Iff.rfl

/-- Maximal proper right ideal `I` of `(R, add, mul, zero, one)`. -/
def IsMaxRightIdeal {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsRightIdeal I R add mul zero one ∧ I ≠ R ∧
    ∀ ⦃J : Set α⦄, IsRightIdeal J R add mul zero one → J ≠ R → I ⊆ J → I = J

theorem isMaxRightIdeal_def {α : Type u} (I R : Set α) (add mul : α → α → α) (zero one : α) :
    IsMaxRightIdeal I R add mul zero one ↔
      IsRightIdeal I R add mul zero one ∧ I ≠ R ∧
        ∀ ⦃J : Set α⦄, IsRightIdeal J R add mul zero one → J ≠ R → I ⊆ J → I = J := Iff.rfl

/-- Carrier-set local ring: a ring possessing a unique maximal proper left ideal
(`article.tex` lines 1011–1020). -/
def IsLocalCarrierRing {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) : Prop :=
  IsRing R add mul zero one ∧
    (∀ ⦃I J : Set α⦄, IsMaxLeftIdeal I R add mul zero one →
      IsMaxLeftIdeal J R add mul zero one → I = J) ∧
    ∃ 𝔪 : Set α, IsMaxLeftIdeal 𝔪 R add mul zero one

theorem isLocalCarrierRing_def {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) :
    IsLocalCarrierRing R add mul zero one ↔ IsRing R add mul zero one ∧
      (∀ ⦃I J : Set α⦄, IsMaxLeftIdeal I R add mul zero one →
        IsMaxLeftIdeal J R add mul zero one → I = J) ∧
      ∃ 𝔪 : Set α, IsMaxLeftIdeal 𝔪 R add mul zero one := Iff.rfl

/-- Local homomorphism between carrier-set local rings (`article.tex` lines 1035–1055). -/
def IsLocalCarrierRingHom {α : Type u} {β : Type v} (f : α → β)
    (A : Set α) (addA mulA : α → α → α) (zeroA oneA : α)
    (B : Set β) (addB mulB : β → β → β) (zeroB oneB : β) : Prop :=
  IsLocalCarrierRing A addA mulA zeroA oneA ∧
    IsLocalCarrierRing B addB mulB zeroB oneB ∧
    IsRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB ∧
    ∀ ⦃𝔪A : Set α⦄ ⦃𝔪B : Set β⦄,
      IsMaxLeftIdeal 𝔪A A addA mulA zeroA oneA →
      IsMaxLeftIdeal 𝔪B B addB mulB zeroB oneB →
      {a ∈ A | f a ∈ 𝔪B} = 𝔪A

theorem isLocalCarrierRingHom_def {α : Type u} {β : Type v} (f : α → β)
    (A : Set α) (addA mulA : α → α → α) (zeroA oneA : α)
    (B : Set β) (addB mulB : β → β → β) (zeroB oneB : β) :
    IsLocalCarrierRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB ↔
      IsLocalCarrierRing A addA mulA zeroA oneA ∧
        IsLocalCarrierRing B addB mulB zeroB oneB ∧
        IsRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB ∧
        ∀ ⦃𝔪A : Set α⦄ ⦃𝔪B : Set β⦄,
          IsMaxLeftIdeal 𝔪A A addA mulA zeroA oneA →
          IsMaxLeftIdeal 𝔪B B addB mulB zeroB oneB →
          {a ∈ A | f a ∈ 𝔪B} = 𝔪A := Iff.rfl

section LocalRingAPI

variable {α : Type u} {β : Type v} {γ : Type w}
  {I R : Set α} {add mul : α → α → α} {zero one : α}

/-- Bundled left ideal `Ideal ↥R` induced by `IsLeftIdeal I R add mul zero one`. -/
noncomputable def IsLeftIdeal.toIdeal (hI : IsLeftIdeal I R add mul zero one) :
    @Ideal ↥R hI.1.toRing.toSemiring :=
  have mkIdeal : ∀ {A : Type u} [_root_.Ring A] (S : Set A),
      (0 : A) ∈ S → (∀ {x y : A}, x ∈ S → y ∈ S → x + y ∈ S) →
      (∀ (c : A) {x : A}, x ∈ S → c * x ∈ S) → Ideal A := fun S h0 hadd hsmul ↦
    { carrier := S, zero_mem' := h0, add_mem' := hadd, smul_mem' := fun c _ hx ↦ hsmul c hx }
  @mkIdeal ↥R hI.1.toRing (Subtype.val ⁻¹' I) hI.2.1.2.2.1
    (fun ha hb ↦ hI.2.1.2.2.2.1 ha hb) (fun c _ hx ↦ hI.2.2 c.2 hx)

/-- Carrier-set left ideal `Subtype.val '' J` induced by `J : Ideal ↥R`. -/
theorem isLeftIdeal_coe_image (hR : IsRing R add mul zero one)
    (J : @Ideal ↥R hR.toRing.toSemiring) :
    IsLeftIdeal (Subtype.val '' (J : Set ↥R)) R add mul zero one :=
  ⟨hR, leftIdeal_coe_image_aux hR J⟩

private lemma toIdeal_coe_image {hR : IsRing R add mul zero one}
    (J : @Ideal ↥R hR.toRing.toSemiring) : (isLeftIdeal_coe_image hR J).toIdeal = J :=
  @ideal_ext_ring ↥R hR.toRing _ J fun _ ↦
    ⟨fun ⟨_, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨_, hx, rfl⟩⟩

private lemma isMaximal_of_eq {A : Type u} [_root_.Ring A] {K₁ K₂ : Ideal A}
    (h : K₁ = K₂) (hK : K₂.IsMaximal) : K₁.IsMaximal := h ▸ hK

/-- Equivalence between `IsMaxLeftIdeal I R ...` and `hI.toIdeal.IsMaximal` on `↥R`. -/
theorem isMaxLeftIdeal_iff_isMaximal (hR : IsRing R add mul zero one) :
    IsMaxLeftIdeal I R add mul zero one ↔
      ∃ hI : IsLeftIdeal I R add mul zero one,
        @Ideal.IsMaximal ↥R hR.toRing.toSemiring hI.toIdeal := by
  have helper : ∀ {A : Type u} [_root_.Ring A] (K : Ideal A),
      K.IsMaximal ↔ K ≠ ⊤ ∧ ∀ J : Ideal A, J ≠ ⊤ → K ≤ J → K = J :=
    fun K ↦ ⟨fun h ↦ ⟨h.ne_top, fun _ hJt hKJ ↦ h.eq_of_le hJt hKJ⟩,
      fun ⟨hKt, hmax⟩ ↦ ⟨⟨hKt, fun J hKJ ↦ by_contra fun hJt ↦ hKJ.ne (hmax J hJt hKJ.le)⟩⟩⟩
  constructor
  · rintro ⟨hI, hne, hmax⟩
    refine ⟨hI, (@helper ↥R hR.toRing hI.toIdeal).mpr ⟨fun htop ↦ ?_, fun J hJt hle ↦ ?_⟩⟩
    · refine hne (Set.Subset.antisymm hI.2.1.2.1 fun x hx ↦ ?_)
      have hxtop : (⟨x, hx⟩ : ↥R) ∈ (⊤ : @Ideal ↥R hR.toRing.toSemiring) := trivial
      rwa [← htop] at hxtop
    · have hJ_ne : Subtype.val '' (J : Set ↥R) ≠ R := fun heq ↦ hJt <|
        @ideal_ext_ring ↥R hR.toRing J ⊤ fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
          have hx' : x ∈ Subtype.val '' (J : Set ↥R) := by rw [heq]; exact hx
          obtain ⟨y, hyJ, hyx⟩ := hx'; exact (Subtype.ext hyx.symm : (⟨x, hx⟩ : ↥R) = y) ▸ hyJ⟩
      have heq_set : I = Subtype.val '' (J : Set ↥R) := hmax (isLeftIdeal_coe_image hR J)
        hJ_ne fun x hx ↦ ⟨⟨x, hI.2.1.2.1 hx⟩, hle hx, rfl⟩
      refine @ideal_ext_ring ↥R hR.toRing hI.toIdeal J fun ⟨x, hx⟩ ↦ ⟨fun hxI ↦ ?_, fun hxJ ↦ ?_⟩
      · have hx' : x ∈ Subtype.val '' (J : Set ↥R) := by rw [← heq_set]; exact hxI
        obtain ⟨y, hyJ, hyx⟩ := hx'; exact (Subtype.ext hyx.symm : (⟨x, hx⟩ : ↥R) = y) ▸ hyJ
      · exact heq_set ▸ ⟨⟨x, hx⟩, hxJ, rfl⟩
  · rintro ⟨hI, hm⟩
    rw [@helper ↥R hR.toRing hI.toIdeal] at hm
    refine ⟨hI, fun heq ↦ hm.1 (@ideal_ext_ring ↥R hR.toRing hI.toIdeal ⊤ fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ heq ▸ x.2⟩), fun J hJ hJ_ne hle ↦ ?_⟩
    have hJ_top : hJ.toIdeal ≠ (⊤ : @Ideal ↥R hR.toRing.toSemiring) := fun htop ↦
      hJ_ne (Set.Subset.antisymm hJ.2.1.2.1 fun x hx ↦ by
        have hxtop : (⟨x, hx⟩ : ↥R) ∈ (⊤ : @Ideal ↥R hR.toRing.toSemiring) := trivial
        rwa [← htop] at hxtop)
    have heq_ideal := hm.2 hJ.toIdeal hJ_top fun _ hx ↦ hle hx
    ext x
    exact ⟨fun hx ↦ hle hx, fun hx ↦ (heq_ideal ▸ hx : (⟨x, hJ.2.1.2.1 hx⟩ : ↥R) ∈ hI.toIdeal)⟩

/-- A carrier-set ring `(R, add, mul, zero, one)` is local (`IsLocalCarrierRing`) iff `↥R` is
a Mathlib `IsLocalRing`. -/
theorem isLocalCarrierRing_iff_isLocalRing :
    IsLocalCarrierRing R add mul zero one ↔
      ∃ hR : IsRing R add mul zero one, @_root_.IsLocalRing ↥R hR.toRing.toSemiring := by
  have bridge : ∀ {A : Type u} [_root_.Ring A],
      _root_.IsLocalRing A ↔ ∃! I : Ideal A, I.IsMaximal :=
    fun {_} _ ↦ IsLocalRing.isLocalRing_iff_existsUnique_isMaximal_leftIdeal
  constructor
  · rintro ⟨hR, huniq, 𝔪, h𝔪⟩
    refine ⟨hR, (@bridge ↥R hR.toRing).mpr ?_⟩
    obtain ⟨h𝔪_l, h𝔪_max⟩ := (isMaxLeftIdeal_iff_isMaximal hR).mp h𝔪
    refine ⟨h𝔪_l.toIdeal, h𝔪_max, fun J hJ ↦ ?_⟩
    have hJ_l : IsMaxLeftIdeal (Subtype.val '' (J : Set ↥R)) R add mul zero one :=
      (isMaxLeftIdeal_iff_isMaximal hR).mpr ⟨isLeftIdeal_coe_image hR J,
        @isMaximal_of_eq ↥R hR.toRing _ J (toIdeal_coe_image J) hJ⟩
    have heq_set : Subtype.val '' (J : Set ↥R) = 𝔪 := huniq hJ_l h𝔪
    refine @ideal_ext_ring ↥R hR.toRing J h𝔪_l.toIdeal fun ⟨x, hx⟩ ↦ ⟨fun hxJ ↦ ?_, fun hx𝔪 ↦ ?_⟩
    · exact (heq_set ▸ ⟨⟨x, hx⟩, hxJ, rfl⟩ : x ∈ 𝔪)
    · have hx' : x ∈ Subtype.val '' (J : Set ↥R) := by rw [heq_set]; exact hx𝔪
      obtain ⟨y, hyJ, hyx⟩ := hx'; exact (Subtype.ext hyx.symm : (⟨x, hx⟩ : ↥R) = y) ▸ hyJ
  · rintro ⟨hR, hloc⟩
    obtain ⟨M, hM, hM_uniq⟩ := (@bridge ↥R hR.toRing).mp hloc
    refine ⟨hR, fun I J hI hJ ↦ ?_, Subtype.val '' (M : Set ↥R),
      (isMaxLeftIdeal_iff_isMaximal hR).mpr ⟨isLeftIdeal_coe_image hR M,
        @isMaximal_of_eq ↥R hR.toRing _ M (toIdeal_coe_image M) hM⟩⟩
    obtain ⟨hIl, hIm⟩ := (isMaxLeftIdeal_iff_isMaximal hR).mp hI
    obtain ⟨hJl, hJm⟩ := (isMaxLeftIdeal_iff_isMaximal hR).mp hJ
    have heq_ideal : hIl.toIdeal = hJl.toIdeal := by rw [hM_uniq _ hIm, hM_uniq _ hJm]
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx' : (⟨x, hIl.2.1.2.1 hx⟩ : ↥R) ∈ hIl.toIdeal := hx; rw [heq_ideal] at hx'; exact hx'
    · have hx' : (⟨x, hJl.2.1.2.1 hx⟩ : ↥R) ∈ hJl.toIdeal := hx; rw [← heq_ideal] at hx'; exact hx'

/-- A carrier-set ring `R` is local iff it has a unique maximal proper right ideal
(`article.tex` line 1022). -/
theorem isLocalCarrierRing_iff_unique_maxRightIdeal :
    IsLocalCarrierRing R add mul zero one ↔
      IsRing R add mul zero one ∧
        (∀ ⦃I J : Set α⦄, IsMaxRightIdeal I R add mul zero one →
          IsMaxRightIdeal J R add mul zero one → I = J) ∧
        ∃ 𝔪 : Set α, IsMaxRightIdeal 𝔪 R add mul zero one := by
  have flipRing : ∀ hR : IsRing R add mul zero one,
      IsRing R add (fun a b ↦ mul b a) zero one := fun hR ↦
    ⟨hR.1, ⟨hR.2.1.1, fun _ _ ha hb ↦ hR.2.1.2.1 hb ha,
      fun _ _ _ ha hb hc ↦ (hR.2.1.2.2.1 hc hb ha).symm,
      fun _ ha ↦ hR.2.1.2.2.2.2 ha, fun _ ha ↦ hR.2.1.2.2.2.1 ha⟩,
      fun _ _ _ ha hb hc ↦ hR.2.2.2 hb hc ha, fun _ _ _ ha hb hc ↦ hR.2.2.1 hc ha hb⟩
  have flipRight : ∀ (hR : IsRing R add mul zero one) (K : Set α),
      IsRightIdeal K R add mul zero one ↔ IsLeftIdeal K R add (fun a b ↦ mul b a) zero one :=
    fun hR K ↦ ⟨fun h ↦ ⟨flipRing hR, h.2.1, fun _ _ ha hb ↦ h.2.2 ha hb⟩,
      fun h ↦ ⟨hR, h.2.1, fun _ _ ha hb ↦ h.2.2 ha hb⟩⟩
  have flipMax : ∀ (hR : IsRing R add mul zero one) (K : Set α),
      IsMaxRightIdeal K R add mul zero one ↔
        IsMaxLeftIdeal K R add (fun a b ↦ mul b a) zero one := fun hR K ↦
    ⟨fun ⟨hK, hne, hmax⟩ ↦ ⟨(flipRight hR K).mp hK, hne, fun J hJ hJne hle ↦
        hmax ((flipRight hR J).mpr hJ) hJne hle⟩,
      fun ⟨hK, hne, hmax⟩ ↦ ⟨(flipRight hR K).mpr hK, hne, fun J hJ hJne hle ↦
        hmax ((flipRight hR J).mp hJ) hJne hle⟩⟩
  have equivOp : ∀ hR : IsRing R add mul zero one,
      @RingEquiv (↥R)ᵐᵒᵖ ↥R (@MulOpposite.instRing ↥R hR.toRing).toMul
        (flipRing hR).toRing.toMul (@MulOpposite.instRing ↥R hR.toRing).toAdd
        (flipRing hR).toRing.toAdd := fun hR ↦
    @RingEquiv.mk (↥R)ᵐᵒᵖ ↥R (@MulOpposite.instRing ↥R hR.toRing).toMul
      (flipRing hR).toRing.toMul (@MulOpposite.instRing ↥R hR.toRing).toAdd
      (flipRing hR).toRing.toAdd
      ⟨fun x ↦ @MulOpposite.unop ↥R x, fun x ↦ @MulOpposite.op ↥R x, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  constructor
  · intro hloc
    obtain ⟨hR, hloc'⟩ := isLocalCarrierRing_iff_isLocalRing.mp hloc
    have hlocFlip : @_root_.IsLocalRing ↥R (flipRing hR).toRing.toSemiring := by
      have helper : ∀ {A B : Type u} [_root_.Ring A] [_root_.Ring B] (e : Aᵐᵒᵖ ≃+* B)
          [_root_.IsLocalRing A], _root_.IsLocalRing B := fun e _ ↦ e.isLocalRing
      exact @helper ↥R ↥R hR.toRing (flipRing hR).toRing (equivOp hR) hloc'
    obtain ⟨_, huniq, 𝔪, h𝔪⟩ := isLocalCarrierRing_iff_isLocalRing.mpr ⟨flipRing hR, hlocFlip⟩
    exact ⟨hR, fun I J hI hJ ↦ huniq ((flipMax hR I).mp hI) ((flipMax hR J).mp hJ),
      𝔪, (flipMax hR 𝔪).mpr h𝔪⟩
  · rintro ⟨hR, huniq, 𝔪, h𝔪⟩
    obtain ⟨_, hlocFlip⟩ := isLocalCarrierRing_iff_isLocalRing.mp
      ⟨flipRing hR, fun I J hI hJ ↦ huniq ((flipMax hR I).mpr hI) ((flipMax hR J).mpr hJ),
        𝔪, (flipMax hR 𝔪).mp h𝔪⟩
    have hlocR : @_root_.IsLocalRing ↥R hR.toRing.toSemiring := by
      have helper : ∀ {A B : Type u} [_root_.Ring A] [_root_.Ring B] (e : Aᵐᵒᵖ ≃+* B)
          [_root_.IsLocalRing B], _root_.IsLocalRing A := by
        intro A B _ _ e _; have : _root_.IsLocalRing Aᵐᵒᵖ := e.symm.isLocalRing
        exact (RingEquiv.opOp A).symm.isLocalRing
      exact @helper ↥R ↥R hR.toRing (flipRing hR).toRing (equivOp hR) hlocFlip
    exact isLocalCarrierRing_iff_isLocalRing.mpr ⟨hR, hlocR⟩

/-- Any carrier-set ring isomorphic to a local ring is local (`article.tex` lines 1106–1110). -/
theorem isLocalCarrierRing_of_isRingIso {f : α → β}
    {A : Set α} {addA mulA : α → α → α} {zeroA oneA : α}
    {B : Set β} {addB mulB : β → β → β} {zeroB oneB : β}
    (hB : IsLocalCarrierRing B addB mulB zeroB oneB)
    (hf : IsRingIso f A addA mulA zeroA oneA B addB mulB zeroB oneB) :
    IsLocalCarrierRing A addA mulA zeroA oneA := by
  obtain ⟨_, hlocB⟩ := isLocalCarrierRing_iff_isLocalRing.mp hB
  have hlocA : @_root_.IsLocalRing ↥A hf.1.1.toRing.toSemiring := by
    have helper : ∀ {X : Type u} {Y : Type v} [_root_.Ring X] [_root_.Ring Y] (e : X ≃+* Y)
        [_root_.IsLocalRing Y], _root_.IsLocalRing X := fun e _ ↦ e.symm.isLocalRing
    exact @helper ↥A ↥B hf.1.1.toRing hf.1.2.1.toRing hf.toRingEquiv hlocB
  exact isLocalCarrierRing_iff_isLocalRing.mpr ⟨hf.1.1, hlocA⟩

private lemma maxLeftIdeal_mem_iff_jacobson {A : Set α} {addA mulA : α → α → α} {zeroA oneA : α}
    (hA : IsRing A addA mulA zeroA oneA) (hloc : @_root_.IsLocalRing ↥A hA.toRing.toSemiring)
    {𝔪 : Set α} (h𝔪 : IsMaxLeftIdeal 𝔪 A addA mulA zeroA oneA) {x : α} (hx : x ∈ A) :
    x ∈ 𝔪 ↔ (⟨x, hx⟩ : ↥A) ∈ @Ring.jacobson ↥A hA.toRing := by
  have helper : ∀ {R : Type u} [_root_.Ring R] [_root_.IsLocalRing R] {I : Ideal R},
      I.IsMaximal → I = Ring.jacobson R :=
    fun hI ↦ IsLocalRing.isMaximal_leftIdeal_iff_eq_jacobson.mp hI
  obtain ⟨h𝔪_l, h𝔪_m⟩ := (isMaxLeftIdeal_iff_isMaximal hA).mp h𝔪
  have heq := @helper ↥A hA.toRing hloc h𝔪_l.toIdeal h𝔪_m
  change (⟨x, hx⟩ : ↥A) ∈ h𝔪_l.toIdeal ↔ _; rw [heq]

/-- A carrier-set ring homomorphism `f : A → B` between local rings is a local homomorphism iff
`𝔪A ⊆ {a ∈ A | f a ∈ 𝔪B}` (`article.tex` line 1040). -/
theorem isLocalCarrierRingHom_iff_subset {f : α → β}
    {A : Set α} {addA mulA : α → α → α} {zeroA oneA : α}
    {B : Set β} {addB mulB : β → β → β} {zeroB oneB : β} :
    IsLocalCarrierRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB ↔
      IsLocalCarrierRing A addA mulA zeroA oneA ∧
        IsLocalCarrierRing B addB mulB zeroB oneB ∧
        IsRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB ∧
        ∀ ⦃𝔪A : Set α⦄ ⦃𝔪B : Set β⦄,
          IsMaxLeftIdeal 𝔪A A addA mulA zeroA oneA →
          IsMaxLeftIdeal 𝔪B B addB mulB zeroB oneB →
          𝔪A ⊆ {a ∈ A | f a ∈ 𝔪B} := by
  constructor
  · rintro ⟨hA, hB, hf, heq⟩; refine ⟨hA, hB, hf, fun _ _ h𝔪A h𝔪B ↦ (heq h𝔪A h𝔪B).ge⟩
  · rintro ⟨hA, hB, hf, hsub⟩
    refine ⟨hA, hB, hf, fun 𝔪A 𝔪B h𝔪A h𝔪B ↦ Set.Subset.antisymm ?_ (hsub h𝔪A h𝔪B)⟩
    obtain ⟨_, hlocA⟩ := isLocalCarrierRing_iff_isLocalRing.mp hA
    obtain ⟨_, hlocB⟩ := isLocalCarrierRing_iff_isLocalRing.mp hB
    have helper : ∀ {X : Type u} {Y : Type v} [_root_.Ring X] [_root_.IsLocalRing X]
        [_root_.Ring Y] [_root_.IsLocalRing Y] (g : X →+* Y),
        (∀ x : X, x ∈ Ring.jacobson X → g x ∈ Ring.jacobson Y) →
        ∀ x : X, g x ∈ Ring.jacobson Y → x ∈ Ring.jacobson X := by
      intro X Y _ _ _ _ g hle x hx
      have heq : (Ring.jacobson Y).comap g = Ring.jacobson X :=
        IsLocalRing.isLocalHom_iff_comap_jacobson_eq g |>.mp
          ((IsLocalRing.isLocalHom_iff_jacobson_le_comap g).mpr fun z hz ↦ hle z hz)
      exact heq ▸ hx
    have hstep := @helper ↥A ↥B hf.1.toRing (by convert hlocA) hf.2.1.toRing (by convert hlocB)
      hf.toRingHom (fun x hx ↦
        (maxLeftIdeal_mem_iff_jacobson hf.2.1 hlocB h𝔪B (hf.2.2.1 x.2)).mp
          (hsub h𝔪A h𝔪B ((maxLeftIdeal_mem_iff_jacobson hf.1 hlocA h𝔪A x.2).mpr hx)).2)
    rintro a ⟨haA, hfa⟩
    exact (maxLeftIdeal_mem_iff_jacobson hf.1 hlocA h𝔪A haA).mpr
      (hstep ⟨a, haA⟩ ((maxLeftIdeal_mem_iff_jacobson hf.2.1 hlocB h𝔪B (hf.2.2.1 haA)).mp hfa))

/-- Equivalence between `IsLocalCarrierRingHom` and Mathlib's `IsLocalHom` on `hf.toRingHom`. -/
theorem isLocalCarrierRingHom_iff_isLocalHom {f : α → β}
    {A : Set α} {addA mulA : α → α → α} {zeroA oneA : α}
    {B : Set β} {addB mulB : β → β → β} {zeroB oneB : β} :
    IsLocalCarrierRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB ↔
      ∃ hA : IsRing A addA mulA zeroA oneA, ∃ hB : IsRing B addB mulB zeroB oneB,
        @_root_.IsLocalRing ↥A hA.toRing.toSemiring ∧
        @_root_.IsLocalRing ↥B hB.toRing.toSemiring ∧
        ∃ hf : IsRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB,
          @_root_.IsLocalHom ↥A ↥B (@RingHom ↥A ↥B hf.1.toRing.toNonAssocSemiring
            hf.2.1.toRing.toNonAssocSemiring) hf.1.toRing.toMonoid hf.2.1.toRing.toMonoid
            (@RingHom.instFunLike ↥A ↥B hf.1.toRing.toNonAssocSemiring
              hf.2.1.toRing.toNonAssocSemiring) hf.toRingHom := by
  have helper : ∀ {X : Type u} {Y : Type v} [_root_.Ring X] [_root_.IsLocalRing X]
      [_root_.Ring Y] [_root_.IsLocalRing Y] (g : X →+* Y),
      _root_.IsLocalHom g ↔ ∀ x : X, g x ∈ Ring.jacobson Y ↔ x ∈ Ring.jacobson X := by
    intro X Y _ _ _ _ g
    rw [IsLocalRing.isLocalHom_iff_comap_jacobson_eq g]
    exact ⟨fun heq x ↦ by rw [← heq]; rfl, fun hiff ↦ SetLike.ext hiff⟩
  constructor
  · rintro ⟨hA, hB, hf, heq⟩
    obtain ⟨hAr, hlocA⟩ := isLocalCarrierRing_iff_isLocalRing.mp hA
    obtain ⟨hBr, hlocB⟩ := isLocalCarrierRing_iff_isLocalRing.mp hB
    refine ⟨hAr, hBr, hlocA, hlocB, hf, (@helper ↥A ↥B hf.1.toRing (by convert hlocA)
      hf.2.1.toRing (by convert hlocB) hf.toRingHom).mpr fun ⟨a, haA⟩ ↦ ?_⟩
    obtain ⟨_, _, 𝔪A, h𝔪A⟩ := hA; obtain ⟨_, _, 𝔪B, h𝔪B⟩ := hB
    have hpre := heq h𝔪A h𝔪B
    calc (@DFunLike.coe _ ↥A (fun _ ↦ ↥B) (@RingHom.instFunLike ↥A ↥B
          hf.1.toRing.toNonAssocSemiring hf.2.1.toRing.toNonAssocSemiring) hf.toRingHom ⟨a, haA⟩)
          ∈ @Ring.jacobson ↥B hf.2.1.toRing
        ↔ f a ∈ 𝔪B := (maxLeftIdeal_mem_iff_jacobson hf.2.1 hlocB h𝔪B (hf.2.2.1 haA)).symm
      _ ↔ a ∈ {x ∈ A | f x ∈ 𝔪B} := ⟨fun h ↦ ⟨haA, h⟩, fun h ↦ h.2⟩
      _ ↔ a ∈ 𝔪A := by rw [hpre]
      _ ↔ (⟨a, haA⟩ : ↥A) ∈ @Ring.jacobson ↥A hf.1.toRing :=
          maxLeftIdeal_mem_iff_jacobson hf.1 hlocA h𝔪A haA
  · rintro ⟨hAr, hBr, hlocA, hlocB, hf, hlocHom⟩
    refine ⟨isLocalCarrierRing_iff_isLocalRing.mpr ⟨hAr, hlocA⟩,
      isLocalCarrierRing_iff_isLocalRing.mpr ⟨hBr, hlocB⟩, hf, fun 𝔪A 𝔪B h𝔪A h𝔪B ↦ ?_⟩
    have hiff := (@helper ↥A ↥B hf.1.toRing (by convert hlocA) hf.2.1.toRing (by convert hlocB)
      hf.toRingHom).mp hlocHom
    ext a
    constructor
    · rintro ⟨haA, hfa⟩
      exact (maxLeftIdeal_mem_iff_jacobson hf.1 hlocA h𝔪A haA).mpr ((hiff ⟨a, haA⟩).mp
        ((maxLeftIdeal_mem_iff_jacobson hf.2.1 hlocB h𝔪B (hf.2.2.1 haA)).mp hfa))
    · intro ha𝔪; have haA := h𝔪A.1.2.1.2.1 ha𝔪
      exact ⟨haA, (maxLeftIdeal_mem_iff_jacobson hf.2.1 hlocB h𝔪B (hf.2.2.1 haA)).mpr
        ((hiff ⟨a, haA⟩).mpr ((maxLeftIdeal_mem_iff_jacobson hf.1 hlocA h𝔪A haA).mp ha𝔪))⟩

theorem IsLocalCarrierRingHom.id (hA : IsLocalCarrierRing R add mul zero one) :
    IsLocalCarrierRingHom _root_.id R add mul zero one R add mul zero one :=
  ⟨hA, hA, IsRingHom.id hA.1, fun 𝔪₁ 𝔪₂ h₁ h₂ ↦ by
    rw [hA.2.1 h₁ h₂]; ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h₂.1.2.1.2.1 h, h⟩⟩⟩

theorem IsLocalCarrierRingHom.comp {f : α → β} {g : β → γ}
    {A : Set α} {addA mulA : α → α → α} {zeroA oneA : α}
    {B : Set β} {addB mulB : β → β → β} {zeroB oneB : β}
    {C : Set γ} {addC mulC : γ → γ → γ} {zeroC oneC : γ}
    (hg : IsLocalCarrierRingHom g B addB mulB zeroB oneB C addC mulC zeroC oneC)
    (hf : IsLocalCarrierRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB) :
    IsLocalCarrierRingHom (g ∘ f) A addA mulA zeroA oneA C addC mulC zeroC oneC := by
  refine ⟨hf.1, hg.2.1, hg.2.2.1.comp hf.2.2.1, fun 𝔪A 𝔪C h𝔪A h𝔪C ↦ ?_⟩
  obtain ⟨_, _, 𝔪B, h𝔪B⟩ := hf.2.1; have hB_pre := hg.2.2.2 h𝔪B h𝔪C
  rw [← hf.2.2.2 h𝔪A h𝔪B]; ext a
  refine ⟨fun ⟨haA, hga⟩ ↦ ⟨haA, ?_⟩, fun ⟨haA, hfa⟩ ↦ ⟨haA, ?_⟩⟩
  · have hmem : f a ∈ {b ∈ B | g b ∈ 𝔪C} := ⟨hf.2.2.1.2.2.1 haA, hga⟩; rwa [hB_pre] at hmem
  · have hmem : f a ∈ 𝔪B := hfa; rw [← hB_pre] at hmem; exact hmem.2

theorem IsRingIso.isLocalCarrierRingHom {f : α → β}
    {A : Set α} {addA mulA : α → α → α} {zeroA oneA : α}
    {B : Set β} {addB mulB : β → β → β} {zeroB oneB : β}
    (hB : IsLocalCarrierRing B addB mulB zeroB oneB)
    (hf : IsRingIso f A addA mulA zeroA oneA B addB mulB zeroB oneB) :
    IsLocalCarrierRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB := by
  have hA := isLocalCarrierRing_of_isRingIso hB hf
  obtain ⟨hAr, hlocA⟩ := isLocalCarrierRing_iff_isLocalRing.mp hA
  obtain ⟨hBr, hlocB⟩ := isLocalCarrierRing_iff_isLocalRing.mp hB
  refine isLocalCarrierRingHom_iff_isLocalHom.mpr ⟨hAr, hBr, hlocA, hlocB, hf.1, ?_⟩
  have helper : ∀ {X : Type u} {Y : Type v} [_root_.Ring X] [_root_.Ring Y] (e : X ≃+* Y),
      _root_.IsLocalHom (e : X →+* Y) := fun _ ↦ inferInstance
  have heq : hf.1.toRingHom = @RingEquiv.toRingHom ↥A ↥B hf.1.1.toRing.toNonAssocSemiring
      hf.1.2.1.toRing.toNonAssocSemiring hf.toRingEquiv := by
    apply (@RingHom.ext ↥A ↥B hf.1.1.toRing.toNonAssocSemiring hf.1.2.1.toRing.toNonAssocSemiring)
    intro x; rfl
  rw [heq]; exact @helper ↥A ↥B hf.1.1.toRing hf.1.2.1.toRing hf.toRingEquiv

/-- Concrete non-commutative local ring witness: `Quaternion ℝ` is a carrier-set local ring with
non-commuting elements. -/
theorem isLocalCarrierRing_quaternion_real :
    IsLocalCarrierRing (Set.univ : Set (Quaternion ℝ)) (· + ·) (· * ·) 0 1 ∧
      ∃ x y : Quaternion ℝ, x * y ≠ y * x := by
  refine ⟨isLocalCarrierRing_iff_isLocalRing.mpr ⟨isRing_univ (Quaternion ℝ), ?_⟩,
    Quaternion.exists_mul_ne_mul_real⟩
  have e : @RingEquiv ↥(Set.univ : Set (Quaternion ℝ)) (Quaternion ℝ)
      (isRing_univ (Quaternion ℝ)).toRing.toMul _ (isRing_univ (Quaternion ℝ)).toRing.toAdd _ :=
    @RingEquiv.mk ↥(Set.univ : Set (Quaternion ℝ)) (Quaternion ℝ)
      (isRing_univ (Quaternion ℝ)).toRing.toMul _ (isRing_univ (Quaternion ℝ)).toRing.toAdd _
      (Equiv.Set.univ (Quaternion ℝ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have helper : ∀ {X Y : Type} [_root_.Ring X] [_root_.Ring Y] (φ : X ≃+* Y)
      [_root_.IsLocalRing Y], _root_.IsLocalRing X := fun φ _ ↦ φ.symm.isLocalRing
  exact @helper ↥(Set.univ : Set (Quaternion ℝ)) (Quaternion ℝ)
    (isRing_univ (Quaternion ℝ)).toRing _ e Quaternion.isLocalRing_real

end LocalRingAPI

end Papers.arxiv_2104_09366
