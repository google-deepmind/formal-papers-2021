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
public import PaperLib.Algebra.NonAssociative.Division

/-!
# One-Dimensional and Quotient Jordan Algebras

Auxiliary commutative Jordan algebra constructions used across the applications in
`arXiv:2107.04970v4`, reusing canonical `CommJordan.Abelian` and
`CommJordan.Abelian.toLinearEquiv` from `PaperLib.Algebra.Jordan.Bimodule`:

1. **One-dimensional Jordan algebras**: `OneDimJordan k ε` with `(x * y).val = ε * x.val * y.val`,
   separation between `OneDimJordan k 0` and `OneDimJordan k 1`, and the dichotomy classifying
   every `1`-dimensional commutative Jordan algebra over a field `k`.
2. **Quotient Jordan algebras**: `JordanQuotient I` by a `CommJordan.JordanIdeal k A`, with
   universal property (`mkQ`, `liftQ`, `liftQ_unique`) and ideal-simplicity for maximal proper
   Jordan ideals (`no_proper_nonzero_ideal_of_isCoatom`), together with the `1`-dimensional
   classification of ideal-simple abelian Jordan algebras.

## Main declarations

- `OneDimJordan`, `toOneDimJordan`, `isEmpty_oneDimJordan_zero_equiv_one`,
  `oneDim_jordan_dichotomy`, `ideal_simple_abelian_equiv_oneDimJordan_zero`
- `JordanQuotient`, `JordanQuotient.mkQ`, `JordanQuotient.liftQ`,
  `JordanQuotient.liftQ_unique`, `JordanQuotient.comapIdeal`,
  `JordanQuotient.no_proper_nonzero_ideal_of_isCoatom`

## Source correspondence

- `main.tex`:
  - Abelian Jordan algebra `k^n_0` and trivial extensions (``,
    ``) — canonical `CommJordan.Abelian`, `CommJordan.Abelian.toLinearEquiv`
  - Classification of `1`-dimensional Jordan algebras (``,
    ``) — `OneDimJordan`, `isEmpty_oneDimJordan_zero_equiv_one`,
    `oneDim_jordan_dichotomy`, `ideal_simple_abelian_equiv_oneDimJordan_zero`
  - Quotients by Jordan ideals (``) — `JordanQuotient`, `JordanQuotient.mkQ`,
    `JordanQuotient.liftQ`, `JordanQuotient.no_proper_nonzero_ideal_of_isCoatom`

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan

/-! ### 2. One-dimensional Jordan algebras -/

section OneDimJordanAlgebra

/-- The `1`-dimensional Jordan algebra `k_ε` over a commutative ring `k` with multiplication
`x * y = ε * x * y`. -/
@[ext]
structure OneDimJordan (k : Type*) (ε : k) where
  /-- Underlying scalar coordinate in `k`. -/
  val : k

namespace OneDimJordan

variable {k : Type*} {ε : k}

/-- Zero element of `OneDimJordan k ε`. -/
instance instZero [Zero k] : Zero (OneDimJordan k ε) := ⟨⟨0⟩⟩
/-- Addition on `OneDimJordan k ε`. -/
instance instAdd [Add k] : Add (OneDimJordan k ε) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `OneDimJordan k ε`. -/
instance instNeg [Neg k] : Neg (OneDimJordan k ε) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `OneDimJordan k ε`. -/
instance instSub [Sub k] : Sub (OneDimJordan k ε) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar multiplication on `OneDimJordan k ε`. -/
instance instSMul [Mul k] : SMul k (OneDimJordan k ε) := ⟨fun r x ↦ ⟨r * x.val⟩⟩
/-- Jordan multiplication `(x * y).val = ε * x.val * y.val` on `OneDimJordan k ε`. -/
instance instMul [Mul k] : Mul (OneDimJordan k ε) := ⟨fun x y ↦ ⟨ε * x.val * y.val⟩⟩
/-- Default inhabited witness on `OneDimJordan k ε`. -/
instance instInhabited [Inhabited k] : Inhabited (OneDimJordan k ε) := ⟨⟨default⟩⟩
/-- `Nontrivial` transfers to `OneDimJordan k ε`. -/
instance instNontrivial [Nontrivial k] : Nontrivial (OneDimJordan k ε) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne k
  exact ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg OneDimJordan.val h)⟩⟩

@[simp, grind =] theorem val_zero [Zero k] : (0 : OneDimJordan k ε).val = 0 := rfl
@[simp, grind =] theorem val_add [Add k] (x y : OneDimJordan k ε) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg [Neg k] (x : OneDimJordan k ε) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub [Sub k] (x y : OneDimJordan k ε) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_smul [Mul k] (r : k) (x : OneDimJordan k ε) :
    (r • x).val = r * x.val := rfl
@[simp, grind =] theorem val_mul [Mul k] (x y : OneDimJordan k ε) :
    (x * y).val = ε * x.val * y.val := rfl

/-- Additive commutative group structure on `OneDimJordan k ε`. -/
instance instAddCommGroup [AddCommGroup k] : AddCommGroup (OneDimJordan k ε) where
  add_assoc a b c := OneDimJordan.ext (add_assoc a.val b.val c.val)
  zero_add a := OneDimJordan.ext (zero_add a.val)
  add_zero a := OneDimJordan.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := OneDimJordan.ext (zero_nsmul a.val)
  nsmul_succ n a := OneDimJordan.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := OneDimJordan.ext (zero_zsmul a.val)
  zsmul_succ' n a := OneDimJordan.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := OneDimJordan.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := OneDimJordan.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := OneDimJordan.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := OneDimJordan.ext (add_comm a.val b.val)

/-- Commutative nonassociative ring structure on `OneDimJordan k ε`. -/
instance instNonUnitalNonAssocCommRing [CommRing k] :
    NonUnitalNonAssocCommRing (OneDimJordan k ε) where
  __ := (inferInstance : AddCommGroup (OneDimJordan k ε))
  left_distrib a b c := OneDimJordan.ext <| by simp only [val_mul, val_add]; ring
  right_distrib a b c := OneDimJordan.ext <| by simp only [val_mul, val_add]; ring
  zero_mul a := OneDimJordan.ext <| by simp
  mul_zero a := OneDimJordan.ext <| by simp
  mul_comm a b := OneDimJordan.ext <| by simp only [val_mul]; ring

/-- `Module k` structure on `OneDimJordan k ε`. -/
instance instModule [CommRing k] : Module k (OneDimJordan k ε) where
  one_smul a := OneDimJordan.ext (one_mul a.val)
  mul_smul r s a := OneDimJordan.ext (mul_assoc r s a.val)
  smul_zero r := OneDimJordan.ext (mul_zero r)
  smul_add r a b := OneDimJordan.ext (mul_add r a.val b.val)
  add_smul r s a := OneDimJordan.ext (add_mul r s a.val)
  zero_smul a := OneDimJordan.ext (zero_mul a.val)

/-- Right scalar commutativity on `OneDimJordan k ε`. -/
instance instSMulCommClass [CommRing k] :
    SMulCommClass k (OneDimJordan k ε) (OneDimJordan k ε) where
  smul_comm r x y := OneDimJordan.ext <| by
    change (r • (x * y)).val = (x * (r • y)).val
    simp only [val_smul, val_mul]
    ring

/-- Left scalar tower compatibility on `OneDimJordan k ε`. -/
instance instIsScalarTower [CommRing k] :
    IsScalarTower k (OneDimJordan k ε) (OneDimJordan k ε) where
  smul_assoc r x y := OneDimJordan.ext <| by
    change ((r • x) * y).val = (r • (x * y)).val
    simp only [val_smul, val_mul]
    ring

/-- `OneDimJordan k ε` satisfies the commutative Jordan identity (in fact, it is associative). -/
instance instIsCommJordan [CommRing k] : IsCommJordan (OneDimJordan k ε) where
  lmul_comm_rmul_rmul a b := OneDimJordan.ext <| by simp only [val_mul]; ring

end OneDimJordan

/-- Canonical `k`-linear equivalence `k ≃ₗ[k] OneDimJordan k ε`. -/
def toOneDimJordan (k : Type*) [CommRing k] (ε : k) : k ≃ₗ[k] OneDimJordan k ε where
  toFun r := ⟨r⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toOneDimJordan_apply {k : Type*} [CommRing k] (ε r : k) :
    (toOneDimJordan k ε r).val = r := rfl

@[simp, grind =]
theorem toOneDimJordan_symm_apply {k : Type*} [CommRing k] {ε : k} (x : OneDimJordan k ε) :
    (toOneDimJordan k ε).symm x = x.val := rfl

/-- Over any nontrivial commutative ring `k`, the abelian `1`-dimensional Jordan algebra
`OneDimJordan k 0` and the unital `1`-dimensional Jordan algebra `OneDimJordan k 1` are not
isomorphic. -/
theorem isEmpty_oneDimJordan_zero_equiv_one (k : Type*) [CommRing k] [Nontrivial k] :
    IsEmpty (OneDimJordan k 0 ≃ₙₐ[k] OneDimJordan k 1) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : (⟨1⟩ : OneDimJordan k 1) * ⟨1⟩ = ⟨1⟩ := OneDimJordan.ext (by simp)
  have h0 : (e.symm ⟨1⟩) * (e.symm ⟨1⟩) = 0 := OneDimJordan.ext (by simp)
  have hmul := map_mul e (e.symm ⟨1⟩) (e.symm ⟨1⟩)
  rw [e.apply_symm_apply, h1, h0, map_zero] at hmul
  exact zero_ne_one (congrArg OneDimJordan.val hmul)

/-- Up to non-unital `k`-algebra isomorphism, every `1`-dimensional commutative Jordan algebra over
a field `k` is isomorphic to either `OneDimJordan k 0` or `OneDimJordan k 1`. -/
theorem oneDim_jordan_dichotomy {k J : Type*} [Field k]
    [NonUnitalNonAssocCommRing J] [Module k J] [SMulCommClass k J J] [IsScalarTower k J J]
    (hdim : Module.finrank k J = 1) :
    Nonempty (J ≃ₙₐ[k] OneDimJordan k 0) ∨ Nonempty (J ≃ₙₐ[k] OneDimJordan k 1) := by
  have hnt : Nontrivial J := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank k J = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨x, hx⟩ := exists_ne (0 : J)
  have hspan : Submodule.span k ({x} : Set J) = ⊤ := by
    have hfin : Module.Finite k J := Module.finite_of_finrank_pos (by omega)
    have hsp : Module.finrank k (Submodule.span k ({x} : Set J)) = 1 :=
      finrank_span_singleton hx
    exact Submodule.eq_top_of_finrank_eq (hsp.trans hdim.symm)
  have hcoord : ∀ y : J, ∃! c : k, c • x = y := by
    intro y
    have hy : y ∈ Submodule.span k ({x} : Set J) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c, hc, fun c' hc' ↦ ?_⟩
    have hsub : (c' - c) • x = 0 := by rw [sub_smul, hc', hc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx)
  obtain ⟨ε, hε, -⟩ := hcoord (x * x)
  by_cases hε0 : ε = 0
  · left
    let φ : OneDimJordan k 0 ≃ₗ[k] J :=
      { toFun := fun r ↦ r.val • x
        invFun := fun y ↦ ⟨(hcoord y).choose⟩
        left_inv := fun r ↦ OneDimJordan.ext <|
          ((hcoord (r.val • x)).choose_spec.2 r.val rfl).symm
        right_inv := fun y ↦ (hcoord y).choose_spec.1
        map_add' := fun a b ↦ add_smul a.val b.val x
        map_smul' := fun r a ↦ mul_smul r a.val x }
    refine ⟨(NonUnitalAlgEquiv.symm
      { φ.toAddEquiv with
        map_mul' := fun a b ↦ by
          change ((0 : k) * a.val * b.val) • x = (a.val • x) * (b.val • x)
          rw [zero_mul, zero_mul, zero_smul, smul_mul_assoc, mul_smul_comm, ← hε, hε0,
            zero_smul, smul_zero, smul_zero]
        map_smul' := fun r a ↦ mul_smul r a.val x })⟩
  · right
    let e : J := ε⁻¹ • x
    have he_mul : e * e = e := by
      change (ε⁻¹ • x) * (ε⁻¹ • x) = ε⁻¹ • x
      rw [smul_mul_assoc, mul_smul_comm, ← hε, smul_smul, smul_smul, mul_assoc,
        inv_mul_cancel₀ hε0, mul_one]
    have he_ne : e ≠ 0 := by
      intro h0
      have h := smul_eq_zero.mp h0
      exact h.elim (inv_ne_zero hε0) hx
    have hspan_e : Submodule.span k ({e} : Set J) = ⊤ := by
      have hfin : Module.Finite k J := Module.finite_of_finrank_pos (by omega)
      have hsp : Module.finrank k (Submodule.span k ({e} : Set J)) = 1 :=
        finrank_span_singleton he_ne
      exact Submodule.eq_top_of_finrank_eq (hsp.trans hdim.symm)
    have hcoord_e : ∀ y : J, ∃! c : k, c • e = y := by
      intro y
      have hy : y ∈ Submodule.span k ({e} : Set J) := hspan_e ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
      refine ⟨c, hc, fun c' hc' ↦ ?_⟩
      have hsub : (c' - c) • e = 0 := by rw [sub_smul, hc', hc, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he_ne)
    let ψ : OneDimJordan k 1 ≃ₗ[k] J :=
      { toFun := fun r ↦ r.val • e
        invFun := fun y ↦ ⟨(hcoord_e y).choose⟩
        left_inv := fun r ↦ OneDimJordan.ext <|
          ((hcoord_e (r.val • e)).choose_spec.2 r.val rfl).symm
        right_inv := fun y ↦ (hcoord_e y).choose_spec.1
        map_add' := fun a b ↦ add_smul a.val b.val e
        map_smul' := fun r a ↦ mul_smul r a.val e }
    refine ⟨(NonUnitalAlgEquiv.symm
      { ψ.toAddEquiv with
        map_mul' := fun a b ↦ by
          change ((1 : k) * a.val * b.val) • e = (a.val • e) * (b.val • e)
          rw [one_mul, smul_mul_assoc, mul_smul_comm, he_mul, mul_smul]
        map_smul' := fun r a ↦ mul_smul r a.val e })⟩

/-- Every nontrivial abelian commutative algebra over a field `k` with no proper nonzero Jordan
ideals has `Module.finrank k S = 1` and is isomorphic to `OneDimJordan k 0`. -/
theorem ideal_simple_abelian_equiv_oneDimJordan_zero {k S : Type*} [Field k]
    [NonUnitalNonAssocCommRing S] [Module k S] [SMulCommClass k S S] [IsScalarTower k S S]
    [Nontrivial S] (hsimp : ∀ I : JordanIdeal k S, I = ⊥ ∨ I = ⊤)
    (habel : ∀ x y : S, x * y = 0) :
    Nonempty (S ≃ₙₐ[k] OneDimJordan k 0) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  let I : JordanIdeal k S :=
    ⟨Submodule.span k {x}, isJordanIdeal_iff.mpr fun y z _ ↦ by
      rw [habel y z]
      exact Submodule.zero_mem _⟩
  have hxI : x ∈ I := Submodule.mem_span_singleton_self x
  have hIne : I ≠ ⊥ := fun h ↦ hx (JordanIdeal.mem_bot.mp (h ▸ hxI))
  have hItop : I = ⊤ := (hsimp I).resolve_left hIne
  have hspan : Submodule.span k ({x} : Set S) = ⊤ := congrArg Subtype.val hItop
  have hdim : Module.finrank k S = 1 := by
    have hsp : Module.finrank k (Submodule.span k ({x} : Set S)) = 1 :=
      finrank_span_singleton hx
    rw [hspan, finrank_top] at hsp
    exact hsp
  rcases oneDim_jordan_dichotomy (k := k) hdim with h0 | hne
  · exact h0
  · exfalso
    obtain ⟨e⟩ := hne
    have h1 : (⟨1⟩ : OneDimJordan k 1) * ⟨1⟩ = ⟨1⟩ := OneDimJordan.ext (by simp)
    have h0 := map_mul e (e.symm ⟨1⟩) (e.symm ⟨1⟩)
    rw [habel, map_zero, e.apply_symm_apply, h1] at h0
    exact zero_ne_one (congrArg OneDimJordan.val h0)

end OneDimJordanAlgebra

/-! ### 3. Quotients by Jordan ideals -/

section JordanQuotientAlgebra

/-- The quotient `A / I` of a commutative nonassociative `k`-algebra `A` by a bundled Jordan
ideal `I : CommJordan.JordanIdeal k A`. -/
@[ext]
structure JordanQuotient {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] (I : JordanIdeal k A) where
  /-- Underlying coset in the module quotient `A ⧸ I.1`. -/
  val : A ⧸ I.1

namespace JordanQuotient

variable {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] {I : JordanIdeal k A}

/-- Zero coset in `JordanQuotient I`. -/
instance instZero : Zero (JordanQuotient I) := ⟨⟨0⟩⟩
/-- Coset addition in `JordanQuotient I`. -/
instance instAdd : Add (JordanQuotient I) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Coset negation in `JordanQuotient I`. -/
instance instNeg : Neg (JordanQuotient I) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Coset subtraction in `JordanQuotient I`. -/
instance instSub : Sub (JordanQuotient I) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar multiplication on `JordanQuotient I`. -/
instance instSMul : SMul k (JordanQuotient I) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
/-- Default inhabited witness on `JordanQuotient I`. -/
instance instInhabited : Inhabited (JordanQuotient I) := ⟨0⟩

@[simp, grind =] theorem val_zero : (0 : JordanQuotient I).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : JordanQuotient I) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : JordanQuotient I) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : JordanQuotient I) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_smul (r : k) (x : JordanQuotient I) : (r • x).val = r • x.val := rfl

/-- Additive commutative group structure on `JordanQuotient I`. -/
instance instAddCommGroup : AddCommGroup (JordanQuotient I) where
  add_assoc a b c := JordanQuotient.ext (add_assoc a.val b.val c.val)
  zero_add a := JordanQuotient.ext (zero_add a.val)
  add_zero a := JordanQuotient.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := JordanQuotient.ext (zero_nsmul a.val)
  nsmul_succ n a := JordanQuotient.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := JordanQuotient.ext (zero_zsmul a.val)
  zsmul_succ' n a := JordanQuotient.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := JordanQuotient.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := JordanQuotient.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := JordanQuotient.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := JordanQuotient.ext (add_comm a.val b.val)

/-- `Module k` structure on `JordanQuotient I`. -/
instance instModule : Module k (JordanQuotient I) where
  one_smul a := JordanQuotient.ext (one_smul k a.val)
  mul_smul r s a := JordanQuotient.ext (mul_smul r s a.val)
  smul_zero r := JordanQuotient.ext (smul_zero r)
  smul_add r a b := JordanQuotient.ext (smul_add r a.val b.val)
  add_smul r s a := JordanQuotient.ext (add_smul r s a.val)
  zero_smul a := JordanQuotient.ext (zero_smul k a.val)

/-- Well-defined multiplication on `JordanQuotient I` induced by multiplication on `A`. -/
instance instMul : Mul (JordanQuotient I) where
  mul x y :=
    ⟨Quotient.liftOn₂' x.val y.val (fun a b ↦ Submodule.Quotient.mk (a * b))
      fun a₁ b₁ a₂ b₂ ha hb ↦ by
      rw [Submodule.quotientRel_def] at ha hb
      apply Quotient.sound'
      rw [Submodule.quotientRel_def]
      have h : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
        simp only [sub_mul, mul_sub]
        abel
      rw [h]
      exact I.1.add_mem (I.mul_mem_right ha b₁) (I.mul_mem_left a₂ hb)⟩

/-- Canonical quotient map `A → JordanQuotient I` sending `a` to its coset
`⟨Submodule.Quotient.mk a⟩`. -/
def of (a : A) : JordanQuotient I := ⟨Submodule.Quotient.mk a⟩

@[simp, grind =] theorem val_of (a : A) : (of (I := I) a).val = Submodule.Quotient.mk a := rfl
@[simp, grind =] theorem of_zero : of (I := I) (0 : A) = 0 := rfl
@[simp, grind =] theorem of_add (a b : A) : of (I := I) (a + b) = of a + of b := rfl
@[simp, grind =] theorem of_neg (a : A) : of (I := I) (-a) = -of a := rfl
@[simp, grind =] theorem of_sub (a b : A) : of (I := I) (a - b) = of a - of b := rfl
@[simp, grind =] theorem of_smul (r : k) (a : A) : of (I := I) (r • a) = r • of a := rfl
@[simp, grind =] theorem of_mul (a b : A) : of (I := I) (a * b) = of a * of b := rfl

/-- Induction principle on `JordanQuotient I` reducing to coset representatives. -/
@[elab_as_elim]
private theorem induction_on {P : JordanQuotient I → Prop} (x : JordanQuotient I)
    (h : ∀ a : A, P (of a)) : P x := by
  rcases x with ⟨q⟩
  exact Quotient.inductionOn' q h

/-- Commutative nonassociative ring structure on `JordanQuotient I`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (JordanQuotient I) where
  __ := (inferInstance : AddCommGroup (JordanQuotient I))
  left_distrib x y z := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    induction z using induction_on with | h c =>
    simp only [← of_add, ← of_mul, mul_add]
  right_distrib x y z := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    induction z using induction_on with | h c =>
    simp only [← of_add, ← of_mul, add_mul]
  zero_mul x := by
    induction x using induction_on with | h a =>
    simp only [← of_zero, ← of_mul, zero_mul]
  mul_zero x := by
    induction x using induction_on with | h a =>
    simp only [← of_zero, ← of_mul, mul_zero]
  mul_comm x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    simp only [← of_mul, mul_comm]

/-- Right scalar commutativity on `JordanQuotient I`. -/
instance instSMulCommClass : SMulCommClass k (JordanQuotient I) (JordanQuotient I) where
  smul_comm r x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    change r • (of a * of b) = of a * (r • of b)
    simp only [← of_mul, ← of_smul, mul_smul_comm]

/-- Left scalar tower compatibility on `JordanQuotient I`. -/
instance instIsScalarTower : IsScalarTower k (JordanQuotient I) (JordanQuotient I) where
  smul_assoc r x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    change (r • of a) * of b = r • (of a * of b)
    simp only [← of_mul, ← of_smul, smul_mul_assoc]

/-- The quotient of a commutative Jordan algebra by a Jordan ideal is a commutative Jordan
algebra. -/
instance instIsCommJordan [IsCommJordan A] : IsCommJordan (JordanQuotient I) where
  lmul_comm_rmul_rmul x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    simp only [← of_mul, IsCommJordan.lmul_comm_rmul_rmul]

variable (I) in
/-- Canonical quotient algebra homomorphism `mkQ : A →ₙₐ[k] JordanQuotient I`. -/
def mkQ : A →ₙₐ[k] JordanQuotient I where
  toFun := of
  map_smul' := of_smul
  map_zero' := of_zero
  map_add' := of_add
  map_mul' := of_mul

@[simp, grind =]
theorem mkQ_apply (a : A) : mkQ I a = of a := rfl

/-- The quotient map `mkQ I` is surjective. -/
theorem mkQ_surjective : Function.Surjective (mkQ I) := fun x ↦
  induction_on x fun a ↦ ⟨a, rfl⟩

/-- An element `a : A` maps to `0` under `of` if and only if `a ∈ I`. -/
@[simp, grind =]
theorem of_eq_zero_iff (a : A) : (of a : JordanQuotient I) = 0 ↔ a ∈ I := by
  constructor
  · intro h
    have hval : (Submodule.Quotient.mk (p := I.1) a) = 0 := congrArg JordanQuotient.val h
    exact (Submodule.Quotient.mk_eq_zero I.1).mp hval
  · intro ha
    exact JordanQuotient.ext ((Submodule.Quotient.mk_eq_zero I.1).mpr ha)

/-- An element `a : A` maps to `0` under `mkQ I` if and only if `a ∈ I`. -/
@[grind =]
theorem mkQ_eq_zero_iff (a : A) : mkQ I a = 0 ↔ a ∈ I :=
  of_eq_zero_iff a

/-- Linear equivalence between `JordanQuotient I` and the underlying module quotient `A ⧸ I.1`. -/
def toSubmoduleQuotient (I : JordanIdeal k A) : JordanQuotient I ≃ₗ[k] A ⧸ I.1 where
  toFun := JordanQuotient.val
  invFun := JordanQuotient.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toSubmoduleQuotient_apply (I : JordanIdeal k A) (x : JordanQuotient I) :
    toSubmoduleQuotient I x = x.val := rfl

@[simp, grind =]
theorem toSubmoduleQuotient_symm_apply (I : JordanIdeal k A) (q : A ⧸ I.1) :
    (toSubmoduleQuotient I).symm q = ⟨q⟩ := rfl

/-- Universal property of `JordanQuotient I`: any non-unital `k`-algebra morphism `f : A →ₙₐ[k] B`
vanishing on `I` factors uniquely through `mkQ I`. -/
def liftQ {B : Type*} [NonUnitalNonAssocRing B] [Module k B]
    (f : A →ₙₐ[k] B) (hf : ∀ a ∈ I, f a = 0) : JordanQuotient I →ₙₐ[k] B where
  toFun x := I.1.liftQ (f : A →ₗ[k] B) (fun a ha ↦ LinearMap.mem_ker.mpr (hf a ha)) x.val
  map_smul' r x := by
    refine induction_on x fun a ↦ ?_
    change f (r • a) = r • f a
    exact map_smul f r a
  map_zero' := map_zero f
  map_add' x y := by
    refine induction_on x fun a ↦ induction_on y fun b ↦ ?_
    change f (a + b) = f a + f b
    exact map_add f a b
  map_mul' x y := by
    refine induction_on x fun a ↦ induction_on y fun b ↦ ?_
    change f (a * b) = f a * f b
    exact map_mul f a b

@[simp, grind =]
theorem liftQ_of {B : Type*} [NonUnitalNonAssocRing B] [Module k B]
    (f : A →ₙₐ[k] B) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    liftQ f hf (of a) = f a := rfl

@[grind =]
theorem liftQ_mkQ {B : Type*} [NonUnitalNonAssocRing B] [Module k B]
    (f : A →ₙₐ[k] B) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    liftQ f hf (mkQ I a) = f a := rfl

/-- Uniqueness in the universal property of `JordanQuotient I`: any morphism `g` satisfying
`g (mkQ I a) = f a` for all `a : A` equals `liftQ f hf`. -/
theorem liftQ_unique {B : Type*} [NonUnitalNonAssocRing B] [Module k B]
    (f : A →ₙₐ[k] B) (hf : ∀ a ∈ I, f a = 0) (g : JordanQuotient I →ₙₐ[k] B)
    (hg : ∀ a : A, g (mkQ I a) = f a) : g = liftQ f hf := by
  ext x
  induction x using induction_on with | h a =>
  exact hg a

/-- Pullback of a Jordan ideal `J` of `JordanQuotient I` along `mkQ I`. -/
def comapIdeal (J : JordanIdeal k (JordanQuotient I)) : JordanIdeal k A :=
  ⟨J.1.comap (mkQ I : A →ₗ[k] JordanQuotient I), isJordanIdeal_iff.mpr fun x _ hy ↦ by
    change mkQ I (x * _) ∈ J
    rw [map_mul]
    exact J.mul_mem_left (mkQ I x) hy⟩

@[simp, grind =]
theorem mem_comapIdeal {J : JordanIdeal k (JordanQuotient I)} {a : A} :
    a ∈ comapIdeal J ↔ mkQ I a ∈ J := Iff.rfl

/-- Every pulled-back Jordan ideal contains `I`. -/
theorem le_comapIdeal (J : JordanIdeal k (JordanQuotient I)) : I ≤ comapIdeal J := fun a ha ↦ by
  rw [mem_comapIdeal, (mkQ_eq_zero_iff a).mpr ha]
  exact J.1.zero_mem

/-- If `I` is a maximal proper Jordan ideal of `A` (i.e., `I < ⊤` and no Jordan ideal sits
strictly between `I` and `⊤`), then `JordanQuotient I` is nontrivial and has no proper nonzero
Jordan ideals. -/
theorem no_proper_nonzero_ideal_of_isCoatom (hI : IsCoatom I) :
    Nontrivial (JordanQuotient I) ∧
      ∀ J : JordanIdeal k (JordanQuotient I), J = ⊥ ∨ J = ⊤ := by
  constructor
  · have hne : I.1 ≠ ⊤ := fun h ↦ hI.1 (JordanIdeal.val_inj.mp h)
    have hnt : Nontrivial (A ⧸ I.1) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (A ⧸ I.1)
    exact ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg JordanQuotient.val h)⟩⟩
  · intro J
    rcases (le_comapIdeal J).eq_or_lt with hEq | hLt
    · left
      ext x
      refine induction_on x fun a ↦ ?_
      simp only [JordanIdeal.mem_bot]
      constructor
      · intro ha
        have haI : a ∈ I := hEq ▸ (mem_comapIdeal.mpr ha)
        exact (mkQ_eq_zero_iff a).mpr haI
      · intro h0
        rw [h0]
        exact J.1.zero_mem
    · right
      have htop : comapIdeal J = ⊤ := hI.2 (comapIdeal J) hLt
      ext x
      refine induction_on x fun a ↦ ?_
      simp only [JordanIdeal.mem_top, iff_true]
      have ha : a ∈ comapIdeal J := htop ▸ JordanIdeal.mem_top a
      exact mem_comapIdeal.mp ha

end JordanQuotient

end JordanQuotientAlgebra

end Papers.arxiv_2107_04970
